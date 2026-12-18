import Conjectures.Goldbach.AlreadManyFold.DegreeOneTransfer2
import Conjectures.Goldbach.AlreadManyFold.JacobianHeightDescent
import Conjectures.Goldbach.AlreadManyFold.SumProductEstimates7
import Conjectures.Goldbach.AlreadManyFold.PlaceDeformations

set_option maxHeartbeats 2000000 in
section

/-
原证明由 Levent Alpöge、匿名合作者与 Claude 完成。
原版 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
原始项目 Arithmetic/project-03/src，节首 P.M 编号对应 P 目录内的原文件。
本版按证明依赖合并文件，重命名并适配 4.36.0，补充中文说明。
完整许可与声明见 AlreadManyFold.lean。
https://www.apache.org/licenses/LICENSE-2.0
https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
-/

/-! 在维特坐标下展开方程并提升可分根。从和集与积集的基数界提取局部赋值信息。在同一纤维中寻找赋值相隔较远的点对。 -/

/- P.M19702 -/
section
namespace Arithmetic.V.SharpForm
/-- 以 Real.log m 作为有限和的上界。 -/ private lemma padicValNatLeLog_2 (S : Finset Nat.Primes) (m : ℕ) :
    ∑ q ∈ S, (multiplicity (q : ℕ) m : ℝ) * Real.log (q : ℕ) ≤ Real.log m := by
  classical
  let e : Nat.Primes ↪ ℕ := ⟨(↑), Subtype.val_injective⟩
  have hnn : ∀ p : ℕ, 0 ≤ (m.factorization p : ℝ) * Real.log p := fun p =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  calc ∑ q ∈ S, (multiplicity (q : ℕ) m : ℝ) * Real.log (q : ℕ)
      = ∑ p ∈ S.map e, (m.factorization p : ℝ) * Real.log p := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun q _ => ?_
        change (multiplicity (q : ℕ) m : ℝ) * Real.log (q : ℕ) = (m.factorization q : ℝ) * Real.log (q : ℕ)
        rw [Nat.factorization_def m q.prop]
    _ ≤ ∑ p ∈ S.map e ∪ m.factorization.support, (m.factorization p : ℝ) * Real.log p :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun p _ _ => hnn p
    _ = ∑ p ∈ m.factorization.support, (m.factorization p : ℝ) * Real.log p := by
        refine (Finset.sum_subset Finset.subset_union_right fun p _ hp => ?_).symm
        rw [Finsupp.mem_support_iff, not_not] at hp
        simp [hp]
/-- 估计 |padicValRat q x| 的上界。 -/ private lemma padicValRatPadicValNat (q : ℕ) (x : ℚ) :
    |padicValRat q x| ≤ (multiplicity (q : ℕ) x.num.natAbs : ℤ) + multiplicity (q : ℕ) x.den := by
  unfold padicValRat padicValInt
  exact abs_le.mpr ⟨by omega, by omega⟩
/-- 以 2 * Height.logHeight₁ x 作为有限和的上界。 -/ private lemma padicValRatLeHeight (S : Finset Nat.Primes) (x : ℚ) :
    ∑ q ∈ S, ((|padicValRat q x| : ℤ) : ℝ) * Real.log (q : ℕ) ≤ 2 * Height.logHeight₁ x := by
  have hmax : (1 : ℝ) ≤ (max x.num.natAbs x.den : ℕ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr x.den_nz).trans (le_max_right _ _)
  have hnum : Real.log x.num.natAbs ≤ Real.log (max x.num.natAbs x.den : ℕ) := by
    rcases Nat.eq_zero_or_pos x.num.natAbs with h | h
    · have h0 : (x.num.natAbs : ℝ) = 0 := by exact_mod_cast h
      rw [h0, Real.log_zero]
      exact Real.log_nonneg hmax
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast le_max_left _ _)
  have hden : Real.log x.den ≤ Real.log (max x.num.natAbs x.den : ℕ) :=
    Real.log_le_log (by exact_mod_cast x.den_pos) (by exact_mod_cast le_max_right _ _)
  calc ∑ q ∈ S, ((|padicValRat q x| : ℤ) : ℝ) * Real.log (q : ℕ)
      ≤ ∑ q ∈ S, ((multiplicity (q : ℕ) x.num.natAbs : ℝ) * Real.log (q : ℕ)
          + (multiplicity (q : ℕ) x.den : ℝ) * Real.log (q : ℕ)) := by
        refine Finset.sum_le_sum fun q _ => ?_
        rw [← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
        have h := Int.cast_le (R := ℝ) |>.mpr (padicValRatPadicValNat q x)
        simp only [Int.cast_abs, Int.cast_add, Int.cast_natCast] at h ⊢
        exact h
    _ ≤ Real.log x.num.natAbs + Real.log x.den := by
        rw [Finset.sum_add_distrib]
        exact add_le_add (padicValNatLeLog_2 S _) (padicValNatLeLog_2 S _)
    _ ≤ 2 * Height.logHeight₁ x := by
        rw [Rat.logHeight₁_eq_log_max]
        linarith
/-- 证明 q ≤ x.num.natAbs + x.den。 -/ private lemma qLeNum {q : ℕ} {x : ℚ} (h : padicValRat q x ≠ 0) :
    q ≤ x.num.natAbs + x.den := by
  unfold padicValRat padicValInt at h
  by_cases h1 : multiplicity (q : ℕ) x.num.natAbs = 0
  · have h2 : multiplicity (q : ℕ) x.den ≠ 0 := fun h2 => h (by rw [h1, h2]; rfl)
    have := Nat.le_of_dvd x.den_pos (dvd_of_one_le_multiplicity (Nat.one_le_iff_ne_zero.mpr h2))
    omega
  · have hn : x.num.natAbs ≠ 0 := fun h0 => h1 (by rw [h0]; exact multiplicity_zero_right q)
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (dvd_of_one_le_multiplicity (Nat.one_le_iff_ne_zero.mpr h1))
    omega
/-- 证明条件 PrimesPadicValRatCond。 -/ theorem primesPadicValRat : PrimesPadicValRatCond := by
  intro ι _ x R
  have hfin : {q : Nat.Primes | ∃ l, (R : ℤ) < |padicValRat q (x l)|}.Finite := by
    refine ((Set.finite_Iic (∑ l, ((x l).num.natAbs + (x l).den))).preimage
      Subtype.val_injective.injOn).subset ?_
    rintro q ⟨l, hl⟩
    have hNeA : padicValRat q (x l) ≠ 0 := by
      intro h
      rw [h, abs_zero] at hl
      omega
    exact (qLeNum hNeA).trans (Finset.single_le_sum
      (f := fun l => (x l).num.natAbs + (x l).den) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
  refine ⟨hfin.toFinset, fun q hq l => ?_, ?_⟩
  · rw [Set.Finite.mem_toFinset] at hq
    by_contra h
    exact hq ⟨l, not_le.mp h⟩
  · calc (R : ℝ) * ∑ q ∈ hfin.toFinset, Real.log (q : ℕ)
        = ∑ q ∈ hfin.toFinset, (R : ℝ) * Real.log (q : ℕ) := Finset.mul_sum _ _ _
      _ ≤ ∑ q ∈ hfin.toFinset, ∑ l, ((|padicValRat q (x l)| : ℤ) : ℝ) * Real.log (q : ℕ) := by
          refine Finset.sum_le_sum fun q hq => ?_
          obtain ⟨l, hl⟩ := (Set.Finite.mem_toFinset _).mp hq
          have diffExp : 0 ≤ Real.log (q : ℕ) := Real.log_natCast_nonneg _
          have hR : (R : ℝ) ≤ ((|padicValRat q (x l)| : ℤ) : ℝ) := by exact_mod_cast hl.le
          calc (R : ℝ) * Real.log (q : ℕ) ≤ ((|padicValRat q (x l)| : ℤ) : ℝ) * Real.log (q : ℕ) :=
                mul_le_mul_of_nonneg_right hR diffExp
            _ ≤ ∑ l, ((|padicValRat q (x l)| : ℤ) : ℝ) * Real.log (q : ℕ) :=
                Finset.single_le_sum (f := fun l => ((|padicValRat q (x l)| : ℤ) : ℝ) * Real.log (q : ℕ))
                  (fun _ _ => mul_nonneg (by positivity) diffExp) (Finset.mem_univ l)
      _ = ∑ l, ∑ q ∈ hfin.toFinset, ((|padicValRat q (x l)| : ℤ) : ℝ) * Real.log (q : ℕ) := Finset.sum_comm
      _ ≤ ∑ l, 2 * Height.logHeight₁ (x l) :=
          Finset.sum_le_sum fun l _ => padicValRatLeHeight _ (x l)
      _ = 2 * ∑ l, Height.logHeight₁ (x l) := (Finset.mul_sum _ _ _).symm
end Arithmetic.V.SharpForm
end

/- P.M86383 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix
variable {F ι κ : Type}
/-- 用矩阵定义 matrixAux_850。 -/ private def matrixAux_850 [Field F] (x : ι → F) (V : Matrix κ ι F) : Matrix κ ι F := Matrix.of fun a l => V a l / x l
/-- 给出 matrixAux_80 x V I 的等价表达式。 -/ private lemma matrixEq_1317 [Field F] (x : ι → F) (V : Matrix κ ι F) (I : κ → ι) :
    matrixAux_80 x V I = (matrixAux_850 x V).submatrix id I := rfl
/-- 证明向量族的线性无关性。 -/ private lemma linearIndependentMatrix_2 [Field F] [Fintype κ] (x : ι → F) (V : Matrix κ ι F) (hx : ∀ l, x l ≠ 0)
    (hV : LinearIndependent F V.row) : LinearIndependent F (matrixAux_850 x V).row := by
  rw [Fintype.linearIndependent_iff] at hV ⊢
  intro g hg
  apply hV g
  funext l
  have h := congrFun hg l
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, matrixAux_850, row, of_apply] at h
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, row]
  have : (∑ a, g a * V a l) = (∑ a, g a * (V a l / x l)) * x l := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by field_simp [hx l]
  rw [this, h, zero_mul]
/-- 选取 I 使 (W.submatrix id I).det ≠ 0。 -/ private lemma aevalNeZero_2 [Field F] [Fintype ι] [Fintype κ] [DecidableEq κ] (W : Matrix κ ι F) (hW : LinearIndependent F W.row) :
    ∃ I : κ → ι, (W.submatrix id I).det ≠ 0 := by
  obtain ⟨κ', a, ha, hspanA, hli⟩ : ∃ (κ' : Type) (a : κ' → ι), Function.Injective a ∧
      Submodule.span F (Set.range (W.col ∘ a)) = Submodule.span F (Set.range W.col) ∧
      LinearIndependent F (W.col ∘ a) := exists_linearIndependent' F W.col
  have : Fintype κ' := Fintype.ofInjective a ha
  have hcard : Fintype.card κ' = Fintype.card κ := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, hspanA, ← rank_eq_finrank_span_cols,
      hW.rank_matrix]
  let e : κ ≃ κ' := Fintype.equivOfCardEq hcard.symm
  refine ⟨a ∘ e, ?_⟩
  have hcols : LinearIndependent F (W.submatrix id (a ∘ e)).col := hli.comp e e.injective
  exact (isUnit_iff_isUnit_det _).mp (linearIndependent_col_iff_isUnit.mp hcols) |>.ne_zero
/-- 化简左端为 W.submatrix id (Function.update I a l)。 -/ private lemma submatrixEq_25 [Field F] [DecidableEq κ] (W : Matrix κ ι F) (I : κ → ι) (a : κ) (l : ι) :
    (W.submatrix id I).updateCol a (fun b => W b l) = W.submatrix id (Function.update I a l) := by
  ext b c
  by_cases h : c = a
  · subst h; simp
  · simp [updateCol_ne h, Function.update_of_ne h]
/-- 给出 ((W.submatrix id I)⁻¹ * W) a l 的等价表达式。 -/ private lemma submatrixEq_26 [Field F] [Fintype κ] [DecidableEq κ] (W : Matrix κ ι F) (I : κ → ι) (a : κ) (l : ι) :
    ((W.submatrix id I)⁻¹ * W) a l =
      (W.submatrix id (Function.update I a l)).det / (W.submatrix id I).det := by
  have h : ((W.submatrix id I)⁻¹ * W) a l = ((W.submatrix id I)⁻¹ *ᵥ fun b => W b l) a := by
    simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [h, inv_def, smul_mulVec, ← cramer_eq_adjugate_mulVec, Pi.smul_apply, cramer_apply,
    submatrixEq_25, Ring.inverse_eq_inv, smul_eq_mul, div_eq_inv_mul]
/-- 证明条件 CharZeroValSubringCond_7。 -/ theorem existsMaxImageUniv_2 : CharZeroValSubringCond_7 := by
  intro F ι κ _ _ _ _ w x V hx hV
  set W := matrixAux_850 x V
  obtain ⟨I₁, hI₁⟩ := aevalNeZero_2 W (linearIndependentMatrix_2 x V hx hV)
  obtain ⟨I, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun I : κ → ι => w (W.submatrix id I).det)
    ⟨I₁, Finset.mem_univ _⟩
  have hpos : 0 < w (W.submatrix id I).det :=
    lt_of_lt_of_le (w.pos hI₁) (hmax I₁ (Finset.mem_univ _))
  have hI : (W.submatrix id I).det ≠ 0 := (w.pos_iff).mp hpos
  refine ⟨I, hI, fun a l => ?_⟩
  have hentry : ((matrixAux_80 x V I)⁻¹ * V) a l / x l = ((W.submatrix id I)⁻¹ * W) a l := by
    rw [matrixEq_1317]
    simp only [Matrix.mul_apply, Finset.sum_div, W, matrixAux_850, of_apply, mul_div_assoc]
  rw [hentry, submatrixEq_26, map_div₀]
  exact div_le_one_of_le₀ (hmax _ (Finset.mem_univ _)) hpos.le
end Arithmetic.V.SharpForm
end
end

/- P.M81358 -/
section
noncomputable section
namespace Corollaries.SumProduct.ExplicitConstantsForm
open Finset MvPolynomial Arithmetic.V.EffectiveForm
open scoped Classical
/-- 证明集合的有限性。 -/ private theorem mvPolyBddDegree_3 (e m : ℕ) : {H : MvPolynomial (Fin m) ℤ | BddDegA e H}.Finite := by
  let M : Finset (Fin m →₀ ℕ) := Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => e)
  have hsupp : ∀ H : MvPolynomial (Fin m) ℤ, BddDegA e H → ∀ s ∈ H.support, s ∈ M := by
    intro H hH s hs
    rw [Finset.mem_Iic, Finsupp.le_def]
    intro i
    simpa using (monomial_le_degreeOf i hs).trans ((degreeOf_le_totalDegree H i).trans hH.1)
  have hcoeff : ∀ H : MvPolynomial (Fin m) ℤ, BddDegA e H → ∀ s,
      H.coeff s ∈ Set.Icc (-(2 ^ e : ℤ)) (2 ^ e) := by
    intro H hH s
    have habs : (H.coeff s).natAbs ≤ 2 ^ e := by
      by_cases hs : s ∈ H.support
      · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hs).trans hH.2
      · rw [notMem_support_iff.mp hs]
        simp
    have : |H.coeff s| ≤ 2 ^ e := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast habs
    exact abs_le.mp this
  let g : {H : MvPolynomial (Fin m) ℤ // BddDegA e H} → (M → Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)) :=
    fun H s => ⟨H.1.coeff s, hcoeff H.1 H.2 s⟩
  have hg : Function.Injective g := by
    rintro ⟨H, hH⟩ ⟨H', hHAux⟩ hMulEqUnits_3
    refine Subtype.ext (MvPolynomial.ext _ _ fun s => ?_)
    by_cases hs : s ∈ M
    · exact congrArg Subtype.val (congrFun hMulEqUnits_3 ⟨s, hs⟩)
    · rw [notMem_support_iff.mp fun h => hs (hsupp H hH s h),
        notMem_support_iff.mp fun h => hs (hsupp H' hHAux s h)]
  exact Set.finite_coe_iff.mp (Finite.of_injective g hg)
/-- 以 m * e * card (Fintype.piFinset U) 作为基数的上界。 -/ private theorem piFinsetBound {K : Type} [Field K] [CharZero K] {m e : ℕ} (H : MvPolynomial (Fin m) ℤ)
    (hH : H ≠ 0) (he : H.totalDegree ≤ e) (U : Fin m → Finset K) (R : ℕ) (hR : 1 ≤ R)
    (hU : ∀ j, R ≤ #(U j)) :
    #((Fintype.piFinset U).filter fun u => aeval u H = 0) * R ≤ m * e * #(Fintype.piFinset U) := by
  set p : MvPolynomial (Fin m) K := map (Int.castRingHom K) H with hp
  have hinj : Function.Injective (Int.castRingHom K) := Int.cast_injective
  have hp0 : p ≠ 0 := by
    rw [hp, Ne, ← map_zero (map (Int.castRingHom K)), (map_injective _ hinj).eq_iff]
    exact hH
  have hdegAux : ∀ i, degreeOf i p ≤ e := by
    intro i
    have : degreeOf i p < e + 1 := by
      rw [degreeOf_lt_iff (Nat.succ_pos e)]
      intro s hs
      rw [hp, support_map_of_injective _ hinj] at hs
      exact Nat.lt_succ_of_le ((monomial_le_degreeOf i hs).trans ((degreeOf_le_totalDegree H i).trans he))
    omega
  have htRank : ∀ u : Fin m → K, aeval u H = eval u p := fun u => by
    rw [hp, eval_map, aeval_def, algebraMap_int_eq]
  have hRangeEq_5 : ((Fintype.piFinset U).filter fun u => aeval u H = 0) =
      (Fintype.piFinset fun i => U i).filter fun u => eval u p = 0 := by
    simp only [htRank]
  have htLeRk := schwartz_zippel_sum_degreeOf hp0 U
  rw [← hRangeEq_5] at htLeRk
  have hpos : (0 : NNRat) < ∏ i, (#(U i) : NNRat) :=
    Finset.prod_pos fun i _ => by exact_mod_cast (hR.trans (hU i))
  have hIdealEqPosOfNeZero : (0 : NNRat) < R := by exact_mod_cast hR
  have hsum : ∑ i, (degreeOf i p : NNRat) / #(U i) ≤ m * e / R := by
    calc ∑ i, (degreeOf i p : NNRat) / #(U i) ≤ ∑ _i : Fin m, (e : NNRat) / R :=
          Finset.sum_le_sum fun i _ => div_le_div₀ (by positivity) (by exact_mod_cast hdegAux i) hIdealEqPosOfNeZero
            (by exact_mod_cast hU i)
      _ = m * e / R := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]
  have hq := htLeRk.trans hsum
  rw [div_le_div_iff₀ hpos hIdealEqPosOfNeZero] at hq
  rw [Fintype.card_piFinset]
  exact_mod_cast hq
/-- 估计 1 + m * e 的上界。 -/ private theorem addLePow_243 (e : ℕ) : ∀ m : ℕ, 1 + m * e ≤ (e + 1) ^ m
  | 0 => by simp
  | m + 1 => by
    have := addLePow_243 e m
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right (e + 1) this, Nat.zero_le (m * e ^ 2)]
/-- 估计 card s 的上界。 -/ private theorem toFinsetLeCard (e m : ℕ) (s : Finset (MvPolynomial (Fin m) ℤ)) (hs : ∀ H ∈ s, BddDegA e H) :
    (#s) ≤ (2 ^ (e + 1) + 1) ^ ((e + 1) ^ m) := by
  let M : Finset (Fin m →₀ ℕ) :=
    (Fintype.piFinset fun _ : Fin m => range (e + 1)).image Finsupp.equivFunOnFinite.symm
  have hM : #M ≤ (e + 1) ^ m := card_image_le.trans (by simp)
  have hsupp : ∀ H : MvPolynomial (Fin m) ℤ, BddDegA e H → ∀ x ∈ H.support, x ∈ M := by
    intro H hH x hx
    refine mem_image.2 ⟨⇑x, Fintype.mem_piFinset.2 fun i => mem_range.2 (Nat.lt_succ_of_le ?_), by simp⟩
    exact (monomial_le_degreeOf i hx).trans ((degreeOf_le_totalDegree H i).trans hH.1)
  have hcoeff : ∀ H : MvPolynomial (Fin m) ℤ, BddDegA e H → ∀ x, H.coeff x ∈ Icc (-(2 ^ e : ℤ)) (2 ^ e) := by
    intro H hH x
    have habs : (H.coeff x).natAbs ≤ 2 ^ e := by
      by_cases hx : x ∈ H.support
      · exact (single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hx).trans hH.2
      · rw [notMem_support_iff.mp hx]
        simp
    have : |H.coeff x| ≤ 2 ^ e := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast habs
    exact mem_Icc.2 (abs_le.mp this)
  calc #s ≤ #(Fintype.piFinset fun _ : M => Icc (-(2 ^ e : ℤ)) (2 ^ e)) := by
        refine card_le_card_of_injOn (fun H x => H.coeff x) ?_ ?_
        · intro H hH
          exact Fintype.mem_piFinset.2 fun x => hcoeff H (hs H (mem_coe.1 hH)) x
        · intro H hH H' hHAux h
          refine MvPolynomial.ext _ _ fun x => ?_
          by_cases hx : x ∈ M
          · exact congrFun h ⟨x, hx⟩
          · rw [notMem_support_iff.mp fun h' => hx (hsupp H (hs H (mem_coe.1 hH)) x h'),
              notMem_support_iff.mp fun h' => hx (hsupp H' (hs H' (mem_coe.1 hHAux)) x h')]
    _ = (2 ^ (e + 1) + 1) ^ #M := by
        rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_coe, Int.card_Icc]
        congr 1
        obtain ⟨q, hq⟩ : ∃ q, q = 2 ^ e := ⟨_, rfl⟩
        rw [pow_succ, ← hq, show (2 : ℤ) ^ e = (q : ℤ) by rw [hq]; push_cast; rfl]
        omega
    _ ≤ (2 ^ (e + 1) + 1) ^ ((e + 1) ^ m) := Nat.pow_le_pow_right (Nat.succ_pos _) hM
/-- 以 2 ^ (e + 2) ^ (m + 2) 作为左端的上界。 -/ private theorem logBd5 (e m : ℕ) : (2 ^ (e + 1) + 1) ^ ((e + 1) ^ m) * (m * e) ≤ 2 ^ (e + 2) ^ (m + 2) := by
  have h1 : 2 ^ (e + 1) + 1 ≤ 2 ^ (e + 2) := by
    show 2 ^ (e + 1) + 1 ≤ 2 ^ (e + 1 + 1)
    rw [pow_succ]
    have := @Nat.one_le_two_pow (e + 1)
    omega
  obtain ⟨P, hP⟩ : ∃ P, P = (e + 1) ^ m := ⟨_, rfl⟩
  have h2 : (2 ^ (e + 1) + 1) ^ ((e + 1) ^ m) ≤ 2 ^ ((e + 2) * P) := by
    rw [hP]; exact (Nat.pow_le_pow_left h1 _).trans (le_of_eq (pow_mul 2 (e + 2) ((e + 1) ^ m)).symm)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (e + 2) ^ m := ⟨_, rfl⟩
  have hPQ : P ≤ Q := by rw [hP, hQ]; exact Nat.pow_le_pow_left (by omega) m
  have hMStrictBound_2 : m * e ≤ P := by have := addLePow_243 e m; omega
  have hexpAux : (e + 2) * P + m * e ≤ (e + 2) ^ (m + 2) := by
    rw [pow_add, ← hQ]
    nlinarith [Nat.mul_le_mul_right ((e + 2) ^ 2) hPQ, Nat.zero_le (P * e ^ 2), Nat.zero_le (P * e)]
  calc (2 ^ (e + 1) + 1) ^ ((e + 1) ^ m) * (m * e) ≤ 2 ^ ((e + 2) * P) * 2 ^ (m * e) :=
        Nat.mul_le_mul h2 Nat.lt_two_pow_self.le
    _ = 2 ^ ((e + 2) * P + m * e) := by rw [pow_add]
    _ ≤ 2 ^ (e + 2) ^ (m + 2) := Nat.pow_le_pow_right (by norm_num) hexpAux
/-- 对所有允许的整系数多项式取并，估计有限直积内例外点的比例。 -/ theorem exceptionalCount : ExceptionalCount := by
  intro e m K _ _ U R hR hU
  set T := (mvPolyBddDegree_3 e m).toFinset with hT
  have hsub : ((Fintype.piFinset U).filter fun u => Exceptional e u) ⊆
      (T.filter fun H => H ≠ 0).biUnion fun H => (Fintype.piFinset U).filter fun u => aeval u H = 0 := by
    intro u hu
    rw [Finset.mem_filter] at hu
    obtain ⟨H, hH0, hHe, valuationAeval⟩ := hu.2
    rw [Finset.mem_biUnion]
    refine ⟨H, Finset.mem_filter.mpr ⟨?_, hH0⟩, Finset.mem_filter.mpr ⟨hu.1, valuationAeval⟩⟩
    rw [hT, Set.Finite.mem_toFinset]
    exact hHe
  have hle : #((Fintype.piFinset U).filter fun u => Exceptional e u) * R ≤
      (#T) * (m * e) * #(Fintype.piFinset U) := by
    calc #((Fintype.piFinset U).filter fun u => Exceptional e u) * R
        ≤ (∑ H ∈ T.filter (fun H => H ≠ 0), #((Fintype.piFinset U).filter fun u => aeval u H = 0)) * R :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
      _ = ∑ H ∈ T.filter (fun H => H ≠ 0), #((Fintype.piFinset U).filter fun u => aeval u H = 0) * R :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ _H ∈ T.filter (fun H => H ≠ 0), m * e * #(Fintype.piFinset U) := by
          refine Finset.sum_le_sum fun H hH => ?_
          rw [Finset.mem_filter, hT, Set.Finite.mem_toFinset] at hH
          exact piFinsetBound H hH.2 hH.1.1 U R hR hU
      _ ≤ #T * (m * e * #(Fintype.piFinset U)) := by
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
      _ = #T * (m * e) * #(Fintype.piFinset U) := by ring
  have isPreconnected12 : #T ≤ (2 ^ (e + 1) + 1) ^ ((e + 1) ^ m) :=
    toFinsetLeCard e m T fun H hH => by rwa [hT, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hH
  have hD := hle.trans (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ isPreconnected12).trans (logBd5 e m)))
  exact_mod_cast hD
end Corollaries.SumProduct.ExplicitConstantsForm
end
end

/- P.M93612 -/
section
noncomputable section
namespace Corollaries.SumProduct.ExplicitConstantsForm
open Finset NumberField Module Height Polynomial
open scoped Classical
/-- 证明 ‖φ x‖ ≤ mulHeight₁ x。 -/ private lemma normLeHeight_2 {K : Type} [Field K] [NumberField K] (φ : K →+* ℂ) (x : K) :
    ‖φ x‖ ≤ mulHeight₁ x := by
  rw [NumberField.mulHeight₁_eq]
  set w := InfinitePlace.mk φ
  have hw : ‖φ x‖ = w x := (InfinitePlace.apply φ x).symm
  have honeA : ∀ v : InfinitePlace K, 1 ≤ max (v x) 1 ^ v.mult := fun v ↦ one_le_pow₀ (le_max_right _ _)
  have hfin : 1 ≤ ∏ᶠ v : FinitePlace K, max (v x) 1 := one_le_finprod fun _ ↦ le_max_right ..
  have hprodA : 1 ≤ ∏ v ∈ univ.erase w, max (v x) 1 ^ v.mult := one_le_prod₀ fun v _ ↦ honeA v
  calc ‖φ x‖ ≤ max (w x) 1 := hw ▸ le_max_left _ _
    _ ≤ max (w x) 1 ^ w.mult := le_self_pow₀ (le_max_right _ _) w.mult_ne_zero
    _ ≤ max (w x) 1 ^ w.mult * ∏ v ∈ univ.erase w, max (v x) 1 ^ v.mult :=
        le_mul_of_one_le_right (zero_le_one.trans (honeA w)) hprodA
    _ = ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult := mul_prod_erase univ (fun v ↦ max (v x) 1 ^ v.mult) (mem_univ w)
    _ ≤ _ := le_mul_of_one_le_right (zero_le_one.trans (one_le_prod₀ fun v _ ↦ honeA v)) hfin
/-- 以次数和高度的显式函数限制不同元素的数目。 -/ theorem boundedHeightCount : BoundedHeightCount := by
  intro r H K _ _ U hr hU
  set B : ℝ := (2 : ℝ) ^ (2 * H * r) with hB
  have hB1 : 1 ≤ B := one_le_pow₀ (by norm_num)
  set C : ℕ := 2 ^ (4 * H * r * r + r) with hCdef
  have hC : (B ^ 2) ^ r * 2 ^ r ≤ (C : ℝ) := by
    rw [hB, hCdef]; push_cast
    rw [← pow_mul, ← pow_mul, ← pow_add]
    exact le_of_eq (congrArg _ (by ring))
  let poly : (Fin (r + 1) → ℤ) → ℚ[X] := fun c ↦ ∑ i : Fin (r + 1), monomial (i : ℕ) ((c i : ℤ) : ℚ)
  let T : Finset (ℕ × ℚ[X]) :=
    range (2 ^ (2 * H * r) + 1) ×ˢ (Fintype.piFinset fun _ : Fin (r + 1) ↦ Icc (-(C : ℤ)) C).image poly
  have hd : 0 < finrank ℚ K := finrank_pos
  let key : K → ℕ × ℚ[X] := fun x ↦
    (Algebra.natDenominator x, minpoly ℚ ((Algebra.natDenominator x : K) * x))
  have hmul : ∀ x ∈ U, mulHeight₁ x ≤ B := by
    intro x hx
    have h1 : logHeight₁ x ≤ H * finrank ℚ K := (div_le_iff₀ (by exact_mod_cast hd)).1 (hU x hx)
    have h2 : (H : ℝ) * finrank ℚ K ≤ H * r :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hr) (Nat.cast_nonneg _)
    have h3 : (H : ℝ) * r ≤ Real.log B := by
      rw [hB, Real.log_pow]; push_cast
      have := Real.log_two_gt_d9
      have : (0 : ℝ) ≤ H * r := by positivity
      nlinarith
    rw [← Real.log_le_log_iff (mulHeight₁_pos x) (by rw [hB]; positivity)]
    exact h1.trans (h2.trans h3)
  have hint : ∀ x : K, IsIntegral ℤ ((Algebra.natDenominator x : K) * x) := fun x ↦ by
    simpa [nsmul_eq_mul] using Algebra.isIntegral_natDenominator_smul x
  have hden : ∀ x : K, Algebra.natDenominator x ≠ 0 := fun x ↦ by
    obtain ⟨n, hn, -, hnx⟩ := exists_nat_le_mulHeight₁ x
    rw [← nsmul_eq_mul, ← Algebra.natDenominator_dvd_iff] at hnx
    rintro h
    exact hn (Nat.eq_zero_of_zero_dvd (h ▸ hnx))
  have hdegAux : ∀ y : K, (minpoly ℚ y).natDegree ≤ r := fun y ↦ (minpoly.natDegree_le y).trans hr
  have hkeyAux : ∀ x ∈ U, key x ∈ T := by
    intro x hx
    set n := Algebra.natDenominator x
    set y : K := (n : K) * x
    have hn : (n : ℝ) ≤ B := (natDenominator_le_mulHeight₁ x).trans (hmul x hx)
    refine mem_product.2 ⟨mem_range.2 (Nat.lt_succ_of_le (by rw [hB] at hn; exact_mod_cast hn)), ?_⟩
    have hconj : ∀ φ : K →+* ℂ, ‖φ y‖ ≤ B ^ 2 := fun φ ↦ by
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, sq]
      exact mul_le_mul hn ((normLeHeight_2 φ x).trans (hmul x hx)) (norm_nonneg _)
        (zero_le_one.trans hB1)
    have hcoeff : ∀ i, ‖(minpoly ℚ y).coeff i‖ ≤ C := fun i ↦ by
      refine (NumberField.Embeddings.coeff_bdd_of_norm_le hconj i).trans ?_
      refine le_trans ?_ hC
      have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ hB1
      rw [max_eq_left hB2]
      refine mul_le_mul (pow_le_pow_right₀ hB2 hr) ?_ (Nat.cast_nonneg _) (by positivity)
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos hr)
    have hZImpl := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (hint x)
    refine mem_image.2 ⟨fun i ↦ (minpoly ℤ y).coeff i, ?_, ?_⟩
    · refine Fintype.mem_piFinset.2 fun i ↦ mem_Icc.2 (abs_le.1 ?_)
      have := hcoeff i
      rw [hZImpl, coeff_map] at this
      have : |((minpoly ℤ y).coeff i : ℝ)| ≤ (C : ℝ) := by
        simpa [Rat.norm_cast_real, Int.norm_eq_abs] using this
      exact_mod_cast this
    · show _ = minpoly ℚ y
      rw [(minpoly ℚ y).as_sum_range' (r + 1) (Nat.lt_succ_of_le (hdegAux y)), ← Fin.sum_univ_eq_sum_range]
      show ∑ i : Fin (r + 1), monomial (i : ℕ) (((minpoly ℤ y).coeff i : ℤ) : ℚ) = _
      refine sum_congr rfl fun i _ ↦ ?_
      rw [hZImpl, coeff_map]
      rfl
  have hSLeUniv : ∀ a ∈ U.image key, #{x ∈ U | key x = a} ≤ r := by
    intro a ha
    obtain ⟨x₀, -, rfl⟩ := mem_image.1 ha
    set p := minpoly ℚ ((Algebra.natDenominator x₀ : K) * x₀)
    have hp : p ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral _)
    have hn : (Algebra.natDenominator x₀ : K) ≠ 0 := by exact_mod_cast hden x₀
    calc #{x ∈ U | key x = key x₀} ≤ #(p.map (algebraMap ℚ K)).roots.toFinset := by
          refine card_le_card_of_injOn (fun x ↦ (Algebra.natDenominator x₀ : K) * x) ?_ ?_
          · intro x hx
            obtain ⟨-, hkx⟩ := mem_filter.1 (mem_coe.1 hx)
            simp only [key, Prod.mk.injEq] at hkx
            rw [mem_coe, Multiset.mem_toFinset, mem_roots_map hp]
            have := minpoly.aeval ℚ ((Algebra.natDenominator x : K) * x)
            rw [hkx.2, hkx.1, aeval_def] at this
            exact this
          · intro x _ x' _ h
            exact mul_left_cancel₀ hn h
      _ ≤ Multiset.card (p.map (algebraMap ℚ K)).roots := Multiset.toFinset_card_le _
      _ ≤ (p.map (algebraMap ℚ K)).natDegree := card_roots' _
      _ = p.natDegree := natDegree_map _
      _ ≤ r := hdegAux _
  have hUT : #U ≤ r * #T :=
    calc #U ≤ r * #(U.image key) := card_le_mul_card_image U r hSLeUniv
      _ ≤ r * #T := Nat.mul_le_mul_left _ (card_le_card fun a ha ↦ by
          obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
          exact hkeyAux x hx)
  have hT : #T ≤ (2 ^ (2 * H * r) + 1) * (2 * C + 1) ^ (r + 1) := by
    refine (card_product _ _).le.trans (Nat.mul_le_mul (by rw [card_range]) (card_image_le.trans ?_))
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
    exact le_of_eq (congrArg (· ^ (r + 1)) (by omega))
  have hcomapA : 1 ≤ C := Nat.one_le_two_pow
  have h4 : 2 ^ (4 * H * r * r + r + 2) = 4 * C := by rw [hCdef, pow_add]; ring
  have submodMatrix_8 : 2 * C + 1 ≤ 2 ^ (4 * H * r * r + r + 2) := by omega
  have hB' : 2 ^ (2 * H * r) + 1 ≤ 2 ^ (2 * H * r + 1) := by
    have := @Nat.one_le_two_pow (2 * H * r)
    rw [pow_succ]; omega
  calc #U ≤ r * #T := hUT
    _ ≤ 2 ^ r * (2 ^ (2 * H * r + 1) * (2 ^ (4 * H * r * r + r + 2)) ^ (r + 1)) :=
        Nat.mul_le_mul Nat.lt_two_pow_self.le (hT.trans (Nat.mul_le_mul hB' (Nat.pow_le_pow_left submodMatrix_8 _)))
    _ = 2 ^ (r + (2 * H * r + 1 + (4 * H * r * r + r + 2) * (r + 1))) := by
        rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ 2 ^ (10 * (r + 1) ^ 3 * (H + 1)) := Nat.pow_le_pow_right (by norm_num) (by
        nlinarith [Nat.zero_le (H * r ^ 3), Nat.zero_le (H * r ^ 2), Nat.zero_le (H * r), Nat.zero_le (r ^ 3),
          Nat.zero_le (r ^ 2)])
end Corollaries.SumProduct.ExplicitConstantsForm
end
end

/- P.M42734 -/
section
noncomputable section
namespace Corollaries.SumProduct.ExplicitConstantsForm
open Finset Real SuppLamTheory SumPropSumProductRightTheory CuspFormENNRealCond
open scoped Classical
variable {Ω Ω₁ Ω₂ α β γ δ : Type}
/-- 证明 μ.massOf E 非负。 -/ private lemma valueNonneg_44 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (E : Ω → Prop) : 0 ≤ μ.massOf E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω
/-- 证明 μ.massOf E ≤ μ.massOf F。 -/ private lemma unfoldMatrixLe_2 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.massOf E ≤ μ.massOf F := by
  unfold FiniteLaw.massOf
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)
/-- 证明 μ.massOf G ≤ μ.massOf E + μ.massOf F。 -/ private lemma addBound_91 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) {E F G : Ω → Prop} (h : ∀ ω, G ω → E ω ∨ F ω) :
    μ.massOf G ≤ μ.massOf E + μ.massOf F := by
  rw [← ConcaveOnIdConcaveOnTheory.addEq_137 μ E G]
  exact add_le_add (unfoldMatrixLe_2 μ hμ fun ω h' => h'.1)
    (unfoldMatrixLe_2 μ hμ fun ω h' => (h ω h'.2).resolve_left h'.1)
/-- 证明 μ.massOf E = 1。 -/ private lemma oneEq_134 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (E : Ω → Prop) (h : μ.massOf (fun ω => ¬ E ω) ≤ 0) :
    μ.massOf E = 1 := by
  have h0 : 0 ≤ μ.massOf (fun ω => ¬ E ω) := valueNonneg_44 μ hμ _
  have hs : μ.massOf E + μ.massOf (fun ω => ¬ E ω) = 1 := by
    unfold FiniteLaw.massOf
    rw [Finset.sum_filter_add_sum_filter_not]
    exact hμ.2
  linarith
/-- 以 μ.condEntropy B c 作为左端的上界。 -/ private lemma suppBound_4 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (Z : Ω → ℤ) (c : Ω → δ)
    (hLamEq_15 : ∀ l, 2 * μ.massOf (fun ω => c ω = l ∧ 0 < Z ω) ≤ μ.massOf fun ω => c ω = l)
    {B E : Ω → Prop} (hB : ∀ ω, B ω → 0 < Z ω) (hE : ∀ ω, E ω → B ω) :
    (∑ l ∈ μ.supp.image c, μ.massOf (fun ω => c ω = l) *
      logAux_22 (μ.massOf (fun ω => c ω = l ∧ E ω) / μ.massOf (fun ω => c ω = l))) / 2 ≤ μ.condEntropy B c := by
  refine le_trans ?_ (ConcaveOnIdConcaveOnTheory.suppBound_2 μ hμ B c fun l =>
    le_trans (mul_le_mul_of_nonneg_left (unfoldMatrixLe_2 μ hμ fun ω h => ⟨h.2, hB ω h.1⟩) (by norm_num)) (hLamEq_15 l))
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro l _
  have hm := valueNonneg_44 μ hμ (fun ω => c ω = l)
  apply mul_le_mul_of_nonneg_left _ hm
  apply ConcaveOnIdConcaveOnTheory.logBound_95
  · exact div_nonneg (valueNonneg_44 μ hμ _) hm
  · exact div_le_div_of_nonneg_right (unfoldMatrixLe_2 μ hμ fun ω h => ⟨hE ω h.2, h.1⟩) hm
  · exact div_le_one_of_le₀ (unfoldMatrixLe_2 μ hμ fun ω h => h.2) hm
/-- 证明条件 MatrixCond_46 ε θ。 -/ theorem matrixCond_78 (bGt : EntropyRules) (ε : ℝ) (hε : 0 < ε) (θ : ℝ) (hθ : 0 < θ)
    (hLe_81 : θ ≤ 1 / 4) (hW : LogCond_12 ε θ) : MatrixCond_46 ε θ := by
  have hS := @rangeBound_60 bGt ε θ hLe_81 hW
  intro Ω δ γ μ Z V c W hμ hind hdetAux hLamEq_15 hnc r R hR hrR hneg hpos
  set T := suppImage μ Z c (4 * R) with hSubmatrixSucc
  set A := suppImage μ Z c R with toFinsetAux_2
  set w := μ.massOf (fun ω => (R : ℤ) < V ω) with algebraMapAux_188
  have hA : 0 ≤ A := suppImageNonneg μ hμ Z c R
  have hw : 0 ≤ w := valueNonneg_44 μ hμ _
  by_contra hlt
  rw [not_le] at hlt
  have hT : 0 < T := lt_of_le_of_lt (by positivity) hlt
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have pr33 : ∀ j ∈ range R,
      ε * T / 2 < μ.condEntropy (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) W := by
    intro j hj
    have hj' : (j : ℝ) + 1 ≤ R := by exact_mod_cast Finset.mem_range.mp hj
    have hρ : (0 : ℝ) < ((2 * R + j : ℕ) : ℝ) + 1 / 2 := by positivity
    have hlowAux : T / 2 ≤ μ.condEntropy (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) c :=
      suppBound_4 μ hμ Z c hLamEq_15 (E := fun ω => ((4 * R : ℝ)) < (Z ω : ℝ))
        (fun ω h => by
          have : (0 : ℝ) < Z ω := lt_trans hρ h
          exact_mod_cast this)
        (fun ω h => by
          have : ((2 * R + j : ℕ) : ℝ) + 1 / 2 ≤ 4 * R := by push_cast; linarith
          exact lt_of_le_of_lt this h)
    rcases hnc _ hρ with h0 | h1
    · linarith
    · have : ε * (T / 2) ≤ ε * μ.condEntropy (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) c :=
        mul_le_mul_of_nonneg_left hlowAux hε.le
      linarith
  have hsum : ∑ j ∈ range R, μ.condEntropy (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) W ≤
      R * (3 * ε / 256 * (A + w) + ε * T / 16) :=
    hS μ Z V c W hμ hind hdetAux r R hR hrR hneg hpos (ε * T / 16) (by positivity)
  have hlowerA := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) pr33
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlowerA
  have h32 : 3 * ε / 256 * (A + w) ≤ 3 * ε / 256 * (32 * T) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hupAux : (R : ℝ) * (3 * ε / 256 * (A + w) + ε * T / 16) ≤ R * (7 * (ε * T) / 16) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have injectivePos_2 : 0 < (R : ℝ) * (ε * T) := by positivity
  nlinarith
/-- 证明条件 MatrixCond_60 ε θ。 -/ theorem matrixCond_89 (bGt : EntropyRules) (ε : ℝ) (hε : 0 < ε) (θ : ℝ) (hθ : 0 < θ)
    (hLe_81 : θ ≤ 1 / 4) (hW : LogCond_12 ε θ) : MatrixCond_60 ε θ := by
  have hS := @suppPos_2 bGt ε θ hθ hLe_81 hW
  intro Ω δ γ μ Z V c W hμ hind hdetAux hLamEq_15 hnc hneg hpos
  set T := suppImage μ Z c 0 with hSubmatrixSucc
  set w := μ.massOf (fun ω => 0 < V ω) with algebraMapAux_188
  have hA : 0 ≤ T := suppImageNonneg μ hμ Z c 0
  have hw : 0 ≤ w := valueNonneg_44 μ hμ _
  by_contra hlt
  rw [not_le] at hlt
  have hT : 0 < T := lt_of_le_of_lt (by positivity) hlt
  have hρ : (0 : ℝ) < 1 / 2 := by norm_num
  have hlowAux : T / 2 ≤ μ.condEntropy (fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)) c :=
    suppBound_4 μ hμ Z c hLamEq_15 (E := fun ω => (0 : ℝ) < (Z ω : ℝ))
      (fun ω h => by
        have : (0 : ℝ) < Z ω := lt_trans hρ h
        exact_mod_cast this)
      (fun ω h => by
        have h1 : (0 : ℤ) < Z ω := by exact_mod_cast h
        have : (1 : ℝ) ≤ Z ω := by exact_mod_cast h1
        linarith)
  have pr33 : ε * T / 2 < μ.condEntropy (fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)) W := by
    rcases hnc _ hρ with h0 | h1
    · linarith
    · have : ε * (T / 2) ≤ ε * μ.condEntropy (fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)) c :=
        mul_le_mul_of_nonneg_left hlowAux hε.le
      linarith
  have hValIff : (∑ l ∈ μ.supp.image c, μ.massOf (fun ω => c ω = l) *
      logAux_22 (μ.massOf (fun ω => c ω = l ∧ 0 < Z ω) / μ.massOf (fun ω => c ω = l))) = T := by
    rw [hSubmatrixSucc]
    unfold suppImage
    simp only [Int.cast_pos]
  have hupAux := hS μ Z V c W hμ hind hdetAux hneg hpos (ε * T / 16) (by positivity)
  rw [hValIff] at hupAux
  have h32 : 3 * ε / 256 * (T + w) ≤ 3 * ε / 256 * (32 * T) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have injectivePos_2 : 0 < ε * T := by positivity
  linarith
/-- 证明 (t : ℝ) < |(z : ℝ)|。 -/ private lemma ltAbsLt {s z t : ℤ} (hs : s = 1 ∨ s = -1) (h : t < s * z ∨ s * z < -t) :
    (t : ℝ) < |(z : ℝ)| := by
  have h' : t < z ∨ t < -z := by rcases hs with rfl | rfl <;> rcases h with h | h <;> omega
  rw [lt_abs]
  rcases h' with h' | h'
  · left; exact_mod_cast h'
  · right; exact_mod_cast h'
/-- 给出 suppImage_2 μ X lam t 的等价表达式。 -/ private lemma suppImageEqLam (μ : FiniteLaw Ω) (X : Ω → ℤ) (lam : Ω → α) (t : ℝ) :
    suppImage_2 μ X lam t =
      suppImage μ (fun ω => 1 * X ω) lam t + suppImage μ (fun ω => -1 * X ω) lam t := by
  unfold suppImage_2
  rw [Finset.sum_pair (by norm_num)]
  rfl
/-- 证明关于积的条件。 -/ private lemma mulBoundAux_147 (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (h₁ : μ₁.IsProbability) (h₂ : μ₂.IsProbability) (X : Ω₁ → ℤ)
    (Y : Ω₂ → ℤ) (s : ℤ) (hs : s = 1 ∨ s = -1) (t : ℤ) :
    ((μ₁.productLaw μ₂).massOf (fun ω => s * X ω.1 < -t) ≤ arithmeticOrder_4 μ₁ μ₂ X Y t ∧
      (μ₁.productLaw μ₂).massOf (fun ω => t < s * X ω.1) ≤ arithmeticOrder_4 μ₁ μ₂ X Y t) ∧
    ((μ₁.productLaw μ₂).massOf (fun ω => s * Y ω.2 < -t) ≤ arithmeticOrder_4 μ₁ μ₂ X Y t ∧
      (μ₁.productLaw μ₂).massOf (fun ω => t < s * Y ω.2) ≤ arithmeticOrder_4 μ₁ μ₂ X Y t) := by
  rw [IndepMultiply.mulEqAndTrueGt μ₁ μ₂ h₂ (fun x => s * X x < -t), IndepMultiply.mulEqAndTrueGt μ₁ μ₂ h₂
      (fun x => t < s * X x),
    IndepMultiply.mulEqTrueAndGt μ₁ μ₂ h₁ (fun y => s * Y y < -t), IndepMultiply.mulEqTrueAndGt μ₁ μ₂ h₁ (fun y => t < s * Y y)]
  have a₁ := valueNonneg_44 μ₁ h₁ (fun x => (t : ℝ) < |(X x : ℝ)|)
  have a₂ := valueNonneg_44 μ₂ h₂ (fun y => (t : ℝ) < |(Y y : ℝ)|)
  have x₁ := unfoldMatrixLe_2 μ₁ h₁ (E := fun x => s * X x < -t) (F := fun x => (t : ℝ) < |(X x : ℝ)|)
    fun x h => ltAbsLt hs (Or.inr h)
  have x₂ := unfoldMatrixLe_2 μ₁ h₁ (E := fun x => t < s * X x) (F := fun x => (t : ℝ) < |(X x : ℝ)|)
    fun x h => ltAbsLt hs (Or.inl h)
  have y₁ := unfoldMatrixLe_2 μ₂ h₂ (E := fun y => s * Y y < -t) (F := fun y => (t : ℝ) < |(Y y : ℝ)|)
    fun y h => ltAbsLt hs (Or.inr h)
  have y₂ := unfoldMatrixLe_2 μ₂ h₂ (E := fun y => t < s * Y y) (F := fun y => (t : ℝ) < |(Y y : ℝ)|)
    fun y h => ltAbsLt hs (Or.inl h)
  unfold arithmeticOrder_4
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
/-- 证明所列各项条件熵条件。 -/ private lemma lamEqMul_2 (ε : ℝ) (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ)
    (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : LamCond_10 ε μ₁ μ₂ X lam Y mu W) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (∀ (A : α → ℤ → Prop) (B : ℤ → Prop),
      (μ₁.productLaw μ₂).massOf (fun ω => A (lam ω.1) (s * X ω.1) ∧ B (s * Y ω.2)) =
        (μ₁.productLaw μ₂).massOf (fun ω => A (lam ω.1) (s * X ω.1)) * (μ₁.productLaw μ₂).massOf (fun ω => B (s * Y ω.2))) ∧
    (μ₁.productLaw μ₂).Determines W (fun ω => (lam ω.1, s * X ω.1 + s * Y ω.2)) ∧
    (∀ l, 2 * (μ₁.productLaw μ₂).massOf (fun ω => lam ω.1 = l ∧ 0 < s * X ω.1) ≤
      (μ₁.productLaw μ₂).massOf fun ω => lam ω.1 = l) ∧
    (∀ ρ : ℝ, 0 < ρ → (μ₁.productLaw μ₂).condEntropy (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) (fun ω => lam ω.1) = 0 ∨
      ε * (μ₁.productLaw μ₂).condEntropy (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) (fun ω => lam ω.1) <
        (μ₁.productLaw μ₂).condEntropy (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) W) := by
  obtain ⟨h₁, h₂, hm₁, -, hW, hn₁, -⟩ := H
  refine ⟨fun A B => ?_, fun ω hω ω' hSc4 h => ?_, fun l => ?_, fun ρ hρ => ?_⟩
  · rw [IndepMultiply.mulEq_438 μ₁ μ₂ (fun x => A (lam x) (s * X x)) (fun y => B (s * Y y)),
      IndepMultiply.mulEqAndTrueGt μ₁ μ₂ h₂ (fun x => A (lam x) (s * X x)),
      IndepMultiply.mulEqTrueAndGt μ₁ μ₂ h₁ (fun y => B (s * Y y))]
  · have := hW ω hω ω' hSc4 h
    simp only [Prod.mk.injEq] at this ⊢
    exact ⟨this.1, by linear_combination s * this.2.2⟩
  · rw [IndepMultiply.mulEqAndTrueGt μ₁ μ₂ h₂ (fun x => lam x = l ∧ 0 < s * X x),
      IndepMultiply.mulEqAndTrueGt μ₁ μ₂ h₂ (fun x => lam x = l)]
    exact hm₁ l s hs
  · rw [IndepMultiply.unfoldMatrixGt_6 μ₁ μ₂ h₂ (fun x => ρ < ((s * X x : ℤ) : ℝ)) lam]
    exact hn₁ s ρ hs hρ
/-- 证明所列各项条件熵条件。 -/ private lemma mulEq_644 (ε : ℝ) (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ)
    (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : LamCond_10 ε μ₁ μ₂ X lam Y mu W) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (∀ (A : β → ℤ → Prop) (B : ℤ → Prop),
      (μ₁.productLaw μ₂).massOf (fun ω => A (mu ω.2) (s * Y ω.2) ∧ B (s * X ω.1)) =
        (μ₁.productLaw μ₂).massOf (fun ω => A (mu ω.2) (s * Y ω.2)) * (μ₁.productLaw μ₂).massOf (fun ω => B (s * X ω.1))) ∧
    (μ₁.productLaw μ₂).Determines W (fun ω => (mu ω.2, s * Y ω.2 + s * X ω.1)) ∧
    (∀ l, 2 * (μ₁.productLaw μ₂).massOf (fun ω => mu ω.2 = l ∧ 0 < s * Y ω.2) ≤
      (μ₁.productLaw μ₂).massOf fun ω => mu ω.2 = l) ∧
    (∀ ρ : ℝ, 0 < ρ → (μ₁.productLaw μ₂).condEntropy (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) (fun ω => mu ω.2) = 0 ∨
      ε * (μ₁.productLaw μ₂).condEntropy (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) (fun ω => mu ω.2) <
        (μ₁.productLaw μ₂).condEntropy (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) W) := by
  obtain ⟨h₁, h₂, -, hm₂, hW, -, hn₂⟩ := H
  refine ⟨fun A B => ?_, fun ω hω ω' hSc4 h => ?_, fun l => ?_, fun ρ hρ => ?_⟩
  · have e : (fun ω : Ω₁ × Ω₂ => A (mu ω.2) (s * Y ω.2) ∧ B (s * X ω.1)) =
        fun ω => B (s * X ω.1) ∧ A (mu ω.2) (s * Y ω.2) := funext fun ω => propext and_comm
    rw [e, IndepMultiply.mulEq_438 μ₁ μ₂ (fun x => B (s * X x)) (fun y => A (mu y) (s * Y y)),
      IndepMultiply.mulEqAndTrueGt μ₁ μ₂ h₂ (fun x => B (s * X x)),
      IndepMultiply.mulEqTrueAndGt μ₁ μ₂ h₁ (fun y => A (mu y) (s * Y y)), mul_comm]
  · have := hW ω hω ω' hSc4 h
    simp only [Prod.mk.injEq] at this ⊢
    exact ⟨this.2.1, by linear_combination s * this.2.2⟩
  · rw [IndepMultiply.mulEqTrueAndGt μ₁ μ₂ h₁ (fun y => mu y = l ∧ 0 < s * Y y),
      IndepMultiply.mulEqTrueAndGt μ₁ μ₂ h₁ (fun y => mu y = l)]
    exact hm₂ l s hs
  · rw [IndepMultiply.unfoldMatrixGt_4 μ₁ μ₂ h₁ (fun y => ρ < ((s * Y y : ℤ) : ℝ)) mu]
    exact hn₂ s ρ hs hρ
/-- 证明给定的积界。 -/ private lemma lamBound_44 {ε θ : ℝ} (hD : MatrixCond_46 ε θ) (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (X : Ω₁ → ℤ)
    (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : LamCond_10 ε μ₁ μ₂ X lam Y mu W) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (r R : ℕ) (hR : 1 ≤ R) (hrR : (r : ℝ) ≤ θ * R) (ht : arithmeticOrder_4 μ₁ μ₂ X Y r ≤ θ) :
    suppImage μ₁ (fun x => s * X x) lam (4 * R) ≤
      (suppImage μ₁ (fun x => s * X x) lam R + suppImage μ₂ (fun y => s * Y y) mu R) / 32 := by
  obtain ⟨i, d, m, n⟩ := lamEqMul_2 ε μ₁ μ₂ X lam Y mu W H s hs
  have h₁ := H.1
  have h₂ := H.2.1
  obtain ⟨-, hneg, hpos⟩ := mulBoundAux_147 μ₁ μ₂ h₁ h₂ X Y s hs r
  rw [Int.cast_natCast] at hneg hpos
  have key := hD (μ₁.productLaw μ₂) (fun ω => s * X ω.1) (fun ω => s * Y ω.2) (fun ω => lam ω.1) W
    (IndepMultiply.mulNonnegMatrix μ₁ μ₂ h₁ h₂) i d m n r R hR hrR (hneg.trans ht) (hpos.trans ht)
  rw [IndepMultiply.lamEq_25 μ₁ μ₂ h₂ (fun x => s * X x) lam,
    IndepMultiply.lamEq_25 μ₁ μ₂ h₂ (fun x => s * X x) lam,
    IndepMultiply.mulEqTrueAndGt μ₁ μ₂ h₁ (fun y => (R : ℤ) < s * Y y)] at key
  have w₁ : μ₂.massOf (fun y => (R : ℤ) < s * Y y) ≤ μ₂.massOf (fun y => (R : ℝ) < ((s * Y y : ℤ) : ℝ)) :=
    unfoldMatrixLe_2 μ₂ h₂ fun y h => by exact_mod_cast h
  have w₂ := IndepMultiply.lamBound_37 μ₂ h₂ (fun y => s * Y y) mu R
  linarith
/-- 证明给定的积界。 -/ private lemma mulLeLam_8 {ε θ : ℝ} (hD : MatrixCond_46 ε θ) (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (X : Ω₁ → ℤ)
    (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : LamCond_10 ε μ₁ μ₂ X lam Y mu W) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (r R : ℕ) (hR : 1 ≤ R) (hrR : (r : ℝ) ≤ θ * R) (ht : arithmeticOrder_4 μ₁ μ₂ X Y r ≤ θ) :
    suppImage μ₂ (fun y => s * Y y) mu (4 * R) ≤
      (suppImage μ₂ (fun y => s * Y y) mu R + suppImage μ₁ (fun x => s * X x) lam R) / 32 := by
  obtain ⟨i, d, m, n⟩ := mulEq_644 ε μ₁ μ₂ X lam Y mu W H s hs
  have h₁ := H.1
  have h₂ := H.2.1
  obtain ⟨⟨hneg, hpos⟩, -⟩ := mulBoundAux_147 μ₁ μ₂ h₁ h₂ X Y s hs r
  rw [Int.cast_natCast] at hneg hpos
  have key := hD (μ₁.productLaw μ₂) (fun ω => s * Y ω.2) (fun ω => s * X ω.1) (fun ω => mu ω.2) W
    (IndepMultiply.mulNonnegMatrix μ₁ μ₂ h₁ h₂) i d m n r R hR hrR (hneg.trans ht) (hpos.trans ht)
  rw [IndepMultiply.lamEq_27 μ₁ μ₂ h₁ (fun y => s * Y y) mu,
    IndepMultiply.lamEq_27 μ₁ μ₂ h₁ (fun y => s * Y y) mu,
    IndepMultiply.mulEqAndTrueGt μ₁ μ₂ h₂ (fun x => (R : ℤ) < s * X x)] at key
  have w₁ : μ₁.massOf (fun x => (R : ℤ) < s * X x) ≤ μ₁.massOf (fun x => (R : ℝ) < ((s * X x : ℤ) : ℝ)) :=
    unfoldMatrixLe_2 μ₁ h₁ fun x h => by exact_mod_cast h
  have w₂ := IndepMultiply.lamBound_37 μ₁ h₁ (fun x => s * X x) lam R
  linarith
/-- 证明给定的积界。 -/ private lemma lamBound_38 {ε θ : ℝ} (hZImpl : MatrixCond_60 ε θ) (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (X : Ω₁ → ℤ)
    (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : LamCond_10 ε μ₁ μ₂ X lam Y mu W) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (ht : arithmeticOrder_4 μ₁ μ₂ X Y 0 ≤ θ) :
    suppImage μ₁ (fun x => s * X x) lam 0 ≤
      (suppImage μ₁ (fun x => s * X x) lam 0 + suppImage μ₂ (fun y => s * Y y) mu 0) / 32 := by
  obtain ⟨i, d, m, n⟩ := lamEqMul_2 ε μ₁ μ₂ X lam Y mu W H s hs
  have h₁ := H.1
  have h₂ := H.2.1
  obtain ⟨-, hneg, hpos⟩ := mulBoundAux_147 μ₁ μ₂ h₁ h₂ X Y s hs 0
  simp only [Int.cast_zero, neg_zero] at hneg hpos
  have key := hZImpl (μ₁.productLaw μ₂) (fun ω => s * X ω.1) (fun ω => s * Y ω.2) (fun ω => lam ω.1) W
    (IndepMultiply.mulNonnegMatrix μ₁ μ₂ h₁ h₂) i d m n (hneg.trans ht) (hpos.trans ht)
  rw [IndepMultiply.lamEq_25 μ₁ μ₂ h₂ (fun x => s * X x) lam,
    IndepMultiply.mulEqTrueAndGt μ₁ μ₂ h₁ (fun y => 0 < s * Y y)] at key
  have w₁ : μ₂.massOf (fun y => 0 < s * Y y) ≤ μ₂.massOf (fun y => (0 : ℝ) < ((s * Y y : ℤ) : ℝ)) :=
    unfoldMatrixLe_2 μ₂ h₂ fun y h => by exact_mod_cast h
  have w₂ := IndepMultiply.lamBound_37 μ₂ h₂ (fun y => s * Y y) mu 0
  linarith
/-- 证明给定的积界。 -/ private lemma mulLeLam_6 {ε θ : ℝ} (hZImpl : MatrixCond_60 ε θ) (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (X : Ω₁ → ℤ)
    (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : LamCond_10 ε μ₁ μ₂ X lam Y mu W) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (ht : arithmeticOrder_4 μ₁ μ₂ X Y 0 ≤ θ) :
    suppImage μ₂ (fun y => s * Y y) mu 0 ≤
      (suppImage μ₂ (fun y => s * Y y) mu 0 + suppImage μ₁ (fun x => s * X x) lam 0) / 32 := by
  obtain ⟨i, d, m, n⟩ := mulEq_644 ε μ₁ μ₂ X lam Y mu W H s hs
  have h₁ := H.1
  have h₂ := H.2.1
  obtain ⟨⟨hneg, hpos⟩, -⟩ := mulBoundAux_147 μ₁ μ₂ h₁ h₂ X Y s hs 0
  simp only [Int.cast_zero, neg_zero] at hneg hpos
  have key := hZImpl (μ₁.productLaw μ₂) (fun ω => s * Y ω.2) (fun ω => s * X ω.1) (fun ω => mu ω.2) W
    (IndepMultiply.mulNonnegMatrix μ₁ μ₂ h₁ h₂) i d m n (hneg.trans ht) (hpos.trans ht)
  rw [IndepMultiply.lamEq_27 μ₁ μ₂ h₁ (fun y => s * Y y) mu,
    IndepMultiply.mulEqAndTrueGt μ₁ μ₂ h₂ (fun x => 0 < s * X x)] at key
  have w₁ : μ₁.massOf (fun x => 0 < s * X x) ≤ μ₁.massOf (fun x => (0 : ℝ) < ((s * X x : ℤ) : ℝ)) :=
    unfoldMatrixLe_2 μ₁ h₁ fun x h => by exact_mod_cast h
  have w₂ := IndepMultiply.lamBound_37 μ₁ h₁ (fun x => s * X x) lam 0
  linarith
/-- 化简左端为 1。 -/ private lemma oneEq_178 (μ : FiniteLaw Ω) (hμ : μ.IsProbability) (X : Ω → ℤ) (lam : Ω → α)
    (h₁ : suppImage μ (fun ω => 1 * X ω) lam 0 ≤ 0) (h₂ : suppImage μ (fun ω => -1 * X ω) lam 0 ≤ 0) :
    μ.massOf (fun ω => X ω = 0) = 1 := by
  apply oneEq_134 μ hμ
  have p₁ := IndepMultiply.lamBound_37 μ hμ (fun ω => 1 * X ω) lam 0
  have p₂ := IndepMultiply.lamBound_37 μ hμ (fun ω => -1 * X ω) lam 0
  have := addBound_91 μ hμ (E := fun ω => (0 : ℝ) < ((1 * X ω : ℤ) : ℝ))
    (F := fun ω => (0 : ℝ) < ((-1 * X ω : ℤ) : ℝ)) (G := fun ω => ¬ X ω = 0) fun ω h => by
      rcases lt_or_gt_of_ne h with h | h
      · right
        have : (X ω : ℝ) < 0 := by exact_mod_cast h
        push_cast
        linarith
      · left
        have : (0 : ℝ) < X ω := by exact_mod_cast h
        push_cast
        linarith
  linarith
/-- 证明所列各项商条件。 -/ theorem suppImageBound (bGt : EntropyRules) (ε : ℝ) (hε : 0 < ε) (θ : ℝ) (hθ : 0 < θ)
    (hLe_81 : θ ≤ 1 / 4) (hW : LogCond_12 ε θ) :
    ∀ {Ω₁ Ω₂ α β γ : Type} (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β)
      (W : Ω₁ × Ω₂ → γ),
    LamCond_10 ε μ₁ μ₂ X lam Y mu W →
    (arithmeticOrder_4 μ₁ μ₂ X Y 0 ≤ θ → (μ₁.productLaw μ₂).massOf (fun ω => X ω.1 = 0 ∧ Y ω.2 = 0) = 1) ∧
    ∀ r R : ℕ, 1 ≤ r → arithmeticOrder_4 μ₁ μ₂ X Y r ≤ θ → (r : ℝ) ≤ θ * R →
      suppImage_2 μ₁ X lam (4 * R) + suppImage_2 μ₂ Y mu (4 * R) ≤
        (suppImage_2 μ₁ X lam R + suppImage_2 μ₂ Y mu R) / 8 := by
  have hD := @matrixCond_78 bGt ε hε θ hθ hLe_81 hW
  have hZImpl := @matrixCond_89 bGt ε hε θ hθ hLe_81 hW
  intro Ω₁ Ω₂ α β γ μ₁ μ₂ X lam Y mu W H
  have h₁ := H.1
  have h₂ := H.2.1
  have hp : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  have hn : (-1 : ℤ) = 1 ∨ (-1 : ℤ) = -1 := Or.inr rfl
  refine ⟨fun ht => ?_, fun r R hr ht hrR => ?_⟩
  · have ht' : arithmeticOrder_4 μ₁ μ₂ X Y 0 ≤ θ := ht
    have a₁ := lamBound_38 hZImpl μ₁ μ₂ X lam Y mu W H 1 hp ht'
    have a₂ := lamBound_38 hZImpl μ₁ μ₂ X lam Y mu W H (-1) hn ht'
    have b₁ := mulLeLam_6 hZImpl μ₁ μ₂ X lam Y mu W H 1 hp ht'
    have b₂ := mulLeLam_6 hZImpl μ₁ μ₂ X lam Y mu W H (-1) hn ht'
    have c₁ := suppImageNonneg μ₁ h₁ (fun x => 1 * X x) lam 0
    have c₂ := suppImageNonneg μ₁ h₁ (fun x => -1 * X x) lam 0
    have d₁ := suppImageNonneg μ₂ h₂ (fun y => 1 * Y y) mu 0
    have d₂ := suppImageNonneg μ₂ h₂ (fun y => -1 * Y y) mu 0
    rw [IndepMultiply.mulEq_438 μ₁ μ₂ (fun x => X x = 0) (fun y => Y y = 0),
      oneEq_178 μ₁ h₁ X lam (by linarith) (by linarith),
      oneEq_178 μ₂ h₂ Y mu (by linarith) (by linarith), one_mul]
  · have hFinrankEqLeAbsSelf : θ ≤ θ := le_rfl
    have ht' : arithmeticOrder_4 μ₁ μ₂ X Y r ≤ θ := ht.trans hFinrankEqLeAbsSelf
    have hMulEqMulLeMulOfNonnegRight_12 : (r : ℝ) ≤ θ * R := hrR.trans (mul_le_mul_of_nonneg_right hFinrankEqLeAbsSelf (Nat.cast_nonneg R))
    have hR : 1 ≤ R := by
      have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
      have h4 : θ * R ≤ 1 / 4 * R := mul_le_mul_of_nonneg_right hLe_81 (Nat.cast_nonneg R)
      have : (1 : ℝ) ≤ R := by linarith
      exact_mod_cast this
    have a₁ := lamBound_44 hD μ₁ μ₂ X lam Y mu W H 1 hp r R hR hMulEqMulLeMulOfNonnegRight_12 ht'
    have a₂ := lamBound_44 hD μ₁ μ₂ X lam Y mu W H (-1) hn r R hR hMulEqMulLeMulOfNonnegRight_12 ht'
    have b₁ := mulLeLam_8 hD μ₁ μ₂ X lam Y mu W H 1 hp r R hR hMulEqMulLeMulOfNonnegRight_12 ht'
    have b₂ := mulLeLam_8 hD μ₁ μ₂ X lam Y mu W H (-1) hn r R hR hMulEqMulLeMulOfNonnegRight_12 ht'
    have c₁ := suppImageNonneg μ₁ h₁ (fun x => 1 * X x) lam R
    have c₂ := suppImageNonneg μ₁ h₁ (fun x => -1 * X x) lam R
    have d₁ := suppImageNonneg μ₂ h₂ (fun y => 1 * Y y) mu R
    have d₂ := suppImageNonneg μ₂ h₂ (fun y => -1 * Y y) mu R
    rw [suppImageEqLam, suppImageEqLam, suppImageEqLam, suppImageEqLam]
    linarith
end Corollaries.SumProduct.ExplicitConstantsForm
end
end

/- P.M65296 -/
section
noncomputable section
namespace Corollaries.SumProduct.ExplicitConstantsForm
open Finset Real SuppLamTheory ConcaveOnIdConcaveOnTheory LeMapSumFilterFilterTheory MaxSubMinEqAbsLeMapSumTheory
open scoped Classical
/-- 证明 0 < (ε * θ / 24) ^ 2 / 2 等条件。 -/ theorem powStrictBound_121 (ε θ : ℝ) (hε : 0 < ε) (hSubMemPow : ε ≤ 1) (hθ : 0 < θ) (hIsNonarchimedeanBound : θ ≤ 1 / 2) :
    0 < (ε * θ / 24) ^ 2 / 2 ∧ (ε * θ / 24) ^ 2 / 2 ≤ 1 ∧
    ∀ {Ω₁ Ω₂ α β γ : Type} (μ₁ : FiniteLaw Ω₁) (μ₂ : FiniteLaw Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β)
      (W : Ω₁ × Ω₂ → γ), LamCond_10 ε μ₁ μ₂ X lam Y mu W → ∀ r : ℕ, 1 ≤ r → θ < arithmeticOrder_4 μ₁ μ₂ X Y (r - 1 : ℕ) →
      (ε * θ / 24) ^ 2 / 2 ≤ ((μ₁.productLaw μ₂).fiberPairLaw W).massOf (fun p =>
          (⌈(ε * θ / 24) ^ 2 / 2 * r⌉₊ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) := by
  set t := ε * θ / 24 with ht
  have ht0Aux : 0 < t := by positivity
  have ht1Aux : t ≤ 1 := by rw [ht]; nlinarith
  refine ⟨by positivity, by nlinarith, ?_⟩
  intro Ω₁ Ω₂ α β γ μ₁ μ₂ X lam Y mu W H r hr hToNNRealEqNNReal
  obtain ⟨h₁, h₂, hm₁, hm₂, hW, hn₁, hn₂⟩ := H
  set ν := μ₁.productLaw μ₂ with logFinrankOrder
  have hν : ν.IsProbability := by
    refine ⟨fun ω => mul_nonneg (h₁.1 _) (h₂.1 _), ?_⟩
    show ∑ ω ∈ μ₁.supp ×ˢ μ₂.supp, μ₁.w ω.1 * μ₂.w ω.2 = 1
    rw [Finset.sum_product, ← Finset.sum_mul_sum, h₁.2, h₂.2, one_mul]
  set c := ε * θ / 8 with submodAux_696
  have hOneBd3 : 2 * (t ^ 2 / 2) ≤ 1 := by nlinarith
  have hPowBound_83 : logAux_22 (2 * (t ^ 2 / 2)) ≤ c := by
    rw [show 2 * (t ^ 2 / 2) = t ^ 2 by ring]
    have := logLeMul_22 ht0Aux.le ht1Aux
    rw [submodAux_696]; rw [ht] at this; linarith
  have hrrAux : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub hr]; simp
  have hsupp : ∀ p ∈ (ν.fiberPairLaw W).supp, X p.1.1 + Y p.1.2 = X p.2.1 + Y p.2.2 := by
    intro p hp
    simp only [FiniteLaw.fiberPairLaw, Finset.mem_filter, Finset.mem_product] at hp
    have := hW p.1 hp.1.1 p.2 hp.1.2 hp.2
    simp only [Prod.mk.injEq] at this
    exact this.2.2
  have algebraMapAux_149 := valueNonneg_72 ν hν W
  have hCardEqMinIndexCard : μ₁.massOf (fun ω => ((r - 1 : ℕ) : ℝ) < |(X ω : ℝ)|) ≤
      μ₁.massOf (fun ω => (r : ℝ) - 1 / 2 < ((1 * X ω : ℤ) : ℝ)) +
        μ₁.massOf (fun ω => (r : ℝ) - 1 / 2 < ((-1 * X ω : ℤ) : ℝ)) := by
    refine MaxSubMinEqAbsLeMapSumTheory.addBound_91 μ₁ h₁.1 fun ω _ h => ?_
    rw [hrrAux] at h
    have hr' : (r : ℤ) - 1 < |X ω| := by exact_mod_cast h
    push_cast
    rcases le_or_gt 0 (X ω) with hx | hx
    · left; rw [abs_of_nonneg hx] at hr'; have : (r : ℝ) ≤ X ω := by exact_mod_cast (by omega : (r : ℤ) ≤ X ω)
      linarith
    · right; rw [abs_of_neg hx] at hr'; have : (r : ℝ) ≤ -X ω := by exact_mod_cast (by omega : (r : ℤ) ≤ -X ω)
      linarith
  have hArithOrderBound : μ₂.massOf (fun ω => ((r - 1 : ℕ) : ℝ) < |(Y ω : ℝ)|) ≤
      μ₂.massOf (fun ω => (r : ℝ) - 1 / 2 < ((1 * Y ω : ℤ) : ℝ)) +
        μ₂.massOf (fun ω => (r : ℝ) - 1 / 2 < ((-1 * Y ω : ℤ) : ℝ)) := by
    refine MaxSubMinEqAbsLeMapSumTheory.addBound_91 μ₂ h₂.1 fun ω _ h => ?_
    rw [hrrAux] at h
    have hr' : (r : ℤ) - 1 < |Y ω| := by exact_mod_cast h
    push_cast
    rcases le_or_gt 0 (Y ω) with hx | hx
    · left; rw [abs_of_nonneg hx] at hr'; have : (r : ℝ) ≤ Y ω := by exact_mod_cast (by omega : (r : ℤ) ≤ Y ω)
      linarith
    · right; rw [abs_of_neg hx] at hr'; have : (r : ℝ) ≤ -Y ω := by exact_mod_cast (by omega : (r : ℤ) ≤ -Y ω)
      linarith
  have side : ∀ {Ω' δ : Type} (μ : FiniteLaw Ω') (hμ : μ.IsProbability) (Z : Ω' → ℤ) (cl : Ω' → δ) (D : Ω₁ × Ω₂ → ℤ),
      (∀ l, 2 * μ.massOf (fun ω => cl ω = l ∧ 0 < Z ω) ≤ μ.massOf fun ω => cl ω = l) →
      (∀ ρ : ℝ, 0 < ρ → μ.condEntropy (fun ω => ρ < (Z ω : ℝ)) cl = 0 ∨
        ε * μ.condEntropy (fun ω => ρ < (Z ω : ℝ)) cl < ν.condEntropy (fun ω => ρ < (D ω : ℝ)) W) →
      θ / 4 < μ.massOf (fun ω => (r : ℝ) - 1 / 2 < (Z ω : ℝ)) →
      t ^ 2 / 2 ≤ (ν.fiberPairLaw W).massOf (fun p => (⌈t ^ 2 / 2 * r⌉₊ : ℤ) ≤ |D p.1 - D p.2|) := by
    intro Ω' δ μ hμ Z cl D hLamEq_15 hnc hbig
    refine mulBoundAux_216 ν hν W D r hr (t ^ 2 / 2) c (by positivity) hOneBd3 hPowBound_83 fun j hj => ?_
    have hρ : (0 : ℝ) < j + 1 / 2 := by positivity
    have hJNeR : (j : ℝ) + 1 / 2 ≤ r - 1 / 2 := by
      have : (j : ℝ) + 1 ≤ r := by exact_mod_cast hj
      linarith
    have hP := lamBound_49 μ hμ Z cl hLamEq_15 _ hρ
    have hmono := unfoldMatrixLe μ hμ.1 (E := fun ω => (r : ℝ) - 1 / 2 < (Z ω : ℝ))
      (F := fun ω => (j : ℝ) + 1 / 2 < (Z ω : ℝ)) (fun ω _ h => lt_of_le_of_lt hJNeR h)
    have hH : θ / 8 < μ.condEntropy (fun ω => (j : ℝ) + 1 / 2 < (Z ω : ℝ)) cl := by linarith
    rcases hnc _ hρ with h0 | hlt
    · linarith
    · have : c < ε * μ.condEntropy (fun ω => (j : ℝ) + 1 / 2 < (Z ω : ℝ)) cl := by
        rw [submodAux_696]; nlinarith
      linarith
  have hSupp : ∀ (D : Ω₁ × Ω₂ → ℤ),
      (∀ p ∈ (ν.fiberPairLaw W).supp, |D p.1 - D p.2| = |Y p.1.2 - Y p.2.2|) →
      t ^ 2 / 2 ≤ (ν.fiberPairLaw W).massOf (fun p => (⌈t ^ 2 / 2 * r⌉₊ : ℤ) ≤ |D p.1 - D p.2|) →
      t ^ 2 / 2 ≤ (ν.fiberPairLaw W).massOf (fun p => (⌈t ^ 2 / 2 * r⌉₊ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) := by
    intro D hD h
    exact h.trans (unfoldMatrixLe _ algebraMapAux_149 fun p hp hle => (hD p hp) ▸ hle)
  have hSupp_3 : ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ p ∈ (ν.fiberPairLaw W).supp,
      |s * X p.1.1 - s * X p.2.1| = |Y p.1.2 - Y p.2.2| := by
    intro s hs p hp
    have := hsupp p hp
    rw [← mul_sub, abs_mul, show X p.1.1 - X p.2.1 = Y p.2.2 - Y p.1.2 by linarith, abs_sub_comm]
    rcases hs with rfl | rfl <;> simp
  have hSupp_2 : ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ p ∈ (ν.fiberPairLaw W).supp,
      |s * Y p.1.2 - s * Y p.2.2| = |Y p.1.2 - Y p.2.2| := by
    intro s hs p _
    rw [← mul_sub, abs_mul]
    rcases hs with rfl | rfl <;> simp
  have hSEq_3 : ∀ s : ℤ, s = 1 ∨ s = -1 →
      ∀ l, 2 * μ₁.massOf (fun ω => lam ω = l ∧ 0 < s * X ω) ≤ μ₁.massOf fun ω => lam ω = l :=
    fun s hs l => hm₁ l s hs
  have hSEq_4 : ∀ s : ℤ, s = 1 ∨ s = -1 →
      ∀ l, 2 * μ₂.massOf (fun ω => mu ω = l ∧ 0 < s * Y ω) ≤ μ₂.massOf fun ω => mu ω = l :=
    fun s hs l => hm₂ l s hs
  have cardBaseChange : θ / 4 < μ₁.massOf (fun ω => (r : ℝ) - 1 / 2 < ((1 * X ω : ℤ) : ℝ)) ∨
      θ / 4 < μ₁.massOf (fun ω => (r : ℝ) - 1 / 2 < ((-1 * X ω : ℤ) : ℝ)) ∨
      θ / 4 < μ₂.massOf (fun ω => (r : ℝ) - 1 / 2 < ((1 * Y ω : ℤ) : ℝ)) ∨
      θ / 4 < μ₂.massOf (fun ω => (r : ℝ) - 1 / 2 < ((-1 * Y ω : ℤ) : ℝ)) := by
    unfold arithmeticOrder_4 at hToNNRealEqNNReal
    by_contra hno
    push Not at hno
    linarith [hno.1, hno.2.1, hno.2.2.1, hno.2.2.2]
  rcases cardBaseChange with h | h | h | h
  · exact hSupp (fun ω => 1 * X ω.1) (hSupp_3 1 (Or.inl rfl))
      (side μ₁ h₁ (fun ω => 1 * X ω) lam (fun ω => 1 * X ω.1) (hSEq_3 1 (Or.inl rfl))
        (fun ρ hρ => hn₁ 1 ρ (Or.inl rfl) hρ) h)
  · exact hSupp (fun ω => -1 * X ω.1) (hSupp_3 (-1) (Or.inr rfl))
      (side μ₁ h₁ (fun ω => -1 * X ω) lam (fun ω => -1 * X ω.1) (hSEq_3 (-1) (Or.inr rfl))
        (fun ρ hρ => hn₁ (-1) ρ (Or.inr rfl) hρ) h)
  · exact hSupp (fun ω => 1 * Y ω.2) (hSupp_2 1 (Or.inl rfl))
      (side μ₂ h₂ (fun ω => 1 * Y ω) mu (fun ω => 1 * Y ω.2) (hSEq_4 1 (Or.inl rfl))
        (fun ρ hρ => hn₂ 1 ρ (Or.inl rfl) hρ) h)
  · exact hSupp (fun ω => -1 * Y ω.2) (hSupp_2 (-1) (Or.inr rfl))
      (side μ₂ h₂ (fun ω => -1 * Y ω) mu (fun ω => -1 * Y ω.2) (hSEq_4 (-1) (Or.inr rfl))
        (fun ρ hρ => hn₂ (-1) ρ (Or.inr rfl) hρ) h)
/-- 证明条件 ConditionalSpread。 -/ theorem decayBGt (bGt : EntropyRules) (ε : ℝ) (hε : 0 < ε) (hSubMemPow : ε ≤ 1) (θ : ℝ) (hθ : 0 < θ)
    (hLe_81 : θ ≤ 1 / 4) (hW : LogCond_12 ε θ) :
    ConditionalSpread ε ((ε * θ / 24) ^ 2 / 2) (52 / (θ * ((ε * θ / 24) ^ 2 / 2))) := by
  have decay := @suppImageBound bGt ε hε θ hθ hLe_81 hW
  obtain ⟨hκ, hOneBd3, sc⟩ := powStrictBound_121 ε θ hε hSubMemPow hθ (by linarith)
  set κ₁ := (ε * θ / 24) ^ 2 / 2 with hκ₁
  intro Ω₁ Ω₂ α β γ μ₁ μ₂ X lam Y mu W h₁ h₂ hm₁ hm₂ hW hn₁ hn₂
  have H : LamCond_10 ε μ₁ μ₂ X lam Y mu W := ⟨h₁, h₂, hm₁, hm₂, hW, hn₁, hn₂⟩
  obtain ⟨d0, inrGt⟩ := decay μ₁ μ₂ X lam Y mu W H
  have ex : ∃ r : ℕ, arithmeticOrder_4 μ₁ μ₂ X Y r ≤ θ := by
    obtain ⟨T, hT⟩ := MulLogNonposHttTheory.valueEqZero_494 μ₁ μ₂ X Y
    exact ⟨T, hT ▸ hθ.le⟩
  by_cases hr : Nat.find ex = 0
  · left
    apply d0
    have := Nat.find_spec ex
    rwa [hr, Nat.cast_zero] at this
  · right
    set r := Nat.find ex with aevalCoeff_6
    have r1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr
    have hrR : (1 : ℝ) ≤ r := by exact_mod_cast r1
    have hlt : θ < arithmeticOrder_4 μ₁ μ₂ X Y ((r - 1 : ℕ) : ℝ) :=
      lt_of_not_ge (Nat.find_min ex (by omega))
    have hs := sc μ₁ μ₂ X lam Y mu W H r r1 hlt
    set R₁ := ⌈(r : ℝ) / θ⌉₊ with hR₁
    have hOneLeIffNeZeroEq_4 : 1 ≤ R₁ := Nat.one_le_iff_ne_zero.mpr (by
      rw [hR₁]; exact (Nat.ceil_pos.mpr (by positivity)).ne')
    have hE := MulLogNonposHttTheory.addLeMul_26 μ₁ μ₂ X lam Y mu h₁ h₂ R₁ hOneLeIffNeZeroEq_4 (fun R hR => by
      apply inrGt r R r1 (Nat.find_spec ex)
      have h1 : (r : ℝ) / θ ≤ R := (Nat.le_ceil _).trans (by exact_mod_cast hR)
      rw [div_le_iff₀ hθ] at h1
      linarith)
    refine ⟨⌈κ₁ * r⌉₊, Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne', hs, ?_⟩
    have hc1 : (R₁ : ℝ) ≤ r / θ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hBoundEq : 1 ≤ (r : ℝ) / θ := by rw [le_div_iff₀ hθ]; linarith
    have hΔ : κ₁ * r ≤ (⌈κ₁ * r⌉₊ : ℝ) := Nat.le_ceil _
    have key : 26 * (R₁ : ℝ) ≤ 52 / (θ * κ₁) * ⌈κ₁ * r⌉₊ := by
      have : 52 / (θ * κ₁) * (κ₁ * r) = 52 * (r / θ) := by field_simp
      have h3 : 52 / (θ * κ₁) * (κ₁ * r) ≤ 52 / (θ * κ₁) * ⌈κ₁ * r⌉₊ :=
        mul_le_mul_of_nonneg_left hΔ (by positivity)
      linarith
    linarith
/-- 证明条件 ConditionalSpread ε key6 K₁'。 -/ theorem ConditionalSpread.mono {ε κ₁ K₁ key6 K₁' : ℝ} (h : ConditionalSpread ε κ₁ K₁) (hκ : key6 ≤ κ₁) (hK : K₁ ≤ K₁') :
    ConditionalSpread ε key6 K₁' := by
  intro Ω₁ Ω₂ α β γ μ₁ μ₂ X lam Y mu W h₁ h₂ hm₁ hm₂ hW hn₁ hn₂
  rcases h μ₁ μ₂ X lam Y mu W h₁ h₂ hm₁ hm₂ hW hn₁ hn₂ with h0 | ⟨Δ, hΔ, hp, hE⟩
  · exact Or.inl h0
  · refine Or.inr ⟨Δ, hΔ, hκ.trans hp, hE.trans ?_⟩
    have : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
    nlinarith
/-- 统一放宽分离概率与绝对偏差两项常数，使其互为倒数。 -/ theorem uniformSpread : UniformSpread := by
  intro s ε hSubMemPow hPowStrictBound_2
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hε0 : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have hs1 : (1 : ℝ) ≤ s := by nlinarith
  have hExp : 1 ≤ s := by exact_mod_cast hs1
  have hinv : 1 / (s : ℝ) ≤ ε := by rw [div_le_iff₀ (by linarith)]; linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 ^ (5000 * s ^ 2) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 2 ^ (1000 * s ^ 2) := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; exact one_le_pow₀ (by norm_num)
  have hAddBound_21 : 2 ^ 16 * s ^ 2 ≤ 2 ^ (1000 * s ^ 2) := by
    have hs2Aux : 1 ≤ s ^ 2 := Nat.one_le_pow _ _ hExp
    calc 2 ^ 16 * s ^ 2 ≤ 2 ^ 16 * 2 ^ (s ^ 2) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ = 2 ^ (16 + s ^ 2) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (1000 * s ^ 2) := Nat.pow_le_pow_right (by norm_num) (by linarith)
  have hPowEq_206 : (2 : ℝ) ^ 16 * (s : ℝ) ^ 2 ≤ E := by rw [hE]; exact_mod_cast hAddBound_21
  have hbig : (2 : ℝ) ^ (16000 * s ^ 2) = M ^ 3 * E := by
    rw [hM, hE, ← pow_mul, ← pow_add]; congr 1; ring
  have hLe_81 : 1 / M ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ M := by
      rw [hM]
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (5000 * s ^ 2) := pow_le_pow_right₀ (by norm_num) (by nlinarith)
    exact one_div_le_one_div_of_le (by norm_num) h4
  have hValuePos_26 : 0 < 1 / M := by positivity
  have hW : LogCond_12 ε (1 / M) := by
    have h := (minPosAux ε hε0 hSubMemPow).2.2
    refine h.mono ?_
    rw [hM]
    exact powLeMin_5 s ε hSubMemPow hPowStrictBound_2
  have hB : ConditionalSpread ε ((ε * (1 / M) / 24) ^ 2 / 2) (52 / (1 / M * ((ε * (1 / M) / 24) ^ 2 / 2))) :=
    decayBGt suppEqRefin ε hε0 hSubMemPow (1 / M) hValuePos_26 hLe_81 hW
  have hκ : 1 / (1152 * (s : ℝ) ^ 2 * M ^ 2) ≤ (ε * (1 / M) / 24) ^ 2 / 2 := by
    have e1 : ε * (1 / M) / 24 = ε / (24 * M) := by field_simp
    have e2 : (1 : ℝ) / (1152 * (s : ℝ) ^ 2 * M ^ 2) = (1 / (s : ℝ) / (24 * M)) ^ 2 / 2 := by
      field_simp; ring
    rw [e1, e2]
    gcongr
  have coeApply : 1152 * (s : ℝ) ^ 2 * M ^ 2 ≤ M ^ 3 * E := by
    have h1 : 1152 * (s : ℝ) ^ 2 ≤ M * E := by nlinarith
    calc 1152 * (s : ℝ) ^ 2 * M ^ 2 = (1152 * (s : ℝ) ^ 2) * M ^ 2 := by ring
      _ ≤ (M * E) * M ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = M ^ 3 * E := by ring
  have h1 : 1 / (2 : ℝ) ^ (16000 * s ^ 2) ≤ (ε * (1 / M) / 24) ^ 2 / 2 := by
    rw [hbig]
    exact (one_div_le_one_div_of_le (by positivity) coeApply).trans hκ
  have h2 : 52 / (1 / M * ((ε * (1 / M) / 24) ^ 2 / 2)) ≤ (2 : ℝ) ^ (16000 * s ^ 2) := by
    rw [hbig]
    have hpos : 0 < 1 / M * (1 / (1152 * (s : ℝ) ^ 2 * M ^ 2)) := by positivity
    calc 52 / (1 / M * ((ε * (1 / M) / 24) ^ 2 / 2)) ≤ 52 / (1 / M * (1 / (1152 * (s : ℝ) ^ 2 * M ^ 2))) :=
          div_le_div_of_nonneg_left (by norm_num) hpos (mul_le_mul_of_nonneg_left hκ (by positivity))
      _ = 59904 * (s : ℝ) ^ 2 * M ^ 3 := by field_simp; ring
      _ ≤ M ^ 3 * E := by nlinarith [pow_pos (lt_of_lt_of_le one_pos hM1) 3]
  exact @ConditionalSpread.mono ε _ _ _ _ hB h1 h2
end Corollaries.SumProduct.ExplicitConstantsForm
end
end

/- P.M06456 -/
section
noncomputable section
namespace Arithmetic.V.WittTaylorExpansion
open APF APF.PPM.WCP MvPolynomial Arithmetic.V.FinitePlaceCoreTheory
open Arithmetic.submoduleMatrix.Core (BinGauss rowAux)
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier BallEtaleSizedIteratesData)
/-- 规定 IsUnit (derivationAux_2 c T 𝓜.dl) 等条件。 -/ def IsPointAux {γ Φ B S : Type} {s : ℕ} [CommRing S] (𝓜 : BinGauss γ s Φ B) (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S) :
    Prop := IsUnit (derivationAux_2 c T 𝓜.dl) ∧ evalDerivation c T Θ 𝓜.W = 0 ∧ ∀ f, derivationAux_2 c T 𝓜.dl * v f = evalDerivation c T Θ (𝓜.el f)
/-- 要求存在满足所列约束的 η。 -/ def PrimeMvPolyCond : Prop := ∀ (p : ℕ) [Fact p.Prime] (S ν κ : Type) [CommRing S] [Fintype ν] [Fintype κ] [DecidableEq κ]
  (Φ : WVD.MulSubgroups S) (m c t : ℕ) (N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)), Monotone Φ.F →
  (∀ i a, WVD.AnalyticAtH Φ c m ((N i).coeff a)) →
  (∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l)) →
    ∃ η : Pt p ν (psIdl S fun _ : κ => m + 1), ∀ i, ∀ j ≤ m,
      (η i).coeff j ∈ smDep3 p _ S 1 ((p : ℝ) ^ j / p ^ m) ∧
      (∀ J, ((η i).coeff j).coeff J ∈ Φ.F (2 * c * ∑ k, (domDeg p J k : ℤ))) ∧
      (η i - eval₂ (WittVector.map C) (Sum.elim η (aevalId p _ S)) (N i)).coeff j ∈ smDep3 p _ S 1 t
/-- 要求存在 θ' 使 g.eval θ' = 0。 -/ def PolyMonicCond_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [CharP A p] (n : ℕ)
  (g : Polynomial (WittVector p A)) (θ : WittVector p A), 0 < n → rowAux n (g.eval θ) 0 →
  IsUnit (((Polynomial.derivative g).eval θ).coeff 0) → ∃ θ', g.eval θ' = 0 ∧ rowAux n θ' θ
/-- 要求存在满足所列约束的 R'。 -/ def PrimeCharPCond_8 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K ζ : Type) [Field K] [CharP K p] [Fintype ζ] (n k : ℕ)
  (R : MatCoeffCarrier K n ζ), 0 < n → R ∈ smDep p _ K 1 k → ∃ R' : MatCoeffCarrier K n (Option ζ), R' ∈ smDep2 p _ K 1 (n * k : ℕ) ∧
    ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : Pt p ζ S),
      ev K _ (fun o : Option ζ => o.elim 1 y * x) R' = (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R
/-- 要求存在满足条件的自然数 N。 -/ def ModelIdealCond_17 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : BinGauss γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
  AevalCondIsUnitCond 𝓜 I → AevalCondIsUnitCond_2 𝓜 I → ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n t : ℕ)
    (c : γ → WittVector p K), 0 < n → AevalCond_2 I c → ∃ ρ : Pt p Φ (psIdl (MatCoeffCarrier K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧ ∀ J, ((ρ f).coeff j).coeff J ∈ smDep p _ K 1 (N * idlEqP p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : Pt p (Fin s) A) (Θ : WittVector p A) (v : Pt p Φ A),
        IsPointAux 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : ProjH fun _ : Fin s => n, t ≤ idlEqP p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (carrierA : WittVector p A) (v' : Pt p Φ A),
          IsPointAux 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) carrierA v' ∧ ∀ f, rowAux n (v' f) (v f *
            (1 + WittVector.map (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f)))
/-- 要求存在满足条件的自然数 D'。 -/ def ModelIdealCond_3 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : BinGauss γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
  AevalCondIsUnitCond 𝓜 I → AevalCondIsUnitCond_2 𝓜 I → ∀ n t : ℕ, 0 < n → ∃ D' : ℕ, ∀ (p : ℕ) [Fact p.Prime]
    (c : γ → WittVector p (ResGeo.PFC p)), AevalCond_2 I c → ∀ (κ : FrameTopSideSideData Φ B s) (l E k : ℕ) Q R,
    R ∈ smDep p _ _ 1 k → κ.FpDual 𝓜 l E p n c Q R → ∀ J, idlEqP p 1 J ≤ t →
      ∃ R', R' ∈ smDep p _ _ 1 (k + D' : ℕ) ∧ κ.FpDual 𝓜 l (E + D') p n c (D p _ J Q) R'
/-- 要求存在满足条件的自然数 e。 -/ def PrimeCharPCond_174 : Prop := ∀ s n k : ℕ, 0 < n → ∃ e : ℕ, ∀ (p : ℕ) [Fact p.Prime], e < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : MatCoeffCarrier K n (Fin s)), Q ≠ 0 → Q ∈ smDep p _ K 1 k →
    ∃ (m : ℕ) (J : Fin m → ProjH fun _ : Fin s => n) (A : Fin m → MatCoeffCarrier K n (Fin s)) (h : MvPolynomial (Fin s) K),
      h ≠ 0 ∧ h.totalDegree ≤ e ∧ grpOver p _ K h = ∑ i, A i * D p K (J i) Q ∧
      ∀ i, idlEqP p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ smDep p _ K 1 e
/-- 要求存在满足条件的自然数 D'。 -/ def ModelIdealCond_6 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : BinGauss γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
  AevalCondIsUnitCond 𝓜 I → AevalCondIsUnitCond_2 𝓜 I → ∀ n : ℕ, 0 < n → ∃ D' : ℕ, ∀ k a : ℕ, ∃ e : ℕ, ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ c : γ → WittVector p (ResGeo.PFC p), AevalCond_2 I c → ∀ Q₀ : MatCoeffCarrier (ResGeo.PFC p) n (Fin s), Q₀ ≠ 0 →
    Q₀ ∈ smDep p _ _ 1 k → ∃ (m : ℕ) (Q A : Fin m → MatCoeffCarrier (ResGeo.PFC p) n (Fin s))
      (h : MvPolynomial (Fin s) (ResGeo.PFC p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ grpOver p _ _ h = ∑ i, A i * Q i ∧
      ∀ i, A i ∈ smDep p _ _ 1 e ∧ ∀ (κ : FrameTopSideSideData Φ B s) (l E : ℕ) R₀, R₀ ∈ smDep p _ _ 1 k → κ.FpDual 𝓜 l E p n c Q₀ R₀ →
        ∃ R, R ∈ smDep p _ _ 1 e ∧ FrameTopSideSideData.FpDual 𝓜 { κ with N := a * κ.N } (a * l) (a * E + D') p n c (Q i) R
/-- 规定条件 PrimeCharPCond_8。 -/ def ArithTaylorExpansionCond : Prop := BallEtaleSizedIteratesData → PrimeCharPCond_8
/-- 规定条件 ModelIdealCond_17。 -/ def ArithTaylorExpansionCond_3 : Prop := PrimeMvPolyCond → PolyMonicCond_2 → ModelIdealCond_17
/-- 规定条件 ModelIdealCond_3。 -/ def ArithTaylorExpansionCond_2 : Prop := ModelIdealCond_17 → PrimeCharPCond_8 → ModelIdealCond_3
/-- 规定条件 PrimeCharPCond_174。 -/ def ArithTaylorExpansionCond_5 : Prop := PrimeCharPCond_8 → PrimeCharPCond_174
/-- 规定条件 ModelIdealCond_6。 -/ def ArithTaylorExpansionCond_4 : Prop := ModelIdealCond_3 → PrimeCharPCond_174 → ModelIdealCond_6
/-- 由 family 推出 ModelIdealCond_6。 -/ theorem familyTaylor (hGGIndepHspanHsize : BallEtaleSizedIteratesData) (fixed : PrimeMvPolyCond) (lift : PolyMonicCond_2) (clear : ArithTaylorExpansionCond)
    (wittVector_9 : ArithTaylorExpansionCond_3) (taylor : ArithTaylorExpansionCond_2) (arithmeticEffectiveForm_2 : ArithTaylorExpansionCond_5) (family : ArithTaylorExpansionCond_4) :
    ModelIdealCond_6 := family (taylor (wittVector_9 fixed lift) (clear hGGIndepHspanHsize)) (arithmeticEffectiveForm_2 (clear hGGIndepHspanHsize))
end Arithmetic.V.WittTaylorExpansion
end
end

/- P.M49831 -/
section
noncomputable section
namespace Arithmetic.V.FinitePlaceCoreTheory
open APF APF.PPM.WCP NumberField Module AbcStatement
open Arithmetic.submoduleMatrix.Core (BinGauss)
/-- 要求存在 Q 使 Q ≠ 0。 -/ def PrimeWittVectorCond_4 {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (𝒞 : Set (FrameTopSideSideData Φ B s)) (l D n k p₀ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ c : γ → WittVector p (ResGeo.PFC p), AevalCond_2 I c →
    ∃ Q : psIdl (ResGeo.PFC p) fun _ : Fin s => n, Q ≠ 0 ∧ Q ∈ smDep p _ _ 1 k ∧
      ∀ κ ∈ 𝒞, ∃ R, R ∈ smDep p _ _ 1 k ∧ κ.FpDual 𝓜 l D p n c Q R
/-- 要求存在 D 等，使所列约束同时成立。 -/ def ModelIdealCond_10 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : BinGauss γ s Φ B), 0 < s →
  ∃ D c : ℕ, ∀ l : ℕ, ∃ n W k : ℕ, 0 < n ∧ ∀ (A : ℕ) (I : Ideal (MvPolynomial γ ℤ)), AevalCondIsUnitCond 𝓜 I →
    PrimeWittVectorCond_4 𝓜 I {κ | κ.NatAbsMin l c W A} l D n k (max k A)
/-- 要求存在满足条件的自然数 e。 -/ def ModelIdealCond_15 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : BinGauss γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    AevalCondIsUnitCond 𝓜 I → AevalCondIsUnitCond_2 𝓜 I → ∀ n k : ℕ, 0 < n → ∀ C : ℝ, ∃ e : ℕ,
    ∀ (𝒞 : Set (FrameTopSideSideData Φ B s)) (l D p₀ d : ℕ) (C' : ℝ), 𝒞.Finite → PrimeWittVectorCond_4 𝓜 I 𝒞 l D n k p₀ →
    ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
          (a : InfinitePlace F → FrameTopSideSideData Φ B s) (b : FinitePlace F → FrameTopSideSideData Φ B s),
          1 + Real.log |(discr F : ℝ)| ≤ ρ * J → AevalCond_2 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
          (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → derivationAux_2 c t 𝓜.dl ≠ 0 → evalDerivation c t ϑ 𝓜.W = 0 →
          (∀ f, derivationAux_2 c t 𝓜.dl * v f = evalDerivation c t ϑ (𝓜.el f)) →
          (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).tower 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).tower 𝓜 v u i) ≤ 1) →
          d * J ≤ infinitePlaceMult_2 (fun κ : FrameTopSideSideData Φ B s => κ.mvP4 𝓜 l D v u) a b → MvPolyAevalCond_2 e (r * J) t
/-- 规定条件 ModelIdealCond_10。 -/ def PrimeArithCond : Prop := ModelIdealCond_11 → ModelIdealCond_5 →
  (∀ (p : ℕ) [Fact p.Prime], Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.WittVectorCardCond p (ResGeo.PFC p)) → ModelIdealCond_10
/-- 规定条件 ModelIdealCond_15。 -/ def TaylorExpansionCond_4 : Prop :=
  WittTaylorExpansion.ModelIdealCond_6 → ModelTowerConstantsCond → NumFieldInfinitePlaceCond_4 → (IdealMvPolyCond_21 fun _ => True) → ModelIdealCond_15
/-- 规定条件 ModelIdealCond_9 Set.univ。 -/ def UnivCond_7 : Prop := ModelIdealCond_10 → ModelIdealCond_15 → SideCond_3 → ModelNumFieldCond → ModelIdealCond_9 Set.univ
/-- 证明条件 SideCondFramesCond。 -/ theorem productGate (primeSubmodMatrix : ∀ (p : ℕ) [Fact p.Prime], Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.WittVectorCardCond p (ResGeo.PFC p))
    (family : WittTaylorExpansion.ModelIdealCond_6) (existsMvPolyAeval_3 : ModelIdealCond_11) (mvPolyAux_49 : ModelIdealCond_5) (cover : ModelTowerConstantsCond)
    (finite : SideCond_3) (sizes : NumFieldInfinitePlaceCond_4) (values : NumFieldFinitePlaceCond_10) (below : NumFieldFinitePlaceCond_29) (loc : ModelAbsValCond)
    (height : NumFieldLogCond_9) (valE2 : SideCond) (choice : SideCond_2) (fmA : PrimeArithCond)
    (formula : TaylorExpansionCond_4) (gate : UnivCond_7) : SideCondFramesCond := fun product =>
  gate (fmA existsMvPolyAeval_3 mvPolyAux_49 primeSubmodMatrix) (formula family cover sizes product) finite
    (choice sizes values (valE2 below) loc height)
end Arithmetic.V.FinitePlaceCoreTheory
end
end

/- P.M04412 -/
section
noncomputable section
namespace Arithmetic.V.EffectiveForm.MatFld
open APF APF.PPM.WCP NumberField Module AbcStatement Arithmetic.V.UniformlyEncardCond Arithmetic.V.FinitePlaceCoreTheory Arithmetic.V.WittTaylorExpansion
open Arithmetic.submoduleMatrix.Core (BinGauss rowAux)
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier BallEtaleSizedIteratesData)
open Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition (GenFrRootJacData)
open Fintype (card)
variable (G : ℕ → ℕ)
section Covers
open Polynomial
/-- 要求存在满足所列约束的 c'。 -/ def PrimeCharPCond_120 : Prop := ∀ N c n : ℕ, ∃ c' ≤ G (N + c + n), ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
  (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S)
  (u : S), g.natDegree ≤ N → (∀ k, OfEquivEquivCond p K n x c (g.coeff k)) → g.eval θ = 0 →
    u * ((derivative g).eval θ).coeff 0 = 1 → OfEquivEquivCond p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
    OfEquivEquivCond p K n x c (WittVector.teichmuller p u) → OfEquivEquivCond p K n x c' θ
/-- 要求存在 E 等，使所列约束同时成立。 -/ def PrimeCharPCond_122 : Prop := ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + n + k) ∧ 0 < E ∧
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p] (η ζ Ω : Type) [Field Ω] [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
  (Z : Fin N → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η) (R : psIdl K fun _ : ζ => n) (y : Ω),
    (∀ i, (expBd ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
    (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) → R ∈ smDep p _ K 1 k → (∀ i, y = ev K _ (Z i) R) →
    (∑ i, expBd ε i ^ E).coeff 0 ^ p ^ (n - 1) * y ∈ submodAux_17 p K n x k'
/-- 要求存在 τ 使 BddDegA (G (N + E)) τ。 -/ def MvPolyBddDegreeCond_5 : Prop := ∀ N E : ℕ, ∃ τ : MvPolynomial (Fin N) ℤ, BddDegA (G (N + E)) τ ∧ MvPolyAevalCond_6 E τ
/-- 要求存在 ℬ 使 BddDegreeCond_2 (G g) ℬ。 -/ def MvPolyNatDegreeCond : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (M g : ℕ)
  (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ), M + card ζ + card φ ≤ g → BddDegreeCond_2 g 𝒜 → BddDegA g τ →
    ∃ ℬ, BddDegreeCond_2 (G g) ℬ ∧ ElimInrH 𝒜 M τ ℬ
/-- 要求存在 E 等，使所列约束同时成立。 -/ def IdealMvPolyCond_40 : Prop := ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + n + k) ∧ 0 < E ∧ k ≤ k' ∧
  ∀ (γ σ ν ζ φ : Type) (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) τ ℬ, 𝒜.W.natDegree = N →
    (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) → 𝒜.CharZeroMvPolyCond_2 I → MvPolyAevalCond_6 E τ → ElimInrH 𝒜 M τ ℬ →
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (ResGeo.PFC p)) f Q₀, AevalCond_2 I c → IsAlgClosedSubfieldCond 𝒜 p n k c f Q₀ →
      ∃ R' ∈ smDep p _ (ResGeo.PFC p) 1 k', ℬ.FpDual p n c f Q₀ R'
/-- 规定 NumFieldInfinitePlaceCond_3 的适用条件。 -/ def IdealMvPolyCond_9 : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ))
  (M E : ℕ) τ ℬ (d e : ℕ) (δ C r ρ : ℝ), 0 < E → 𝒜.CharZeroMvPolyCond_2 I → MvPolyAevalCond_6 E τ → ElimInrH 𝒜 M τ ℬ →
    NumFieldInfinitePlaceCond_3 ℬ I d e δ C r ρ → NumFieldInfinitePlaceCond_3 𝒜 I d e δ C r ρ
end Covers
open MvPolynomial
/-- 要求存在满足所列约束的 N。 -/ def ModelIdealCond : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : BinGauss γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), AevalCondIsUnitCond 𝓜 I → AevalCondIsUnitCond_2 𝓜 I → CardBddDegreeCond g 𝓜 → ∃ N ≤ G g,
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n t : ℕ)
    (c : γ → WittVector p K), 0 < n → AevalCond_2 I c → ∃ ρ : Pt p Φ (psIdl (MatCoeffCarrier K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧ ∀ J, ((ρ f).coeff j).coeff J ∈ smDep p _ K 1 (N * idlEqP p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : Pt p (Fin s) A) (Θ : WittVector p A) (v : Pt p Φ A),
        IsPointAux 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : ProjH fun _ : Fin s => n, t ≤ idlEqP p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (carrierA : WittVector p A) (v' : Pt p Φ A),
          IsPointAux 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) carrierA v' ∧ ∀ f, rowAux n (v' f) (v f *
            (1 + WittVector.map (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f)))
/-- 要求存在满足所列约束的 D'。 -/ def ModelIdealCond_18 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : BinGauss γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), AevalCondIsUnitCond 𝓜 I → AevalCondIsUnitCond_2 𝓜 I → CardBddDegreeCond g 𝓜 →
  ∀ n t : ℕ, 0 < n → ∃ D' ≤ G (g + n + t), ∀ (p : ℕ) [Fact p.Prime]
    (c : γ → WittVector p (ResGeo.PFC p)), AevalCond_2 I c → ∀ (κ : FrameTopSideSideData Φ B s) (l E k : ℕ) Q R,
    R ∈ smDep p _ _ 1 k → κ.FpDual 𝓜 l E p n c Q R → ∀ J, idlEqP p 1 J ≤ t →
      ∃ R', R' ∈ smDep p _ _ 1 (k + D' : ℕ) ∧ κ.FpDual 𝓜 l (E + D') p n c (D p _ J Q) R'
/-- 要求存在满足所列约束的 e。 -/ def PrimeCharPCond_130 : Prop := ∀ s n k : ℕ, 0 < n → ∃ e ≤ G (s + n + k), ∀ (p : ℕ) [Fact p.Prime], e < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : MatCoeffCarrier K n (Fin s)), Q ≠ 0 → Q ∈ smDep p _ K 1 k →
    ∃ (m : ℕ) (J : Fin m → ProjH fun _ : Fin s => n) (A : Fin m → MatCoeffCarrier K n (Fin s)) (h : MvPolynomial (Fin s) K),
      h ≠ 0 ∧ h.totalDegree ≤ e ∧ grpOver p _ K h = ∑ i, A i * D p K (J i) Q ∧
      ∀ i, idlEqP p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ smDep p _ K 1 e
/-- 要求存在满足所列约束的 D'。 -/ def ModelIdealCond_12 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : BinGauss γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), AevalCondIsUnitCond 𝓜 I → AevalCondIsUnitCond_2 𝓜 I → CardBddDegreeCond g 𝓜 →
  ∀ n : ℕ, 0 < n → ∃ D' ≤ G (g + n), ∀ k a : ℕ, ∃ e ≤ G (g + n + k + a), ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ c : γ → WittVector p (ResGeo.PFC p), AevalCond_2 I c → ∀ Q₀ : MatCoeffCarrier (ResGeo.PFC p) n (Fin s), Q₀ ≠ 0 →
    Q₀ ∈ smDep p _ _ 1 k → ∃ (m : ℕ) (Q A : Fin m → MatCoeffCarrier (ResGeo.PFC p) n (Fin s))
      (h : MvPolynomial (Fin s) (ResGeo.PFC p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ grpOver p _ _ h = ∑ i, A i * Q i ∧
      ∀ i, A i ∈ smDep p _ _ 1 e ∧ ∀ (κ : FrameTopSideSideData Φ B s) (l E : ℕ) R₀, R₀ ∈ smDep p _ _ 1 k → κ.FpDual 𝓜 l E p n c Q₀ R₀ →
        ∃ R, R ∈ smDep p _ _ 1 e ∧ FrameTopSideSideData.FpDual 𝓜 { κ with N := a * κ.N } (a * l) (a * E + D') p n c (Q i) R
/-- 要求存在 g 等，使所列约束同时成立。 -/ def ModelIdealCond_16 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : BinGauss γ s Φ B)
  (g₀ : ℕ), CardBddDegreeCond g₀ 𝓜 → ∃ g ρ : ℕ, g + ρ ≤ G g₀ ∧ ∀ I : Ideal (MvPolynomial γ ℤ), AevalCondIsUnitCond 𝓜 I →
    ∀ (Λ : Type) [CommRing Λ] (c : γ → Λ), AevalCond_2 I c →
    ∃ (𝒜 : Type) (_ : CommRing 𝒜) (_ : Algebra Λ 𝒜) (M : GenFrRootJacData Λ 𝒜 s g ρ Φ B), RootGenCond 𝓜 c M
/-- 规定所列各项和条件。 -/ def NatAbsCond (g : ℕ) {Φ B : Type} {s : ℕ} (κ : FrameTopSideSideData Φ B s) : Prop := (∀ i, (κ.e i).natAbs ≤ g) ∧ κ.ε + κ.N ≤ g
/-- 要求存在 𝒜 使 BddDegreeCond_2 (G g) 𝒜。 -/ def ModelCardCond_2 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : BinGauss γ s Φ B)
  (φ : Type) [Fintype φ] (κ : φ → FrameTopSideSideData Φ B s) (l D g : ℕ), CardBddDegreeCond g 𝓜 → l + D + card φ ≤ g →
  (∀ f, NatAbsCond g (κ f)) → ∃ 𝒜 : UniformlyEncardCond γ (Fin s ⊕ Bool) (TowerConstsAux Φ s) φ, BddDegreeCond_2 (G g) 𝒜 ∧
    (∀ I, AevalCondIsUnitCond 𝓜 I → 𝒜.CharZeroMvPolyCond_2 I) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (ResGeo.PFC p)) (f : φ) Q R,
      (κ f).FpDual 𝓜 l D p n c Q R → 𝒜.FpDual p n c f Q R) ∧
    ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ),
      derivationAux_2 c t 𝓜.dl ≠ 0 → evalDerivation c t ϑ 𝓜.W = 0 → (∀ f, derivationAux_2 c t 𝓜.dl * v f = evalDerivation c t ϑ (𝓜.el f)) →
      let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
      derivationAux_2 c x 𝒜.D ≠ 0 ∧ evalDerivation c x ϑ 𝒜.W = 0 ∧
        (∀ f i, evalDerivation c x ϑ (𝒜.z f i) / derivationAux_2 c x 𝒜.D = (κ f).tower 𝓜 v u i) ∧
        ∀ f, evalDerivation c x ϑ (𝒜.β f) / derivationAux_2 c x 𝒜.D = (κ f).mvP4 𝓜 l D v u
/-- 规定所列各项基数条件。 -/ def CardNcardCond : Prop := ∀ (Φ B : Type) [Fintype Φ] [Fintype B] (s g : ℕ), s + card Φ + card B ≤ g →
  {κ : FrameTopSideSideData Φ B s | NatAbsCond g κ}.Finite ∧ {κ : FrameTopSideSideData Φ B s | NatAbsCond g κ}.ncard ≤ G g
/-- 要求存在 D 等，使所列约束同时成立。 -/ def ModelIdealCond_14 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : BinGauss γ s Φ B) (g : ℕ),
  0 < s → CardBddDegreeCond g 𝓜 → ∃ D c : ℕ, D + c ≤ G g ∧ ∀ l : ℕ, ∃ n W k : ℕ, n + W + k ≤ G (g + l) ∧ 0 < n ∧
    ∀ (A : ℕ) (I : Ideal (MvPolynomial γ ℤ)), AevalCondIsUnitCond 𝓜 I →
      PrimeWittVectorCond_4 𝓜 I {κ | κ.NatAbsMin l c W A} l D n k (max k A)
/-- 要求存在满足所列约束的 e。 -/ def ModelIdealCond_13 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : BinGauss γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (n k g : ℕ) (C : ℝ), AevalCondIsUnitCond 𝓜 I → AevalCondIsUnitCond_2 𝓜 I → CardBddDegreeCond g 𝓜 → 0 < n → n + k ≤ g → C ≤ g →
    ∃ e ≤ G g, ∀ (𝒞 : Set (FrameTopSideSideData Φ B s)) (l D p₀ d g' : ℕ) (C' r : ℝ), g + l + D + p₀ + d ≤ g' → C' ≤ g' →
    1 ≤ g' * r → (∀ κ ∈ 𝒞, NatAbsCond g' κ) → PrimeWittVectorCond_4 𝓜 I 𝒞 l D n k p₀ → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
          (a : InfinitePlace F → FrameTopSideSideData Φ B s) (b : FinitePlace F → FrameTopSideSideData Φ B s),
          1 + Real.log |(discr F : ℝ)| ≤ ρ * J → AevalCond_2 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
          (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → derivationAux_2 c t 𝓜.dl ≠ 0 → evalDerivation c t ϑ 𝓜.W = 0 →
          (∀ f, derivationAux_2 c t 𝓜.dl * v f = evalDerivation c t ϑ (𝓜.el f)) →
          (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).tower 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).tower 𝓜 v u i) ≤ 1) →
          d * J ≤ infinitePlaceMult_2 (fun κ : FrameTopSideSideData Φ B s => κ.mvP4 𝓜 l D v u) a b → MvPolyAevalCond_2 e (r * J) t
/-- 规定条件 PrimeCharPCond_120 G'。 -/ def LiftCond_78 : Prop := ∀ G G', ClosedCondDimCond 1 G G' → PrimeCharPCond_120 G'
/-- 规定条件 PrimeCharPCond_122 G'。 -/ def LiftCond_83 : Prop := ∀ G G', Lift G G' → PrimeCharPCond_120 G → PrimeCharPCond_122 G'
/-- 规定条件 MvPolyBddDegreeCond_5 G'。 -/ def LiftCond_57 : Prop := ∀ G G', ClosedCondDimCond 1 G G' → MvPolyBddDegreeCond_5 G'
/-- 规定条件 MvPolyNatDegreeCond G'。 -/ def LiftCond_55 : Prop := ∀ G G', Lift G G' → MvPolyNatDegreeCond G'
/-- 规定条件 IdealMvPolyCond_40 G'。 -/ def LiftCond_60 : Prop := PrimeWittVectorCond → ∀ G G', Lift G G' → PrimeCharPCond_122 G → IdealMvPolyCond_40 G'
/-- 规定 IdealMvPolyCond_22 的适用条件。 -/ def LiftCond_8 : Prop := IdealMvPolyCond_9 → ∀ G G', Lift G G' → MvPolyBddDegreeCond_5 G → MvPolyNatDegreeCond G →
  IdealMvPolyCond_40 G → IdealMvPolyCond_22 G (· = 1) → IdealMvPolyCond_22 G' fun _ => True
/-- 规定条件 ModelIdealCond G'。 -/ def LiftCond_95 : Prop := PrimeMvPolyCond → PolyMonicCond_2 → ∀ G G', Lift G G' → ModelIdealCond G'
/-- 规定条件 ModelIdealCond_18 G'。 -/ def LiftCond_93 : Prop := PrimeCharPCond_8 → ∀ G G', Lift G G' → ModelIdealCond G → ModelIdealCond_18 G'
/-- 规定条件 PrimeCharPCond_130 G'。 -/ def LiftFacCond : Prop := PrimeCharPCond_8 → ∀ G G', ClosedCondDimCond 1 G G' → PrimeCharPCond_130 G'
/-- 规定条件 ModelIdealCond_12 G'。 -/ def LiftPrimeCond_4 : Prop := ∀ G G', Lift G G' → ModelIdealCond_18 G → PrimeCharPCond_130 G → ModelIdealCond_12 G'
/-- 规定条件 ModelIdealCond_16 G'。 -/ def LiftPrimeCond_2 : Prop := ∀ G G', Lift G G' → ModelIdealCond_16 G'
/-- 规定条件 ModelCardCond_2 G'。 -/ def LiftPrimeCond_3 : Prop := ∀ G G', Lift G G' → ModelCardCond_2 G'
/-- 规定条件 CardNcardCond G'。 -/ def LiftPrimeCond : Prop := ∀ G G', Lift G G' → CardNcardCond G'
/-- 规定条件 ModelIdealCond_14 G'。 -/ def PrimeSubmodMatrixCond : Prop := ModelIdealCond_5 → (∀ (p : ℕ) [Fact p.Prime], submoduleMatrix.SubgroupCoreConditionCondition.WittVectorCardCond p (ResGeo.PFC p)) →
  ∀ G G', Lift G G' → ModelIdealCond_16 G → ModelIdealCond_14 G'
/-- 规定条件 ModelIdealCond_13 G'。 -/ def LiftCond_31 : Prop := ∀ G G', Lift G G' → ModelIdealCond_12 G → ModelCardCond_2 G → CardNcardCond G →
  (IdealMvPolyCond_22 G fun _ => True) → ModelIdealCond_13 G'
/-- 规定条件 ModelIdealCond_2 G'。 -/ def LiftCond_197 : Prop := ModelNumFieldCond → ∀ G G', Lift G G' → ModelIdealCond_14 G → ModelIdealCond_13 G →
  ModelIdealCond_2 G'
end Arithmetic.V.EffectiveForm.MatFld
end
end

/- P.M50403 -/
section
noncomputable section
namespace Arithmetic.LeadInlCarrier
open APF APF.PPM.WCP MvPolynomial NumberField Module AbcStatement V
open APF.ResGeo (PFC)
open Arithmetic.submoduleMatrix.Core (BinGauss)
/-- 取值为 β.coeff 0 ^ p ^ (n - 1) * ev (PFC p) _ z R。 -/ def mvPolyIteratedPreimage {p : ℕ} [Fact p.Prime] {n : ℕ} {ζ S : Type} [CommRing S] [Algebra (PFC p) S] (β : WittVector p S)
    (R : psIdl (PFC p) fun _ : ζ => n) (z : Pt p ζ S) : S := β.coeff 0 ^ p ^ (n - 1) * ev (PFC p) _ z R
/-- 要求存在 m 等，使所列约束同时成立。 -/ def PrimeWittVectorCond_39 {γ σ ν ζ φ : Type} (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : γ → WittVector p (PFC p), AevalCond_2 I c →
    ∃ (m : ℕ) (A : Fin m → psIdl (PFC p) fun _ : σ => n) (R : Fin m → φ → psIdl (PFC p) fun _ : ζ => n)
      (h : MvPolynomial σ (PFC p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ (∀ i, A i ∈ smDep p _ _ 1 k ∧ ∀ f, R i f ∈ smDep p _ _ 1 k) ∧
      ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PFC p) S] (x : Pt p (σ ⊕ ν) S) (Θ : WittVector p S)
        (β : φ → WittVector p S) (Z : φ → Pt p ζ S), let c' := fun g => WittVector.map (algebraMap (PFC p) S) (c g)
        (derivationAux_2 c' x 𝒜.D).coeff 0 ≠ 0 → evalDerivation c' x Θ 𝒜.W = 0 →
        (∀ f i, derivationAux_2 c' x 𝒜.D * Z f i = evalDerivation c' x Θ (𝒜.z f i)) →
        (∀ f, derivationAux_2 c' x 𝒜.D * β f = evalDerivation c' x Θ (𝒜.β f)) →
        ∃ q : Fin m → S, (∀ i f, q i = mvPolyIteratedPreimage (β f) (R i f) (Z f)) ∧
          ev (PFC p) _ (fun l => x (.inl l)) (grpOver p (fun _ : σ => n) _ h) =
            ∑ i, ev (PFC p) _ (fun l => x (.inl l)) (A i) * q i
/-- 规定 NumFieldInfinitePlaceCond_17 的适用条件。 -/ def IdealMvPolyCond_113 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d : ℕ), q 𝒜.W.natDegree → 0 < n → 𝒜.CharZeroMvPolyCond_2 I → PrimeWittVectorCond_39 𝒜 I n k e →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, 𝒜.NumFieldInfinitePlaceCond_17 I d e δ C
/-- 规定条件 IdealMvPolyCond_113 (· = 1)。 -/ def ArithCond_636 : Prop := ArithCond_64 → IdealMvPolyCond_113 (· = 1)
/-- 规定 IdealMvPolyCond_113 的适用条件。 -/ def ArithCond_654 : Prop := IdealMvPolyCond_113 (· = 1) → IdealMvPolyCond_113 fun _ => True
/-- 规定 ev (PFC p) _ v Q = 0。 -/ def ModelIdealCond_21 : Prop := ∀ (γ Φ B : Type) (s : ℕ) (𝓜 : BinGauss γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)), AevalCondIsUnitCond 𝓜 I →
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (PFC p)) (Q : psIdl (PFC p) fun _ : Φ => n), AevalCond_2 I c →
    (∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PFC p) S] T Θ (v : Pt p Φ S),
      WittTaylorExpansion.IsPointAux 𝓜 (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) T Θ v → ev (PFC p) _ v Q = 0) →
    ∀ (S : Type) [CommRing S] [Algebra (PFC p) S] T Θ (v : Pt p Φ S),
      WittTaylorExpansion.IsPointAux 𝓜 (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) T Θ v → ev (PFC p) _ v Q = 0
/-- 要求存在 m 等，使所列约束同时成立。 -/ def SubfieldSubmodDepCond {γ Φ B ψ ζ : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) (β : ψ → Φ) (z : ψ → ζ → Option Φ)
    (p : ℕ) [Fact p.Prime] (n k : ℕ) (c : γ → WittVector p (PFC p)) : Prop :=
  ∃ (m : ℕ) (R : Fin m → ψ → psIdl (PFC p) fun _ : ζ => n), (∀ i f, R i f ∈ smDep p _ _ 1 k) ∧
    ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PFC p) S] T Θ (v : Pt p Φ S),
      WittTaylorExpansion.IsPointAux 𝓜 (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) T Θ v →
      ∃ q : Fin m → S, (∀ i f, q i = mvPolyIteratedPreimage (v (β f)) (R i f) fun j => (z f j).elim 0 v) ∧
        (Function.Injective (ev (PFC p) (fun _ : Fin s => n) T) → q ≠ 0)
/-- 要求存在满足条件的自然数 D'。 -/ def MatrixFormIsSectionFormData : Prop := ∀ (γ Φ B ψ ζ : Type) [Fintype Φ] [Fintype ψ] [Nonempty ψ] [Fintype ζ] (s : ℕ)
  (𝓜 : BinGauss γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) (β : ψ → Φ) (z : ψ → ζ → Option Φ) (n : ℕ),
  AevalCondIsUnitCond 𝓜 I → AevalCondIsUnitCond_2 𝓜 I → 0 < n → ∃ D' : ℕ, ∀ k a : ℕ, ∃ e : ℕ, ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ c : γ → WittVector p (PFC p), AevalCond_2 I c → SubfieldSubmodDepCond 𝓜 β z p n k c →
      ∃ (m : ℕ) (A : Fin m → psIdl (PFC p) fun _ : Fin s => n) (R : Fin m → ψ × Φ → psIdl (PFC p) fun _ : ζ ⊕ Option Φ => n)
        (h : MvPolynomial (Fin s) (PFC p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧
        (∀ i, A i ∈ smDep p _ _ 1 e ∧ ∀ f, R i f ∈ smDep p _ _ 1 e) ∧
        ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PFC p) S] T Θ (v : Pt p Φ S),
          WittTaylorExpansion.IsPointAux 𝓜 (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) T Θ v →
          ∃ q : Fin m → S, (∀ i f, q i = mvPolyIteratedPreimage (v (β f.1) ^ a * v f.2 ^ D') (R i f)
              (Sum.elim (fun j => (z f.1 j).elim 0 v) fun o => o.elim 1 v * v (𝓜.inv f.2))) ∧
            ev (PFC p) _ T (grpOver p (fun _ : Fin s => n) _ h) = ∑ i, ev (PFC p) _ T (A i) * q i
/-- 规定条件 MatrixFormIsSectionFormData。 -/ def TaylorExpansionCond_9 : Prop :=
  ModelIdealCond_21 → WittTaylorExpansion.ModelIdealCond_17 → WittTaylorExpansion.PrimeCharPCond_8 → WittTaylorExpansion.PrimeCharPCond_174 → MatrixFormIsSectionFormData
/-- 要求存在 S 等，使所列约束同时成立。 -/ def PrimeWittVectorCond_13 (X : FieldCharZeroCharZeroContractionData) {ψ ζ : Type} (β : ψ → X.K) (z : ψ → ζ → X.K) (n k : ℕ) : Prop :=
  ∃ (S G : Finset X.K), (∀ y ∈ S, y ∈ X.κ) ∧ ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : X.K → WittVector p (PFC p),
    ∃ (m : ℕ) (R : Fin m → ψ → psIdl (PFC p) fun _ : ζ => n), (∀ i f, R i f ∈ smDep p _ _ 1 k) ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (PFC p) Ω] (A : Subring X.K) (χ : A →+* WittVector p Ω)
        (hβ : ∀ f, β f ∈ A) (hz : ∀ f j, z f j ∈ A) (hT : ∀ i, X.T i ∈ A), (∀ y ∈ G, y ∈ A) →
        (∀ y ∈ S, ∃ hy : y ∈ A, χ ⟨y, hy⟩ = WittVector.map (algebraMap (PFC p) Ω) (c y)) →
        ∃ q : Fin m → Ω, (∀ i f, q i = mvPolyIteratedPreimage (χ ⟨β f, hβ f⟩) (R i f) fun j => χ ⟨z f j, hz f j⟩) ∧
          (Function.Injective (ev (PFC p) (fun _ : Fin X.s => n) fun i => χ ⟨X.T i, hT i⟩) → q ≠ 0)
/-- 要求存在 S 等，使所列约束同时成立。 -/ def NumFieldFinrankCond_183 : Prop := ∀ (X : FieldCharZeroCharZeroContractionData) (ψ ζ : Type) [Fintype ψ] [Fintype ζ] (β : ψ → X.K) (z : ψ → ζ → X.K)
  (n k : ℕ), 0 < n → (∀ f, β f ≠ 0) → PrimeWittVectorCond_13 X β z n k →
    ∃ S G : Finset X.K, (∀ y ∈ S, y ∈ X.κ) ∧ ∀ δ > (0 : ℝ), ∀ (C : ℝ) (d : ℕ), ∃ e : ℕ, ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (E : Type) [Field E] [NumberField E], finrank ℚ E = d → ∀ (y : PtA X.K E) (J : ℝ) (a : InfinitePlace E → ψ)
        (b : FinitePlace E → ψ), (∀ g ∈ G, g ∈ y.A) → 1 + Real.log |(discr E : ℝ)| ≤ ρ * J →
        (∀ g ∈ S, ht (y.val g) ≤ ρ * J) → (∀ g ∈ G, ht (y.val g) ≤ C * J) →
        (∀ (w : FinitePlace E) j, w (y.val (z (b w) j)) ≤ 1) → (∀ (w : InfinitePlace E) j, w (y.val (z (a w) j)) ≤ 1) →
        δ * J ≤ infinitePlaceMult_2 (fun f => y.val (β f)) a b → MvPolyAevalCond_2 e (r * J) fun i => y.val (X.T i)
/-- 要求存在 Φ 等，使所列约束同时成立。 -/ def IntermediateFieldAdjoinCond_21 : Prop := ∀ (X : FieldCharZeroCharZeroContractionData) (γ : Type) (c : γ → X.K) (G : Finset X.K), 0 < X.s →
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : BinGauss γ X.s Φ Unit) (ϑ : X.K)
    (v : Φ → X.K) (A : Subring X.K) (hc : ∀ j, c j ∈ A) (hvAux : ∀ f, v f ∈ A),
    AevalCondIsUnitCond 𝓜 (MvPolyPolyRootClsData.evalEqZero_4 c) ∧ AevalCondIsUnitCond_2 𝓜 (MvPolyPolyRootClsData.evalEqZero_4 c) ∧ WittTaylorExpansion.IsPointAux 𝓜 c X.T ϑ v ∧
    (∀ g ∈ G, g = 0 ∨ ∃ f, v f = g) ∧
    ∀ (S : Type) [CommRing S] (c' : γ → S) T Θ (v' : Φ → S), AevalCond_2 (MvPolyPolyRootClsData.evalEqZero_4 c) c' →
      WittTaylorExpansion.IsPointAux 𝓜 c' T Θ v' → ∃ χ : A →+* S, (∀ j, χ ⟨c j, hc j⟩ = c' j) ∧ ∀ f, χ ⟨v f, hvAux f⟩ = v' f
/-- 规定条件 NumFieldFinrankCond_183。 -/ def ArithCond_668 : Prop :=
  IntermediateFieldAdjoinCond_21 → MatrixFormIsSectionFormData → FinitePlaceCoreTheory.NumFieldInfinitePlaceCond_4 → (IdealMvPolyCond_113 fun _ => True) → NumFieldFinrankCond_183
end Arithmetic.LeadInlCarrier
end
end

/- P.M91911 -/
section
noncomputable section
namespace Arithmetic.V.EffectiveForm.MatFld
open APF Arithmetic.V Arithmetic.V.UniformlyEncardCond Polynomial NumberField
/-- 证明条件 IdealMvPolyCond_9。 -/ theorem etaleLamElim : IdealMvPolyCond_9 := by
  intro γ σ ν ζ φ 𝒜 I M E τ ℬ d e δ C r ρ hE etaleLam hτ hℬ hB F _ _ hd J c t ϑ a b hD hc hcJ htJ hValuePos_4
    hDne hW hβ hzf hzi hδ
  let t' : σ ⊕ Option ν → F := Sum.elim (fun l => t (.inl l)) fun o => o.elim ϑ fun l => t (.inr l)
  have ht't : t' ∘ Sum.map id some = t := by
    funext l
    cases l <;> rfl
  have hEvalDerivationEqZero : (𝒜.W.map (derivationAux_2 c t)).eval ϑ = 0 := by
    rw [eval_map]
    exact hW
  have hW' : (derivative (𝒜.W.map (derivationAux_2 c t))).eval ϑ ≠ 0 := by
    rw [derivative_map, eval_map]
    exact etaleLam F c t ϑ hc hDne hW
  have hN : 0 < 𝒜.W.natDegree := by
    rcases Nat.eq_zero_or_pos 𝒜.W.natDegree with h | h
    · have h1 := (Polynomial.Monic.natDegree_eq_zero 𝒜.monic).1 h
      rw [evalDerivation, h1, eval₂_one] at hW
      exact absurd hW one_ne_zero
    · exact h
  have hτ1 := mvPolyEqOne_2 hN hE hτ F
  have hBD : derivationAux_2 c t' ℬ.D ≠ 0 := by
    have h := hℬ.ne_zero F c t'
    dsimp only at h
    rw [ht't] at h
    refine h hDne hEvalDerivationEqZero hW' (fun f => ?_) (by rw [hτ1]; exact one_ne_zero)
    rw [eval_map]
    exact hβ f
  have hvAux := hℬ.values F c t' (isUnit_iff_ne_zero.2 hBD)
  dsimp only at hvAux
  rw [ht't] at hvAux
  simp only [show t' (.inr none) = ϑ from rfl] at hvAux
  obtain ⟨u, hu, -, hvAux⟩ := hvAux
  have hη : (𝒜.W.map (derivationAux_2 c t)).eval ϑ * u = 0 := by rw [hEvalDerivationEqZero, zero_mul]
  have hAD : derivationAux_2 c t 𝒜.D ≠ 0 := hDne
  have hDerivativeEq_6 : ∀ f, evalDerivation c t' 0 (ℬ.β f) / derivationAux_2 c t' ℬ.D =
      evalDerivation c t ϑ (𝒜.β f) / derivationAux_2 c t 𝒜.D := by
    intro f
    obtain ⟨-, hWittVectorEqEval, -⟩ := hvAux f
    have h := hWittVectorEqEval (evalDerivation c t' 0 (ℬ.β f) / derivationAux_2 c t' ℬ.D) (mul_div_cancel₀ _ hBD)
    rw [eq_div_iff hAD, mul_comm, h, eval_map]
    rfl
  have key : ∀ f (Z : Base 𝒜.W.natDegree M ζ → F),
      (∀ w, derivationAux_2 c t' ℬ.D * Z w = evalDerivation c t' 0 (ℬ.z f w)) →
      ∀ w, Z w = 0 ∨ Z w = 1 ∨ Z w = -1 ∨ ∃ i, Z w = evalDerivation c t ϑ (𝒜.z f i) / derivationAux_2 c t 𝒜.D := by
    intro f Z hZImpl
    obtain ⟨hLatticeEqBy, -, hCons⟩ := hvAux f
    obtain ⟨h1, h2, h3, h4⟩ := hCons Z hZImpl
    simp only [hη, neg_zero] at h1 h2 h3
    have hDerivationNeNeZero : ((𝒜.β f).map (derivationAux_2 c t)).eval ϑ ≠ 0 := hLatticeEqBy.ne_zero
    have hinl : ∀ j : Fin 𝒜.W.natDegree,
        Z (.inl j) = if (j : ℕ) + 1 = 𝒜.W.natDegree then -1 else 0 := by
      intro j
      have hj := j.isLt
      rw [h1 j]
      split_ifs with h
      · have e1 : 𝒜.W.natDegree - (j : ℕ) = 1 := by omega
        have e0 : 𝒜.W.natDegree - (j : ℕ) - 1 = 0 := by omega
        rw [e0, e1, hasseDeriv_one, pow_zero, pow_one, mul_one]
        linear_combination -hu
      · rw [zero_pow (by omega), mul_zero, zero_mul]
    intro w
    rcases w with j | ⟨_ | i, j⟩ | ⟨⟩
    · rw [hinl]
      split_ifs
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl rfl
    · have h := h3 j
      by_cases hj : (j : ℕ) = 0
      · rw [hj, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one] at h
        exact Or.inr (Or.inl (mul_left_cancel₀ hDerivationNeNeZero (h.trans (mul_one _).symm)))
      · rw [zero_pow hj, mul_zero] at h
        exact Or.inl ((mul_eq_zero.1 h).resolve_left hDerivationNeNeZero)
    · have h := h2 i j
      by_cases hj : (j : ℕ) = 0
      · rw [hj, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one] at h
        refine Or.inr (Or.inr (Or.inr ⟨i, ?_⟩))
        rw [eq_div_iff hAD, mul_comm, h, eval_map]
        rfl
      · rw [zero_pow hj, mul_zero] at h
        exact Or.inl ((mul_eq_zero.1 h).resolve_left hAD)
    · rw [show (fun j => Z (.inl j)) = _ from funext hinl, hτ1, one_mul] at h4
      exact Or.inr (Or.inl h4)
  have hZImpl : ∀ f w, derivationAux_2 c t' ℬ.D * (evalDerivation c t' 0 (ℬ.z f w) / derivationAux_2 c t' ℬ.D) =
      evalDerivation c t' 0 (ℬ.z f w) := fun f w => by field_simp
  have hRkE : AbcStatement.ht (0 : F) ≤ C * J := by
    have h0 : AbcStatement.ht (0 : F) = 0 := by simp [AbcStatement.ht, Height.logHeight₁_zero]
    have hn : 0 ≤ AbcStatement.ht ϑ := div_nonneg (Height.zero_le_logHeight₁ ϑ) (Nat.cast_nonneg _)
    rw [h0]
    exact hn.trans hValuePos_4
  refine hB F hd J c t' 0 a b hD hc hcJ ?_ hRkE hBD ?_ ?_ ?_ ?_ ?_
  · rintro (l | _ | l)
    exacts [htJ _, hValuePos_4, htJ _]
  · rw [evalDerivation, hℬ.trivial, eval₂_X]
  · intro f h0
    have h := hDerivativeEq_6 f
    rw [h0, zero_div] at h
    exact div_ne_zero (hβ f) hAD h.symm
  · intro w i
    exact oneBound_9 w (hzf w) (key (b w) _ (hZImpl (b w)) i)
  · intro v i
    exact oneBound_56 v (hzi v) (key (a v) _ (hZImpl (a v)) i)
  · rw [show (fun f => evalDerivation c t' 0 (ℬ.β f) / derivationAux_2 c t' ℬ.D) = _ from funext hDerivativeEq_6]
    exact hδ
end Arithmetic.V.EffectiveForm.MatFld
end
end

end
