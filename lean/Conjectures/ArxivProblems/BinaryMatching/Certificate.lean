import Conjectures.ArxivProblems.BinaryMatching.Pfaffian

/-
来源：GuillaumeBAUD-coder/open-math-agents，完整 BGS 证明；Apache-2.0。
变更：拆分模块、展开二元空间缩写、删除不符合平台静态规则的注释；数学内容保留。
-/
open scoped BigOperators

namespace OMA.BGS

theorem zz10 {s : ℕ} (hs : 2 ≤ s)
    (d : Fin (2 ^ (s - 1)) → BinarySpace s) (hd : ∀ i, d i ≠ 0)
    (hprop : ∀ S : Finset (Fin (2 ^ (s - 1))), S.Nonempty → S ≠ Finset.univ →
      Val2Ge S.card (Lcoeff (by omega : 1 ≤ s) d hd S))
    (huniv : Val2Eq (2 ^ (s - 1) - 1) (Lcoeff (by omega : 1 ≤ s) d hd Finset.univ)) :
    ∃ e : Fin (2 ^ (s - 1)) × Fin 2 ≃ BinarySpace s, ∀ i, e (i, 0) + e (i, 1) = d i := by
  let M := 2 ^ (s - 1)
  have hcard_eq : Fintype.card (Fin M × Fin 2) = Fintype.card (BinarySpace s) := by
    simp [M, BinarySpace, BinaryField, ZMod.card, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ s)]
  let e₀ : Fin M × Fin 2 ≃ BinarySpace s := Fintype.equivOfCardEq hcard_eq
  let hs1 : 1 ≤ s := by omega
  let A : Matrix (BinarySpace s) (BinarySpace s) (SqFreeRing (Fin M)) :=
    (J0Mat hs1).map (algebraMap ℚ (SqFreeRing (Fin M))) +
      ∑ i : Fin M, SqFreeRing.var i • (JMat d hd i).map (algebraMap ℚ (SqFreeRing (Fin M)))
  let X : Matrix (BinarySpace s) (BinarySpace s) (SqFreeRing (Fin M)) :=
    ∑ i : Fin M, SqFreeRing.var i • (BMat hs1 d hd i).map (algebraMap ℚ (SqFreeRing (Fin M)))
  let Λ : SqFreeRing (Fin M) :=
    (1 / 2 : ℚ) • ∑ m ∈ Finset.Icc 1 (Fintype.card (Fin M)),
      ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) • Matrix.trace (X ^ m)
  
  have hA_factor : A = (J0Mat hs1).map (algebraMap ℚ (SqFreeRing (Fin M))) * (1 + X) := by
    dsimp only [A, X]
    rw [Matrix.mul_add, Matrix.mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul]
    congr 1
    have hmul_map : (J0Mat hs1).map (algebraMap ℚ (SqFreeRing (Fin M))) *
        (BMat hs1 d hd i).map (algebraMap ℚ (SqFreeRing (Fin M))) =
        (J0Mat hs1 * BMat hs1 d hd i).map (algebraMap ℚ (SqFreeRing (Fin M))) := by
      ext x y; simp [Matrix.mul_apply, map_sum, map_mul]
    rw [hmul_map]
    congr 1
    rw [BMat, Matrix.mul_neg, ← Matrix.mul_assoc, J0Mat_mul_self hs1, Matrix.neg_mul,
      Matrix.one_mul, neg_neg]
  
  have hA_alt : (∀ x, A x x = 0) ∧ (∀ x y, A y x = -A x y) := by
    have h0 := zz1a (zz1f hs1)
    have hi : ∀ i, (∀ x, JMat d hd i x x = 0) ∧ (∀ x y, JMat d hd i y x = -JMat d hd i x y) :=
      fun i => zz1a (dot2_eta_self d hd i)
    constructor
    · intro x
      simp only [A, Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
        J0Mat, h0.1 x, map_zero, zero_add]
      refine Finset.sum_eq_zero fun i _ => by rw [(hi i).1 x, map_zero, smul_zero]
    · intro x y
      simp only [A, Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
        neg_add, ← Finset.sum_neg_distrib]
      congr 1
      · rw [J0Mat, h0.2 x y, map_neg]
      · refine Finset.sum_congr rfl fun i _ => by rw [(hi i).2 x y, map_neg, smul_neg]
  let A' := A.submatrix e₀ e₀
  have hpf_sq : pfaffian A' ^ 2 = A.det := by
    rw [zz20 (A := A') (fun x => hA_alt.1 (e₀ x)) (fun x y => hA_alt.2 (e₀ x) (e₀ y))]
    exact Matrix.det_reindex_self e₀.symm A
  
  let J0' := (J0Mat hs1).submatrix e₀ e₀
  have hpfJ0_pm : pfaffian J0' = 1 ∨ pfaffian J0' = -1 := pfaffian_J0_eq_pm_one hs e₀
  have hpfJ0_sq : pfaffian J0' ^ 2 = 1 := by rcases hpfJ0_pm with h | h <;> simp [h]
  have hJ0_det : ((J0Mat hs1).map (algebraMap ℚ (SqFreeRing (Fin M)))).det = 1 := by
    have hmap_det : ((J0Mat hs1).map (algebraMap ℚ (SqFreeRing (Fin M)))).det =
        algebraMap ℚ (SqFreeRing (Fin M)) (J0Mat hs1).det :=
      (RingHom.map_det (algebraMap ℚ (SqFreeRing (Fin M))) (J0Mat hs1)).symm
    rw [hmap_det]
    have hdetJ0 : (J0Mat hs1).det = 1 := by
      have h0 := zz1a (zz1f hs1)
      have hsq := zz20 (A := J0') (fun x => h0.1 (e₀ x)) (fun x y => h0.2 (e₀ x) (e₀ y))
      rw [hpfJ0_sq, show J0'.det = (J0Mat hs1).det from Matrix.det_reindex_self e₀.symm (J0Mat hs1)] at hsq
      exact hsq.symm
    rw [hdetJ0, map_one]
  
  let F : SqFreeRing (Fin M) := pfaffian J0' • pfaffian A'
  have hF_sq : F ^ 2 = (1 + X).det := by
    simp only [F, Algebra.smul_def, mul_pow, ← map_pow, hpfJ0_sq, map_one, one_mul, hpf_sq,
      hA_factor, Matrix.det_mul, hJ0_det, one_mul]
  have hF_empty : F.coeff ∅ = 1 := by
    have hA'_empty : (pfaffian A').coeff ∅ = pfaffian J0' := by
      have hmap : SqFreeRing.coeffEmptyHom (pfaffian A') = pfaffian J0' := by
        simp only [pfaffian, Algebra.smul_def, map_mul, map_sum, map_prod, map_intCast]
        have hhom : SqFreeRing.coeffEmptyHom (algebraMap ℚ (SqFreeRing (Fin M))
            ((2 ^ M * M.factorial : ℕ) : ℚ)⁻¹) = ((2 ^ M * M.factorial : ℕ) : ℚ)⁻¹ := by
          simp only [SqFreeRing.coeffEmptyHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
            SqFreeRing.zz1q, ↓reduceIte]
        rw [hhom]
        change ((2 ^ M * M.factorial : ℕ) : ℚ)⁻¹ * _ = ((2 ^ M * M.factorial : ℕ) : ℚ)⁻¹ * _
        congr 1
        refine Finset.sum_congr rfl fun π _ => ?_
        congr 1
        refine Finset.prod_congr rfl fun k _ => ?_
        simp only [A', A, J0', Matrix.submatrix_apply, Matrix.add_apply, Matrix.map_apply,
          Matrix.sum_apply, Matrix.smul_apply, SqFreeRing.coeffEmptyHom, RingHom.coe_mk,
          MonoidHom.coe_mk, OneHom.coe_mk, SqFreeRing.add_coeff, SqFreeRing.zz1q,
          ↓reduceIte, SqFreeRing.sum_coeff]
        have hsum0 : ∑ i : Fin M, (SqFreeRing.var i •
            algebraMap ℚ (SqFreeRing (Fin M)) (JMat d hd i (e₀ (π (k, 0))) (e₀ (π (k, 1))))).coeff ∅ = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [smul_eq_mul, SqFreeRing.mul_coeff]
          simp [SqFreeRing.var]
        rw [hsum0, add_zero]
      exact hmap
    simp only [F, SqFreeRing.smul_coeff, hA'_empty, ← sq, hpfJ0_sq]
  
  have hX_empty : ∀ x y, (X x y).coeff ∅ = 0 := fun x y => by
    simp only [X, Matrix.sum_apply, Matrix.smul_apply, SqFreeRing.sum_coeff]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [smul_eq_mul, SqFreeRing.mul_coeff]
    simp [SqFreeRing.var]
  have hdet_eq : (1 + X).det = SqFreeRing.sfExp Λ ^ 2 := by
    have hΛ_coeff := zz0z hs1 d hd
    have hΛ_empty : Λ.coeff ∅ = 0 := hΛ_coeff.1
    rw [zz1z X hX_empty, sq, ← SqFreeRing.sfExp_add hΛ_empty hΛ_empty]
    congr 1
    simp only [Λ, ← two_smul ℚ, smul_smul]
    norm_num
  
  have hΛ_coeff := zz0z hs1 d hd
  have hF_eq : F = SqFreeRing.sfExp Λ := by
    have hdiff : (F - SqFreeRing.sfExp Λ) * (F + SqFreeRing.sfExp Λ) = 0 := by
      calc (F - SqFreeRing.sfExp Λ) * (F + SqFreeRing.sfExp Λ)
          = F ^ 2 - SqFreeRing.sfExp Λ ^ 2 := by ring
        _ = 0 := by rw [hF_sq, hdet_eq, sub_self]
    have hunit : IsUnit (F + SqFreeRing.sfExp Λ) := by
      refine SqFreeRing.zz1n ?_
      rw [SqFreeRing.add_coeff, hF_empty, SqFreeRing.sfExp_coeff_empty hΛ_coeff.1]
      norm_num
    exact sub_eq_zero.1 (hunit.mul_left_eq_zero.1 hdiff)
  
  have hM1 : 1 ≤ Fintype.card (Fin M) := by
    rw [Fintype.card_fin]; exact Nat.one_le_two_pow
  have hval : Val2Eq (Fintype.card (Fin M) - 1) (F.coeff Finset.univ) := by
    rw [hF_eq]
    refine SqFreeRing.zz29 hΛ_coeff.1 hM1 ?_ ?_
    · intro S hSne hSnu
      rw [hΛ_coeff.2 S hSne]
      exact hprop S hSne hSnu
    · have huniv_ne : (Finset.univ : Finset (Fin M)).Nonempty :=
        Finset.card_pos.1 (by rw [Finset.card_univ]; exact hM1)
      rw [hΛ_coeff.2 Finset.univ huniv_ne, Fintype.card_fin]
      exact huniv
  have hF_ne : F.coeff Finset.univ ≠ 0 := val2Eq_ne_zero hval
  have hpf_ne : (pfaffian A').coeff Finset.univ ≠ 0 := by
    intro h0; apply hF_ne; simp [F, h0]
  exact zz0v hs d hd e₀ hpf_ne

end OMA.BGS
