import Conjectures.Goldbach.AlreadSumProduct.SharpInequalityAssembly2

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
完整许可与声明见 AlreadSumProduct.lean。
https://www.apache.org/licenses/LICENSE-2.0
https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
-/

/-! 按导子个数下降，估计导数矩阵的行空间。 -/

/- P.M58436 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Height Arithmetic.V.EffectiveForm Arithmetic.V.RationalAbc
open Fintype (card)
/-- 证明 z.val y = z.φ y。 -/ private lemma eval13 {K F : Type} [Field K] [Field F] (z : PtA K F) (y : z.A) : z.val y =
    z.φ y := by
  simp [PtA.val]
/-- 证明 z.val 0 = 0。 -/ private lemma valEqZero2 {K F : Type} [Field K] [Field F] (z : PtA K F) : z.val 0 = 0 := by
  simpa using eval13 z 0
/-- 证明 z.val M.det = (M.map z.val).det。 -/ private lemma detEqMatrix {K F : Type} [Field K] [Field F] (z : PtA K F) {n : Type} [Fintype n]
    [DecidableEq n]
    (M : Matrix n n K) (hM : ∀ i j, M i j ∈ z.A) : z.val M.det = (M.map z.val).det := by
  let M' : Matrix n n z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have h1 : M.det = ((M'.det : z.A) : K) := by
    rw [show ((M'.det : z.A) : K) = z.A.subtype M'.det from rfl, RingHom.map_det]; rfl
  have h2 : M.map z.val = M'.map z.φ := by ext i j; exact eval13 z (M' i j)
  rw [h1, eval13, h2, RingHom.map_det]; rfl
/-- 给出 z.val (∑ b, p b * q b) 的等价表达式。 -/ private lemma sumEq_42 {K F : Type} [Field K] [Field F] (z : PtA K F) {κ : Type} [Fintype κ]
    (p q : κ → K)
    (hp : ∀ b, p b ∈ z.A) (hq : ∀ b, q b ∈ z.A) : z.val (∑ b, p b * q b) = ∑ b, z.val (p b) * z.val
        (q b) := by
  have h : ∑ b, p b * q b = ((∑ b, (⟨p b, hp b⟩ : z.A) * ⟨q b, hq b⟩ : z.A) : K) :=
      by push_cast; rfl
  rw [h, eval13, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, ← eval13, ← eval13]
/-- 给出 z.val (∏ o, c o ^ e o) 的等价表达式。 -/ private lemma prodEq_126 {K F : Type} [Field K] [Field F] (z : PtA K F) {κ : Type} [Fintype κ]
    (c : κ → K)
    (e : κ → ℕ) (hc : ∀ o, c o ∈ z.A) : z.val (∏ o, c o ^ e o) = ∏ o, z.val (c o) ^ e o := by
  have h : ∏ o, c o ^ e o = ((∏ o, (⟨c o, hc o⟩ : z.A) ^ e o : z.A) : K) := by push_cast; rfl
  rw [h, eval13, map_prod]
  refine Finset.prod_congr rfl fun o _ => ?_
  rw [map_pow, ← eval13]
/-- 化简左端为 P.map 𝒢.z.val * 𝒢.mvPIffEval v g。 -/ private lemma mulEq_466 {F : Type} [Field F] (𝒢 : Germ F) {κ κ' ι : Type} [Fintype κ']
    (P : Matrix κ κ' 𝒢.K)
    (v : κ' → Derivation ℚ 𝒢.K 𝒢.K) (g : ι → 𝒢.K) (hP : ∀ i b, P i b ∈ 𝒢.z.A)
    (hvAux : ∀ b l, v b (g l) ∈ 𝒢.z.A) :
    𝒢.mvPIffEval (fun i => ∑ b, P i b • v b) g = P.map 𝒢.z.val * 𝒢.mvPIffEval v g := by
  ext i l
  have h : (∑ b, P i b • v b) (g l) = ∑ b, P i b * v b (g l) := by simp
  simp only [Germ.mvPIffEval, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, h]
  exact sumEq_42 _ _ _ (hP i) fun b => hvAux b l
/-- 证明条件 ArithDepthCond x V ε。 -/ private lemma isUnitDet_25 {ι κ : Type} [Fintype κ] [DecidableEq κ] {x : ι → ℚ}
    {V : Matrix κ ι ℚ}
    {P : Matrix κ κ ℚ} {ε : ℝ} (hP : P.det ≠ 0) (h : ArithDepthCond x (P * V) ε) : ArithDepthCond x V ε := by
  obtain ⟨θ, hθ, hs⟩ := h
  have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  refine ⟨P⁻¹ *ᵥ θ, fun h0 => hθ ?_, fun w c hc => ?_⟩
  · calc θ = P *ᵥ (P⁻¹ *ᵥ θ) := by rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
      _ = 0 := by rw [h0, mulVec_zero]
  · have h := hs w (c ᵥ* P⁻¹)
      (by rwa [vecMul_vecMul, ← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul])
    rwa [dotProduct_mulVec]
/-- 以 N * logHeight₁ c 作为对数高度的上界。 -/ private lemma logHeightBound_69 (N : ℕ) (c : ℚ) : logHeight (fun e : Fin N => c ^ (e : ℕ)) ≤
    N * logHeight₁ c := by
  classical
  have hc : (fun I : Fin N → Fin 2 => ∏ a, ![c, 1] (I a)) ∘
      (fun e : Fin N => fun a : Fin N => if a < e then (0 : Fin 2) else 1) = fun e : Fin N => c ^
          (e : ℕ) := by
    funext e
    simp only [Function.comp]
    rw [show (∏ a : Fin N, ![c, 1] (if a < e then 0 else 1)) = ∏ a : Fin N, if a < e then c else 1 by
      refine Finset.prod_congr rfl fun a _ => ?_
      split_ifs <;> rfl]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    rw [← Fin.card_Iio e]
    congr 1
    ext a
    simp
  rw [← hc]
  refine (logHeight_comp_le _ _).trans ?_
  have hx : ∀ _a : Fin N, (![c, 1] : Fin 2 → ℚ) ≠ 0 := fun _ h => by
    have := congrFun h 1
    simp at this
  refine le_of_eq ?_
  rw [logHeight_fun_prod_eq (x := fun _ : Fin N => (![c, 1] : Fin 2 → ℚ)) hx]
  simp [logHeight₁_eq_logHeight]
/-- 以 N * ∑ o, logHeight₁ (c o) 作为对数高度的上界。 -/ private lemma logHeightBound_15 {κ : Type} [Fintype κ] (N : ℕ) (c : κ → ℚ) :
    logHeight (fun m : κ → Fin N => ∏ o, c o ^ (m o : ℕ)) ≤ N * ∑ o, logHeight₁ (c o) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : Subsingleton (κ → Fin 0) := inferInstance
    rw [logHeight_eq_zero_of_subsingleton]
    simp
  · have hx : ∀ o, (fun e : Fin N => c o ^ (e : ℕ)) ≠ 0 := fun o h => by
      have := congrFun h ⟨0, hN⟩
      simp at this
    refine (logHeight_fun_prod_eq (x := fun o (e : Fin N) => c o ^ (e : ℕ)) hx).trans_le ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun o _ => logHeightBound_69 N (c o)
/-- 用有限和定义 polynomialFractionRing。 -/ private def polynomialFractionRing {γ κ : Type} [Fintype κ] [DecidableEq κ] (N : ℕ) (g : (κ → Fin N) → γ) :
    MvPolynomial (γ ⊕ κ) ℤ :=
  ∑ m : κ → Fin N, MvPolynomial.X (Sum.inl (g m)) * ∏ o, MvPolynomial.X (Sum.inr o) ^ (m o : ℕ)
/-- 将左端的代入值写成右端的有限和。 -/ private lemma mvPolyEqSum_11 {K γ κ : Type} [Field K] [Fintype κ] [DecidableEq κ] (N : ℕ)
    (g : (κ → Fin N) → γ) (y : γ → K) (c : κ → K) :
    MvPolynomial.aeval (Sum.elim y c) (polynomialFractionRing N g) = ∑ m, y (g m) * ∏ o, c o ^ (m o : ℕ) := by
  simp [polynomialFractionRing]
/-- 证明给定的系数界。 -/ private lemma submodMatrixBound_10 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    submoduleMatrix.NumberFieldSide.supportCoeff (P + Q) ≤ submoduleMatrix.NumberFieldSide.supportCoeff P + submoduleMatrix.NumberFieldSide.supportCoeff Q := by
  classical
  unfold submoduleMatrix.NumberFieldSide.supportCoeff
  calc ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs
      ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset MvPolynomial.support_add
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
    _ = ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
        rw [Finset.sum_add_distrib]
        congr 1
        · refine (Finset.sum_subset Finset.subset_union_left fun a _ ha => ?_).symm
          simp only [MvPolynomial.mem_support_iff, not_not] at ha; simp [ha]
        · refine (Finset.sum_subset Finset.subset_union_right fun a _ ha => ?_).symm
          simp only [MvPolynomial.mem_support_iff, not_not] at ha; simp [ha]
/-- 归纳得给定的系数界。 -/ private lemma submodMatrixBound_8 {σ α : Type} (s : Finset α) (P : α → MvPolynomial σ ℤ) :
    submoduleMatrix.NumberFieldSide.supportCoeff (∑ i ∈ s, P i) ≤ ∑ i ∈ s, submoduleMatrix.NumberFieldSide.supportCoeff (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [submoduleMatrix.NumberFieldSide.supportCoeff]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (submodMatrixBound_10 _ _).trans (Nat.add_le_add_left ih _)
/-- 化简左端为 1。 -/ private lemma submodMatrixEqOne_2 {σ : Type} (d : σ →₀ ℕ) :
    submoduleMatrix.NumberFieldSide.supportCoeff (MvPolynomial.monomial d (1 : ℤ)) = 1 := by
  classical
  unfold submoduleMatrix.NumberFieldSide.supportCoeff
  rw [MvPolynomial.support_monomial]
  simp
/-- 给出有限积的等价表达式。 -/ private lemma mvPolyEq_320 {R κ : Type} [CommSemiring R] [Fintype κ] (e : κ → ℕ) :
    ∏ o, (MvPolynomial.X o : MvPolynomial κ R) ^ e o =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) 1 := by
  rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
    Finsupp.prod_fintype _ _ fun i => pow_zero _]
  simp
/-- 证明左端非零。 -/ private lemma valueNeZero_572 {K γ κ : Type} [Field K] [Fintype κ] [DecidableEq κ]
    (N : ℕ)
    (g : (κ → Fin N) → γ) (y : γ → K) (hy : ∃ m, y (g m) ≠ 0) :
    EffectiveLogDerivatives.TopologicalSpaceENNRealCond.subst y (polynomialFractionRing N g) ≠ 0 := by
  classical
  obtain ⟨m₀, hm₀⟩ := hy
  let E : (κ → Fin N) → κ →₀ ℕ := fun m => Finsupp.equivFunOnFinite.symm fun o => (m o : ℕ)
  have hE : ∀ m m', E m = E m' ↔ m = m' := fun m m' => by
    constructor
    · intro h; funext o; have := DFunLike.congr_fun h o; simp [E] at this; exact Fin.ext this
    · rintro rfl; rfl
  have hs : EffectiveLogDerivatives.TopologicalSpaceENNRealCond.subst y (polynomialFractionRing N g) =
      ∑ m, MvPolynomial.monomial (E m) (y (g m)) := by
    simp only [EffectiveLogDerivatives.TopologicalSpaceENNRealCond.subst, polynomialFractionRing, map_sum, map_mul, map_prod, map_pow,
      MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mvPolyEq_320, MvPolynomial.C_mul_monomial, mul_one]
  intro h0
  have hc := congrArg (fun p : MvPolynomial κ K => p.coeff (E m₀)) h0
  simp only [hs] at hc
  simp [MvPolynomial.coeff_monomial, hE] at hc
  exact hm₀ hc
/-- 证明总次数与系数绝对值之和的界。 -/ private lemma boundedDegree_105 {γ κ : Type} [Fintype κ] [DecidableEq κ] (N b : ℕ)
    (g : (κ → Fin N) → γ)
    (hd : 1 + card κ * N ≤ b) (hn : N ^ card κ ≤ b) : BddDegA b (polynomialFractionRing N g) := by
  classical
  have hsum : ∀ m : κ → Fin N, ∑ o, (m o : ℕ) ≤ card κ * N := fun m => by
    calc ∑ o, (m o : ℕ) ≤ ∑ _o : κ, N := Finset.sum_le_sum fun o _ => (m o).isLt.le
      _ = card κ * N := by simp
  refine ⟨?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_X]
    have h1 := MvPolynomial.totalDegree_finsetProd Finset.univ
      (fun o => (MvPolynomial.X (Sum.inr o) : MvPolynomial (γ ⊕ κ) ℤ) ^ (m o : ℕ))
    simp only [MvPolynomial.totalDegree_X_pow] at h1
    have := hsum m
    omega
  · have htermA : ∀ m : κ → Fin N, submoduleMatrix.NumberFieldSide.supportCoeff (MvPolynomial.X (Sum.inl (g m)) *
        ∏ o, MvPolynomial.X (Sum.inr o) ^ (m o : ℕ) : MvPolynomial (γ ⊕ κ) ℤ) = 1 := by
      intro m
      simp only [MvPolynomial.X_pow_eq_monomial]
      rw [← MvPolynomial.monomial_sum_one, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
        submodMatrixEqOne_2]
    have hl : submoduleMatrix.NumberFieldSide.supportCoeff (polynomialFractionRing N g) ≤ N ^ card κ := by
      refine (submodMatrixBound_8 _ _).trans ?_
      simp only [htermA, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_fun,
        Fintype.card_fin, le_refl]
    exact hl.trans (hn.trans (Nat.lt_two_pow_self).le)
/-- 证明多项式的次数及系数界。 -/ private lemma submodMatrixGt_16 {κ : Type} [Fintype κ] (X N M : ℕ) (m : κ → Fin N) (hX : 1 ≤ X)
    (hM : card κ * N ≤ M) :
    submoduleMatrix.NumberFieldSide.MatDer X M (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun o => (m o : ℕ)) (1 : ℤ)) := by
  classical
  refine ⟨?_, ?_⟩
  · rw [MvPolynomial.totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ fun _ => rfl]
    change ∑ o, (m o : ℕ) ≤ M
    calc ∑ o, (m o : ℕ) ≤ ∑ _o : κ, N := Finset.sum_le_sum fun o _ => (m o).isLt.le
      _ = card κ * N := by simp
      _ ≤ M := hM
  · rw [submodMatrixEqOne_2]; exact Nat.one_le_pow _ _ (by omega)
/-- 化简左端为 ∏ o, c o ^ (m o : ℕ)。 -/ private lemma mvPolyEqProd_9 {K κ : Type} [Field K] [Fintype κ] {N : ℕ} (c : κ → K)
    (m : κ → Fin N) :
    MvPolynomial.aeval c (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun o => (m o : ℕ)) (1 : ℤ)) =
      ∏ o, c o ^ (m o : ℕ) := by
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ fun i => pow_zero _]
  simp
/-- 证明 2 * j₀ ^ r ≤ N 等条件。 -/ private lemma powBoundAux_1160 {a k r K h j₀ N : ℕ} (hk : 0 < k) (hka : k ≤ a)
    (hK : K = 2 * (4 * a * k + 1) ^ r) (hh : h = 2 * a * K) (hj : j₀ = 2 * h * k + 1)
        (hN : N = K ^ (r + 1)) :
    2 * j₀ ^ r ≤ N ∧ 2 * h * k < j₀ ∧ a + 16 * N ^ 6 * (h + 1) ≤ up r a ∧ a * N * (N * h + 1) ≤
        up r a ∧
      1 + (r + 1) * K ≤ up r a ∧ N ≤ up r a ∧ 1 ≤ K := by
  have e1 : 1 + (3 * r + 1) * (r + 1) + ((3 * r + 1) * (r + 1) + (3 * r + 3)) ≤ 40 * (r + 1) ^ 2 :=
      by
    nlinarith
  have e2 : r + (3 * r + 1) + 1 ≤ 40 * (r + 1) ^ 2 := by nlinarith
  have e3A : (3 * r + 1) * (r + 1) ≤ 40 * (r + 1) ^ 2 := by nlinarith
  have e0 : 6 * ((3 * r + 1) * (r + 1)) + 3 * r + 5 + 1 ≤ 40 * (r + 1) ^ 2 := by nlinarith
  have ha : 1 ≤ a := le_trans hk hka
  have hK1 : 1 ≤ K := by
    rw [hK]; have := Nat.one_le_pow r (4 * a * k + 1) (by omega); omega
  obtain ⟨A, hAEqAdd⟩ : ∃ A, A = a + 3 := ⟨_, rfl⟩
  have hupAux : up r a = A ^ (40 * (r + 1) ^ 2) := by rw [up, hAEqAdd]
  have hA : 4 ≤ A := by omega
  have hB : 4 * a * k + 1 ≤ A ^ 3 := by
    have h1 : 4 * a * k ≤ 4 * a * a := Nat.mul_le_mul_left _ hka
    have h2 : A ^ 3 = A * A * A := by ring
    rw [h2, hAEqAdd]; nlinarith
  have hKA : K ≤ A ^ (3 * r + 1) := by
    rw [hK, pow_succ, pow_mul, mul_comm 2]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hB r) (by omega)
  have hNoetherian : N ≤ A ^ ((3 * r + 1) * (r + 1)) := by
    rw [hN, pow_mul]; exact Nat.pow_le_pow_left hKA _
  have submodSubfield_5 : h + 1 ≤ A ^ (3 * r + 3) := by
    have h1 : h + 1 ≤ (2 * a + 1) * K := by rw [hh]; nlinarith
    have h2 : 2 * a + 1 ≤ A ^ 2 := by rw [sq, hAEqAdd]; nlinarith
    calc h + 1 ≤ (2 * a + 1) * K := h1
      _ ≤ A ^ 2 * A ^ (3 * r + 1) := Nat.mul_le_mul h2 hKA
      _ = A ^ (3 * r + 3) := by rw [← pow_add]; ring_nf
  have hmono : ∀ m n, m ≤ n → A ^ m ≤ A ^ n := fun m n hmn => Nat.pow_le_pow_right (by omega) hmn
  have hAle : ∀ m, a ≤ A ^ (m + 1) := fun m => by
    have := Nat.one_le_pow m A (by omega); rw [pow_succ]; nlinarith
  obtain ⟨E, hE⟩ : ∃ E, E = (3 * r + 1) * (r + 1) := ⟨_, rfl⟩
  rw [← hE] at hNoetherian
  have hN1 : 1 ≤ N := by rw [hN]; exact Nat.one_le_pow _ _ (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hK1⟩
  ·
    have hMulLeAdd : j₀ ≤ K * (4 * a * k + 1) := by
      rw [hj, hh]; nlinarith
    calc 2 * j₀ ^ r ≤ 2 * (K * (4 * a * k + 1)) ^ r :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hMulLeAdd r)
      _ = K ^ r * (2 * (4 * a * k + 1) ^ r) := by rw [mul_pow]; ring
      _ = N := by rw [hN, ← hK, pow_succ]
  · omega
  · have exp148 : 16 ≤ A ^ 2 := by nlinarith
    have h1 : 16 * N ^ 6 * (h + 1)   ≤ A ^ (6 * E + 3 * r + 5) := by
      calc 16 * N ^ 6 * (h + 1) ≤    A ^ 2 * (A ^ E) ^ 6 * A ^ (3 * r + 3) :=
            Nat.mul_le_mul (Nat.mul_le_mul exp148 (Nat.pow_le_pow_left hNoetherian 6)) submodSubfield_5
        _ = A ^ (6 * E + 3 * r +     5) := by rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
    have h2 := hAle (6 * E + 3 *  r + 5)
    have h3 : A ^ (6 * E + 3 * r     + 5 + 1) = A ^ (6 * E + 3 * r + 5) * A := pow_succ _ _
    have h4 : A ^ (6 * E + 3 * r     + 5 + 1) ≤ A ^ (40 * (r + 1) ^ 2) := hmono _ _
        (by rw [hE]; exact e0)
    rw [hupAux]
    have h5 : a ≤ A ^ (6 * E + 3     * r + 5) := le_trans (by omega) (hAle (6 * E + 3 * r + 4))
    have h6Aux : 2 * A ^ (6 * E + 3 * r + 5) ≤ A ^ (6 * E + 3 * r + 5) * A := by
      rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  · have h1 : N * h + 1 ≤ A ^ (E + (3 * r + 3)) := by
      have := Nat.mul_le_mul hNoetherian submodSubfield_5
      rw [← pow_add] at this
      have h' : N * h + 1 ≤ N * (h + 1) := by rw [mul_add, mul_one]; omega
      exact h'.trans this
    have h2 : a * N * (N * h + 1) ≤ A * A ^ E * A ^ (E + (3 * r + 3)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) hNoetherian) h1
    have h3 : A * A ^ E * A ^ (E + (3 * r + 3)) = A ^ (E + 1 + (E + (3 * r + 3))) := by
      rw [← pow_succ', ← pow_add]
    have h4 : E + 1 + (E + (3 * r + 3)) ≤ 40 * (r + 1) ^ 2 := by
      have := e1; rw [← hE] at this; omega
    rw [hupAux]; exact h2.trans (h3.le.trans (hmono _ _ h4))
  · have h1 : r + 1 ≤ A ^ r := by
      have : r + 1 ≤ 2 ^ r := Nat.lt_two_pow_self
      exact this.trans (Nat.pow_le_pow_left (by omega) r)
    have h2 : (r + 1) * K ≤ A ^ r * A ^ (3 * r + 1) := Nat.mul_le_mul h1 hKA
    rw [← pow_add] at h2
    have h3 := Nat.one_le_pow (r + (3 * r + 1)) A (by omega)
    have h4 : A ^ (r + (3 * r + 1) + 1) = A ^ (r + (3 * r + 1)) * A := pow_succ _ _
    have h5 : A ^ (r + (3 * r + 1) + 1) ≤ A ^ (40 * (r + 1) ^ 2) := hmono _ _ e2
    have h6Aux : 2 * A ^ (r + (3 * r + 1)) ≤ A ^ (r + (3 * r + 1)) * A := by
      rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
    rw [hupAux]; omega
  · rw [hupAux]; exact hNoetherian.trans (hmono _ _ (by rw [hE]; exact e3A))
/-- 由外延性得 ∑ b, g b • M.row b = g ᵥ* M。 -/ private lemma rowEq_16 {R : Type} [CommRing R] {κ ι : Type} [Fintype κ] (M : Matrix κ ι R)
    (g : κ → R) : ∑ b, g b • M.row b = g ᵥ* M := by
  ext j
  simp [Matrix.vecMul, dotProduct, Finset.sum_apply, Matrix.row]
/-- 证明两组条件等价。 -/ private lemma gEqZero_12 {R : Type} [CommRing R] {κ ι : Type} [Fintype κ] (M : Matrix κ ι R) :
    LinearIndependent R M.row ↔ ∀ g : κ → R, g ᵥ* M = 0 → g = 0 := by
  rw [Fintype.linearIndependent_iff]
  simp only [rowEq_16]
  exact ⟨fun h g hg => funext (h g hg), fun h g hg => congrFun (h g hg)⟩
/-- 证明向量族的线性无关性。 -/ private lemma linearIndependentRow_4 (updateAux_19 : CharZeroGermCond) (hgateAux : PrimeCharPCond_4) (𝒢 : Germ ℚ) {a X L : ℕ} {κ ι : Type}
    [Finite κ] (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (f : ι → 𝒢.K) (hR : 𝒢.MidMask a X L 2)
    (hvAux : 𝒢.LeadInlCarrier X L v) (hf : ∀ l, 𝒢.CoeffEvalH X L (f l)) (hD : LinearIndependent ℚ (𝒢.mvPIffEval 𝒢.D f).row) :
    LinearIndependent ℚ (𝒢.mvPIffEval v f).row := by
  have := Fintype.ofFinite κ
  classical
  have injectiveAlgebraMap_25 := updateAux_19 ℚ 𝒢 a X L
  have hsa := hR.1
  have hX := hR.2.2.1
  have hLawsEq := (injectiveAlgebraMap_25.2.1 hX).1
  have hexpAux := injectiveAlgebraMap_25.2.2.1
  let M : Matrix κ (Fin 𝒢.s) 𝒢.K := Matrix.of fun b i => v b (𝒢.T i)
  have hExpEq_5 : v = fun b => ∑ i, M b i • 𝒢.D i := funext fun b => hexpAux (v b)
  have hCoeffEqMulPos : ∀ b i, M b i ∈ 𝒢.z.A := fun b i => (hvAux.2 b i).1
  have hDA : ∀ i l, 𝒢.D i (f l) ∈ 𝒢.z.A := fun i l =>
    (injectiveAlgebraMap_25.2.2.2.2.2.1 (f l) (𝒢.D i) hR (hf l) (hLawsEq.2 i)).1
  have hrows : 𝒢.mvPIffEval v f = M.map 𝒢.z.val * 𝒢.mvPIffEval 𝒢.D f := by
    conv_lhs => rw [hExpEq_5]
    exact mulEq_466 𝒢 M 𝒢.D f hCoeffEqMulPos hDA
  have hLinearIndependentEqBy_7 : LinearIndependent 𝒢.K M.row := by
    rw [gEqZero_12]
    intro g hg
    have hd : (∑ b, g b • v b) = 0 := by
      rw [hexpAux (∑ b, g b • v b)]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := congrFun hg i
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at this
      rw [show (∑ b, g b • v b) (𝒢.T i) = 0 by simpa [M] using this, zero_smul]
    have := Fintype.linearIndependent_iff.mp hvAux.1 g hd
    exact funext this
  have hRankEqCard : M.rank = card κ := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact ((linearIndependent_iff_card_eq_finrank_span).mp hLinearIndependentEqBy_7).symm
  have hrank := (hgateAux ℚ 𝒢 a X L hR).1 κ (Fin 𝒢.s) M (by simpa using hsa)
    fun b i => hvAux.2 b i
  rw [hRankEqCard] at hrank
  have hLinearIndependentEqBy_30 : LinearIndependent ℚ (M.map 𝒢.z.val).row := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    exact hrank.symm.trans (Matrix.rank_eq_finrank_span_row _)
  rw [hrows, gEqZero_12]
  intro g hg
  rw [← Matrix.vecMul_vecMul] at hg
  have h1 := (gEqZero_12 _).mp hD _ hg
  exact (gEqZero_12 _).mp hLinearIndependentEqBy_30 g h1
/-- 证明 ∑ i, g (I i) ≤ ∑ x, g x。 -/ private lemma sumBound_85 {α γ : Type} [Fintype α] [Fintype γ] {I : α → γ}
    (hI : Function.Injective I) {g : γ → ℝ} (hg : ∀ x, 0 ≤ g x) : ∑ i, g (I i) ≤ ∑ x, g x := by
  classical
  rw [← Finset.sum_image (fun i _ j _ h => hI h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hg x
/-- 证明向量族的线性无关性。 -/ private lemma linearIndependentRow_8 {κ ι : Type} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℚ}
    {V : Matrix κ ι ℚ} (hM : M.det ≠ 0) (hV : LinearIndependent ℚ V.row) :
    LinearIndependent ℚ (M * V).row := by
  rw [gEqZero_12] at hV ⊢
  intro g hg
  rw [← vecMul_vecMul] at hg
  exact Matrix.eq_zero_of_vecMul_eq_zero hM (hV _ hg)
/-- 证明条件 GermCond_2。 -/ theorem uniformPointsHcard : GermCond_2 := by
  intro uniformPoints_4 updateAux_19 hgateAux finrankAux_22 hOne 𝒢 a a' k X L r J ι β _ _ f v u hk hka hupAux hTypeAux_9 hDerivationEqBy
  classical
  obtain ⟨frobFiber, hGerm_5, ⟨hHcard_13, hcard⟩, hInv⟩ := hDerivationEqBy
  have hD := hTypeAux_9
  obtain ⟨hHbasis, hHbasis_2, hL0Aux, hX, -⟩ := hD
  have hc6Impl : ∀ i ≤ 6, dimA a' i ≤ dimA a' 6 := fun i hi => Nat.pow_le_pow_right (by omega) hi
  have hc7 : 4 * dimA a' 6 ≤ dimA a' 7 := by
    unfold dimA
    rw [pow_succ _ 6, mul_comm 4]
    exact Nat.mul_le_mul_left _ (by omega)
  have hc1 := hc6Impl 1 (by norm_num)
  have hc2Aux := hc6Impl 2 (by norm_num)
  have hc3 := hc6Impl 3 (by norm_num)
  have hHcomm := (updateAux_19 ℚ 𝒢 a' X L).2.2.2.2.2.2 _ _ hTypeAux_9
  have hLogEqLogLeLog : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have hJA : 0 ≤ J := le_trans (by positivity) hHcomm.1
  have pNat_3 : ∀ L₀ k₀, L ≤ L₀ → L₀ + dimA a' k₀ ≤ L + dimA a' 7 → 𝒢.MidMask a' X L₀ k₀ :=
      fun L₀ k₀ h1 h2 =>
    (hHcomm.2 a' L₀ 0 hHbasis (by omega) (by omega)).2.1 k₀ h2
  have hDim_10 : ∀ L₀ L₀', L ≤ L₀ → L₀' ≤ L + dimA a' 7 → 𝒢.DisjointSubgroupEquivCond a' X L₀ L₀' J :=
      fun L₀ L₀' h1 h2 =>
    (hHcomm.2 a' L₀ L₀' hHbasis (by omega) (by omega)).1 h2
  have hmono : ∀ {L₀ L₁ : ℕ} {g : 𝒢.K}, L₀ ≤ L₁ → 𝒢.CoeffEvalH X L₀ g → 𝒢.CoeffEvalH X L₁ g := fun h hg =>
    (updateAux_19 ℚ 𝒢 a' X _).1 X _ _ (by omega) le_rfl h hg
  have hderAux : ∀ L₀ (g : 𝒢.K) (d : Derivation ℚ 𝒢.K 𝒢.K), L ≤ L₀ → L₀ + dimA a' 2 ≤ L + dimA a' 7 →
      𝒢.CoeffEvalH X L₀ g → (∀ i, 𝒢.CoeffEvalH X L₀ (d (𝒢.T i))) → 𝒢.CoeffEvalH X (L₀ + dimA a' 2) (d g) :=
    fun L₀ g d h1 h2 hg hd => (updateAux_19 ℚ 𝒢 a' X L₀).2.2.2.2.2.1 g d (pNat_3 L₀ 2 h1 h2) hg hd
  have hfx : ∀ l, 𝒢.z.val (f l) ≠ 0 := fun l => (frobFiber.1.2 l).2
  have hNeA : ∀ {g : 𝒢.K}, 𝒢.z.val g ≠ 0 → g ≠ 0 := fun h h0 => h (by rw [h0, valEqZero2])
  have hHcomm_3 : 𝒢.LeadInlCarrier X L v :=
    ⟨hHcard_13.1.comp Sum.inl Sum.inl_injective, fun b i => hHcard_13.2 (Sum.inl b) i⟩
  have hrs : r ≤ a' := by simp at hcard; omega
  have hLinearIndependentEq_19 : LinearIndependent ℚ (𝒢.mvPIffEval v f).row :=
    linearIndependentRow_4 updateAux_19 hgateAux 𝒢 v f (pNat_3 L 2 le_rfl (by omega)) hHcomm_3 (fun l => (frobFiber.1.2 l).1) hGerm_5
  obtain ⟨I, primesAux_29, -⟩ := uniformPoints_4 ℚ ι (Fin r) AbsoluteValue.trivial (𝒢.z.val ∘ f) (𝒢.mvPIffEval v f) hfx hLinearIndependentEq_19
  set t : Fin r → 𝒢.K := f ∘ I with ht
  have hInjectiveEqBy_18 : Function.Injective I := by
    intro i j hij
    by_contra hne'
    exact primesAux_29 (Matrix.det_zero_of_column_eq hne' fun a => by simp [matrixAux_80, hij])
  have hvt : ∀ a i, 𝒢.CoeffEvalH X (L + dimA a' 2) (v a (t i)) := fun a i =>
    hderAux L _ _ le_rfl (by omega) (frobFiber.1.2 (I i)).1 (hHcomm_3.2 a)
  have reflAux_10 : matrixDet_2 v t ≠ 0 := by
    let M : Matrix (Fin r) (Fin r) 𝒢.K := Matrix.of fun a i => v a (t i)
    have hZAux : 𝒢.z.val M.det = (𝒢.mvPIffEval v t).det := detEqMatrix _ M fun a i => (hvt a i).1
    have hlocMon : matrixAux_80 (𝒢.z.val ∘ f) (𝒢.mvPIffEval v f) I =
        Matrix.of fun a b => (𝒢.z.val (t b))⁻¹ * 𝒢.mvPIffEval v t a b := by
      ext a b; simp [matrixAux_80, Germ.mvPIffEval, div_eq_inv_mul, t]
    rw [hlocMon, det_mul_row] at primesAux_29
    have hM0Aux : M.det ≠ 0 := fun h0 => by
      rw [h0, valEqZero2] at hZAux
      exact primesAux_29 (by rw [← hZAux, mul_zero])
    have hJ' : matrixDet_2 v t = (∏ i, (t i)⁻¹) * M.det := by
      rw [← det_mul_row]; unfold matrixDet_2; congr 1; ext a i; simp [M, div_eq_inv_mul]
    rw [hJ']
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hNeA (hfx (I i)))) hM0Aux
  obtain ⟨P, hHcomm_5, hPinfEqMax, hHcomm_7, hHcomm_6, hSpanGtWithLp, hcomm⟩ := finrankAux_22 ℚ 𝒢 a' X L (Fin r) t v
    (pNat_3 L 3 le_rfl (by omega)) ⟨by simpa using hrs, fun i => frobFiber.1.2 (I i)⟩ hHcomm_3 reflAux_10
  have hcomm' := hcomm hInv
  set v' : Fin r → Derivation ℚ 𝒢.K 𝒢.K := fun i => ∑ b, P i b • v b with hv'
  have hDetDistinct_11 : (P.map 𝒢.z.val).det ≠ 0 := by
    rw [hPinfEqMax, det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hHcomm_7
  have hDetEq_10 : P.det ≠ 0 := fun h0 => hDetDistinct_11 (by
    rw [← detEqMatrix _ P fun i b => (hHcomm_5 i b).1, h0, valEqZero2])
  have hDimBound : ∀ {μ : Type} (g : μ → 𝒢.K) L₀, L ≤ L₀ → L₀ + dimA a' 2 ≤ L + dimA a' 7 →
      (∀ l, 𝒢.CoeffEvalH X L₀ (g l)) → 𝒢.mvPIffEval v' g = P.map 𝒢.z.val * 𝒢.mvPIffEval v g := fun g L₀ h1 h2 hg =>
    mulEq_466 𝒢 P v g (fun i b => (hHcomm_5 i b).1)
      fun b l => (hderAux L₀ _ _ h1 h2 (hg l) fun i => hmono h1 (hHcomm_3.2 b i)).1
  have hLinearIndependentEqBy_24 : LinearIndependent ℚ (𝒢.mvPIffEval v' f).row := by
    rw [hDimBound f L le_rfl (by omega) fun l => (frobFiber.1.2 l).1]
    exact linearIndependentRow_8 hDetDistinct_11 hLinearIndependentEq_19
  set K := 2 * (4 * a * k + 1) ^ r with hK
  set h := 2 * a * K with hh
  set j₀ := 2 * h * k + 1 with hj
  obtain ⟨n1, n2A, toNNRealSubm, powBdA3, addLePow, mulLePow_4, core4⟩ := powBoundAux_1160 (N := K ^ (r + 1)) hk hka hK hh hj rfl
  have hν : card (Option (Fin r) → Fin K) = K ^ (r + 1) := by simp
  set L₁ := L + dimA a' 3 with hL₁
  have hDimEqPowLePowRight : dimA a' 1 ≤ dimA a' 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hSizeEq_14 : L ≤ size L :=
    le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)
  let c : ι → Option (Fin r) → 𝒢.K := fun l o => o.elim (f l) t
  let Ψ : ι → (Option (Fin r) → Fin K) → 𝒢.K := fun l m => ∏ o, c l o ^ (m o : ℕ)
  have hHcomm_4 : ∀ l o, 𝒢.CoeffEvalH X L (c l o) ∧ 𝒢.z.val (c l o) ≠ 0 := fun l o => by
    cases o with
    | none => exact frobFiber.1.2 l
    | some i => exact frobFiber.1.2 (I i)
  have hProdEq_17 : ∀ l, 𝒢.z.val ∘ Ψ l = fun m => ∏ o, 𝒢.z.val (c l o) ^ (m o : ℕ) := fun l => by
    funext m; exact prodEq_126 _ _ _ fun o => (hHcomm_4 l o).1.1
  have hΨ : ∀ l, 𝒢.NormalizedUnitProximity a' X L₁ (Ψ l) := fun l => by
    refine ⟨by rw [hν]; exact le_trans mulLePow_4 hupAux, fun m => ⟨?_, ?_⟩⟩
    · have := (updateAux_19 ℚ 𝒢 a' X L).2.2.2.1 (Option (Fin r)) (c l) _ hHbasis hHbasis_2 hX
        (by simp; exact le_trans (Nat.succ_le_succ hrs) Nat.lt_two_pow_self)
            (fun o => (hHcomm_4 l o).1)
        (submodMatrixGt_16 X K (size L) m (by omega) (by
          simp only [Fintype.card_option, Fintype.card_fin]; linarith))
      rw [mvPolyEqProd_9] at this
      exact hmono (by omega) this
    · rw [show 𝒢.z.val (Ψ l m) = (𝒢.z.val ∘ Ψ l) m from rfl, hProdEq_17]
      exact Finset.prod_ne_zero_iff.mpr fun o _ => pow_ne_zero _ (hHcomm_4 l o).2
  have hsum := frobFiber.2
  have hRkE : ∀ l, Height.logHeight (𝒢.z.val ∘ Ψ l) ≤ (h : ℕ) * J := fun l => by
    rw [hProdEq_17]
    refine (logHeightBound_15 K (fun o => 𝒢.z.val (c l o))).trans ?_
    have h1 : logHeight₁ (𝒢.z.val (f l)) ≤ ∑ l', logHeight₁ (𝒢.z.val (f l')) :=
      Finset.single_le_sum (f := fun l' => logHeight₁ (𝒢.z.val (f l')))
          (fun _ _ => zero_le_logHeight₁ _)
        (Finset.mem_univ l)
    have h2 : ∑ i, logHeight₁ (𝒢.z.val (f (I i))) ≤ ∑ l', logHeight₁ (𝒢.z.val (f l')) :=
      sumBound_85 hInjectiveEqBy_18 (g := fun l' => logHeight₁ (𝒢.z.val (f l'))) fun _ => zero_le_logHeight₁ _
    have h3 : ∑ o, logHeight₁ (𝒢.z.val (c l o)) ≤ 2 * a * J := by
      rw [Fintype.sum_option]
      simp only [c, Option.elim, t, Function.comp]
      linarith
    calc (K : ℝ) * ∑ o, logHeight₁ (𝒢.z.val (c l o)) ≤ K * (2 * a * J) :=
          mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
      _ = ((h : ℕ) : ℝ) * J := by rw [hh]; push_cast; ring
  have hHcomm_2 : 𝒢.GenElim a X L₁ J f :=
      ⟨⟨frobFiber.1.1, fun l => ⟨hmono (by omega) (frobFiber.1.2 l).1, (frobFiber.1.2 l).2⟩⟩, frobFiber.2⟩
  have hDim_5 : ∀ l, 𝒢.ElimExpCond_2 a' X (L₁ + dimA a' 6) J f v' (J / k) ∨
      ∃ y : (Option (Fin r) → Fin K) → 𝒢.K, y ≠ 0 ∧ ∑ m, y m * Ψ l m = 0 ∧ ∀ m, 𝒢.CoeffEvalH X
          (L₁ + dimA a' 6) (y m) ∧
        logHeight₁ (𝒢.z.val (y m)) ≤ (card (Option (Fin r) → Fin K) * h + 1 : ℕ) * J ∧ ∀ i, v' i
            (y m) = 0 :=
    fun l => hOne 𝒢 a a' k h j₀ X L₁ r J ι (Option (Fin r) → Fin K) f v' (Ψ l) hk hka
      (by rw [hν]; exact toNNRealSubm.trans hupAux) (by rw [hν]; exact n1) n2A
      (hDim_10 L₁ _ (by omega) (by omega)) hHcomm_2 hHcomm_6 hLinearIndependentEqBy_24 hcomm' (hΨ l) (hRkE l)
  by_cases hS : ∃ l : ι, 𝒢.ElimExpCond_2 a' X (L₁ + dimA a' 6) J f v' (J / (k : ℝ))
  · left
    obtain ⟨l, n, f', basisAux_18, modMonomAux⟩ := hS
    refine ⟨n, f', ⟨⟨basisAux_18.1.1, fun q => ⟨hmono (by omega) (basisAux_18.1.2 q).1, (basisAux_18.1.2 q).2⟩⟩, basisAux_18.2⟩, ?_⟩
    rw [hDimBound _ (L₁ + dimA a' 6) (by omega) (by omega) fun q => (basisAux_18.1.2 q).1] at modMonomAux
    exact isUnitDet_25 hDetDistinct_11 modMonomAux
  · right
    simp only [not_exists] at hS
    have hrel := fun l => (hDim_5 l).resolve_left (hS l)
    choose Y hY0Aux hcommAux_2 hcommAux_5 using hrel
    let e := Fintype.equivFin (ι × (Option (Fin r) → Fin K))
    let y : Fin (card (ι × (Option (Fin r) → Fin K))) → 𝒢.K := fun q => Y (e.symm q).1 (e.symm q).2
    have hCardEqHbound := frobFiber.1.1
    have hB : card ι * K ^ (r + 1) * (K ^ (r + 1) * h + 1) ≤ a' :=
      le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hCardEqHbound)) (powBdA3.trans hupAux)
    refine ⟨I, card (ι × (Option (Fin r) → Fin K)), y, reflAux_10, ?_, fun q => ?_, ?_, fun l => ?_⟩
    · rw [Fintype.card_prod, hν]
      exact le_trans (Nat.le_mul_of_pos_right _ (by omega)) hB
    · obtain ⟨hr, -, hv0Aux⟩ := hcommAux_5 (e.symm q).1 (e.symm q).2
      refine ⟨hmono (by omega) hr, fun i => ?_⟩
      have hw : P *ᵥ (fun b => v b (y q)) = 0 := by
        funext i'
        have := hv0Aux i'
        simpa [v', Matrix.mulVec, dotProduct] using this
      exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hDetEq_10 hw) i
    · calc ∑ q, logHeight₁ (𝒢.z.val (y q))
          = ∑ p : ι × (Option (Fin r) → Fin K), logHeight₁ (𝒢.z.val (Y p.1 p.2)) :=
            e.symm.sum_comp (fun p => logHeight₁ (𝒢.z.val (Y p.1 p.2)))
        _ ≤ ∑ p : ι × (Option (Fin r) → Fin K),
            ((card (Option (Fin r) → Fin K) * h + 1 : ℕ) : ℝ) * J :=
            Finset.sum_le_sum fun p _ => (hcommAux_5 p.1 p.2).2.1
        _ = ((card ι * K ^ (r + 1) * (K ^ (r + 1) * h + 1) : ℕ) : ℝ) * J := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, hν]; push_cast; ring
        _ ≤ a' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hB) hJA
    · refine ⟨polynomialFractionRing K (fun m => e (l, m)), boundedDegree_105 K a' _ ?_ ?_, ?_, ?_⟩
      · simp only [Fintype.card_option, Fintype.card_fin]; exact addLePow.trans hupAux
      · simp only [Fintype.card_option, Fintype.card_fin]; exact mulLePow_4.trans hupAux
      · obtain ⟨m, hm⟩ := Function.ne_iff.mp (hY0Aux l)
        exact valueNeZero_572 K _ y ⟨m, by simpa [y] using hm⟩
      · rw [mvPolyEqSum_11]
        simpa [y, Ψ, c, t, Fintype.prod_option] using hcommAux_2 l
end Arithmetic.V.SharpForm
end
end

/- P.M46751 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial
namespace ArithCond_143
/-- 证明 (F + G).coeff α = F.coeff α + G.coeff α。 -/ private lemma coeff_add' {R : Type} [CommRing R] {c : ℕ} (F G : MvPolynomial (Fin c) R)
    (α : Fin c →₀ ℕ) : (F + G).coeff α = F.coeff α + G.coeff α := by
  simp
section Small
variable {Ω : Type} [Field Ω] (O : ValuationSubring Ω) {c : ℕ}
/-- 规定 O.valuation (F.coeff α) < 1。 -/ private def MatDer (F : MvPolynomial (Fin c) Ω) : Prop := ∀ α, O.valuation (F.coeff α) < 1
/-- 规定 F.coeff α ∈ O。 -/ private def Integral (F : MvPolynomial (Fin c) Ω) : Prop := ∀ α, F.coeff α ∈ O
/-- 归纳得 O.valuation (∑ i ∈ s, f i) < 1。 -/ private lemma valuationLtOne_147 {ι : Type} (s : Finset ι) (f : ι → Ω)
    (h : ∀ i ∈ s, O.valuation (f i) < 1) :
    O.valuation (∑ i ∈ s, f i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Valuation.map_add_lt _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- 证明条件 MatDer O (F + G)。 -/ private lemma coeffVal {F G : MvPolynomial (Fin c) Ω} (hF : MatDer O F) (hG : MatDer O G) :
    MatDer O (F + G) := fun α => by
  have : (F + G).coeff α = F.coeff α + G.coeff α := by simp
  rw [this]
  exact Valuation.map_add_lt _ (hF α) (hG α)
/-- 证明条件 MatDer O (F - G)。 -/ private lemma coeffSubEqAddNeg {F G : MvPolynomial (Fin c) Ω} (hF : MatDer O F) (hG : MatDer O G) :
    MatDer O (F - G) := fun α => by
  have : (F - G).coeff α = F.coeff α + -G.coeff α := by simp [sub_eq_add_neg]
  rw [this]
  exact Valuation.map_add_lt _ (hF α) (by rw [Valuation.map_neg]; exact hG α)
/-- 证明条件 MatDer O (∑ i ∈ s, F i)。 -/ private lemma powBoundAux_364 {ι : Type} (s : Finset ι) (F : ι → MvPolynomial (Fin c) Ω)
    (h : ∀ i ∈ s, MatDer O (F i)) : MatDer O (∑ i ∈ s, F i) := fun α => by
  rw [coeff_sum]
  exact valuationLtOne_147 O _ _ fun i hi => h i hi α
/-- 证明条件 MatDer O (F * G)。 -/ private lemma valuationLtR {F G : MvPolynomial (Fin c) Ω} (hF : MatDer O F) (hG : Integral O G) :
    MatDer O (F * G) := fun α => by
  classical
  rw [coeff_mul]
  refine valuationLtOne_147 O _ _ fun x _ => ?_
  rw [mul_comm]
  exact valuationLtOne_17 O ((O.valuation_le_one_iff _).2 (hG _)) (hF _)
/-- 证明条件 Integral O (map O.subtype G)。 -/ private lemma isIntegralAdjoin_4 (G : MvPolynomial (Fin c) O) : Integral O (map O.subtype G) :=
    fun α => by
  rw [coeff_map]
  exact (G.coeff α).2
/-- 证明条件 MatDer O (mvPolyAux_343 b₀ b)。 -/ private lemma mvPolyAux_693 (b₀ : Ω) (b : Fin c → Ω) (h₀ : O.valuation b₀ < 1)
    (hb : ∀ j, O.valuation (b j) < 1) : MatDer O (mvPolyAux_343 b₀ b) := by
  classical
  refine coeffVal O (fun α => ?_) (powBoundAux_364 O _ _ fun j _ α => ?_)
  · rw [coeff_C]
    split_ifs
    · exact h₀
    · simp
  · rw [coeff_C_mul, mul_comm]
    refine valuationLtOne_17 O ?_ (hb j)
    rw [X, coeff_monomial]
    split_ifs <;> simp
/-- 由外延性得 map (IsLocalRing.residue O) G = 0。 -/ private lemma isLocalRingEqZero_2 (G : MvPolynomial (Fin c) O) (h : MatDer O (map O.subtype G)) :
    map (IsLocalRing.residue O) G = 0 := by
  ext α
  rw [coeff_map, show (0 : MvPolynomial (Fin c) (IsLocalRing.ResidueField O)).coeff α = 0 by simp]
  have := h α
  rw [coeff_map] at this
  exact (valuationIffIsLocalRing_3 O _).1 this
end Small
/-- 化简左端为 (∏ j, s j ^ α j) * F.coeff α。 -/ private lemma aevalEqHomogComponent {Ω : Type} [Field Ω] {c : ℕ} (s : Fin c → Ω) (F : MvPolynomial (Fin c) Ω)
    (α : Fin c →₀ ℕ) :
    (aeval (fun j => C (s j) * X j) F).coeff α = (∏ j, s j ^ α j) * F.coeff α := by
  classical
  refine MvPolynomial.induction_on' F (fun β x => ?_) (fun p q hp hq => ?_)
  · have h : aeval (fun j => C (s j) * X j) (monomial β x) = monomial β ((∏ j, s j ^ β j) * x) := by
      rw [aeval_monomial, monomial_eq, algebraMap_eq]
      simp only [mul_pow, Finsupp.prod_mul, ← map_pow]
      rw [← map_finsuppProd, Finsupp.prod_fintype _ _ (fun i => pow_zero _), map_mul]
      ring
    rw [h, coeff_monomial, coeff_monomial]
    split_ifs with hβ
    · subst hβ; rfl
    · simp
  · rw [map_add, coeff_add', coeff_add', hp, hq, mul_add]
/-- 以 1 作为左端的上界。 -/ private lemma valuationLtOne_37 {Ω : Type} [Field Ω] {O : ValuationSubring Ω} {n c : ℕ}
    (S : Finset (Fin n))
    (j₀ : Fin c) (finiteIndexAux_47 : Fin n → O) (optionLeft2 maximalSubsetQ : Fin n → Fin c → O) (elimAux_110 : Fin c → O)
    (isLocalRingResidue_5 : map (IsLocalRing.residue O) (∑ l, mvPolyAux_343 0 (fun j => optionLeft2 l j * maximalSubsetQ l j) *
      ∏ k ∈ Finset.univ.erase l, mvPolyAux_343 (finiteIndexAux_47 k) (optionLeft2 k)) = 0)
    (hκ : O.valuation (elimAux_110 j₀ : Ω) = 1)
    (hVal2 : ∀ l ∈ S, finiteIndexAux_47 l = 1 ∧ ∀ j, O.valuation ((optionLeft2 l j : Ω) - elimAux_110 j) < 1)
    (hTm : ∀ l ∉ S, (finiteIndexAux_47 l = 1 ∧ ¬ ∀ j, O.valuation ((optionLeft2 l j : Ω) - elimAux_110 j) < 1) ∨
      (O.valuation (finiteIndexAux_47 l : Ω) < 1 ∧ ∃ j, optionLeft2 l j = -1)) :
    O.valuation (∑ l ∈ S, (maximalSubsetQ l j₀ : Ω)) < 1 := by
  have hres : ∀ x y : O, IsLocalRing.residue O x = IsLocalRing.residue O y ↔
      O.valuation ((x : Ω) - y) < 1 := fun x y => by
    rw [← sub_eq_zero, ← map_sub, ← valuationIffIsLocalRing_3]
    exact Iff.rfl
  have hκ' : IsLocalRing.residue O (elimAux_110 j₀) ≠ 0 := fun h => by
    have h1 := (valuationIffIsLocalRing_3 O _).2 h
    rw [hκ] at h1
    exact lt_irrefl _ h1
  have hS' : ∀ l ∈ S, map (IsLocalRing.residue O) (mvPolyAux_343 (finiteIndexAux_47 l) (optionLeft2 l)) =
      mvPolyAux_343 1 (fun j => IsLocalRing.residue O (elimAux_110 j)) := fun l hl => by
    rw [mvPolyEq_28, (hVal2 l hl).1, map_one]
    congr 1
    funext j
    exact (hres _ _).2 ((hVal2 l hl).2 j)
  have hT' : ∀ l ∉ S, ∃ b₀ b, map (IsLocalRing.residue O) (mvPolyAux_343 (finiteIndexAux_47 l) (optionLeft2 l)) = mvPolyAux_343 b₀ b ∧
      ¬ ∀ j, b j = b₀ * IsLocalRing.residue O (elimAux_110 j) := by
    intro l hl
    refine ⟨IsLocalRing.residue O (finiteIndexAux_47 l), fun j => IsLocalRing.residue O (optionLeft2 l j), mvPolyEq_28 _ _ _,
      fun hallAux => ?_⟩
    rcases hTm l hl with ⟨h1, h2⟩ | ⟨h1, matrixMvPoly, h2⟩
    · refine h2 fun j => ?_
      have h3 := hallAux j
      rw [h1, map_one, one_mul] at h3
      exact (hres _ _).1 h3
    · have h3 := hallAux matrixMvPoly
      rw [(valuationIffIsLocalRing_3 O _).1 h1, zero_mul] at h3
      dsimp only at h3
      rw [h2, map_neg, map_one, neg_eq_zero] at h3
      exact one_ne_zero h3
  have hsum : ∑ l, mvPolyAux_343 0 (fun j => IsLocalRing.residue O (optionLeft2 l j * maximalSubsetQ l j)) *
      ∏ k ∈ Finset.univ.erase l, map (IsLocalRing.residue O) (mvPolyAux_343 (finiteIndexAux_47 k) (optionLeft2 k)) = 0 := by
    rw [← isLocalRingResidue_5, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, map_prod, mvPolyEq_28, map_zero]
  have key := sumEqZero_17 (fun l => map (IsLocalRing.residue O) (mvPolyAux_343 (finiteIndexAux_47 l) (optionLeft2 l)))
    (fun l j => IsLocalRing.residue O (optionLeft2 l j * maximalSubsetQ l j)) S _ j₀ hκ' hS' hT' hsum
  have keyA : IsLocalRing.residue O (elimAux_110 j₀) * IsLocalRing.residue O (∑ l ∈ S, maximalSubsetQ l j₀) = 0 := by
    rw [← key, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [map_mul, (hres _ _).2 ((hVal2 l hl).2 j₀)]
  have h := (valuationIffIsLocalRing_3 O _).2 ((mul_eq_zero.1 keyA).resolve_left hκ')
  rwa [show ((∑ l ∈ S, maximalSubsetQ l j₀ : O) : Ω) = ∑ l ∈ S, (maximalSubsetQ l j₀ : Ω) from map_sum O.subtype _ _] at h
section Main
variable {Ω : Type} [Field Ω] [CharZero Ω] {O : ValuationSubring Ω} {N : ℕ} (𝒲 : ValSubringNeZeroUnitGermData O N)
  (D : Derivation ℚ Ω Ω)
/-- 以 1 作为左端的上界。 -/ private lemma valuationLtOne_165 {n c : ℕ} (p : Fin n → Fin c → Ω) (r : Fin c → Ω) (i : Fin n) (j₀ : Fin c)
    (S : Finset (Fin n))
    (hp : ∀ l j, p l j = 0 ∨ p l j ∈ 𝒲.H ∧ D (p l j) / p l j ∈ O)
    (hr : ∀ j, r j ∈ 𝒲.H ∧ p i j / r j ∈ O) (hi : O.valuation (p i j₀ / r j₀) = 1)
    (valuationAlgebraMap_5 : ∀ α, 𝒲.SuccH D ((∏ l, (1 - ∑ j, X j * C (p l j)) : MvPolynomial (Fin c) Ω).coeff α))
    (hS : ∀ l, l ∈ S ↔ ∀ j, O.valuation ((p l j - p i j) / r j) < 1) :
    O.valuation (∑ l ∈ S, (D (p l j₀) / p l j₀ - 𝒲.ch (p l j₀))) < 1 := by
  classical
  have hr0 : ∀ j, r j ≠ 0 := fun j => yNeZero 𝒲 (hr j).1
  have hAevalEqBy_3 : ∀ j, (r j)⁻¹ ∈ 𝒲.H := fun j => (mulInvCancelOneMemMem 𝒲 (hr j).1).1
  obtain ⟨q, hq⟩ : ∃ q : Fin n → Fin c → Ω, q = fun l j => p l j * (r j)⁻¹ := ⟨_, rfl⟩
  have hqv : ∀ l j, q l j = p l j * (r j)⁻¹ := fun l j => by rw [hq]
  have hDegreeOfNeZero : ∀ j, q i j ∈ O := fun j => by rw [hqv, ← div_eq_mul_inv]; exact (hr j).2
  have hMvPDvd : ∀ l j, p l j ≠ 0 → q l j ∈ 𝒲.H := fun l j h => by
    rw [hqv]; exact (mulEqAdd_63 𝒲 ((hp l j).resolve_left h).1 (hAevalEqBy_3 j)).1
  have hSqImpl : ∀ l ∈ S, ∀ j, O.valuation (q l j - q i j) < 1 := fun l hl j => by
    have := (hS l).1 hl j
    rwa [div_eq_mul_inv, sub_mul, ← hqv, ← hqv] at this
  have hSO : ∀ l ∈ S, ∀ j, q l j ∈ O := fun l hl j => by
    have h1 : q l j - q i j ∈ O := (O.valuation_le_one_iff _).1 (hSqImpl l hl j).le
    simpa using O.add_mem _ _ h1 (hDegreeOfNeZero j)
  have hlam : ∀ l, ∃ μ : Ω, μ ∈ 𝒲.H ∧ μ⁻¹ ∈ O ∧ (∀ j, q l j * μ⁻¹ ∈ O) ∧
      ((∀ j, q l j ∈ O) → μ = 1) ∧ (μ = 1 ∨ O.valuation μ⁻¹ < 1 ∧ ∃ j, q l j * μ⁻¹ = 1) := by
    intro l
    by_cases h : ∀ j, q l j ∈ O
    · exact ⟨1, (one_mem' 𝒲).1, by simp, fun j => by simpa using h j,
        fun _ => rfl, Or.inl rfl⟩
    · push Not at h
      obtain ⟨j₁, hj₁⟩ := h
      obtain ⟨matrixMvPoly, -, hjm⟩ := Finset.exists_max_image Finset.univ (fun j => O.valuation (q l j))
        ⟨j₁, Finset.mem_univ _⟩
      have h1 : 1 < O.valuation (q l j₁) := not_le.1 fun h' => hj₁ ((O.valuation_le_one_iff _).1 h')
      have hgt : 1 < O.valuation (q l matrixMvPoly) := lt_of_lt_of_le h1 (hjm j₁ (Finset.mem_univ _))
      have hNeA : q l matrixMvPoly ≠ 0 := fun h0 => by rw [h0, map_zero] at hgt; simp at hgt
      have hp0 : p l matrixMvPoly ≠ 0 := fun h0 => hNeA (by rw [hqv, h0, zero_mul])
      have hpos : 0 < O.valuation (q l matrixMvPoly) := lt_trans zero_lt_one hgt
      refine ⟨q l matrixMvPoly, hMvPDvd l matrixMvPoly hp0, (O.valuation_le_one_iff _).1 ?_,
        fun j => (O.valuation_le_one_iff _).1 ?_, fun h' => absurd (h' j₁) hj₁,
        Or.inr ⟨?_, matrixMvPoly, mul_inv_cancel₀ hNeA⟩⟩
      · rw [map_inv₀]; exact inv_le_one_of_one_le₀ hgt.le
      · rw [map_mul, map_inv₀, ← div_eq_mul_inv]
        exact (div_le_one₀ hpos).2 (hjm j (Finset.mem_univ _))
      · rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
  choose lam lamAux_126 lamAux_125 lamAux_131 hLamLeOne coeffAdd_2 using hlam
  have hLamNonneg_2 : ∀ l, lam l ≠ 0 := fun l => yNeZero 𝒲 (lamAux_126 l)
  have hLamEq_33 : ∀ l ∈ S, lam l = 1 := fun l hl => hLamLeOne l (hSO l hl)
  obtain ⟨a, ha⟩ : ∃ a : Fin n → Fin c → Ω,
      a = fun l j => if p l j = 0 then 0 else D (p l j) / p l j - 𝒲.ch (p l j) := ⟨_, rfl⟩
  have haO : ∀ l j, a l j ∈ O := fun l j => by
    rw [ha]
    dsimp only
    split_ifs with h
    · exact O.zero_mem
    · exact sub_mem ((hp l j).resolve_left h).2 (𝒲.integral _ ((hp l j).resolve_left h).1)
  obtain ⟨bbA, hbbImpl⟩ : ∃ bbA : Fin n → Fin c → Ω, bbA = fun l j => -(q l j * (lam l)⁻¹) := ⟨_, rfl⟩
  have hLamEq_70 : ∀ l j, bbA l j = -(q l j * (lam l)⁻¹) := fun l j => by rw [hbbImpl]
  have hNegMemEq_3 : ∀ l j, bbA l j ∈ O := fun l j => by rw [hLamEq_70]; exact O.neg_mem _ (lamAux_131 l j)
  let idealMvP2 : Fin n → MvPolynomial (Fin c) O :=
    fun l => mvPolyAux_343 ⟨(lam l)⁻¹, lamAux_125 l⟩ (fun j => ⟨bbA l j, hNegMemEq_3 l j⟩)
  let mvPolyAux_1028 : Fin n → MvPolynomial (Fin c) O :=
    fun l => mvPolyAux_343 0 (fun j => ⟨bbA l j, hNegMemEq_3 l j⟩ * ⟨a l j, haO l j⟩)
  have hSubtypeEqMvPoly : ∀ l, map O.subtype (idealMvP2 l) = mvPolyAux_343 (lam l)⁻¹ (bbA l) := fun l => by
    simp only [idealMvP2, mvPolyEq_28]; rfl
  have hCastRingHomEqPoly : ∀ l, map O.subtype (mvPolyAux_1028 l) = mvPolyAux_343 0 (fun j => bbA l j * a l j) := fun l => by
    simp only [mvPolyAux_1028, mvPolyEq_28, map_zero, map_mul]; rfl
  have hIntervalIntegrableEqBy : ∀ s : Finset (Fin n), Integral O (∏ k ∈ s, mvPolyAux_343 (lam k)⁻¹ (bbA k)) := fun s => by
    have : ∏ k ∈ s, mvPolyAux_343 (lam k)⁻¹ (bbA k) = map O.subtype (∏ k ∈ s, idealMvP2 k) := by
      rw [map_prod]; exact Finset.prod_congr rfl fun k _ => (hSubtypeEqMvPoly k).symm
    rw [this]; exact isIntegralAdjoin_4 O _
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin c → Ω, ρ = fun j => D (r j) / r j - 𝒲.ch (r j) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : Fin n → Ω, κ = fun l => D (lam l) / lam l - 𝒲.ch (lam l) := ⟨_, rfl⟩
  have hA : ∀ l, MatDer O (residualPow D ρ (mvPolyAux_343 (lam l)⁻¹ (bbA l)) +
      C (κ l) * mvPolyAux_343 (lam l)⁻¹ (bbA l) -
      mvPolyAux_343 0 (fun j => bbA l j * a l j)) := by
    intro l
    rw [residualByPowEqMvPoly, mvPolyEq_186]
    refine mvPolyAux_693 O _ _ ?_ fun j => ?_
    · have hCoeffAdd := mulInvCancelOneMemMem 𝒲 (lamAux_126 l)
      have e : D (lam l)⁻¹ + κ l * (lam l)⁻¹ - 0 = (lam l)⁻¹ * ((-cMulXEqMonom_2 𝒲 (lam l) : O) : Ω) := by
        rw [hκ]
        push_cast
        rw [unfoldAbsurdEq 𝒲 (lamAux_126 l), Derivation.leibniz_inv, smul_eq_mul]
        field_simp [hLamNonneg_2 l]
        ring
      rw [e]
      refine valuationLtOne_68 𝒲 (lamAux_125 l) hCoeffAdd.1 _ ?_
      rw [map_neg, hCoeffAdd.2]
      rfl
    · by_cases h0 : p l j = 0
      · have hb0Aux : bbA l j = 0 := by rw [hLamEq_70, hqv, h0]; simp
        simp [hb0Aux]
      · have hPLeSqrt := ((hp l j).resolve_left h0).1
        have h1 := mulEqAdd_63 𝒲 hPLeSqrt (mulInvCancelOneMemMem 𝒲 (hr j).1).1
        have h2 := mulEqAdd_63 𝒲 h1.1 (mulInvCancelOneMemMem 𝒲 (lamAux_126 l)).1
        have h3 := mulEqAdd_63 𝒲 (valueEqZero_449 𝒲).1 h2.1
        have hbe : bbA l j = -1 * (p l j * (r j)⁻¹ * (lam l)⁻¹) := by rw [hLamEq_70, hqv]; ring
        have hBDvdH : bbA l j ∈ 𝒲.H ∧
            isLocalRingResidueField_3 𝒲 (bbA l j) =
              isLocalRingResidueField_3 𝒲 (p l j) - isLocalRingResidueField_3 𝒲 (r j) - isLocalRingResidueField_3 𝒲 (lam l) := by
          rw [hbe]
          refine ⟨h3.1, ?_⟩
          rw [h3.2, h2.2, h1.2, (valueEqZero_449 𝒲).2, (mulInvCancelOneMemMem 𝒲 (hr j).1).2,
            (mulInvCancelOneMemMem 𝒲 (lamAux_126 l)).2]
          ring
        have e : D (bbA l j) + ρ j * bbA l j + κ l * bbA l j - bbA l j * a l j =
            bbA l j * ((cMulXEqMonom_2 𝒲 (p l j) - cMulXEqMonom_2 𝒲 (r j) - cMulXEqMonom_2 𝒲 (lam l) : O) : Ω) := by
          push_cast
          rw [unfoldAbsurdEq 𝒲 hPLeSqrt, unfoldAbsurdEq 𝒲 (hr j).1, unfoldAbsurdEq 𝒲 (lamAux_126 l), hbe, hρ, hκ, ha]
          simp only [h0, ↓reduceIte]
          rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_inv,
            Derivation.leibniz_inv]
          simp only [smul_eq_mul, map_neg, Derivation.map_one_eq_zero]
          field_simp [h0, hr0 j, hLamNonneg_2 l]
          ring
        rw [e]
        refine valuationLtOne_68 𝒲 (hNegMemEq_3 l j) hBDvdH.1 _ ?_
        rw [map_sub, map_sub, hBDvdH.2]
        rfl
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial (Fin c) Ω, P = ∏ l, (1 - ∑ j, X j * C (p l j)) := ⟨_, rfl⟩
  have hLogEq_74 : ∀ l, mvPolyAux_343 (lam l)⁻¹ (bbA l) =
      C (lam l)⁻¹ * aeval (fun j => C (r j)⁻¹ * X j) (1 - ∑ j, X j * C (p l j)) := by
    intro l
    rw [map_sub, map_one, map_sum, mvPolyAux_343, mul_sub, mul_one, Finset.mul_sum, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, aeval_X, aeval_C, algebraMap_eq, hLamEq_70, hqv, map_neg]
    ring
  have hQ : ∏ l, mvPolyAux_343 (lam l)⁻¹ (bbA l) =
      C (∏ l, (lam l)⁻¹) * aeval (fun j => C (r j)⁻¹ * X j) P := by
    rw [hP, map_prod, map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ => hLogEq_74 l
  have hB : MatDer O (residualPow D ρ (∏ l, mvPolyAux_343 (lam l)⁻¹ (bbA l)) +
      C (∑ l, κ l) * ∏ l, mvPolyAux_343 (lam l)⁻¹ (bbA l)) := by
    intro α
    have hOneBound_27 := hIntervalIntegrableEqBy Finset.univ α
    have hcoeff : (∏ l, mvPolyAux_343 (lam l)⁻¹ (bbA l)).coeff α =
        (∏ l, (lam l)⁻¹) * ((∏ j, (r j)⁻¹ ^ α j) * P.coeff α) := by
      rw [hQ, coeff_C_mul, aevalEqHomogComponent]
    rw [coeff_add', residualByPowEqCoeff, coeff_C_mul, hcoeff]
    rw [hcoeff] at hOneBound_27
    have hnα := valuationAlgebraMap_5 α
    rw [← hP] at hnα
    rcases hnα with he | ⟨heH, hCoeffAdd_2⟩
    · rw [he]; simp
    have hu := prodEqSum_15 𝒲 Finset.univ (fun l => (lam l)⁻¹) fun l _ => (mulInvCancelOneMemMem 𝒲 (lamAux_126 l)).1
    have hs := prodEqSum_15 𝒲 Finset.univ (fun j => (r j)⁻¹ ^ α j)
      fun j _ => (powEqMul_34 𝒲 (hAevalEqBy_3 j) _).1
    have constantZeroNumberField := mulEqAdd_63 𝒲 hs.1 heH
    have hc := mulEqAdd_63 𝒲 hu.1 constantZeroNumberField.1
    have hu0 := yNeZero 𝒲 hu.1
    have hs0 := yNeZero 𝒲 hs.1
    have he0 := yNeZero 𝒲 heH
    have hc0 := yNeZero 𝒲 hc.1
    have hValEqOne : D (∏ l, (lam l)⁻¹) / ∏ l, (lam l)⁻¹ = -∑ l, D (lam l) / lam l := by
      rw [prodEqSum_12 D _ _ fun l _ => inv_ne_zero (hLamNonneg_2 l), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => derivationLeibnizInvEq_2 D (hLamNonneg_2 l)
    have hDs : D (∏ j, (r j)⁻¹ ^ α j) / ∏ j, (r j)⁻¹ ^ α j =
        -∑ j, (α j : Ω) * (D (r j) / r j) := by
      rw [prodEqSum_12 D _ _ fun j _ => pow_ne_zero _ (inv_ne_zero (hr0 j)), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [powEqMul_15 D (inv_ne_zero (hr0 j)), derivationLeibnizInvEq_2 D (hr0 j)]
      ring
    have hDrestrict := mulEqAdd_11 D hu0 (mul_ne_zero hs0 he0)
    rw [mulEqAdd_11 D hs0 he0, hValEqOne, hDs] at hDrestrict
    set cc := (∏ l, (lam l)⁻¹) * ((∏ j, (r j)⁻¹ ^ α j) * P.coeff α) with hcc
    have hLamEq_13 : D cc = cc * (-∑ l, D (lam l) / lam l + (-∑ j, (α j : Ω) * (D (r j) / r j) +
        D (P.coeff α) / P.coeff α)) := by
      rw [← hDrestrict]; field_simp
    have hwt : cMulXEqMonom ρ α = ∑ j, (α j : Ω) * (D (r j) / r j) - ∑ j, (α j : Ω) * 𝒲.ch (r j) := by
      simp only [cMulXEqMonom, hρ, mul_sub, Finset.sum_sub_distrib]
    have hκs : ∑ l, κ l = ∑ l, D (lam l) / lam l - ∑ l, 𝒲.ch (lam l) := by
      simp only [hκ, Finset.sum_sub_distrib]
    let MatrixGeneralPositionCond : O := cMulXEqMonom_2 𝒲 (P.coeff α) - ∑ j, (α j : O) * cMulXEqMonom_2 𝒲 (r j) - ∑ l, cMulXEqMonom_2 𝒲 (lam l)
    have isOpenAux_32 : (MatrixGeneralPositionCond : Ω) = 𝒲.ch (P.coeff α) - ∑ j, (α j : Ω) * 𝒲.ch (r j) - ∑ l, 𝒲.ch (lam l) := by
      simp only [MatrixGeneralPositionCond]
      push_cast
      rw [unfoldAbsurdEq 𝒲 heH]
      congr 1
      · congr 1
        exact Finset.sum_congr rfl fun j _ => by rw [unfoldAbsurdEq 𝒲 (hr j).1]
      · exact Finset.sum_congr rfl fun l _ => unfoldAbsurdEq 𝒲 (lamAux_126 l)
    have e : D cc + cMulXEqMonom ρ α * cc + (∑ l, κ l) * cc =
        cc * (D (P.coeff α) / P.coeff α - 𝒲.ch (P.coeff α)) + cc * MatrixGeneralPositionCond := by
      rw [hLamEq_13, hwt, hκs, isOpenAux_32]
      ring
    rw [e]
    refine Valuation.map_add_lt _ (valuationLtOne_17 O ((O.valuation_le_one_iff _).2 hOneBound_27) hCoeffAdd_2) ?_
    refine valuationLtOne_68 𝒲 hOneBound_27 hc.1 MatrixGeneralPositionCond ?_
    rw [hc.2, constantZeroNumberField.2, hu.2, hs.2]
    simp only [MatrixGeneralPositionCond, map_sub, map_sum, map_mul, map_natCast]
    have h1 : ∑ l, isLocalRingResidueField_3 𝒲 (lam l)⁻¹ = -∑ l, isLocalRingResidueField_3 𝒲 (lam l) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => (mulInvCancelOneMemMem 𝒲 (lamAux_126 l)).2
    have h2 : ∑ j, isLocalRingResidueField_3 𝒲 ((r j)⁻¹ ^ α j) =
        -∑ j, (α j : IsLocalRing.ResidueField O) * isLocalRingResidueField_3 𝒲 (r j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(powEqMul_34 𝒲 (hAevalEqBy_3 j) _).2, (mulInvCancelOneMemMem 𝒲 (hr j).1).2]
      ring
    rw [h1, h2]
    simp only [isLocalRingResidueField_3]
    ring
  have hF : MatDer O (∑ l, mvPolyAux_343 0 (fun j => bbA l j * a l j) *
      ∏ k ∈ Finset.univ.erase l, mvPolyAux_343 (lam k)⁻¹ (bbA k)) := by
    have hUnivEq_20 := residualByPowEq_2 D ρ Finset.univ (fun l => mvPolyAux_343 (lam l)⁻¹ (bbA l))
    have hValueNonneg_126 : C (∑ l, κ l) * ∏ l, mvPolyAux_343 (lam l)⁻¹ (bbA l) =
        ∑ l, (C (κ l) * mvPolyAux_343 (lam l)⁻¹ (bbA l)) *
        ∏ k ∈ Finset.univ.erase l, mvPolyAux_343 (lam k)⁻¹ (bbA k) := by
      rw [map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by
        rw [mul_assoc, Finset.mul_prod_erase Finset.univ (fun k => mvPolyAux_343 (lam k)⁻¹ (bbA k))
          (Finset.mem_univ l)]
    have e : ∑ l, mvPolyAux_343 0 (fun j => bbA l j * a l j) *
        ∏ k ∈ Finset.univ.erase l, mvPolyAux_343 (lam k)⁻¹ (bbA k) =
        (residualPow D ρ (∏ l, mvPolyAux_343 (lam l)⁻¹ (bbA l)) + C (∑ l, κ l) * ∏ l, mvPolyAux_343 (lam l)⁻¹ (bbA l)) -
        ∑ l, (residualPow D ρ (mvPolyAux_343 (lam l)⁻¹ (bbA l)) + C (κ l) * mvPolyAux_343 (lam l)⁻¹ (bbA l) -
          mvPolyAux_343 0 (fun j => bbA l j * a l j)) *
            ∏ k ∈ Finset.univ.erase l, mvPolyAux_343 (lam k)⁻¹ (bbA k) := by
      rw [hUnivEq_20, hValueNonneg_126, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e]
    exact coeffSubEqAddNeg O hB (powBoundAux_364 O _ _ fun l _ => valuationLtR O (hA l) (hIntervalIntegrableEqBy _))
  have isLocalRingResidue_5 : map (IsLocalRing.residue O) (∑ l, mvPolyAux_1028 l * ∏ k ∈ Finset.univ.erase l, idealMvP2 k) = 0 := by
    refine isLocalRingEqZero_2 O _ ?_
    have : map O.subtype (∑ l, mvPolyAux_1028 l * ∏ k ∈ Finset.univ.erase l, idealMvP2 k) =
        ∑ l, mvPolyAux_343 0 (fun j => bbA l j * a l j) *
          ∏ k ∈ Finset.univ.erase l, mvPolyAux_343 (lam k)⁻¹ (bbA k) := by
      simp only [map_sum, map_mul, map_prod, hSubtypeEqMvPoly, hCastRingHomEqPoly]
    rw [this]
    exact hF
  have hfin := valuationLtOne_37 S j₀ (fun l => ⟨(lam l)⁻¹, lamAux_125 l⟩) (fun l j => ⟨bbA l j, hNegMemEq_3 l j⟩)
    (fun l j => ⟨a l j, haO l j⟩) (fun j => ⟨-(q i j), O.neg_mem _ (hDegreeOfNeZero j)⟩) isLocalRingResidue_5 ?_ ?_ ?_
  · have e : ∑ l ∈ S, (D (p l j₀) / p l j₀ - 𝒲.ch (p l j₀)) = ∑ l ∈ S, a l j₀ := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have hp0 : p l j₀ ≠ 0 := by
        intro h0
        have h1 := hSqImpl l hl j₀
        rw [hqv l j₀, h0, zero_mul, zero_sub, Valuation.map_neg, hqv, ← div_eq_mul_inv, hi] at h1
        exact lt_irrefl _ h1
      rw [ha]
      simp only [hp0, ↓reduceIte]
    rw [e]
    exact hfin
  · change O.valuation (-(q i j₀)) = 1
    rw [Valuation.map_neg, hqv, ← div_eq_mul_inv, hi]
  · intro l hl
    refine ⟨Subtype.ext (by simp [hLamEq_33 l hl]), fun j => ?_⟩
    change O.valuation (bbA l j - -(q i j)) < 1
    rw [hLamEq_70, hLamEq_33 l hl, inv_one, mul_one, show -q l j - -q i j = -(q l j - q i j) by ring,
      Valuation.map_neg]
    exact hSqImpl l hl j
  · intro l hl
    rcases coeffAdd_2 l with h1 | ⟨hsmImpl, matrixMvPoly, hjm⟩
    · left
      refine ⟨Subtype.ext (by simp [h1]), fun hallAux => hl ((hS l).2 fun j => ?_)⟩
      have h2 := hallAux j
      change O.valuation (bbA l j - -(q i j)) < 1 at h2
      rw [hLamEq_70, h1, inv_one, mul_one, hqv, hqv,
        show -(p l j * (r j)⁻¹) - -(p i j * (r j)⁻¹) = -((p l j - p i j) / r j) by ring,
        Valuation.map_neg] at h2
      exact h2
    · right
      exact ⟨hsmImpl, matrixMvPoly, Subtype.ext (by change bbA l matrixMvPoly = -1; rw [hLamEq_70, hjm])⟩
end Main
end ArithCond_143
open ArithCond_143 in
/-- 证明条件 ArithCond_143。 -/ theorem arithmeticCond_47 : ArithCond_143 := by
  intro _ Ω _ _ _ O N n c 𝒲 D p r i j₀ hp hr hi valuationAlgebraMap_5
  exact valuationLtOne_165 𝒲 D p r i j₀ _ hp hr hi valuationAlgebraMap_5 fun l => by simp
end Arithmetic.V.SharpForm
end
end

/- P.M53875 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Height Arithmetic.V.RationalAbc
open Fintype (card)
/-- 给出 elimPadicNorm w x 的等价表达式。 -/ private theorem arithmeticEq_24 (hPL : ModularFormHeights.NumFieldPlaceCond) (w : Option Nat.Primes) (x : ℚ) :
    elimPadicNorm w x = ModularFormHeights.surjIffVal w x :=
  (hPL.1 w x).symm
/-- 给出 elimPadicNorm w (x * y) 的等价表达式。 -/ private theorem mulEq_1523 (hPL : ModularFormHeights.NumFieldPlaceCond) (w : Option Nat.Primes) (x y : ℚ) :
    elimPadicNorm w (x * y) = elimPadicNorm w x * elimPadicNorm w y := by
  simp only [arithmeticEq_24 hPL, map_mul]
/-- 证明 elimPadicNorm w x 非负。 -/ private theorem valueNonneg_305 (hPL : ModularFormHeights.NumFieldPlaceCond) (w : Option Nat.Primes) (x : ℚ) :
    0 ≤ elimPadicNorm w x := by
  rw [arithmeticEq_24 hPL]
  exact AbsoluteValue.nonneg _ _
/-- 证明 elimPadicNorm w x 为正。 -/ private theorem valuePos_194 (hPL : ModularFormHeights.NumFieldPlaceCond) (w : Option Nat.Primes) {x : ℚ}
    (hx : x ≠ 0) : 0 < elimPadicNorm w x := by
  rw [arithmeticEq_24 hPL]
  exact AbsoluteValue.pos _ hx
/-- 给出 ⨆ a, elimPadicNorm w (c * x a) 的等价表达式。 -/ private theorem mulEq_1324 (hPL : ModularFormHeights.NumFieldPlaceCond) {ι : Type} (w : Option Nat.Primes)
    (c : ℚ) (x : ι → ℚ) : ⨆ a, elimPadicNorm w (c * x a) = elimPadicNorm w c * ⨆ a, elimPadicNorm w (x a) := by
  simp_rw [mulEq_1523 hPL]
  exact (Real.mul_iSup_of_nonneg (valueNonneg_305 hPL w c) _).symm
/-- 估计 elimPadicNorm w (x a) 的上界。 -/ private theorem leCiSupFiniteRangeLe_4 {ι : Type} [Finite ι] (w : Option Nat.Primes) (x : ι → ℚ)
    (a : ι) : elimPadicNorm w (x a) ≤ ⨆ b, elimPadicNorm w (x b) :=
  le_ciSup (f := fun b => elimPadicNorm w (x b)) (Set.finite_range fun b => elimPadicNorm w (x b)).bddAbove a
/-- 证明 ⨆ a, elimPadicNorm w (x a) 为正。 -/ private theorem valuePos_289 (hPL : ModularFormHeights.NumFieldPlaceCond) {ι : Type} [Finite ι]
    (w : Option Nat.Primes) {x : ι → ℚ} (hx : x ≠ 0) : 0 < ⨆ a, elimPadicNorm w (x a) := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hx
  exact (valuePos_194 hPL w ha).trans_le (leCiSupFiniteRangeLe_4 w x a)
/-- 选取 c 等，使所列约束同时成立。 -/ private theorem univEqOne_8 {ι : Type} [Fintype ι] [Nonempty ι] {x : ι → ℚ}
    (hx : x ≠ 0) :
    ∃ (c : ℚ) (y : ι → ℤ), c ≠ 0 ∧ c • x = ((↑) : ℤ → ℚ) ∘ y ∧ Finset.univ.gcd y = 1 := by
  classical
  set D : ℕ := ∏ a, (x a).den with den12
  have hD : (D : ℚ) ≠ 0 := by
    rw [den12]; push_cast
    exact Finset.prod_ne_zero_iff.mpr fun a _ => by exact_mod_cast (x a).den_nz
  have hint : ∀ a, ∃ n : ℤ, (D : ℚ) * x a = n := fun a => by
    obtain ⟨k, hk⟩ : (x a).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
    refine ⟨(x a).num * k, ?_⟩
    calc (D : ℚ) * x a = (k : ℚ) * (x a * (x a).den) := by rw [hk]; push_cast; ring
      _ = (((x a).num * k : ℤ) : ℚ) := by rw [Rat.mul_den_eq_num]; push_cast; ring
  choose y₀ hy₀ using hint
  obtain ⟨y, hy, hg⟩ := Finset.extract_gcd y₀ Finset.univ_nonempty
  have hg0 : Finset.univ.gcd y₀ ≠ 0 := by
    intro h
    apply hx
    funext a
    have h1 := Finset.gcd_eq_zero_iff.mp h a (Finset.mem_univ a)
    have h2 := hy₀ a
    rw [h1, Int.cast_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_left hD
  refine ⟨D / ((Finset.univ.gcd y₀ : ℤ) : ℚ), y, div_ne_zero hD (by exact_mod_cast hg0), ?_, hg⟩
  funext a
  have hDivNeZeroDistinct : ((Finset.univ.gcd y₀ : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hg0
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  rw [div_mul_eq_mul_div, hy₀ a, hy a (Finset.mem_univ a)]
  push_cast
  field_simp
/-- 化简左端为 1。 -/ private theorem oneEq_427 {ι : Type} [Fintype ι] [Nonempty ι]
    (q : Nat.Primes) {y : ι → ℤ} (hy : Finset.univ.gcd y = 1) :
    ⨆ a, elimPadicNorm (some q) (y a : ℚ) = 1 := by
  have := Fact.mk q.2
  have hle : ∀ a, elimPadicNorm (some q) (y a : ℚ) ≤ 1 := fun a => by
    change ((padicNorm q (y a : ℚ) : ℚ) : ℝ) ≤ 1
    exact_mod_cast padicNorm.of_int (y a)
  obtain ⟨a, ha⟩ : ∃ a, ¬ ((q : ℕ) : ℤ) ∣ y a := by
    by_contra! h
    have : ((q : ℕ) : ℤ) ∣ Finset.univ.gcd y := Finset.dvd_gcd fun a _ => h a
    rw [hy] at this
    exact q.2.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)
  refine le_antisymm (ciSup_le hle)
    ((le_of_eq ?_).trans (leCiSupFiniteRangeLe_4 (some q) (fun b => (y b : ℚ)) a))
  change (1 : ℝ) = ((padicNorm q (y a : ℚ) : ℚ) : ℝ)
  rw [(padicNorm.int_eq_one_iff (y a)).mpr ha]
  simp
/-- 化简左端为 Real.log ((⨆ a, |y a| : ℤ) : ℝ)。 -/ private theorem primesEqLog_7 {ι : Type} [Fintype ι] [Nonempty ι] {y : ι → ℤ}
    (hy : Finset.univ.gcd y = 1) : ∑ᶠ w : Option Nat.Primes, Real.log (⨆ a, elimPadicNorm w (y a : ℚ)) =
      Real.log ((⨆ a, |y a| : ℤ) : ℝ) := by
  rw [finsum_eq_single _ none fun w hw => ?_]
  · congr 1
    rw [Finite.map_iSup_of_monotone _ (Int.cast_mono (R := ℝ))]
    refine iSup_congr fun a => ?_
    change |((y a : ℚ) : ℝ)| = ((|y a| : ℤ) : ℝ)
    push_cast
    rfl
  · obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.mp hw
    rw [oneEq_427 q hy, Real.log_one]
/-- 证明集合的有限性。 -/ private theorem supportGtLog_20 (hPL : ModularFormHeights.NumFieldPlaceCond) {ι : Type} [Finite ι]
    {x : ι → ℚ} (hx : x ≠ 0) :
    (Function.support fun w : Option Nat.Primes => Real.log (⨆ a, elimPadicNorm w (x a))).Finite := by
  classical
  have := Fintype.ofFinite ι
  have : Nonempty ι := by
    obtain ⟨a, -⟩ := Function.ne_iff.mp hx
    exact ⟨a⟩
  obtain ⟨c, y, hc, hcyAux, hy⟩ := univEqOne_8 hx
  have hfin := (hPL.2.2 c hc).1
  refine (hfin.union (Set.finite_singleton (none : Option Nat.Primes))).subset fun w hw => ?_
  by_contra hnot
  simp only [Set.mem_union, Function.mem_support, Set.mem_singleton_iff, not_or, not_not] at hnot
  apply hw
  obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.mp hnot.2
  have h1 : ⨆ a, elimPadicNorm (some q) (c * x a) = 1 := by
    have := oneEq_427 q hy
    rw [← this]
    refine iSup_congr fun a => ?_
    rw [show c * x a = (c • x) a from rfl, hcyAux]
    rfl
  rw [mulEq_1324 hPL] at h1
  have hpos := valuePos_194 hPL (some q) hc
  have hc1 : elimPadicNorm (some q) c = 1 := by
    have := hnot.1
    rcases lt_trichotomy (elimPadicNorm (some q) c) 1 with h | h | h
    · exact absurd this (Real.log_neg hpos h).ne
    · exact h
    · exact absurd this (Real.log_pos h).ne'
  rw [hc1, one_mul] at h1
  change Real.log (⨆ a, elimPadicNorm (some q) (x a)) = 0
  rw [h1, Real.log_one]
/-- 化简左端为 logHeight x。 -/ private theorem primesEqLogHeight_2 (hPL : ModularFormHeights.NumFieldPlaceCond) {ι : Type} [Finite ι]
    {x : ι → ℚ} (hx : x ≠ 0) :
    ∑ᶠ w : Option Nat.Primes, Real.log (⨆ a, elimPadicNorm w (x a)) = logHeight x := by
  classical
  have := Fintype.ofFinite ι
  have : Nonempty ι := by
    obtain ⟨a, -⟩ := Function.ne_iff.mp hx
    exact ⟨a⟩
  obtain ⟨c, y, hc, hcyAux, hy⟩ := univEqOne_8 hx
  obtain ⟨hfin, hsum, -⟩ := hPL.2.2 c hc
  have hy' : (fun a => (y a : ℚ)) = c • x := by rw [hcyAux]; rfl
  have hptAux : ∀ w : Option Nat.Primes,
      Real.log (⨆ a, elimPadicNorm w (x a)) = Real.log (⨆ a, elimPadicNorm w (y a : ℚ)) - Real.log (elimPadicNorm w c) := by
    intro w
    have : ⨆ a, elimPadicNorm w (y a : ℚ) = elimPadicNorm w c * ⨆ a, elimPadicNorm w (x a) := by
      rw [← mulEq_1324 hPL]
      refine iSup_congr fun a => ?_
      rw [show (y a : ℚ) = (fun b => (y b : ℚ)) a from rfl, hy']
      rfl
    rw [this, Real.log_mul (valuePos_194 hPL w hc).ne' (valuePos_289 hPL w hx).ne']
    ring
  have hyneImpl : (fun a => (y a : ℚ)) ≠ 0 := by
    rw [hy']
    exact smul_ne_zero hc hx
  simp_rw [hptAux]
  rw [finsum_sub_distrib (supportGtLog_20 hPL hyneImpl) hfin, hsum, sub_zero,
    primesEqLog_7 hy, ← logHeight_smul_eq_logHeight x hc, hcyAux,
    Rat.logHeight_eq_max_abs_of_gcd_eq_one hy]
/-- 规定所列各项子模条件。 -/ private def SubmodSpanCond_51 {ν τ : Type} (x : τ → ν → ℚ) (n : τ → ℕ) (j : ℕ) (S : Set τ) : Prop :=
  (∀ t ∈ S, n t < j) ∧
    (∀ t ∈ S, ∀ t', n t' < j → x t' ∉ Submodule.span ℚ (x '' S) → n t ≤ n t') ∧
    ∀ k, Submodule.span ℚ (x '' {t | n t < k}) ≤ Submodule.span ℚ (x '' S) →
      Submodule.span ℚ (x '' {t | n t < k}) ≤ Submodule.span ℚ (x '' {t | t ∈ S ∧ n t < k})
/-- 选取满足所列约束的 t₀。 -/ private theorem existsLinearIndependentCons {ν τ : Type} (x : τ → ν → ℚ) (n : τ → ℕ) (j : ℕ) {m : ℕ}
    (c : Fin m → τ) (hli : LinearIndependent ℚ (x ∘ c)) (hg : SubmodSpanCond_51 x n j (Set.range c))
    (h : ¬ Submodule.span ℚ (x '' {t | n t < j}) ≤ Submodule.span ℚ (x '' Set.range c)) :
    ∃ t₀ : τ, LinearIndependent ℚ (x ∘ (Fin.cons t₀ c : Fin (m + 1) → τ)) ∧
      SubmodSpanCond_51 x n j (Set.range (Fin.cons t₀ c : Fin (m + 1) → τ)) := by
  classical
  set P := Submodule.span ℚ (x '' Set.range c) with hP
  have hex : ∃ k, ∃ t, n t = k ∧ n t < j ∧ x t ∉ P := by
    rw [Submodule.span_le] at h
    obtain ⟨v, ⟨t, ht, rfl⟩, hvAux⟩ := Set.not_subset.mp h
    exact ⟨n t, t, rfl, ht, hvAux⟩
  obtain ⟨t₀, hk₀, hMulLeAdd, hP₀⟩ := Nat.find_spec hex
  have hminAux : ∀ t, n t < j → x t ∉ P → n t₀ ≤ n t := fun t ht hvAux => by
    rw [hk₀]
    exact Nat.find_min' hex ⟨t, rfl, ht, hvAux⟩
  have hrange : Set.range (Fin.cons t₀ c : Fin (m + 1) → τ) = insert t₀ (Set.range c) :=
    Fin.range_cons t₀ c
  refine ⟨t₀, ?_, ?_⟩
  · rw [Fin.comp_cons, linearIndependent_finCons]
    exact ⟨hli, by rwa [Set.range_comp]⟩
  rw [hrange]
  have hPle : P ≤ Submodule.span ℚ (x '' insert t₀ (Set.range c)) :=
    Submodule.span_mono (Set.image_mono (Set.subset_insert _ _))
  refine ⟨?_, ?_, ?_⟩
  · rintro t (rfl | ht)
    · exact hMulLeAdd
    · exact hg.1 t ht
  · rintro t (rfl | ht) t' ht' hvAux
    · exact hminAux t' ht' fun h => hvAux (hPle h)
    · exact hg.2.1 t ht t' ht' fun h => hvAux (hPle h)
  · intro k hk
    by_cases hkkImpl : k ≤ n t₀
    · have hlowAux : Submodule.span ℚ (x '' {t | n t < k}) ≤ P := by
        rw [Submodule.span_le]
        rintro _ ⟨t, ht, rfl⟩
        by_contra hvAux
        have := hminAux t (lt_of_lt_of_le ht (hkkImpl.trans hMulLeAdd.le)) hvAux
        exact absurd (lt_of_lt_of_le ht hkkImpl) (not_lt.mpr this)
      refine (hg.2.2 k hlowAux).trans (Submodule.span_mono (Set.image_mono ?_))
      rintro t ⟨ht, mulEq_19⟩
      exact ⟨Set.mem_insert_of_mem _ ht, mulEq_19⟩
    · refine hk.trans (Submodule.span_mono (Set.image_mono ?_))
      intro t ht
      refine ⟨ht, ?_⟩
      rcases ht with rfl | ht
      · exact lt_of_not_ge hkkImpl
      · exact lt_of_le_of_lt (hg.2.1 t ht t₀ hMulLeAdd hP₀) (lt_of_not_ge hkkImpl)
/-- 选取满足所列不等式的 m'。 -/ private theorem linearIndependentLeSubmod_3 {ν τ : Type} [Fintype ν] (x : τ → ν → ℚ) (n : τ → ℕ)
    (j d : ℕ) : ∀ (m : ℕ) (c : Fin m → τ), card ν - m ≤ d → LinearIndependent ℚ (x ∘ c) →
      SubmodSpanCond_51 x n j (Set.range c) → ∃ (m' : ℕ) (c' : Fin m' → τ),
        LinearIndependent ℚ (x ∘ c') ∧ SubmodSpanCond_51 x n j (Set.range c') ∧
        Submodule.span ℚ (x '' {t | n t < j}) ≤ Submodule.span ℚ (x '' Set.range c') := by
  induction d with
  | zero =>
    intro m c hd hli hg
    by_cases h : Submodule.span ℚ (x '' {t | n t < j}) ≤ Submodule.span ℚ (x '' Set.range c)
    · exact ⟨m, c, hli, hg, h⟩
    obtain ⟨t₀, linearIndependentAux_54, -⟩ := existsLinearIndependentCons x n j c hli hg h
    have hcard : m + 1 ≤ card ν := by simpa using linearIndependentAux_54.fintype_card_le_finrank
    omega
  | succ d ih =>
    intro m c hd hli hg
    by_cases h : Submodule.span ℚ (x '' {t | n t < j}) ≤ Submodule.span ℚ (x '' Set.range c)
    · exact ⟨m, c, hli, hg, h⟩
    obtain ⟨t₀, linearIndependentAux_54, hg'⟩ := existsLinearIndependentCons x n j c hli hg h
    have hcard : m + 1 ≤ card ν := by simpa using linearIndependentAux_54.fintype_card_le_finrank
    exact ih (m + 1) (Fin.cons t₀ c) (by omega) linearIndependentAux_54 hg'
/-- 选取 m 等，使所列约束同时成立。 -/ private theorem linearIndependentLeSubmod_4 {ν τ : Type} [Finite ν] (x : τ → ν → ℚ) (n : τ → ℕ) (j : ℕ) :
    ∃ (m : ℕ) (c : Fin m → τ), LinearIndependent ℚ (x ∘ c) ∧ SubmodSpanCond_51 x n j (Set.range c) ∧
      Submodule.span ℚ (x '' {t | n t < j}) ≤ Submodule.span ℚ (x '' Set.range c) := by
  have := Fintype.ofFinite ν
  refine linearIndependentLeSubmod_3 x n j (card ν) 0 Fin.elim0 (by omega)
    linearIndependent_empty_type ⟨?_, ?_, ?_⟩
  · rintro t ⟨i, -⟩
    exact i.elim0
  · rintro t ⟨i, -⟩
    exact i.elim0
  · intro k hk
    refine hk.trans (Submodule.span_mono (Set.image_mono ?_))
    rintro t ⟨i, -⟩
    exact i.elim0
/-- 给出 (x ∘ c) '' {i | n (c i) < k} 的等价表达式。 -/ private theorem rangeEq_194 {ν τ : Type} (x : τ → ν → ℚ) (n : τ → ℕ) {m : ℕ} (c : Fin m → τ)
    (k : ℕ) : (x ∘ c) '' {i | n (c i) < k} = x '' {t | t ∈ Set.range c ∧ n t < k} := by
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨i, hk, rfl⟩
    exact ⟨c i, ⟨⟨i, rfl⟩, hk⟩, rfl⟩
  · rintro ⟨t, ⟨⟨i, rfl⟩, hk⟩, rfl⟩
    exact ⟨i, hk, rfl⟩
/-- 证明给定的子模界。 -/ private theorem submodBound_75 {ν τ : Type} {x : τ → ν → ℚ} {n : τ → ℕ} {j m : ℕ} {c : Fin m → τ}
    (hg : SubmodSpanCond_51 x n j (Set.range c))
    (hspImpl : Submodule.span ℚ (x '' {t | n t < j}) ≤ Submodule.span ℚ (x '' Set.range c))
    (i : Fin m) : Submodule.span ℚ (x '' {t | n t < n (c i)}) ≤
      Submodule.span ℚ ((x ∘ c) '' {k | n (c k) < n (c i)}) := by
  rw [rangeEq_194]
  refine hg.2.2 _ (le_trans (Submodule.span_mono (Set.image_mono ?_)) hspImpl)
  intro t ht
  exact lt_trans ht (hg.1 _ ⟨i, rfl⟩)
/-- 给出 ((Matrix.of Y).submatrix id I).det 的等价表达式。 -/ private theorem matrixEq_1073 {ν : Type} {m : ℕ} (X Y : Fin m → ν → ℚ)
    (b : Fin m → ℕ) (h : ∀ i, Y i - X i ∈ Submodule.span ℚ (X '' {k | b k < b i})) (I : Fin m → ν) :
    ((Matrix.of Y).submatrix id I).det = ((Matrix.of X).submatrix id I).det := by
  classical
  choose a ha using fun i => (Finsupp.mem_span_image_iff_linearCombination ℚ).mp (h i)
  let N : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun i k => a i k
  have hN : ∀ i k, b i ≤ b k → N i k = 0 := fun i k hik => by
    by_contra hNeA
    have := (Finsupp.mem_supported ℚ _).mp (ha i).1 (Finsupp.mem_support_iff.mpr hNeA)
    exact absurd this (not_lt.mpr hik)
  have hY : Matrix.of Y = (1 + N) * Matrix.of X := by
    ext i l
    have hl := congrFun (ha i).2 l
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at hl
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hl
    simp only [Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply, N, add_mul,
      Finset.sum_add_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    linarith
  have hT : (1 + N)ᵀ.BlockTriangular b := by
    intro i k hki
    rw [transpose_apply, Matrix.add_apply, one_apply_ne (fun h => lt_irrefl _ (h ▸ hki)),
      hN k i hki.le, zero_add]
  have hdetAux : (1 + N).det = 1 := by
    rw [← det_transpose, hT.det]
    refine Finset.prod_eq_one fun a _ => ?_
    have : (1 + N)ᵀ.toSquareBlock b a = 1 := by
      ext ⟨i, hi⟩ ⟨k, hk⟩
      rw [toSquareBlock_def, of_apply, transpose_apply, Matrix.add_apply,
        hN k i (le_of_eq (hk.trans hi.symm)), add_zero]
      by_cases hik : i = k
      · subst hik
        simp
      · rw [one_apply_ne (Ne.symm hik), one_apply_ne fun h => hik (congrArg Subtype.val h)]
    rw [this, det_one]
  have hsub : (Matrix.of Y).submatrix id I = (1 + N) * (Matrix.of X).submatrix id I := by
    rw [hY]
    rfl
  rw [hsub, det_mul, hdetAux, one_mul]
/-- 选取 I 使 (B.submatrix id I).det ≠ 0。 -/ private theorem aevalNeZero_2 {ν : Type} [Finite ν] {m : ℕ} (B : Matrix (Fin m) ν ℚ)
    (hB : LinearIndependent ℚ B.row) : ∃ I : Fin m → ν, (B.submatrix id I).det ≠ 0 := by
  classical
  have := Fintype.ofFinite ν
  have hinj : Function.Injective Bᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hvAux
    have hsum : ∑ i, v i • B.row i = 0 := by
      ext l
      have := congrFun hvAux l
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, transpose_apply,
        Pi.zero_apply] at this
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row]
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    exact funext (Fintype.linearIndependent_iff.mp hB v hsum)
  have hrank : Bᵀ.rank = m := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  have htop : Submodule.span ℚ (Set.range Bᵀ.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row, hrank, Module.finrank_fin_fun]
  obtain ⟨κ, a, -, hspanA, hli⟩ := exists_linearIndependent' ℚ Bᵀ.row
  have : Finite κ := hli.finite
  let : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = m := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, hspanA, htop, finrank_top,
      Module.finrank_fin_fun]
  let σ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ σ, ?_⟩
  have linearIndependentAux_54 : LinearIndependent ℚ (Bᵀ.submatrix (a ∘ σ) id).row := hli.comp σ σ.injective
  have := ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp linearIndependentAux_54)).ne_zero
  rwa [← det_transpose, transpose_submatrix, transpose_transpose] at this
/-- 估计 elimPadicNorm w Z.det 的上界。 -/ private theorem detLeElim (hPL : ModularFormHeights.NumFieldPlaceCond) (w : Option Nat.Primes) {m : ℕ}
    (Z : Matrix (Fin m) (Fin m) ℚ) (c : Fin m → ℝ) (hZImpl : ∀ i l, elimPadicNorm w (Z i l) ≤ c i) :
    elimPadicNorm w Z.det ≤ w.elim (m.factorial : ℝ) (fun _ => 1) * ∏ i, c i := by
  have htermA : ∀ σ : Equiv.Perm (Fin m),
      ModularFormHeights.surjIffVal w (((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ i, Z (σ i) i) ≤ ∏ i, c i := by
    intro σ
    have hs : ModularFormHeights.surjIffVal w ((Equiv.Perm.sign σ : ℤ) : ℚ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [map_mul, hs, one_mul, map_prod]
    calc ∏ i, ModularFormHeights.surjIffVal w (Z (σ i) i) ≤ ∏ i, c (σ i) :=
          Finset.prod_le_prod₀ (fun i _ => AbsoluteValue.nonneg _ _) fun i _ => by
            rw [← arithmeticEq_24 hPL]
            exact hZImpl _ _
      _ = ∏ i, c i := Equiv.prod_comp σ c
  rw [arithmeticEq_24 hPL, det_apply']
  rcases w with _ | q
  · refine (AbsoluteValue.sum_le _ _ _).trans ?_
    calc _ ≤ ∑ _σ : Equiv.Perm (Fin m), ∏ i, c i := Finset.sum_le_sum fun σ _ => htermA σ
      _ = (m.factorial : ℝ) * ∏ i, c i := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  · refine (IsNonarchimedean.apply_sum_univ_le (hPL.2.1 q)).trans ?_
    change _ ≤ 1 * ∏ i, c i
    rw [one_mul]
    exact ciSup_le htermA
/-- 证明 Real.log m.factorial ≤ (N : ℝ) ^ 2。 -/ private theorem logLePow_15 {m N : ℕ} (hm : m ≤ N) :
    Real.log m.factorial ≤ (N : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simp only [Nat.factorial_zero, Nat.cast_one, Real.log_one]
    positivity
  have h1 : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have hmN : (m : ℝ) ≤ N := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  calc Real.log m.factorial ≤ Real.log ((m : ℝ) ^ m) :=
        Real.log_le_log (by exact_mod_cast Nat.factorial_pos m) h1
    _ = m * Real.log m := Real.log_pow _ _
    _ ≤ m * m := mul_le_mul_of_nonneg_left (Real.log_le_self hm0) hm0
    _ ≤ (N : ℝ) ^ 2 := by nlinarith
/-- 证明条件 SubmodCondCond_38。 -/ theorem submodSpanAux_19 : SubmodCondCond_38 := by
  intro hPL ν τ _ x n j ψ δ hψ hδ hyp
  classical
  obtain ⟨m, c, hli, hg, hspImpl⟩ := linearIndependentLeSubmod_4 x n j
  have hle : Submodule.span ℚ (x '' Set.range c) ≤ Submodule.span ℚ (x '' {t | n t < j}) := by
    refine Submodule.span_mono (Set.image_mono ?_)
    rintro _ ⟨i, rfl⟩
    exact hg.1 _ ⟨i, rfl⟩
  refine ⟨m, c, fun i => hg.1 _ ⟨i, rfl⟩, hli, by rw [Set.range_comp]; exact le_antisymm hle hspImpl,
    ?_⟩
  set S : ℕ := ∑ i, n (c i) with hS
  set D : (Fin m → ν) → ℚ := fun I => ((Matrix.of (x ∘ c)).submatrix id I).det with den12
  have hD : D ≠ 0 := by
    obtain ⟨I, hI⟩ := aevalNeZero_2 (Matrix.of (x ∘ c)) hli
    exact fun h => hI (congrFun h I)
  have hCardEqFintypeCardLeFinrank_2 : m ≤ card ν := by simpa using hli.fintype_card_le_finrank
  set E : ℝ := Real.log m.factorial + S * Real.log δ with hE
  have hloc : ∀ w : Option Nat.Primes, Real.log (⨆ I, elimPadicNorm w (D I)) ≤
      m * Real.log (⨆ l, elimPadicNorm w (ψ l)) + w.elim E fun _ => 0 := by
    intro w
    obtain ⟨M, hM⟩ : ∃ M, M = ⨆ l, elimPadicNorm w (ψ l) := ⟨_, rfl⟩
    rw [← hM]
    have hMPos : 0 < M := hM ▸ valuePos_289 hPL w hψ
    have hMvPolyEqBy_11 : ∀ l, elimPadicNorm w (ψ l) ≤ M := fun l => hM ▸ leCiSupFiniteRangeLe_4 w ψ l
    choose y hy1 hy2 using fun i => hyp w M hMvPolyEqBy_11 (c i) (hg.1 _ ⟨i, rfl⟩)
    have hbound : ∀ I, elimPadicNorm w (D I) ≤ w.elim (m.factorial : ℝ) (fun _ => 1) *
        (M ^ m * (w.elim δ fun _ => 1) ^ S) := by
      intro I
      have heq : D I = ((Matrix.of y).submatrix id I).det :=
        (matrixEq_1073 (x ∘ c) y (n ∘ c) (fun i => submodBound_75 hg hspImpl i (hy1 i)) I).symm
      rw [heq]
      have := detLeElim hPL w ((Matrix.of y).submatrix id I)
        (fun i => M * (w.elim δ fun _ => 1) ^ n (c i)) (fun i l => hy2 i (I l))
      rwa [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum] at this
    have hsup : ⨆ I, elimPadicNorm w (D I) ≤ w.elim (m.factorial : ℝ) (fun _ => 1) *
        (M ^ m * (w.elim δ fun _ => 1) ^ S) := by
      obtain ⟨I₀, -⟩ := Function.ne_iff.mp hD
      have : Nonempty (Fin m → ν) := ⟨I₀⟩
      exact ciSup_le hbound
    have hpos : 0 < ⨆ I, elimPadicNorm w (D I) := valuePos_289 hPL w hD
    refine (Real.log_le_log hpos hsup).trans (le_of_eq ?_)
    rcases w with _ | q
    · change Real.log ((m.factorial : ℝ) * (M ^ m * δ ^ S)) = (m : ℝ) * Real.log M + E
      rw [Real.log_mul (by exact_mod_cast (Nat.factorial_pos m).ne')
          (mul_pos (pow_pos hMPos _) (pow_pos hδ _)).ne',
        Real.log_mul (pow_pos hMPos _).ne' (pow_pos hδ _).ne', Real.log_pow, Real.log_pow, hE]
      ring
    · change Real.log (1 * (M ^ m * 1 ^ S)) = (m : ℝ) * Real.log M + 0
      rw [one_mul, one_pow, mul_one, Real.log_pow, add_zero]
  have hfinD := supportGtLog_20 hPL hD
  have hGcd_3 := supportGtLog_20 hPL hψ
  have hFiniteDimensionalEqIntermediate_2 :
      (Function.support fun w : Option Nat.Primes => w.elim E fun _ => (0 : ℝ)).Finite := by
    refine (Set.finite_singleton none).subset fun w hw => ?_
    rcases w with _ | q
    · rfl
    · exact absurd rfl hw
  have hSupportGt_2 : (Function.support fun w : Option Nat.Primes =>
      (m : ℝ) * Real.log (⨆ l, elimPadicNorm w (ψ l))).Finite :=
    hGcd_3.subset (Function.support_mul_subset_right (fun _ => (m : ℝ))
      fun w => Real.log (⨆ l, elimPadicNorm w (ψ l)))
  have hsum := finsum_le_finsum hfinD (hSupportGt_2.union hFiniteDimensionalEqIntermediate_2 |>.subset (Function.support_add _ _)) hloc
  rw [finsum_add_distrib hSupportGt_2 hFiniteDimensionalEqIntermediate_2, ← mul_finsum, primesEqLogHeight_2 hPL hψ,
    finsum_eq_single (fun w : Option Nat.Primes => w.elim E fun _ => (0 : ℝ)) none
    fun w hw => ?_] at hsum
  · have hfactImpl := logLePow_15 hCardEqFintypeCardLeFinrank_2
    change logHeight D ≤ _
    rw [← primesEqLogHeight_2 hPL hD]
    have hsum' : ∑ᶠ w : Option Nat.Primes, Real.log (⨆ I, elimPadicNorm w (D I)) ≤
        m * logHeight ψ + E := hsum
    rw [hE] at hsum'
    linarith
  · rcases w with _ | q
    · exact absurd rfl hw
    · rfl
end Arithmetic.V.SharpForm
end
end

/- P.M22689 -/
section
namespace Arithmetic.V.SharpForm
variable {Ω : Type} [Field Ω] {O : ValuationSubring Ω}
/-- 证明 O.valuation (y * z) < 1。 -/ private theorem valuationLtOne_159 {y z : Ω} (hy : O.valuation y < 1) (hz : O.valuation z ≤ 1) :
    O.valuation (y * z) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_right' hz).trans_lt hy
/-- 证明 O.valuation (y - z) < 1。 -/ private theorem valuationLtOne_61 {y z : Ω} (hy : O.valuation y < 1) (hz : O.valuation z < 1) :
    O.valuation (y - z) < 1 := by
  rw [sub_eq_add_neg]
  exact O.valuation.map_add_lt hy (by rwa [Valuation.map_neg])
/-- 证明 O.valuation y 非零。 -/ private theorem valuationNeZero {y : Ω} (hy : y ≠ 0) : O.valuation y ≠ 0 :=
  fun h => hy ((Valuation.zero_iff _).1 h)
/-- 证明 O.valuation (c⁻¹ * t) < 1。 -/ private theorem valuationLtOne_110 {t c : Ω} (ht : O.valuation t ≤ 1) (hc : 1 < O.valuation c) :
    O.valuation (c⁻¹ * t) < 1 := by
  have hc0 : O.valuation c ≠ 0 := ne_of_gt (zero_lt_one.trans hc)
  rw [map_mul, map_inv₀]
  by_contra h
  have h2 := mul_le_mul_right (not_lt.1 h) (O.valuation c)
  rw [mul_one, mul_inv_cancel_left₀ hc0] at h2
  exact absurd (h2.trans ht) (not_le.2 hc)
variable [CharZero Ω]
/-- 证明 O.valuation (D y / y) ≤ 1。 -/ private theorem valuationLeOne_92 {N : ℕ} {𝒲 : ValSubringNeZeroUnitGermData O N} {D : Derivation ℚ Ω Ω} {y : Ω}
    (h : 𝒲.SuccH D y) : O.valuation (D y / y) ≤ 1 := by
  rcases h with rfl | ⟨hy, hd⟩
  · simp
  · have hc : O.valuation (𝒲.ch y) ≤ 1 := (O.valuation_le_one_iff _).2 (𝒲.integral y hy)
    calc O.valuation (D y / y) = O.valuation ((D y / y - 𝒲.ch y) + 𝒲.ch y) := by
          rw [sub_add_cancel]
      _ ≤ max _ _ := O.valuation.map_add _ _
      _ ≤ 1 := max_le hd.le hc
/-- 证明条件 𝒲.SuccH D 1。 -/ private theorem unitMapOne {N : ℕ} (𝒲 : ValSubringNeZeroUnitGermData O N) (D : Derivation ℚ Ω Ω) : 𝒲.SuccH D 1 := by
  have h := 𝒲.unit 1 (map_one _)
  refine Or.inr ⟨h.1, ?_⟩
  rw [Derivation.map_one_eq_zero, zero_div, zero_sub, Valuation.map_neg]
  exact h.2
/-- 证明 ρ ∈ 𝒲.H。 -/ private theorem valuationMapAddEqOfLtLeftMem {N : ℕ} {𝒲 : ValSubringNeZeroUnitGermData O N} {D : Derivation ℚ Ω Ω} {ρ σ η : Ω}
    (hρ : ρ ≠ 0) (hσ : O.valuation σ = 1) (hη : O.valuation η < 1)
    (hq : 𝒲.SuccH D (ρ * (σ + η))) : ρ ∈ 𝒲.H := by
  have hu : O.valuation (σ + η) = 1 := by
    rw [O.valuation.map_add_eq_of_lt_left (by rwa [hσ]), hσ]
  have hu0 : σ + η ≠ 0 := by
    intro h
    rw [h, map_zero] at hu
    exact zero_ne_one hu
  have huH := (𝒲.unit _ hu).1
  rcases hq with hq | ⟨hMvPDvd, -⟩
  · exact absurd hq (mul_ne_zero hρ hu0)
  · have := (𝒲.mul _ hMvPDvd _ (𝒲.inv _ huH)).1
    rwa [mul_inv_cancel_right₀ hu0] at this
/-- 以 1 作为左端的上界。 -/ private theorem valuationLtOne_161 (hL : CharZeroValSubringCond_17) {N : ℕ} {𝒲 : ValSubringNeZeroUnitGermData O N}
    {D : Derivation ℚ Ω Ω} {ρ σ η : Ω} (hρ : ρ ≠ 0) (hMem_52 : ρ ∈ 𝒲.H)
    (valuationAux_94 : O.valuation (D ρ / ρ) ≤ 1) (hσ : O.valuation σ ≤ 1) (hη : O.valuation η < 1)
    (valuationAux_96 : O.valuation (D η) < 1) (hq : 𝒲.SuccH D (ρ * (σ + η))) :
    O.valuation (D σ + σ * (D ρ / ρ - 𝒲.ch ρ)) < 1 := by
  have hd : O.valuation (D ρ / ρ - 𝒲.ch ρ) ≤ 1 := by
    have hc : O.valuation (𝒲.ch ρ) ≤ 1 := (O.valuation_le_one_iff _).2 (𝒲.integral ρ hMem_52)
    exact (O.valuation.map_sub _ _).trans (max_le valuationAux_94 hc)
  have hu : O.valuation (σ + η) ≤ 1 := (O.valuation.map_add _ _).trans (max_le hσ hη.le)
  have key : D σ + σ * (D ρ / ρ - 𝒲.ch ρ) =
      (D (σ + η) + (σ + η) * (D ρ / ρ - 𝒲.ch ρ)) - D η - η * (D ρ / ρ - 𝒲.ch ρ) := by
    rw [map_add]
    ring
  rw [key]
  refine valuationLtOne_61 (valuationLtOne_61 ?_ valuationAux_96) (valuationLtOne_159 hη hd)
  generalize σ + η = u at hu hq
  rcases hq with hq | ⟨hMvPDvd, hNatDegreeStrictBound⟩
  · have hu0 : u = 0 := (mul_eq_zero.1 hq).resolve_left hρ
    rw [hu0, map_zero, zero_mul, add_zero, map_zero]
    exact zero_lt_one
  · have hu0 : u ≠ 0 := right_ne_zero_of_mul fun h => 𝒲.ne_zero (h ▸ hMvPDvd)
    have huH : u ∈ 𝒲.H := by
      have := (𝒲.mul _ hMvPDvd _ (𝒲.inv _ hMem_52)).1
      rwa [mul_comm ρ u, mul_inv_cancel_right₀ hρ] at this
    have hch := (𝒲.mul u huH ρ hMem_52).2
    have h3 := (hL Ω O N 𝒲 D).2.2.1 u huH ((O.valuation_le_one_iff _).1 hu)
    have diffExp : D (ρ * u) / (ρ * u) = D u / u + D ρ / ρ := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
    have key2Impl : D u + u * (D ρ / ρ - 𝒲.ch ρ) = (D u - u * (D u / u - 𝒲.ch u)) +
        u * ((D (ρ * u) / (ρ * u) - 𝒲.ch (ρ * u)) + (𝒲.ch (u * ρ) - 𝒲.ch u - 𝒲.ch ρ)) := by
      rw [diffExp, mul_comm ρ u]
      field_simp
      ring
    rw [key2Impl]
    refine O.valuation.map_add_lt h3 ?_
    rw [mul_comm]
    exact valuationLtOne_159 (O.valuation.map_add_lt hNatDegreeStrictBound hch) hu
/-- 选取 η 使 O.valuation η < 1。 -/ private theorem valuationStrictBound_46 (hL : CharZeroValSubringCond_17) (hE : CharZeroValSubringCond_18) {N n m : ℕ}
    (𝒲 : ValSubringNeZeroUnitGermData O N) (D : Derivation ℚ Ω Ω) {a ρ : Ω} {x : Fin n → Ω} {U : Finset (Fin n)}
    {l : Fin n} (ha : a ≠ 0) (hρ : ρ ≠ 0) (hna : 𝒲.SuccH D a) (hw : 𝒲.SuccH D (polynomialHasseDeriv a x m l))
    (hU : ∀ k, k ∈ U ↔ O.valuation (x l - x k) ≤ O.valuation ρ) (hcard : U.card = m + 1)
    (hfarAux : ∀ k ∉ U, 𝒲.SuccH D (x l - x k)) (valuationAux_94 : D ρ / ρ ∈ O)
    (hD : ∀ k, D (x l - x k) / (x l - x k) ∈ O) :
    ∃ η, O.valuation η < 1 ∧ O.valuation (D η) < 1 ∧
      𝒲.SuccH D (ρ * (∑ k ∈ U, (x l - x k) / ρ + η)) := by
  obtain ⟨h1, h2⟩ := hE Ω O n m a ρ x U l ha hρ hU hcard
  refine ⟨_, h1, h2 D valuationAux_94 hD, ?_⟩
  have hSubDistinct_2 : ∀ k ∈ Uᶜ, x l - x k ≠ 0 := by
    intro k hk h
    have := (hU k).not.1 (Finset.mem_compl.1 hk)
    rw [h, map_zero] at this
    exact this zero_le
  have hprodA : ∏ k ∈ Uᶜ, (x l - x k) ≠ 0 := Finset.prod_ne_zero_iff.2 hSubDistinct_2
  have hmul : ∀ y y', 𝒲.SuccH D y → 𝒲.SuccH D y' → 𝒲.SuccH D (y * y') :=
    fun y y' hy hy' => ((hL Ω O N 𝒲 D).1 y y' hy hy').1
  have hP : 𝒲.SuccH D (a * ∏ k ∈ Uᶜ, (x l - x k)) :=
    hmul _ _ hna (Finset.prod_induction _ _ hmul (unitMapOne 𝒲 D)
      fun k hk => hfarAux k (Finset.mem_compl.1 hk))
  have hq : 𝒲.SuccH D (polynomialHasseDeriv a x m l * (a * ∏ k ∈ Uᶜ, (x l - x k))⁻¹) :=
    hmul _ _ hw ((hL Ω O N 𝒲 D).1 _ _ hP hP).2.1
  convert hq using 1
  rw [add_sub_cancel]
  field_simp
/-- 反证得条件 𝒲.SuccH D (x i - x k)。 -/ private theorem pushNotAux_31 (hL : CharZeroValSubringCond_17) (hE : CharZeroValSubringCond_18) {N n : ℕ}
    (𝒲 : ValSubringNeZeroUnitGermData O N) (D : Derivation ℚ Ω Ω) {a : Ω} {x : Fin n → Ω} (hn : n ≤ N) (ha : a ≠ 0)
    (hna : 𝒲.SuccH D a) (hw : ∀ (m i : Fin n), 𝒲.SuccH D (polynomialHasseDeriv a x m i))
    (hD : ∀ i k, D (x i - x k) / (x i - x k) ∈ O) : ∀ i k, 𝒲.SuccH D (x i - x k) := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨i₀, k₀, h₀⟩ := hcon
  let S := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => ¬ 𝒲.SuccH D (x p.1 - x p.2)
  have hSneImpl : S.Nonempty := ⟨(i₀, k₀), by simpa [S] using h₀⟩
  obtain ⟨⟨i, k⟩, hp, hmax⟩ := S.exists_max_image (fun p => O.valuation (x p.1 - x p.2)) hSneImpl
  have hnot : ¬ 𝒲.SuccH D (x i - x k) := by simpa [S] using hp
  have hbig : ∀ l k', O.valuation (x i - x k) < O.valuation (x l - x k') →
      𝒲.SuccH D (x l - x k') := by
    intro l k' hlt
    by_contra h
    exact absurd (hmax (l, k') (by simpa [S] using h)) (not_le.2 hlt)
  have hρ : x i - x k ≠ 0 := fun h => hnot (Or.inl h)
  let U := (Finset.univ : Finset (Fin n)).filter
    fun l => O.valuation (x i - x l) ≤ O.valuation (x i - x k)
  have hIndepEqAlgIndependent : ∀ l, l ∈ U ↔ O.valuation (x i - x l) ≤ O.valuation (x i - x k) := by
    intro l
    simp [U]
  have hUkImpl : ∀ l, l ∈ U ↔ O.valuation (x k - x l) ≤ O.valuation (x i - x k) := by
    intro l
    rw [hIndepEqAlgIndependent]
    constructor
    · intro h
      have e : x k - x l = (x i - x l) + -(x i - x k) := by ring
      rw [e]
      exact (O.valuation.map_add _ _).trans (max_le h (by rw [Valuation.map_neg]))
    · intro h
      have e : x i - x l = (x k - x l) + (x i - x k) := by ring
      rw [e]
      exact (O.valuation.map_add _ _).trans (max_le h le_rfl)
  have hik : i ≠ k := fun h => hρ (by rw [h, sub_self])
  have hiU : i ∈ U := (hIndepEqAlgIndependent i).2 (by rw [sub_self, map_zero]; exact zero_le)
  have hLeRflEq : k ∈ U := (hIndepEqAlgIndependent k).2 le_rfl
  have hcard2 : 2 ≤ U.card := by
    have := Finset.card_le_card (Finset.insert_subset hiU (Finset.singleton_subset_iff.2 hLeRflEq))
    rwa [Finset.card_pair hik] at this
  have hCardEqCardLeUniv_3 : U.card ≤ n := (Finset.card_le_univ U).trans_eq (Fintype.card_fin n)
  obtain ⟨m, hm⟩ : ∃ m, U.card = m + 1 := ⟨U.card - 1, by omega⟩
  have hmn : m < n := by omega
  have hfarAux : ∀ l, (∀ k', k' ∈ U ↔ O.valuation (x l - x k') ≤ O.valuation (x i - x k)) →
      ∀ k' ∉ U, 𝒲.SuccH D (x l - x k') :=
    fun l hl k' hk' => hbig l k' (not_le.1 fun h => hk' ((hl k').2 h))
  have hBBound_11 : ∀ l, (∀ k', k' ∈ U ↔ O.valuation (x l - x k') ≤ O.valuation (x i - x k)) →
      O.valuation (∑ k' ∈ U, (x l - x k') / (x i - x k)) ≤ 1 := by
    intro l hl
    refine O.valuation.map_sum_le fun k' hk' => ?_
    rw [div_eq_inv_mul, map_mul, map_inv₀]
    calc (O.valuation (x i - x k))⁻¹ * O.valuation (x l - x k')
        ≤ (O.valuation (x i - x k))⁻¹ * O.valuation (x i - x k) :=
          mul_le_mul_right ((hl k').1 hk') _
      _ = 1 := inv_mul_cancel₀ (valuationNeZero hρ)
  obtain ⟨hValueNeZero_51, hNatEmbedding, hVal_20, hDegreeOfNeZero⟩ := valuationStrictBound_46 hL hE 𝒲 D ha hρ hna (hw ⟨m, hmn⟩ i) hIndepEqAlgIndependent hm
    (hfarAux i hIndepEqAlgIndependent) (hD i k) (hD i)
  obtain ⟨hCardEqDivNonneg, hMulEqGcongr_3, hVal_24, hEquivEq_2⟩ := valuationStrictBound_46 hL hE 𝒲 D ha hρ hna (hw ⟨m, hmn⟩ k) hUkImpl hm
    (hfarAux k hUkImpl) (hD i k) (hD k)
  have hdiff : ∑ l ∈ U, (x i - x l) / (x i - x k) - ∑ l ∈ U, (x k - x l) / (x i - x k) =
      (U.card : Ω) := by
    rw [← Finset.sum_sub_distrib, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← sub_div, sub_sub_sub_cancel_right, div_self hρ]
  have hcvImpl : O.valuation (U.card : Ω) = 1 := 𝒲.nat _ (by omega) (hCardEqCardLeUniv_3.trans hn)
  have hMem_52 : x i - x k ∈ 𝒲.H := by
    rcases (hBBound_11 i hIndepEqAlgIndependent).lt_or_eq with hi | hi
    · rcases (hBBound_11 k hUkImpl).lt_or_eq with hk | hk
      · have := valuationLtOne_61 hi hk
        rw [hdiff, hcvImpl] at this
        exact absurd this (lt_irrefl 1)
      · exact valuationMapAddEqOfLtLeftMem hρ hk hMulEqGcongr_3 hEquivEq_2
    · exact valuationMapAddEqOfLtLeftMem hρ hi hNatEmbedding hDegreeOfNeZero
  have valuationAux_94 := (O.valuation_le_one_iff _).2 (hD i k)
  have hsub := valuationLtOne_61 (valuationLtOne_161 hL hρ hMem_52 valuationAux_94 (hBBound_11 i hIndepEqAlgIndependent) hNatEmbedding hVal_20 hDegreeOfNeZero)
    (valuationLtOne_161 hL hρ hMem_52 valuationAux_94 (hBBound_11 k hUkImpl) hMulEqGcongr_3 hVal_24 hEquivEq_2)
  have e : ∀ s t d : Ω, D s + s * d - (D t + t * d) = D (s - t) + (s - t) * d := by
    intro s t d
    rw [map_sub]
    ring
  rw [e, hdiff, Derivation.map_natCast, zero_add, map_mul, hcvImpl, one_mul] at hsub
  exact hnot (Or.inr ⟨hMem_52, hsub⟩)
/-- 证明条件 ArithCond_258。 -/ theorem pushNotAux_15 : ArithCond_258 := by
  classical
  intro hL hE Ω _ _ O N n 𝒲 D a x hn ha hna hw
  have hD : ∀ i k, D (x i - x k) / (x i - x k) ∈ O := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i₀, k₀, h₀⟩ := hcon
    let T := (Finset.univ : Finset (Fin n × Fin n)).image
      fun p => D (x p.1 - x p.2) / (x p.1 - x p.2)
    have hT₀ : D (x i₀ - x k₀) / (x i₀ - x k₀) ∈ T :=
      Finset.mem_image_of_mem _ (Finset.mem_univ (i₀, k₀))
    obtain ⟨c, hcTImpl, hLogEqBy_89⟩ := T.exists_max_image O.valuation ⟨_, hT₀⟩
    obtain ⟨⟨i, k⟩, -, hTotalLePow⟩ := Finset.mem_image.1 hcTImpl
    have hc1 : 1 < O.valuation c :=
      (not_le.1 fun h => h₀ ((O.valuation_le_one_iff _).1 h)).trans_le (hLogEqBy_89 _ hT₀)
    have hc0 : c ≠ 0 := fun h => by rw [h, map_zero] at hc1; exact not_lt.2 zero_le hc1
    let hEqAux_85 : ValSubringNeZeroUnitGermData O N :=
      { H := {y | y ≠ 0}
        ch := fun _ => 0
        ne_zero := fun h => h rfl
        unit := fun y hy => ⟨fun h => by rw [h, map_zero] at hy; exact zero_ne_one hy, by simp⟩
        mul := fun y hy y' hy' => ⟨mul_ne_zero hy hy', by simp⟩
        inv := fun y hy => inv_ne_zero hy
        root := fun y j hj _ h hy => h (by rw [hy, zero_pow hj.ne'])
        integral := fun _ _ => O.zero_mem
        nat := 𝒲.nat }
    have hByEq_436 : ∀ y, 𝒲.SuccH D y → hEqAux_85.SuccH (c⁻¹ • D) y := by
      intro y hy
      by_cases hy0 : y = 0
      · exact Or.inl hy0
      · refine Or.inr ⟨hy0, ?_⟩
        change O.valuation ((c⁻¹ • D) y / y - 0) < 1
        rw [Derivation.smul_apply, smul_eq_mul, mul_div_assoc, sub_zero]
        exact valuationLtOne_110 (valuationLeOne_92 hy) hc1
    have hD' : ∀ i' k', (c⁻¹ • D) (x i' - x k') / (x i' - x k') ∈ O := by
      intro i' k'
      rw [← O.valuation_le_one_iff, Derivation.smul_apply, smul_eq_mul, mul_div_assoc, map_mul,
        map_inv₀]
      calc (O.valuation c)⁻¹ * O.valuation (D (x i' - x k') / (x i' - x k'))
          ≤ (O.valuation c)⁻¹ * O.valuation c :=
            mul_le_mul_right (hLogEqBy_89 _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i', k')))) _
        _ = 1 := inv_mul_cancel₀ (valuationNeZero hc0)
    rcases pushNotAux_31 hL hE hEqAux_85 (c⁻¹ • D) hn ha (hByEq_436 a hna)
      (fun m i => hByEq_436 _ (hw m i)) hD' i k with h | ⟨-, h⟩
    · rw [h, map_zero, zero_div] at hTotalLePow
      exact hc0 hTotalLePow.symm
    · change O.valuation ((c⁻¹ • D) (x i - x k) / (x i - x k) - 0) < 1 at h
      rw [Derivation.smul_apply, smul_eq_mul, mul_div_assoc, sub_zero, hTotalLePow,
        inv_mul_cancel₀ hc0, map_one] at h
      exact lt_irrefl _ h
  exact pushNotAux_31 hL hE 𝒲 D hn ha hna hw hD
end Arithmetic.V.SharpForm
end

end
