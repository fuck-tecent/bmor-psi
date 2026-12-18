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

/- P.M50352 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Height Arithmetic.V.EffectiveForm Arithmetic.V.RationalAbc
open Fintype (card)
/-- 给出 (B * R).det 的等价表达式。 -/ private theorem detEqSubmatrix {ν : Type} [Fintype ν] {m : ℕ} (B : Matrix (Fin m) ν ℚ)
    (R : Matrix ν (Fin m) ℚ) :
    (B * R).det = ∑ σ : Fin m → ν, (∏ t, R (σ t) t) * (B.submatrix id σ).det := by
  classical
  simp only [det_apply, Matrix.mul_apply, Finset.prod_univ_sum, Finset.smul_sum, Finset.mul_sum,
    submatrix_apply, id, Fintype.piFinset_univ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.prod_mul_distrib]
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> simp [h] <;> ring
/-- 给出 ((B * R)⁻¹ * B) a l 的等价表达式。 -/ private theorem mulEqUpdateCol {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ}
    (B : Matrix (Fin m) ν ℚ) (R : Matrix ν (Fin m) ℚ) (a : Fin m) (l : ν) :
    ((B * R)⁻¹ * B) a l = (B * R.updateCol a (Pi.single l 1)).det / (B * R).det := by
  have h₁ : B * R.updateCol a (Pi.single l 1) = (B * R).updateCol a fun b => B b l := by
    ext b c
    by_cases hc : c = a
    · subst hc
      simp [Matrix.mul_apply, Pi.single_apply]
    · simp [Matrix.mul_apply, hc]
  rw [h₁, ← cramer_apply, cramer_eq_adjugate_mulVec, inv_def, Ring.inverse_eq_inv']
  simp only [Matrix.mul_apply, mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring
/-- 以 Real.log K 作为对数高度的上界。 -/ private theorem logHeightLeTotalWeight_7 {ι : Type} [Finite ι] (x : ι → ℤ) (K : ℕ) (hK : 1 ≤ K)
    (hx : ∀ i, |x i| ≤ K) : logHeight (((↑) : ℤ → ℚ) ∘ x) ≤ Real.log K := by
  classical
  have := Fintype.ofFinite ι
  have hK' : (0 : ℝ) ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hK)
  by_cases h₀ : x = 0
  · subst h₀
    have : (((↑) : ℤ → ℚ) ∘ (0 : ι → ℤ)) = 0 := by ext; simp
    rw [this, logHeight_zero]
    exact hK'
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by simpa [funext_iff] using h₀
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨y, hy, hg⟩ := Finset.extract_gcd x Finset.univ_nonempty
  have hg₀ : Finset.univ.gcd x ≠ 0 := by
    intro h
    exact hi₀ (by rw [hy i₀ (Finset.mem_univ _), h, zero_mul])
  have hxy : ((↑) : ℤ → ℚ) ∘ x = ((Finset.univ.gcd x : ℤ) : ℚ) • (((↑) : ℤ → ℚ) ∘ y) := by
    ext i
    simp [hy i (Finset.mem_univ _)]
  rw [hxy, logHeight_smul_eq_logHeight _ (by exact_mod_cast hg₀), logHeight_eq_log_mulHeight]
  refine Real.log_le_log (mulHeight_pos _) ?_
  rw [Rat.mulHeight_eq_max_abs_of_gcd_eq_one hg]
  have hyx : ∀ i, |y i| ≤ (K : ℤ) := by
    intro i
    refine le_trans ?_ (hx i)
    rw [hy i (Finset.mem_univ _), abs_mul]
    have : (1 : ℤ) ≤ |Finset.univ.gcd x| := Int.one_le_abs hg₀
    nlinarith [abs_nonneg (y i)]
  have : (⨆ i, |y i|) ≤ (K : ℤ) := ciSup_le hyx
  exact_mod_cast this
/-- 估计对数高度的上界。 -/ private theorem detLeLog {ν : Type} [Fintype ν] {m : ℕ} (B : Matrix (Fin m) ν ℚ)
    (R₁ R₂ : Matrix ν (Fin m) ℤ) (K : ℕ) (hK : 1 ≤ K) (h₁ : ∀ l i, |R₁ l i| ≤ K)
    (h₂ : ∀ l i, |R₂ l i| ≤ K) :
    logHeight₁ ((B * R₁.map ((↑) : ℤ → ℚ)).det / (B * R₂.map ((↑) : ℤ → ℚ)).det) ≤
      logHeightSubmatrix B + m * Real.log (card ν) + m * Real.log K := by
  rw [logHeight₁_div_eq_logHeight]
  let R : Fin 2 → Matrix ν (Fin m) ℤ := ![R₁, R₂]
  let A : Fin 2 × (Fin m → ν) → ℤ := fun hGt_17 => ∏ t, R hGt_17.1 (hGt_17.2 t) t
  have hvAux : ![(B * R₁.map ((↑) : ℤ → ℚ)).det, (B * R₂.map ((↑) : ℤ → ℚ)).det] =
      fun j => ∑ σ, (((↑) : ℤ → ℚ) ∘ A) (j, σ) *
        (fun σ : Fin m → ν => (B.submatrix id σ).det) σ := by
    ext j
    fin_cases j <;> simp [A, R, detEqSubmatrix]
  rw [hvAux]
  refine (logHeight_linearMap_apply_le _ _).trans ?_
  have hA : logHeight (((↑) : ℤ → ℚ) ∘ A) ≤ Real.log ((K ^ m : ℕ) : ℝ) := by
    refine logHeightLeTotalWeight_7 A (K ^ m) (Nat.one_le_pow _ _ hK) fun hGt_17 => ?_
    have hR : ∀ l i, |R hGt_17.1 l i| ≤ K := by
      rcases hGt_17 with ⟨j, σ⟩
      fin_cases j
      · exact h₁
      · exact h₂
    simp only [A, Finset.abs_prod]
    push_cast
    calc ∏ t, |R hGt_17.1 (hGt_17.2 t) t| ≤ ∏ _t : Fin m, (K : ℤ) := by
          gcongr with t
          exact hR _ _
      _ = (K : ℤ) ^ m := by simp
  rw [NumberField.totalWeight_eq_finrank, Module.finrank_self, Nat.card_fun,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin] 
  push_cast at hA ⊢
  rw [Real.log_pow] at hA ⊢
  unfold logHeightSubmatrix
  linarith
/-- 用矩阵定义 matrixAux_827。 -/ private def matrixAux_827 {ν : Type} [DecidableEq ν] {m : ℕ} (I : Fin m → ν) : Matrix ν (Fin m) ℤ :=
  Matrix.of fun l j => if l = I j then 1 else 0
/-- 化简左端为 B.submatrix id I。 -/ private theorem submatrixEq_46 {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ}
    (B : Matrix (Fin m) ν ℚ) (I : Fin m → ν) :
    B * (matrixAux_827 I).map ((↑) : ℤ → ℚ) = B.submatrix id I := by
  ext a j
  simp [matrixAux_827, Matrix.mul_apply]
/-- 用矩阵定义 matrixAux_633。 -/ private def matrixAux_633 {ν : Type} [Fintype ν] {m : ℕ} (e : ν ≃ Fin (card ν)) (i : ℕ) :
    Matrix ν (Fin m) ℤ :=
  Matrix.of fun l j => ((e l : ℕ) : ℤ) ^ (j : ℕ) * (i : ℤ) ^ (e l : ℕ)
/-- 证明 a ^ j * i ^ a ≤ 2 ^ (3 * n ^ 2)。 -/ private theorem sizeBound_6 (a j i n : ℕ) (ha : a ≤ n) (hj : j ≤ n) (hi : i ≤ n ^ 2) :
    a ^ j * i ^ a ≤ 2 ^ (3 * n ^ 2) := by
  have h₁ : a ^ j ≤ 2 ^ (n ^ 2) :=
    calc a ^ j ≤ (2 ^ a) ^ j := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
      _ = 2 ^ (a * j) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (n ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hi' : i ≤ 2 ^ (2 * n) := by
    have hn : n ≤ 2 ^ n := (Nat.lt_two_pow_self).le
    calc i ≤ n ^ 2 := hi
      _ = n * n := sq n
      _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul hn hn
      _ = 2 ^ (2 * n) := by rw [← pow_add]; ring_nf
  have h₂ : i ^ a ≤ 2 ^ (2 * n ^ 2) :=
    calc i ^ a ≤ (2 ^ (2 * n)) ^ a := Nat.pow_le_pow_left hi' _
      _ = 2 ^ (2 * n * a) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (2 * n ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  calc a ^ j * i ^ a ≤ 2 ^ (n ^ 2) * 2 ^ (2 * n ^ 2) := Nat.mul_le_mul h₁ h₂
    _ = 2 ^ (3 * n ^ 2) := by rw [← pow_add]; ring_nf
/-- 以 2 ^ (3 * card ν ^ 2) 作为绝对值的上界。 -/ private theorem matrixCard_10 {ν : Type} [Fintype ν] {m : ℕ} (hm : m ≤ card ν)
    (e : ν ≃ Fin (card ν)) (i : ℕ) (hi : i ≤ card ν ^ 2) (l : ν) (j : Fin m) :
    |matrixAux_633 (m := m) e i l j| ≤ 2 ^ (3 * card ν ^ 2) := by
  have h := sizeBound_6 (e l) j i (card ν) (e l).2.le (j.2.le.trans hm) hi
  have h' : ((((e l : ℕ) ^ (j : ℕ) * i ^ (e l : ℕ) : ℕ)) : ℤ) ≤ ((2 ^ (3 * card ν ^ 2) : ℕ) : ℤ) :=
    by exact_mod_cast h
  simp only [matrixAux_633, of_apply]
  rw [abs_of_nonneg (by positivity)]
  push_cast at h'
  exact h'
/-- 选取满足所列约束的 i。 -/ private theorem existsCardMatrix {ν : Type} [Fintype ν] {m : ℕ} (hPCImpl : MatrixLinearIndependentCond_3)
    (e : ν ≃ Fin (card ν)) (p : ℕ) [Fact p.Prime] (hp : card ν ^ 2 < p)
    (B : Matrix (Fin m) ν ℚ) (I : Fin m → ν) (hI : (B.submatrix id I).det ≠ 0)
    (hint : ∀ a l, padicNorm p (((B.submatrix id I)⁻¹ * B) a l) ≤ 1) :
    ∃ i ≤ card ν ^ 2, (B * (matrixAux_633 (m := m) e i).map ((↑) : ℤ → ℚ)).det ≠ 0 ∧
      ∀ a l, padicNorm p (((B * (matrixAux_633 (m := m) e i).map ((↑) : ℤ → ℚ))⁻¹ * B) a l) ≤ 1 := by
  classical
  have hIsUnitEqIsUnitIffNeZero_4 : IsUnit (B.submatrix id I).det := isUnit_iff_ne_zero.mpr hI
  have hCIImpl : ∀ a b, ((B.submatrix id I)⁻¹ * B) a (I b) = if a = b then 1 else 0 := by
    intro a b
    have h : ((B.submatrix id I)⁻¹ * B).submatrix id I = 1 := by
      have : ((B.submatrix id I)⁻¹ * B).submatrix id I =
          (B.submatrix id I)⁻¹ * B.submatrix id I := by
        ext; simp [Matrix.mul_apply]
      rw [this, nonsing_inv_mul _ hIsUnitEqIsUnitIffNeZero_4]
    simpa [Matrix.one_apply] using congrFun (congrFun h a) b
  let C' : Matrix (Fin m) ν ℤ_[p] := Matrix.of fun a l =>
    ⟨((((B.submatrix id I)⁻¹ * B) a l : ℚ) : ℚ_[p]), by
      rw [PadicInt.mem_subring_iff, Padic.eq_padicNorm]; exact_mod_cast hint a l⟩
  have hPadicInt_2 : ∀ a b, C' a (I b) = if a = b then 1 else 0 := by
    intro a b
    apply Subtype.ext
    change ((((B.submatrix id I)⁻¹ * B) a (I b) : ℚ) : ℚ_[p]) = _
    rw [hCIImpl]
    split_ifs <;> simp
  have hlinAux : LinearIndependent (ZMod p) ((C'.map PadicInt.toZMod).submatrix id e.symm).row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg b
    have := congrFun hg (e (I b))
    simpa [row, hPadicInt_2, Finset.sum_apply, apply_ite] using this
  have hc : ∀ c : ℕ, 0 < c → c ≤ card ν ^ 2 → (c : ZMod p) ≠ 0 := by
    intro c hc0 hcnAux h
    rw [ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd hc0 h
    omega
  obtain ⟨i, hi, hdetAux⟩ := hPCImpl (ZMod p) m (card ν) _ hlinAux hc
  refine ⟨i, hi, ?_⟩
  let matrixMatrix_19 : Matrix ν (Fin m) ℚ := (matrixAux_633 (m := m) e i).map ((↑) : ℤ → ℚ)
  let M' : Matrix (Fin m) (Fin m) ℤ_[p] := C' * (matrixAux_633 (m := m) e i).map ((↑) : ℤ → ℤ_[p])
  have hEq34 : (C'.map PadicInt.toZMod).submatrix id e.symm * (Matrix.of fun (l : Fin (card ν))
      (j : Fin m) => ((l : ℕ) : ZMod p) ^ (j : ℕ) * (i : ZMod p) ^ (l : ℕ)) =
      M'.map PadicInt.toZMod := by
    simp only [M']
    rw [Matrix.map_mul]
    ext a j
    simp only [Matrix.mul_apply, submatrix_apply, id, of_apply]
    refine Fintype.sum_equiv e.symm _ _ fun l => ?_
    simp [matrixAux_633]
  have hunit : IsUnit M'.det := by
    have h0 : PadicInt.toZMod M'.det ≠ 0 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, ← hEq34]
      exact hdetAux
    by_contra hnuImpl
    apply h0
    have hmem : M'.det ∈ IsLocalRing.maximalIdeal ℤ_[p] := (IsLocalRing.mem_maximalIdeal _).mpr hnuImpl
    rw [← PadicInt.ker_toZMod] at hmem
    exact hmem
  have hmapAux : M'.map PadicInt.Coe.ringHom =
      ((B.submatrix id I)⁻¹ * B * matrixMatrix_19).map (Rat.castHom ℚ_[p]) := by
    simp only [M']
    rw [Matrix.map_mul, Matrix.map_mul]
    congr 1
  have hSubmatrixDistinct : ((B.submatrix id I)⁻¹ * B * matrixMatrix_19).det ≠ 0 := by
    intro h
    have h1 : PadicInt.Coe.ringHom M'.det = 0 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hmapAux, ← RingHom.mapMatrix_apply,
        ← RingHom.map_det, h, map_zero]
    exact (hunit.map PadicInt.Coe.ringHom).ne_zero h1
  have placeAux_29 : (B * matrixMatrix_19).det ≠ 0 := by
    rw [Matrix.mul_assoc, det_mul] at hSubmatrixDistinct
    exact right_ne_zero_of_mul hSubmatrixDistinct
  have hX : ((B.submatrix id I)⁻¹ * B * matrixMatrix_19)⁻¹ * ((B.submatrix id I)⁻¹ * B) = (B * matrixMatrix_19)⁻¹ * B := by
    rw [Matrix.mul_assoc, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hIsUnitEqIsUnitIffNeZero_4, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left _ _ hIsUnitEqIsUnitIffNeZero_4]
  refine ⟨placeAux_29, fun a l => ?_⟩
  rw [← hX]
  have hNu : IsUnit (((B.submatrix id I)⁻¹ * B * matrixMatrix_19).map (Rat.castHom ℚ_[p])).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero _).mpr hSubmatrixDistinct)
  have hXY : (((B.submatrix id I)⁻¹ * B * matrixMatrix_19)⁻¹ * ((B.submatrix id I)⁻¹ * B)).map
      (Rat.castHom ℚ_[p]) = (M'⁻¹ * C').map PadicInt.Coe.ringHom := by
    have h1 : ((B.submatrix id I)⁻¹ * B * matrixMatrix_19).map (Rat.castHom ℚ_[p]) *
        (((B.submatrix id I)⁻¹ * B * matrixMatrix_19)⁻¹ * ((B.submatrix id I)⁻¹ * B)).map (Rat.castHom ℚ_[p]) =
        ((B.submatrix id I)⁻¹ * B).map (Rat.castHom ℚ_[p]) := by
      rw [← Matrix.map_mul, mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hSubmatrixDistinct)]
    have h2 : ((B.submatrix id I)⁻¹ * B * matrixMatrix_19).map (Rat.castHom ℚ_[p]) *
        (M'⁻¹ * C').map PadicInt.Coe.ringHom =
          ((B.submatrix id I)⁻¹ * B).map (Rat.castHom ℚ_[p]) := by
      rw [← hmapAux, ← Matrix.map_mul, mul_nonsing_inv_cancel_left _ _ hunit]
      ext a l
      rfl
    rw [← nonsing_inv_mul_cancel_left _ ((((B.submatrix id I)⁻¹ * B * matrixMatrix_19)⁻¹ *
      ((B.submatrix id I)⁻¹ * B)).map (Rat.castHom ℚ_[p])) hNu, h1, ← h2,
      nonsing_inv_mul_cancel_left _ _ hNu]
  have h3 := congrFun (congrFun hXY a) l
  simp only [map_apply] at h3
  have h4 : ‖((((((B.submatrix id I)⁻¹ * B * matrixMatrix_19)⁻¹ * ((B.submatrix id I)⁻¹ * B)) a l : ℚ)) :
      ℚ_[p])‖ ≤ 1 := by
    have : (Rat.castHom ℚ_[p]) ((((B.submatrix id I)⁻¹ * B * matrixMatrix_19)⁻¹ *
        ((B.submatrix id I)⁻¹ * B)) a l) = ((((B.submatrix id I)⁻¹ * B * matrixMatrix_19)⁻¹ *
        ((B.submatrix id I)⁻¹ * B)) a l : ℚ_[p]) := rfl
    rw [← this, h3]
    exact PadicInt.norm_le_one _
  rw [Padic.eq_padicNorm] at h4
  exact_mod_cast h4
/-- 以 5 * (n : ℝ) ^ 3 作为左端的上界。 -/ private theorem logLePow_114 (m n : ℕ) (hm : m ≤ n) :
    m * Real.log n + m * Real.log ((2 ^ (3 * n ^ 2) : ℕ) : ℝ) ≤ 5 * (n : ℝ) ^ 3 := by
  have hMLeR_2 : (m : ℝ) ≤ n := by exact_mod_cast hm
  have hLogLeAdd_2 : Real.log n ≤ n := Real.log_le_self (Nat.cast_nonneg _)
  have hLogEqLogNatCastNonneg_19 : 0 ≤ Real.log n := Real.log_natCast_nonneg _
  have hl2Aux : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hLogEqLogPos_13 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have diffExp : Real.log ((2 ^ (3 * n ^ 2) : ℕ) : ℝ) = 3 * (n : ℝ) ^ 2 * Real.log 2 := by
    push_cast
    rw [Real.log_pow]
    push_cast
    ring
  have hn : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith
  have t₁ : (m : ℝ) * Real.log n ≤ n * n := mul_le_mul hMLeR_2 hLogLeAdd_2 hLogEqLogNatCastNonneg_19 (Nat.cast_nonneg _)
  have t₂ : (m : ℝ) * (3 * (n : ℝ) ^ 2 * Real.log 2) ≤ n * (3 * (n : ℝ) ^ 2 * 1) :=
    mul_le_mul hMLeR_2 (by gcongr) (by positivity) (Nat.cast_nonneg _)
  rw [diffExp]
  nlinarith
/-- 证明条件 GermCond。 -/ theorem uniformPointsCard : GermCond := by
  intro hPL uniformPoints_4 hPCImpl ν _ m B hB
  classical
  have hm : m ≤ card ν := by
    have := hB.fintype_card_le_finrank
    simpa [Module.finrank_fintype_fun_eq_card] using this
  choose I primesAux_29 hIle using fun w : Option Nat.Primes =>
    uniformPoints_4 ℚ ν (Fin m) (ModularFormHeights.surjIffVal w) (fun _ => 1) B (fun _ => one_ne_zero) hB
  have diffExp : ∀ w, matrixAux_80 (fun _ : ν => (1 : ℚ)) B (I w) = B.submatrix id (I w) := by
    intro w
    ext a b
    simp [matrixAux_80]
  have hOnePointDistinct : ∀ w, (B.submatrix id (I w)).det ≠ 0 := fun w => by simpa [diffExp] using primesAux_29 w
  have hSubmatrixEqBy : ∀ w a l, elimPadicNorm w (((B.submatrix id (I w))⁻¹ * B) a l) ≤ 1 := by
    intro w a l
    have := hIle w a l
    simp only [diffExp, div_one] at this
    rwa [hPL.1] at this
  let e : ν ≃ Fin (card ν) := Fintype.equivFin ν
  let primesPrime_2 : ℕ → Option Nat.Primes := fun k => if h : k.Prime then some ⟨k, h⟩ else none
  let coord : Finset (Matrix ν (Fin m) ℤ) :=
    (Finset.range (card ν ^ 2 + 1)).image fun k => matrixAux_827 (I (primesPrime_2 k))
  let power : Finset (Matrix ν (Fin m) ℤ) :=
    (Finset.range (card ν ^ 2 + 1)).image fun i => matrixAux_633 e i
  have hbound : ∀ Q ∈ coord ∪ power, ∀ l i, |Q l i| ≤ 2 ^ (3 * card ν ^ 2) := by
    intro Q hQ l i
    rcases Finset.mem_union.mp hQ with hQ | hQ
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hQ
      simp only [matrixAux_827, of_apply]
      split_ifs
      · rw [abs_one]
        exact one_le_pow₀ (by norm_num)
      · rw [abs_zero]
        positivity
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hQ
      exact matrixCard_10 hm e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) l i
  have carrier15 : ∀ Q ∈ coord ∪ power, ∀ a l,
      logHeight₁ (((B * Q.map ((↑) : ℤ → ℚ))⁻¹ * B) a l) ≤ logHeightSubmatrix B + 5 * card ν ^ 3 := by
    intro Q hQ a l
    rw [mulEqUpdateCol]
    have hupd : (Q.map ((↑) : ℤ → ℚ)).updateCol a (Pi.single l 1) =
        (Q.updateCol a (Pi.single l 1)).map ((↑) : ℤ → ℚ) := by
      ext l' j
      by_cases hj : j = a
      · subst hj
        by_cases hl : l' = l
        · subst hl
          simp
        · simp [hl]
      · simp [hj]
    rw [hupd]
    have hK : 1 ≤ 2 ^ (3 * card ν ^ 2) := Nat.one_le_two_pow
    refine (detLeLog B _ Q (2 ^ (3 * card ν ^ 2)) hK ?_ ?_).trans ?_
    · intro l' j
      by_cases hj : j = a
      · subst hj
        by_cases hl : l' = l
        · subst hl
          simp only [updateCol_self, Pi.single_eq_same, abs_one]
          exact_mod_cast hK
        · simp only [updateCol_self, Pi.single_apply, hl, ite_false, abs_zero]
          positivity
      · simp only [updateCol_ne hj]
        exact_mod_cast hbound Q hQ l' j
    · intro l' j
      exact_mod_cast hbound Q hQ l' j
    · have := logLePow_114 m (card ν) hm
      linarith
  refine ⟨(coord ∪ power).filter fun Q => (B * Q.map ((↑) : ℤ → ℚ)).det ≠ 0, ?_, ?_, ?_⟩
  · calc _ ≤ (coord ∪ power).card := Finset.card_filter_le _ _
      _ ≤ coord.card + power.card := Finset.card_union_le _ _
      _ ≤ (card ν ^ 2 + 1) + (card ν ^ 2 + 1) :=
          (add_le_add) (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp))
      _ = 2 * card ν ^ 2 + 2 := by ring
  · intro Q hQ
    obtain ⟨hQ, hdetAux⟩ := Finset.mem_filter.mp hQ
    exact ⟨hbound Q hQ, hdetAux, carrier15 Q hQ⟩
  · have hcoord : ∀ k ≤ card ν ^ 2, ∃ Q ∈ (coord ∪ power).filter
        (fun Q => (B * Q.map ((↑) : ℤ → ℚ)).det ≠ 0),
        (∀ i l, elimPadicNorm (primesPrime_2 k) (((B * Q.map ((↑) : ℤ → ℚ))⁻¹ * B) i l) ≤ 1) ∧
          (primesPrime_2 k = none → ∀ i, ∑ l, |Q l i| ≤ 1) := by
      intro k hk
      refine ⟨matrixAux_827 (I (primesPrime_2 k)), Finset.mem_filter.mpr ⟨Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩), ?_⟩, ?_, ?_⟩
      · rw [submatrixEq_46]
        exact hOnePointDistinct _
      · intro i l
        rw [submatrixEq_46]
        exact hSubmatrixEqBy _ i l
      · intro _ i
        simp only [matrixAux_827, of_apply]
        rw [Finset.sum_congr rfl fun l _ => apply_ite (fun x : ℤ => |x|) _ _ _]
        simp
    intro w
    rcases w with _ | q
    · have := hcoord 0 (Nat.zero_le _)
      simpa [primesPrime_2, Nat.not_prime_zero] using this
    · by_cases hqnAux : (q : ℕ) ≤ card ν ^ 2
      · have hw : primesPrime_2 q = some q := by
          simp only [primesPrime_2, q.2, dite_true]
          exact congrArg some (Subtype.ext rfl)
        have := hcoord q hqnAux
        rw [hw] at this
        exact this
      · have : Fact (q : ℕ).Prime := ⟨q.2⟩
        obtain ⟨i, hi, hdetAux, hint⟩ := existsCardMatrix hPCImpl e (q : ℕ) (by omega) B (I (some q))
          (hOnePointDistinct _) fun a l => by
            have := hSubmatrixEqBy (some q) a l
            simp only [elimPadicNorm, Option.elim] at this
            exact_mod_cast this
        refine ⟨matrixAux_633 e i, Finset.mem_filter.mpr ⟨Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩), hdetAux⟩,
          fun a l => ?_, fun h => absurd h (by simp)⟩
        simp only [elimPadicNorm, Option.elim]
        exact_mod_cast hint a l
end Arithmetic.V.SharpForm
end
end

/- P.M30287 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
section Point
variable {K F : Type} [Field K] [Field F] (z : PtA K F)
/-- 证明 z.val y = z.φ ⟨y, h⟩。 -/ private theorem pointEq {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [PtA.val, h]
/-- 证明 z.val (a * b) = z.val a * z.val b。 -/ private theorem algMap2 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [pointEq z (z.A.mul_mem ha hb), pointEq z ha, pointEq z hb, ← map_mul]; rfl
/-- 证明 z.val (a - b) = z.val a - z.val b。 -/ private theorem valuationBound_11 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a - b) = z.val a - z.val b := by
  rw [pointEq z (z.A.sub_mem ha hb), pointEq z ha, pointEq z hb, ← map_sub]; rfl
/-- 证明 z.val (a + b) = z.val a + z.val b。 -/ private theorem addNeRat {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a + b) = z.val a + z.val b := by
  rw [pointEq z (z.A.add_mem ha hb), pointEq z ha, pointEq z hb, ← map_add]; rfl
/-- 证明 z.val 1 = 1。 -/ private theorem valEqOne : z.val 1 = 1 := by
  rw [pointEq z z.A.one_mem, ← map_one z.φ]; rfl
/-- 证明 z.val 0 = 0。 -/ private theorem valEqZero2 : z.val 0 = 0 := by
  rw [pointEq z z.A.zero_mem, ← map_zero z.φ]; rfl
/-- 证明 z.val (m : K) = m。 -/ private theorem padicValIntEq (m : ℤ) : z.val (m : K) = m := by
  rw [pointEq z (intCast_mem z.A m), ← map_intCast z.φ m]; rfl
/-- 证明 z.val (m : K) = m。 -/ private theorem padicValNatEq (m : ℕ) : z.val (m : K) = m := by
  simpa using padicValIntEq z m
/-- 证明 y⁻¹ ∈ z.A 等条件。 -/ private theorem algebraMapMulInvCancelMem (hz : EffectiveLogDerivatives.SubmonoidEtaleCoordinatesIsOpenData z) {y : K} (hy : y ∈ z.A)
    (h0 : z.val y ≠ 0) : y⁻¹ ∈ z.A ∧ z.val y⁻¹ = (z.val y)⁻¹ := by
  have hi := hz y hy h0
  refine ⟨hi, ?_⟩
  have hy0 : y ≠ 0 := by rintro rfl; exact h0 (valEqZero2 z)
  have h := algMap2 z hy hi
  rw [mul_inv_cancel₀ hy0, valEqOne] at h
  exact (inv_eq_of_mul_eq_one_right h.symm).symm
/-- 证明 (r : K) ∈ z.A ∧ z.val (r : K) = r。 -/ private theorem rEq_5 [CharZero F] (hz : EffectiveLogDerivatives.SubmonoidEtaleCoordinatesIsOpenData z) (r : ℚ) :
    (r : K) ∈ z.A ∧ z.val (r : K) = r := by
  have hd : z.val (r.den : K) ≠ 0 := by
    rw [padicValNatEq]; exact Nat.cast_ne_zero.2 r.den_ne_zero
  obtain ⟨hi, hvAux⟩ := algebraMapMulInvCancelMem z hz (natCast_mem z.A r.den) hd
  have hr : (r : K) = (r.num : K) * (r.den : K)⁻¹ := by rw [Rat.cast_def, div_eq_mul_inv]
  rw [hr]
  refine ⟨z.A.mul_mem (intCast_mem z.A r.num) hi, ?_⟩
  rw [algMap2 z (intCast_mem z.A r.num) hi, hvAux, padicValIntEq, padicValNatEq, ← div_eq_mul_inv,
    Rat.cast_def]
variable (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w)
include hw
/-- 证明 w j = 1。 -/ private theorem oneEq_313 {q j : ℕ} (hq : q.Prime) (hwq : w q < 1) (hj : ¬ q ∣ j) :
    w j = 1 := by
  have hle : ∀ m : ℤ, w m ≤ 1 := fun m =>
    hw.apply_intCast_le_one (by simp) w.map_one (fun x => w.map_neg x)
  have hj1 : w (j : F) ≤ 1 := by exact_mod_cast hle j
  refine le_antisymm hj1 (not_lt.1 fun hlt => ?_)
  obtain ⟨a, b, hab⟩ : IsCoprime (j : ℤ) (q : ℤ) :=
    Nat.isCoprime_iff_coprime.2 (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hq).2 hj))
  have h1 : ((a : F) * j + (b : F) * q) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → F) hab
  have h := hw ((a : F) * j) ((b : F) * q)
  rw [h1, w.map_one, map_mul, map_mul] at h
  have ha := hle a
  have hb := hle b
  have ha0 := w.nonneg (a : F)
  have hb0Aux := w.nonneg (b : F)
  have hq0Aux := w.nonneg (q : F)
  have hj0 := w.nonneg (j : F)
  rcases le_max_iff.1 h with h | h <;> nlinarith
/-- 用赋值定义 subringAux_445。 -/ private def subringAux_445 : Subring K :=
  { carrier := {y | y ∈ z.A ∧ w (z.val y) ≤ 1}
    mul_mem' := fun {a b} ha hb => ⟨z.A.mul_mem ha.1 hb.1, by
      rw [algMap2 z ha.1 hb.1, map_mul]
      nlinarith [w.nonneg (z.val a), w.nonneg (z.val b), ha.2, hb.2]⟩
    one_mem' := ⟨z.A.one_mem, by rw [valEqOne, w.map_one]⟩
  , add_mem' := fun {a b} ha hb => ⟨z.A.add_mem ha.1 hb.1, by
      rw [addNeRat z ha.1 hb.1]
      exact (hw _ _).trans (max_le ha.2 hb.2)⟩
    zero_mem' := ⟨z.A.zero_mem, by rw [valEqZero2, w.map_zero]; exact zero_le_one⟩
    neg_mem' := fun {a} ha => ⟨z.A.neg_mem ha.1, by
      rw [← zero_sub, valuationBound_11 z z.A.zero_mem ha.1, valEqZero2, zero_sub, w.map_neg]; exact ha.2⟩ }
/-- 选取满足所列约束的 h。 -/ private theorem existsIsUnitSubring (hz : EffectiveLogDerivatives.SubmonoidEtaleCoordinatesIsOpenData z) {y : K} (hy : y ∈ z.A)
    (h1 : w (z.val y) = 1) : ∃ h, IsUnit (⟨y, h⟩ : subringAux_445 z w hw) := by
  have h0 : z.val y ≠ 0 := by
    intro h; rw [h, w.map_zero] at h1; exact zero_ne_one h1
  obtain ⟨hi, hvAux⟩ := algebraMapMulInvCancelMem z hz hy h0
  have hy0 : y ≠ 0 := by rintro rfl; exact h0 (valEqZero2 z)
  refine ⟨⟨hy, h1.le⟩, isUnit_iff_exists_inv.2 ⟨⟨y⁻¹, hi, ?_⟩, Subtype.ext (mul_inv_cancel₀ hy0)⟩⟩
  rw [hvAux, map_inv₀, h1, inv_one]
/-- 证明条件 IsLocalRing (subringAux_445 z w hw)。 -/ private theorem isLocalRingSubring (hz : EffectiveLogDerivatives.SubmonoidEtaleCoordinatesIsOpenData z) :
    IsLocalRing (subringAux_445 z w hw) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun ⟨y, hy, hy1⟩ => ?_
  rcases hy1.lt_or_eq with hlt | heq
  · right
    have hm : 1 - y ∈ z.A := z.A.sub_mem z.A.one_mem hy
    have hvAux : w (z.val (1 - y)) = 1 := by
      rw [valuationBound_11 z z.A.one_mem hy, valEqOne]
      refine le_antisymm ?_ ?_
      · have h := hw 1 (-z.val y)
        rw [← sub_eq_add_neg, w.map_one, w.map_neg] at h
        exact h.trans (max_le le_rfl hlt.le)
      · have h := hw (1 - z.val y) (z.val y)
        rw [sub_add_cancel, w.map_one] at h
        rcases le_max_iff.1 h with h | h
        · exact h
        · exact absurd h (not_le.2 hlt)
    obtain ⟨h, hu⟩ := existsIsUnitSubring z w hw hz hm hvAux
    exact hu
  · left
    obtain ⟨h, hu⟩ := existsIsUnitSubring z w hw hz hy heq
    exact hu
/-- 选取满足所列约束的 O。 -/ private theorem valuationEq_28 (hz : EffectiveLogDerivatives.SubmonoidEtaleCoordinatesIsOpenData z) (L : Type) [Field L] [Algebra K L] :
    ∃ O : ValuationSubring L, ∀ f ∈ z.A, (w (z.val f) ≤ 1 → algebraMap K L f ∈ O) ∧
      (w (z.val f) < 1 → O.valuation (algebraMap K L f) < 1) ∧
      (w (z.val f) = 1 → O.valuation (algebraMap K L f) = 1) := by
  have := isLocalRingSubring z w hw hz
  obtain ⟨O, hO, hloc⟩ :=
    IsLocalRing.exists_factor_valuationRing ((algebraMap K L).comp (subringAux_445 z w hw).subtype)
  refine ⟨O, fun f hf => ⟨fun h => hO ⟨f, hf, h⟩, fun h => ?_, fun h => ?_⟩⟩
  · have hmem : algebraMap K L f ∈ O := hO ⟨f, hf, h.le⟩
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hmem) fun h1 => ?_
    have hu : IsUnit (((algebraMap K L).comp (subringAux_445 z w hw).subtype).codRestrict
        O.toSubring hO ⟨f, hf, h.le⟩) := (O.valuation_eq_one_iff ⟨_, hmem⟩).2 h1
    obtain ⟨⟨g, hgA, hEvalEqZero⟩, hfg⟩ := (hloc.map_nonunit _ hu).exists_right_inv
    have hfg' : f * g = 1 := congrArg Subtype.val hfg
    have h2 : w (z.val (f * g)) = w (z.val 1) := by rw [hfg']
    rw [algMap2 z hf hgA, valEqOne, map_mul, w.map_one] at h2
    nlinarith [w.nonneg (z.val f), w.nonneg (z.val g)]
  · obtain ⟨hb, hu⟩ := existsIsUnitSubring z w hw hz hf h
    exact (O.valuation_eq_one_iff _).1
      (hu.map (((algebraMap K L).comp (subringAux_445 z w hw).subtype).codRestrict O.toSubring hO))
end Point
section Weight
variable {Ω : Type} [Field Ω] [CharZero Ω] (O : ValuationSubring Ω) (q : ℕ)
/-- 规定 0 < j 等条件。 -/ private def ValCond_41 (y : Ω) (j a b : ℕ) : Prop :=
  0 < j ∧ ¬ q ∣ j ∧ O.valuation (y ^ j * (q : Ω) ^ b) = O.valuation ((q : Ω) ^ a)
omit [CharZero Ω] in
/-- 给出 ((a : ℤ) - b) * j' 的等价表达式。 -/ private theorem mulEq_1035 (hq : O.valuation (q : Ω) < 1) (hq0Aux : (q : Ω) ≠ 0) {y : Ω}
    {j a b j' a' b' : ℕ} (h : ValCond_41 O q y j a b) (h' : ValCond_41 O q y j' a' b') :
    ((a : ℤ) - b) * j' = ((a' : ℤ) - b') * j := by
  have e1 : (q : Ω) ^ (a * j' + b' * j) = ((q : Ω) ^ a) ^ j' * (q : Ω) ^ (b' * j) := by ring
  have e2 : (y ^ j * (q : Ω) ^ b) ^ j' * (q : Ω) ^ (b' * j) =
      (y ^ j' * (q : Ω) ^ b') ^ j * (q : Ω) ^ (b * j') := by ring
  have e3A : (q : Ω) ^ (a' * j + b * j') = ((q : Ω) ^ a') ^ j * (q : Ω) ^ (b * j') := by ring
  have hvAux : O.valuation ((q : Ω) ^ (a * j' + b' * j)) =
      O.valuation ((q : Ω) ^ (a' * j + b * j')) := by
    rw [e1, e3A, map_mul, map_mul, map_pow O.valuation ((q : Ω) ^ a) j',
      map_pow O.valuation ((q : Ω) ^ a') j, ← h.2.2, ← h'.2.2, ← map_pow, ← map_pow,
      ← map_mul, ← map_mul, e2]
  rw [map_pow, map_pow] at hvAux
  have hpos : 0 < O.valuation (q : Ω) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hq0Aux
  have hn := pow_right_injective₀ hpos (ne_of_lt hq) hvAux
  have hz := congrArg (Nat.cast : ℕ → ℤ) hn
  push_cast at hz
  linear_combination hz
/-- 由 y 构造 valuationCond_64。 -/ private def valuationCond_64 : Set Ω := {y | ∃ j a b, ValCond_41 O q y j a b}
open Classical in
/-- 区分条件成立与否，分段定义 valuationCond_77。 -/ private def valuationCond_77 (ρ : ℚ) (y : Ω) : ℚ :=
  if h : ∃ j a b, ValCond_41 O q y j a b then
    ρ * ((h.choose_spec.choose : ℚ) - h.choose_spec.choose_spec.choose) / h.choose
  else 0
omit [CharZero Ω] in
/-- 给出 valuationCond_77 O q ρ y 的等价表达式。 -/ private theorem valuationCondEqMul (hq : O.valuation (q : Ω) < 1) (hq0Aux : (q : Ω) ≠ 0) (ρ : ℚ)
    {y : Ω} {j a b : ℕ} (h : ValCond_41 O q y j a b) :
    valuationCond_77 O q ρ y = ρ * ((a : ℚ) - b) / j := by
  unfold valuationCond_77
  split
  swap
  · exact absurd (⟨j, a, b, h⟩ : ∃ j a b, ValCond_41 O q y j a b) ‹_›
  rename_i hex
  have spec := hex.choose_spec.choose_spec.choose_spec
  have key := mulEq_1035 O q hq hq0Aux spec h
  rw [div_eq_div_iff (Nat.cast_ne_zero.2 spec.1.ne') (Nat.cast_ne_zero.2 h.1.ne')]
  have keyA := congrArg (Int.cast : ℤ → ℚ) key
  push_cast at keyA
  linear_combination ρ * keyA
omit [CharZero Ω] in
/-- 证明 y 非零。 -/ private theorem yNeZero_9 (hq0Aux : (q : Ω) ≠ 0) {y : Ω} {j a b : ℕ}
    (h : ValCond_41 O q y j a b) : y ≠ 0 := by
  rintro rfl
  have h2 := h.2.2
  rw [zero_pow h.1.ne', zero_mul, map_zero] at h2
  exact pow_ne_zero a hq0Aux ((Valuation.zero_iff _).1 h2.symm)
/-- 用赋值定义 valuationCondNeZero。 -/ private def valuationCondNeZero (n : ℕ) (ρ : ℚ) (hq : q.Prime) (hn : n < q) (hqv : O.valuation (q : Ω) < 1)
    (hq0Aux : (q : Ω) ≠ 0) (hunit : ∀ j : ℕ, ¬ q ∣ j → O.valuation (j : Ω) = 1)
    (hρ : (ρ : Ω) ∈ O) : ValSubringNeZeroUnitGermData O n where
  H := valuationCond_64 O q
  ch y := (valuationCond_77 O q ρ y : Ω)
  ne_zero := fun ⟨_, _, _, h⟩ => yNeZero_9 O q hq0Aux h rfl
  unit := fun y hy => by
    have hc : ValCond_41 O q y 1 0 0 := ⟨one_pos, hq.not_dvd_one, by simp [hy]⟩
    refine ⟨⟨1, 0, 0, hc⟩, ?_⟩
    rw [valuationCondEqMul O q hqv hq0Aux ρ hc]
    simp
  mul := fun y ⟨j, a, b, hy⟩ y' ⟨j', a', b', hy'⟩ => by
    have hc : ValCond_41 O q (y * y') (j * j') (a * j' + a' * j) (b * j' + b' * j) := by
      refine ⟨Nat.mul_pos hy.1 hy'.1, fun hd => (hq.dvd_mul.1 hd).elim hy.2.1 hy'.2.1, ?_⟩
      have e1 : (y * y') ^ (j * j') * (q : Ω) ^ (b * j' + b' * j) =
          (y ^ j * (q : Ω) ^ b) ^ j' * (y' ^ j' * (q : Ω) ^ b') ^ j := by ring
      have e2 : (q : Ω) ^ (a * j' + a' * j) = ((q : Ω) ^ a) ^ j' * ((q : Ω) ^ a') ^ j := by ring
      rw [e1, e2, map_mul, map_mul, map_pow O.valuation (y ^ j * (q : Ω) ^ b) j',
        map_pow O.valuation (y' ^ j' * (q : Ω) ^ b') j, hy.2.2, hy'.2.2,
        map_pow O.valuation ((q : Ω) ^ a) j', map_pow O.valuation ((q : Ω) ^ a') j]
    refine ⟨⟨_, _, _, hc⟩, ?_⟩
    rw [valuationCondEqMul O q hqv hq0Aux ρ hc, valuationCondEqMul O q hqv hq0Aux ρ hy,
      valuationCondEqMul O q hqv hq0Aux ρ hy']
    have hj : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hy.1.ne'
    have hj' : (j' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hy'.1.ne'
    have h0 : ρ * (((a * j' + a' * j : ℕ) : ℚ) - ((b * j' + b' * j : ℕ) : ℚ)) / ((j * j' : ℕ) : ℚ)
        - ρ * ((a : ℚ) - b) / j - ρ * ((a' : ℚ) - b') / j' = 0 := by
      push_cast; field_simp; ring
    rw [← Rat.cast_sub, ← Rat.cast_sub, h0, Rat.cast_zero, map_zero]
    exact zero_lt_one
  inv := fun y ⟨j, a, b, hy⟩ => by
    have hy0 := yNeZero_9 O q hq0Aux hy
    refine ⟨j, b, a, hy.1, hy.2.1, ?_⟩
    calc O.valuation (y⁻¹ ^ j * (q : Ω) ^ a)
        = O.valuation (y⁻¹ ^ j) * O.valuation (y ^ j * (q : Ω) ^ b) := by rw [map_mul, hy.2.2]
      _ = O.valuation (y⁻¹ ^ j * (y ^ j * (q : Ω) ^ b)) := (map_mul _ _ _).symm
      _ = O.valuation ((q : Ω) ^ b) := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hy0, one_pow, one_mul]
  root := fun y j' hj' hIsLtEq_2 ⟨j, a, b, hy⟩ =>
    ⟨j' * j, a, b, Nat.mul_pos hj' hy.1,
      fun hd => (hq.dvd_mul.1 hd).elim (Nat.not_dvd_of_pos_of_lt hj' (by omega)) hy.2.1,
      by rw [pow_mul]; exact hy.2.2⟩
  integral := fun y ⟨j, a, b, hy⟩ => by
    rw [valuationCondEqMul O q hqv hq0Aux ρ hy]
    have hj : (j : Ω)⁻¹ ∈ O :=
      (O.valuation_le_one_iff _).1 (by rw [map_inv₀, hunit j hy.2.1, inv_one])
    have he : ((ρ * ((a : ℚ) - b) / j : ℚ) : Ω) = (ρ : Ω) * ((a : Ω) - b) * (j : Ω)⁻¹ := by
      push_cast; ring
    rw [he]
    exact mul_mem (mul_mem hρ (sub_mem (natCast_mem O a) (natCast_mem O b))) hj
  nat := fun j hj hjn => hunit j (Nat.not_dvd_of_pos_of_lt hj (by omega))
/-- 证明所列各项赋值条件。 -/ private theorem hunitEqMul (n : ℕ) (ρ : ℚ) (hq : q.Prime) (hn : n < q)
    (hqv : O.valuation (q : Ω) < 1) (hq0Aux : (q : Ω) ≠ 0)
    (hunit : ∀ j : ℕ, ¬ q ∣ j → O.valuation (j : Ω) = 1) (hρ : (ρ : Ω) ∈ O) {y : Ω} {a b : ℕ}
    (h : ValCond_41 O q y 1 a b) :
    y ∈ (valuationCondNeZero O q n ρ hq hn hqv hq0Aux hunit hρ).H ∧
      (valuationCondNeZero O q n ρ hq hn hqv hq0Aux hunit hρ).ch y = ((ρ * ((a : ℚ) - b) : ℚ) : Ω) := by
  refine ⟨⟨1, a, b, h⟩, ?_⟩
  change ((valuationCond_77 O q ρ y : ℚ) : Ω) = _
  rw [valuationCondEqMul O q hqv hq0Aux ρ h, Nat.cast_one, div_one]
end Weight
/-- 证明条件 CharZeroPointCond_6。 -/ theorem charZeroAlgClosure : CharZeroPointCond_6 := by
  intro K F _ _ _ _ z n q ρ w hz hq hnq hw hwq hLe_83
  have : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  obtain ⟨O, hO⟩ := valuationEq_28 z w hw hz (AlgebraicClosure K)
  have hgt : ∀ f ∈ z.A, 1 < w (z.val f) → algebraMap K (AlgebraicClosure K) f ∉ O := by
    intro f hf hlt hmem
    have h0 : z.val f ≠ 0 := by
      intro h; rw [h, w.map_zero] at hlt; linarith
    have rEqZero : f ≠ 0 := by rintro rfl; exact h0 (valEqZero2 z)
    obtain ⟨hi, hvAux⟩ := algebraMapMulInvCancelMem z hz hf h0
    have hlt' : O.valuation (algebraMap K (AlgebraicClosure K) f⁻¹) < 1 :=
      (hO _ hi).2.1 (by rw [hvAux, map_inv₀]; exact inv_lt_one_of_one_lt₀ hlt)
    have h1 : O.valuation (algebraMap K (AlgebraicClosure K) f) *
        O.valuation (algebraMap K (AlgebraicClosure K) f⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ rEqZero, map_one, map_one]
    have hle := (O.valuation_le_one_iff _).2 hmem
    have h2 : O.valuation (algebraMap K (AlgebraicClosure K) f) *
        O.valuation (algebraMap K (AlgebraicClosure K) f⁻¹) ≤
        O.valuation (algebraMap K (AlgebraicClosure K) f⁻¹) := mul_le_of_le_one_left zero_le hle
    rw [h1] at h2
    exact lt_irrefl _ (h2.trans_lt hlt')
  have hq0Aux : (q : AlgebraicClosure K) ≠ 0 := by
    rw [← map_natCast (algebraMap K (AlgebraicClosure K))]
    exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hq.ne_zero)
  have polynomialAeval_26 : O.valuation (q : AlgebraicClosure K) < 1 := by
    have h := (hO q (natCast_mem z.A q)).2.1 (by rw [padicValNatEq]; exact hwq)
    rwa [map_natCast] at h
  have hunit : ∀ j : ℕ, ¬ q ∣ j → O.valuation (j : AlgebraicClosure K) = 1 := fun j hj => by
    have h := (hO j (natCast_mem z.A j)).2.2
      (by rw [padicValNatEq]; exact oneEq_313 w hw hq hwq hj)
    rwa [map_natCast] at h
  have hρ : (ρ : AlgebraicClosure K) ∈ O := by
    obtain ⟨hm, hvAux⟩ := rEq_5 z hz ρ
    have h := (hO _ hm).1 (by rw [hvAux]; exact hLe_83)
    rwa [map_ratCast] at h
  refine ⟨O, valuationCondNeZero O q n ρ hq hnq polynomialAeval_26 hq0Aux hunit hρ, fun y => ⟨_, rfl⟩, fun f hf => ?_⟩
  dsimp only
  refine ⟨⟨(hO f hf).1, fun h => not_lt.1 fun h' => hgt f hf h' h⟩, ⟨(hO f hf).2.1, fun h => ?_⟩,
    fun e he => ?_⟩
  · have hle : w (z.val f) ≤ 1 :=
      not_lt.1 fun h' => hgt f hf h' ((O.valuation_le_one_iff _).1 h.le)
    refine lt_of_le_of_ne hle fun h1 => ?_
    rw [(hO f hf).2.2 h1] at h
    exact lt_irrefl _ h
  · have hNeZeroIffDistinct_4 : w (q : F) ≠ 0 := (w.ne_zero_iff).2 (Nat.cast_ne_zero.2 hq.ne_zero)
    have hab : (e.toNat : ℤ) - ((-e).toNat : ℤ) = e := Int.toNat_sub_toNat_neg e
    have hgA : f * ((q ^ (-e).toNat : ℕ) : K) ∈ z.A := z.A.mul_mem hf (natCast_mem z.A _)
    have submodSubfield_5 : ((q ^ e.toNat : ℕ) : K) ∈ z.A := natCast_mem z.A _
    have listHeightLog : z.val ((q ^ e.toNat : ℕ) : K) ≠ 0 := by
      rw [padicValNatEq]; exact Nat.cast_ne_zero.2 (pow_ne_zero _ hq.ne_zero)
    have hMem_25 : w (z.val (f * ((q ^ (-e).toNat : ℕ) : K))) = w (z.val ((q ^ e.toNat : ℕ) : K)) := by
      rw [algMap2 z hf (natCast_mem z.A _), padicValNatEq, padicValNatEq, map_mul, he]
      push_cast
      rw [map_pow, map_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hNeZeroIffDistinct_4]
      congr 1
      omega
    obtain ⟨hi, hvAux⟩ := algebraMapMulInvCancelMem z hz submodSubfield_5 listHeightLog
    have hkA := z.A.mul_mem hgA hi
    have hk : w (z.val (f * ((q ^ (-e).toNat : ℕ) : K) * ((q ^ e.toNat : ℕ) : K)⁻¹)) = 1 := by
      rw [algMap2 z hgA hi, hvAux, map_mul, map_inv₀, hMem_25]
      exact mul_inv_cancel₀ ((w.ne_zero_iff).2 listHeightLog)
    have zMod_270 := (hO _ hkA).2.2 hk
    have hAlgebraMapDistinct_2 : algebraMap K (AlgebraicClosure K) ((q ^ e.toNat : ℕ) : K) ≠ 0 :=
      (map_ne_zero _).2 (Nat.cast_ne_zero.2 (pow_ne_zero _ hq.ne_zero))
    have hc : ValCond_41 O q (algebraMap K (AlgebraicClosure K) f) 1 e.toNat (-e).toNat := by
      refine ⟨one_pos, hq.not_dvd_one, ?_⟩
      have hsplit : algebraMap K (AlgebraicClosure K) f ^ 1 * (q : AlgebraicClosure K) ^ (-e).toNat
          = algebraMap K (AlgebraicClosure K)
              (f * ((q ^ (-e).toNat : ℕ) : K) * ((q ^ e.toNat : ℕ) : K)⁻¹) *
            algebraMap K (AlgebraicClosure K) ((q ^ e.toNat : ℕ) : K) := by
        rw [map_mul, map_mul, map_inv₀, mul_assoc, inv_mul_cancel₀ hAlgebraMapDistinct_2, mul_one, pow_one]
        simp
      rw [hsplit, map_mul, zMod_270, one_mul]
      simp
    obtain ⟨hH, hch⟩ := hunitEqMul O q n ρ hq hnq polynomialAeval_26 hq0Aux hunit hρ hc
    refine ⟨hH, hch.trans ?_⟩
    have hToNatEq_2 : ((e.toNat : ℚ) - ((-e).toNat : ℚ)) = (e : ℚ) := by exact_mod_cast hab
    rw [hToNatEq_2]
end Arithmetic.V.SharpForm
end
end

/- P.M79104 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Height Arithmetic.V.EffectiveForm Arithmetic.V.RationalAbc
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer supportCoeff)
open Fintype (card)
/-- 证明 z.val y = z.φ y。 -/ private theorem eval13 {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PtA K F) (y : z.A) :
    z.val y = z.φ y := by
  simp [Arithmetic.V.PtA.val]
/-- 由外延性得 (P.map z.A.subtype).map z.val = P.map z.φ。 -/ private theorem subtypeEq_14 {K F α β : Type} [Field K] [Field F] (z : Arithmetic.V.PtA K F)
    (P : Matrix α β z.A) : (P.map z.A.subtype).map z.val = P.map z.φ := by
  ext i k
  exact eval13 z (P i k)
/-- 给出 (M * N).map z.val 的等价表达式。 -/ private theorem mulEq_399 {K F α β γ : Type} [Field K] [Field F] [Fintype β]
    (z : Arithmetic.V.PtA K F) (M : Matrix α β K) (N : Matrix β γ K) (hM : ∀ i k, M i k ∈ z.A)
    (hN : ∀ k l, N k l ∈ z.A) :
    (M * N).map z.val = M.map z.val * N.map z.val := by
  obtain ⟨M', rfl⟩ : ∃ M' : Matrix α β z.A, M'.map z.A.subtype = M :=
    ⟨Matrix.of fun i k => ⟨M i k, hM i k⟩, rfl⟩
  obtain ⟨N', rfl⟩ : ∃ N' : Matrix β γ z.A, N'.map z.A.subtype = N :=
    ⟨Matrix.of fun i k => ⟨N i k, hN i k⟩, rfl⟩
  rw [← Matrix.map_mul, subtypeEq_14, subtypeEq_14, subtypeEq_14, Matrix.map_mul]
/-- 证明 z.val M.det = (M.map z.val).det。 -/ private theorem detEqMatrix {K F α : Type} [Field K] [Field F] [Fintype α] [DecidableEq α]
    (z : Arithmetic.V.PtA K F) (M : Matrix α α K) (hM : ∀ i k, M i k ∈ z.A) :
    z.val M.det = (M.map z.val).det := by
  obtain ⟨M', rfl⟩ : ∃ M' : Matrix α α z.A, M'.map z.A.subtype = M :=
    ⟨Matrix.of fun i k => ⟨M i k, hM i k⟩, rfl⟩
  have h1 : (M'.map z.A.subtype).det = z.A.subtype M'.det := (RingHom.map_det _ _).symm
  rw [h1, subtypeEq_14]
  exact (eval13 z _).trans (RingHom.map_det _ _)
/-- 证明 z.val (c : K) = c。 -/ private theorem valuationEqUnder_2 {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PtA K F) (c : ℤ) :
    z.val (c : K) = c := by
  have h := eval13 z (c : z.A)
  rw [map_intCast] at h
  simpa using h
/-- 证明 z.val (0 : K) = 0。 -/ private theorem pointValueZeroByRestriction {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PtA K F) :
    z.val (0 : K) = 0 := by
  simpa using valuationEqUnder_2 z 0
/-- 证明 z.val (x + c) = z.val x + c。 -/ private theorem addEq_744 {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PtA K F) {x : K}
    (hx : x ∈ z.A) (c : ℤ) : z.val (x + c) = z.val x + c := by
  have h := eval13 z (⟨x, hx⟩ + c)
  rw [map_add, map_intCast, ← eval13 z ⟨x, hx⟩] at h
  simpa using h
/-- 估计 supportCoeff (P + R) 的上界。 -/ private theorem supportCoeffBound_51 {σ : Type} (P R : MvPolynomial σ ℤ) :
    supportCoeff (P + R) ≤ supportCoeff P + supportCoeff R := by
  classical
  unfold supportCoeff
  calc ∑ d ∈ (P + R).support, ((P + R).coeff d).natAbs
      ≤ ∑ d ∈ P.support ∪ R.support, ((P + R).coeff d).natAbs :=
        Finset.sum_le_sum_of_subset MvPolynomial.support_add
    _ ≤ ∑ d ∈ P.support ∪ R.support, ((P.coeff d).natAbs + (R.coeff d).natAbs) :=
        Finset.sum_le_sum fun d _ => by simpa using Int.natAbs_add_le (P.coeff d) (R.coeff d)
    _ = _ := by
        rw [Finset.sum_add_distrib]
        congr 1
        · refine (Finset.sum_subset Finset.subset_union_left fun d _ hd => ?_).symm
          simp only [MvPolynomial.mem_support_iff, not_not] at hd
          simp [hd]
        · refine (Finset.sum_subset Finset.subset_union_right fun d _ hd => ?_).symm
          simp only [MvPolynomial.mem_support_iff, not_not] at hd
          simp [hd]
/-- 估计 supportCoeff (∑ t ∈ s, P t) 的上界。 -/ private theorem supportCoeffBound_44 {σ τ : Type} (s : Finset τ) (P : τ → MvPolynomial σ ℤ) :
    supportCoeff (∑ t ∈ s, P t) ≤ ∑ t ∈ s, supportCoeff (P t) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [supportCoeff]
  · intro t s ht ih
    rw [Finset.sum_insert ht, Finset.sum_insert ht]
    exact (supportCoeffBound_51 _ _).trans (Nat.add_le_add_left ih _)
/-- 以 c.natAbs 作为系数大小的上界。 -/ private theorem supportCoeffLeNatAbs {σ : Type} (d : σ →₀ ℕ) (c : ℤ) :
    supportCoeff (MvPolynomial.monomial d c) ≤ c.natAbs := by
  classical
  unfold supportCoeff
  by_cases hc : c = 0
  · simp [hc]
  · rw [MvPolynomial.support_monomial]
    simp [hc]
/-- 以 c.natAbs 作为系数大小的上界。 -/ private theorem mvPolyLeNatAbs {σ : Type} (i : σ) (c : ℤ) :
    supportCoeff (MvPolynomial.C c * MvPolynomial.X i) ≤ c.natAbs := by
  rw [← pow_one (MvPolynomial.X i), MvPolynomial.C_mul_X_pow_eq_monomial]
  exact supportCoeffLeNatAbs _ _
/-- 以 1 作为系数大小的上界。 -/ private theorem supportCoeffLeOne_5 {σ : Type} (i k : σ) :
    supportCoeff (MvPolynomial.X i * MvPolynomial.X k : MvPolynomial σ ℤ) ≤ 1 := by
  simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  exact supportCoeffLeNatAbs _ _
/-- 以 c.natAbs 作为系数大小的上界。 -/ private theorem supportCoeffLeNatAbs_4 {σ : Type} (c : ℤ) :
    supportCoeff (MvPolynomial.C c : MvPolynomial σ ℤ) ≤ c.natAbs := by
  rw [MvPolynomial.C_apply]
  exact supportCoeffLeNatAbs _ _
/-- 证明 size L ≤ size L'。 -/ private theorem sizeBound_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)
/-- 证明 2 ^ t ≤ X ^ size L。 -/ private theorem powLeSize_2 {t L X : ℕ} (ht : t ≤ L) (hX : 2 ≤ X) : 2 ^ t ≤ X ^ size L := by
  have h1 : L ≤ size L := by
    unfold size
    exact ((Nat.lt_two_pow_self).le.trans (Nat.lt_two_pow_self).le)
  exact (Nat.pow_le_pow_right two_pos (ht.trans h1)).trans (Nat.pow_le_pow_left hX _)
/-- 证明 2 ≤ size L。 -/ private theorem sizeBound_4P2377 (L : ℕ) : 2 ≤ size L := by
  unfold size
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right two_pos (Nat.one_le_two_pow)
/-- 证明条件 𝒢.MidMask a X L' k'。 -/ private theorem sizeDim (𝒢 : Germ ℚ) {a X L L' k k' : ℕ} (h : 𝒢.MidMask a X L k) (hL : a ≤ L')
    (hle : L' + dimA a k' ≤ L + dimA a k) : 𝒢.MidMask a X L' k' := by
  obtain ⟨h1, -, h3, h4⟩ := h
  exact ⟨h1, hL, h3, fun H hH hS => h4 H hH ⟨hS.1.trans (sizeBound_2 hle),
    hS.2.trans (Nat.pow_le_pow_right (by omega) (sizeBound_2 hle))⟩⟩
/-- 以 dimA a 5 作为左端的上界。 -/ private theorem dimBound_29 (a : ℕ) : dimA a 3 + dimA a 1 + dimA a 2 + dimA a 1 ≤ dimA a 5 := by
  unfold dimA
  set c := 1000 * (a + 1)
  have hc : 4 ≤ c := by omega
  have h2 : 4 ≤ c ^ 2 := hc.trans (Nat.le_self_pow (by norm_num) c)
  have h13 : c ≤ c ^ 3 := Nat.le_self_pow (by norm_num) c
  have h23 : c ^ 2 ≤ c ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e : c ^ 5 = c ^ 2 * c ^ 3 := by ring
  rw [e, pow_one]
  nlinarith
/-- 证明 dimA a k ≤ dimA a k'。 -/ private theorem dimBound_8 (a : ℕ) {k k' : ℕ} (h : k ≤ k') : dimA a k ≤ dimA a k' :=
  Nat.pow_le_pow_right (by positivity) h
/-- 证明函数属于指定子环且规模受控。 -/ private theorem sizedAux_2 (updateAux_19 : CharZeroGermCond) (𝒢 : Germ ℚ) {X L L' : ℕ} {f : 𝒢.K} (hX : 1 ≤ X)
    (hL : L ≤ L') (h : 𝒢.CoeffEvalH X L f) : 𝒢.CoeffEvalH X L' f :=
  (updateAux_19 ℚ 𝒢 0 X L).1 X L' f hX le_rfl hL h
/-- 证明有限和满足 CoeffEvalH 条件。 -/ private theorem dimAux_23 (updateAux_19 : CharZeroGermCond) (𝒢 : Germ ℚ) {a X L : ℕ} {ι : Type} [Fintype ι]
    (y : ι → 𝒢.K) (c : ι → ℤ) (hs : 𝒢.s ≤ a) (hALeL : a ≤ L) (hX : 2 ≤ X) (hcard : card ι ≤ 2 ^ a)
    (hy : ∀ i, 𝒢.CoeffEvalH X L (y i)) (hc : ∑ i, (c i).natAbs ≤ 2 ^ L) :
    𝒢.CoeffEvalH X (L + dimA a 1) (∑ i, y i * (c i : 𝒢.K)) := by
  have hS : MatDer X (size L) (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i) := by
    refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_), ?_⟩
    · refine ((MvPolynomial.totalDegree_mul _ _).trans ?_).trans
        ((by norm_num : 1 ≤ 2).trans (sizeBound_4P2377 L))
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
    · exact (supportCoeffBound_44 _ _).trans ((Finset.sum_le_sum fun i _ => mvPolyLeNatAbs i (c i)).trans
        (hc.trans (powLeSize_2 le_rfl hX)))
  have h := (updateAux_19 ℚ 𝒢 a X L).2.2.2.1 ι y _ hs hALeL hX hcard hy hS
  simpa [mul_comm] using h
/-- 证明有限和满足 CoeffEvalH 条件。 -/ private theorem dimAux_24 (updateAux_19 : CharZeroGermCond) (𝒢 : Germ ℚ) {a X L : ℕ} {μ : Type} [Fintype μ]
    (y z : μ → 𝒢.K) (c : ℤ) (hs : 𝒢.s ≤ a) (hALeL : a ≤ L) (hX : 2 ≤ X) (hcard : 2 * card μ ≤ 2 ^ a)
    (hy : ∀ k, 𝒢.CoeffEvalH X L (y k)) (hz : ∀ k, 𝒢.CoeffEvalH X L (z k)) (hc : card μ + c.natAbs ≤ 2 ^ L) :
    𝒢.CoeffEvalH X (L + dimA a 1) (∑ k, y k * z k + c) := by
  have hS : MatDer X (size L) (∑ k, MvPolynomial.X (Sum.inl k) * MvPolynomial.X (Sum.inr k) +
      MvPolynomial.C c : MvPolynomial (μ ⊕ μ) ℤ) := by
    refine ⟨(MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_), ?_⟩
    · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
      refine ((MvPolynomial.totalDegree_mul _ _).trans ?_).trans (sizeBound_4P2377 L)
      simp
    · rw [MvPolynomial.totalDegree_C]
      exact Nat.zero_le _
    · refine (supportCoeffBound_51 _ _).trans (le_trans ?_ (hc.trans (powLeSize_2 le_rfl hX)))
      refine Nat.add_le_add ((supportCoeffBound_44 _ _).trans ?_) (supportCoeffLeNatAbs_4 c)
      refine (Finset.sum_le_sum fun k _ => supportCoeffLeOne_5 _ _).trans ?_
      simp
  have hyz : ∀ i, 𝒢.CoeffEvalH X L (Sum.elim y z i) := fun i => by cases i <;> simp [hy, hz]
  have h := (updateAux_19 ℚ 𝒢 a X L).2.2.2.1 (μ ⊕ μ) (Sum.elim y z) _ hs hALeL hX
    (by simpa [Fintype.card_sum, two_mul] using hcard) hyz hS
  simpa using h
/-- 证明条件 SubmodCondCond_35。 -/ theorem cardEqZeroOrPos : SubmodCondCond_35 := by
  intro updateAux_19 hgateAux germCond_6 originAux 𝒢 a X L j h κ ν _ _ v Ψ uniformPointsHbasisApply ha hj htargetAux_2 hΨ hH
  obtain ⟨m, B, hLinearIndependentEqBy, hExistsLinearIndependentGen, coeffAux_57⟩ := hH
  have hpowA : card ν ≤ card ν ^ 2 ∧ card ν ^ 2 ≤ card ν ^ 4 := by
    rcases Nat.eq_zero_or_pos (card ν) with h0 | h0
    · simp [h0]
    · exact ⟨Nat.le_self_pow (by norm_num) _, Nat.pow_le_pow_right h0 (by norm_num)⟩
  have hna : card ν ≤ a := by linarith [hpowA.1, hpowA.2]
  have ha2Aux : a < 2 ^ a := Nat.lt_two_pow_self
  have hs : 𝒢.s ≤ a := uniformPointsHbasisApply.1
  have hALeL : a ≤ L := uniformPointsHbasisApply.2.1
  have hX : 2 ≤ X := uniformPointsHbasisApply.2.2.1
  have hLogNonneg_2 := dimBound_29 a
  have matroidAux_2 : 𝒢.MidMask a X L 4 :=
    sizeDim 𝒢 uniformPointsHbasisApply hALeL (Nat.add_le_add_left (dimBound_8 a (by norm_num)) L)
  have hR3 : 𝒢.MidMask a X (L + dimA a 3 + dimA a 1) 2 := sizeDim 𝒢 uniformPointsHbasisApply (by omega) (by omega)
  obtain ⟨hHspan_7, m', ℓ, hlen, hMulVecEq, hli, hspanA⟩ := originAux 𝒢 a X L j κ ν v Ψ matroidAux_2 hna hj htargetAux_2 hΨ
  have hmm : m' = m := by
    have e1 := finrank_span_eq_card hli
    have e2 := finrank_span_eq_card hLinearIndependentEqBy
    rw [hspanA] at e1
    rw [hExistsLinearIndependentGen] at e2
    simpa using e1.symm.trans e2
  subst hmm
  have hmn : m' ≤ card ν := by simpa using hLinearIndependentEqBy.fintype_card_le_finrank
  set R : Matrix (Fin m') ν 𝒢.K := Matrix.of fun i l => foldrAux_4 v (ℓ i) (Ψ l) with hSmEqMaxSm
  have hDimEq_8 : ∀ i l, 𝒢.CoeffEvalH X (L + dimA a 3) (R i l) := fun i l => hHspan_7 (ℓ i) (hlen i).le l
  have hRA : ∀ i l, R i l ∈ 𝒢.z.A := fun i l => (hDimEq_8 i l).1
  obtain ⟨T, hRT⟩ : ∃ T : Matrix (Fin m') (Fin m') ℚ, R.map 𝒢.z.val = T * B := by
    have hc : ∀ i, ∃ c : Fin m' → ℚ, ∑ k, c k • B.row k = (R.map 𝒢.z.val) i := fun i => by
      rw [← Submodule.mem_span_range_iff_exists_fun, hExistsLinearIndependentGen, ← hspanA]
      exact Submodule.subset_span ⟨i, rfl⟩
    choose c hc using hc
    refine ⟨Matrix.of c, ?_⟩
    ext i l
    rw [← hc i]
    simp [Matrix.mul_apply, Finset.sum_apply, Matrix.row]
  have hDetDistinct_6 : T.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc0, hcTImpl⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    refine hc0 (funext (Fintype.linearIndependent_iff.1 hli c ?_))
    have h1 : c ᵥ* R.map 𝒢.z.val = 0 := by
      rw [hRT, ← Matrix.vecMul_vecMul, hcTImpl, Matrix.zero_vecMul]
    rw [← h1]
    ext l
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply, hSmEqMaxSm]
  obtain ⟨𝒬, hOff_7, offAux, hw⟩ := germCond_6 ν m' B hLinearIndependentEqBy
  have hLogEqBy_60 : card ν ≤ 2 ^ a := by omega
  have key : ∀ Q ∈ 𝒬, IsUnit (R * Q.map ((↑) : ℤ → 𝒢.K)).det ∧ ∀ i l,
      ((R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ * R) i l ∈ 𝒢.z.A ∧
      𝒢.z.val (((R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ * R) i l) = ((B * Q.map ((↑) : ℤ → ℚ))⁻¹ * B) i l ∧
      ∀ c : ℤ, c.natAbs ≤ 1 →
        𝒢.CoeffEvalH X (L + dimA a 5) (((R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ * R) i l + c) := by
    intro Q hQ
    obtain ⟨hQb, hOff_5, -⟩ := offAux Q hQ
    have hsum : ∀ k, ∑ l, (Q l k).natAbs ≤ 2 ^ (L + dimA a 3) := fun k => by
      calc ∑ l, (Q l k).natAbs ≤ ∑ _l : ν, 2 ^ (3 * card ν ^ 2) :=
            Finset.sum_le_sum fun l _ => by
              have h1 := hQb l k
              rw [Int.abs_eq_natAbs] at h1
              exact_mod_cast h1
        _ = card ν * 2 ^ (3 * card ν ^ 2) := by simp
        _ ≤ 2 ^ card ν * 2 ^ (3 * card ν ^ 2) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
        _ = 2 ^ (card ν + 3 * card ν ^ 2) := (pow_add _ _ _).symm
        _ ≤ 2 ^ (L + dimA a 3) := Nat.pow_le_pow_right two_pos (by linarith [hpowA.1, hpowA.2])
    have hDimEq_2 : ∀ i k, 𝒢.CoeffEvalH X (L + dimA a 3 + dimA a 1) ((R * Q.map ((↑) : ℤ → 𝒢.K)) i k) :=
      fun i k => by
        have h1 := dimAux_23 updateAux_19 𝒢 (R i) (fun l => Q l k) hs (by omega) hX hLogEqBy_60
          (fun l => hDimEq_8 i l) (hsum k)
        simpa [Matrix.mul_apply] using h1
    obtain ⟨-, hPolyEqEqBy, hGerm_8⟩ :=
      (hgateAux ℚ 𝒢 a X _ hR3).2.1 (Fin m') _ (by simpa using hmn.trans hna) hDimEq_2
    have hCoeffEqMulPos : ∀ i k, (R * Q.map ((↑) : ℤ → 𝒢.K)) i k ∈ 𝒢.z.A := fun i k => (hDimEq_2 i k).1
    have hDetEq_12 : (R * Q.map ((↑) : ℤ → 𝒢.K)).map 𝒢.z.val =
        R.map 𝒢.z.val * Q.map ((↑) : ℤ → ℚ) := by
      rw [mulEq_399 𝒢.z R (Q.map ((↑) : ℤ → 𝒢.K)) hRA (fun l k => intCast_mem _ _)]
      congr 1
      ext l k
      simp [valuationEqUnder_2]
    have hdetAux : IsUnit (R * Q.map ((↑) : ℤ → 𝒢.K)).det := by
      refine isUnit_iff_ne_zero.2 fun h0 => ?_
      have h1 := detEqMatrix 𝒢.z _ hCoeffEqMulPos
      rw [h0, pointValueZeroByRestriction, hDetEq_12, hRT, Matrix.mul_assoc, Matrix.det_mul] at h1
      exact mul_ne_zero hDetDistinct_6 hOff_5 h1.symm
    have hMvPoly : ((R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ * R).map 𝒢.z.val =
        (B * Q.map ((↑) : ℤ → ℚ))⁻¹ * B := by
      rw [mulEq_399 _ _ _ (fun i k => (hPolyEqEqBy i k).1) hRA, hGerm_8, hDetEq_12, hRT,
        Matrix.mul_assoc T B, Matrix.mul_inv_rev, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 hDetDistinct_6)]
    refine ⟨hdetAux, fun i l => ⟨?_, congrFun (congrFun hMvPoly i) l, fun c hc => ?_⟩⟩
    · rw [Matrix.mul_apply]
      exact Subring.sum_mem _ fun k _ => Subring.mul_mem _ (hPolyEqEqBy i k).1 (hRA k l)
    · have hcmImpl : card (Fin m') + c.natAbs ≤ 2 ^ (L + dimA a 3 + dimA a 1 + dimA a 2) := by
        have h1 : card ν + 1 ≤ 2 ^ card ν := Nat.lt_two_pow_self
        have h2 : 2 ^ card ν ≤ 2 ^ (L + dimA a 3 + dimA a 1 + dimA a 2) :=
          Nat.pow_le_pow_right two_pos (by omega)
        simp only [Fintype.card_fin]
        omega
      have h1 := dimAux_24 updateAux_19 𝒢 (fun k => (R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ i k)
        (fun k => R k l) c hs (by omega) hX
        (by simp only [Fintype.card_fin]; linarith [hpowA.1, hpowA.2]) (fun k => hPolyEqEqBy i k)
        (fun k => sizedAux_2 updateAux_19 𝒢 (by omega) (by omega) (hDimEq_8 k l)) hcmImpl
      rw [Matrix.mul_apply]
      exact sizedAux_2 updateAux_19 𝒢 (by omega) (by omega) h1
  let e : 𝒬 × Fin m' × ν → ℚ := fun t => ((B * t.1.1.map ((↑) : ℤ → ℚ))⁻¹ * B) t.2.1 t.2.2
  let c : 𝒬 × Fin m' × ν → ℤ := fun t => if e t = 0 then 1 else 0
  let g : 𝒬 × Fin m' × ν → 𝒢.K :=
    fun t => ((R * t.1.1.map ((↑) : ℤ → 𝒢.K))⁻¹ * R) t.2.1 t.2.2 + c t
  have hIoiEq : ∀ t, 𝒢.z.val (g t) = if e t = 0 then 1 else e t := by
    intro t
    obtain ⟨-, hNormLeX⟩ := key t.1.1 t.1.2
    rw [addEq_744 _ (hNormLeX _ _).1, (hNormLeX _ _).2.1]
    change e t + ((c t : ℤ) : ℚ) = _
    by_cases he : e t = 0 <;> simp [c, he]
  have hc1 : ∀ t, (c t).natAbs ≤ 1 := fun t => by
    simp only [c]
    split_ifs <;> simp
  have hMatrixGt : 0 ≤ logHeightSubmatrix B := logHeight_nonneg _
  refine ⟨card (𝒬 × Fin m' × ν), g ∘ (Fintype.equivFin _).symm, ⟨?_, fun k => ⟨?_, ?_⟩⟩,
    fun k => ?_, fun w => ?_⟩
  · simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe]
    have h1 : 𝒬.card * (m' * card ν) ≤ (2 * card ν ^ 2 + 2) * (card ν * card ν) :=
      Nat.mul_le_mul hOff_7 (Nat.mul_le_mul_right _ hmn)
    nlinarith [hpowA.1, hpowA.2]
  · set t := (Fintype.equivFin (𝒬 × Fin m' × ν)).symm k
    exact ((key t.1.1 t.1.2).2 t.2.1 t.2.2).2.2 (c t) (hc1 t)
  · rw [Function.comp_apply, hIoiEq]
    split_ifs with he
    · exact one_ne_zero
    · exact he
  · rw [Function.comp_apply, hIoiEq]
    split_ifs with he
    · rw [logHeight₁_one]
      have h5 : (0 : ℝ) ≤ 5 * (card ν : ℝ) ^ 3 := by positivity
      linarith [hMatrixGt.trans coeffAux_57]
    · set t := (Fintype.equivFin (𝒬 × Fin m' × ν)).symm k
      exact ((offAux t.1.1 t.1.2).2.2 t.2.1 t.2.2).trans (by linarith)
  · obtain ⟨Q, hQ, hAevalEqZero_2, hGerm_7⟩ := hw w
    obtain ⟨hdetAux, hNormLeX⟩ := key Q hQ
    refine ⟨m', (R * Q.map ((↑) : ℤ → 𝒢.K))⁻¹ * R, Q, hmn, fun x hx => ?_, fun i => ?_,
      fun i l => ?_, hGerm_7⟩
    · rw [← hMulVecEq, Submodule.mem_span_range_iff_exists_fun] at hx
      obtain ⟨d, rfl⟩ := hx
      have hd : (∑ i, d i • (foldrAux_4 v (ℓ i) ∘ Ψ)) = d ᵥ* R := by
        ext l
        simp [Matrix.vecMul, dotProduct, Finset.sum_apply, hSmEqMaxSm]
      rw [hd, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc R,
        Matrix.mul_nonsing_inv_cancel_left _ _ hdetAux]
    · rw [← hExistsLinearIndependentGen, Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun k => (B * Q.map ((↑) : ℤ → ℚ))⁻¹ i k, ?_⟩
      ext l
      rw [Function.comp_apply, (hNormLeX i l).2.1]
      simp [Matrix.mul_apply, Finset.sum_apply, Matrix.row]
    · refine ⟨Fintype.equivFin _ (⟨Q, hQ⟩, i, l), c (⟨Q, hQ⟩, i, l), by simp [g], ?_⟩
      rw [Function.comp_apply, Equiv.symm_apply_apply, hIoiEq]
      split_ifs with he
      · cases w <;> simp [elimPadicNorm]
      · exact hAevalEqZero_2 i l
end Arithmetic.V.SharpForm
end
end

/- P.M94645 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial Arithmetic.V.EffectiveForm
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open Fintype (card)
namespace ArithCond_56
/-- 证明 P 满足规模界 g'。 -/ private lemma boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : BddDegA g P) : BddDegA g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩
/-- 证明 (rename f P) 满足规模界 g。 -/ private lemma boundedDegreeRename {σ τ : Type} {g : ℕ} {f : σ → τ} (hf : Function.Injective f)
    {P : MvPolynomial σ ℤ} (hP : BddDegA g P) : BddDegA g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image]
  · simpa only [coeff_rename_mapDomain f hf] using hP.2
  · intro d _ d' _ h
    exact Finsupp.mapDomain_injective hf h
/-- 证明总次数与系数绝对值之和的界。 -/ private lemma boundedDegreeOptionEquivLeft {σ : Type} {g : ℕ} {P : MvPolynomial (Option σ) ℤ}
    (hP : BddDegA g P) (k : ℕ) : BddDegA g ((optionEquivLeft ℤ σ P).coeff k) := by
  classical
  refine ⟨(totalDegree_coeff_optionEquivLeft_le ℤ σ P k).trans hP.1, le_trans ?_ hP.2⟩
  simp only [optionEquivLeft_coeff_coeff]
  rw [← Finset.sum_image (g := fun d : σ →₀ ℕ => d.optionElim k) (f := fun e => (P.coeff e).natAbs)]
  · apply Finset.sum_le_sum_of_subset
    intro e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 he
    rw [mem_support_iff, ← optionEquivLeft_coeff_coeff]
    exact mem_support_iff.1 hd
  · intro d _ d' _ h
    ext x
    simpa using DFunLike.congr_fun h (some x)
/-- 化简左端为 0。 -/ private lemma aevalEqZero_110 {Ω γ κ : Type} [Field Ω] [CharZero Ω] (w : Derivation ℚ Ω Ω)
    (y : γ → Ω) (hy : ∀ k, w (y k) = 0) (q : MvPolynomial (γ ⊕ κ) ℤ) (α : κ →₀ ℕ) :
    w ((aeval (Sum.elim (fun k => C (y k)) X) q : MvPolynomial κ Ω).coeff α) = 0 := by
  classical
  induction q using MvPolynomial.induction_on generalizing α with
  | C n =>
    rw [aeval_C, MvPolynomial.algebraMap_apply, coeff_C]
    split_ifs <;> simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    rcases i with k | i
    · rw [Sum.elim_inl, mul_comm, coeff_C_mul, Derivation.leibniz, hp, hy, smul_zero, smul_zero,
        (add_zero)]
    · rw [Sum.elim_inr, mul_comm, coeff_X_mul']
      split_ifs
      · exact hp _
      · exact w.map_zero
/-- 化简左端为 aeval (Sum.elim y t) q。 -/ private lemma evalEqAeval_30 {Ω γ κ : Type} [CommRing Ω] (y : γ → Ω) (t : κ → Ω)
    (q : MvPolynomial (γ ⊕ κ) ℤ) :
    eval t (aeval (Sum.elim (fun k => C (y k)) X) q) = aeval (Sum.elim y t) q := by
  induction q using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rcases i with k | i <;> simp [hp]
/-- 归纳得含多项式取值的等式。 -/ private lemma optionEquivLeftEqAeval_6 {Ω σ : Type} [CommRing Ω] (w : σ → Ω) (x : Ω)
    (P : MvPolynomial (Option σ) ℤ) :
    ((optionEquivLeft ℤ σ P).map (aeval w).toRingHom).eval x = aeval (fun o => o.elim x w) P := by
  induction P using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq =>
    simp only [AlgHom.toRingHom_eq_coe] at hp hq ⊢
    simp [hp, hq]
  | mul_X p o hp =>
    simp only [AlgHom.toRingHom_eq_coe] at hp ⊢
    rcases o with _ | i <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]
/-- 由 elim 构造 elimInl_17。 -/ private def elimInl_17 {γ κ : Type} : γ ⊕ Option κ → Option (γ ⊕ κ) :=
  Sum.elim (fun k => some (Sum.inl k)) fun o => o.map Sum.inr
/-- 证明单射性。 -/ private lemma injectiveElimInl {γ κ : Type} :
    Function.Injective (elimInl_17 (γ := γ) (κ := κ)) := by
  rintro (a | _ | a) (b | _ | b) h <;> simp_all [elimInl_17]
/-- 给出 optionEquivLeft Ω κ (subst y G) 的等价表达式。 -/ private lemma optionEquivLeftEq_2 {Ω γ κ : Type} [CommRing Ω] (y : γ → Ω)
    (G : MvPolynomial (γ ⊕ Option κ) ℤ) :
    optionEquivLeft Ω κ (subst y G) =
      (optionEquivLeft ℤ (γ ⊕ κ) (rename elimInl_17 G)).map
        (aeval (Sum.elim (fun k => C (y k)) X)).toRingHom := by
  unfold subst
  induction G using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rcases i with k | _ | i <;>
      simp [hp, elimInl_17, optionEquivLeft_X_none, optionEquivLeft_X_some, optionEquivLeft_C]
/-- 证明 576 * b ^ 9 ≤ 2 ^ (32 * m)。 -/ private lemma powBoundAux_1474 {m b : ℕ} (hm : 6 ≤ m) (hb : b ≤ 2 ^ (m + 1)) : 576 * b ^ 9 ≤ 2 ^ (32 * m) :=
  calc 576 * b ^ 9 ≤ 2 ^ 10 * (2 ^ (m + 1)) ^ 9 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hb 9)
    _ = 2 ^ (10 + (m + 1) * 9) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (32 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
/-- 证明 c * (b + 1) ^ 19 ≤ 2 ^ (32 * m)。 -/ private lemma powBoundAux_1035 {m b c : ℕ} (hm : 6 ≤ m) (hb : b ≤ 2 ^ (m + 1)) (hc : c ≤ (2 ^ m) ^ 2) :
    c * (b + 1) ^ 19 ≤ 2 ^ (32 * m) := by
  have h1 : b + 1 ≤ 2 ^ (m + 2) := by
    have := Nat.one_le_two_pow (n := m + 1)
    rw [pow_succ 2 (m + 1)]
    omega
  calc c * (b + 1) ^ 19 ≤ (2 ^ m) ^ 2 * (2 ^ (m + 2)) ^ 19 := Nat.mul_le_mul hc (Nat.pow_le_pow_left h1 19)
    _ = 2 ^ (m * 2 + (m + 2) * 19) := by rw [← pow_mul, ← pow_mul, ← pow_add]
    _ ≤ 2 ^ (32 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
/-- 证明 2 * 2 ^ m ≤ 2 ^ M。 -/ private lemma powBoundAux_202 (m M : ℕ) (hm : 6 ≤ m) (h : 32 * m ≤ M) : 2 * 2 ^ m ≤ 2 ^ M := by
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by norm_num) (by omega)
/-- 选取满足所列约束的 S₀。 -/ private lemma lift (hF : CharZeroIsAlgClosedCond_73) {Ω γ : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (A : ℕ)
    (hA : 6 ≤ A) (y : γ → Ω) : ∀ (j : ℕ) (t : Fin j → Ω) (v : Fin j → Derivation ℚ Ω Ω),
    (∀ i k, v i (t k) = 0 ↔ i ≠ k) → (∀ i k, v i (y k) = 0) →
    ∀ (k : ℕ) (S : Finset (MvPolynomial (γ ⊕ Fin j) ℤ)), S.card ≤ 2 ^ (32 ^ k * A) →
    (∀ s ∈ S, BddDegA (2 ^ (32 ^ k * A)) s) →
    ∃ S₀ : Finset (MvPolynomial γ ℤ), S₀.card ≤ 2 ^ (32 ^ (k + j) * A) ∧
      (∀ s ∈ S₀, BddDegA (2 ^ (32 ^ (k + j) * A)) s) ∧
      ∀ (O : ValuationSubring Ω) (N : ℕ) (𝒲 : ValSubringNeZeroUnitGermData O N) (D : Derivation ℚ Ω Ω),
        2 ^ (32 ^ (k + j) * A) ≤ N →
        (∀ P, BddDegA (2 ^ (32 ^ (k + j) * A)) P →
          aeval (Sum.elim y t) P = 0 ∨ aeval (Sum.elim y t) P ∈ 𝒲.H) →
        (∀ s ∈ S₀, 𝒲.SuccH D (aeval y s)) →
        ∃ c : Fin j → Ω, ∀ s ∈ S, 𝒲.SuccH (D + ∑ i, c i • v i) (aeval (Sum.elim y t) s) := by
  intro j
  induction j with
  | zero =>
    intro t v _ _ k S hS hb
    classical
    have hinj : Function.Injective (Sum.elim id (Fin.elim0 : Fin 0 → γ)) := by
      rintro (a | a) (b | b) h
      · exact congrArg Sum.inl h
      · exact b.elim0
      · exact a.elim0
      · exact a.elim0
    have hy0 : y ∘ Sum.elim id (Fin.elim0 : Fin 0 → γ) = Sum.elim y t := by
      funext x
      rcases x with x | x
      · rfl
      · exact x.elim0
    refine ⟨S.image (rename (Sum.elim id Fin.elim0)), (Finset.card_image_le).trans hS, ?_, ?_⟩
    · intro s' hs'
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hs'
      exact boundedDegreeRename hinj (hb s hs)
    · intro O N 𝒲 D _ _ hCard4
      refine ⟨Fin.elim0, fun s hs => ?_⟩
      have := hCard4 _ (Finset.mem_image_of_mem _ hs)
      rw [aeval_rename, hy0] at this
      simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using this
  | succ j ih =>
    intro t v hvAux hy k S hS hb
    classical
    set m := 32 ^ k * A with hMEqAdd
    have hm : 6 ≤ m := by
      have : 1 ≤ 32 ^ k := Nat.one_le_pow _ _ (by norm_num)
      nlinarith
    have hMulLtN : 32 ^ (k + 1) * A = 32 * m := by rw [pow_succ]; ring
    have hkj : k + (j + 1) = k + 1 + j := by omega
    set M := 32 ^ (k + 1 + j) * A with hMdefA
    have monicAux_38 : 32 * m ≤ M := by
      rw [← hMulLtN]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    let f : γ ⊕ Fin (j + 1) → Option (γ ⊕ Fin j) :=
      Sum.elim (fun k => some (Sum.inl k)) fun i => (finSuccEquiv j i).map Sum.inr
    let g : Option (γ ⊕ Fin j) → γ ⊕ Fin (j + 1) :=
      fun o => o.elim (Sum.inr 0) (Sum.map id Fin.succ)
    let y' : Option (γ ⊕ Fin j) → Ω := fun o => o.elim (t 0) (Sum.elim y (t ∘ Fin.succ))
    have hgf : Function.LeftInverse g f := by
      rintro (a | i)
      · rfl
      · induction i using Fin.cases <;> simp [f, g]
    have hfg : Function.LeftInverse f g := by
      rintro (_ | a | a)
      · simp [f, g]
      · rfl
      · simp [f, g]
    have hg : Function.Injective g := hfg.injective
    have hyf : y' ∘ f = Sum.elim y t := by
      funext x
      rcases x with a | i
      · rfl
      · induction i using Fin.cases <;> simp [f, y']
    have hyg : Sum.elim y t ∘ g = y' := by
      funext o
      rcases o with _ | a | a <;> rfl
    have hb0Aux : (0 : ℕ) < 2 ^ m := by positivity
    obtain ⟨S', hHSImage, hHSImage_2, hS'⟩ := hF Ω (γ ⊕ Fin j) y' (v 0) (2 ^ m) (S.image (rename f)) hb0Aux
      (fun h => (hvAux 0 0).1 h rfl)
      (by
        rintro (a | i)
        · exact hy 0 a
        · exact (hvAux 0 i.succ).2 (Fin.succ_ne_zero i).symm)
      (by
        intro s' hs'
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hs'
        exact boundedDegreeRename hgf.injective (hb s hs))
    have hcSImpl : (S.image (rename f)).card ≤ 2 ^ m := (Finset.card_image_le).trans hS
    obtain ⟨S₀, hSucc_2, hSucc, hCard4⟩ := ih (t ∘ Fin.succ) (v ∘ Fin.succ)
      (fun i k => by simpa using hvAux i.succ k.succ) (fun i k => hy i.succ k) (k + 1) S'
      (hMulLtN ▸ hHSImage.trans (powBoundAux_1035 hm (pow_succ' 2 m).ge (Nat.pow_le_pow_left hcSImpl 2)))
      (fun s hs => hMulLtN ▸ boundedDegree (powBoundAux_1474 hm (pow_succ' 2 m).ge) (hHSImage_2 s hs))
    rw [hkj]
    refine ⟨S₀, hSucc_2, hSucc, ?_⟩
    intro O N 𝒲 D hN hH optionEquivLeftAux_11
    obtain ⟨c', hc'⟩ := hCard4 O N 𝒲 D hN
      (fun P hP => by
        have := hH _
          (boundedDegreeRename (Sum.map_injective.2 ⟨Function.injective_id, Fin.succ_injective _⟩) hP)
        rwa [aeval_rename, Sum.elim_comp_map] at this) optionEquivLeftAux_11
    obtain ⟨c, hc⟩ := hS' O N 𝒲 (D + ∑ i, c' i • (v ∘ Fin.succ) i)
      ((powBoundAux_202 m _ hm monicAux_38).trans hN)
      (fun P hP => by
        have := hH _ (boundedDegree (powBoundAux_202 m _ hm monicAux_38)
          (boundedDegreeRename hg hP))
        rwa [aeval_rename, hyg] at this) hc'
    refine ⟨Fin.cons c c', fun s hs => ?_⟩
    have := hc _ (Finset.mem_image_of_mem _ hs)
    rw [aeval_rename, hyf] at this
    convert this using 1
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
    abel
/-- 证明 a + 1 ≤ 2 ^ (Nat.log 2 a + 6)。 -/ private lemma addLeLog_4 (a : ℕ) : a + 1 ≤ 2 ^ (Nat.log 2 a + 6) :=
  (Nat.lt_pow_succ_log_self (by norm_num) a).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
end ArithCond_56
open ArithCond_56 in
/-- 证明条件 ArithCond_56。 -/ theorem hcardAddBound : ArithCond_56 := by
  intro hCIImpl hRS hF Ω γ ι _ _ _ _ r a y t ξ v hι hvAux hy hξ
  classical
  choose G hBaseMembership hG0Aux hGξ using hξ
  set A := Nat.log 2 a + 6 with hAEqAdd
  have hA : 6 ≤ A := by omega
  let P : ι → Polynomial (MvPolynomial (γ ⊕ Fin r) ℤ) := fun l => optionEquivLeft ℤ (γ ⊕ Fin r)
    (rename elimInl_17 (G l))
  have hPb : ∀ l k, BddDegA a ((P l).coeff k) := fun l k =>
    boundedDegreeOptionEquivLeft (boundedDegreeRename injectiveElimInl (hBaseMembership l)) k
  have hNatDegreeLeN : ∀ l, (P l).natDegree ≤ a := fun l => by
    simp only [P, natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree _ _).trans
      ((totalDegree_rename_le _ _).trans (hBaseMembership l).1)
  have hgb : ∀ l, NatDegreeBddDegreeCond (a + 1) (Polynomial.X * P l) := fun l => by
    refine ⟨(Polynomial.natDegree_mul_le).trans ?_, fun k => ?_⟩
    · have := Polynomial.natDegree_X_le (R := MvPolynomial (γ ⊕ Fin r) ℤ)
      have := hNatDegreeLeN l
      omega
    · rcases k with _ | k
      · rw [Polynomial.coeff_X_mul_zero]
        exact ⟨by simp, by simp⟩
      · rw [Polynomial.coeff_X_mul]
        exact boundedDegree (Nat.le_succ a) (hPb l k)
  choose T isPreconnected12 hEqAux_35 hT using fun l =>
    hRS Ω (γ ⊕ Fin r) (Sum.elim y t) (a + 1) (Polynomial.X * P l) (Nat.succ_pos a) (hgb l)
  have haAAux : a + 1 ≤ 2 ^ A := addLeLog_4 a
  have haA' : a + 1 ≤ 2 ^ (A + 1) := haAAux.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨S₀, hSucc_2, hSucc, hCard4⟩ := lift hF A hA y r t v hvAux hy 1 (Finset.univ.biUnion T)
    (by
      refine (Finset.card_biUnion_le).trans
        ((Finset.sum_le_card_nsmul _ _ _ fun l _ => isPreconnected12 l).trans ?_)
      rw [smul_eq_mul, Finset.card_univ]
      rw [pow_one]
      exact powBoundAux_1035 hA haA' ((hι.trans (Nat.le_succ a)).trans (haAAux.trans (Nat.le_self_pow two_ne_zero _))))
    (fun s hs => by
      obtain ⟨l, -, hl⟩ := Finset.mem_biUnion.1 hs
      rw [pow_one]
      exact boundedDegree (powBoundAux_1474 hA haA') (hEqAux_35 l s hl))
  have hsize : 2 ^ (32 ^ (1 + r) * A) ≤ logAux_15 r a :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega)))
  refine ⟨S₀, hSucc_2.trans hsize,
    fun s hs => boundedDegree hsize (hSucc s hs), ?_⟩
  intro O 𝒲 D hH hS
  obtain ⟨c, hc⟩ := hCard4 O (logAux_15 r a) 𝒲 D hsize (fun P hP => hH P (boundedDegree hsize hP)) hS
  refine ⟨c, fun l => ?_⟩
  have hab : a + 1 ≤ logAux_15 r a :=
    haAAux.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ (by positivity)))
  have hroots := (hT l O (logAux_15 r a) 𝒲 (D + ∑ i, c i • v i) hab
    (fun s hs => hc s (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, hs⟩))).2
  let Q := (P l).map (aeval (Sum.elim y t)).toRingHom
  have hQ : Q ≠ 0 := by
    intro hAevalGtElim
    apply hG0Aux l
    have hR : ∀ k,
        (aeval (Sum.elim (fun k => C (y k)) X) ((P l).coeff k) : MvPolynomial (Fin r) Ω) = 0 :=
      fun k => hCIImpl Ω (Fin r) t v _ hvAux
        (fun i α => aevalEqZero_110 (v i) y (hy i) _ α)
        (by
          rw [evalEqAeval_30]
          have := congrArg (fun p : Polynomial Ω => p.coeff k) hAevalGtElim
          simpa [Q, Polynomial.coeff_map] using this)
    have h0 : optionEquivLeft Ω (Fin r) (subst y (G l)) = 0 := by
      rw [optionEquivLeftEq_2]
      refine Polynomial.ext fun k => ?_
      simpa [Polynomial.coeff_map] using hR k
    exact (optionEquivLeft Ω (Fin r)).injective (h0.trans (map_zero _).symm)
  have hmapAux : (Polynomial.X * P l).map (aeval (Sum.elim y t)).toRingHom = Polynomial.X * Q := by
    simp only [Q, Polynomial.map_mul, Polynomial.map_X]
  have hNeA : Polynomial.X * Q ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hQ
  have hEvalEq_36 : Q.eval (ξ l) = 0 := by
    simp only [Q, P]
    rw [optionEquivLeftEqAeval_6, aeval_rename]
    convert hGξ l using 2
    congr 1
    funext x
    rcases x with k | _ | i <;> rfl
  have h1 : ξ l ∈ (Polynomial.X * Q).roots := by
    rw [Polynomial.mem_roots hNeA, Polynomial.IsRoot, Polynomial.eval_mul, hEvalEq_36, mul_zero]
  have h2 : (0 : Ω) ∈ (Polynomial.X * Q).roots := by
    rw [Polynomial.mem_roots hNeA, Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_X,
      zero_mul]
  rw [hmapAux] at hroots
  simpa using hroots (ξ l) h1 0 h2
end Arithmetic.V.SharpForm
end
end

/- P.M35190 -/
section
namespace Arithmetic.V.SharpForm
variable {Ω : Type} [Field Ω] [CharZero Ω] {O : ValuationSubring Ω} {n : ℕ}
omit [CharZero Ω] in
/-- 证明 O.valuation (a + b) < 1。 -/ private theorem valuationLtOne_185 {a b : Ω} (ha : O.valuation a < 1) (hb : O.valuation b < 1) :
    O.valuation (a + b) < 1 :=
  Valuation.map_add_lt _ ha hb
omit [CharZero Ω] in
/-- 证明 O.valuation (a - b) < 1。 -/ private theorem valuationLtOne_36 {a b : Ω} (ha : O.valuation a < 1) (hb : O.valuation b < 1) :
    O.valuation (a - b) < 1 :=
  (Valuation.map_sub _ a b).trans_lt (max_lt ha hb)
omit [CharZero Ω] in
/-- 证明 O.valuation (a * b) < 1。 -/ private theorem valuationLtOne_17 {a b : Ω} (ha : O.valuation a ≤ 1) (hb : O.valuation b < 1) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_left' ha).trans_lt hb
omit [CharZero Ω] in
/-- 证明 y 非零。 -/ private theorem yNeZero_7 (𝒲 : ValSubringNeZeroUnitGermData O n) {y : Ω} (hy : y ∈ 𝒲.H) : y ≠ 0 :=
  fun h => 𝒲.ne_zero (h ▸ hy)
/-- 以 1 作为左端的上界。 -/ private theorem valuationLtOne_35 (𝒲 : ValSubringNeZeroUnitGermData O n) (D : Derivation ℚ Ω Ω) {y y' : Ω} (hy : y ∈ 𝒲.H)
    (hy' : y' ∈ 𝒲.H) :
    O.valuation ((D (y * y') / (y * y') - 𝒲.ch (y * y')) - (D y / y - 𝒲.ch y) -
      (D y' / y' - 𝒲.ch y')) < 1 := by
  have h0 := yNeZero_7 𝒲 hy
  have h0Aux := yNeZero_7 𝒲 hy'
  have key : (D (y * y') / (y * y') - 𝒲.ch (y * y')) - (D y / y - 𝒲.ch y) -
      (D y' / y' - 𝒲.ch y') = -(𝒲.ch (y * y') - 𝒲.ch y - 𝒲.ch y') := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [key, Valuation.map_neg]
  exact (𝒲.mul y hy y' hy').2
/-- 证明条件 𝒲.SuccH D (y * y')。 -/ private theorem valuationLtOne_33 (𝒲 : ValSubringNeZeroUnitGermData O n) (D : Derivation ℚ Ω Ω) {y y' : Ω} (hy : 𝒲.SuccH D y)
    (hy' : 𝒲.SuccH D y') : 𝒲.SuccH D (y * y') := by
  unfold ValSubringNeZeroUnitGermData.SuccH at *
  rcases hy with rfl | ⟨fractionAux, hy⟩
  · exact Or.inl (zero_mul _)
  rcases hy' with rfl | ⟨hAddEqBy_9, hy'⟩
  · exact Or.inl (mul_zero _)
  refine Or.inr ⟨(𝒲.mul y fractionAux y' hAddEqBy_9).1, ?_⟩
  have h := valuationLtOne_185 (valuationLtOne_185 (valuationLtOne_35 𝒲 D fractionAux hAddEqBy_9) hy) hy'
  convert h using 2
  ring
/-- 证明条件 𝒲.SuccH D y⁻¹。 -/ private theorem unfoldInl (𝒲 : ValSubringNeZeroUnitGermData O n) (D : Derivation ℚ Ω Ω) {y : Ω} (hy : 𝒲.SuccH D y) :
    𝒲.SuccH D y⁻¹ := by
  unfold ValSubringNeZeroUnitGermData.SuccH at *
  rcases hy with rfl | ⟨fractionAux, hy⟩
  · exact Or.inl inv_zero
  have hinv := 𝒲.inv y fractionAux
  refine Or.inr ⟨hinv, ?_⟩
  have h1 := valuationLtOne_35 𝒲 D fractionAux hinv
  rw [mul_inv_cancel₀ (yNeZero_7 𝒲 fractionAux), Derivation.map_one_eq_zero, zero_div,
    zero_sub] at h1
  have hn := (Valuation.map_neg O.valuation _).trans_lt h1
  have honeA : O.valuation (𝒲.ch 1) < 1 := (𝒲.unit 1 (map_one _)).2
  convert valuationLtOne_36 (valuationLtOne_36 hn hy) honeA using 2
  ring
omit [CharZero Ω] in
/-- 以 1 作为左端的上界。 -/ private theorem valuationLtOne_158 (𝒲 : ValSubringNeZeroUnitGermData O n) {z s : Ω} (hz : z ∈ 𝒲.H) (hs : s ∈ 𝒲.H)
    (hle : O.valuation (z / s) ≤ 1) : O.valuation (z / s * (𝒲.ch z - 𝒲.ch s)) < 1 := by
  rcases hle.lt_or_eq with h | h
  · rw [mul_comm]
    refine valuationLtOne_17 ?_ h
    exact (Valuation.map_sub _ _ _).trans (max_le ((O.valuation_le_one_iff _).2
      (𝒲.integral z hz)) ((O.valuation_le_one_iff _).2 (𝒲.integral s hs)))
  · obtain ⟨hq, hch⟩ := 𝒲.unit (z / s) h
    have hm := (𝒲.mul s hs (z / s) hq).2
    have htLeRk : s * (z / s) = z := by field_simp [yNeZero_7 𝒲 hs]
    rw [htLeRk] at hm
    refine valuationLtOne_17 h.le ?_
    convert valuationLtOne_185 hm hch using 2
    ring
/-- 证明条件 𝒲.SuccH D (y + y')。 -/ private theorem valuationLtR_2 (𝒲 : ValSubringNeZeroUnitGermData O n) (D : Derivation ℚ Ω Ω) {y y' : Ω} (hy : 𝒲.SuccH D y)
    (hy' : 𝒲.SuccH D y') (hs : y + y' ∈ 𝒲.H)
    (hle : O.valuation y ≤ O.valuation (y + y')) : 𝒲.SuccH D (y + y') := by
  unfold ValSubringNeZeroUnitGermData.SuccH at *
  rcases hy with rfl | ⟨fractionAux, hy⟩
  · simpa using hy'
  rcases hy' with rfl | ⟨hAddEqBy_9, hy'⟩
  · simpa using Or.inr (a := y = 0) ⟨fractionAux, hy⟩
  refine Or.inr ⟨hs, ?_⟩
  have h0 := yNeZero_7 𝒲 fractionAux
  have h0Aux := yNeZero_7 𝒲 hAddEqBy_9
  have hs0 := yNeZero_7 𝒲 hs
  have hvs : O.valuation (y + y') ≠ 0 := (Valuation.ne_zero_iff _).2 hs0
  have ht : O.valuation (y / (y + y')) ≤ 1 := by
    have h2 : O.valuation (y / (y + y')) * O.valuation (y + y') = O.valuation y := by
      rw [← map_mul, div_mul_cancel₀ _ hs0]
    by_contra hc
    replace hc := not_le.1 hc
    have h3 : 1 * O.valuation (y + y') < O.valuation (y / (y + y')) * O.valuation (y + y') :=
      mul_lt_mul_of_pos_right hc (zero_lt_iff.2 hvs)
    rw [one_mul, h2] at h3
    exact absurd hle (not_le.2 h3)
  have ht' : O.valuation (y' / (y + y')) ≤ 1 := by
    have h4 : y' / (y + y') = 1 - y / (y + y') := by field_simp; ring
    rw [h4]
    exact (Valuation.map_sub _ _ _).trans (max_le (map_one _).le ht)
  have e1 := valuationLtOne_17 ht hy
  have e2 := valuationLtOne_17 ht' hy'
  have q1A := valuationLtOne_158 𝒲 fractionAux hs ht
  have q2A := valuationLtOne_158 𝒲 hAddEqBy_9 hs ht'
  have key : D (y + y') / (y + y') - 𝒲.ch (y + y') =
      y / (y + y') * (D y / y - 𝒲.ch y) + y' / (y + y') * (D y' / y' - 𝒲.ch y') +
      (y / (y + y') * (𝒲.ch y - 𝒲.ch (y + y')) +
        y' / (y + y') * (𝒲.ch y' - 𝒲.ch (y + y'))) := by
    rw [map_add]
    field_simp
    ring
  rw [key]
  exact valuationLtOne_185 (valuationLtOne_185 e1 e2) (valuationLtOne_185 q1A q2A)
/-- 归纳得 y ^ (k + 1) ∈ 𝒲.H 等条件。 -/ private theorem valuationLtOne_82 (𝒲 : ValSubringNeZeroUnitGermData O n) (D : Derivation ℚ Ω Ω) {y : Ω} (hy : y ∈ 𝒲.H)
    (k : ℕ) : y ^ (k + 1) ∈ 𝒲.H ∧ O.valuation ((D (y ^ (k + 1)) / y ^ (k + 1) -
      𝒲.ch (y ^ (k + 1))) - ((k + 1 : ℕ) : Ω) * (D y / y - 𝒲.ch y)) < 1 := by
  induction k with
  | zero => simp [hy]
  | succ k ih =>
    obtain ⟨hk, he⟩ := ih
    have hm := 𝒲.mul (y ^ (k + 1)) hk y hy
    rw [← pow_succ] at hm
    refine ⟨hm.1, ?_⟩
    have hd := valuationLtOne_35 𝒲 D hk hy
    rw [← pow_succ] at hd
    convert valuationLtOne_185 hd he using 2
    push_cast
    ring
/-- 证明条件 𝒲.SuccH D y。 -/ private theorem unfoldInl2 (𝒲 : ValSubringNeZeroUnitGermData O n) (D : Derivation ℚ Ω Ω) (y : Ω) (j : ℕ) (hj : 0 < j)
    (hjn : j ≤ n) (valuationAlgebraMap_5 : 𝒲.SuccH D (y ^ j)) : 𝒲.SuccH D y := by
  unfold ValSubringNeZeroUnitGermData.SuccH at *
  rcases valuationAlgebraMap_5 with h | ⟨hH, he⟩
  · exact Or.inl ((pow_eq_zero_iff hj.ne').1 h)
  have fractionAux := 𝒲.root y j hj hjn hH
  refine Or.inr ⟨fractionAux, ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hp := (valuationLtOne_82 𝒲 D fractionAux k).2
  have hvAux : O.valuation (((k + 1 : ℕ) : Ω) * (D y / y - 𝒲.ch y)) < 1 := by
    convert valuationLtOne_36 he hp using 2
    ring
  rwa [map_mul, 𝒲.nat (k + 1) hj hjn, one_mul] at hvAux
/-- 以 1 作为左端的上界。 -/ private theorem valuationLtOne_192 (𝒲 : ValSubringNeZeroUnitGermData O n) (D : Derivation ℚ Ω Ω) (y : Ω)
    (hy : y ∈ 𝒲.H) (hyO : y ∈ O) : O.valuation (D y - y * (D y / y - 𝒲.ch y)) < 1 := by
  have h0 := yNeZero_7 𝒲 hy
  have key : D y - y * (D y / y - 𝒲.ch y) = y * 𝒲.ch y := by
    rw [mul_sub, mul_div_cancel₀ _ h0]
    ring
  rw [key]
  by_cases hu : O.valuation y = 1
  · exact valuationLtOne_17 hu.le (𝒲.unit y hu).2
  · have hlt : O.valuation y < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hyO) hu
    rw [mul_comm]
    exact valuationLtOne_17 ((O.valuation_le_one_iff _).2 (𝒲.integral y hy)) hlt
omit [CharZero Ω] in
/-- 选取满足所列约束的 i。 -/ private theorem supportEqVal {g : Polynomial Ω} {y : Ω} (hg : g ≠ 0) (hy : y ≠ 0)
    (oneLeExpExp : g.eval y = 0) : ∃ i ∈ g.support, ∃ j ∈ g.support, j < i ∧
      O.valuation (g.coeff i * y ^ i) = O.valuation (g.coeff j * y ^ j) := by
  obtain ⟨k₀, hk₀, hmax⟩ := g.support.exists_max_image
    (fun k => O.valuation (g.coeff k * y ^ k)) (Polynomial.support_nonempty.2 hg)
  by_contra hNeA
  push Not at hNeA
  have hlt : ∀ k ∈ g.support.erase k₀,
      O.valuation (g.coeff k * y ^ k) < O.valuation (g.coeff k₀ * y ^ k₀) := by
    intro k hk
    obtain ⟨hne', hk⟩ := Finset.mem_erase.1 hk
    refine lt_of_le_of_ne (hmax k hk) ?_
    rcases lt_or_gt_of_ne hne' with h | h
    · exact (hNeA k₀ hk₀ k hk h).symm
    · exact hNeA k hk k₀ hk₀ h
  have hpos : O.valuation (g.coeff k₀ * y ^ k₀) ≠ 0 :=
    (Valuation.ne_zero_iff _).2
      (mul_ne_zero (Polynomial.mem_support_iff.1 hk₀) (pow_ne_zero _ hy))
  have hsum : g.coeff k₀ * y ^ k₀ + ∑ k ∈ g.support.erase k₀, g.coeff k * y ^ k = 0 := by
    rw [Finset.add_sum_erase _ (fun k => g.coeff k * y ^ k) hk₀, ← oneLeExpExp,
      Polynomial.eval_eq_sum, Polynomial.sum_def]
  have hrestA := Valuation.map_sum_lt _ hpos hlt
  rw [eq_neg_of_add_eq_zero_left hsum, Valuation.map_neg] at hpos
  rw [eq_neg_of_add_eq_zero_left hsum, Valuation.map_neg] at hrestA
  exact lt_irrefl _ hrestA
omit [CharZero Ω] in
/-- 证明 y ∈ 𝒲.H。 -/ private theorem yMembership_34 (𝒲 : ValSubringNeZeroUnitGermData O n) {y ci cjA : Ω} {i j : ℕ} (hy : y ≠ 0)
    (hi : ci ∈ 𝒲.H) (hj : cjA ∈ 𝒲.H) (hji : j < i) (hinAux : i ≤ n)
    (heq : O.valuation (ci * y ^ i) = O.valuation (cjA * y ^ j)) : y ∈ 𝒲.H := by
  have hValDistinct_6 := yNeZero_7 𝒲 hj
  have hValDistinct_17 := yNeZero_7 𝒲 hi
  have hsplit : y ^ i = y ^ (i - j) * y ^ j := by rw [← pow_add, Nat.sub_add_cancel hji.le]
  have hu : O.valuation (y ^ (i - j) * ci / cjA) = 1 := by
    have hNeA : O.valuation (cjA * y ^ j) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (mul_ne_zero hValDistinct_6 (pow_ne_zero _ hy))
    have h1 : y ^ (i - j) * ci / cjA * (cjA * y ^ j) = ci * y ^ i := by
      rw [hsplit]
      field_simp
    have h2 := congrArg O.valuation h1
    rw [map_mul, heq] at h2
    exact mul_right_cancel₀ hNeA (h2.trans (one_mul _).symm)
  obtain ⟨huH, -⟩ := 𝒲.unit _ hu
  have hpowA : y ^ (i - j) ∈ 𝒲.H := by
    have h5 : y ^ (i - j) = y ^ (i - j) * ci / cjA * (cjA * ci⁻¹) := by field_simp
    rw [h5]
    exact (𝒲.mul _ huH _ (𝒲.mul _ hj _ (𝒲.inv _ hi)).1).1
  exact 𝒲.root y (i - j) (Nat.sub_pos_of_lt hji) ((Nat.sub_le _ _).trans hinAux) hpowA
omit [CharZero Ω] in
/-- 分类得 y = 0 ∨ y ∈ 𝒲.H。 -/ private theorem aMemAlgClosure (𝒲 : ValSubringNeZeroUnitGermData O n) (g : Polynomial Ω) (y : Ω) (hg : g ≠ 0)
    (hdegAux : g.natDegree ≤ n) (hcoefA : ∀ k, g.coeff k = 0 ∨ g.coeff k ∈ 𝒲.H)
    (oneLeExpExp : g.eval y = 0) : y = 0 ∨ y ∈ 𝒲.H := by
  by_cases hy : y = 0
  · exact Or.inl hy
  right
  obtain ⟨i, hi, j, hj, hji, heq⟩ := supportEqVal (O := O) hg hy oneLeExpExp
  have mem : ∀ k ∈ g.support, g.coeff k ∈ 𝒲.H :=
    fun k hk => (hcoefA k).resolve_left (Polynomial.mem_support_iff.1 hk)
  exact yMembership_34 𝒲 hy (mem i hi) (mem j hj) hji
    ((Polynomial.le_natDegree_of_mem_supp i hi).trans hdegAux) heq
/-- 证明条件 CharZeroValSubringCond_17。 -/ theorem hyUnfoldInl : CharZeroValSubringCond_17 := by
  intro Ω _ _ O n 𝒲 D
  exact ⟨fun y y' hy hy' => ⟨valuationLtOne_33 𝒲 D hy hy', unfoldInl 𝒲 D hy,
      fun hs hle => valuationLtR_2 𝒲 D hy hy' hs hle⟩,
    unfoldInl2 𝒲 D, valuationLtOne_192 𝒲 D, aMemAlgClosure 𝒲⟩
end Arithmetic.V.SharpForm
end

/- P.M28745 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix
open Fintype (card)
/-- 证明 a * dimA a k ≤ dimA a (k + 1) 等条件。 -/ private theorem dimBound_27 (a k : ℕ) :
    a * dimA a k ≤ dimA a (k + 1) ∧ 2 * dimA a k ≤ dimA a (k + 1) := by
  unfold dimA
  rw [pow_succ]
  constructor
  · calc a * (1000 * (a + 1)) ^ k ≤ (1000 * (a + 1)) * (1000 * (a + 1)) ^ k :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (1000 * (a + 1)) ^ k * (1000 * (a + 1)) := mul_comm _ _
  · calc 2 * (1000 * (a + 1)) ^ k ≤ (1000 * (a + 1)) * (1000 * (a + 1)) ^ k :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (1000 * (a + 1)) ^ k * (1000 * (a + 1)) := mul_comm _ _
/-- 证明多项式的次数及系数界。 -/ private theorem sizeAux_2 {X b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X)
    (hb : b ≤ b') (h : Arithmetic.submoduleMatrix.NumberFieldSide.MatDer X b P) : Arithmetic.submoduleMatrix.NumberFieldSide.MatDer X b' P := by
  obtain ⟨h₁, h₂⟩ := h
  exact ⟨h₁.trans hb, h₂.trans (Nat.pow_le_pow_right hX hb)⟩
/-- 证明条件 𝒢.MidMask a X L' k'。 -/ private theorem midMaskOfIncreasedLength {F : Type} [Field F] {𝒢 : Germ F} {a X L L' k k' : ℕ}
    (h : 𝒢.MidMask a X L k) (hL : L ≤ L') (hc : L' + dimA a k' ≤ L + dimA a k) :
    𝒢.MidMask a X L' k' := by
  obtain ⟨hs, hALeL, hX, hH⟩ := h
  refine ⟨hs, hALeL.trans hL, hX, fun H memSpanPair hHs => hH H memSpanPair (sizeAux_2 (by omega) ?_ hHs)⟩
  unfold size
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hc)
/-- 以 a 作为左端的上界。 -/ private theorem dimAux_19 (hR : CharZeroGermCond) {𝒢 : Germ ℚ} {a X L : ℕ} {κ : Type}
    {v : κ → Derivation ℚ 𝒢.K 𝒢.K} (pNat_3 : 𝒢.MidMask a X L 4) (hvAux : 𝒢.LeadInlCarrier X L v) {f : 𝒢.K}
    (hf : 𝒢.CoeffEvalH X L f) :
    ∀ ℓ : List κ, ℓ.length ≤ a → 𝒢.CoeffEvalH X (L + ℓ.length * dimA a 2) (foldrAux_4 v ℓ f)
  | [], _ => by simpa [foldrAux_4] using hf
  | i :: ℓ, hlen => by
    have hlen' : ℓ.length + 1 ≤ a := by simpa using hlen
    have ih := dimAux_19 hR pNat_3 hvAux hf ℓ (by omega)
    have hX : 1 ≤ X := by have := pNat_3.2.2.1; omega
    have h23 : a * dimA a 2 ≤ dimA a 3 ∧ 2 * dimA a 2 ≤ dimA a 3 := dimBound_27 a 2
    have ltTransPolyEqLt : a * dimA a 3 ≤ dimA a 4 ∧ 2 * dimA a 3 ≤ dimA a 4 := dimBound_27 a 3
    have hmul : (ℓ.length + 1) * dimA a 2 ≤ a * dimA a 2 := Nat.mul_le_mul_right _ hlen'
    rw [add_mul, one_mul] at hmul
    have hr : 𝒢.MidMask a X (L + ℓ.length * dimA a 2) 2 :=
      midMaskOfIncreasedLength pNat_3 (by omega) (by omega)
    have hvT : ∀ k, 𝒢.CoeffEvalH X (L + ℓ.length * dimA a 2) (v i (𝒢.T k)) := fun k =>
      (hR ℚ 𝒢 a X L).1 X _ _ hX le_rfl (by omega) (hvAux.2 i k)
    have h := (hR ℚ 𝒢 a X (L + ℓ.length * dimA a 2)).2.2.2.2.2.1 _ (v i) hr ih hvT
    have e : L + (i :: ℓ).length * dimA a 2 = L + ℓ.length * dimA a 2 + dimA a 2 := by
      simp only [List.length_cons, add_mul, one_mul, add_assoc]
    rw [e]
    exact h
/-- 证明条件 GermCond_4。 -/ theorem dimDimBound_2 : GermCond_4 := by
  intro hR hgateAux 𝒢 a X L j κ ν _ _ v Ψ pNat_3 hν hj hvAux hΨ
  have hX : 1 ≤ X := by have := pNat_3.2.2.1; omega
  have h23 : a * dimA a 2 ≤ dimA a 3 ∧ 2 * dimA a 2 ≤ dimA a 3 := dimBound_27 a 2
  have ltTransPolyEqLt : a * dimA a 3 ≤ dimA a 4 ∧ 2 * dimA a 3 ≤ dimA a 4 := dimBound_27 a 3
  have hreg : ∀ ℓ : List κ, ℓ.length ≤ j → ∀ l,
      𝒢.CoeffEvalH X (L + dimA a 3) (foldrAux_4 v ℓ (Ψ l)) := by
    intro ℓ hℓ l
    have hmul : ℓ.length * dimA a 2 ≤ a * dimA a 2 := Nat.mul_le_mul_right _ (hℓ.trans hj)
    exact (hR ℚ 𝒢 a X _).1 X _ _ hX le_rfl (by omega)
      (dimAux_19 hR pNat_3 hvAux (hΨ l) ℓ (by omega))
  refine ⟨hreg, ?_⟩
  have hLeRflEq_19 : 𝒢.MidMask a X (L + dimA a 3) 2 := midMaskOfIncreasedLength pNat_3 (by omega) (by omega)
  classical
  let S : Set (List κ) := {ℓ | ℓ.length < j}
  let _ : Fintype S := (List.finite_length_lt κ j).fintype
  have hS : ∀ (s : S) l, 𝒢.CoeffEvalH X (L + dimA a 3) (foldrAux_4 v s.1 (Ψ l)) :=
    fun s l => hreg s.1 (le_of_lt s.2) l
  let g : S → ν → ℚ := fun s => 𝒢.z.val ∘ foldrAux_4 v s.1 ∘ Ψ
  let M : Matrix S ν 𝒢.K := Matrix.of fun s l => foldrAux_4 v s.1 (Ψ l)
  have hSubmodEq_6 : normStrictBound v Ψ j = Submodule.span 𝒢.K (Set.range M.row) := by
    unfold normStrictBound
    congr 1
    ext x
    constructor
    · rintro ⟨ℓ, hℓ, rfl⟩
      exact ⟨⟨ℓ, hℓ⟩, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨s.1, s.2, rfl⟩
  have hSubmodEq_147 : 𝒢.submodAux_206 v Ψ j = Submodule.span ℚ (Set.range g) := by
    unfold Germ.submodAux_206
    congr 1
    ext x
    constructor
    · rintro ⟨ℓ, hℓ, rfl⟩
      exact ⟨⟨ℓ, hℓ⟩, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨s.1, s.2, rfl⟩
  have hMatrixEq_38 : (M.map 𝒢.z.val).row = g := rfl
  obtain ⟨τ, e, he, hspanA, hli⟩ := exists_linearIndependent' ℚ g
  have : Finite τ := Finite.of_injective e he
  let _ : Fintype τ := Fintype.ofFinite τ
  let q := (Fintype.equivFin τ).symm
  refine ⟨card τ, fun i => (e (q i)).1, fun i => (e (q i)).2, ?_, hli.comp q q.injective, ?_⟩
  · let N : Matrix (Fin (card τ)) ν 𝒢.K := Matrix.of fun i l => foldrAux_4 v (e (q i)).1 (Ψ l)
    have hLinearIndependentEqInjective : LinearIndependent ℚ (N.map 𝒢.z.val).row := hli.comp q q.injective
    have hSubmatrixEqCard : N.rank = card τ := by
      rw [← (hgateAux ℚ 𝒢 a X _ hLeRflEq_19).1 _ _ N hν (fun i l => hS _ l), hLinearIndependentEqInjective.rank_matrix,
        Fintype.card_fin]
    have hRankEqCard : M.rank = card τ := by
      rw [← (hgateAux ℚ 𝒢 a X _ hLeRflEq_19).1 _ _ M hν (fun s l => hS s l),
        rank_eq_finrank_span_row, hMatrixEq_38, ← hspanA, finrank_span_eq_card hli]
    have hle : Submodule.span 𝒢.K (Set.range N.row) ≤ Submodule.span 𝒢.K (Set.range M.row) := by
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨e (q i), rfl⟩
    change Submodule.span 𝒢.K (Set.range N.row) = normStrictBound v Ψ j
    rw [hSubmodEq_6]
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [← rank_eq_finrank_span_row, ← rank_eq_finrank_span_row, hSubmatrixEqCard, hRankEqCard]
  · rw [hSubmodEq_147, ← hspanA]
    congr 1
    exact q.surjective.range_comp (g ∘ e)
end Arithmetic.V.SharpForm
end
end

end
