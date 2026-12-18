import Conjectures.ArxivProblems.BinaryMatching.Squarefree

/-
来源：GuillaumeBAUD-coder/open-math-agents，完整 BGS 证明；Apache-2.0。
变更：拆分模块、展开二元空间缩写、删除不符合平台静态规则的注释；数学内容保留。
-/
open scoped BigOperators

namespace OMA.BGS

section JacobiLogDet

lemma scalar_matrix_power {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (r : R) (x : Matrix n n R) (k : ℕ) :
    (r • x)^k = r^k • x^k := smul_pow r x k

open Polynomial

lemma zz14 {K : Type*} [CommRing K] [Algebra ℚ K]
    {P Q : Polynomial K} (hder : P.derivative = Q.derivative) (h0 : P.eval 0 = Q.eval 0) :
    P = Q := by
  ext n
  cases n with
  | zero =>
    simpa [Polynomial.coeff_zero_eq_eval_zero] using h0
  | succ n =>
    have hcoeff := congrArg (fun R : Polynomial K => R.coeff n) hder
    simp only [Polynomial.coeff_derivative] at hcoeff
    have hinv : ((n + 1 : ℚ)⁻¹ : ℚ) • (P.coeff (n + 1) * ((n : K) + 1)) =
        ((n + 1 : ℚ)⁻¹ : ℚ) • (Q.coeff (n + 1) * ((n : K) + 1)) := by
      rw [hcoeff]
    have h1 : ∀ x : K, ((n + 1 : ℚ)⁻¹ : ℚ) • (x * ((n : K) + 1)) = x := fun x => by
      rw [Algebra.smul_def, mul_comm x, ← mul_assoc]
      have hcast : (algebraMap ℚ K ((n + 1 : ℚ)⁻¹)) * ((n : K) + 1) = 1 := by
        have hq : ((n : K) + 1) = algebraMap ℚ K (n + 1 : ℚ) := by simp
        rw [hq, ← map_mul, inv_mul_cancel₀ (by positivity), map_one]
      rw [hcast, one_mul]
    rw [h1, h1] at hinv
    exact hinv

lemma poly_derivative_prod {α K : Type*} [DecidableEq α] [CommRing K]
    (s : Finset α) (f : α → Polynomial K) :
    (∏ i ∈ s, f i).derivative =
      ∑ i ∈ s, (f i).derivative * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (by simp [ha])]
    ring

lemma zz28 {α β R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (B : Matrix α α R) (r : α) (s : Finset β) (u : β → α → R) :
    (B.updateRow r (∑ i ∈ s, u i)).det = ∑ i ∈ s, (B.updateRow r (u i)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact Matrix.det_eq_zero_of_row_eq_zero r fun c => by simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Matrix.det_updateRow_add, ih, Finset.sum_insert ha]

lemma zz1e {α K : Type*} [Fintype α] [DecidableEq α] [CommRing K]
    (B : Matrix α α (Polynomial K)) :
    B.det.derivative = Matrix.trace (B.adjugate * B.map Polynomial.derivative) := by
  have h1 : B.det.derivative =
      ∑ r : α, (B.updateRow r (fun c => (B r c).derivative)).det := by
    rw [← Matrix.det_transpose, Matrix.det_apply, Polynomial.derivative_sum]
    have hterm : ∀ σ : Equiv.Perm α,
        (((Equiv.Perm.sign σ : ℤ) : Polynomial K) * ∏ j : α, B j (σ j)).derivative =
        ∑ r : α, ((Equiv.Perm.sign σ : ℤ) : Polynomial K) *
          ((B r (σ r)).derivative * ∏ j ∈ Finset.univ.erase r, B j (σ j)) := fun σ => by
      rw [Polynomial.derivative_mul, Polynomial.derivative_intCast, zero_mul, zero_add,
        poly_derivative_prod, Finset.mul_sum]
    have htr : ∀ σ : Equiv.Perm α, (∏ j : α, B.transpose (σ j) j) = ∏ j : α, B j (σ j) := fun _ => rfl
    simp_rw [Units.smul_def, zsmul_eq_mul, htr, hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Matrix.det_transpose, Matrix.det_apply]
    simp_rw [Units.smul_def, zsmul_eq_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j => (B.updateRow r (fun c => (B r c).derivative)).transpose (σ j) j) (Finset.mem_univ r)]
    have hself : (B.updateRow r (fun c => (B r c).derivative)).transpose (σ r) r = (B r (σ r)).derivative := by
      simp [Matrix.transpose_apply, Matrix.updateRow_self]
    rw [hself]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    exact (congrFun (Matrix.updateRow_ne (Finset.ne_of_mem_erase hj)) (σ j)).symm
  rw [h1, Matrix.trace]
  simp_rw [Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hrow : (fun c => (B r c).derivative) =
      ∑ i : α, (B r i).derivative • Pi.single i (1 : Polynomial K) := by
    ext c; simp [Finset.sum_apply, Pi.single_apply]
  rw [hrow, zz28]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.det_updateRow_smul, Matrix.map_apply, mul_comm, ← Matrix.adjugate_apply]

lemma poly_derivative_pow {K : Type*} [CommRing K] (p : Polynomial K) (n : ℕ) :
    (p ^ n).derivative = (n : Polynomial K) * p ^ (n - 1) * p.derivative := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [pow_succ, Polynomial.derivative_mul, ih]
      simp only [Nat.add_sub_cancel]
      push_cast
      ring

theorem zz1z {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α]
    (X : Matrix α α (SqFreeRing ι)) (hX : ∀ x y, (X x y).coeff ∅ = 0) :
    (1 + X).det =
      SqFreeRing.sfExp (∑ m ∈ Finset.Icc 1 (Fintype.card ι),
        ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) • Matrix.trace (X ^ m)) := by
  let M := Fintype.card ι
  let A := SqFreeRing ι
  
  let B : Matrix α α (Polynomial A) :=
    (1 : Matrix α α (Polynomial A)) + (Polynomial.X : Polynomial A) • X.map Polynomial.C
  let Λp : Polynomial A :=
    ∑ m ∈ Finset.Icc 1 M,
      Polynomial.C (((-1 : ℚ) ^ (m - 1) / (m : ℚ)) • Matrix.trace (X ^ m)) * Polynomial.X ^ m
  
  have hΛp_coeff_empty : ∀ d : ℕ, (Λp.coeff d).coeff ∅ = 0 := by
    intro d
    simp only [Λp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [SqFreeRing.sum_coeff]
    refine Finset.sum_eq_zero fun m hm => ?_
    split_ifs with hd
    · rw [mul_one, SqFreeRing.smul_coeff, Matrix.trace, SqFreeRing.sum_coeff]
      have hm1 : 0 < m := (Finset.mem_Icc.1 hm).1
      have hz : ∑ x : α, ((X ^ m).diag x).coeff ∅ = 0 :=
        Finset.sum_eq_zero fun x _ =>
          SqFreeRing.zz0d hX m x x ∅ (by simpa using hm1)
      rw [hz, mul_zero]
    · simp
  have hΛp_der_coeff_empty : ∀ d : ℕ, (Λp.derivative.coeff d).coeff ∅ = 0 := by
    intro d
    rw [Polynomial.coeff_derivative]
    change SqFreeRing.coeffEmptyHom (Λp.coeff (d + 1) * ((d : A) + 1)) = 0
    rw [map_mul, show SqFreeRing.coeffEmptyHom (Λp.coeff (d + 1)) = 0 from hΛp_coeff_empty (d + 1),
      zero_mul]
  
  have hpoly_nilp : ∀ (p : Polynomial A), (∀ d, (p.coeff d).coeff ∅ = 0) →
      ∀ k d : ℕ, ∀ S : Finset ι, S.card < k → ((p ^ k).coeff d).coeff S = 0 := by
    intro p hp k
    induction k with
    | zero => intro _ _ h; omega
    | succ k ih =>
      intro d S hS
      rw [pow_succ, Polynomial.coeff_mul, SqFreeRing.sum_coeff]
      refine Finset.sum_eq_zero fun uv _ => ?_
      refine SqFreeRing.zz0b (ih uv.1) (fun T hT => ?_) S hS
      have h0 : T = ∅ := Finset.card_eq_zero.1 (by omega)
      rw [h0, hp uv.2]
  have hΛp_pow_mul_der : (-Λp) ^ M * (-Λp).derivative = 0 := by
    refine Polynomial.ext fun d => SqFreeRing.ext fun S => ?_
    rw [Polynomial.coeff_mul, SqFreeRing.sum_coeff, Polynomial.coeff_zero, SqFreeRing.zero_coeff]
    refine Finset.sum_eq_zero fun uv _ => ?_
    refine SqFreeRing.zz0b
      (hpoly_nilp (-Λp) (fun d => by rw [Polynomial.coeff_neg, SqFreeRing.neg_coeff, hΛp_coeff_empty d, neg_zero]) M uv.1)
      (fun T (hT : T.card < 1) => ?_) S (Nat.lt_succ_of_le (Finset.card_le_univ S))
    have h0 : T = ∅ := Finset.card_eq_zero.1 (by omega)
    rw [h0, Polynomial.derivative_neg, Polynomial.coeff_neg, SqFreeRing.neg_coeff,
      hΛp_der_coeff_empty uv.2, neg_zero]
  
  let E : Polynomial A :=
    ∑ k ∈ Finset.range (M + 1), Polynomial.C ((k.factorial : ℚ)⁻¹ • (1 : A)) * (-Λp) ^ k
  
  have hE_der : E.derivative = (-Λp).derivative * E := by
    rw [Polynomial.derivative_sum]
    have h0 : (Polynomial.C (((0 : ℕ).factorial : ℚ)⁻¹ • (1 : A)) * (-Λp) ^ 0).derivative = 0 := by
      simp
    rw [Finset.sum_range_succ', h0, add_zero]
    have hterm : ∀ k ∈ Finset.range M,
        (Polynomial.C ((((k + 1).factorial : ℚ)⁻¹) • (1 : A)) * (-Λp) ^ (k + 1)).derivative =
        (-Λp).derivative * (Polynomial.C (((k.factorial : ℚ)⁻¹) • (1 : A)) * (-Λp) ^ k) := by
      intro k _
      rw [Polynomial.derivative_C_mul, poly_derivative_pow]
      simp only [Nat.add_sub_cancel]
      have hfac : (((k + 1).factorial : ℚ)⁻¹) • (1 : A) * ((k + 1 : ℕ) : A) =
          ((k.factorial : ℚ)⁻¹) • (1 : A) := by
        rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_one]
        have hnat : ((k + 1 : ℕ) : A) = algebraMap ℚ A ((k + 1 : ℕ) : ℚ) := by simp
        rw [hnat, ← map_mul]
        congr 1
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hkf : (k.factorial : ℚ) ≠ 0 := by positivity
        field_simp [hk1, hkf]
      have hC : Polynomial.C ((((k + 1).factorial : ℚ)⁻¹) • (1 : A)) * ((k + 1 : ℕ) : Polynomial A) =
          Polynomial.C (((k.factorial : ℚ)⁻¹) • (1 : A)) := by
        rw [← Polynomial.C_eq_natCast, ← map_mul, hfac]
      calc Polynomial.C ((((k + 1).factorial : ℚ)⁻¹) • (1 : A)) *
              ((((k + 1 : ℕ) : Polynomial A)) * (-Λp) ^ k * (-Λp).derivative)
          = (Polynomial.C ((((k + 1).factorial : ℚ)⁻¹) • (1 : A)) *
              ((k + 1 : ℕ) : Polynomial A)) * (-Λp) ^ k * (-Λp).derivative := by ring
        _ = Polynomial.C (((k.factorial : ℚ)⁻¹) • (1 : A)) * (-Λp) ^ k * (-Λp).derivative := by rw [hC]
        _ = (-Λp).derivative * (Polynomial.C (((k.factorial : ℚ)⁻¹) • (1 : A)) * (-Λp) ^ k) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hE_split : E = (∑ k ∈ Finset.range M,
        Polynomial.C ((k.factorial : ℚ)⁻¹ • (1 : A)) * (-Λp) ^ k) +
        Polynomial.C ((M.factorial : ℚ)⁻¹ • (1 : A)) * (-Λp) ^ M :=
      Finset.sum_range_succ _ M
    rw [hE_split, mul_add]
    have hlast : (-Λp).derivative * (Polynomial.C ((M.factorial : ℚ)⁻¹ • (1 : A)) * (-Λp) ^ M) = 0 := by
      calc (-Λp).derivative * (Polynomial.C ((M.factorial : ℚ)⁻¹ • (1 : A)) * (-Λp) ^ M)
          = Polynomial.C ((M.factorial : ℚ)⁻¹ • (1 : A)) * ((-Λp) ^ M * (-Λp).derivative) := by ring
        _ = 0 := by rw [hΛp_pow_mul_der, mul_zero]
    rw [hlast, add_zero]
  
  let sX : Matrix α α (Polynomial A) := (Polynomial.X : Polynomial A) • X.map Polynomial.C
  have hsX_pow : ∀ m : ℕ, sX ^ m = ((Polynomial.X : Polynomial A) ^ m) • (X ^ m).map Polynomial.C := by
    intro m
    induction m with
    | zero =>
      ext x y
      by_cases h : x = y <;> simp [h]
    | succ m ih =>
      rw [pow_succ, ih, pow_succ, pow_succ, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      ext x y
      simp [Matrix.mul_apply, map_sum, map_mul]
  have hsX_nilp : sX ^ (M + 1) = 0 := by
    rw [hsX_pow, SqFreeRing.zz21 hX]
    ext x y; simp
  let Binv : Matrix α α (Polynomial A) := ∑ j ∈ Finset.range (M + 1), (-sX) ^ j
  have hB_mul_Binv : B * Binv = 1 := by
    have h := geom_sum_mul (-sX) (M + 1)
    have hnilp : (-sX) ^ (M + 1) = 0 := by
      rw [neg_pow, hsX_nilp, mul_zero]
    rw [hnilp, zero_sub] at h
    have hneg : -sX - 1 = -B := by simp [B]; abel
    rw [hneg] at h
    have hmul : Binv * B = 1 := by
      calc Binv * B = -(Binv * (-B)) := by simp
        _ = -(-1) := by rw [h]
        _ = 1 := by simp
    
    have hcomm : B * Binv = Binv * B := by
      simp only [B, Binv, add_mul, mul_add, one_mul, mul_one, Finset.mul_sum, Finset.sum_mul,
        Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      exact ((Commute.refl sX).neg_right.pow_right j).eq
    rw [hcomm, hmul]
  
  have hadj : B.adjugate = B.det • Binv := by
    have h1 := Matrix.mul_adjugate B
    have h2 : Binv * (B * B.adjugate) = Binv * (B.det • (1 : Matrix α α (Polynomial A))) := by
      rw [h1]
    have hcomm : Binv * B = 1 := by
      have h := geom_sum_mul (-sX) (M + 1)
      have hnilp : (-sX) ^ (M + 1) = 0 := by rw [neg_pow, hsX_nilp, mul_zero]
      rw [hnilp, zero_sub] at h
      have hneg : -sX - 1 = -B := by simp [B]; abel
      rw [hneg] at h
      calc Binv * B = -(Binv * (-B)) := by simp
        _ = -(-1) := by rw [h]
        _ = 1 := by simp
    rw [← Matrix.mul_assoc, hcomm, one_mul, Matrix.mul_smul, Matrix.mul_one] at h2
    exact h2
  
  have hB_der : B.map Polynomial.derivative = X.map Polynomial.C := by
    ext x y
    simp only [B, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
      Polynomial.derivative_C, mul_zero, add_zero]
    by_cases h : x = y <;> simp [Matrix.one_apply, h]
  
  have hΛp_der : Λp.derivative = Matrix.trace (Binv * X.map Polynomial.C) := by
    rw [Polynomial.derivative_sum]
    have h1 : ∀ m ∈ Finset.Icc 1 M,
        (Polynomial.C (((-1 : ℚ) ^ (m - 1) / (m : ℚ)) • Matrix.trace (X ^ m)) *
          Polynomial.X ^ m).derivative =
        Polynomial.C (((-1 : ℚ) ^ (m - 1)) • Matrix.trace (X ^ m)) * Polynomial.X ^ (m - 1) := by
      intro m hm
      have hm0 : (m : ℚ) ≠ 0 := by
        have hm1 := (Finset.mem_Icc.1 hm).1
        exact_mod_cast (by omega : m ≠ 0)
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
      have hmul : (((-1 : ℚ) ^ (m - 1) / (m : ℚ)) • Matrix.trace (X ^ m)) * (m : A) =
          ((-1 : ℚ) ^ (m - 1)) • Matrix.trace (X ^ m) := by
        rw [Algebra.smul_def, Algebra.smul_def, mul_assoc, mul_comm (Matrix.trace (X ^ m)), ← mul_assoc]
        congr 1
        have hnat : (m : A) = algebraMap ℚ A (m : ℚ) := by simp
        rw [hnat, ← map_mul, div_mul_cancel₀ _ hm0]
      calc Polynomial.C (((-1 : ℚ) ^ (m - 1) / (m : ℚ)) • Matrix.trace (X ^ m)) *
              ((m : Polynomial A) * Polynomial.X ^ (m - 1))
          = (Polynomial.C (((-1 : ℚ) ^ (m - 1) / (m : ℚ)) • Matrix.trace (X ^ m)) *
              Polynomial.C (m : A)) * Polynomial.X ^ (m - 1) := by simp [mul_assoc]
        _ = Polynomial.C (((-1 : ℚ) ^ (m - 1)) • Matrix.trace (X ^ m)) * Polynomial.X ^ (m - 1) := by
              rw [← map_mul, hmul]
    rw [Finset.sum_congr rfl h1]
    
    have hreidx :
        (∑ m ∈ Finset.Icc 1 M,
          Polynomial.C (((-1 : ℚ) ^ (m - 1)) • Matrix.trace (X ^ m)) * Polynomial.X ^ (m - 1)) =
        ∑ j ∈ Finset.range M,
          Polynomial.C (((-1 : ℚ) ^ j) • Matrix.trace (X ^ (j + 1))) * Polynomial.X ^ j := by
      refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range]; omega
      · intro m₁ hm₁ m₂ hm₂ h
        simp only [Finset.mem_Icc] at hm₁ hm₂; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
      · intro m hm
        have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (Finset.mem_Icc.1 hm).1
        rw [hm1]
    rw [hreidx]
    
    simp only [Binv, Finset.sum_mul, Matrix.trace_sum]
    rw [Finset.sum_range_succ]
    have hneg_pow : ∀ k : ℕ, (-sX) ^ k = ((-1 : Polynomial A) ^ k) • sX ^ k := fun k => by
      rw [← neg_one_smul (Polynomial A) sX, scalar_matrix_power]
    have hM_term : Matrix.trace ((-sX) ^ M * X.map Polynomial.C) = 0 := by
      rw [hneg_pow, Matrix.smul_mul, hsX_pow, Matrix.smul_mul]
      have hprod : (X ^ M).map Polynomial.C * X.map Polynomial.C = (X ^ (M + 1)).map Polynomial.C := by
        rw [pow_succ]; ext x y; simp [Matrix.mul_apply, map_sum, map_mul]
      rw [hprod, SqFreeRing.zz21 hX]
      have hz : ((0 : Matrix α α A).map Polynomial.C) = 0 := by ext x y; simp
      rw [hz, smul_zero, smul_zero, Matrix.trace_zero]
    rw [hM_term, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hneg_pow, Matrix.smul_mul, hsX_pow, Matrix.smul_mul]
    have hprod : (X ^ j).map Polynomial.C * X.map Polynomial.C = (X ^ (j + 1)).map Polynomial.C := by
      rw [pow_succ]; ext x y; simp [Matrix.mul_apply, map_sum, map_mul]
    rw [hprod, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    have htr : Matrix.trace ((X ^ (j + 1)).map Polynomial.C) = Polynomial.C (Matrix.trace (X ^ (j + 1))) := by
      simp [Matrix.trace, map_sum]
    rw [htr]
    have hneg1 : ((-1 : Polynomial A) ^ j) = Polynomial.C (((-1 : ℚ) ^ j) • (1 : A)) := by
      rw [Algebra.smul_def, mul_one, map_pow, map_neg, map_one, map_pow, map_neg, map_one]
    rw [hneg1]
    have hCsmul : Polynomial.C (((-1 : ℚ) ^ j) • Matrix.trace (X ^ (j + 1))) =
        Polynomial.C (((-1 : ℚ) ^ j) • (1 : A)) * Polynomial.C (Matrix.trace (X ^ (j + 1))) := by
      rw [← map_mul, Algebra.smul_mul_assoc, one_mul]
    rw [hCsmul]; ring
  
  have hQ_der : (E * B.det).derivative = 0 := by
    rw [Polynomial.derivative_mul, hE_der, zz1e, hadj, hB_der,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← hΛp_der, Polynomial.derivative_neg]
    ring
  have hQ_zero : (E * B.det).eval 0 = 1 := by
    rw [Polynomial.eval_mul]
    have hΛ0 : Λp.eval 0 = 0 := by
      simp only [Λp, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.1 hm).1; omega
      simp [zero_pow hm0]
    have hE0 : E.eval 0 = 1 := by
      simp only [E, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_neg, hΛ0, neg_zero]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [zero_pow hk]
      · intro h; exact (h (Finset.mem_range.2 (Nat.succ_pos _))).elim
    have hB0 : B.det.eval 0 = 1 := by
      change (Polynomial.evalRingHom (0 : A)) B.det = 1
      rw [RingHom.map_det]
      have hmap : (Polynomial.evalRingHom (0 : A)).mapMatrix B = 1 := by
        ext x y
        by_cases h : x = y <;> simp [B, Matrix.one_apply, h]
      rw [hmap, Matrix.det_one]
    rw [hE0, hB0, mul_one]
  have hQ_eq : E * B.det = 1 :=
    zz14 (by rw [hQ_der, Polynomial.derivative_one])
      (by rw [hQ_zero, Polynomial.eval_one])
  
  have h1 := congrArg (Polynomial.eval (1 : A)) hQ_eq
  rw [Polynomial.eval_mul, Polynomial.eval_one] at h1
  let Λ : A := ∑ m ∈ Finset.Icc 1 M, ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) • Matrix.trace (X ^ m)
  have hΛ1 : Λp.eval 1 = Λ := by
    simp [Λp, Λ, Polynomial.eval_finsetSum]
  have hE1 : E.eval 1 = SqFreeRing.sfExp (-Λ) := by
    simp only [E, SqFreeRing.sfExp, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_neg, hΛ1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_mul_assoc, one_mul]
  have hB1 : B.det.eval 1 = (1 + X).det := by
    change (Polynomial.evalRingHom (1 : A)) B.det = (1 + X).det
    rw [RingHom.map_det]
    congr 1
    refine Matrix.ext fun x y => ?_
    by_cases h : x = y <;> simp [B, h]
  rw [hE1, hB1] at h1
  have hΛ_empty : Λ.coeff ∅ = 0 := by
    rw [SqFreeRing.sum_coeff]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [SqFreeRing.smul_coeff, Matrix.trace, SqFreeRing.sum_coeff]
    have hm1 : 0 < m := (Finset.mem_Icc.1 hm).1
    have hz : ∑ x : α, ((X ^ m).diag x).coeff ∅ = 0 :=
      Finset.sum_eq_zero fun x _ =>
        SqFreeRing.zz0d hX m x x ∅ (by simpa using hm1)
    rw [hz, mul_zero]
  calc (1 + X).det = 1 * (1 + X).det := (one_mul _).symm
    _ = (SqFreeRing.sfExp Λ * SqFreeRing.sfExp (-Λ)) * (1 + X).det := by
          rw [SqFreeRing.sfExp_mul_neg hΛ_empty]
    _ = SqFreeRing.sfExp Λ * (SqFreeRing.sfExp (-Λ) * (1 + X).det) := by rw [mul_assoc]
    _ = SqFreeRing.sfExp Λ := by rw [h1, mul_one]

lemma zz0z {s : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hs : 1 ≤ s) (d : ι → BinarySpace s) (hd : ∀ i, d i ≠ 0) :
    let X : Matrix (BinarySpace s) (BinarySpace s) (SqFreeRing ι) :=
      ∑ i : ι, SqFreeRing.var i • (BMat hs d hd i).map (algebraMap ℚ (SqFreeRing ι))
    let Λ : SqFreeRing ι :=
      (1 / 2 : ℚ) • ∑ m ∈ Finset.Icc 1 (Fintype.card ι),
        ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) • Matrix.trace (X ^ m)
    Λ.coeff ∅ = 0 ∧ ∀ S : Finset ι, S.Nonempty → Λ.coeff S = Lcoeff hs d hd S := by
  intro X Λ
  have hX_pow : ∀ m : ℕ,
      X ^ m = ∑ f : Fin m → ι,
        ((List.ofFn f).map SqFreeRing.var).prod •
          (BWord hs d hd (List.ofFn f)).map (algebraMap ℚ (SqFreeRing ι)) := by
    intro m
    induction m with
    | zero =>
      have hu : (Finset.univ : Finset (Fin 0 → ι)) = {Fin.elim0} := by
        ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext i; exact Fin.elim0 i
      rw [pow_zero, hu, Finset.sum_singleton]
      refine Matrix.ext fun x y => SqFreeRing.ext fun S => ?_
      by_cases h : x = y <;> simp [BWord, h, Matrix.one_apply]
    | succ m ih =>
      rw [pow_succ', ih, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hsplit := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) => ι)).symm
        (fun f : Fin (m + 1) → ι =>
          ((List.ofFn f).map SqFreeRing.var).prod •
            (BWord hs d hd (List.ofFn f)).map (algebraMap ℚ (SqFreeRing ι)))
        (fun p : ι × (Fin m → ι) =>
          (SqFreeRing.var p.1 * ((List.ofFn p.2).map SqFreeRing.var).prod) •
            ((BMat hs d hd p.1).map (algebraMap ℚ (SqFreeRing ι)) *
              (BWord hs d hd (List.ofFn p.2)).map (algebraMap ℚ (SqFreeRing ι))))
        (fun f => by
          have hcons : List.ofFn f = f 0 :: List.ofFn (fun j : Fin m => f j.succ) :=
            List.ofFn_succ
          simp only [Fin.consEquiv_symm_apply, hcons, List.map_cons, List.prod_cons, BWord]
          congr 1
          ext x y
          simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
          rfl)
      rw [hsplit, Fintype.sum_prod_type]
  have htr_pow : ∀ m : ℕ, ∀ S : Finset ι,
      (Matrix.trace (X ^ m)).coeff S =
        if S.card = m then ∑ w ∈ orderings S, Matrix.trace (BWord hs d hd w) else 0 := by
    intro m S
    rw [hX_pow m, Matrix.trace_sum, SqFreeRing.sum_coeff]
    have hterm : ∀ f : Fin m → ι,
        (Matrix.trace (((List.ofFn f).map SqFreeRing.var).prod •
          (BWord hs d hd (List.ofFn f)).map (algebraMap ℚ (SqFreeRing ι)))).coeff S =
        if (List.ofFn f).Nodup ∧ (List.ofFn f).toFinset = S then
          Matrix.trace (BWord hs d hd (List.ofFn f))
        else 0 := by
      intro f
      rw [Matrix.trace_smul, smul_eq_mul, SqFreeRing.list_prod_var]
      have htrC : Matrix.trace ((BWord hs d hd (List.ofFn f)).map (algebraMap ℚ (SqFreeRing ι))) =
          algebraMap ℚ (SqFreeRing ι) (Matrix.trace (BWord hs d hd (List.ofFn f))) := by
        simp [Matrix.trace, map_sum]
      rw [htrC, mul_comm, ← Algebra.smul_def]
      by_cases hnd : (List.ofFn f).Nodup
      · simp only [if_pos hnd, SqFreeRing.smul_coeff, SqFreeRing.mon_coeff]
        by_cases hfin : (List.ofFn f).toFinset = S
        · simp [hnd, hfin]
        · simp [hfin, Ne.symm hfin]
      · simp [hnd]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    by_cases hcard : S.card = m
    · rw [if_pos hcard]
      refine Finset.sum_bij (fun f _ => List.ofFn f) ?_ ?_ ?_ ?_
      · intro f hf
        rw [Finset.mem_filter] at hf
        exact zz02.2 hf.2
      · intro f₁ _ f₂ _ heq
        exact List.ofFn_injective heq
      · intro w hw
        have hlen : w.length = m := (zz04 hw).trans hcard
        refine ⟨fun i => w[i.val]'(by omega), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hof : List.ofFn (fun i : Fin m => w[i.val]'(by omega)) = w := by
            refine List.ext_get (by simp [hlen]) fun i h1 h2 => by simp
          rw [hof]
          exact zz02.1 hw
        · refine List.ext_get (by simp [hlen]) fun i h1 h2 => by simp
      · intro _ _; rfl
    · rw [if_neg hcard]
      refine Finset.sum_eq_zero fun f hf => ?_
      rw [Finset.mem_filter] at hf
      have hlen : S.card = m := by
        rw [← hf.2.2, List.toFinset_card_of_nodup hf.2.1, List.length_ofFn]
      exact (hcard hlen).elim
  constructor
  · simp only [Λ, SqFreeRing.smul_coeff, SqFreeRing.sum_coeff]
    have h0 : ∑ m ∈ Finset.Icc 1 (Fintype.card ι),
        ((-1 : ℚ) ^ (m - 1) / (m : ℚ)) * (Matrix.trace (X ^ m)).coeff ∅ = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [htr_pow m ∅]
      have hm0 : (0 : ℕ) ≠ m := by have := (Finset.mem_Icc.1 hm).1; omega
      simp [hm0]
    rw [h0, mul_zero]
  · intro S hSne
    simp only [Λ, SqFreeRing.smul_coeff, SqFreeRing.sum_coeff]
    have hcard_mem : S.card ∈ Finset.Icc 1 (Fintype.card ι) :=
      Finset.mem_Icc.2 ⟨Finset.card_pos.2 hSne, Finset.card_le_univ S⟩
    rw [Finset.sum_eq_single S.card]
    · rw [htr_pow S.card S, if_pos rfl, Lcoeff]
      ring
    · intro m _ hm
      rw [htr_pow m S, if_neg (Ne.symm hm), mul_zero]
    · intro h; exact (h hcard_mem).elim

end JacobiLogDet

end OMA.BGS
