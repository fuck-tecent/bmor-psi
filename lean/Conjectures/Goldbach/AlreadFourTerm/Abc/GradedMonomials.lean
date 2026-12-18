import Conjectures.Goldbach.AlreadFourTerm.Abc.WindowAverages
import Conjectures.Goldbach.AlreadFourTerm.Abc.NormEstimates
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M91197 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF MvPolynomial
theorem logLeSqrt_5 {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ 2 * Real.sqrt x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]; simp
  · have h1 := Real.log_sqrt hx
    have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 h)
    linarith
theorem logBound_85 {k Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k)
    (hJA : (((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) : ℝ) ≤ J) (hq : 1 < q)
    (real60 : (q : ℝ) ≤ 2 * (mvPolySupport_2 k * J) ^ 10) :
    0 < Real.log q ∧ Real.log q ≤ mvPolySupport_3 k * J ∧ Q' * Real.log q ≤ J ∧ (Q' : ℝ) * k ^ 2 ≤ J ∧ 0 < J := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 10 ^ 4 * (k : ℝ) ^ 8 * (Q' + 1) := ⟨_, rfl⟩
  have hJ' : m ^ 2 ≤ J := by rw [hm]; push_cast at hJA; norm_num at hJA ⊢; linarith
  have hk1Aux : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hKBound_2 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1Aux
  have hPowEqPowLePowRight_85 : (k : ℝ) ^ 6 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk1Aux (by norm_num)
  have hPowEqPowLePowRight_88 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk1Aux (by norm_num)
  have hPowEqPowLePowRight_181 : (k : ℝ) ≤ (k : ℝ) ^ 8 := by simpa using pow_le_pow_right₀ hk1Aux (show 1 ≤ 8 by norm_num)
  have hAevalGtElim : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have hm1 : 10 ^ 4 * (k : ℝ) ^ 8 ≤ m := by rw [hm]; nlinarith
  have hMLeIntermediateField : 10 ^ 4 * ((Q' : ℝ) + 1) ≤ m := by rw [hm]; nlinarith
  have hmkImpl : (Q' : ℝ) * k ^ 2 ≤ m := by rw [hm]; nlinarith [mul_le_mul_of_nonneg_left hPowEqPowLePowRight_88 hAevalGtElim]
  have hm0 : 1 ≤ m := by linarith
  have hJLeIsRing : m ≤ J := by nlinarith
  have hS : m ≤ Real.sqrt J := by
    have h := Real.sqrt_le_sqrt hJ'
    rwa [Real.sqrt_sq (by linarith)] at h
  have ext4 : Real.sqrt J * Real.sqrt J = J := Real.mul_self_sqrt (by linarith)
  have hS1 : 1 ≤ Real.sqrt J := by linarith
  have hscAux : (mvPolySupport_2 k : ℝ) = 4 * k := by unfold mvPolySupport_2; push_cast; ring
  have hPolyGtMap : 0 < (mvPolySupport_2 k : ℝ) * J := by rw [hscAux]; exact mul_pos (by linarith) (by linarith)
  have hW : (mvPolySupport_2 k : ℝ) * J ≤ J * J := by
    rw [hscAux]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hq0Aux : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have h1 : Real.log q ≤ Real.log 2 + 10 * Real.log ((mvPolySupport_2 k : ℝ) * J) := by
    calc Real.log q ≤ Real.log (2 * ((mvPolySupport_2 k : ℝ) * J) ^ 10) := Real.log_le_log hq0Aux real60
      _ = Real.log 2 + 10 * Real.log ((mvPolySupport_2 k : ℝ) * J) := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero _ hPolyGtMap.ne'), Real.log_pow]; push_cast; ring
  have h2 : Real.log ((mvPolySupport_2 k : ℝ) * J) ≤ 2 * Real.log J := by
    calc Real.log ((mvPolySupport_2 k : ℝ) * J) ≤ Real.log (J * J) := Real.log_le_log hPolyGtMap hW
      _ = 2 * Real.log J := by rw [Real.log_mul (by linarith) (by linarith)]; ring
  have h3 : Real.log J ≤ 2 * Real.sqrt J := logLeSqrt_5 (by linarith)
  have h4 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h5 : Real.log q ≤ 41 * Real.sqrt J := by linarith
  have h6Aux : m * Real.log q ≤ 41 * J := by
    calc m * Real.log q ≤ Real.sqrt J * (41 * Real.sqrt J) := mul_le_mul hS h5 hL.le (by linarith)
      _ = 41 * (Real.sqrt J * Real.sqrt J) := by ring
      _ = 41 * J := by rw [ext4]
  refine ⟨hL, ?_, ?_, by linarith, by linarith⟩
  · have h7 : 1640 * (k : ℝ) ^ 6 ≤ m := by nlinarith
    have h8Aux := mul_le_mul_of_nonneg_right h7 hL.le
    unfold mvPolySupport_3
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    nlinarith
  · have h8Aux := mul_le_mul_of_nonneg_right (show 41 * (Q' : ℝ) ≤ m by linarith) hL.le
    nlinarith
theorem logBound_595 {n k q : ℕ} {J : ℝ} (hL : 0 < Real.log q) (hJA : 0 ≤ J)
    (hr : (0 : ℝ) < mvPolySupport n k) :
    J / mvPolySupport n k ≤ logMvPoly n k q J * Real.log q ∧ (logMvPoly n k q J : ℝ) * Real.log q ≤ J / mvPolySupport n k + Real.log q := by
  have h0 : 0 ≤ J / ((mvPolySupport n k : ℝ) * Real.log q) := div_nonneg hJA (mul_pos hr hL).le
  have h1 := Nat.le_ceil (J / ((mvPolySupport n k : ℝ) * Real.log q))
  have h2 := Nat.ceil_lt_add_one h0
  have he : J / ((mvPolySupport n k : ℝ) * Real.log q) * Real.log q = J / mvPolySupport n k := by
    field_simp
  unfold logMvPoly
  constructor
  · calc J / mvPolySupport n k = J / ((mvPolySupport n k : ℝ) * Real.log q) * Real.log q := he.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hL.le
  · calc (⌈J / ((mvPolySupport n k : ℝ) * Real.log q)⌉₊ : ℝ) * Real.log q
        ≤ (J / ((mvPolySupport n k : ℝ) * Real.log q) + 1) * Real.log q := mul_le_mul_of_nonneg_right h2.le hL.le
      _ = J / mvPolySupport n k + Real.log q := by rw [add_mul, he, one_mul]
theorem mulEq_1376 {k : ℕ} (hk : 1 ≤ k) (x J : ℝ) : x / mvPolySupport_2 k * (mvPolySupport_2 k * J) = x * J := by
  have : (0 : ℝ) < mvPolySupport_2 k := by unfold mvPolySupport_2; exact_mod_cast (show 0 < 4 * k by omega)
  field_simp
theorem mulEq_1163 {k : ℕ} (hk : 1 ≤ k) (J : ℝ) : 1 / (4 * (mvPolySupport_2 k : ℝ)) * (mvPolySupport_2 k * J) = J / 4 := by
  have : (0 : ℝ) < mvPolySupport_2 k := by unfold mvPolySupport_2; exact_mod_cast (show 0 < 4 * k by omega)
  field_simp
theorem jLeMul_3 {k : ℕ} (hk : 1 ≤ k) {J : ℝ} (hJA : 0 ≤ J) : J ≤ mvPolySupport_2 k * J :=
  le_mul_of_one_le_left hJA (by unfold mvPolySupport_2; exact_mod_cast (show 1 ≤ 4 * k by omega))
theorem arithmeticEqLog_3 {U : ℤ} (h : 0 < U) : intHt U = Real.log U := by
  have h1 : (1 : ℝ) ≤ U := by exact_mod_cast h
  rw [intHt, abs_of_pos (by linarith), max_eq_right h1]
theorem logBound_306 {q i : ℕ} (hq : 0 < q) {U : ℤ} (h : (q : ℤ) ^ i ≤ U) :
    (i : ℝ) * Real.log q ≤ intHt U := by
  have h1 : ((q : ℝ) ^ i) ≤ max 1 |(U : ℝ)| :=
    le_max_of_le_right ((show ((q : ℝ) ^ i) ≤ U by exact_mod_cast h).trans (le_abs_self _))
  rw [intHt, ← Real.log_pow]
  exact Real.log_le_log (pow_pos (by exact_mod_cast hq) _) h1
theorem arithmeticLeLog_4 {q i : ℕ} (hq : 0 < q) {y : ℤ} (h : |y| ≤ (q : ℤ) ^ i) :
    intHt y ≤ i * Real.log q := by
  have hq1Aux : (1 : ℝ) ≤ (q : ℝ) ^ i := one_le_pow₀ (by exact_mod_cast hq)
  have h1 : max 1 |(y : ℝ)| ≤ (q : ℝ) ^ i :=
    max_le hq1Aux (by exact_mod_cast h)
  rw [intHt, ← Real.log_pow]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) h1
theorem maxExp_5 {q m : ℕ} (hq : 0 < q) {x : ℤ} (h : intHt x ≤ m * Real.log q) :
    |(x : ℝ)| ≤ (q : ℝ) ^ m := by
  have hq0Aux : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : max 1 |(x : ℝ)| = Real.exp (intHt x) := by
    rw [intHt, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  have h2 : Real.exp ((m : ℝ) * Real.log q) = (q : ℝ) ^ m := by
    rw [← Real.log_pow, Real.exp_log (pow_pos hq0Aux _)]
  calc |(x : ℝ)| ≤ max 1 |(x : ℝ)| := le_max_right _ _
    _ = Real.exp (intHt x) := h1
    _ ≤ Real.exp ((m : ℝ) * Real.log q) := Real.exp_le_exp.2 h
    _ = (q : ℝ) ^ m := h2
theorem expBound_17 {c : ℤ} {AevalEqSubmodSystem : ℕ} {J : ℝ} (hQc : 0 < AevalEqSubmodSystem) (h : (AevalEqSubmodSystem : ℝ) * intHt c ≤ J) :
    |(c : ℝ)| ≤ Real.exp (J / AevalEqSubmodSystem) := by
  have h1 : intHt c ≤ J / AevalEqSubmodSystem := by
    rw [le_div_iff₀ (by exact_mod_cast hQc)]; linarith
  have h2 : max 1 |(c : ℝ)| = Real.exp (intHt c) := by
    rw [intHt, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  calc |(c : ℝ)| ≤ max 1 |(c : ℝ)| := le_max_right _ _
    _ = Real.exp (intHt c) := h2
    _ ≤ Real.exp (J / AevalEqSubmodSystem) := Real.exp_le_exp.2 h1
theorem supportLeCard_7 {ι : Type} [Fintype ι] (U : MvPolynomial ι ℤ) {k : ℕ}
    (h : U.totalDegree ≤ k) : U.support.card ≤ (k + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ a ∈ U.support, ∀ i, a i ≤ k := by
    intro a ha i
    refine le_trans ?_ ((MvPolynomial.le_totalDegree ha).trans h)
    by_cases hi : a i = 0
    · rw [hi]; exact Nat.zero_le _
    · exact Finset.single_le_sum (f := fun j => a j) (fun j _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.2 hi)
  have h1 : U.support.card ≤ (Finset.univ : Finset (ι → Fin (k + 1))).card := by
    refine Finset.card_le_card_of_injOn (fun a i => ⟨min (a i) k, by omega⟩) ?_ ?_
    · intro a _; exact Finset.mem_univ _
    · intro a ha b hb hab
      ext i
      have h2 := congrArg Fin.val (congrFun hab i)
      have h3 := key a ha i
      have h4 := key b hb i
      simp only at h2
      omega
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using h1
theorem evalSupport {ι : Type} (U : MvPolynomial ι ℤ) (z : ι → ℤ) (w : ι → ℕ) {B : ℝ}
    (hB : 1 ≤ B) (hz : ∀ l, |(z l : ℝ)| ≤ B ^ w l) {AevalEqSubmodSystem : ℕ} {J : ℝ} (hQc : 0 < AevalEqSubmodSystem)
    (hc : ∀ a, (AevalEqSubmodSystem : ℝ) * intHt (U.coeff a) ≤ J) :
    |((eval z U : ℤ) : ℝ)| ≤ U.support.card * (Real.exp (J / AevalEqSubmodSystem) * B ^ supportSup w U) := by
  rw [MvPolynomial.eval_eq]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ ?_).trans (le_of_eq (nsmul_eq_mul _ _)))
  intro d hd
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul (expBound_17 hQc (hc d)) ?_ (Finset.prod_nonneg fun i _ => abs_nonneg _)
    (Real.exp_pos _).le
  calc ∏ i ∈ d.support, |(z i : ℝ) ^ d i| ≤ ∏ i ∈ d.support, (B ^ w i) ^ d i :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
          (fun i _ => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hz i) _)
    _ = B ^ Finsupp.weight w d := by
        rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_mul, smul_eq_mul, mul_comm]
    _ ≤ B ^ supportSup w U := pow_le_pow_right₀ hB (Finset.le_sup (f := fun a => Finsupp.weight w a) hd)
theorem logBound_293 {q : ℕ} (hq : 1 < q) {U : ℤ} (hU : 0 < U) :
    (q : ℤ) ^ Nat.log q U.toNat ≤ U ∧ U < (q : ℤ) ^ (Nat.log q U.toNat + 1) := by
  have h3 : ((U.toNat : ℕ) : ℤ) = U := Int.toNat_of_nonneg hU.le
  have h0 : U.toNat ≠ 0 := by omega
  have h1 := (Nat.cast_le (α := ℤ)).2 (Nat.pow_log_le_self q h0)
  have h2 := (Nat.cast_lt (α := ℤ)).2 (Nat.lt_pow_succ_log_self hq U.toNat)
  rw [Nat.cast_pow, h3] at h1 h2
  exact ⟨h1, h2⟩
theorem mulBoundAux_301 {Q' k : ℕ} (hk : 1 ≤ k) {J a b : ℝ} (hJA : 0 ≤ J) (h : a ≤ b) :
    (Q' : ℝ) * (a - b) ≤ mvPolySupport_2 k * J :=
  (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)).trans (hJA.trans (jLeMul_3 hk hJA))
theorem mulBoundAux_184 {a b : ℕ} {L T W : ℝ} (h : (a : ℝ) * L ≤ T * W) :
    ((a * b : ℕ) : ℝ) * L ≤ (b : ℝ) * T * W := by
  have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
  push_cast
  linarith
theorem logLeAdd_12 {n k q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hL : 0 < Real.log q) (hJA : 0 ≤ J)
    (hr : (0 : ℝ) < mvPolySupport n k) (hη : Real.log q ≤ mvPolySupport_3 k * J) :
    (logMvPoly n k q J : ℝ) * Real.log q ≤ subgroupAux_14 n k * (mvPolySupport_2 k * J) := by
  have h := (logBound_595 (n := n) (k := k) (q := q) hL hJA hr).2
  rw [subgroupAux_14, mulEq_1376 hk]
  have : (1 / (mvPolySupport n k : ℝ) + mvPolySupport_3 k) * J = J / mvPolySupport n k + mvPolySupport_3 k * J := by ring
  linarith
theorem logBound_588 {n k q : ℕ} {J : ℝ} (hL : 0 < Real.log q) (hJA : 0 ≤ J)
    (hr : (0 : ℝ) < mvPolySupport n k) {x : ℤ} {t : ℝ} (h : intHt x ≤ t * J) :
    intHt x ≤ ((logMvPoly n k q J * ⌈(mvPolySupport n k : ℝ) * t⌉₊ : ℕ) : ℝ) * Real.log q := by
  have h1 : (mvPolySupport n k : ℝ) * t ≤ ⌈(mvPolySupport n k : ℝ) * t⌉₊ := Nat.le_ceil _
  have h2 := (logBound_595 (n := n) (k := k) (q := q) hL hJA hr).1
  have h3 : t * J = ((mvPolySupport n k : ℝ) * t) * (J / mvPolySupport n k) := by field_simp
  calc intHt x ≤ t * J := h
    _ = ((mvPolySupport n k : ℝ) * t) * (J / mvPolySupport n k) := h3
    _ ≤ (⌈(mvPolySupport n k : ℝ) * t⌉₊ : ℝ) * (J / mvPolySupport n k) :=
        mul_le_mul_of_nonneg_right h1 (div_nonneg hJA hr.le)
    _ ≤ (⌈(mvPolySupport n k : ℝ) * t⌉₊ : ℝ) * (logMvPoly n k q J * Real.log q) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ = ((logMvPoly n k q J * ⌈(mvPolySupport n k : ℝ) * t⌉₊ : ℕ) : ℝ) * Real.log q := by push_cast; ring
theorem logBound_573 {k Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ} (hU : 0 < U)
    (hLe_75 : intHt U ≤ J / 4) (hLogLeJ : Q' * Real.log q ≤ J) (hJA : 0 ≤ J) :
    ((Nat.log q U.toNat : ℕ) : ℝ) * Real.log q ≤ 1 / (4 * (mvPolySupport_2 k : ℝ)) * (mvPolySupport_2 k * J) ∧
    (Q' : ℝ) * (intHt U - (Nat.log q U.toNat : ℕ) * Real.log q) ≤ mvPolySupport_2 k * J := by
  obtain ⟨h1, h2⟩ := logBound_293 hq hU
  have a1 := logBound_306 (by omega) h1
  have a2 := arithmeticLeLog_4 (q := q) (i := Nat.log q U.toNat + 1) (by omega) (y := U)
    (by rw [abs_of_pos hU]; exact h2.le)
  push_cast at a2
  refine ⟨by rw [mulEq_1163 hk]; linarith, ?_⟩
  calc (Q' : ℝ) * (intHt U - (Nat.log q U.toNat : ℕ) * Real.log q) ≤ Q' * Real.log q :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ ≤ J := hLogLeJ
    _ ≤ mvPolySupport_2 k * J := jLeMul_3 hk hJA
theorem logBound_632 {k Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ} (hU : 0 < U)
    (hLe_75 : intHt U ≤ J / 4) (hη : Real.log q ≤ mvPolySupport_3 k * J) (hJA : 0 ≤ J) (a : ℕ) :
    ((Nat.log q U.toNat + 1 : ℕ) : ℝ) * Real.log q ≤ (1 / 4 + mvPolySupport_3 k) / mvPolySupport_2 k * (mvPolySupport_2 k * J) ∧
    (Q' : ℝ) * (intHt (((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U) -
        ((Nat.log q U.toNat + 1 : ℕ) : ℝ) * Real.log q) ≤ mvPolySupport_2 k * J := by
  obtain ⟨h1, h2⟩ := logBound_293 hq hU
  have a1 := logBound_306 (by omega) h1
  have h3 : 0 ≤ ((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U := Int.emod_nonneg _ hU.ne'
  have h4 := Int.emod_lt_of_pos ((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) hU
  refine ⟨?_, mulBoundAux_301 hk hJA
    (arithmeticLeLog_4 (by omega) (by rw [abs_of_nonneg h3]; exact (h4.trans h2).le))⟩
  rw [mulEq_1376 hk]
  push_cast
  have : (1 / 4 + mvPolySupport_3 k) * J = J / 4 + mvPolySupport_3 k * J := by ring
  linarith
theorem inlInrEmodDe {q : ℕ} (hq : 0 < q) {U : ℤ} (hU : 0 < U) (a i : ℕ) (hi : (q : ℤ) ^ i ≤ U) :
    |((q : ℤ) ^ a * (q : ℤ) ^ (i + 1) - ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1)) % U) / U| ≤ (q : ℤ) ^ (a + 1) := by
  have inlInr : 0 ≤ (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) := by positivity
  have h1 : (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) - ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1)) % U =
      U * ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1) / U) := by rw [Int.emod_def]; ring
  rw [h1, Int.mul_ediv_cancel_left _ hU.ne']
  have h2 : 0 ≤ (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) / U := Int.ediv_nonneg inlInr hU.le
  have h3 := Int.ediv_mul_le ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1)) hU.ne'
  have h4 : (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) = (q : ℤ) ^ (a + 1) * (q : ℤ) ^ i := by ring
  have h5 : (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) ≤ (q : ℤ) ^ (a + 1) * U := by
    rw [h4]; exact mul_le_mul_of_nonneg_left hi (by positivity)
  rw [abs_of_nonneg h2]
  exact le_of_mul_le_mul_right (h3.trans h5) hU
theorem logBound_558 {n k Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ} (hU : 0 < U)
    (hJA : 0 ≤ J) (hL : 0 < Real.log q) (hr : (0 : ℝ) < mvPolySupport n k) (hη : Real.log q ≤ mvPolySupport_3 k * J) :
    ((logMvPoly n k q J + 1 : ℕ) : ℝ) * Real.log q ≤ (1 / (mvPolySupport n k : ℝ) + 2 * mvPolySupport_3 k) / mvPolySupport_2 k * (mvPolySupport_2 k * J) ∧
    (Q' : ℝ) * (intHt (((q : ℤ) ^ logMvPoly n k q J * (q : ℤ) ^ (Nat.log q U.toNat + 1) -
        ((q : ℤ) ^ logMvPoly n k q J * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U) / U) -
        ((logMvPoly n k q J + 1 : ℕ) : ℝ) * Real.log q) ≤ mvPolySupport_2 k * J := by
  obtain ⟨h1, -⟩ := logBound_293 hq hU
  have h2 := (logBound_595 (n := n) (k := k) (q := q) hL hJA hr).2
  refine ⟨?_, mulBoundAux_301 hk hJA
    (arithmeticLeLog_4 (by omega) (inlInrEmodDe (by omega) hU _ _ h1))⟩
  rw [mulEq_1376 hk]
  push_cast
  have : (1 / (mvPolySupport n k : ℝ) + 2 * mvPolySupport_3 k) * J = J / mvPolySupport n k + 2 * (mvPolySupport_3 k * J) := by ring
  linarith
theorem supportSupBound_5 {ι : Type} [Fintype ι] {n k Q' AevalEqSubmodSystem q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q)
    (hι : Fintype.card ι ≤ k) (hL : 0 < Real.log q) (hJA : 0 ≤ J) (hr : (0 : ℝ) < mvPolySupport n k)
    (hIQ : (logMvPoly n k q J : ℝ) * Real.log q ≤ subgroupAux_14 n k * (mvPolySupport_2 k * J))
    (realAux_53 : (Q' : ℝ) * k ^ 2 ≤ J) (hAddBound_19 : Q' + 1 ≤ AevalEqSubmodSystem) {τ : ι → ℝ} {z : ι → ℤ}
    (hz : ∀ l, intHt (z l) ≤ τ l * J) {U : MvPolynomial ι ℤ} (toNatAux_17 : CharZeroH k AevalEqSubmodSystem J U) (hU : 0 < eval z U) :
    ((logMvPoly n k q J * supportSup (zilberHeights n k τ) U : ℕ) : ℝ) * Real.log q ≤
        (supportSup (zilberHeights n k τ) U : ℝ) * subgroupAux_14 n k * (mvPolySupport_2 k * J) ∧
    (Q' : ℝ) * (intHt ((q : ℤ) ^ Nat.log q (eval z U).toNat) -
        ((logMvPoly n k q J * supportSup (zilberHeights n k τ) U : ℕ) : ℝ) * Real.log q) ≤ mvPolySupport_2 k * J := by
  refine ⟨mulBoundAux_184 hIQ, ?_⟩
  have hq0Aux : 0 < q := by omega
  have hMulLeM : (0 : ℝ) < q := by exact_mod_cast hq0Aux
  have hk1Aux : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQc : 0 < AevalEqSubmodSystem := by omega
  have hB : (1 : ℝ) ≤ (q : ℝ) ^ logMvPoly n k q J := one_le_pow₀ (by exact_mod_cast hq0Aux)
  have hBBd8 : ∀ l, |(z l : ℝ)| ≤ ((q : ℝ) ^ logMvPoly n k q J) ^ zilberHeights n k τ l := by
    intro l
    rw [← pow_mul]
    exact maxExp_5 hq0Aux (logBound_588 hL hJA hr (hz l))
  have h1 := evalSupport U z (zilberHeights n k τ) hB hBBd8 hQc toNatAux_17.2
  have hcard : (U.support.card : ℝ) ≤ ((k : ℝ) + 1) ^ k := by
    have := (supportLeCard_7 U toNatAux_17.1).trans
      (Nat.pow_le_pow_right (Nat.succ_pos k) hι)
    exact_mod_cast this
  have hUInclusion : (0 : ℝ) < ((eval z U : ℤ) : ℝ) := by exact_mod_cast hU
  have hpos : (0 : ℝ) < Real.exp (J / AevalEqSubmodSystem) * ((q : ℝ) ^ logMvPoly n k q J) ^ supportSup (zilberHeights n k τ) U :=
    mul_pos (Real.exp_pos _) (pow_pos (pow_pos hMulLeM _) _)
  have h2 : ((eval z U : ℤ) : ℝ) ≤
      ((k : ℝ) + 1) ^ k * (Real.exp (J / AevalEqSubmodSystem) * ((q : ℝ) ^ logMvPoly n k q J) ^ supportSup (zilberHeights n k τ) U) :=
    (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_right hcard hpos.le))
  have h3 : Real.log ((eval z U : ℤ) : ℝ) ≤ k * Real.log ((k : ℝ) + 1) +
      (J / AevalEqSubmodSystem + ((logMvPoly n k q J * supportSup (zilberHeights n k τ) U : ℕ) : ℝ) * Real.log q) := by
    calc Real.log ((eval z U : ℤ) : ℝ) ≤ Real.log (((k : ℝ) + 1) ^ k *
          (Real.exp (J / AevalEqSubmodSystem) * ((q : ℝ) ^ logMvPoly n k q J) ^ supportSup (zilberHeights n k τ) U)) := Real.log_le_log hUInclusion h2
      _ = k * Real.log ((k : ℝ) + 1) +
          (J / AevalEqSubmodSystem + ((logMvPoly n k q J * supportSup (zilberHeights n k τ) U : ℕ) : ℝ) * Real.log q) := by
        rw [Real.log_mul (by positivity) hpos.ne', Real.log_mul (Real.exp_pos _).ne'
          (pow_pos (pow_pos hMulLeM _) _).ne', Real.log_pow, Real.log_exp, ← pow_mul, Real.log_pow]
  obtain ⟨h4, -⟩ := logBound_293 hq hU
  have h5 := logBound_306 hq0Aux h4
  rw [arithmeticEqLog_3 hU] at h5
  have h6Aux : intHt ((q : ℤ) ^ Nat.log q (eval z U).toNat) ≤ (Nat.log q (eval z U).toNat : ℕ) * Real.log q :=
    arithmeticLeLog_4 hq0Aux (abs_of_nonneg (by positivity)).le
  have h7 : Real.log ((k : ℝ) + 1) ≤ k := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 1 by positivity); linarith
  have hMulLeMulOfNonnegLeftEq := mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have h8Aux : (Q' : ℝ) * (J / AevalEqSubmodSystem) ≤ J := by
    have hToNat : (0 : ℝ) < AevalEqSubmodSystem := by exact_mod_cast hQc
    have : (Q' : ℝ) ≤ AevalEqSubmodSystem := by exact_mod_cast (show Q' ≤ AevalEqSubmodSystem by omega)
    calc (Q' : ℝ) * (J / AevalEqSubmodSystem) ≤ AevalEqSubmodSystem * (J / AevalEqSubmodSystem) := mul_le_mul_of_nonneg_right this (div_nonneg hJA hToNat.le)
      _ = J := by field_simp
  have h9Aux : intHt ((q : ℤ) ^ Nat.log q (eval z U).toNat) -
      ((logMvPoly n k q J * supportSup (zilberHeights n k τ) U : ℕ) : ℝ) * Real.log q ≤ k ^ 2 + J / AevalEqSubmodSystem := by
    rw [sq]; linarith
  calc (Q' : ℝ) * (intHt ((q : ℤ) ^ Nat.log q (eval z U).toNat) -
        ((logMvPoly n k q J * supportSup (zilberHeights n k τ) U : ℕ) : ℝ) * Real.log q) ≤ Q' * (k ^ 2 + J / AevalEqSubmodSystem) :=
        mul_le_mul_of_nonneg_left h9Aux (Nat.cast_nonneg _)
    _ = Q' * k ^ 2 + Q' * (J / AevalEqSubmodSystem) := by ring
    _ ≤ J + J := add_le_add realAux_53 h8Aux
    _ ≤ mvPolySupport_2 k * J := by unfold mvPolySupport_2; push_cast; nlinarith
theorem hVa : CardMvPolyCond_17 := by
  intro ι κ φ _ _ _ n s k hι _ _ hn hnk _ AevalEqSubmodSystem Q' J z ρ u g τ γ q hJA hQ hC hq real60 l
  have hk : 1 ≤ k := by omega
  have hq1Aux := hq.one_lt
  obtain ⟨hL, hη, hLogLeJ, realAux_53, hJ0Aux⟩ := logBound_85 hk hJA hq1Aux real60
  have hr : (0 : ℝ) < mvPolySupport n k := by
    unfold mvPolySupport; exact_mod_cast Nat.mul_pos (by positivity : 0 < 4 * (n + 1)) (pow_pos (by omega : 0 < k) 2)
  have hIQ := logLeAdd_12 (n := n) hk hL hJ0Aux.le hr hη
  obtain ⟨hz, -, hu⟩ := hC
  rcases l with l | (⟨⟩ | ⟨⟨j, f⟩, a⟩)
  · exact ⟨mulBoundAux_184 (a := logMvPoly n k q J) (b := zilberHeights n k τ l) hIQ,
      mulBoundAux_301 hk hJ0Aux.le (logBound_588 hL hJ0Aux.le hr (hz l).1)⟩
  · refine ⟨hIQ, mulBoundAux_301 hk hJ0Aux.le ?_⟩
    show intHt 1 ≤ (logMvPoly n k q J : ℝ) * Real.log q
    have : intHt 1 = 0 := by simp [intHt]
    rw [this]; positivity
  · obtain ⟨hU, -⟩ := hu j j.2
    obtain ⟨toNatAux_17, -, hpos, hLe_75⟩ := hU f
    fin_cases a
    · exact logBound_573 (U := eval z (u j f)) hk hq1Aux hpos hLe_75 hLogLeJ hJ0Aux.le
    · exact supportSupBound_5 (U := u j f) hk hq1Aux hι hL hJ0Aux.le hr hIQ realAux_53 hQ (fun l => (hz l).1) toNatAux_17 hpos
    · exact logBound_632 (U := eval z (u j f)) hk hq1Aux hpos hLe_75 hη hJ0Aux.le (logMvPoly n k q J)
    · exact logBound_558 (U := eval z (u j f)) hk hq1Aux hpos hJ0Aux.le hL hr hη
end Arithmetic.E.ConstStmt
end
end
/- P.M04260 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF APF.PPM.WCP MvPolynomial
private theorem finsupp6 {σ τ : Type} (g : σ → τ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain g a) = Finsupp.weight (fun v => w (g v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
  | single u k => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]
private theorem finsuppEq_19 {σ : Type} (c : ℕ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * w v) a = c * Finsupp.weight w a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, mul_add]
  | single u k => rw [Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, smul_eq_mul]; ring
private theorem finsupp9 {σ τ : Type} (f : σ → τ) (e : σ → ℕ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (FinsuppWt.up f e a) = Finsupp.weight (fun v => e v * w (f v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single u k => rw [FinsuppWt.finsupp26, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, smul_eq_mul]; ring
private theorem finsuppBound_3 {σ : Type} {w w' : σ → ℕ} (h : ∀ v, w v ≤ w' v) (a : σ →₀ ℕ) :
    Finsupp.weight w a ≤ Finsupp.weight w' a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add]; exact add_le_add ha hb
  | single u k => rw [Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, smul_eq_mul]; exact Nat.mul_le_mul_left _ (h u)
private theorem monomialMemRestrictSupport {σ K : Type} [CommRing K] {S : Set (σ →₀ ℕ)} {m : σ →₀ ℕ} (hm : m ∈ S) (c : K) :
    monomial m c ∈ restrictSupport K S :=
  (mem_restrictSupport_iff _).2 fun x hx => by
    rw [Finset.mem_coe] at hx
    rwa [Finset.mem_singleton.1 (support_monomial_subset hx)]
section grpOver
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n)
private abbrev depAux_78 : (ArithCarrier ι φ s →₀ ℕ) →+ ProjH (fun _ : ArithCarrier ι φ s => n) :=
  FinsuppWt.up (FinsuppWt.numEqOne (dep := fun _ : ArithCarrier ι φ s => n) fun _ => hn) fun _ => p ^ (n - 1)
private theorem depEq_4 (K : Type) [Field K] (l : ArithCarrier ι φ s) :
    grpOver p (fun _ : ArithCarrier ι φ s => n) K (X l) =
      X (FinsuppWt.numEqOne (dep := fun _ : ArithCarrier ι φ s => n) (fun _ => hn) l) ^ p ^ (n - 1) := by
  rw [grpOver, aeval_X]
  simp only [aevalId, WittVector.coeff_mk, dif_pos hn]
  rfl
private theorem monomialEq_28 (K : Type) [Field K] (b : ArithCarrier ι φ s →₀ ℕ) (c : K) :
    grpOver p (fun _ : ArithCarrier ι φ s => n) K (monomial b c) = monomial (depAux_78 p hn b) c :=
  FinsuppWt.monomial2 (depEq_4 p hn K) b c
private theorem castRingHomEqMonom (K : Type) [Field K] {α : Type} (S : Finset α) (m : α → ArithCarrier ι φ s →₀ ℕ) (c : α → ℤ) :
    grpOver p (fun _ : ArithCarrier ι φ s => n) K (map (Int.castRingHom K) (∑ a ∈ S, monomial (m a) (c a))) =
      ∑ a ∈ S, monomial (depAux_78 p hn (m a)) (Int.castRingHom K (c a)) := by
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_monomial, monomialEq_28]
private theorem renameInl (U : MvPolynomial ι ℤ) :
    rename (Sum.inl : ι → ArithCarrier ι φ s) U =
      ∑ a ∈ U.support, monomial (Finsupp.mapDomain (Sum.inl : ι → ArithCarrier ι φ s) a) (U.coeff a) := by
  conv_lhs => rw [U.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => rename_monomial _ _ _
private theorem depAux_93 (k : ℕ) (τ : ι → ℝ) (a : ι →₀ ℕ) :
    dep3 p n k τ (depAux_78 (s := s) (φ := φ) p hn (Finsupp.mapDomain Sum.inl a)) =
      p ^ (n - 1) * Finsupp.weight (zilberHeights n k τ) a := by
  rw [dep3, finsupp9, finsupp6, ← finsuppEq_19]
  refine congrArg (fun w => Finsupp.weight w a) (funext fun v => ?_)
  simp only [FinsuppWt.numEqOne, pow_zero, mul_one]
  rfl
end grpOver
section bGt
variable {ι φ : Type} [Fintype ι] [Fintype φ] {n s k : ℕ} (hn : 0 < n) (τ : ι → ℝ) {p : ℕ} [Fact p.Prime]
  {K : Type} [Field K]
private theorem PrimeSubmodCond.supportMonomEq_4 (hHL : PrimeSubmodCond) {N N' : ℕ} {F G : psIdl K (fun _ : ArithCarrier ι φ s => n)}
    (hF : F ∈ submodAux_141 p K n k τ N) (hG : G ∈ submodAux_141 p K n k τ N') :
    BinFm p K n k hn τ (N + N') (F * G) = BinFm p K n k hn τ N F * BinFm p K n k hn τ N' G :=
  (hHL ι φ n s k hn τ p K N N' F G).1 hF hG
private theorem PrimeSubmodCond.supportMonom_21 (hHL : PrimeSubmodCond) (N : ℕ) :
    BinFm (ι := ι) (φ := φ) (s := s) p K n k hn τ N 1 = X (tendstoAtTop n hn) ^ N :=
  (hHL ι φ n s k hn τ p K 0 N 0 0).2.1
private theorem PrimeSubmodCond.supportMonomEq_2 (hHL : PrimeSubmodCond) (N : ℕ) (F G : psIdl K (fun _ : ArithCarrier ι φ s => n)) :
    BinFm p K n k hn τ N (F + G) = BinFm p K n k hn τ N F + BinFm p K n k hn τ N G :=
  (hHL ι φ n s k hn τ p K N N F G).2.2.1
private theorem PrimeSubmodCond.supportMonomMemSubmodDep (hHL : PrimeSubmodCond) (N : ℕ) {F : psIdl K (fun _ : ArithCarrier ι φ s => n)} {d : ℝ}
    (hF : F ∈ smDep p _ K 1 d) : BinFm p K n k hn τ N F ∈ smDep p _ K 1 (d + N / (p : ℝ) ^ (n - 1)) :=
  (hHL ι φ n s k hn τ p K N N F F).2.2.2.2.2.1 d hF
include hn in
private theorem PrimeSubmodCond.submodDepIffSubmod (hHL : PrimeSubmodCond) (E : ℕ) (F : psIdl K (fun _ : ArithCarrier ι φ s => n)) :
    F ∈ smDep p _ K (inlInr_3 n k τ) E ↔ F ∈ submodAux_141 p K n k τ (p ^ (n - 1) * E) :=
  (hHL ι φ n s k hn τ p K 0 0 F F).2.2.2.2.2.2.2.1 E
private theorem monomialEq_3 (N : ℕ) (m : ProjH (fun _ : ArithCarrier ι φ s => n)) (c : K) :
    BinFm p K n k hn τ N (monomial m c) = monomial (m + Finsupp.single (tendstoAtTop n hn) (N - dep3 p n k τ m)) c := by
  classical
  by_cases hc : c = 0
  · simp [BinFm, hc]
  · rw [BinFm, support_monomial, if_neg hc, Finset.sum_singleton, coeff_monomial, if_pos rfl]
private theorem PrimeSubmodCond.sumEq_147 (hHL : PrimeSubmodCond) (N : ℕ) {α : Type} (S : Finset α) (F : α → psIdl K (fun _ : ArithCarrier ι φ s => n)) :
    BinFm p K n k hn τ N (∑ a ∈ S, F a) = ∑ a ∈ S, BinFm p K n k hn τ N (F a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [BinFm]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hHL.supportMonomEq_2 hn τ, ih]
private theorem PrimeSubmodCond.powEq_349 (hHL : PrimeSubmodCond) {B : psIdl K (fun _ : ArithCarrier ι φ s => n)} {E : ℕ}
    (hB : B ∈ smDep p _ K (inlInr_3 n k τ) E) (m : ℕ) :
    BinFm p K n k hn τ (p ^ (n - 1) * (m * E)) (B ^ m) = BinFm p K n k hn τ (p ^ (n - 1) * E) B ^ m := by
  induction m with
  | zero => rw [zero_mul, mul_zero, pow_zero, pow_zero, hHL.supportMonom_21 hn τ, pow_zero]
  | succ m ih =>
    have hMatrixBound_2 : B ^ m ∈ submodAux_141 p K n k τ (p ^ (n - 1) * (m * E)) := by
      have h := powDep hB m
      rw [← Nat.cast_mul] at h
      exact (hHL.submodDepIffSubmod hn τ _ _).1 h
    have hLogBd49 : B ∈ submodAux_141 p K n k τ (p ^ (n - 1) * E) := (hHL.submodDepIffSubmod hn τ _ _).1 hB
    rw [pow_succ, pow_succ, ← ih, ← hHL.supportMonomEq_4 hn τ hMatrixBound_2 hLogBd49]
    congr 1
    ring
end bGt
section hom
variable {ι φ : Type} [Fintype ι] [Fintype φ] {n s k : ℕ} (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
private theorem PrimeSubmodCond.castRingHomEq_14 (hHL : PrimeSubmodCond) (U : MvPolynomial ι ℤ) :
    BinFm p (ResGeo.PFC p) n k hn τ (p ^ (n - 1) * supportSup (zilberHeights n k τ) U)
        (grpOver p _ (ResGeo.PFC p) (map (Int.castRingHom _) (rename (Sum.inl : ι → ArithCarrier ι φ s) U))) =
      grpOver p _ (ResGeo.PFC p) (map (Int.castRingHom _) (hom (s := s) (φ := φ) (zilberHeights n k τ) (supportSup (zilberHeights n k τ) U) U)) := by
  rw [renameInl, hom, castRingHomEqMonom p hn, castRingHomEqMonom p hn, hHL.sumEq_147 hn τ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [monomialEq_3, depAux_93, map_add, FinsuppWt.finsupp26, ← mul_tsub]
  rfl
include hn in
private theorem powMembership_27 (U : MvPolynomial ι ℤ) :
    grpOver p _ (ResGeo.PFC p) (map (Int.castRingHom _) (rename (Sum.inl : ι → ArithCarrier ι φ s) U)) ∈
      submodAux_141 p (ResGeo.PFC p) n k τ (p ^ (n - 1) * supportSup (zilberHeights n k τ) U) := by
  rw [renameInl, castRingHomEqMonom p hn]
  refine Submodule.sum_mem _ fun a ha => monomialMemRestrictSupport ?_ _
  show dep3 p n k τ _ ≤ _
  rw [depAux_93]
  exact Nat.mul_le_mul_left _ (Finset.le_sup (f := fun a => Finsupp.weight (zilberHeights n k τ) a) ha)
include hn in
private theorem castRingHomRename {d : ℕ} (U : MvPolynomial ι ℤ) (hU : U.totalDegree ≤ d) :
    grpOver p _ (ResGeo.PFC p) (map (Int.castRingHom _) (rename (Sum.inl : ι → ArithCarrier ι φ s) U)) ∈
      smDep p (fun _ : ArithCarrier ι φ s => n) (ResGeo.PFC p) 1 d := by
  rw [renameInl, castRingHomEqMonom p hn]
  refine Submodule.sum_mem _ fun a ha => monomialMemRestrictSupport ?_ _
  show idlEqP p 1 _ ≤ (d : ℝ)
  rw [FinsuppWt.depFinsupp (fun _ => hn), finsupp6]
  have h1 : Finsupp.weight (fun _ : ι => (1 : ℕ)) a ≤ d := by
    rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
    exact (le_totalDegree ha).trans hU
  exact_mod_cast h1
end hom
private theorem addBound_255 {n k G c0 supportSup : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) (hG : G ≤ k) (hc0 : c0 = (n + 1) * k ^ 2)
    (hSupportSupLeMul : supportSup ≤ c0 * k) :
    G * supportSup + c0 * k + n * k ≤ arithmeticAux_29 n k ∧ G * k + 2 * G + n * k ≤ arithmeticAux_29 n k := by
  have hE : arithmeticAux_29 n k = 12 * (c0 * k ^ 3) := by rw [arithmeticAux_29, mvPolySupport, hc0]; ring
  have hk3 : k ≤ k ^ 3 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
  have hk2Aux : k ^ 2 ≤ c0 := by rw [hc0]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  have hkkImpl : k ≤ k ^ 2 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 2 := Nat.pow_le_pow_right hk (by norm_num)
  have e1 : G * supportSup ≤ c0 * k ^ 3 :=
    calc G * supportSup ≤ k * (c0 * k) := Nat.mul_le_mul hG hSupportSupLeMul
      _ = c0 * k ^ 2 := by ring
      _ ≤ c0 * k ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by norm_num))
  have e2 : c0 * k ≤ c0 * k ^ 3 := Nat.mul_le_mul_left _ hk3
  have e3A : k ^ 2 ≤ c0 * k ^ 3 :=
    calc k ^ 2 ≤ c0 := hk2Aux
      _ = c0 * 1 := (mul_one c0).symm
      _ ≤ c0 * k ^ 3 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hk)
  have e4 : n * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hnk
  have e5 : G * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hG
  constructor <;> omega
theorem transLeCeilLe : LangCond_2 := by
  intro hHL hPL hBC ι κ φ _ _ _ n s k hn hnk τ ρ u g p _ hτ j hj f hdegAux hg A hA
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = (n + 1) * k ^ 2 := ⟨_, rfl⟩
  have real51 : ∀ l, zilberHeights n k τ l ≤ c0 := fun l => by
    rw [zilberHeights, Nat.ceil_le, hc0, mvPolySupport]
    push_cast
    have h := mul_le_mul_of_nonneg_left (hτ l).2 (by positivity : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2)
    linarith
  have hSupportSupLeMul : supportSup (zilberHeights n k τ) (u j f) ≤ c0 * k := by
    unfold supportSup
    refine Finset.sup_le fun a ha => ?_
    have h1 : Finsupp.weight (fun _ : ι => (1 : ℕ)) a ≤ k := by
      rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
      exact (le_totalDegree ha).trans hdegAux
    calc Finsupp.weight (zilberHeights n k τ) a ≤ Finsupp.weight (fun _ => c0 * 1) a :=
          finsuppBound_3 (fun l => by rw [mul_one]; exact real51 l) a
      _ = c0 * Finsupp.weight (fun _ : ι => (1 : ℕ)) a := finsuppEq_19 c0 (fun _ => 1) a
      _ ≤ c0 * k := Nat.mul_le_mul_left _ h1
  obtain ⟨hNumEq, hCardEqBy_25⟩ := addBound_255 hk hnk hg hc0 hSupportSupLeMul
  have hGE : g j f * supportSup (zilberHeights n k τ) (u j f) ≤ arithmeticAux_29 n k := by omega
  have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨-, -, hdimLe, modularGroup⟩ := hPL ι φ n s k hn τ p (ResGeo.PFC p) A
  have hSubmodDepEqBy : A ∈ smDep p _ (ResGeo.PFC p) (fun l => (zilberHeights n k τ l : ℝ)) ((c0 : ℝ) * k) := by
    refine SuppWt.qMemDep2 (ω' := fun _ => (c0 : ℝ)) (fun l => by exact_mod_cast real51 l) le_rfl ?_
    refine depIffSupp.2 fun a ha => ?_
    rw [SuppWt.mul103]
    exact mul_le_mul_of_nonneg_left (depIffSupp.1 hA a ha) (Nat.cast_nonneg _)
  obtain ⟨hφA, hHdimLe⟩ := hdimLe k ((c0 : ℝ) * k) hA hSubmodDepEqBy
  have hφ : aevalEqInl_3 (s := s) (φ := φ) p (ResGeo.PFC p) n k τ (subfieldAux_33 p n u g j f * A) =
      grpOver p _ (ResGeo.PFC p) (map (Int.castRingHom _) (rename (Sum.inl : ι → ArithCarrier ι φ s) (u j f))) ^ g j f *
        aevalEqInl_3 (s := s) (φ := φ) p (ResGeo.PFC p) n k τ A := by
    rw [map_mul, show subfieldAux_33 p n u g j f = grpOver p _ _ (map (Int.castRingHom _) (u j f)) ^ g j f from rfl, map_pow, modularGroup]
  have hLogBd49 := powMembership_27 (φ := φ) (s := s) (k := k) hn τ p (u j f)
  have hWeightSingle := (hHL.submodDepIffSubmod hn τ _ _).2 hLogBd49
  refine ⟨?_, ?_⟩
  · rw [hφ]
    refine SuppWt.qMemDep2 (fun _ => le_rfl) ?_ (mulDep (powDep hWeightSingle (g j f)) hφA)
    have h := (Nat.cast_le (α := ℝ)).2 hNumEq
    push_cast at h
    linarith
  have hA2 : aevalEqInl_3 (s := s) (φ := φ) p (ResGeo.PFC p) n k τ A ∈
      smDep p _ (ResGeo.PFC p) (inlInr_3 n k τ) ((arithmeticAux_29 n k - g j f * supportSup (zilberHeights n k τ) (u j f) : ℕ) : ℝ) := by
    refine SuppWt.qMemDep2 (fun _ => le_rfl) ?_ hφA
    have h := (Nat.cast_le (α := ℝ)).2 hNumEq
    rw [Nat.cast_sub hGE]
    push_cast at h ⊢
    linarith
  have hMem_22 := (hHL.submodDepIffSubmod hn τ _ _).1 hA2
  have hPowMembership_2 : grpOver p _ (ResGeo.PFC p) (map (Int.castRingHom _) (rename (Sum.inl : ι → ArithCarrier ι φ s) (u j f))) ^ g j f ∈
      submodAux_141 p (ResGeo.PFC p) n k τ (p ^ (n - 1) * (g j f * supportSup (zilberHeights n k τ) (u j f))) := by
    have h := powDep hWeightSingle (g j f)
    rw [← Nat.cast_mul] at h
    exact (hHL.submodDepIffSubmod hn τ _ _).1 h
  have hsplit := hHL.supportMonomEq_4 hn τ hPowMembership_2 hMem_22
  rw [← mul_add, Nat.add_sub_cancel' hGE] at hsplit
  rw [hφ, show supportMonom_2 p (ResGeo.PFC p) n k hn τ (arithmeticAux_29 n k) = BinFm p (ResGeo.PFC p) n k hn τ (p ^ (n - 1) * arithmeticAux_29 n k) from rfl,
    hsplit, hHL.powEq_349 hn τ hWeightSingle, hHL.castRingHomEq_14 hn τ p]
  have hp0 : ((p : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hdivAux : ∀ m : ℕ, ((p ^ (n - 1) * m : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) = m := fun m => by
    rw [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hp0]
  have hH := hHL.supportMonomMemSubmodDep (k := k) hn τ (p ^ (n - 1) * (arithmeticAux_29 n k - g j f * supportSup (zilberHeights n k τ) (u j f))) hHdimLe
  rw [hdivAux] at hH
  have hHahnSeriesEq := hHL.supportMonomMemSubmodDep (k := k) hn τ (p ^ (n - 1) * supportSup (zilberHeights n k τ) (u j f))
    (castRingHomRename (φ := φ) (s := s) hn p (u j f) hdegAux)
  rw [hdivAux, hHL.castRingHomEq_14 hn τ p] at hHahnSeriesEq
  have hX1 : ∀ l : ArithCarrier ι φ s, grpOver p (fun _ : ArithCarrier ι φ s => n) (ResGeo.PFC p) (X l) ∈
      smDep p (fun _ : ArithCarrier ι φ s => n) (ResGeo.PFC p) 1 1 := fun l => by
    have h := grpDep (p := p) (dep := fun _ : ArithCarrier ι φ s => n) (fun _ => hn) (isHomogeneous_X (ResGeo.PFC p) l)
    rw [Nat.cast_one] at h
    exact SuppWt.qDep h
  obtain ⟨hbc1, hbc2⟩ := hBC ι κ φ n s k hn hk τ ρ u p (Sum.inr ((⟨j, hj⟩, f), 0))
  have hInrEq_3 : mvPolyAux_53 n k τ ρ u (Sum.inr ((⟨j, hj⟩, f), (0 : Fin 2))) =
      hom (s := s) (φ := φ) (zilberHeights n k τ) (supportSup (zilberHeights n k τ) (u j f)) (u j f) - X (inrA ⟨j, hj⟩ f 0) * X (inrA ⟨j, hj⟩ f 1) := rfl
  rw [hbc1, hInrEq_3] at hbc2
  simp only [map_sub, map_mul, map_X] at hbc2
  have hSubfieldEqGrpOver_2 : subfieldAux_30 (s := s) p n g j f = grpOver p _ (ResGeo.PFC p) (X (inrA (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) ^ g j f := by
    simp only [subfieldAux_30, inrAevalIff, dif_pos hj, map_X]
  rw [hSubfieldEqGrpOver_2]
  generalize grpOver p _ (ResGeo.PFC p) (map (Int.castRingHom _)
    (hom (s := s) (φ := φ) (zilberHeights n k τ) (supportSup (zilberHeights n k τ) (u j f)) (u j f))) = Y at hHahnSeriesEq hbc2 ⊢
  generalize BinFm p (ResGeo.PFC p) n k hn τ (p ^ (n - 1) * (arithmeticAux_29 n k - g j f * supportSup (zilberHeights n k τ) (u j f)))
    (aevalEqInl_3 (s := s) (φ := φ) p (ResGeo.PFC p) n k τ A) = H at hH ⊢
  have hv1 := hX1 (inrA ⟨j, hj⟩ f 0)
  have he1 := hX1 (inrA ⟨j, hj⟩ f 1)
  generalize grpOver p _ (ResGeo.PFC p) (X (inrA (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) = bv at hv1 hbc2 ⊢
  generalize grpOver p _ (ResGeo.PFC p) (X (inrA (φ := φ) (ι := ι) ⟨j, hj⟩ f 1)) = powInj at he1 hbc2 ⊢
  have hD0 : (0 : ℝ) ≤ k + supportSup (zilberHeights n k τ) (u j f) + 2 := by positivity
  have hYEqMul := SuppWt.qMemDep2 (fun _ => le_rfl) (by linarith) hHahnSeriesEq (γ' := k + supportSup (zilberHeights n k τ) (u j f) + 2)
  have hxD := SuppWt.qMemDep2 (fun _ => le_rfl)
    (by linarith [Nat.cast_nonneg (α := ℝ) (supportSup (zilberHeights n k τ) (u j f))]) (mulDep hv1 he1)
    (γ' := k + supportSup (zilberHeights n k τ) (u j f) + 2)
  have hQ : (∑ i ∈ Finset.range (g j f), Y ^ i * (bv * powInj) ^ (g j f - 1 - i)) ∈
      smDep p _ (ResGeo.PFC p) 1 (g j f * (k + supportSup (zilberHeights n k τ) (u j f) + 2)) := by
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' : i + (g j f - 1 - i) ≤ g j f := by have := Finset.mem_range.1 hi; omega
    refine SuppWt.qMemDep2 (fun _ => le_rfl) ?_ (mulDep (powDep hYEqMul i) (powDep hxD _))
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi') hD0
  have hgeom := geom_sum₂_mul Y (bv * powInj) (g j f)
  have heq : Y ^ g j f * H = bv ^ g j f * (powInj ^ g j f * H) +
      (Y - bv * powInj) * ((∑ i ∈ Finset.range (g j f), Y ^ i * (bv * powInj) ^ (g j f - 1 - i)) * H) := by
    linear_combination (-H) * hgeom
  have hcs : ((arithmeticAux_29 n k - g j f * supportSup (zilberHeights n k τ) (u j f) : ℕ) : ℝ) =
      arithmeticAux_29 n k - (g j f : ℝ) * supportSup (zilberHeights n k τ) (u j f) := by rw [Nat.cast_sub hGE, Nat.cast_mul]
  have h2 := (Nat.cast_le (α := ℝ)).2 hCardEqBy_25
  push_cast at h2
  have hgk : (0 : ℝ) ≤ (g j f : ℝ) * k := by positivity
  have hgEImpl : (0 : ℝ) ≤ (g j f : ℝ) * supportSup (zilberHeights n k τ) (u j f) := by positivity
  rw [heq]
  refine add_mem (Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_)
    (Submodule.mul_mem_mul (Submodule.mem_sup_right hbc2) ?_)
  · refine SuppWt.qMemDep2 (fun _ => le_rfl) ?_ (mulDep (powDep he1 _) hH)
    rw [hcs]
    linarith [Nat.cast_nonneg (α := ℝ) (g j f)]
  · refine SuppWt.qMemDep2 (fun _ => le_rfl) ?_ (mulDep hQ hH)
    rw [hcs]
    linarith
end Arithmetic.E.ConstStmt
end
end
/- P.M34546 -/
section
noncomputable section
namespace Arithmetic.E.ConstStmt
section surjectiveEqCoeff
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
theorem wittVectorEqZero_2 (x : WittVector p R) :
    ∀ {i j : ℕ}, j < i → ((⇑(WittVector.verschiebung (p := p) (R := R)))^[i] x).coeff j = 0
  | 0, j, h => absurd h (Nat.not_lt_zero j)
  | i + 1, 0, _ => by
      rw [Function.iterate_succ_apply']
      exact WittVector.verschiebung_coeff_zero _
  | i + 1, j + 1, h => by
      rw [Function.iterate_succ_apply', WittVector.verschiebung_coeff_succ]
      exact wittVectorEqZero_2 x (by omega)
theorem wittVectorEq_69 [CharP R p] (x : WittVector p R) :
    ∀ m : ℕ, ∃ y : WittVector p R,
      WittVector.verschiebung x ^ m = (⇑(WittVector.verschiebung (p := p) (R := R)))^[m] y
  | 0 => ⟨1, by simp⟩
  | m + 1 => by
      obtain ⟨y, hy⟩ := wittVectorEq_69 x m
      refine ⟨WittVector.frobenius y * (⇑(WittVector.frobenius (p := p) (R := R)))^[m] x, ?_⟩
      have h := WittVector.iterate_verschiebung_mul y x m 1
      simp only [Function.iterate_one] at h
      rw [pow_succ, hy, h]
theorem wittVectorEqZero_3 [CharP R p] (n : ℕ) (x : WittVector p R) :
    WittVector.truncate n (WittVector.verschiebung x ^ n) = 0 := by
  obtain ⟨y, hy⟩ := wittVectorEq_69 x n
  refine TruncatedWittVector.ext fun i => ?_
  rw [hy, WittVector.coeff_truncate, wittVectorEqZero_2 y i.2]
  simp
theorem wittVectorEq_37 [CharP R p] (n : ℕ) {a b : ℤ} (h : a ≡ b [ZMOD (p : ℤ) ^ n]) :
    WittVector.truncate n (a : WittVector p R) = WittVector.truncate n (b : WittVector p R) := by
  obtain ⟨d, hd⟩ := Int.modEq_iff_dvd.mp h
  have hp : WittVector.truncate n ((p : WittVector p R) ^ n) = 0 := by
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_p_pow_eq_zero p R (Nat.ne_of_lt i.2)]
    simp
  have hb : (b : WittVector p R) = a + (p : WittVector p R) ^ n * d := by
    have : b = a + (p : ℤ) ^ n * d := by linarith
    rw [this]
    push_cast
    ring
  rw [hb, map_add, map_mul, hp, zero_mul, add_zero]
end surjectiveEqCoeff
section binomial
variable {A : Type*} [CommRing A]
theorem rangeEqOne {m : A} {n : ℕ} (hm : m ^ n = 0) (k : ℕ) :
    (1 + m) ^ k * ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((k + i - 1).choose i : ℤ) : ℤ) : A) * m ^ i = 1 := by
  obtain _ | n := n
  · have h10Aux : (1 : A) = 0 := by simpa using hm
    haveI := subsingleton_of_zero_eq_one h10Aux.symm
    exact Subsingleton.elim _ _
  let a : ℕ → ℕ → A := fun k i => (((-1 : ℤ) ^ i * ((k + i - 1).choose i : ℤ) : ℤ) : A)
  have ha0 : ∀ k, a k 0 = 1 := fun k => by simp [a]
  have hAddEq_117 : ∀ k i, a (k + 1) (i + 1) + a (k + 1) i = a k (i + 1) := by
    intro k i
    simp only [a]
    rw [show k + 1 + (i + 1) - 1 = (k + i) + 1 by omega, show k + 1 + i - 1 = k + i by omega,
      show k + (i + 1) - 1 = k + i by omega, Nat.choose_succ_succ]
    push_cast
    ring
  have hz : ∀ i, a 0 (i + 1) = 0 := by
    intro i
    simp only [a]
    rw [show 0 + (i + 1) - 1 = i by omega, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self i)]
    simp
  have hsplit : ∀ k, ∑ i ∈ Finset.range (n + 1), a k i * m ^ i =
      ∑ i ∈ Finset.range n, a k (i + 1) * m ^ (i + 1) + 1 := by
    intro k
    rw [Finset.sum_range_succ', ha0, pow_zero, mul_one]
  have hstepA : ∀ k, (1 + m) * ∑ i ∈ Finset.range (n + 1), a (k + 1) i * m ^ i =
      ∑ i ∈ Finset.range (n + 1), a k i * m ^ i := by
    intro k
    have hshift : m * ∑ i ∈ Finset.range (n + 1), a (k + 1) i * m ^ i =
        ∑ i ∈ Finset.range n, a (k + 1) i * m ^ (i + 1) := by
      rw [Finset.mul_sum, Finset.sum_range_succ]
      have hlast : m * (a (k + 1) n * m ^ n) = 0 := by rw [mul_left_comm, ← pow_succ', hm, mul_zero]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [add_mul, one_mul, hshift, hsplit, hsplit, add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hAddEq_117 k i]
    ring
  change (1 + m) ^ k * ∑ i ∈ Finset.range (n + 1), a k i * m ^ i = 1
  induction k with
  | zero =>
    rw [hsplit, pow_zero, one_mul]
    simp [hz]
  | succ k ih =>
    rw [pow_succ, mul_assoc, hstepA, ih]
end binomial
end Arithmetic.E.ConstStmt
end
end
/- P.M81818 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF MvPolynomial
section Height
theorem valNonneg15 (a : ℤ) : 0 ≤ intHt a := Real.log_nonneg (le_max_left _ _)
theorem valueEqZero_125 {a : ℤ} (h : |(a : ℝ)| ≤ 1) : intHt a = 0 := by
  unfold intHt
  rw [max_eq_left h, Real.log_one]
theorem unfoldCastNegEq (a : ℤ) : intHt (-a) = intHt a := by
  unfold intHt
  rw [Int.cast_neg, abs_neg]
theorem addLeLog_12 (a b : ℤ) : intHt (a + b) ≤ intHt a + intHt b + Real.log 2 := by
  unfold intHt
  have ha : (1 : ℝ) ≤ max 1 |(a : ℝ)| := le_max_left _ _
  have hb : (1 : ℝ) ≤ max 1 |(b : ℝ)| := le_max_left _ _
  have ha' : |(a : ℝ)| ≤ max 1 |(a : ℝ)| := le_max_right _ _
  have hb' : |(b : ℝ)| ≤ max 1 |(b : ℝ)| := le_max_right _ _
  have key : max 1 |((a + b : ℤ) : ℝ)| ≤ max 1 |(a : ℝ)| * max 1 |(b : ℝ)| * 2 := by
    rw [Int.cast_add]
    refine max_le (by nlinarith) ?_
    calc |(a : ℝ) + b| ≤ |(a : ℝ)| + |(b : ℝ)| := abs_add_le _ _
      _ ≤ _ := by nlinarith
  have hpa : (0 : ℝ) < max 1 |(a : ℝ)| := lt_of_lt_of_le one_pos ha
  have hpb : (0 : ℝ) < max 1 |(b : ℝ)| := lt_of_lt_of_le one_pos hb
  calc Real.log (max 1 |((a + b : ℤ) : ℝ)|) ≤ Real.log (max 1 |(a : ℝ)| * max 1 |(b : ℝ)| * 2) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) key
    _ = _ := by
        rw [Real.log_mul (mul_pos hpa hpb).ne' (by norm_num), Real.log_mul hpa.ne' hpb.ne']
theorem subLeLog_7 (a b : ℤ) : intHt (a - b) ≤ intHt a + intHt b + Real.log 2 := by
  rw [sub_eq_add_neg, ← unfoldCastNegEq b]
  exact addLeLog_12 a (-b)
theorem mvPolyEqZero_45 {σ : Type} (i j : σ) (m : σ →₀ ℕ) : intHt ((X i * X j : MvPolynomial σ ℤ).coeff m) = 0 := by
  classical
  apply valueEqZero_125
  rw [coeff_mul_X', coeff_X']
  split_ifs <;> simp
theorem mvPolyEqZero_59 {σ : Type} (m : σ →₀ ℕ) : intHt ((1 : MvPolynomial σ ℤ).coeff m) = 0 := by
  classical
  apply valueEqZero_125
  rw [coeff_one]
  split_ifs <;> simp
theorem coeffBound_12 {σ : Type} (F : MvPolynomial σ ℤ) (i j : σ) (m : σ →₀ ℕ) :
    intHt ((F - X i * X j).coeff m) ≤ intHt (F.coeff m) + Real.log 2 := by
  rw [coeff_sub]
  have h := subLeLog_7 (F.coeff m) ((X i * X j : MvPolynomial σ ℤ).coeff m)
  rw [mvPolyEqZero_45] at h
  linarith
theorem mvPolyLeLog_5 {σ : Type} (a b c d : σ) (m : σ →₀ ℕ) :
    intHt ((X a * X b + X c * X d - 1 : MvPolynomial σ ℤ).coeff m) ≤ 2 * Real.log 2 := by
  rw [coeff_sub, MvPolynomial.coeff_add]
  have h1 := subLeLog_7 ((X a * X b : MvPolynomial σ ℤ).coeff m + (X c * X d : MvPolynomial σ ℤ).coeff m)
    ((1 : MvPolynomial σ ℤ).coeff m)
  have h2 := addLeLog_12 ((X a * X b : MvPolynomial σ ℤ).coeff m) ((X c * X d : MvPolynomial σ ℤ).coeff m)
  rw [mvPolyEqZero_45, mvPolyEqZero_45] at h2
  rw [mvPolyEqZero_59] at h1
  linarith
theorem mvPolyBound_6 {σ : Type} (i j : σ) : (X i * X j : MvPolynomial σ ℤ).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])
end Height
section Hom
variable {ι φ : Type} {s : ℕ}
theorem supportRename_3 (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) :
    hom (φ := φ) (s := s) w E U = ∑ a ∈ U.support,
      rename Sum.inl (monomial a (U.coeff a)) * X (evalIff5 : ArithCarrier ι φ s) ^ (E - Finsupp.weight w a) := by
  unfold hom
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul, mul_one]
theorem aEqB_109 (w : ι → ℕ) (E : ℕ) {a b : ι →₀ ℕ}
    (h : Finsupp.mapDomain Sum.inl a + Finsupp.single (evalIff5 : ArithCarrier ι φ s) (E - Finsupp.weight w a) =
      Finsupp.mapDomain Sum.inl b + Finsupp.single (evalIff5 : ArithCarrier ι φ s) (E - Finsupp.weight w b)) : a = b := by
  ext i
  have := congrArg (fun m => m (Sum.inl i)) h
  simpa [Finsupp.mapDomain_apply, Sum.inl_injective, evalIff5, Finsupp.single_apply] using this
theorem coeffUnfold (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) (m : ArithCarrier ι φ s →₀ ℕ) :
    (hom (φ := φ) (s := s) w E U).coeff m = 0 ∨ ∃ a, (hom (φ := φ) (s := s) w E U).coeff m = U.coeff a := by
  classical
  unfold hom
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases hm : ∃ a ∈ U.support,
      Finsupp.mapDomain Sum.inl a + Finsupp.single (evalIff5 : ArithCarrier ι φ s) (E - Finsupp.weight w a) = m
  · obtain ⟨a, ha, rfl⟩ := hm
    refine Or.inr ⟨a, ?_⟩
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      rw [if_neg]
      intro h
      exact hba (aEqB_109 w E h)
    · intro h
      exact absurd ha h
  · refine Or.inl (Finset.sum_eq_zero fun a ha => ?_)
    rw [if_neg]
    intro h
    exact hm ⟨a, ha, h⟩
theorem coeffCoeffUnfold {Q : ℕ} {J : ℝ} (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) (hJA : 0 ≤ J)
    (hU : ∀ a, (Q : ℝ) * intHt (U.coeff a) ≤ J) (m : ArithCarrier ι φ s →₀ ℕ) :
    (Q : ℝ) * intHt ((hom (φ := φ) (s := s) w E U).coeff m) ≤ J := by
  rcases coeffUnfold w E U m with h | ⟨a, h⟩
  · rw [h, valueEqZero_125 (by simp), mul_zero]
    exact hJA
  · rw [h]
    exact hU a
theorem totalDegreeSupportRename {d : ℕ} (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) (hU : U.totalDegree ≤ d) :
    (hom (φ := φ) (s := s) w E U).totalDegree ≤ d + E := by
  rw [supportRename_3]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
  · refine (totalDegree_rename_le _ _).trans ?_
    rw [totalDegree_monomial _ (mem_support_iff.mp ha)]
    exact (le_totalDegree ha).trans hU
  · rw [totalDegree_X_pow]
    exact Nat.sub_le _ _
theorem finsuppLeSum_2 {B : ℕ} (w : ι → ℕ) (hw : ∀ i, w i ≤ B) (a : ι →₀ ℕ) :
    Finsupp.weight w a ≤ B * a.sum (fun _ e => e) := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul (hw i) le_rfl
theorem finsuppLeSupportSup (w : ι → ℕ) (U : MvPolynomial ι ℤ) {a : ι →₀ ℕ} (ha : a ∈ U.support) :
    Finsupp.weight w a ≤ supportSup w U :=
  Finset.le_sup (f := fun a => Finsupp.weight w a) ha
theorem supportSupLeMul {B d : ℕ} (w : ι → ℕ) (hw : ∀ i, w i ≤ B) (U : MvPolynomial ι ℤ) (hU : U.totalDegree ≤ d) :
    supportSup w U ≤ B * d := by
  unfold supportSup
  refine Finset.sup_le fun a ha => (finsuppLeSum_2 w hw a).trans ?_
  exact Nat.mul_le_mul le_rfl ((le_totalDegree ha).trans hU)
theorem aevalEq_135 {R : Type} [CommRing R] (x : ι → R) (T : R) (w : ι → ℕ) (a : ι →₀ ℕ) (c : ℤ) :
    aeval (fun i => x i * T ^ w i) (monomial a c) = aeval x (monomial a c) * T ^ Finsupp.weight w a := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, smul_eq_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  have hs : ∑ i ∈ a.support, w i * a i = ∑ i ∈ a.support, a i * w i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hs]
  ring
theorem aevalEq_98 {R : Type} [CommRing R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) (x : ArithCarrier ι φ s → R)
    (y : ι → R) (hx : ∀ i, x (Sum.inl i) = y i * x evalIff5 ^ w i) (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) :
    aeval x (hom (φ := φ) (s := s) w E U) = x evalIff5 ^ E * aeval y U := by
  have hxl : x ∘ Sum.inl = fun i => y i * x evalIff5 ^ w i := funext hx
  conv_rhs => rw [U.as_sum]
  rw [supportRename_3, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, hxl, aevalEq_135, mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (hE a ha), mul_comm]
end Hom
theorem aevalEqEval_11 {ι : Type} (z : ι → ℤ) (U : MvPolynomial ι ℤ) :
    aeval (fun i => (z i : ℚ)) U = ((eval z U : ℤ) : ℚ) := by
  induction U using MvPolynomial.induction_on
  · simp
  · simp [*]
  · simp [*]
section NumHt
theorem powLeRightLeTransLe {ι : Type} (n k : ℕ) (τ : ι → ℝ) (hτ : ∀ l, τ l ≤ 1 / 4) (l : ι) :
    zilberHeights n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold zilberHeights
  rw [Nat.ceil_le]
  unfold mvPolySupport
  push_cast
  have h := hτ l
  have h0 : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith
theorem powBoundAux_1380 {n k : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) : k + (n + 1) * k ^ 2 * k ≤ trEqMul k := by
  unfold trEqMul
  have h1 : k ≤ k ^ 8 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h4 : k ^ 4 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h3 : (n + 1) * k ^ 2 * k ≤ 2 * k ^ 4 := by
    calc (n + 1) * k ^ 2 * k ≤ (2 * k) * k ^ 2 * k := by gcongr; omega
      _ = 2 * k ^ 4 := by ring
  linarith
theorem unfoldOneLePowLe {k : ℕ} (hk : 1 ≤ k) : 2 ≤ trEqMul k := by
  unfold trEqMul
  have : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
  linarith
end NumHt
section Values
theorem powEqZero_68 (q a b E : ℕ) (hq : (q : ℚ) ≠ 0) (valuationEqOne_12 : ℤ) :
    (((1 : ℤ) : ℚ) / (q : ℚ) ^ a) ^ E * (valuationEqOne_12 : ℚ) -
      (valuationEqOne_12 : ℚ) / (q : ℚ) ^ b * ((((q : ℤ) ^ b : ℤ) : ℚ) / (q : ℚ) ^ (a * E)) = 0 := by
  have hb : (q : ℚ) ^ b ≠ 0 := pow_ne_zero _ hq
  rw [Int.cast_one, Int.cast_pow, Int.cast_natCast, div_mul_div_comm, mul_comm (valuationEqOne_12 : ℚ) ((q : ℚ) ^ b),
    mul_div_mul_left _ _ hb, div_pow, one_pow, ← pow_mul]
  ring
theorem powEqZero_43 (q a b : ℕ) (hq : (q : ℚ) ≠ 0) (valuationEqOne_12 : ℤ) (hu : valuationEqOne_12 ≠ 0) :
    ((((q : ℤ) ^ a * (q : ℤ) ^ (b + 1)) % valuationEqOne_12 : ℤ) : ℚ) / (q : ℚ) ^ (b + 1) * (((1 : ℤ) : ℚ) / (q : ℚ) ^ a) +
      (((((q : ℤ) ^ a * (q : ℤ) ^ (b + 1)) - ((q : ℤ) ^ a * (q : ℤ) ^ (b + 1)) % valuationEqOne_12) / valuationEqOne_12 : ℤ) : ℚ) /
        (q : ℚ) ^ (a + 1) * ((valuationEqOne_12 : ℚ) / (q : ℚ) ^ b) - 1 = 0 := by
  generalize hA : (q : ℤ) ^ a * (q : ℤ) ^ (b + 1) = A
  have hALeAdd : (A : ℚ) = (q : ℚ) ^ a * (q : ℚ) ^ (b + 1) := by
    rw [← hA]
    push_cast
    ring
  rw [Int.emod_def, sub_sub_cancel, Int.mul_ediv_cancel_left _ hu]
  generalize A / valuationEqOne_12 = B
  push_cast
  rw [hALeAdd]
  field_simp
  try ring
end Values
section Main
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]
theorem mvPolyAux_797 {n s k AevalEqSubmodSystem Q' : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ}
    (hk : 1 ≤ k) (hnk : n ≤ k) (realAux_73 : (Q' : ℝ) ≤ J) (hQ : Q' ≤ AevalEqSubmodSystem)
    (hC : ConstTuple.EvalPairwise s k AevalEqSubmodSystem J z ρ u g τ γ) (i : ArithCarrier_3 κ φ s) :
    CharZeroH (trEqMul k) Q' (mvPolySupport_2 k * J) (mvPolyAux_53 n k τ ρ u i) := by
  have hAevalGtElim : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have hJ0Aux : 0 ≤ J := hAevalGtElim.trans realAux_73
  have diffExp : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hLogNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hMulEqBy_106 : 3 * J ≤ (mvPolySupport_2 k : ℝ) * J := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    unfold mvPolySupport_2
    push_cast
    nlinarith
  have hLogEqMulLeMulOfNonnegLeft : (Q' : ℝ) * Real.log 2 ≤ J := (mul_le_mul_of_nonneg_left diffExp hAevalGtElim).trans (by linarith)
  have real51 : ∀ l, zilberHeights n k τ l ≤ (n + 1) * k ^ 2 := powLeRightLeTransLe n k τ (fun l => (hC.1 l).2)
  have hdegAux := powBoundAux_1380 hk hnk
  have h2 := unfoldOneLePowLe hk
  have hcoefA : ∀ P : MvPolynomial ι ℤ, CharZeroH k AevalEqSubmodSystem J P → ∀ a, (Q' : ℝ) * intHt (P.coeff a) ≤ J := fun P hP a =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (valNonneg15 _)).trans (hP.2 a)
  have hhom : ∀ P : MvPolynomial ι ℤ, CharZeroH k AevalEqSubmodSystem J P →
      (hom (φ := φ) (s := s) (zilberHeights n k τ) (supportSup (zilberHeights n k τ) P) P).totalDegree ≤ trEqMul k ∧
      ∀ m, (Q' : ℝ) * intHt ((hom (φ := φ) (s := s) (zilberHeights n k τ) (supportSup (zilberHeights n k τ) P) P).coeff m) ≤ J :=
    fun P hP => ⟨(totalDegreeSupportRename _ _ _ hP.1).trans ((Nat.add_le_add_left (supportSupLeMul _ real51 _ hP.1) k).trans hdegAux),
      coeffCoeffUnfold _ _ _ hJ0Aux (hcoefA P hP)⟩
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · obtain ⟨hd, hc⟩ := hhom _ (hC.2.1 i).1
    exact ⟨hd, fun m => (hc m).trans (by linarith)⟩
  · obtain ⟨hd, hc⟩ := hhom _ ((hC.2.2 j j.isLt).1 f).1
    fin_cases a
    · show CharZeroH (trEqMul k) Q' (mvPolySupport_2 k * J)
        (hom (zilberHeights n k τ) (supportSup (zilberHeights n k τ) (u j f)) (u j f) - X (inrA j f 0) * X (inrA j f 1))
      refine ⟨(totalDegree_sub _ _).trans (max_le hd ((mvPolyBound_6 _ _).trans h2)), fun m => ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (coeffBound_12
        (hom (φ := φ) (s := s) (zilberHeights n k τ) (supportSup (zilberHeights n k τ) (u j f)) (u j f)) (inrA j f 0) (inrA j f 1) m) hAevalGtElim
      have h4 := hc m
      nlinarith
    · show CharZeroH (trEqMul k) Q' (mvPolySupport_2 k * J) (X (inrA j f 2) * X evalIff5 + X (inrA j f 3) * X (inrA j f 0) - 1)
      refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
        (max_le ((mvPolyBound_6 _ _).trans h2) ((mvPolyBound_6 _ _).trans h2))) ?_), fun m => ?_⟩
      · rw [totalDegree_one]
        exact Nat.zero_le _
      · have h1 := mul_le_mul_of_nonneg_left (mvPolyLeLog_5
          (inrA j f 2 : ArithCarrier ι φ s) evalIff5 (inrA j f 3) (inrA j f 0) m) hAevalGtElim
        nlinarith
theorem aevalEqZero_179 {n s k AevalEqSubmodSystem : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (q : ℕ) (hq : q.Prime)
    (hC : ConstTuple.EvalPairwise s k AevalEqSubmodSystem J z ρ u g τ γ) (i : ArithCarrier_3 κ φ s) :
    aeval (fun l => (y' n k q J z u l : ℚ) / (q : ℚ) ^ e' n k q J τ z u l) (mvPolyAux_53 n k τ ρ u i) = 0 := by
  have hq0Aux : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  set x : ArithCarrier ι φ s → ℚ := fun l => (y' n k q J z u l : ℚ) / (q : ℚ) ^ e' n k q J τ z u l
  have hx : ∀ i, x (Sum.inl i) = (z i : ℚ) * x evalIff5 ^ zilberHeights n k τ i := by
    intro i
    show (z i : ℚ) / (q : ℚ) ^ (logMvPoly n k q J * zilberHeights n k τ i) =
      (z i : ℚ) * (((1 : ℤ) : ℚ) / (q : ℚ) ^ logMvPoly n k q J) ^ zilberHeights n k τ i
    rw [pow_mul, Int.cast_one, div_pow, one_pow, mul_one_div]
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · show aeval x (hom (zilberHeights n k τ) (supportSup (zilberHeights n k τ) (ρ i)) (ρ i)) = 0
    rw [aevalEq_98 _ _ _ x (fun i => (z i : ℚ)) hx (fun a ha => finsuppLeSupportSup _ _ ha), aevalEqEval_11,
      (hC.2.1 i).2, Int.cast_zero, mul_zero]
  · have hu := ((hC.2.2 j j.isLt).1 f).2.2.1
    fin_cases a
    · show aeval x (hom (zilberHeights n k τ) (supportSup (zilberHeights n k τ) (u j f)) (u j f) - X (inrA j f 0) * X (inrA j f 1)) = 0
      rw [map_sub, map_mul, aeval_X, aeval_X,
        aevalEq_98 _ _ _ x (fun i => (z i : ℚ)) hx (fun a ha => finsuppLeSupportSup _ _ ha), aevalEqEval_11]
      exact powEqZero_68 q (logMvPoly n k q J) (ijA q z u j f) (supportSup (zilberHeights n k τ) (u j f)) hq0Aux _
    · show aeval x (X (inrA j f 2) * X evalIff5 + X (inrA j f 3) * X (inrA j f 0) - 1) = 0
      rw [map_sub, map_add, map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X, map_one]
      exact powEqZero_43 q (logMvPoly n k q J) (ijA q z u j f) hq0Aux _ hu.ne'
theorem evalDifPos {n k q : ℕ} {J : ℝ} {s : ℕ} (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) {j : ℕ} (hj : j < s)
    (f : φ) : y' (s := s) n k q J z u (inrAevalIff s j f) = eval z (u j f) := by
  rw [inrAevalIff, dif_pos hj]
  rfl
end Main
theorem leMulOfPosLeftLeSucc : CardMvPolyCond_16 := by
  intro ι κ φ _ _ _ n s k _ _ _ hn hnk _ AevalEqSubmodSystem Q' J z ρ u g τ γ q hJA hQc hC hq _
  have hk : 1 ≤ k := by omega
  have hN : Q' ≤ (10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 := by
    have h1 : Q' + 1 ≤ 10 ^ 4 * k ^ 8 * (Q' + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    exact (Nat.le_succ _).trans (h1.trans (Nat.le_self_pow two_ne_zero _))
  have realAux_73 : (Q' : ℝ) ≤ J := le_trans (by exact_mod_cast hN) hJA
  exact ⟨fun i => ⟨mvPolyAux_797 hk hnk realAux_73 (by omega) hC i, aevalEqZero_179 q hq hC i⟩,
    fun j hj f => evalDifPos z u hj f⟩
end Arithmetic.E.ConstStmt
end
end
/- P.M06461 -/
section
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF APF.PPM.WCP MvPolynomial
theorem nullBound {ι κ φ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ)
    (r : Pt p κ (psIdl K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → psIdl K fun _ : ι => n)
    {j m : ℕ} (hjm : j ≤ m) : null p K n k r τ γ U j ≤ null p K n k r τ γ U m := by
  induction hjm with
  | refl => exact le_rfl
  | step _ ih =>
    exact ih.trans (le_sup_left : _ ≤ null p K n k r τ γ U _ ⊔ _)
theorem idealDistinct {α : Type} (q p n : ℕ) (hp : p.Prime) (hpq : ¬ (p : ℤ) ∣ q) (y : α → ℤ) (e : α → ℕ) :
    ∃ y' : α → ℤ, ZMODH q ((p : ℤ) ^ n) y e y' := by
  have hpq' : ¬ p ∣ q := fun h => hpq (by exact_mod_cast h)
  have hc : IsCoprime (p : ℤ) q := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpq')
  choose a b hab using fun l => (hc.symm.pow : IsCoprime ((q : ℤ) ^ e l) ((p : ℤ) ^ n))
  refine ⟨fun l => a l * y l, fun l => Int.modEq_iff_dvd.2 ⟨y l * b l, ?_⟩⟩
  linear_combination (-(y l)) * hab l
theorem hzeroZMODHkill : ArithCond_329 := by
  intro hKc hzeroZMOD ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs AevalEqSubmodSystem J z ρ u g τ γ q hJA hH p _ hpq hkill
  obtain ⟨z', hz'⟩ := idealDistinct q p n (Fact.out) hpq (y' n k q J z u) (e' n k q J τ z u)
  have key : ∀ j ≤ s, ∀ F ∈ null p (ResGeo.PFC p) n k
      (fun i => aeval (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ i)) τ γ
      (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) j,
      ev (ResGeo.PFC p) (fun _ : ι => n) (wittVec2 p (ResGeo.PFC p) z) F = 0 := by
    intro j
    induction j with
    | zero =>
      intro _ F hF
      rw [(Submodule.mem_bot _).1 hF, map_zero]
    | succ j ih =>
      intro hj F hF
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
      rw [map_add, ih (by omega) a ha, zero_add]
      obtain ⟨hle, mvPolyAux_1019⟩ :=
        hKc ι κ φ n s k hn hι hκ hφ hnk hs AevalEqSubmodSystem J z ρ u g τ γ hJA hH p j (by omega) b hb
      exact hzeroZMOD ι φ n s k hn J z u τ q p hpq (arithmeticAux_15 n k γ j) b hle z' hz'
        (hkill z' hz' _ (nullBound p _ n (trEqMul k) _ _ _ _ (by omega : j + 1 ≤ s) mvPolyAux_1019))
  exact key s le_rfl
end Arithmetic.E.ConstStmt
end
end
/- P.M85533 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF APF.PPM.WCP MvPolynomial
section specIdentity
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
private theorem qMemDep {Q : psIdl K dep} {γ γ' : ℝ} (h : Q ∈ smDep p dep K 1 γ) (hγ : γ ≤ γ') :
    Q ∈ smDep p dep K 1 γ' :=
  depIffSupp.2 fun a ha => (depIffSupp.1 h a ha).trans hγ
private theorem depMembership_8 : (1 : psIdl K dep) ∈ smDep p dep K 1 0 := by
  simpa using powDep (p := p) (ω := 1) (γ := 0) (Q := (0 : psIdl K dep)) (zero_mem _) 0
private theorem depEqPow_2 {S T C V : psIdl K dep} (hS : S ∈ smDep p dep K 1 1) (hT : T ∈ smDep p dep K 1 1)
    (hC : C ∈ smDep p dep K 1 1) (hV : V ∈ smDep p dep K 1 1) :
    ∀ a G : ℕ, ∃ α β : psIdl K dep, α ∈ smDep p dep K 1 (2 * ((a : ℝ) + G)) ∧ β ∈ smDep p dep K 1 (2 * ((a : ℝ) + G)) ∧
      (S * T + C * V) ^ (a + G) = T ^ a * α + V ^ G * β := by
  have hST : S * T ∈ smDep p dep K 1 2 := qMemDep (mulDep hS hT) (by norm_num)
  have hCV : C * V ∈ smDep p dep K 1 2 := qMemDep (mulDep hC hV) (by norm_num)
  have hx : S * T + C * V ∈ smDep p dep K 1 2 := Submodule.add_mem _ hST hCV
  intro a
  induction a with
  | zero =>
    intro G
    refine ⟨(S * T + C * V) ^ G, 0, qMemDep (powDep hx G) (by push_cast; linarith), zero_mem _, by simp⟩
  | succ a iha =>
    intro G
    induction G with
    | zero =>
      refine ⟨0, (S * T + C * V) ^ (a + 1), zero_mem _,
        qMemDep (powDep hx (a + 1)) (by push_cast; linarith), by simp⟩
    | succ G hQuot =>
      obtain ⟨α₁, β₁, hα₁, hβ₁, e₁⟩ := iha (G + 1)
      obtain ⟨α₂, β₂, hα₂, hOneBd49, e₂⟩ := hQuot
      refine ⟨S * α₁ + C * V * α₂, S * T * β₁ + C * β₂, ?_, ?_, ?_⟩
      · refine Submodule.add_mem _ (qMemDep (mulDep hS hα₁) ?_) (qMemDep (mulDep hCV hα₂) ?_) <;>
          push_cast <;> linarith
      · refine Submodule.add_mem _ (qMemDep (mulDep hST hβ₁) ?_) (qMemDep (mulDep hC hOneBd49) ?_) <;>
          push_cast <;> linarith
      · have h₁ : a + (G + 1) = a + G + 1 := by omega
        have h₂ : a + 1 + G = a + G + 1 := by omega
        have h₃ : a + 1 + (G + 1) = a + G + 1 + 1 := by omega
        rw [h₁] at e₁
        rw [h₂] at e₂
        rw [h₃]
        linear_combination (S * T) * e₁ + (C * V) * e₂
private theorem submodDepEqAdd {B : psIdl K dep} (hB : B ∈ smDep p dep K 1 2) (N : ℕ) :
    ∃ γ : psIdl K dep, γ ∈ smDep p dep K 1 (2 * (N : ℝ)) ∧ (1 + B) ^ N = 1 + B * γ := by
  have h1B : 1 + B ∈ smDep p dep K 1 2 :=
    Submodule.add_mem _ (qMemDep depMembership_8 (by norm_num)) hB
  induction N with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ N ih =>
    obtain ⟨γ, hγ, e⟩ := ih
    refine ⟨γ + (1 + B) ^ N, Submodule.add_mem _ (qMemDep hγ (by push_cast; linarith))
      (qMemDep (powDep h1B N) (by push_cast; linarith)), ?_⟩
    linear_combination e
private theorem submodDepEqPow {S T C V B : psIdl K dep} (hS : S ∈ smDep p dep K 1 1) (hT : T ∈ smDep p dep K 1 1)
    (hC : C ∈ smDep p dep K 1 1) (hV : V ∈ smDep p dep K 1 1) (hB : B = S * T + C * V - 1) (a G : ℕ) :
    ∃ α β γ : psIdl K dep, α ∈ smDep p dep K 1 (2 * ((a : ℝ) + G)) ∧ β ∈ smDep p dep K 1 (2 * ((a : ℝ) + G)) ∧
      γ ∈ smDep p dep K 1 (2 * ((a : ℝ) + G)) ∧ 1 = T ^ a * α + V ^ G * β + B * γ := by
  have hx : S * T + C * V ∈ smDep p dep K 1 2 :=
    Submodule.add_mem _ (qMemDep (mulDep hS hT) (by norm_num)) (qMemDep (mulDep hC hV) (by norm_num))
  have hB' : B ∈ smDep p dep K 1 2 := by
    rw [hB]
    exact Submodule.sub_mem _ hx (qMemDep depMembership_8 (by norm_num))
  obtain ⟨α, β, hα, hβ, e₁⟩ := depEqPow_2 hS hT hC hV a G
  obtain ⟨γ, hγ, e₂⟩ := submodDepEqAdd hB' (a + G)
  refine ⟨α, β, -γ, hα, hβ, Submodule.neg_mem _ (qMemDep hγ (by push_cast; linarith)), ?_⟩
  have e₃ : S * T + C * V = 1 + B := by rw [hB]; ring
  rw [e₃] at e₁
  linear_combination e₁ - e₂
private theorem depMemSubmodDep_20 (v : inrE dep) (k : ℕ) (hk : (k : ℝ) * natBd p v ≤ 1) :
    (X v ^ k : psIdl K dep) ∈ smDep p dep K 1 1 := by
  classical
  refine depIffSupp.2 fun a ha => ?_
  rw [X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  unfold idlEqP
  rw [Finsupp.weight_single, nsmul_eq_mul]
  simpa using hk
end specIdentity
section place
variable {ι φ : Type} {s n : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
private theorem aevalEqEqElimInr_7 (hn : 0 < n) (l : ArithCarrier ι φ s) :
    (aevalId p (fun _ : ArithCarrier ι φ s => n) K l).coeff 0 = X (⟨(l, 0), hn⟩ : inrE fun _ : ArithCarrier ι φ s => n) := by
  simp only [aevalId, WittVector.coeff_mk]
  exact dif_pos hn
private theorem elimInrMemSubmodDep (hn : 0 < n) (l : ArithCarrier ι φ s) :
    (X (⟨(l, 0), hn⟩ : inrE fun _ : ArithCarrier ι φ s => n) ^ p ^ (n - 1) : psIdl K fun _ : ArithCarrier ι φ s => n) ∈
      smDep p (fun _ : ArithCarrier ι φ s => n) K 1 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine depMemSubmodDep_20 _ _ (le_of_eq ?_)
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show ((p ^ (m + 1 - 1) : ℕ) : ℝ) * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1)) = 1
  rw [Nat.add_sub_cancel, zero_add, pow_one, pow_succ]
  push_cast
  field_simp
end place
theorem haveICharP_3 : MvPolyPrimeCond_4 := by
  intro ι κ φ _ _ _ n s k hn τ ρ u p _ j f a G
  haveI : CharP (ResGeo.PFC p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (ResGeo.PFC p)).injective p
  haveI : CharP (psIdl (ResGeo.PFC p) fun _ : ArithCarrier ι φ s => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ (ResGeo.PFC p)) p
  haveI : ExpChar (psIdl (ResGeo.PFC p) fun _ : ArithCarrier ι φ s => n) p := ExpChar.prime (Fact.out : p.Prime)
  let x : ArithCarrier ι φ s → psIdl (ResGeo.PFC p) fun _ : ArithCarrier ι φ s => n :=
    fun l => X (⟨(l, 0), hn⟩ : inrE fun _ : ArithCarrier ι φ s => n)
  have hEq34 : grpOver p _ (ResGeo.PFC p) (X (inrA j f 0)) = x (inrA j f 0) ^ p ^ (n - 1) := by
    rw [grpOver, aeval_X, aevalEqEqElimInr_7 p (ResGeo.PFC p) hn]
    rfl
  have hInrInlEqAevalIff : inrInl_9 p (ResGeo.PFC p) n hn = x evalIff5 ^ p ^ (n - 1) := rfl
  have hInrEq_3 : mvPolyAux_53 (s := s) n k τ ρ u (Sum.inr ((j, f), 1)) =
      X (inrA j f 2) * X evalIff5 + X (inrA j f 3) * X (inrA j f 0) - 1 := rfl
  have hcoeff : (subfieldAux_16 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0 =
      x (inrA j f 2) * x evalIff5 + x (inrA j f 3) * x (inrA j f 0) - 1 := by
    have e : (subfieldAux_16 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0 =
        WittVector.constantCoeff (aeval (aevalId p (fun _ : ArithCarrier ι φ s => n) (ResGeo.PFC p))
          (X (inrA j f 2) * X evalIff5 + X (inrA j f 3) * X (inrA j f 0) - 1 : MvPolynomial (ArithCarrier ι φ s) ℤ)) := by
      rw [subfieldAux_16, hInrEq_3]
      rfl
    rw [e]
    simp only [map_sub, map_add, map_mul, map_one, aeval_X]
    have hc : ∀ l, WittVector.constantCoeff (aevalId p (fun _ : ArithCarrier ι φ s => n) (ResGeo.PFC p) l) = x l :=
      fun l => aevalEqEqElimInr_7 p (ResGeo.PFC p) hn l
    rw [hc, hc, hc, hc]
  have hB : ((subfieldAux_16 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) =
      x (inrA j f 2) ^ p ^ (n - 1) * inrInl_9 p (ResGeo.PFC p) n hn +
        x (inrA j f 3) ^ p ^ (n - 1) * grpOver p _ (ResGeo.PFC p) (X (inrA j f 0)) - 1 := by
    rw [hcoeff, hEq34, hInrInlEqAevalIff, sub_pow_char_pow, add_pow_char_pow, mul_pow, mul_pow, one_pow]
  have hx : ∀ l, x l ^ p ^ (n - 1) ∈ smDep p (fun _ : ArithCarrier ι φ s => n) (ResGeo.PFC p) 1 1 :=
    fun l => elimInrMemSubmodDep p (ResGeo.PFC p) hn l
  have hT : inrInl_9 p (ResGeo.PFC p) n hn ∈ smDep p (fun _ : ArithCarrier ι φ s => n) (ResGeo.PFC p) 1 1 := hx evalIff5
  have hV : grpOver p _ (ResGeo.PFC p) (X (inrA j f 0)) ∈ smDep p (fun _ : ArithCarrier ι φ s => n) (ResGeo.PFC p) 1 1 := by
    rw [hEq34]
    exact hx _
  exact submodDepEqPow (hx _) hT (hx _) hV hB a G
end Arithmetic.E.ConstStmt
end
end
/- P.M84299 -/
section
namespace Arithmetic.E.ConstStmt
end Arithmetic.E.ConstStmt
end
/- P.M72098 -/
section
noncomputable section
namespace APF.ElimPull
open SMS Function Set
universe u v
variable {R : Type} [CommRing R] {M : SMS.{u} R} {X : Type v} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
variable {c : M.RealZMODCond} {A B C : Submodule R (X → M.W)}
end APF.ElimPull
end
end
/- P.M30835 -/
section
noncomputable section
namespace Arithmetic.E.ConstantFamily
namespace LeMinDivDivTheory
def oneLeOneLeOneLe2 (b k : ℕ) : ℕ := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
def oneLeMulOfOneLeOfOneLe_5 (b n k : ℕ) : ℕ := 4 * n * (5 + (b + 2) * oneLeOneLeOneLe2 b k + 2 * b)
def oneLeOneLeOneLe3 (b n k : ℕ) : ℕ := (3 ^ (25 + b) * oneLeOneLeOneLe2 b k ^ (b + 2)) ^ (8 * n ^ 2)
def prodGe1 (b n k : ℕ) : ℕ := 7 * n * oneLeOneLeOneLe3 b n k * b * oneLeOneLeOneLe2 b k ^ 3 * oneLeMulOfOneLeOfOneLe_5 b n k ^ 2
theorem comparisonConstantEqMatrix (b n k : ℕ) :
    comparisonConstant b n k = 100 * b * n * oneLeOneLeOneLe2 b k ^ 3 * oneLeMulOfOneLeOfOneLe_5 b n k * prodGe1 b n k ^ (2 * b) + 100 := rfl
theorem powEq_897 (b k : ℕ) : (oneLeOneLeOneLe2 b k : ℝ) =
    100 * ((b:ℝ) + 1) * ((k:ℝ) * ((10 ^ 4 * (b:ℝ) ^ 2 * (2 * (b:ℝ)) ^ b) * k + 1)) := by
  unfold oneLeOneLeOneLe2; push_cast; ring
theorem addEq_660 (b n k : ℕ) : (oneLeMulOfOneLeOfOneLe_5 b n k : ℝ) = 4 * n * (5 + ((b:ℝ) + 2) * (oneLeOneLeOneLe2 b k : ℝ) + 2 * b) := by
  unfold oneLeMulOfOneLeOfOneLe_5; push_cast; ring
theorem powEq_845 (b n k : ℕ) : (oneLeOneLeOneLe3 b n k : ℝ) = ((3:ℝ) ^ (25 + b) * (oneLeOneLeOneLe2 b k : ℝ) ^ (b + 2)) ^ (8 * n ^ 2) := by
  unfold oneLeOneLeOneLe3; push_cast; ring
theorem powEq_1099 (b n k : ℕ) : (prodGe1 b n k : ℝ) =
    7 * n * (oneLeOneLeOneLe3 b n k : ℝ) * b * (oneLeOneLeOneLe2 b k : ℝ) ^ 3 * (oneLeMulOfOneLeOfOneLe_5 b n k : ℝ) ^ 2 := by
  unfold prodGe1; push_cast; ring
theorem comparisonConstantEqPow (b n k : ℕ) : (comparisonConstant b n k : ℝ) =
    100 * b * n * (oneLeOneLeOneLe2 b k : ℝ) ^ 3 * (oneLeMulOfOneLeOfOneLe_5 b n k : ℝ) * (prodGe1 b n k : ℝ) ^ (2 * b) + 100 := by
  rw [comparisonConstantEqMatrix]; push_cast; ring
theorem powEq_546 (E e Y P Q : ℝ) (b : ℕ) :
    E ^ 2 * Y ^ (2 * b) * (e ^ 2 * (P ^ b * Q ^ b * Q ^ b)) = (E * e) ^ 2 * (Y ^ 2 * P * Q ^ 2) ^ b := by
  ring
theorem powEq_1165 (Y P Q R : ℝ) (b : ℕ) : (Y * (P * Q * R)) ^ b = Y ^ b * (P ^ b * Q ^ b * R ^ b) := by
  simp only [mul_pow]
theorem oneLeMinMax (hC : MaxMinMaxCond) {b k : ℕ} (hb : 1 ≤ b) (hk : 1 ≤ k) : 1 ≤ (oneLeOneLeOneLe2 b k : ℝ) * minMax_2 b k := by
  have finiteIndexAux_16 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hValueEqZero_15 : (1:ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hc0, hc1⟩ := hC.1 b hb
  have hE := powEq_897 b k
  have hE0 : 0 < (oneLeOneLeOneLe2 b k : ℝ) := by rw [hE]; positivity
  generalize hExpSymNonneg : (10 ^ 4 * (b:ℝ) ^ 2 * (2 * (b:ℝ)) ^ b) = C at hc1 hE
  have hC0Aux : 0 ≤ C := hc0.trans hc1
  have hk0Aux : (0:ℝ) ≤ k := by linarith
  have hK1 : 1 ≤ (k:ℝ) * (C * k + 1) := by nlinarith [mul_nonneg (mul_nonneg hC0Aux hk0Aux) hk0Aux]
  have h1 : 100 * ((b:ℝ) + 1) ≤ oneLeOneLeOneLe2 b k := by rw [hE]; exact le_mul_of_one_le_right (by positivity) hK1
  have h2 : (k:ℝ) * (maxAux_15 b * k + 1) ≤ oneLeOneLeOneLe2 b k := by
    rw [hE]
    calc (k:ℝ) * (maxAux_15 b * k + 1) ≤ k * (C * k + 1) := by gcongr
      _ ≤ 100 * ((b:ℝ) + 1) * (k * (C * k + 1)) := le_mul_of_one_le_left (by linarith) (by linarith)
  have hpos : 0 < (k:ℝ) * (maxAux_15 b * k + 1) :=
    mul_pos (by linarith) (by nlinarith [mul_nonneg hc0 hk0Aux])
  have heq : minMax_2 b k = min 1 (min (1 / (100 * ((b:ℝ) + 1))) ((1 / (k:ℝ)) / (maxAux_15 b * k + 1))) := rfl
  have hminAux : 1 / (oneLeOneLeOneLe2 b k : ℝ) ≤ minMax_2 b k := by
    rw [heq]
    refine le_min ?_ (le_min ?_ ?_)
    · rw [div_le_iff₀ hE0]; linarith
    · exact one_div_le_one_div_of_le (by positivity) h1
    · rw [div_div]; exact one_div_le_one_div_of_le hpos h2
  rw [div_le_iff₀ hE0] at hminAux; linarith
theorem maxSqrtBound {b n : ℕ} {e E : ℝ} (hb : 1 ≤ b) (hn : 1 ≤ n) (he0 : 0 < e) (he1 : e ≤ 1)
    (hOneLeMul_5 : 1 ≤ E * e) :
    20 ≤ maxSqrt b n e ∧ maxSqrt b n e ≤ 4 * n * (5 + ((b:ℝ) + 2) * E + 2 * b) ∧
      Real.exp (maxSqrt b n e ^ 2 / 2) ≤ ((3:ℝ) ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2) := by
  have finiteIndexAux_16 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hDivLeIffEq_4 : 1 / e ≤ E := by rw [div_le_iff₀ he0]; linarith
  have hie : 1 ≤ 1 / e := by rw [le_div_iff₀ he0]; linarith
  have diffExp : Real.log (1 / e) ≤ E := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1 / e); linarith
  have hLogNonneg : 0 ≤ Real.log (1 / e) := Real.log_nonneg hie
  have hLogEq_5 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3); linarith
  have hLogEqLogNonneg_84 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hA : maxSqrt b n e = 4 * n * max 5 (Real.sqrt (((b:ℝ) + 2) * Real.log (1 / e) + b * Real.log 3)) := rfl
  have hExpEqIdeal : Real.exp (25 + (((b:ℝ) + 2) * Real.log (1 / e) + b * Real.log 3)) ≤
      (3:ℝ) ^ (25 + b) * E ^ (b + 2) := by
    have h1 : Real.exp 25 ≤ (3:ℝ) ^ 25 := by
      have : Real.exp 25 = Real.exp 1 ^ 25 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 25
    have h2 : Real.exp (((b:ℝ) + 2) * Real.log (1 / e)) = (1 / e) ^ (b + 2) := by
      rw [show ((b:ℝ) + 2) = ((b + 2 : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul,
        Real.exp_log (by positivity)]
    have h3 : Real.exp ((b:ℝ) * Real.log 3) = (3:ℝ) ^ b := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [Real.exp_add, Real.exp_add, h2, h3, pow_add (3:ℝ) 25 b]
    calc Real.exp 25 * ((1 / e) ^ (b + 2) * 3 ^ b) ≤ 3 ^ 25 * (E ^ (b + 2) * 3 ^ b) := by gcongr
      _ = 3 ^ 25 * 3 ^ b * E ^ (b + 2) := by ring
  generalize hAddLeL : ((b:ℝ) + 2) * Real.log (1 / e) + b * Real.log 3 = L at hA hExpEqIdeal
  have hL0Aux : 0 ≤ L := by
    rw [← hAddLeL]; exact add_nonneg (mul_nonneg (by positivity) hLogNonneg) (mul_nonneg (by positivity) hLogEqLogNonneg_84)
  have logDiscr_23 : L ≤ ((b:ℝ) + 2) * E + 2 * b := by
    have h1 := mul_le_mul_of_nonneg_left diffExp (by positivity : (0:ℝ) ≤ (b:ℝ) + 2)
    have h2 := mul_le_mul_of_nonneg_left hLogEq_5 (by positivity : (0:ℝ) ≤ (b:ℝ))
    rw [← hAddLeL]; linarith
  have hsq : Real.sqrt L ≤ 1 + L := by
    calc Real.sqrt L ≤ Real.sqrt ((1 + L) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 + L := Real.sqrt_sq (by linarith)
  have hDvdEq : (5:ℝ) ≤ max 5 (Real.sqrt L) := le_max_left _ _
  have hm : max 5 (Real.sqrt L) ≤ 5 + L := max_le (by linarith) (by linarith)
  have hm2Aux : (max 5 (Real.sqrt L)) ^ 2 ≤ 25 + L := by
    rcases le_total 5 (Real.sqrt L) with h | h
    · rw [max_eq_right h, Real.sq_sqrt hL0Aux]; linarith
    · rw [max_eq_left h]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hA]; nlinarith
  · rw [hA]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have hA2 : maxSqrt b n e ^ 2 / 2 ≤ ((8 * n ^ 2 : ℕ) : ℝ) * (25 + L) := by
      rw [hA]; push_cast
      have : (4 * (n:ℝ) * max 5 (Real.sqrt L)) ^ 2 / 2 = 8 * (n:ℝ) ^ 2 * (max 5 (Real.sqrt L)) ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hm2Aux (by positivity)
    calc Real.exp (maxSqrt b n e ^ 2 / 2) ≤ Real.exp (((8 * n ^ 2 : ℕ) : ℝ) * (25 + L)) := Real.exp_le_exp.mpr hA2
      _ = Real.exp (25 + L) ^ (8 * n ^ 2) := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hExpEqIdeal _
theorem oneLePow_12 {b n : ℕ} {e E Ab H : ℝ} (hb : 1 ≤ b) (hn : 1 ≤ n) (he0 : 0 < e) (hOneLeMul_5 : 1 ≤ E * e)
    (hMaxSqrtBound : 20 ≤ maxSqrt b n e) (hMaxSqrtLeAb : maxSqrt b n e ≤ Ab) (hHZ : 1 ≤ H * Real.exp (-(maxSqrt b n e) ^ 2 / 2)) :
    1 ≤ (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ b * maxMaxSqrt b n e := by
  have finiteIndexAux_16 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [maxMaxSqrt, expMaxSqrt, maxSqrtExp]
  generalize hFactorialBound : maxSqrt b n e = A at hMaxSqrtBound hMaxSqrtLeAb hHZ ⊢
  generalize hCenterEqTop : Real.exp (-A ^ 2 / 2) = Z at hHZ ⊢
  have hA0Aux : 0 < A := by linarith
  have hπ : 0 < Real.pi := Real.pi_pos
  have hb0Aux : (b:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hn0Aux : (n:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have key : 7 * n * H * b * E ^ 3 * Ab ^ 2 * (Z / (2 * Real.pi * n) * (e * (e / A)) * (e / A / b))
      = 7 / (2 * Real.pi) * (H * Z) * (E * e) ^ 3 * (Ab / A) ^ 2 := by
    field_simp
    try ring
  calc (1:ℝ) ≤ (7 / (2 * Real.pi) * (H * Z) * (E * e) ^ 3 * (Ab / A) ^ 2) ^ b := by
        apply one_le_pow₀
        refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le ?_ hHZ) (one_le_pow₀ hOneLeMul_5)) (one_le_pow₀ ?_)
        · rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_lt_d2]
        · rw [le_div_iff₀ hA0Aux]; linarith
    _ = (7 * n * H * b * E ^ 3 * Ab ^ 2 * (Z / (2 * Real.pi * n) * (e * (e / A)) * (e / A / b))) ^ b := by
        rw [key]
    _ = _ := powEq_1165 _ _ _ _ b
theorem powBoundAux_1019 {b n : ℕ} {e E Ab H : ℝ} (hb : 1 ≤ b) (hn : 1 ≤ n) (he0 : 0 < e) (hOneLeMul_5 : 1 ≤ E * e)
    (hE : 1 ≤ E) (hH : 1 ≤ H)
    (hMaxSqrtBound : 20 ≤ maxSqrt b n e) (hMaxSqrtLeAb : maxSqrt b n e ≤ Ab) (hHZ : 1 ≤ H * Real.exp (-(maxSqrt b n e) ^ 2 / 2)) :
    (b * n : ℝ) / (e ^ 2 * (expMaxSqrt b n e * (e * maxSqrtExp b n e) ^ b)) ≤
      b * n * E ^ 2 * (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ (2 * b) := by
  have finiteIndexAux_16 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [expMaxSqrt, maxSqrtExp]
  generalize hFactorialBound : maxSqrt b n e = A at hMaxSqrtBound hMaxSqrtLeAb hHZ ⊢
  generalize hCenterEqTop : Real.exp (-A ^ 2 / 2) = Z at hHZ ⊢
  have hZ0 : 0 < Z := by rw [← hCenterEqTop]; exact Real.exp_pos _
  have hA0Aux : 0 < A := by linarith
  have hOneLeMulOfOneLeOfOneLe_6 : 1 ≤ Ab := by linarith
  have hπ : 0 < Real.pi := Real.pi_pos
  have hb0Aux : (b:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hn0Aux : (n:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hD : 0 < e ^ 2 * ((Z / (2 * Real.pi * n)) ^ b * (e * (e / A)) ^ b * (e * (e / A)) ^ b) := by
    have : (0:ℝ) < n := by linarith
    positivity
  have key : E ^ 2 * (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ (2 * b) *
      (e ^ 2 * ((Z / (2 * Real.pi * n)) ^ b * (e * (e / A)) ^ b * (e * (e / A)) ^ b))
      = (E * e) ^ 2 * ((7 * n * H * b * E ^ 3 * Ab ^ 2) ^ 2 * (Z / (2 * Real.pi * n)) * (e * (e / A)) ^ 2) ^ b :=
    powEq_546 _ _ _ _ _ b
  have key2Impl : (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ 2 * (Z / (2 * Real.pi * n)) * (e * (e / A)) ^ 2
      = 7 / (2 * Real.pi) * (H * Z) * (E * e) ^ 4 * (Ab / A) ^ 2 * (7 * n * H * b ^ 2 * E ^ 2 * Ab ^ 2) := by
    field_simp
    try ring
  have h1 : 1 ≤ E ^ 2 * (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ (2 * b) *
      (e ^ 2 * ((Z / (2 * Real.pi * n)) ^ b * (e * (e / A)) ^ b * (e * (e / A)) ^ b)) := by
    rw [key, key2Impl]
    refine one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeMul_5) (one_le_pow₀ ?_)
    refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le ?_ hHZ) (one_le_pow₀ hOneLeMul_5)) (one_le_pow₀ ?_)) ?_
    · rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_lt_d2]
    · rw [le_div_iff₀ hA0Aux]; linarith
    · refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hnR) hH)
        (one_le_pow₀ finiteIndexAux_16)) (one_le_pow₀ hE)) (one_le_pow₀ hOneLeMulOfOneLeOfOneLe_6)
  rw [div_le_iff₀ hD]
  have hbnImpl : (0:ℝ) ≤ b * n := by positivity
  have := mul_le_mul_of_nonneg_left h1 hbnImpl
  linarith
end LeMinDivDivTheory
set_option maxHeartbeats 1000000 in
open LeMinDivDivTheory in
theorem oneLeMulOfOneLeOfOneLe_4 : ArithConstantFamilyCond_12 := by
  intro hC b n k hb hn hk
  have finiteIndexAux_16 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨he0, he1, -, -⟩ := hC.2 b k hk
  have hOneLeMul_5 := oneLeMinMax hC hb hk
  generalize natural39 : (oneLeOneLeOneLe2 b k : ℝ) = E at hOneLeMul_5
  have hE0 : (0:ℝ) ≤ E := by rw [← natural39]; positivity
  have hE : 1 ≤ E := by nlinarith [mul_nonneg hE0 (sub_nonneg.2 he1)]
  obtain ⟨hMaxSqrtBound, hMaxSqrtLeAb, hMvPolyNeMulNeZero_2⟩ := maxSqrtBound hb hn he0 he1 hOneLeMul_5
  have hCompAux_11 := addEq_660 b n k
  have hHc := powEq_845 b n k
  have hLocGt := powEq_1099 b n k
  have hF := comparisonConstantEqPow b n k
  rw [natural39] at hCompAux_11 hHc hLocGt hF
  rw [← hCompAux_11] at hMaxSqrtLeAb
  rw [← hHc] at hMvPolyNeMulNeZero_2
  generalize (oneLeMulOfOneLeOfOneLe_5 b n k : ℝ) = Ab at hMaxSqrtLeAb hCompAux_11 hLocGt hF
  generalize (oneLeOneLeOneLe3 b n k : ℝ) = H at hMvPolyNeMulNeZero_2 hHc hLocGt
  generalize (prodGe1 b n k : ℝ) = Y at hLocGt hF
  generalize (comparisonConstant b n k : ℝ) = F at hF ⊢
  generalize he : minMax_2 b k = e at *
  have hA0Aux : 0 < maxSqrt b n e := by linarith
  have hOneLeMulOfOneLeOfOneLe_6 : 1 ≤ Ab := by linarith
  have hX1 : 1 ≤ Real.exp (maxSqrt b n e ^ 2 / 2) := Real.one_le_exp (by positivity)
  have hH : 1 ≤ H := hX1.trans hMvPolyNeMulNeZero_2
  have hHZ : 1 ≤ H * Real.exp (-(maxSqrt b n e) ^ 2 / 2) := by
    have h0 : Real.exp (maxSqrt b n e ^ 2 / 2) * Real.exp (-(maxSqrt b n e) ^ 2 / 2) = 1 := by
      rw [← Real.exp_add, show maxSqrt b n e ^ 2 / 2 + -(maxSqrt b n e) ^ 2 / 2 = 0 by ring, Real.exp_zero]
    rw [← h0]; exact mul_le_mul_of_nonneg_right hMvPolyNeMulNeZero_2 (Real.exp_pos _).le
  have hvAux := oneLePow_12 hb hn he0 hOneLeMul_5 hMaxSqrtBound hMaxSqrtLeAb hHZ
  have hx := powBoundAux_1019 hb hn he0 hOneLeMul_5 hE hH hMaxSqrtBound hMaxSqrtLeAb hHZ
  rw [← hLocGt] at hvAux hx
  have hY : 1 ≤ Y := by
    rw [hLocGt]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hnR) hH) finiteIndexAux_16)
      (one_le_pow₀ hE)) (one_le_pow₀ hOneLeMulOfOneLeOfOneLe_6)
  have hYbEqLam : 1 ≤ Y ^ b := one_le_pow₀ hY
  have hSubringBound_6 : 1 ≤ Y ^ (2 * b) := one_le_pow₀ hY
  have hbnImpl : 1 ≤ (b:ℝ) * n := one_le_mul_of_one_le_of_one_le finiteIndexAux_16 hnR
  have hE2Aux : 1 ≤ E ^ 2 := one_le_pow₀ hE
  have hMap_3 : 1 ≤ E ^ 3 := one_le_pow₀ hE
  set M := (b:ℝ) * n * E ^ 3 * Ab * Y ^ (2 * b) with hM
  have hF' : F = 100 * M + 100 := by rw [hF, hM]; ring
  have hM0Aux : Ab ≤ M := by
    have : M = Ab * ((b * n) * E ^ 3 * Y ^ (2 * b)) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by linarith)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hbnImpl hMap_3) hSubringBound_6)
  have hM1 : Ab * E ≤ M := by
    have : M = Ab * E * ((b * n) * E ^ 2 * Y ^ (2 * b)) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hbnImpl hE2Aux) hSubringBound_6)
  have hM2 : Y ^ b ≤ M := by
    have : M = Y ^ b * ((b * n) * E ^ 3 * Ab * Y ^ b) := by rw [hM, two_mul, pow_add]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hbnImpl hMap_3) hOneLeMulOfOneLeOfOneLe_6) hYbEqLam)
  have hM3 : Ab * E ^ 3 ≤ M := by
    have : M = Ab * E ^ 3 * ((b * n) * Y ^ (2 * b)) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hbnImpl hSubringBound_6)
  have varsX_2 : (b:ℝ) * n * E ^ 2 * Y ^ (2 * b) ≤ M := by
    have : M = (b:ℝ) * n * E ^ 2 * Y ^ (2 * b) * (E * Ab) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hE hOneLeMulOfOneLeOfOneLe_6)
  have hMaxSqrtEqLeDivIff : 1 ≤ Ab / maxSqrt b n e := by rw [le_div_iff₀ hA0Aux]; linarith
  have onePoint_30 : e / maxSqrt b n e ≤ 1 := by rw [div_le_iff₀ hA0Aux]; linarith
  have real32 : 0 ≤ e / maxSqrt b n e := by positivity
  have hMaxSqrtEqMulLeOfLeOneLeft : e * (e / maxSqrt b n e) ≤ 1 := (mul_le_of_le_one_left real32 he1).trans onePoint_30
  have hMaxSqrtEq_2 : 0 ≤ e * (e / maxSqrt b n e) := by positivity
  refine ⟨by linarith, ?_, by linarith, ?_, ?_⟩
  · calc (1:ℝ) ≤ (Ab / maxSqrt b n e) * (E * e) := one_le_mul_of_one_le_of_one_le hMaxSqrtEqLeDivIff hOneLeMul_5
      _ = Ab * E * (e / maxSqrt b n e) := by ring
      _ ≤ F * (e / maxSqrt b n e) := mul_le_mul_of_nonneg_right (by linarith) real32
  · have hv0Aux : 0 ≤ maxMaxSqrt b n e := by nlinarith
    calc (1:ℝ) ≤ Y ^ b * maxMaxSqrt b n e :=   hvAux
      _ = (2 * Y ^ b) * (maxMaxSqrt b n e /    2) := by ring
      _ ≤ F * (maxMaxSqrt b n e / 2) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · apply max_le
    · have hs : maxMaxSqrt_2 b n e = max 3 (8 / (e * (e * (e / maxSqrt b n e)))) := rfl
      rw [hs]
      apply max_le (by linarith)
      rw [div_le_iff₀ (by positivity)]
      have h8Aux := one_le_mul_of_one_le_of_one_le hMaxSqrtEqLeDivIff (one_le_pow₀ (n := 3) hOneLeMul_5)
      calc (8:ℝ) ≤ 8 * ((Ab / maxSqrt b n e) * (E * e) ^ 3) := by linarith
        _ = 8 * Ab * E ^ 3 * (e * (e * (e / maxSqrt b n e))) := by ring
        _ ≤ F * (e * (e * (e / maxSqrt b n e))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · have hs : maxMaxSqrt_3 b n e = max 2 (|maxSqrt_2 b n e + e * (e / maxSqrt b n e)| + 2) := rfl
      have hr : maxSqrt_2 b n e = max (5 * maxSqrtExp b n e)
          (Real.sqrt ((b * n : ℝ) / (e ^ 2 * (expMaxSqrt b n e * (e * maxSqrtExp b n e) ^ b)))) := rfl
      have hMaxEq_18 : (0:ℝ) ≤ b * n * E ^ 2 * Y ^ (2 * b) := by positivity
      have hsq : Real.sqrt ((b * n : ℝ) / (e ^ 2 * (expMaxSqrt b n e * (e * maxSqrtExp b n e) ^ b))) ≤
          1 + b * n * E ^ 2 * Y ^ (2 * b) := by
        calc _ ≤ Real.sqrt ((1 + b * n * E ^ 2 * Y ^ (2 * b)) ^ 2) := Real.sqrt_le_sqrt (hx.trans (by nlinarith [hMaxEq_18]))
          _ = _ := Real.sqrt_sq (by linarith)
      have hnuImpl : maxSqrtExp b n e ≤ 1 := by unfold maxSqrtExp; exact onePoint_30
      have kAux : 0 ≤ maxSqrt_2 b n e := by rw [hr]; exact le_max_of_le_right (Real.sqrt_nonneg _)
      have hρ : maxSqrt_2 b n e ≤ 6 + b * n * E ^ 2 * Y ^ (2 * b) := by
        rw [hr]; exact max_le (by linarith) (by linarith)
      rw [hs]
      apply max_le (by linarith)
      rw [abs_of_nonneg (add_nonneg kAux hMaxSqrtEq_2)]
      linarith
end Arithmetic.E.ConstantFamily
end
end
/- P.M99771 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
open APF APF.Ultralimits
open APF.PPM (sm6 UFRep)
theorem totAux (h1 : ArithConstantFamilyCond_5) (h2 : ArithConstantFamilyCond_11) (h3 : ArithConstantFamilyCond_4) (h4 : ArithConstantFamilyCond_9) (h5 : ArithConstantFamilyCond_10) (h6Aux : ArithConstantFamilyCond_6)
    (h7 : ArithConstantFamilyCond_13) (h8Aux : ArithConstantFamilyCond_8) (h9Aux : ArithConstantFamilyCond) (h10Aux : ArithConstantFamilyCond_2) (h11Aux : ArithConstantFamilyCond_3) (h12 : ArithConstantFamilyCond_7) : DepMaxCond := by
  have polyMvP3 : VolumeRealCond := h1
  have caA : DepVolumeCond := h3 polyMvP3
  have cl : DepPtsCond := h4 polyMvP3
  have la : DepElimInrCond := h5 polyMvP3
  have cn : DepGeneralPositionCond := h6Aux la
  have tot : DepDepCondCond_4 := h7 caA
  have basAux : DepDepCondCond_7 := h8Aux cl
  have existsAlgIndepOnInjective : DepMaxCond_2 := h9Aux tot basAux
  have lt : DepDepCondCond_2 := h10Aux existsAlgIndepOnInjective la cn
  have lc : DepDepCondCond_3 := h11Aux existsAlgIndepOnInjective tot cn
  have gen : DepDepCondCond_6 := @h2
  intro ι _ _ dep
  exact h12 @gen @lt @lc @existsAlgIndepOnInjective @tot dep
theorem arithmeticAux_351 (h0 : G.DepNeZeroDep) (h1 : ArithConstantFamilyCond_5) (h2 : ArithConstantFamilyCond_11) (h3 : ArithConstantFamilyCond_4) (h4 : ArithConstantFamilyCond_9) (h5 : ArithConstantFamilyCond_10) (h6Aux : ArithConstantFamilyCond_6)
    (h7 : ArithConstantFamilyCond_13) (h8Aux : ArithConstantFamilyCond_8) (h9Aux : ArithConstantFamilyCond) (h10Aux : ArithConstantFamilyCond_2) (h11Aux : ArithConstantFamilyCond_3) (h12 : ArithConstantFamilyCond_7) (h13 : CardMaxSqrtCond)
    (depCond_6 : DepCond_14) (dep131 : MaxMinMaxCond) (exp148 : ArithConstantFamilyCond_12) (dep132 : ComparisonConstantComputable) (memComplSingletonIff_4 : ComputableComparisonConstant) : Arithmetic.E.ComputableMonotoneCond_3 := by
  have hzeroDep_2 : DepMaxCond := totAux h1 h2 h3 h4 h5 h6Aux h7 h8Aux h9Aux h10Aux h11Aux h12
  have hnum : ComparisonConstantMaxCond := exp148 dep131
  refine ⟨comparisonConstantDiagonal, memComplSingletonIff_4, fun a c hac => dep132 _ _ _ _ _ _ (Nat.pow_le_pow_left hac 2) hac hac, ?_⟩
  intro ι _ _ dep n k hNeA hDepPos_3 hι hn
  have hk : 1 ≤ k := le_trans (Fintype.card_pos_iff.2 hNeA) hι
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := hNeA
    exact le_trans (hDepPos_3 l).1 (hDepPos_3 l).2
  haveI : Nonempty (PPM.WCP.inrE dep) := by
    obtain ⟨l⟩ := hNeA
    exact ⟨⟨(l, 0), (hDepPos_3 l).1⟩⟩
  have hb1 : 1 ≤ sgEval dep := Fintype.card_pos
  have hbkAux : sgEval dep ≤ k ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : PPM.WCP.inrE dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc sgEval dep ≤ Fintype.card ι * n := h
      _ ≤ k * k := Nat.mul_le_mul hι hn
      _ = k ^ 2 := (sq k).symm
  have hordAux : ∀ β : PPM.WCP.inrE dep, PPM.WittGeo.fIff dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2
  obtain ⟨hε0, hSubMemPow, hDep_5, poly120⟩ := dep131.2 (sgEval dep) k hk
  obtain ⟨hC0Aux, -⟩ := dep131.1 (sgEval dep) hb1
  obtain ⟨-, hN, hAF, hFAux_2, hIntermediateFieldEq_2⟩ := hnum (sgEval dep) n k hb1 hn1 hk
  have hA1 : 1 ≤ maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k) := (hnum (sgEval dep) n k hb1 hn1 hk).1
  obtain ⟨hA, hvAux, par⟩ := h13 (PPM.WCP.inrE dep) (PPM.WittGeo.fIff dep) n
    (minMax_2 (sgEval dep) k) hε0 hDep_5 hn1 hordAux
  have core := depCond_6 h0 dep n k hNeA hDepPos_3 hk (maxAux_15 (sgEval dep)) (minMax_2 (sgEval dep) k) hε0 hC0Aux (hzeroDep_2 dep) hSubMemPow hDep_5 poly120
    (maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k)) (maxSqrt_2 (sgEval dep) n (minMax_2 (sgEval dep) k))
    (maxMaxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k)) (maxMaxSqrt_2 (sgEval dep) n (minMax_2 (sgEval dep) k)) hA hvAux par
  have hmono : (comparisonConstant (sgEval dep) n k : ℝ) ≤ comparisonConstantDiagonal k := by
    exact_mod_cast dep132 _ _ _ _ _ _ hbkAux hn le_rfl
  refine ⟨⟨maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k), minMax_2 (sgEval dep) k, hA, hε0⟩, hAF.trans hmono, hSubMemPow, ?_, ?_, ?_⟩
  · show minMax_2 (sgEval dep) k / maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (comparisonConstantDiagonal k : ℝ) * (minMax_2 (sgEval dep) k / maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ σ E V y ex un hσ hp
    have hσ' := (hIntermediateFieldEq_2.trans hmono).trans hσ
    obtain ⟨hl, hZModEq_6⟩ := core p W ζ σ E y ex un hσ' hp
    refine ⟨?_, hZModEq_6⟩
    calc (1 : ℝ) ≤ comparisonConstant (sgEval dep) n k * (maxMaxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k) / 2) := hFAux_2
      _ ≤ comparisonConstantDiagonal k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)
end Arithmetic.E.ConstantFamily
end
end
/- P.M19622 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
open APF APF.Ultralimits
open APF.PPM (sm6 UFRep)
theorem arithmeticComparisonConstant_2 (h0 : G.DepNeZeroDep) (h1 : ArithConstantFamilyCond_5) (h2 : ArithConstantFamilyCond_11) (h3 : ArithConstantFamilyCond_4) (h4 : ArithConstantFamilyCond_9) (h5 : ArithConstantFamilyCond_10)
    (h6Aux : ArithConstantFamilyCond_6) (h7 : ArithConstantFamilyCond_13) (h8Aux : ArithConstantFamilyCond_8) (h9Aux : ArithConstantFamilyCond) (h10Aux : ArithConstantFamilyCond_2) (h11Aux : ArithConstantFamilyCond_3) (h12 : ArithConstantFamilyCond_7) (h13 : CardMaxSqrtCond)
    (depCond_6 : DepCond_14) (dep131 : MaxMinMaxCond) (exp148 : ArithConstantFamilyCond_12) (dep132 : ComparisonConstantComputable) : Arithmetic.E.DepCardCond_2 comparisonConstantDiagonal := by
  have hzeroDep_2 : DepMaxCond := totAux h1 h2 h3 h4 h5 h6Aux h7 h8Aux h9Aux h10Aux h11Aux h12
  have hnum : ComparisonConstantMaxCond := exp148 dep131
  intro ι _ _ dep n k hNeA hDepPos_3 hι hn
  have hk : 1 ≤ k := le_trans (Fintype.card_pos_iff.2 hNeA) hι
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := hNeA
    exact le_trans (hDepPos_3 l).1 (hDepPos_3 l).2
  haveI : Nonempty (PPM.WCP.inrE dep) := by
    obtain ⟨l⟩ := hNeA
    exact ⟨⟨(l, 0), (hDepPos_3 l).1⟩⟩
  have hb1 : 1 ≤ sgEval dep := Fintype.card_pos
  have hbkAux : sgEval dep ≤ k ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : PPM.WCP.inrE dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc sgEval dep ≤ Fintype.card ι * n := h
      _ ≤ k * k := Nat.mul_le_mul hι hn
      _ = k ^ 2 := (sq k).symm
  have hordAux : ∀ β : PPM.WCP.inrE dep, PPM.WittGeo.fIff dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2
  obtain ⟨hε0, hSubMemPow, hDep_5, poly120⟩ := dep131.2 (sgEval dep) k hk
  obtain ⟨hC0Aux, -⟩ := dep131.1 (sgEval dep) hb1
  obtain ⟨-, hN, hAF, hFAux_2, hIntermediateFieldEq_2⟩ := hnum (sgEval dep) n k hb1 hn1 hk
  have hA1 : 1 ≤ maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k) := (hnum (sgEval dep) n k hb1 hn1 hk).1
  obtain ⟨hA, hvAux, par⟩ := h13 (PPM.WCP.inrE dep) (PPM.WittGeo.fIff dep) n
    (minMax_2 (sgEval dep) k) hε0 hDep_5 hn1 hordAux
  have core := depCond_6 h0 dep n k hNeA hDepPos_3 hk (maxAux_15 (sgEval dep)) (minMax_2 (sgEval dep) k) hε0 hC0Aux (hzeroDep_2 dep) hSubMemPow hDep_5 poly120
    (maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k)) (maxSqrt_2 (sgEval dep) n (minMax_2 (sgEval dep) k))
    (maxMaxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k)) (maxMaxSqrt_2 (sgEval dep) n (minMax_2 (sgEval dep) k)) hA hvAux par
  have hmono : (comparisonConstant (sgEval dep) n k : ℝ) ≤ comparisonConstantDiagonal k := by
    exact_mod_cast dep132 _ _ _ _ _ _ hbkAux hn le_rfl
  refine ⟨⟨maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k), minMax_2 (sgEval dep) k, hA, hε0⟩, hAF.trans hmono, hSubMemPow, ?_, ?_, ?_⟩
  · show minMax_2 (sgEval dep) k / maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (comparisonConstantDiagonal k : ℝ) * (minMax_2 (sgEval dep) k / maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ σ E V y ex un hσ hp
    have hσ' := (hIntermediateFieldEq_2.trans hmono).trans hσ
    obtain ⟨hl, hZModEq_6⟩ := core p W ζ σ E y ex un hσ' hp
    refine ⟨?_, hZModEq_6⟩
    calc (1 : ℝ) ≤ comparisonConstant (sgEval dep) n k * (maxMaxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k) / 2) := hFAux_2
      _ ≤ comparisonConstantDiagonal k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)
end Arithmetic.E.ConstantFamily
end
end
/- P.M83432 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
open APF APF.Ultralimits
open Arithmetic.G
open APF.PPM (sm6 mat7 UFRep)
open APF.PPM.WittGeo (CardSubMemH SrCan BindD distLeAdd WittDualLift fIff evalEqZero3 eval3 atTopAux_4 depSurj saMvP2)
theorem addLePow_80 {ρ a : ℝ} (σ : ℝ) (h : max 2 (|ρ + a| + 2) ≤ σ) : ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  have h₂ : 2 ≤ σ := (le_max_left _ _).trans h
  have h₃ : ρ + a + 2 ≤ σ := by linarith [le_abs_self (ρ + a), (le_max_right _ _).trans h]
  have h₄ : σ ^ 2 ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith
section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : Ultralimits.BotCases W n} {κ : ℝ}
  {E : mat2 dep → ResGeo.MSS → ZMod (p ^ n)} (d : CardSubMemH ζ κ (fIff dep) E) {P : BindD}
theorem existsDep_2 (ok : P.SrLam (fIff dep) κ) (hCutEqMin : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : distLeAdd d.midMem P D), Nonempty (WittDualLift p (dep := dep) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.exAtTop hp
  obtain ⟨D, hD, hD'⟩ := (hc.and (atTopAux_4 d.midMem ok c)).exists
  obtain ⟨m⟩ := hD' hD
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left ok.ε_pos).1 (lt_of_lt_of_le (by norm_num) ok.facBd)
  have hN : 0 < P.N := (mul_pos_iff_of_pos_left ok.ε_pos).1 (ok.variableChangeEq ▸ hΔ)
  exact ⟨D, m, depSurj (dep := dep) m.a.rep (fun I β => m.evRange hCutEqMin I β) (by linarith [ok.hMulBound_2])⟩
variable (ok : P.SrLam (fIff dep) κ) (hCutEqMin : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : distLeAdd d.midMem P D}
  (h : WittDualLift p (dep := dep) m.a.T D P.N)
theorem arithmeticGtZMod (hB : DepNeZeroDep) (hDepPos_3 : ∀ l, 0 < dep l ∧ dep l ≤ n) {s : UFRep} {σ : ℝ}
    (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N) {k : ℕ} {V : Type} (y : V → ι → ℤ)
    (a : IhCases ι V) (ha : a.SrLam k) :
    (Arithmetic.G.depAux_50 d ok hCutEqMin h).Pair ((UFRep.S dep s (ptA (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (prodGt2 ζ E σ))
      (Arithmetic.submodSubfield_11 p dep P.N y a) := by
  cases a with
  | t z T θ =>
    obtain ⟨l, hl⟩ := ha.1
    refine .inl ⟨fun l => (((y z l : ℤ) : ZMod (p ^ n)).val : ℤ), T, θ * P.N,
      ⟨⟨(l, 0), (hDepPos_3 l).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩, hB.depE7 d ⟨⟨(l, 0), (hDepPos_3 l).1⟩⟩ hA hN hΔ _ T θ, ?_⟩
    change PPM.WCP.natEqPoly p dep _ P.N _ = PPM.WCP.natEqPoly p dep _ P.N _
    rw [hB.depE15 (n := n) (fun l => (hDepPos_3 l).2)]
  | c ω γ =>
    obtain ⟨l, hl⟩ := ha.2.1
    exact .inr ⟨ω, γ * P.N, ha.1, ⟨⟨(l, 0), (hDepPos_3 l).1⟩, hl⟩, hB.valMap d ⟨⟨(l, 0), (hDepPos_3 l).1⟩⟩ hA hN hΔ ω γ, rfl⟩
end Prime
theorem depCond_3 : DepCond_14 := by
  intro hB ι _ _ dep n k hNeA hDepPos_3 algebraMapAux_179 C ε hε hC hzeroDep_2 hSubMemPow comapAlgebraMap_12 hFinrankEqBy_2 A ρ v₀ σ₀ hA hvAux par
  have hne' : Nonempty (InrD dep) := ⟨⟨(hNeA.some, 0), (hDepPos_3 hNeA.some).1⟩⟩
  set b : ℝ := (Fintype.card (PPM.WCP.inrE dep) : ℝ) with hb
  have hAddEq_148 : 100 * (b + 1) * ε ≤ 1 := comapAlgebraMap_12
  intro p _ _ W ζ σ E V y ex valE2 hσ hp
  obtain ⟨P, InrGtCond, EmptyCarrier, subringAux_36, hEmptyCarrierSubring, ok, intE⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := addLePow_80 (ρ := ρ) (a := ε * (ε / A)) σ ((le_max_right _ _).trans hσ)
  have hMulEq_53 : P.Δ = ε * P.N := hEmptyCarrierSubring ▸ ok.variableChangeEq
  have hCutEqMin : P.R + P.Δ + 3 ≤ p := by
    rw [subringAux_36, hMulEq_53, EmptyCarrier, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  have ex' : PPM.ValMvP ζ (σ ^ 2) := ex
  have lt : ∀ β : PPM.WCP.inrE dep, fIff dep β < n := fun β => lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2
  obtain ⟨fromBlocksE⟩ := ex'.blocks (fIff dep) E lt valE2
  let d : CardSubMemH ζ (σ ^ 2) (fIff dep) E := ⟨ex', lt, valE2, fromBlocksE⟩
  obtain ⟨D, m, ⟨h⟩⟩ := existsDep_2 d ok hCutEqMin hp2
  let S := Arithmetic.G.depAux_50 d ok hCutEqMin h
  have analyticAtA : relDep ⟨A, ε, hA, hε⟩ ζ E σ = S.X.analyticAtA S.P :=
    congrArg₂ RLat.rel (hB.dep25 d hne' InrGtCond) (hB.dep24 d hne' InrGtCond EmptyCarrier hMulEq_53)
  refine ⟨?_, fun x x' hx hx' hw => ?_⟩
  · have opTgt := (abs_le.1 S.analyticAtLeCard).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [hEmptyCarrierSubring]; nlinarith
    have pos : 0 ≤ P.r * volume.real (PPM.WittGeo.coeffCond (PPM.WCP.inrE dep) P.N) := hvAux.le.trans intE
    rw [analyticAtA]
    change -(10 * b * P.ε * (P.r * volume.real (PPM.WittGeo.coeffCond _ P.N))) ≤
      S.X.analyticAtA S.P - P.r * volume.real (PPM.WittGeo.coeffCond _ P.N) at opTgt
    nlinarith
  · have pr := arithmeticGtZMod d ok hCutEqMin h hB hDepPos_3 (s := ⟨A, ε, hA, hε⟩) InrGtCond EmptyCarrier hMulEq_53 (k := k) y
    have key := hzeroDep_2 S ((le_of_eq hEmptyCarrierSubring).trans hSubMemPow) (IhCases ι V)
      (fun a => (UFRep.S dep ⟨A, ε, hA, hε⟩ (ptA (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (prodGt2 ζ E σ))
      (Arithmetic.submodSubfield_11 p dep P.N y) x x'
      (hx.mono fun a ha => pr a ha) (hx'.mono fun a ha => pr a ha)
    have hPosEq_4 : UFRep.N ⟨A, ε, hA, hε⟩ * σ = P.N := EmptyCarrier.symm
    simp only [sub4, PPM.sm6.evalId8]
    rw [hPosEq_4, analyticAtA]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.analyticAtPos.le)
    change C * _ * P.ε ≤ 1 / (k : ℝ)
    rw [hEmptyCarrierSubring]
    have hw' : ((saMvP2 x : ℝ) + saMvP2 x') ≤ k := by exact_mod_cast hw
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' hC) hε.le).trans hFinrankEqBy_2
end Arithmetic.E.ConstantFamily
end
end
/- P.M72762 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open APF APF.Ultralimits
open APF.PPM (sm6 mat7 UFRep)
namespace FixPairwiseIffGetElemTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
def DistH {A : Type} [Zero A] (x : DepTight dep A) : Prop := x.y = 0 ∧ x.s ≤ x.t ∧ x.ElimInr2
section Fix
variable (s : UFRep) {A : Type} [Zero A]
theorem distCondIntegralEq (β : InrD dep) (α : ℝ) : DistH (UFRep.intE dep β α : DepTight dep A) :=
  ⟨rfl, le_rfl, .inl (by simp [UFRep.intE])⟩
theorem depSubmod_6 (β : InrD dep) : (UFRep.dep7 dep s β : sm6 (DepTight dep A)).ForAllA DistH :=
  ⟨distCondIntegralEq .., rfl, by simp [Pi.le_def], .inr (by simp)⟩
theorem distCondDep {ω : ι → ℝ≥0} {l : ι} (hl : ω l ≠ 0) (hd : 0 < dep l) (γ : ℝ) :
    DistH (UFRep.evRange dep s ω γ : DepTight dep A) := by
  exact ⟨rfl, by simp [UFRep.evRange, Pi.le_def], .inr fun e => hl (congrFun e ⟨(l, 0), hd⟩ :)⟩
theorem depSubmod_5 (β₀ : InrD dep) : (UFRep.M dep s : sm6 (DepTight dep A)).ForAllA DistH := by
  have hm := Finset.mem_toList.2 (Finset.mem_univ β₀)
  unfold Arithmetic.G.UFRep.M
  split
  · rename_i h
    rw [h] at hm
    simp at hm
  · exact (sm6.smIffAll ..).2 ⟨depSubmod_6 .., List.forall_mem_map.2 fun _ _ => depSubmod_6 ..⟩
theorem depSubmod_4 (β₀ : InrD dep) : (UFRep.psIdl dep s : sm6 (DepTight dep A)).ForAllA DistH :=
  ⟨depSubmod_5 s β₀, (sm6.forAllD ..).2 ⟨distCondDep s (l := InrD.submatId β₀) (by simp) (Nat.lt_of_le_of_lt (Nat.zero_le _) β₀.2) 1,
    List.forall_mem_map.2 fun _ _ => distCondIntegralEq ..⟩⟩
end Fix
theorem valuationSubringFin_2 {R : UFTopUnif} {u v : ℕ → ℕ} (h : (valSr.fin u).LinearIndependentCond_2 R (.fin v)) : (valSr.fin v).LinearIndependentCond_2 R (.fin u) := by
  show ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (v i) (u i)
  exact (show ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (u i) (v i) from h).mono fun _ hc => hc.symm
theorem sumEq_561 {α : Type} (F : α → ℝ) : ∀ l : List α, ∑ i : Fin l.length, F l[i] = (l.map F).sum
  | [] => by simp
  | a :: l => by
    show ∑ i : Fin (l.length + 1), F (a :: l)[(i : ℕ)] = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← sumEq_561 F l]; simp
section PairUpper
variable {X : mat7} {R : UFTopUnif} {τ : ι → ℝ≥0} (W : MatrixDepTightData dep X R τ) (s : UFRep)
theorem optionEquivLeftEqAeval {V : Type} (Y : V → ι → unifOnA) (x : sm6 (IhCases ι V)) :
    W.eval s Y x = x.eval fun a => W.eval s Y (.atom a) := sm6.evalId8 _ _ _
theorem evalEqDep {V : Type} (Y : V → ι → unifOnA) (z : V) (T : Finset ι) (θ : ℝ) :
    W.eval s Y (.atom (.t z T θ)) = (UFRep.M dep s (V := ι → unifOnA)).eval W.val ⊓
      W.val (UFRep.opTgt dep s (Y z) T θ) ⊔ (UFRep.psIdl dep s (V := ι → unifOnA)).eval W.val := rfl
theorem evalLeDep_2 {V : Type} (Y : V → ι → unifOnA) (x : sm6 (IhCases ι V)) :
    W.eval s Y x ≤ (UFRep.M dep s (V := ι → unifOnA)).eval W.val := by
  induction x with
  | atom a => cases a <;> exact sup_le inf_le_left inf_le_left
  | sup x y ih ih' => exact sup_le ih ih'
  | inf x y ih _ => exact inf_le_left.trans ih
theorem depAux_96 (β : InrD dep) :
    (UFRep.M dep s (V := ι → unifOnA)).eval W.val ≤ W.val ⟨0, 0, Pi.single β 1, 0⟩ := by
  have hm := Finset.mem_toList.2 (Finset.mem_univ β)
  unfold Arithmetic.G.UFRep.M
  split
  · rename_i h
    rw [h] at hm
    simp at hm
  · rename_i β' l h
    rw [h] at hm
    have key := (sm6.smIffEval2 W.val).1
      (le_refl ((sm6.sm118 (UFRep.dep7 dep s β') (l.map (UFRep.dep7 dep s))).eval W.val))
    rcases List.mem_cons.1 hm with rfl | hl
    · exact key.1.trans inf_le_right
    · exact (key.2 _ (List.mem_map_of_mem hl)).trans inf_le_right
theorem depAux_85 (t : InrD dep → ℝ≥0) : (UFRep.M dep s (V := ι → unifOnA)).eval W.val ≤ W.val ⟨0, 0, t, 0⟩ :=
  W.corner t _ fun β => depAux_96 W s β
theorem evalMemTight {z} (hz : NatAbsMin R τ z) {x : sm6 (DepTight dep (ι → unifOnA))} (hx : x.ForAllA DistH) :
    x.eval W.val ∈ W.Tight z := by
  refine sm6.ForAllA.evalBd2 _ (W.hTightMembership_2 z hz) (W.hTightMembership z hz) (hx.mono ?_)
  rintro ⟨y, σ, t, β⟩ ⟨rfl, hst, hp⟩
  rw [← W.val_inv z σ t β hz hst]
  exact W.valuationPrimesMembership ⟨z, σ, t, β⟩ hz hp
theorem depAux_125 {z : ι → unifOnA} {T : Finset ι} {l : ι} (hl : l ∈ T) (hd : 0 < dep l) (θ : ℝ) :
    (UFRep.opTgt dep s z T θ).ElimInr2 :=
  .inl fun e => by
    have h1 : (if l ∈ T then (1 : ℝ≥0) else 0) = 0 := congrFun e ⟨(l, 0), hd⟩
    rw [if_pos hl] at h1
    exact one_ne_zero h1
set_option maxHeartbeats 1200000 in
theorem depMemTight {z : ι → unifOnA} (hz : NatAbsMin R τ z) {T : Finset ι} {l : ι} (hl : l ∈ T) (hd : 0 < dep l) (θ : ℝ) :
    W.val (UFRep.opTgt dep s z T θ) ∈ W.Tight z :=
  W.valuationPrimesMembership (UFRep.opTgt dep s z T θ) hz (depAux_125 (z := z) s hl hd θ)
section toLexA
variable {W} {u : ℕ → ℕ} {g : ℝ} (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g)
include hu hg
theorem valueNonpos_22 {S S' : W.𝔏} (h : S ≤ S') : W.ixA u g S S' ≤ 0 := by
  simpa only [RLat.relEqZero h, mul_zero] using W.finBd2 u g S S' hu hg
theorem addBoundValueNonposLe {S₁ S₂ : W.𝔏} (h : S₁ ≤ S₂) (S' : W.𝔏) : W.ixA u g S₁ S' ≤ W.ixA u g S₂ S' := by
  linarith [W.addBd25 u g S₁ S₂ S' hu hg, valueNonpos_22 hu hg h]
theorem addBoundValueNonposLe_2 (S : W.𝔏) {S₁ S₂ : W.𝔏} (h : S₁ ≤ S₂) : W.ixA u g S S₂ ≤ W.ixA u g S S₁ := by
  linarith [W.addBd25 u g S S₁ S₂ hu hg, valueNonpos_22 hu hg h]
end toLexA
theorem evalNonpos {V : Type} (Y : V → ι → unifOnA) (z o : V) {ϖ : ι} (hDepPos_3 : dep ϖ = 1) (β₀ : InrD dep)
    (h0 : NatAbsMin R τ 0) (ho : Y o = 0) {u : ℕ → ℕ} {g : ℝ} (θ : ℝ) (hu : (valSr.fin u).SrLam R)
    (hd : 0 < (valSr.fin u).depth R) (h2 : 2 * (valSr.fin u).depth R < τ ϖ) (hg : 0 ≤ g) (hz : NatAbsMin R τ (Y z))
    (e : Y z ϖ = coeffEqSupp u) :
    W.ixA u (g * s.N) (W.eval s Y (.atom (.t z {ϖ} θ))) (W.eval s Y (.atom (.t o {ϖ} (g + θ)))) ≤ 0 := by
  have hG : 0 ≤ g * s.N := mul_nonneg hg s.valPos7.le
  have hϖ : 0 < dep ϖ := by omega
  have hMemSingletonSelfEq_3 : ϖ ∈ ({ϖ} : Finset ι) := Finset.mem_singleton_self ϖ
  have steps : W.ixA u (g * s.N) (W.val (UFRep.opTgt dep s (Y z) {ϖ} θ))
      (W.val (UFRep.opTgt dep s 0 {ϖ} (g + θ))) ≤ 0 := by
    have := W.con u (g * s.N) (Y z) (fun β => if InrD.submatId β ∈ ({ϖ} : Finset ι) then 1 else 0)
      ((sgEval dep {ϖ} : ℝ) * s.A - θ * s.N) ϖ hDepPos_3 hu hd h2 hG hz e fun β => by simp only [Finset.mem_singleton]
    rwa [show (sgEval dep {ϖ} : ℝ) * s.A - θ * s.N - g * s.N = sgEval dep {ϖ} * s.A - (g + θ) * s.N by ring] at this
  rw [evalEqDep W s, evalEqDep W s, ho]
  have lamGt_4 : ∀ {w}, NatAbsMin R τ w → (UFRep.M dep s (V := ι → unifOnA)).eval W.val ∈ W.Tight w :=
    fun hw => evalMemTight W hw (depSubmod_5 s β₀)
  have evalAtomAux : ∀ {w}, NatAbsMin R τ w → (UFRep.psIdl dep s (V := ι → unifOnA)).eval W.val ∈ W.Tight w :=
    fun hw => evalMemTight W hw (depSubmod_4 s β₀)
  set M := (UFRep.M dep s (V := ι → unifOnA)).eval W.val
  set O := (UFRep.psIdl dep s (V := ι → unifOnA)).eval W.val
  set depAux_176 := W.val (UFRep.opTgt dep s (Y z) {ϖ} θ)
  set Y' := W.val (UFRep.opTgt dep s 0 {ϖ} (g + θ))
  have split := W.valLeAdd2 u _ (Y z) (M ⊓ Y' ⊔ O) hu hG hz (M ⊓ depAux_176)
    (W.hTightMembership _ hz _ (lamGt_4 hz) _ (depMemTight W s hz hMemSingletonSelfEq_3 hϖ θ)) O (evalAtomAux hz)
  have meet := W.valLeAdd u _ 0 (M ⊓ depAux_176) hu hG h0 M (lamGt_4 h0) Y' (depMemTight W s h0 hMemSingletonSelfEq_3 hϖ _)
  linarith [valueNonpos_22 hu hG (le_sup_right : O ≤ M ⊓ Y' ⊔ O), valueNonpos_22 hu hG (inf_le_left : M ⊓ depAux_176 ≤ M),
    addBoundValueNonposLe_2 hu hG (M ⊓ depAux_176) (le_sup_left : M ⊓ Y' ≤ M ⊓ Y' ⊔ O),
    addBoundValueNonposLe hu hG (inf_le_right : M ⊓ depAux_176 ≤ depAux_176) Y']
theorem surjIffVal {V : Type} (Y : V → ι → unifOnA) (z o : V) {ϖ : ι} (hDepPos_3 : dep ϖ = 1) (β₀ : InrD dep)
    (h0 : NatAbsMin R τ 0) (ho : Y o = 0) {u : ℕ → ℕ} {g : ℝ} (θ : ℝ) (hu : (valSr.fin u).SrLam R)
    (hd : 0 < (valSr.fin u).depth R) (h2 : 2 * (valSr.fin u).depth R < τ ϖ) (hg : 0 ≤ g) (hz : NatAbsMin R τ (Y z))
    (e : Y z ϖ = coeffEqSupp u) {S P K : W.𝔏} (evalIff_6 : P ∈ W.Tight 0)
    (evalAtomAux : W.eval s Y (.atom (.t o {ϖ} (g + θ))) ∈ W.Tight 0)
    (ConeCond : P ⊓ W.eval s Y (.atom (.t o {ϖ} (g + θ))) ≤ K) :
    W.ixA u (g * s.N) S K ≤
      (valSr.fin u).depth R * (g * s.N) * (RLat.rel S P + RLat.rel S (W.eval s Y (.atom (.t z {ϖ} θ)))) := by
  have hG : 0 ≤ g * s.N := mul_nonneg hg s.valPos7.le
  have con := evalNonpos W s Y z o hDepPos_3 β₀ h0 ho θ hu hd h2 hg hz e
  linarith [addBoundValueNonposLe_2 hu hG S ConeCond, W.valLeAdd u _ 0 S hu hG h0 P evalIff_6 _ evalAtomAux, W.finBd2 u _ S P hu hG,
    W.addBd25 u _ S (W.eval s Y (.atom (.t z {ϖ} θ))) (W.eval s Y (.atom (.t o {ϖ} (g + θ)))) hu hG,
    W.finBd2 u _ S (W.eval s Y (.atom (.t z {ϖ} θ))) hu hG]
end PairUpper
end FixPairwiseIffGetElemTheory
theorem depSmall (X : mat7) : DepSmallCond X := by
  intro R ι _ _ dep τ W s k V Y o small r hNeA hDepPos_3 hτ hadm hY0Aux finsuppSingle_53 hS hK hω hplAux hAevalEqPow
  have hDependsOnEq : ∀ l, 0 < dep l := fun l => (hDepPos_3 l).1
  obtain ⟨l₀⟩ := hNeA
  have β₀ : InrD dep := ⟨(l₀, 0), hDependsOnEq l₀⟩
  have h0 : NatAbsMin R τ 0 := by rw [← hY0Aux]; exact hadm o
  have hN := s.valPos7
  have hEvalEqBy : ∀ a : IhCases ι V, a.SrLam k → a.saA small → W.eval s Y (.atom a) ∈ W.Tight 0 := by
    rintro (⟨v, T, θ⟩ | ⟨ω, γ⟩) ok hinAux
    · obtain ⟨⟨l, hl⟩, -, -⟩ := ok
      rw [FixPairwiseIffGetElemTheory.evalEqDep W s]
      exact W.hTightMembership_2 0 h0 _ (W.hTightMembership 0 h0 _ (FixPairwiseIffGetElemTheory.evalMemTight W h0 (FixPairwiseIffGetElemTheory.depSubmod_5 s β₀)) _
        (W.valuationPrimesMembership_2 (UFRep.opTgt dep s (Y v) T θ) (finsuppSingle_53 v hinAux) (FixPairwiseIffGetElemTheory.depAux_125 s hl (hDependsOnEq l) θ))) _
        (FixPairwiseIffGetElemTheory.evalMemTight W h0 (FixPairwiseIffGetElemTheory.depSubmod_4 s β₀))
    · obtain ⟨-, ⟨l, hl⟩, -, -⟩ := ok
      have hAlgNeZero : ω l ≠ 0 := fun e => by rw [e] at hl; norm_num at hl
      exact FixPairwiseIffGetElemTheory.evalMemTight W h0 (x := UFRep.S dep s (ptA Y (.c ω γ)))
        ⟨⟨FixPairwiseIffGetElemTheory.depSubmod_5 s β₀, FixPairwiseIffGetElemTheory.distCondDep s hAlgNeZero (hDependsOnEq l) γ⟩, FixPairwiseIffGetElemTheory.depSubmod_4 s β₀⟩
  have rangeEq_4 : ∀ x : sm6 (IhCases ι V), x.ForAllA (fun a => a.SrLam k ∧ a.saA small) → W.eval s Y x ∈ W.Tight 0 :=
    fun x hx => by
      rw [FixPairwiseIffGetElemTheory.optionEquivLeftEqAeval W s Y x]
      exact sm6.ForAllA.evalBd2 _ (W.hTightMembership_2 0 h0) (W.hTightMembership 0 h0) (hx.mono fun a ha => hEvalEqBy a ha.1 ha.2)
  obtain ⟨hKc, hKLeL⟩ := (sm6.forAllD _ _ _).1 hK
  obtain ⟨-, ⟨hTight, hPiTensor⟩, hValueNonneg_24, -⟩ := hKc.1
  have hSubringEqDistinct : r.ω ≠ 0 := fun e => by rw [e] at hPiTensor; norm_num at hPiTensor
  obtain ⟨⟨locAux_64, hLogBound_42⟩, -, -⟩ := hS
  have hz := hadm r.z
  have mvPowerSeries_4 : W.eval s Y r.S ∈ W.Tight (Y r.z) := by
    show W.eval s Y (.atom (.t r.z r.T r.θ)) ∈ _
    rw [FixPairwiseIffGetElemTheory.evalEqDep W s]
    exact W.hTightMembership_2 _ hz _ (W.hTightMembership _ hz _ (FixPairwiseIffGetElemTheory.evalMemTight W hz (FixPairwiseIffGetElemTheory.depSubmod_5 s β₀)) _
      (FixPairwiseIffGetElemTheory.depMemTight W s hz hLogBound_42 (hDependsOnEq locAux_64) _)) _ (FixPairwiseIffGetElemTheory.evalMemTight W hz (FixPairwiseIffGetElemTheory.depSubmod_4 s β₀))
  have hsup := (sm6.smIffEval (fun a => W.eval s Y (.atom a)) (x₀ := sm6.atom (IhCases.c r.ω r.γ))
    (l := r.pl.map fun f => f.P ⊓ sm6.atom (IhCases.t o {f.ϖ} (f.g + r.θ)))
    (b := (r.K o).eval fun a => W.eval s Y (.atom a))).1 le_rfl
  have hc : W.eval s Y (.atom (.c r.ω r.γ)) ≤ W.eval s Y (r.K o) := by
    rw [FixPairwiseIffGetElemTheory.optionEquivLeftEqAeval W s Y (r.K o)]
    exact hsup.1
  have hEvalBound_2 : (W.eval s Y r.S ⊔ W.eval s Y (r.K o)) ⊓ W.val ⟨0, 0, fun β => r.ω (InrD.submatId β), r.γ * s.N⟩ ≤
      W.eval s Y (r.K o) :=
    ((inf_le_inf_right _ (sup_le (FixPairwiseIffGetElemTheory.evalLeDep_2 W s Y _) (FixPairwiseIffGetElemTheory.evalLeDep_2 W s Y _))).trans
      (le_sup_left : _ ≤ W.eval s Y (.atom (.c r.ω r.γ)))).trans hc
  have disjointSpan : Pairwise fun f f' : Fin r.pl.length =>
      (valSr.fin (toNatAux_3 Y r.z r.pl[f].ϖ)).LinearIndependentCond_2 R (.fin (toNatAux_3 Y r.z r.pl[f'].ϖ)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact List.pairwise_iff_getElem.1 hAevalEqPow i j i.2 j.2 h
    · exact FixPairwiseIffGetElemTheory.valuationSubringFin_2 (List.pairwise_iff_getElem.1 hAevalEqPow j i j.2 i.2 h)
  have L := W.finLeSum (κ := Fin r.pl.length) (fun f => toNatAux_3 Y r.z r.pl[f].ϖ)
    (fun f => r.pl[f].g * s.N) (Y r.z) r.ω (r.γ * s.N) (W.eval s Y r.S) (W.eval s Y (r.K o))
    (fun f => ⟨(hplAux _ (List.getElem_mem f.2)).2.2.2.1, mul_nonneg (hplAux _ (List.getElem_mem f.2)).2.1 hN.le⟩)
    disjointSpan hz hω hSubringEqDistinct (mul_nonneg hValueNonneg_24 hN.le) mvPowerSeries_4 (rangeEq_4 _ hK)
    ((FixPairwiseIffGetElemTheory.evalLeDep_2 W s Y _).trans (FixPairwiseIffGetElemTheory.depAux_85 W s _)) hEvalBound_2
  have maximalEqLog : ∀ f : Fin r.pl.length, W.ixA (toNatAux_3 Y r.z r.pl[f].ϖ) (r.pl[f].g * s.N) (W.eval s Y r.S) (W.eval s Y (r.K o)) ≤
      (valSr.fin (toNatAux_3 Y r.z r.pl[f].ϖ)).depth R * (r.pl[f].g * s.N) *
        (RLat.rel (W.eval s Y r.S) (W.eval s Y r.pl[f].P) +
          RLat.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {r.pl[f].ϖ} r.θ)))) := by
    intro f
    have mem : r.pl[f] ∈ r.pl := List.getElem_mem f.2
    obtain ⟨hd1Aux, hg, hpos, hok, hTendstoEq_8, h2⟩ := hplAux _ mem
    have hMulEq_11 := hKLeL _ (List.mem_map_of_mem mem)
    have e : Y r.z r.pl[f].ϖ = coeffEqSupp (toNatAux_3 Y r.z r.pl[f].ϖ) :=
      funext fun i => (Int.toNat_of_nonneg (hpos i).le).symm
    have ConeCond : W.eval s Y r.pl[f].P ⊓ W.eval s Y (.atom (.t o {r.pl[f].ϖ} (r.pl[f].g + r.θ))) ≤ W.eval s Y (r.K o) := by
      rw [FixPairwiseIffGetElemTheory.optionEquivLeftEqAeval W s Y r.pl[f].P, FixPairwiseIffGetElemTheory.optionEquivLeftEqAeval W s Y (r.K o)]
      exact hsup.2 _ (List.mem_map_of_mem mem)
    exact FixPairwiseIffGetElemTheory.surjIffVal W s Y r.z o hd1Aux β₀ h0 hY0Aux r.θ hok hTendstoEq_8 h2 hg hz e (rangeEq_4 _ hMulEq_11.1) (rangeEq_4 _ hMulEq_11.2) ConeCond
  have L2 := L.trans (Finset.sum_le_sum fun f _ => maximalEqLog f)
  have e1 : ∑ f : Fin r.pl.length, (valSr.fin (toNatAux_3 Y r.z r.pl[f].ϖ)).depth R * (r.pl[f].g * s.N) =
      (r.pl.map fun f => (valSr.fin (toNatAux_3 Y r.z f.ϖ)).depth R * f.g).sum * s.N := by
    rw [← FixPairwiseIffGetElemTheory.sumEq_561 (fun f => (valSr.fin (toNatAux_3 Y r.z f.ϖ)).depth R * f.g) r.pl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by ring
  have e2 : ∑ f : Fin r.pl.length, (valSr.fin (toNatAux_3 Y r.z r.pl[f].ϖ)).depth R * (r.pl[f].g * s.N) *
        (RLat.rel (W.eval s Y r.S) (W.eval s Y r.pl[f].P) +
          RLat.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {r.pl[f].ϖ} r.θ)))) =
      (r.pl.map fun f => (valSr.fin (toNatAux_3 Y r.z f.ϖ)).depth R * f.g *
        (RLat.rel (W.eval s Y r.S) (W.eval s Y f.P) +
          RLat.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {f.ϖ} r.θ))))).sum * s.N := by
    rw [← FixPairwiseIffGetElemTheory.sumEq_561 (fun f => (valSr.fin (toNatAux_3 Y r.z f.ϖ)).depth R * f.g *
        (RLat.rel (W.eval s Y r.S) (W.eval s Y f.P) +
          RLat.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {f.ϖ} r.θ))))) r.pl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by ring
  rw [e1, e2] at L2
  refine le_of_mul_le_mul_right ?_ hN
  linarith
end Arithmetic.G
end
end
/- P.M72631 -/
section
namespace Arithmetic.E.PosMatSubD
open NumberField IsDedekindDomain
noncomputable def eQImpl : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv
theorem iffIdealMemMapIffOfSurjective (I : Ideal (𝓞 ℚ)) (x : 𝓞 ℚ) : eQImpl x ∈ I.map eQImpl ↔ x ∈ I := by
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective eQImpl eQImpl.surjective).1 h
    exact eQImpl.injective hyx ▸ hy
  · exact Ideal.mem_map_of_mem eQImpl
theorem idealEq_75 (I : Ideal (𝓞 ℚ)) :
    Ideal.absNorm I = Ideal.absNorm (I.map eQImpl) := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv I (I.map eQImpl) eQImpl rfl).toEquiv
theorem idealEq_80 (I : Ideal (𝓞 ℚ)) :
    Ideal.span {((Ideal.absNorm I : ℕ) : ℤ)} = I.map eQImpl := by
  rw [idealEq_75]
  exact Int.ideal_span_absNorm_eq_self _
theorem idealIff_15 (I : Ideal (𝓞 ℚ)) (n : ℤ) :
    (n : 𝓞 ℚ) ∈ I ↔ ((Ideal.absNorm I : ℕ) : ℤ) ∣ n := by
  rw [← Ideal.mem_span_singleton, idealEq_80, ← iffIdealMemMapIffOfSurjective, map_intCast, Int.cast_id]
theorem idealAbsNorm_14 (v : HeightOneSpectrum (𝓞 ℚ)) : (Ideal.absNorm v.asIdeal).Prime := by
  haveI := v.isPrime
  have hJA : (v.asIdeal.map eQImpl).IsPrime := Ideal.map_isPrime_of_equiv eQImpl
  rw [← idealEq_80] at hJA
  have h0 : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  exact Nat.prime_iff_prime_int.2 ((Ideal.span_singleton_prime h0).1 hJA)
theorem valuationIntVal : HeightOneSpectrumIdealCond := by
  intro v
  refine ⟨idealAbsNorm_14 v, fun n _ => ?_⟩
  have h2 : v.valuation ℚ (n : ℚ) = v.intValuation (n : 𝓞 ℚ) := by
    have := HeightOneSpectrum.valuation_of_algebraMap (K := ℚ) v (n : 𝓞 ℚ)
    simpa using this
  rw [h2, ← idealIff_15, ← HeightOneSpectrum.intValuation_lt_one_iff_mem]
  exact ⟨fun h => lt_of_le_of_ne (HeightOneSpectrum.intValuation_le_one v _) h, ne_of_lt⟩
theorem idealAbsNorm_12 : InjectiveHeightOneSpectrumCond := by
  intro v w h
  have h1 : Ideal.absNorm v.asIdeal = Ideal.absNorm w.asIdeal := h
  have h' : v.asIdeal.map eQImpl = w.asIdeal.map eQImpl := by
    rw [← idealEq_80, ← idealEq_80, h1]
  apply HeightOneSpectrum.ext
  ext x
  rw [← iffIdealMemMapIffOfSurjective, h', iffIdealMemMapIffOfSurjective]
end Arithmetic.E.PosMatSubD
end
