import Conjectures.Goldbach.AlreadFieldsFixed.WittEliminationDegree

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 使用伴随矩阵和环同态研究谱上的点，整理整性条件。 -/

/- P.M58124 -/
/- 构造维特坐标上的辅助多项式并估计其消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam.AdjugateFilterNeTheory
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.elim2.ArithSubmodMatrixCond_3
open Arithmetic.submoduleMatrix.RationalPointAux (mvPolyWittVector)
section ExpSr
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {s : ℕ}
/-- 逐点定义valuationLtOne_15。 -/
def valuationLtOne_15 (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) :
    Matrix (Fin s) (Fin s) (MvPolynomial (Fin s) K) :=
  Matrix.of fun i l => (pderiv l (f i)).map (WittVector.constantCoeff (p := p) (R := K))
variable {F : Type} [Field F] [Algebra (MvPolynomial (Fin s) K) F] [Algebra K F]
  [IsScalarTower K (MvPolynomial (Fin s) K) F]
/-- 按条件分段定义mvPolyAux_74。 -/
def mvPolyAux_74 (m k : ℕ) (l : Fin s) : mvPolyWittVector_2 F s m := if h : k < m then X (l, ⟨k, h⟩) else 0
/-- 逐点定义wittVector_75。 -/
def wittVector_75 (m : ℕ) (e : ℕ → Fin s → mvPolyWittVector_2 F s m) (l : Fin s) : WittVector p (mvPolyWittVector_2 F s m) :=
  inlE p (C (algebraMap _ F (X l : MvPolynomial (Fin s) K))) fun k : Fin m => e k l
/-- 用幂运算定义algebraMapDet。 -/
def algebraMapDet (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (k : ℕ) (i l : Fin s) : F :=
  ((algebraMap _ F (valuationLtOne_15 p f).det)⁻¹ * algebraMap _ F ((valuationLtOne_15 p f).adjugate i l)) ^ p ^ (k + 1)
/-- 以求和定义mvPolyEval_17。 -/
def mvPolyEval_17 (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (m : ℕ)
    (e : ℕ → Fin s → mvPolyWittVector_2 F s m) (k : ℕ) (i : Fin s) : mvPolyWittVector_2 F s m :=
  ∑ l, C (algebraMapDet p f k i l) * (mvPolyAux_74 m k l -
    (eval₂ (coeffEqSupp p K (mvPolyWittVector_2 F s m)) (fun l' => depSR.algIndepEqZero k (wittVector_75 (K := K) p m e l')) (f l)).coeff (k + 1))
/-- 由stepTerminationBy构造arithmeticAux_85。 -/
def arithmeticAux_85 (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (m : ℕ) : ℕ → Fin s → mvPolyWittVector_2 F s m :=
  stepTerminationBy (mvPolyEval_17 p f m)
omit [Fact p.Prime] [CharP K p] [Algebra K F] [IsScalarTower K (MvPolynomial (Fin s) K) F] in
/-- 用外延性验证depSR.algIndepEqZero恒等式。 -/
theorem subsemiringDepWittVector (m : ℕ) {e e' : ℕ → Fin s → mvPolyWittVector_2 F s m} {k : ℕ}
    (h : ∀ n < k, e n = e' n) (l : Fin s) :
    depSR.algIndepEqZero k (wittVector_75 (K := K) p m e l) = depSR.algIndepEqZero k (wittVector_75 (K := K) p m e' l) := by
  refine WittVector.ext fun n => ?_
  rw [subsemiringDepEqCoeff, subsemiringDepEqCoeff]
  split_ifs with hn
  · rcases n with _ | n
    · rfl
    · change (if h : n < m then e (⟨n, h⟩ : Fin m) l else 0) =
        (if h : n < m then e' (⟨n, h⟩ : Fin m) l else 0)
      split_ifs with hm
      · exact congrFun (h n (by omega)) l
      · rfl
  · rfl
omit [CharP K p] [IsScalarTower K (MvPolynomial (Fin s) K) F] in
/-- 逐点验证arithmeticAux_85恒等式。 -/
theorem unfoldStepEq (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (m k : ℕ) :
    arithmeticAux_85 (F := F) p f m k = mvPolyEval_17 p f m (arithmeticAux_85 p f m) k := by
  unfold arithmeticAux_85
  refine stepEq_26 _ (fun e e' k h => ?_) k
  unfold mvPolyEval_17
  have ht : (fun l' => depSR.algIndepEqZero k (wittVector_75 (K := K) p m e l')) =
      fun l' => depSR.algIndepEqZero k (wittVector_75 (K := K) p m e' l') :=
    funext (subsemiringDepWittVector p m h)
  rw [ht]
omit [CharP K p] in
/-- 分情形证明属于Ψ.F。 -/
theorem evalMemPow_2 {S : Type} [CommRing S] [CharP S p] [Algebra K S] (Ψ : MulSubgroups S)
    (monotoneAux_93 : Monotone Ψ.F) (hc : ∀ r : K, algebraMap K S r ∈ Ψ.F 0) (κ α β g : ℕ)
    (P : MvPolynomial (Fin s) (WittVector p K)) (hP : P.totalDegree ≤ g)
    (b : Fin s → WittVector p S)
    (j : ℕ) (hb0Aux : ∀ l, (b l).coeff 0 ∈ Ψ.F κ)
    (hb : ∀ l n, 1 ≤ n → n ≤ j → (b l).coeff n ∈ Ψ.F ((α * n - β : ℤ) * (p : ℤ) ^ n))
    (hbz : ∀ l n, j < n → (b l).coeff n = 0) (μ : ℤ) (h1 : (κ * g : ℤ) ≤ μ)
    (h2 : (κ * g - α + α * (j + 1) : ℤ) ≤ μ) (h3 : (κ * g - 2 * β + α * (j + 1) : ℤ) ≤ μ) :
    (eval₂ (coeffEqSupp p K S) b P).coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) := by
  classical
  obtain ⟨⟨Ψ₁, hWittVector_23, toAffineAux_6⟩, hI₁, redAux_15⟩ := primeArith p S Ψ α (j + 1) monotoneAux_93
  obtain ⟨⟨matrixMvPoly_41, hMonicEq_2, algebraMapAux_171⟩, hI₀, -⟩ := primeArith p S Ψ 0 (j + 1) monotoneAux_93
  have hp : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
  have hWittVector_7 : ∀ (γ : ℤ) w, AnalyticAtH Ψ γ (j + 1) w → w ∈ Ψ₁.F γ := fun γ w h => (toAffineAux_6 γ w).2 (hI₁ γ w h).1
  have hWittVector_6 : ∀ (γ : ℤ) w, AnalyticAtH Ψ γ (j + 1) w → w ∈ matrixMvPoly_41.F γ := fun γ w h => (algebraMapAux_171 γ w).2 (hI₀ γ w h).1
  have shift : ∀ (γ : ℤ) w, AnalyticAtH Ψ γ (j + 1) w → w.coeff 0 = 0 → w ∈ Ψ₁.F (γ - α) :=
    fun γ w h h0 => (toAffineAux_6 _ w).2 ((hI₁ γ w h).2 h0)
  have hAddEq_36 : ∀ (γ : ℤ) w, w ∈ matrixMvPoly_41.F γ → AnalyticAtH Ψ γ (j + 1) w := fun γ w h k hk => by
    simpa using (algebraMapAux_171 γ w).1 h k hk
  have hWittVectorEqBy_3 : ∀ (γ : ℤ) (t : S), t ∈ Ψ.F γ → AnalyticAtH Ψ γ (j + 1) (WittVector.teichmuller p t) := by
    intro γ t ht k _
    rcases k with _ | k
    · simpa using ht
    · simp
  have hcst : ∀ r : WittVector p K, AnalyticAtH Ψ 0 (j + 1) (coeffEqSupp p K S r) := by
    intro r k _
    rw [zero_mul, coeffEqSupp, WittVector.map_coeff]
    exact hc _
  set c := coeffEqSupp p K S with submodAux_696
  have hc₁ : ∀ r, c r ∈ Ψ₁.F 0 := fun r => hWittVector_7 0 _ (hcst r)
  have hc₀ : ∀ r, c r ∈ matrixMvPoly_41.F 0 := fun r => hWittVector_6 0 _ (hcst r)
  obtain ⟨a, ha⟩ : ∃ a : Fin s → WittVector p S,
      ∀ o, a o = WittVector.teichmuller p ((b o).coeff 0) := ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Fin s → WittVector p S, ∀ o,
      h o = WittVector.mk p fun k => if k = 0 then 0 else (b o).coeff k := ⟨_, fun _ => rfl⟩
  have hSubsemiringDepEqAdd : ∀ o, b o = a o + h o := by
    intro o
    refine WittVector.ext fun k => ?_
    rw [WittVector.coeff_add_of_disjoint k (a o) (h o) ?_]
    · rcases k with _ | k
      · simp [ha, hh]
      · simp [ha, hh]
    · intro n
      rcases n with _ | n
      · right; simp [hh]
      · left; simp [ha]
  have ha₁ : ∀ o, a o ∈ Ψ₁.F ((κ : ℕ) : ℤ) := fun o => by
    rw [ha]; exact hWittVector_7 _ _ (hWittVectorEqBy_3 _ _ (hb0Aux o))
  have ha₀ : ∀ o, a o ∈ matrixMvPoly_41.F ((κ : ℕ) : ℤ) := fun o => by
    rw [ha]; exact hWittVector_6 _ _ (hWittVectorEqBy_3 _ _ (hb0Aux o))
  have hh₁ : ∀ o, h o ∈ Ψ₁.F (-((β : ℕ) : ℤ)) := by
    intro o
    refine (toAffineAux_6 _ _).2 fun k _ => ?_
    rw [hh]
    simp only [WittVector.coeff_mk]
    split_ifs with hk0Aux
    · exact zero_mem _
    · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      by_cases hnj : n + 1 ≤ j
      · convert hb o (n + 1) (by omega) hnj using 2
        push_cast; ring
      · rw [hbz o (n + 1) (by omega)]
        exact zero_mem _
  obtain ⟨hPa, hrem⟩ := asSumSumInduction (WittVector p K) (WittVector p S) (Fin s) c Ψ₁ κ β g a h P
    hWittVector_23 hc₁ (fun o => ⟨ha₁ o, hh₁ o⟩) hP
  have hTotalDegreeLeSub : ∀ Q : MvPolynomial (Fin s) (WittVector p K), Q.totalDegree ≤ g →
      eval₂ c a Q ∈ matrixMvPoly_41.F ((κ * g : ℕ) : ℤ) := fun Q hQ =>
    (asSumSumInduction (WittVector p K) (WittVector p S) (Fin s) c matrixMvPoly_41 κ 0 g a 0 Q
      hMonicEq_2 hc₀ (fun o => ⟨ha₀ o, by simp⟩) hQ).1
  obtain ⟨tt, httAux⟩ : ∃ tt : Fin s → WittVector p S, ∀ o,
      tt o = WittVector.teichmuller p ((eval₂ c a (pderiv o P)).coeff 0) := ⟨_, fun _ => rfl⟩
  have hXDistinct : ∀ o, (pderiv o P).totalDegree ≤ g := fun o => (pderivEqZero o P).trans hP
  have hAddEq_45 : ∀ o, AnalyticAtH Ψ ((κ * g : ℕ) : ℤ) (j + 1) (tt o) := fun o => by
    rw [httAux]; exact hWittVectorEqBy_3 _ _ (by simpa using hAddEq_36 _ _ (hTotalDegreeLeSub _ (hXDistinct o)) 0 (Nat.zero_le _))
  have hd : ∀ o, eval₂ c a (pderiv o P) - tt o ∈ Ψ₁.F (((κ * g : ℕ) : ℤ) - α) := by
    intro o
    refine shift _ _ (hAddEq_36 _ _ (sub_mem (hTotalDegreeLeSub _ (hXDistinct o)) (hWittVector_6 _ _ (hAddEq_45 o)))) ?_
    change WittVector.constantCoeff (p := p) (eval₂ c a (pderiv o P) - tt o) = 0
    rw [map_sub, httAux]
    exact sub_eq_zero.2 rfl
  obtain ⟨iteratedPreimage, hp1, hp2, hp3, hPowEqZeroLe⟩ : ∃ iteratedPreimage : Bool × Option (Fin s) → WittVector p S,
      iteratedPreimage (false, none) = eval₂ c a P ∧
      iteratedPreimage (true, none) = eval₂ c (a + h) P - eval₂ c a P - ∑ o, eval₂ c a (pderiv o P) * h o ∧
      (∀ o, iteratedPreimage (false, some o) = tt o * h o) ∧
      (∀ o, iteratedPreimage (true, some o) = (eval₂ c a (pderiv o P) - tt o) * h o) :=
    ⟨fun x => Option.elim x.2
      (cond x.1 (eval₂ c (a + h) P - eval₂ c a P - ∑ o, eval₂ c a (pderiv o P) * h o)
        (eval₂ c a P))
      (fun o => cond x.1 ((eval₂ c a (pderiv o P) - tt o) * h o) (tt o * h o)),
      rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  have hsum : eval₂ c (a + h) P = ∑ x, iteratedPreimage x := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option (fun subringEqColEq => iteratedPreimage (true, subringEqColEq)),
      Fintype.sum_option (fun subringEqColEq => iteratedPreimage (false, subringEqColEq)), hp1, hp2]
    simp only [hp3, hPowEqZeroLe]
    have e1 : ∑ o, eval₂ c a (pderiv o P) * h o =
        ∑ o, tt o * h o + ∑ o, (eval₂ c a (pderiv o P) - tt o) * h o := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun o _ => by ring
    linear_combination e1
  have hGBound_3 : (((κ * g : ℕ) : ℤ)) = (κ * g : ℤ) := by push_cast; ring
  have filter54 : (0 : ℤ) ≤ β := Int.natCast_nonneg β
  have hα0 : (0 : ℤ) ≤ α := Int.natCast_nonneg α
  have hball : ∀ x ∈ (Finset.univ : Finset (Bool × Option (Fin s))),
      CoeffCond_6 p Ψ α ((κ * g : ℕ) : ℤ) (j + 1) (iteratedPreimage x) := by
    rintro ⟨_ | _, _ | o⟩ _
    · rw [hp1]; exact (toAffineAux_6 _ _).1 hPa
    · rw [hp3]
      exact (toAffineAux_6 _ _).1 (hWittVector_23 (by linarith) (Ψ₁.mul (hWittVector_7 _ _ (hAddEq_45 o)) (hh₁ o)))
    · rw [hp2]; exact (toAffineAux_6 _ _).1 (hWittVector_23 (by linarith) hrem)
    · rw [hPowEqZeroLe]; exact (toAffineAux_6 _ _).1 (hWittVector_23 (by linarith) (Ψ₁.mul (hd o) (hh₁ o)))
  have hcar := redAux_15 ((κ * g : ℕ) : ℤ) _ Finset.univ iteratedPreimage hball (j + 1) (by omega) le_rfl
  have subMemL : ∀ (γ : ℤ) w, w ∈ Ψ₁.F γ → γ + α * ((j + 1 : ℕ) : ℤ) ≤ μ →
      w.coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) := by
    intro γ w hw hγ
    exact monotoneAux_93 (mul_le_mul_of_nonneg_right hγ (pow_nonneg hp _)) ((toAffineAux_6 γ w).1 hw (j + 1) le_rfl)
  have hcoefA : ∀ x, (iteratedPreimage x).coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) := by
    rintro ⟨_ | _, _ | o⟩
    · rw [hp1]
      have h0 := hAddEq_36 _ _ (hTotalDegreeLeSub P hP) (j + 1) le_rfl
      exact monotoneAux_93 (mul_le_mul_of_nonneg_right (by rw [hGBound_3]; exact h1) (pow_nonneg hp _)) h0
    · rw [hp3, httAux, WVD.wittEqCoeff, hh]
      simp [hbz o (j + 1) (by omega)]
    · rw [hp2]; exact subMemL _ _ hrem (by push_cast at h3 ⊢; linarith)
    · rw [hPowEqZeroLe]; exact subMemL _ _ (Ψ₁.mul (hd o) (hh₁ o)) (by push_cast at h2 ⊢; linarith)
  have hle : (((κ * g : ℕ) : ℤ) - α + α * ((j + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (j + 1) ≤
      μ * (p : ℤ) ^ (j + 1) :=
    mul_le_mul_of_nonneg_right (by push_cast at h2 ⊢; linarith) (pow_nonneg hp _)
  have hIteratedPreimageMembership : (∑ x, iteratedPreimage x).coeff (j + 1) - ∑ x, (iteratedPreimage x).coeff (j + 1) +
      ∑ x, (iteratedPreimage x).coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) :=
    (add_mem) (monotoneAux_93 hle hcar) (sum_mem fun x _ => hcoefA x)
  rw [sub_add_cancel] at hIteratedPreimageMembership
  rw [show b = a + h from funext hSubsemiringDepEqAdd, hsum]
  exact hIteratedPreimageMembership
omit [CharP K p] [IsScalarTower K (MvPolynomial (Fin s) K) F] in
/-- 用归纳法证明属于Ψ.F。 -/
theorem powMembership_6 (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (g : ℕ)
    (hf : ∀ i, (f i).totalDegree ≤ g) (m : ℕ) [CharP (mvPolyWittVector_2 F s m) p] (Ψ : MulSubgroups (mvPolyWittVector_2 F s m))
    (monotoneAux_93 : Monotone Ψ.F) (hc : ∀ r : K, algebraMap K (mvPolyWittVector_2 F s m) r ∈ Ψ.F 0) (κ α β τ : ℕ)
    (h0 : ∀ l, C (algebraMap _ F (X l : MvPolynomial (Fin s) K)) ∈ Ψ.F κ)
    (hM : ∀ k i l, C (algebraMapDet p f k i l) ∈ Ψ.F (τ * (p : ℤ) ^ (k + 1)))
    (hY : ∀ k l, k < m → mvPolyAux_74 m k l ∈ Ψ.F ((α * (k + 1) - β - τ : ℤ) * (p : ℤ) ^ (k + 1)))
    (hα : κ * g + β + τ ≤ α) (hβ : κ * g + τ ≤ β) :
    ∀ k < m, ∀ i, arithmeticAux_85 p f m k i ∈ Ψ.F ((α * (k + 1) - β : ℤ) * (p : ℤ) ^ (k + 1)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk i
  have hIsIntegral : (κ * g + β + τ : ℤ) ≤ α := by exact_mod_cast hα
  have hIsIntegralEqBy : (κ * g + τ : ℤ) ≤ β := by exact_mod_cast hβ
  have hk0Aux : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  have hα0 : (0 : ℤ) ≤ α := Int.natCast_nonneg α
  rw [unfoldStepEq, mvPolyEval_17]
  have hsplit : ((α * (k + 1) - β : ℤ)) * (p : ℤ) ^ (k + 1) =
      (τ : ℤ) * (p : ℤ) ^ (k + 1) + (α * (k + 1) - β - τ : ℤ) * (p : ℤ) ^ (k + 1) := by ring
  rw [hsplit]
  refine sum_mem fun l _ => Ψ.mul (hM k i l) (sub_mem (hY k l hk) ?_)
  refine evalMemPow_2 p Ψ monotoneAux_93 hc κ α β g (f l) (hf l) _ k ?_ ?_ ?_ _ ?_ ?_ ?_
  · intro l'
    rw [subsemiringDepEqCoeff, ite_eq_left_of_eq_true _ _ (eq_true (Nat.zero_le k))]
    exact h0 l'
  · intro l' n hn1 hnk
    rw [subsemiringDepEqCoeff, ite_eq_left_of_eq_true _ _ (eq_true hnk)]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hDepthEq_2 : n' < m := by omega
    have e : (wittVector_75 (K := K) p m (arithmeticAux_85 (F := F) p f m) l').coeff (n' + 1) =
        arithmeticAux_85 (F := F) p f m n' l' := by
      change (if h : n' < m then arithmeticAux_85 p f m ((⟨n', h⟩ : Fin m) : ℕ) l' else 0) = _
      simp only [hDepthEq_2, dite_true]
    rw [e]
    convert ih n' (by omega) hDepthEq_2 l' using 2
    push_cast
    ring
  · intro l' n hn
    rw [subsemiringDepEqCoeff, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  · nlinarith
  · linarith
  · linarith
end ExpSr
section Universal
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {s : ℕ}
omit [CharP K p] in
/-- 改写后证明系数恒等式。 -/
theorem coeffEqAeval_3 {A σ : Type} [CommRing A] [Algebra K A] (x : σ → WittVector p A)
    (P : MvPolynomial σ (WittVector p K)) :
    (mvPolyWittVector p K x P).coeff 0 =
      aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) := by
  change WittVector.constantCoeff (p := p) (eval₂ (WittVector.map (algebraMap K A)) x P) = _
  rw [eval₂_comp_left, aeval_def, eval₂_map]
  congr 1
omit [CharP K p] in
/-- 用外延性验证WittVector.map恒等式。 -/
theorem wittVectorEqSubfield {A B σ : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (ψ : A →ₐ[K] B) (x : σ → WittVector p A) (P : MvPolynomial σ (WittVector p K)) :
    WittVector.map (ψ : A →+* B) (mvPolyWittVector p K x P) =
      mvPolyWittVector p K (fun l => WittVector.map (ψ : A →+* B) (x l)) P := by
  change WittVector.map _ (eval₂ _ x P) = eval₂ _ _ P
  rw [eval₂_comp_left]
  congr 1
  refine RingHom.ext fun r => WittVector.ext fun n => ?_
  simp [WittVector.map_coeff]
/-- 整理多项式得和式恒等式。 -/
theorem sumEq_205 {L : Type} [Field L] [CharP L p] (n : ℕ) (d : L) (hd : d ≠ 0)
    (A J : Matrix (Fin s) (Fin s) L) (dependsOnAux_17 : A * J = d • 1) (z : Fin s → L) (i : Fin s) :
    ∑ l, (d⁻¹ * A i l) ^ p ^ n * ∑ l', J l l' ^ p ^ n * z l' = z i := by
  classical
  have key : ∀ l', ∑ l, (d⁻¹ * A i l) ^ p ^ n * J l l' ^ p ^ n = if i = l' then 1 else 0 := by
    intro l'
    have e1 : ∑ l, (d⁻¹ * A i l) ^ p ^ n * J l l' ^ p ^ n =
        (∑ l, d⁻¹ * A i l * J l l') ^ p ^ n := by
      rw [sum_pow_char_pow]
      exact Finset.sum_congr rfl fun l _ => (mul_pow _ _ _).symm
    have e2 : ∑ l, d⁻¹ * A i l * J l l' = d⁻¹ * (A * J) i l' := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e1, e2, dependsOnAux_17, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs
    · rw [mul_one, inv_mul_cancel₀ hd, one_pow]
    · rw [mul_zero, mul_zero, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  calc ∑ l, (d⁻¹ * A i l) ^ p ^ n * ∑ l', J l l' ^ p ^ n * z l'
      = ∑ l', (∑ l, (d⁻¹ * A i l) ^ p ^ n * J l l' ^ p ^ n) * z l' := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = z i := by simp [key]
/-- 用归纳法证明系数恒等式。 -/
theorem evalGtCoeff (f : Fin s → MvPolynomial (Fin s) (WittVector p K))
    {F : Type} [Field F] [Algebra (MvPolynomial (Fin s) K) F] [Algebra K F]
    [IsScalarTower K (MvPolynomial (Fin s) K) F]
    {L : Type} [Field L] [Algebra K L] (hMap_301 : F →+* L) (x : Fin s → WittVector p L)
    (mvPolyAux_1026 : ∀ a : MvPolynomial (Fin s) K, hMap_301 (algebraMap _ F a) = aeval (fun l => (x l).coeff 0) a)
    (hΔ : aeval (fun l => (x l).coeff 0) (valuationLtOne_15 p f).det ≠ 0) (m : ℕ) :
    ∀ k < m, ∀ i, eval₂ hMap_301 (fun v : Fin s × Fin m => (mvPolyWittVector p K x (f v.1)).coeff (v.2 + 1))
      (arithmeticAux_85 (F := F) p f m k i) = (x i).coeff (k + 1) := by
  classical
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  set y : Fin s × Fin m → L := fun v => (mvPolyWittVector p K x (f v.1)).coeff (v.2 + 1) with hy
  set φ : mvPolyWittVector_2 F s m →+* L := eval₂Hom hMap_301 y with hφ
  have hEqAux_44 : ∀ Q, eval₂ hMap_301 y Q = φ Q := fun Q => rfl
  have hPolyEqEval : ∀ r, φ (C r) = hMap_301 r := fun r => eval₂_C _ _ _
  have hMvPolyEqMkQ : ∀ v, φ (X v) = y v := fun v => eval₂_X _ _ _
  have hOneEq_17 : ∀ r : K, hMap_301 (algebraMap K F r) = algebraMap K L r := by
    intro r
    rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin s) K) F, mvPolyAux_1026,
      MvPolynomial.algebraMap_eq, aeval_C]
  have hmapAux : ∀ w : WittVector p K, WittVector.map φ (coeffEqSupp p K (mvPolyWittVector_2 F s m) w) = coeffEqSupp p K L w := by
    intro w
    refine WittVector.ext fun n => ?_
    rw [coeffEqSupp, coeffEqSupp, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff,
      MvPolynomial.algebraMap_apply, hPolyEqEval, hOneEq_17]
  set castAddEqEval : MvPolynomial (Fin s) K →+* L := (aeval fun l => (x l).coeff 0).toRingHom with finsuppSingle_54
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk i
  rw [hEqAux_44]
  have hagreeA : ∀ l', depSR.algIndepEqZero k (x l') =
      WittVector.map φ (depSR.algIndepEqZero k (wittVector_75 (K := K) p m (arithmeticAux_85 (F := F) p f m) l')) := by
    intro l'
    refine WittVector.ext fun n => ?_
    rw [WittVector.map_coeff, subsemiringDepEqCoeff, subsemiringDepEqCoeff]
    split_ifs with hn
    · rcases n with _ | n
      · change (x l').coeff 0 = φ (C (algebraMap _ F (X l' : MvPolynomial (Fin s) K)))
        rw [hPolyEqEval, mvPolyAux_1026, aeval_X]
      · have hnm : n < m := by omega
        change (x l').coeff (n + 1) = φ (if h : n < m then arithmeticAux_85 (F := F) p f m n l' else 0)
        simp only [hnm, ↓reduceDIte]
        rw [← hEqAux_44, ih n (by omega) hnm l']
    · rw [map_zero]
  have hL := primeArith_4 p asSumSumInduction (WittVector p K) L (Fin s) (coeffEqSupp p K L) x
  have hrestA : ∀ l, φ ((eval₂ (coeffEqSupp p K (mvPolyWittVector_2 F s m))
      (fun l' => depSR.algIndepEqZero k (wittVector_75 (K := K) p m (arithmeticAux_85 (F := F) p f m) l')) (f l)).coeff (k + 1)) =
      (eval₂ (coeffEqSupp p K L) (fun l' => depSR.algIndepEqZero k (x l')) (f l)).coeff (k + 1) := by
    intro l
    rw [← WittVector.map_coeff, eval₂_comp_left]
    congr 2
    · exact RingHom.ext hmapAux
    · funext l'
      exact (hagreeA l').symm
  have hJA : ∀ l l', (eval₂ (coeffEqSupp p K L) x (pderiv l' (f l))).coeff 0 = castAddEqEval (valuationLtOne_15 p f l l') :=
    fun l l' => coeffEqAeval_3 p x _
  have uniformPoints_2 : ∀ l, y (l, ⟨k, hk⟩) -
      (eval₂ (coeffEqSupp p K L) (fun l' => depSR.algIndepEqZero k (x l')) (f l)).coeff (k + 1) =
      ∑ l', castAddEqEval (valuationLtOne_15 p f l l') ^ p ^ (k + 1) * (x l').coeff (k + 1) := by
    intro l
    have h := hL (f l) k
    simp only [hJA] at h
    change (eval₂ (coeffEqSupp p K L) x (f l)).coeff (k + 1) - _ = _
    rw [h]
    ring
  have dependsOnAux_17 : ((valuationLtOne_15 p f).adjugate.map castAddEqEval) * ((valuationLtOne_15 p f).map castAddEqEval) = castAddEqEval (valuationLtOne_15 p f).det • 1 := by
    have h := congrArg (RingHom.mapMatrix castAddEqEval) (Matrix.adjugate_mul (valuationLtOne_15 p f))
    rw [map_mul] at h
    refine h.trans ?_
    ext a b
    by_cases hab : a = b <;> simp [hab]
  rw [unfoldStepEq, mvPolyEval_17, map_sum]
  have htermA : ∀ l, φ (C (algebraMapDet p f k i l) * (mvPolyAux_74 m k l -
      (eval₂ (coeffEqSupp p K (mvPolyWittVector_2 F s m))
        (fun l' => depSR.algIndepEqZero k (wittVector_75 (K := K) p m (arithmeticAux_85 (F := F) p f m) l'))
        (f l)).coeff (k + 1))) =
      ((castAddEqEval (valuationLtOne_15 p f).det)⁻¹ * ((valuationLtOne_15 p f).adjugate.map castAddEqEval) i l) ^ p ^ (k + 1) *
        ∑ l', ((valuationLtOne_15 p f).map castAddEqEval) l l' ^ p ^ (k + 1) * (x l').coeff (k + 1) := by
    intro l
    rw [map_mul, map_sub, hrestA, hPolyEqEval, mvPolyAux_74]
    simp only [hk, ↓reduceDIte]
    rw [hMvPolyEqMkQ, uniformPoints_2, algebraMapDet, map_pow, map_mul, map_inv₀, mvPolyAux_1026, mvPolyAux_1026]
    rfl
  simp only [htermA]
  exact sumEq_205 p (k + 1) _ hΔ _ _ dependsOnAux_17 _ i
/-- 逐点定义specCommRingCat。 -/
def specCommRingCat (s : ℕ) : Fin s → WittVector p (MvPolynomial (Fin s × ℕ) K) :=
  fun l => WittVector.mk p fun n => X (l, n)
/-- 用归纳法证明该结论。 -/
theorem letIAux_6 (f : Fin s → MvPolynomial (Fin s) (WittVector p K))
    (hΔ : (valuationLtOne_15 p f).det ≠ 0) (m : ℕ) (k : ℕ) (hk : k < m) (i : Fin s) :
    letI U := MvPolynomial (Fin s × ℕ) K
    letI F := FractionRing (MvPolynomial (Fin s) K)
    letI L := FractionRing U
    letI ι₀ : MvPolynomial (Fin s) K →+* L :=
      (algebraMap U L).comp (rename fun l : Fin s => (l, 0)).toRingHom
    ∃ hι : Function.Injective ι₀,
      eval₂ (IsFractionRing.lift hι) (fun v : Fin s × Fin m =>
          algebraMap U L ((mvPolyWittVector p K (specCommRingCat p s) (f v.1)).coeff (v.2 + 1)))
        (arithmeticAux_85 (F := F) p f m k i) = algebraMap U L (X (i, k + 1)) := by
  classical
  have hEval4 : Function.Injective (rename fun l : Fin s => ((l, 0) : Fin s × ℕ) :
      MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin s × ℕ) K) :=
    rename_injective _ fun a b h => by simpa using congrArg Prod.fst h
  have hι : Function.Injective ((algebraMap (MvPolynomial (Fin s × ℕ) K)
      (FractionRing (MvPolynomial (Fin s × ℕ) K))).comp
      (rename fun l : Fin s => ((l, 0) : Fin s × ℕ)).toRingHom) :=
    (IsFractionRing.injective _ _).comp hEval4
  refine ⟨hι, ?_⟩
  set U := MvPolynomial (Fin s × ℕ) K
  set L := FractionRing U
  let periodPairWeierstrassP_2 : Fin s → WittVector p L := fun l => WittVector.map (algebraMap U L) (specCommRingCat p s l)
  have hx0 : ∀ l, (periodPairWeierstrassP_2 l).coeff 0 = algebraMap U L (X (l, 0)) := fun l => by
    simp [periodPairWeierstrassP_2, specCommRingCat, WittVector.map_coeff]
  have htRank : ∀ a : MvPolynomial (Fin s) K, aeval (fun l => (periodPairWeierstrassP_2 l).coeff 0) a =
      algebraMap U L (rename (fun l : Fin s => ((l, 0) : Fin s × ℕ)) a) := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C r => rw [aeval_C, rename_C, IsScalarTower.algebraMap_apply K U L]; rfl
    | add a b ha hb => simp [ha, hb]
    | mul_X a l ha =>
      simp only [map_mul, aeval_X, rename_X]
      rw [ha, hx0]
  have mvPolyAux_1026 : ∀ a : MvPolynomial (Fin s) K,
      IsFractionRing.lift hι (algebraMap _ (FractionRing (MvPolynomial (Fin s) K)) a) =
      aeval (fun l => (periodPairWeierstrassP_2 l).coeff 0) a := by
    intro a
    rw [IsFractionRing.lift_algebraMap, htRank]
    rfl
  have hValueNeZero_15 : aeval (fun l => (periodPairWeierstrassP_2 l).coeff 0) (valuationLtOne_15 p f).det ≠ 0 := by
    rw [← mvPolyAux_1026]
    exact fun h => hΔ ((injective_iff_map_eq_zero
      (algebraMap _ (FractionRing (MvPolynomial (Fin s) K)))).1
      (IsFractionRing.injective _ _) _ ((map_eq_zero _).1 h))
  have hy : (fun v : Fin s × Fin m =>
      algebraMap U L ((mvPolyWittVector p K (specCommRingCat p s) (f v.1)).coeff (v.2 + 1)))
      = fun v => (mvPolyWittVector p K periodPairWeierstrassP_2 (f v.1)).coeff (v.2 + 1) := by
    funext v
    change _ = (mvPolyWittVector p K (fun l => WittVector.map ((IsScalarTower.toAlgHom K U L : U →ₐ[K] L) :
      U →+* L) (specCommRingCat p s l)) (f v.1)).coeff _
    rw [← wittVectorEqSubfield, WittVector.map_coeff]
    rfl
  rw [hy, evalGtCoeff p f _ periodPairWeierstrassP_2 mvPolyAux_1026 hValueNeZero_15 m k hk i]
  change (WittVector.map (algebraMap U L) (specCommRingCat p s i)).coeff (k + 1) = _
  rw [WittVector.map_coeff]
  rfl
end Universal
end Arithmetic.V.SubIffFam.AdjugateFilterNeTheory
end
end
end

/- P.M01435 -/
/- 构造维特坐标上的辅助多项式并估计其消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.submoduleMatrix.Core (rowAux)
open Arithmetic.V.SubIffFam.PrimeCharPCond_9
section Key
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
  [DecidableEq ι]
/-- 按条件分段定义mvPolyElimInr_7。 -/
private def mvPolyElimInr_7 (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p K)) (x : Pt p ι Ω)
    (v : inrE fun _ : ι => m + 1) : MvPolynomial (inrE fun _ : ι => m + 1) Ω :=
  if v.1.1 ∈ T then X v - C (coeffAux_4 (m := m) x v)
  else mvPolyElimInr_3 T x (expAux_29 (m := m) ρ v.1.1 v.1.2)
omit [Fact p.Prime] in
/-- 用归纳法证明系数恒等式。 -/
private theorem evalEqAdd_2 (T : Finset ι) (x : Pt p ι Ω) (q : MatCoeffCarrier K (m + 1) ι) :
    eval (coeffAux_4 x) (mvPolyElimInr_3 T x q) = ev K (fun _ : ι => m + 1) x q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [mvPolyElimInr_3, ev, MvPolynomial.algebraMap_apply]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a v ha =>
    simp only [map_mul, ha]
    congr 1
    simp only [mvPolyElimInr_3, ev, aeval_X]
    split_ifs <;> simp [coeffAux_4]
omit [Fact p.Prime] in
/-- 由aeval_X推出mvPolyElimInr_3恒等式。 -/
private theorem aevalX_3 (T : Finset ι) (x : Pt p ι Ω) (u : inrE fun _ : ι => m + 1) :
    mvPolyElimInr_3 (K := K) T x (X u) = if u.1.1 ∈ T then C (coeffAux_4 x u) else X u :=
  aeval_X _ _
omit [Fact p.Prime] in
/-- 用归纳法证明pderiv为零。 -/
private theorem pderivEqZero_9 (T : Finset ι) (x : Pt p ι Ω)
    (q : MatCoeffCarrier K (m + 1) ι) {w : inrE fun _ : ι => m + 1} (hw : w.1.1 ∈ T) :
    pderiv w (mvPolyElimInr_3 T x q) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [mvPolyElimInr_3, MvPolynomial.algebraMap_apply]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | mul_X a u ha =>
    rw [map_mul, Derivation.leibniz, ha, smul_zero, add_zero, aevalX_3]
    split_ifs with hu
    · simp
    · have : u ≠ w := fun h => hu (h ▸ hw)
      simp [pderiv_X, this.symm]
omit [Fact p.Prime] in
/-- 用归纳法证明pderiv恒等式。 -/
private theorem pderivEq_11 (T : Finset ι) (x : Pt p ι Ω)
    (q : MatCoeffCarrier K (m + 1) ι) {w : inrE fun _ : ι => m + 1} (hw : w.1.1 ∉ T) :
    pderiv w (mvPolyElimInr_3 T x q) = mvPolyElimInr_3 T x (pderiv w q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [mvPolyElimInr_3, MvPolynomial.algebraMap_apply]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a u ha =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, ha, map_add, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul, aevalX_3]
    congr 1
    rw [pderiv_X]
    by_cases huw : u = w
    · subst huw
      simp [hw]
    · rw [Pi.single_eq_of_ne huw, map_zero]
      split_ifs
      · simp
      · rw [pderiv_X, Pi.single_eq_of_ne huw]
omit [DecidableEq ι] in
/-- 逐点验证系数恒等式。 -/
private theorem coeffEq_44 {S : Type} [CommRing S] [Algebra K S] {y y' : Pt p ι S} {j : ℕ}
    (h : ∀ l, ∀ j' ≤ j, (y l).coeff j' = (y' l).coeff j') (F : MvPolynomial ι (WittVector p K)) :
    (mvPolyWittVector p K y F).coeff j = (mvPolyWittVector p K y' F).coeff j := by
  have key : WittVector.truncate (p := p) (j + 1) (mvPolyWittVector p K y F) =
      WittVector.truncate (j + 1) (mvPolyWittVector p K y' F) := by
    simp only [mvPolyWittVector, coe_eval₂Hom]
    rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
    congr 1
    funext l
    exact TruncatedWittVector.ext fun i => by
      simp [WittVector.coeff_truncate, h l i (Nat.lt_succ_iff.1 i.2)]
  have := congrArg (fun w => w.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
  simpa only [WittVector.coeff_truncate] using this
omit [DecidableEq ι] in
/-- 用归纳法证明pderiv为零。 -/
private theorem pderivExp (ρ : ι → MvPolynomial ι (WittVector p K)) (i : ι)
    {j : ℕ} (w : inrE fun _ : ι => m + 1) (h : j < w.1.2) :
    pderiv w (expAux_29 (m := m) ρ i j) = 0 := by
  classical
  set ψ : MatCoeffCarrier K (m + 1) ι →ₐ[K] MatCoeffCarrier K (m + 1) ι := aeval fun u => if u = w then 0 else X u
  have hψ : ∀ q, pderiv w (ψ q) = 0 := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [ψ]
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | mul_X a u ha =>
      rw [map_mul, Derivation.leibniz, ha, smul_zero, add_zero]
      simp only [ψ, aeval_X]
      split_ifs with hu
      · simp
      · simp [pderiv_X, Pi.single_eq_of_ne hu]
  have hfix : ψ (expAux_29 (m := m) ρ i j) = expAux_29 (m := m) ρ i j := by
    have e1 : ψ (expAux_29 (m := m) ρ i j) = (WittVector.map ψ.toRingHom
        (mvPolyWittVector p K (aevalId p (fun _ : ι => m + 1) K) (ρ i))).coeff j := by
      rw [WittVector.map_coeff]; rfl
    have e2 : WittVector.map ψ.toRingHom (mvPolyWittVector p K (aevalId p (fun _ : ι => m + 1) K) (ρ i)) =
        mvPolyWittVector p K (fun l => WittVector.map ψ.toRingHom (aevalId p (fun _ : ι => m + 1) K l))
          (ρ i) := by
      simp only [mvPolyWittVector, coe_eval₂Hom]
      rw [MvPolynomial.eval₂_comp_left]
      congr 1
      refine RingHom.ext fun c => WittVector.ext fun n => ?_
      simp only [RingHom.comp_apply, WittVector.map_coeff]
      exact ψ.commutes _
    rw [e1, e2, expAux_29]
    refine coeffEq_44 (fun l j' hj' => ?_) _
    rw [WittVector.map_coeff]
    simp only [aevalId, WittVector.coeff_mk]
    split_ifs with h1
    · change ψ (X _) = X _
      simp only [ψ]
      erw [aeval_X]
      rw [ite_eq_right]
      intro heq
      have := congrArg (fun v : inrE (fun _ : ι => m + 1) => v.1.2) heq
      simp only at this
      omega
    · simp
  rw [← hfix, hψ]
/-- 分情形证明系数非零。 -/
private theorem matrixNeZero_31 [CharP K p] [Fintype ι] [Fintype (inrE fun _ : ι => m + 1)]
    [DecidableEq (inrE fun _ : ι => m + 1)] (wittVector_118 : PrimeCharPCond_39)
    (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p K))
    (x : Pt p ι Ω)
    (hEt : AevalPderivCond T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0)) :
    (Matrix.of fun v w : inrE (fun _ : ι => m + 1) =>
      eval (coeffAux_4 x) (pderiv w (mvPolyElimInr_7 T ρ x v))).det ≠ 0 := by
  set M := Matrix.of fun v w : (inrE fun _ : ι => m + 1) =>
    eval (coeffAux_4 x) (pderiv w (mvPolyElimInr_7 T ρ x v)) with hM
  have pderiv11 : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have hT : ∀ v w : (inrE fun _ : ι => m + 1), v.1.1 ∈ T → M v w = if v = w then 1 else 0 := by
    intro v w hvAux
    simp [hM, mvPolyElimInr_7, hvAux, pderiv_X, Pi.single_apply]
  have hN : ∀ v w : (inrE fun _ : ι => m + 1), v.1.1 ∉ T → M v w = if w.1.1 ∈ T then 0 else
      ev K (fun _ : ι => m + 1) x (pderiv w (expAux_29 (m := m) ρ v.1.1 v.1.2)) := by
    intro v w hvAux
    simp only [hM, Matrix.of_apply, mvPolyElimInr_7, ite_eq_right hvAux]
    split_ifs with hw
    · rw [pderivEqZero_9 T x _ hw, map_zero]
    · rw [pderivEq_11 T x _ hw, evalEqAdd_2]
  let b : (inrE fun _ : ι => m + 1) → ℕ := fun v => 2 * (m - v.1.2) + if v.1.1 ∈ T then 1 else 0
  have hlev : ∀ v : (inrE fun _ : ι => m + 1), v.1.2 ≤ m := fun v => Nat.lt_succ_iff.1 v.2
  have hbt : M.BlockTriangular b := by
    intro v w hvw
    by_cases hvAux : v.1.1 ∈ T
    · rw [hT v w hvAux, ite_eq_right]
      rintro rfl
      exact lt_irrefl _ hvw
    · rw [hN v w hvAux]
      split_ifs with hw
      · rfl
      · have : v.1.2 < w.1.2 := by
          simp only [b, ite_eq_right hvAux, ite_eq_right hw] at hvw
          have := hlev v; have := hlev w
          omega
        rw [pderivExp ρ v.1.1 w this, map_zero]
  rw [hbt.det, Finset.prod_ne_zero_iff]
  intro k hk
  let matrixFderiv : Matrix {l // l ∉ T} {l // l ∉ T} Ω := Matrix.of fun i l =>
    aeval (fun l => (x l).coeff 0) (pderiv l.1 ((ρ i.1).map WittVector.constantCoeff))
  have reflAux_10 : matrixFderiv.det ≠ 0 := by
    intro h0
    obtain ⟨u, hu, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hu
    have := hEt.2 (fun l => if h : l ∈ T then 0 else u ⟨l, h⟩) (fun l hl => by simp [hl])
      (fun i hi => by
        have e := congrFun hu0 ⟨i, hi⟩
        simp only [Matrix.mulVec, dotProduct, matrixFderiv, Matrix.of_apply, Pi.zero_apply] at e
        rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
        rw [Finset.sum_eq_zero (fun l _ => by simp [l.2]), zero_add, ← e]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp [l.2, mul_comm])
    funext l
    simpa [l.2] using congrFun this l.1
  obtain ⟨v₀, -, rfl⟩ := Finset.mem_image.1 hk
  have hb : ∀ v, b v = b v₀ → (v.1.1 ∈ T ↔ v₀.1.1 ∈ T) ∧ v.1.2 = v₀.1.2 := by
    intro v hvAux
    have h1 := hlev v
    have h2 := hlev v₀
    simp only [b] at hvAux
    by_cases h : v.1.1 ∈ T <;> by_cases h' : v₀.1.1 ∈ T <;> simp [h, h'] at hvAux ⊢ <;> omega
  by_cases h₀ : v₀.1.1 ∈ T
  · have h1 : M.toSquareBlock b (b v₀) = 1 := by
      ext v w
      simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.one_apply,
        hT _ _ ((hb v.1 v.2).1.2 h₀), Subtype.ext_iff]
    rw [h1, Matrix.det_one]
    exact one_ne_zero
  · set L := v₀.1.2
    have hL : L < m + 1 := v₀.2
    have hvAux : ∀ v : {a // b a = b v₀}, v.1.1.1 ∉ T ∧ v.1.1.2 = L := fun v =>
      ⟨fun h => h₀ ((hb v.1 v.2).1.1 h), (hb v.1 v.2).2⟩
    have hbl : ∀ l : ι, l ∉ T → b ⟨(l, L), hL⟩ = b v₀ := by
      intro l hl
      simp [b, hl, h₀, L]
    let e : {a // b a = b v₀} ≃ {l // l ∉ T} :=
      { toFun := fun v => ⟨v.1.1.1, (hvAux v).1⟩
        invFun := fun l => ⟨⟨(l.1, L), hL⟩, hbl l.1 l.2⟩
        left_inv := fun v => Subtype.ext (Subtype.ext (Prod.ext rfl (hvAux v).2.symm))
        right_inv := fun l => rfl }
    have : ExpChar Ω p := ExpChar.prime (Fact.out)
    have hq : M.toSquareBlock b (b v₀) = (matrixFderiv.map (iterateFrobenius Ω p L)).submatrix e e := by
      ext v w
      simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.submatrix_apply,
        Matrix.map_apply, iterateFrobenius_def]
      rw [hN v.1 w.1 (hvAux v).1, ite_eq_right (hvAux w).1]
      obtain ⟨⟨⟨i, j⟩, hj⟩, hvb⟩ := v
      obtain ⟨⟨⟨l, j'⟩, hj'⟩, hwb⟩ := w
      obtain rfl : j = L := (hvAux ⟨_, hvb⟩).2
      obtain rfl : j' = L := (hvAux ⟨_, hwb⟩).2
      exact wittVector_118 p m K Ω ι ρ x i l _ hj
    rw [hq, Matrix.det_submatrix_equiv_self,
      show matrixFderiv.map (iterateFrobenius Ω p L) = (iterateFrobenius Ω p L).mapMatrix matrixFderiv from rfl,
      ← RingHom.map_det]
    exact fun h => reflAux_10 ((iterateFrobenius Ω p L).injective (by rw [h, map_zero]))
omit [DecidableEq ι] in
set_option maxHeartbeats 800000 in
/-- 用归纳法证明所需的s存在。 -/
private theorem existsMvPolySupported [CharP K p] [Fintype ι] (wittVector_118 : PrimeCharPCond_39)
    (wittVector_117 : PrimeInjectiveCond_2) (T : Finset ι)
    (ρ : ι → MvPolynomial ι (WittVector p K)) (x : Pt p ι Ω)
    (hEqAux : ∀ i ∉ T, rowAux (m + 1) (mvPolyWittVector p K x (ρ i)) 0)
    (hEt : AevalPderivCond T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0))
    (hInj : Function.Injective (ev K (fun _ : T => m + 1) fun l => x l))
    (f : MatCoeffCarrier K (m + 1) ι) (hf : ev K (fun _ : ι => m + 1) x f = 0) :
    ∃ s : MatCoeffCarrier K (m + 1) ι, ev K (fun _ : ι => m + 1) x s ≠ 0 ∧ s * f ∈ Ideal.span
      {g | ∃ i ∉ T, ∃ j < m + 1,
        g = (mvPolyWittVector p K (aevalId p (fun _ : ι => m + 1) K) (ρ i)).coeff j} := by
  classical
  set V := inrE fun _ : ι => m + 1
  have : Fintype V := Fintype.ofInjective (fun v : V => (v.1.1, (⟨v.1.2, v.2⟩ : Fin (m + 1))))
    (fun v w h => by
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      exact Subtype.ext (Prod.ext h.1 h.2))
  set G := {g | ∃ i ∉ T, ∃ j < m + 1,
    g = (mvPolyWittVector p K (aevalId p (fun _ : ι => m + 1) K) (ρ i)).coeff j}
  obtain ⟨s₀, hs₀, hmul⟩ := mulMemIdeal (mvPolyElimInr_7 (m := m) T ρ x) (coeffAux_4 x)
    (fun v => by
      unfold mvPolyElimInr_7
      split_ifs with h
      · simp
      · rw [evalEqAdd_2, expAux_29, aevalEqEqCoeff x (ρ v.1.1) v.2]
        simpa using hEqAux v.1.1 h v.1.2 v.2)
    (matrixNeZero_31 wittVector_118 T ρ x hEt)
  set σ : MvPolynomial V Ω →ₐ[Ω] MvPolynomial V Ω :=
    aeval fun v => if v.1.1 ∈ T then C (coeffAux_4 (m := m) x v) else X v
  have hWittVector_2 : ∀ q : MatCoeffCarrier K (m + 1) ι, σ (mvPolyElimInr_3 T x q) = mvPolyElimInr_3 T x q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [mvPolyElimInr_3, MvPolynomial.algebraMap_apply, σ]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a v ha =>
      simp only [map_mul, ha]
      congr 1
      simp only [mvPolyElimInr_3, aeval_X, σ]
      split_ifs with h <;> simp [h]
  have hEvalEq_18 : ∀ q, eval (coeffAux_4 x) (σ q) = eval (coeffAux_4 x) q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [σ]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a v ha =>
      simp only [map_mul, ha]
      congr 1
      simp only [aeval_X, σ]
      split_ifs <;> simp
  refine wittVector_117 p m K Ω ι T x hInj G f (σ s₀) (by rwa [hEvalEq_18]) ?_
  have h1 := hmul (mvPolyElimInr_3 T x f) (by rw [evalEqAdd_2, hf])
  have h2 : σ (s₀ * mvPolyElimInr_3 T x f) ∈ Ideal.map σ (Ideal.span (Set.range
      (mvPolyElimInr_7 (m := m) T ρ x))) := Ideal.mem_map_of_mem _ h1
  rw [map_mul, hWittVector_2, Ideal.map_span] at h2
  refine (Ideal.span_le.2 ?_) h2
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  unfold mvPolyElimInr_7
  split_ifs with h
  · simp [σ, h]
  · rw [hWittVector_2]
    exact Ideal.subset_span ⟨_, ⟨v.1.1, h, v.1.2, v.2, rfl⟩, rfl⟩
end Key
/-- 用外延性验证ArithCondCond_9。 -/
theorem charPCharPOfInjectiveAlgebraMap_2 : ArithCondCond_9 := by
  intro wittVector_118 wittVector_117 ihxAux_2 p _ m K Ω ι κ _ _ _ _ _ _ T ρ x J hEqAux hEt hInj hSubmodCompletionWitt t
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set ρ' : ι → MvPolynomial ι (WittVector p Ω) :=
    fun i => (ρ i).map (WittVector.map (algebraMap K Ω)) with hLamBd4
  have hcc : (WittVector.constantCoeff).comp (WittVector.map (algebraMap K Ω)) =
      (algebraMap K Ω).comp (WittVector.constantCoeff : WittVector p K →+* K) := by
    ext w
    simp [WittVector.map_coeff]
  have e : ∀ i, (ρ' i).map WittVector.constantCoeff =
      ((ρ i).map WittVector.constantCoeff).map (algebraMap K Ω) := by
    intro i
    simp only [ρ', MvPolynomial.map_map, hcc]
  have h1 : ∀ i ∉ T, rowAux (m + 1) (eval x (ρ' i)) 0 := fun i hi => by
    simpa [ρ', mvPolyWittVector, MvPolynomial.eval_map] using hEqAux i hi
  have h2 : AevalPderivCond T (fun i => (ρ' i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) := by
    refine ⟨fun i hi => ?_, fun v hvAux hkerAux => hEt.2 v hvAux fun i hi => ?_⟩
    · dsimp only
      rw [e, MvPolynomial.aeval_map_algebraMap]
      exact hEt.1 i hi
    · have := hkerAux i hi
      simpa [e, MvPolynomial.pderiv_map, MvPolynomial.aeval_map_algebraMap] using this
  have h3 : ∀ i ∉ T, ∀ k, ∑ l, (eval x (pderiv l (ρ' i))).coeff 0 * J l k = 0 := fun i hi k => by
    simpa [ρ', MvPolynomial.pderiv_map, MvPolynomial.eval_map, mvPolyWittVector] using hSubmodCompletionWitt i hi k
  obtain ⟨x', hgateAux, hAb⟩ := ihxAux_2 p m t Ω ι κ T ρ' x J h1 h2 h3
  refine ⟨x', hgateAux, fun f hf => ?_⟩
  obtain ⟨s, hs, hsfImpl⟩ := existsMvPolySupported wittVector_118 wittVector_117 T ρ x hEqAux hEt hInj f hf
  have hle : Ideal.span {g | ∃ i ∉ T, ∃ j < m + 1,
      g = (mvPolyWittVector p K (aevalId p (fun _ : ι => m + 1) K) (ρ i)).coeff j} ≤
      (idealAux_11 (p := p) (m := m) t).comap (ev K (fun _ : ι => m + 1) x').toRingHom := by
    rw [Ideal.span_le]
    rintro g ⟨i, hi, j, hj, rfl⟩
    change HermiteH p m t (ev K (fun _ : ι => m + 1) x' _)
    rw [aevalEqEqCoeff x' (ρ i) hj]
    have := hAb i hi j (by omega)
    convert this using 2
    simp only [ρ', mvPolyWittVector, coe_eval₂Hom, MvPolynomial.eval₂_map]
    congr 1
  have hmem : HermiteH p m t (ev K (fun _ : ι => m + 1) x' (s * f)) := hle hsfImpl
  rw [map_mul] at hmem
  refine HermiteH.aAux ?_ hmem
  rw [constantCoeffEqAdd_2 hgateAux]
  exact hs
end Arithmetic.V.SubIffFam
end
end
end

/- P.M28179 -/
/- 构造维特坐标上的辅助多项式并估计其消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
section Weight
variable {σ τ S : Type} [CommRing S] (wt : σ → ℕ)
/-- 要求Finsupp.weight的上界。 -/
private def SupportFinsuppCond_2 (n : ℕ) (P : MvPolynomial σ S) : Prop :=
  ∀ a ∈ P.support, n ≤ Finsupp.weight wt a
/-- 化简后证明SupportFinsuppCond_2。 -/
private lemma mvPolyAux_413 (n : ℕ) : SupportFinsuppCond_2 wt n (0 : MvPolynomial σ S) := by
  simp [SupportFinsuppCond_2]
/-- 由ha推出SupportFinsuppCond_2。 -/
private lemma memUnionSupportAdd_2 {n : ℕ} {P Q : MvPolynomial σ S} (hP : SupportFinsuppCond_2 wt n P)
    (hQ : SupportFinsuppCond_2 wt n Q) : SupportFinsuppCond_2 wt n (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.1 (support_add ha) with h | h
  exacts [hP a h, hQ a h]
/-- 由ha推出SupportFinsuppCond_2。 -/
private lemma arithmeticAux_173 {n n' : ℕ} (h : n ≤ n') {P : MvPolynomial σ S}
    (hP : SupportFinsuppCond_2 wt n' P) : SupportFinsuppCond_2 wt n P :=
  fun a ha => h.trans (hP a ha)
/-- 改写后证明SupportFinsuppCond_2。 -/
private lemma memAddSupportMul_2 {n n' : ℕ} {P Q : MvPolynomial σ S} (hP : SupportFinsuppCond_2 wt n P)
    (hQ : SupportFinsuppCond_2 wt n' Q) : SupportFinsuppCond_2 wt (n + n') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul P Q ha)
  rw [map_add]
  exact Nat.add_le_add (hP b hb) (hQ c hc)
/-- 用归纳法证明SupportFinsuppCond_2。 -/
private lemma sumMembership_34 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ S) {n : ℕ}
    (h : ∀ i ∈ s, SupportFinsuppCond_2 wt n (f i)) : SupportFinsuppCond_2 wt n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvPolyAux_413 wt n
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact memUnionSupportAdd_2 wt (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
/-- 由ha推出SupportFinsuppCond_2。 -/
private lemma memSupportIff {n : ℕ} {P : MvPolynomial σ S}
    (h : IsWeightedHomogeneous wt P n) : SupportFinsuppCond_2 wt n P :=
  fun _ ha => (h (mem_support_iff.1 ha)).ge
/-- 用反证法证明wt为零。 -/
private lemma weightedHomogComponentEqZero {n : ℕ} {P : MvPolynomial σ S} (h : SupportFinsuppCond_2 wt (n + 1) P) :
    weightedHomogeneousComponent wt n P = 0 := by
  classical
  ext d
  by_cases hd : Finsupp.weight wt d = n
  · have hP : P.coeff d = 0 := by
      by_contra hNeA
      have := h d (mem_support_iff.2 hNeA)
      omega
    simp [coeff_weightedHomogeneousComponent, hd, hP]
  · simp [coeff_weightedHomogeneousComponent, hd]
/-- 要求wt等条件同时成立。 -/
private def PrimeAlgNumbersPadicAlgClMul (n : ℕ) (P Q : MvPolynomial σ S) : Prop :=
  IsWeightedHomogeneous wt Q n ∧ SupportFinsuppCond_2 wt (n + 1) (P - Q)
/-- 化简后证明SupportFinsuppCond_2。 -/
private lemma PrimeAlgNumbersPadicAlgClMul.evalEqZero3 {n : ℕ} {P Q : MvPolynomial σ S} (h : PrimeAlgNumbersPadicAlgClMul wt n P Q) :
    SupportFinsuppCond_2 wt n P := by
  have := memUnionSupportAdd_2 wt (memSupportIff wt h.1) (arithmeticAux_173 wt n.le_succ h.2)
  simpa using this
/-- 由整数约束推出wt。 -/
private lemma PrimeAlgNumbersPadicAlgClMul.mul {n n' : ℕ} {P Q P' Q' : MvPolynomial σ S} (h : PrimeAlgNumbersPadicAlgClMul wt n P Q)
    (h' : PrimeAlgNumbersPadicAlgClMul wt n' P' Q') : PrimeAlgNumbersPadicAlgClMul wt (n + n') (P * P') (Q * Q') := by
  refine ⟨h.1.mul h'.1, ?_⟩
  have e : P * P' - Q * Q' = (P - Q) * P' + Q * (P' - Q') := by ring
  rw [e]
  refine memUnionSupportAdd_2 wt ?_ ?_
  · exact arithmeticAux_173 wt (by omega) (memAddSupportMul_2 wt h.2 (h'.evalEqZero3 wt))
  · exact arithmeticAux_173 wt (by omega) (memAddSupportMul_2 wt (memSupportIff wt h.1) h'.2)
/-- 用归纳法证明wt。 -/
private lemma PrimeAlgNumbersPadicAlgClMul.pow {n : ℕ} {P Q : MvPolynomial σ S} (h : PrimeAlgNumbersPadicAlgClMul wt n P Q) (k : ℕ) :
    PrimeAlgNumbersPadicAlgClMul wt (k * n) (P ^ k) (Q ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero, zero_mul]
    exact ⟨isWeightedHomogeneous_one S wt, by rw [sub_self]; exact mvPolyAux_413 wt _⟩
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact ih.mul wt h
variable (maxAbsoluteValue : τ → ℕ)
/-- 用归纳法证明maxAbsoluteValue。 -/
private lemma finsuppWeight_12 (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, PrimeAlgNumbersPadicAlgClMul maxAbsoluteValue (wt v) (f (X v)) (g (X v))) (a : σ →₀ ℕ) (c : S) :
    PrimeAlgNumbersPadicAlgClMul maxAbsoluteValue (Finsupp.weight wt a) (f (monomial a c)) (g (monomial a c)) := by
  induction a using Finsupp.induction with
  | zero =>
    simp only [map_zero, monomial_zero', algHom_C, algebraMap_eq]
    exact ⟨isWeightedHomogeneous_C maxAbsoluteValue c, by rw [sub_self]; exact mvPolyAux_413 maxAbsoluteValue _⟩
  | single_add v k a _ _ ih =>
    rw [monomial_single_add, map_mul, map_mul, map_pow, map_pow, map_add, Finsupp.weight_single,
      smul_eq_mul]
    exact ((hX v).pow maxAbsoluteValue k).mul maxAbsoluteValue ih
/-- 整理多项式得SupportFinsuppCond_2等条件同时成立。 -/
private lemma monomialEqWeightedHomog (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, PrimeAlgNumbersPadicAlgClMul maxAbsoluteValue (wt v) (f (X v)) (g (X v))) {n : ℕ} (a : σ →₀ ℕ) (c : S)
    (ha : n ≤ Finsupp.weight wt a) :
    SupportFinsuppCond_2 maxAbsoluteValue n (f (monomial a c)) ∧ weightedHomogeneousComponent maxAbsoluteValue n (f (monomial a c)) =
      g (weightedHomogeneousComponent wt n (monomial a c)) := by
  classical
  have hc := finsuppWeight_12 wt maxAbsoluteValue f g hX a c
  refine ⟨arithmeticAux_173 maxAbsoluteValue ha (hc.evalEqZero3 maxAbsoluteValue), ?_⟩
  rcases ha.eq_or_lt with h | h
  · rw [weightedHomogeneousComponent_eq_self (isWeightedHomogeneous_monomial wt a c h.symm)]
    rw [← h] at hc
    have e : f (monomial a c) = g (monomial a c) + (f (monomial a c) - g (monomial a c)) := by
      ring
    rw [e, map_add, weightedHomogeneousComponent_eq_self hc.1, weightedHomogComponentEqZero maxAbsoluteValue hc.2,
      (add_zero)]
  · rw [weightedHomogeneousComponent_of_mem
      ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_monomial wt a c rfl)),
]
    simp only [h.ne, ↓reduceIte, map_zero]
    exact weightedHomogComponentEqZero maxAbsoluteValue (arithmeticAux_173 maxAbsoluteValue h (hc.evalEqZero3 maxAbsoluteValue))
/-- 改写后证明SupportFinsuppCond_2等条件同时成立。 -/
private lemma weightedHomogComponentAux (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, PrimeAlgNumbersPadicAlgClMul maxAbsoluteValue (wt v) (f (X v)) (g (X v))) {n : ℕ} {P : MvPolynomial σ S}
    (hP : SupportFinsuppCond_2 wt n P) :
    SupportFinsuppCond_2 maxAbsoluteValue n (f P) ∧
      weightedHomogeneousComponent maxAbsoluteValue n (f P) = g (weightedHomogeneousComponent wt n P) := by
  classical
  rw [P.as_sum]
  simp only [map_sum]
  exact ⟨sumMembership_34 maxAbsoluteValue _ _ fun a ha => (monomialEqWeightedHomog wt maxAbsoluteValue f g hX a _ (hP a ha)).1,
    Finset.sum_congr rfl fun a ha => (monomialEqWeightedHomog wt maxAbsoluteValue f g hX a _ (hP a ha)).2⟩
end Weight
/-- 用外延性验证系数恒等式。 -/
private lemma coeffEq_34 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (n : ℕ)
    (A B B' : WittVector p R) (h : ∀ i < n, B.coeff i = B'.coeff i) (j : ℕ) (hj : j < n) :
    (A + B).coeff j = (A + B').coeff j := by
  have hB : WittVector.truncate n B = WittVector.truncate n B' := by
    ext i
    simp only [WittVector.coeff_truncate]
    exact h i i.2
  have e : WittVector.truncate n (A + B) = WittVector.truncate n (A + B') := by
    rw [map_add, map_add, hB]
  have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) e
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this
/-- 用外延性验证系数恒等式。 -/
private lemma wittVectorEqCoeff_20 {p : ℕ} [Fact p.Prime] {m : ℕ} {S ι κ : Type} [CommRing S]
    (x : Pt p ι S) (x' : Pt p ι (psIdl S fun _ : κ => m + 1))
    (φ : psIdl S (fun _ : ι => m + 1) →+* psIdl S fun _ : κ => m + 1) (hC : ∀ s, φ (C s) = C s)
    (hXv : ∀ v : inrE (fun _ : ι => m + 1),
      φ (X v) = (x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2)
    (l : ι) (j : ℕ) (hj : j < m + 1) :
    (WittVector.map φ (WittVector.map C (x l) + aevalId p (fun _ : ι => m + 1) S l)).coeff j =
      (x' l).coeff j := by
  have hA : WittVector.map φ (WittVector.map C (x l)) = WittVector.map C (x l) :=
    WittVector.ext fun n => by simp [WittVector.map_coeff, hC]
  have e : x' l = WittVector.map C (x l) + (x' l - WittVector.map C (x l)) := by ring
  rw [map_add, hA, e]
  refine coeffEq_34 (m + 1) _ _ _ (fun i hi => ?_) j hj
  simp only [WittVector.map_coeff, aevalId, WittVector.coeff_mk, hi, ↓reduceDIte]
  exact hXv ⟨(l, i), hi⟩
/-- 逐点验证PrimeShiftCond。 -/
theorem aevalWittVector : PrimeShiftCond := by
  intro p _ m K S ι κ _ _ _ _ Q x J x' w hQ hlinAux
  let φ : psIdl S (fun _ : ι => m + 1) →ₐ[S] psIdl S fun _ : κ => m + 1 :=
    aeval fun v => (x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2
  have htRank : ev K _ x' Q = φ (shift p m x Q) := by
    have h1 : φ (shift p m x Q) = (φ.restrictScalars K) (shift p m x Q) := rfl
    rw [h1, shift, sfE]
    unfold ev
    congr 2
    funext v
    exact (wittVectorEqCoeff_20 x x' φ (fun s => by simp [φ]) (fun v => by simp [φ]) v.1.1 v.1.2
      v.2).symm
  have hX : ∀ v : inrE (fun _ : ι => m + 1),
      PrimeAlgNumbersPadicAlgClMul (fun v : inrE (fun _ : κ => m + 1) => depAux_2 p m v.1.2) (depAux_2 p m v.1.2)
        (φ (X v)) (degNeEval p m J (X v)) := by
    intro v
    refine ⟨?_, ?_⟩
    · simp only [degNeEval, aeval_X]
      exact IsWeightedHomogeneous.sum _ _ _ fun k _ =>
        (isWeightedHomogeneous_X S (fun v : inrE (fun _ : κ => m + 1) => depAux_2 p m v.1.2)
          _).C_mul _
    · change HermiteH p m (depAux_2 p m v.1.2 + 1) (φ (X v) - degNeEval p m J (X v))
      simpa [φ, aeval_X] using hlinAux v
  rw [htRank]
  exact weightedHomogComponentAux (fun v : inrE (fun _ : ι => m + 1) => depAux_2 p m v.1.2) _ φ (degNeEval p m J)
    hX hQ
end Arithmetic.V.SubIffFam
end
end
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP
section EtaleCoordinates_2
variable {F Ω V : Type}
/-- 由AddMonoidAlgebra.map构造mvPolyAux_436。 -/
private def mvPolyAux_436 [CommRing F] [CommRing Ω] [Algebra F Ω] (l : Ω →ₗ[F] F) :
    MvPolynomial V Ω →+ MvPolynomial V F where
  toFun := AddMonoidAlgebra.map l.toAddMonoidHom
  map_zero' := AddMonoidAlgebra.map_zero _
  map_add' := AddMonoidAlgebra.map_add _
/-- 由定义得系数恒等式。 -/
private theorem mvPolyEqCoeff_12 [CommRing F] [CommRing Ω] [Algebra F Ω] (l : Ω →ₗ[F] F)
    (q : MvPolynomial V Ω) (n : V →₀ ℕ) : (mvPolyAux_436 l q).coeff n = l (q.coeff n) :=
  rfl
/-- 用外延性验证乘积恒等式。 -/
private theorem mvPolyEq_163 [CommRing F] [CommRing Ω] [Algebra F Ω] (l : Ω →ₗ[F] F)
    (c : MvPolynomial V Ω) (g : MvPolynomial V F) :
    mvPolyAux_436 l (c * map (algebraMap F Ω) g) = mvPolyAux_436 l c * g := by
  classical
  ext n
  rw [mvPolyEqCoeff_12, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [coeff_map, mvPolyEqCoeff_12, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul,
    mul_comm]
open Classical in
/-- 分情形证明该结论。 -/
private theorem basisOfVectorSpace [Field F] [Field Ω] [Algebra F Ω] (q : MvPolynomial V Ω) :
    let b := Module.Basis.ofVectorSpace F Ω
    q = ∑ k ∈ q.support.biUnion fun n => (b.repr (q.coeff n)).support,
      C (b k) * map (algebraMap F Ω) (mvPolyAux_436 (b.coord k) q) := by
  intro b
  ext n
  rw [coeff_sum]
  simp only [coeff_C_mul, coeff_map, mvPolyEqCoeff_12, Module.Basis.coord_apply]
  have hsub : (b.repr (q.coeff n)).support ⊆
      q.support.biUnion fun n => (b.repr (q.coeff n)).support := by
    by_cases hn : n ∈ q.support
    · exact Finset.subset_biUnion_of_mem (fun n => (b.repr (q.coeff n)).support) hn
    · rw [notMem_support_iff.mp hn, map_zero, Finsupp.support_zero]
      exact Finset.empty_subset _
  conv_lhs => rw [← b.linearCombination_repr (q.coeff n), Finsupp.linearCombination_apply]
  rw [Finsupp.sum_of_support_subset _ hsub (fun i a => a • b i) fun i _ => zero_smul F (b i)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def, mul_comm]
open Classical in
/-- 用反证法证明所需的q存在。 -/
private theorem evalNeIdeal_2 [Field F] [Field Ω] [Algebra F Ω]
    (S : Set (MvPolynomial V F)) (f₀ : MvPolynomial V F) (s : MvPolynomial V Ω) (a : V → Ω)
    (hs : eval a s ≠ 0)
    (hmem : s * map (algebraMap F Ω) f₀ ∈ Ideal.span (map (algebraMap F Ω) '' S)) :
    ∃ q : MvPolynomial V F, eval a (map (algebraMap F Ω) q) ≠ 0 ∧ q * f₀ ∈ Ideal.span S := by
  set b := Module.Basis.ofVectorSpace F Ω
  have hk : ∃ k, eval a (map (algebraMap F Ω) (mvPolyAux_436 (b.coord k) s)) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hs
    rw [basisOfVectorSpace (F := F) s, map_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [map_mul, h k, mul_zero]
  obtain ⟨k, hk⟩ := hk
  refine ⟨mvPolyAux_436 (b.coord k) s, hk, ?_⟩
  rw [← Ideal.submodule_span_eq] at hmem
  obtain ⟨t, ht, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 hmem
  rw [← mvPolyEq_163, ← hc, map_sum]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [smul_eq_mul, mvPolyEq_163]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (ht i.2))
end EtaleCoordinates_2
section NumFieldInfinitePlaceCond_5
variable {R F Ω V : Type} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
  [Field Ω] [Algebra F Ω]
omit [IsDomain R] [IsFractionRing R F] in
/-- 改写后证明所需的q'存在。 -/
private theorem dNeMvPoly (b : R) (q : MvPolynomial V F)
    (hq : ∀ y ∈ q.coeffs, IsLocalization.IsInteger R (b • y)) :
    ∃ q' : MvPolynomial V R, map (algebraMap R F) q' = C (algebraMap R F b) * q := by
  have hr : C (algebraMap R F b) * q ∈ Set.range (map (algebraMap R F)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro y hy
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.mp hy
    rw [mem_support_iff, coeff_C_mul] at hn
    rw [coeff_C_mul]
    have hqnAux : q.coeff n ∈ q.coeffs :=
      coeff_mem_coeffs n (right_ne_zero_of_mul hn)
    obtain ⟨r, hr⟩ := hq _ hqnAux
    exact ⟨r, by rw [hr, Algebra.smul_def]⟩
  exact hr
open Classical in
/-- 改写后证明所需的t存在。 -/
private theorem evalNeIdeal (S : Set (MvPolynomial V R)) (f₀ : MvPolynomial V R)
    (q : MvPolynomial V F) (a : V → Ω) (hq : eval a (map (algebraMap F Ω) q) ≠ 0)
    (hmem : q * map (algebraMap R F) f₀ ∈ Ideal.span (map (algebraMap R F) '' S)) :
    ∃ t : MvPolynomial V R, eval a (map ((algebraMap F Ω).comp (algebraMap R F)) t) ≠ 0 ∧
      t * f₀ ∈ Ideal.span S := by
  rw [← Ideal.submodule_span_eq] at hmem
  obtain ⟨u, hu, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 hmem
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R)
    ((insert q (Finset.univ.image c)).biUnion fun y => y.coeffs)
  have hint : ∀ y ∈ insert q (Finset.univ.image c), ∃ y' : MvPolynomial V R,
      map (algebraMap R F) y' = C (algebraMap R F b) * y := fun y hy =>
    dNeMvPoly (b : R) y fun z hz => hb z (Finset.mem_biUnion.mpr ⟨y, hy, hz⟩)
  obtain ⟨t, ht⟩ := hint q (Finset.mem_insert_self _ _)
  choose c' hc' using fun i => hint (c i)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ i)))
  have hb0Aux : algebraMap R F b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr (nonZeroDivisors.coe_ne_zero b)
  refine ⟨t, ?_, ?_⟩
  · rw [← map_map, ht, map_mul, map_C, map_mul, eval_C]
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap F Ω).injective).mpr hb0Aux) hq
  · have heq : t * f₀ = ∑ i, c' i * (i : MvPolynomial V R) := by
      apply map_injective _ (IsFractionRing.injective R F)
      rw [map_mul, ht, map_sum, mul_assoc, ← hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, hc' i, smul_eq_mul, mul_assoc]
    rw [heq]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (hu i.2))
end NumFieldInfinitePlaceCond_5
open Classical in
/-- 逐点验证所需的t存在。 -/
private theorem evalNeIdeal_3 {R Ω V : Type} [CommRing R] [IsDomain R] [Field Ω]
    (e : R →+* Ω) (he : Function.Injective e) (S : Set (MvPolynomial V R)) (f₀ : MvPolynomial V R)
    (s : MvPolynomial V Ω) (a : V → Ω) (hs : eval a s ≠ 0)
    (hmem : s * map e f₀ ∈ Ideal.span (map e '' S)) :
    ∃ t : MvPolynomial V R, eval a (map e t) ≠ 0 ∧ t * f₀ ∈ Ideal.span S := by
  let _ : Algebra (FractionRing R) Ω := (IsFractionRing.lift he).toAlgebra
  have hcomp : (algebraMap (FractionRing R) Ω).comp (algebraMap R (FractionRing R)) = e :=
    RingHom.ext fun r => IsFractionRing.lift_algebraMap he r
  have hmapAux : ∀ q : MvPolynomial V R, map e q =
      map (algebraMap (FractionRing R) Ω) (map (algebraMap R (FractionRing R)) q) := fun q => by
    rw [map_map, hcomp]
  have hfunAux : ⇑(map e : MvPolynomial V R →+* MvPolynomial V Ω) = fun q =>
      map (algebraMap (FractionRing R) Ω) (map (algebraMap R (FractionRing R)) q) := funext hmapAux
  rw [hmapAux, hfunAux] at hmem
  obtain ⟨q, hq, hMaximalIdealEq⟩ := evalNeIdeal_2
    (map (algebraMap R (FractionRing R)) '' S) _ s a hs (by simpa only [Set.image_image] using hmem)
  obtain ⟨t, ht, htmemImpl⟩ := evalNeIdeal S f₀ q a hq hMaximalIdealEq
  exact ⟨t, by rwa [hcomp] at ht, htmemImpl⟩
section Variables
variable {m : ℕ} {K ι : Type} [Field K] (T : Finset ι)
/-- 组合各分量定义elimInr_46。 -/
private def elimInr_46 (v : inrE fun _ : ι => m + 1) (h : v.1.1 ∈ T) : inrE fun _ : T => m + 1 :=
  ⟨(⟨v.1.1, h⟩, v.1.2), v.2⟩
/-- 取elimInr_41为⟨(w.1.1.1, w.1.2), w.2⟩。 -/
private def elimInr_41 (w : inrE fun _ : T => m + 1) : inrE fun _ : ι => m + 1 :=
  ⟨(w.1.1.1, w.1.2), w.2⟩
/-- 按条件分段定义mvPolyElimInr。 -/
private def mvPolyElimInr [DecidableEq ι] :
    MvPolynomial (inrE fun _ : ι => m + 1) K →ₐ[K]
      MvPolynomial (inrE fun _ : ι => m + 1) (MvPolynomial (inrE fun _ : T => m + 1) K) :=
  aeval fun v => if h : v.1.1 ∈ T then C (X (elimInr_46 T v h)) else X v
/-- 由eval₂Hom构造mvPolyElimInr_8。 -/
private def mvPolyElimInr_8 :
    MvPolynomial (inrE fun _ : ι => m + 1) (MvPolynomial (inrE fun _ : T => m + 1) K) →+*
      MvPolynomial (inrE fun _ : ι => m + 1) K :=
  eval₂Hom (rename (elimInr_41 T)).toRingHom X
/-- 用归纳法证明mvPolyElimInr_8恒等式。 -/
private theorem qEq_10 [DecidableEq ι] (q : MvPolynomial (inrE fun _ : ι => m + 1) K) :
    mvPolyElimInr_8 T (mvPolyElimInr T q) = q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [mvPolyElimInr, mvPolyElimInr_8, MvPolynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, hp]
    congr 1
    by_cases h : v.1.1 ∈ T
    · simp only [mvPolyElimInr, mvPolyElimInr_8, aeval_X, h, dite_true, coe_eval₂Hom, eval₂_C]
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]
      rfl
    · simp [mvPolyElimInr, mvPolyElimInr_8, h]
end Variables
/-- 由aeval_X推出ev恒等式。 -/
private theorem depEqCoeff {p : ℕ} {ι : Type} (K : Type) [Field K] (d : ι → ℕ) {S : Type} [CommRing S]
    [Algebra K S] (z : Pt p ι S) (v : inrE d) : ev K d z (X v) = (z v.1.1).coeff v.1.2 :=
  aeval_X _ _
/-- 用归纳法证明mvPolyElimInr_3恒等式。 -/
private theorem toRingHomEq_3 {p : ℕ} {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω]
    [Algebra K Ω] [DecidableEq ι] (T : Finset ι) (x : Pt p ι Ω)
    (q : MvPolynomial (inrE fun _ : ι => m + 1) K) :
    mvPolyElimInr_3 T x q =
      map (ev K (fun _ : T => m + 1) fun l => x l).toRingHom (mvPolyElimInr T q) := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [mvPolyElimInr_3, mvPolyElimInr, MvPolynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    by_cases h : v.1.1 ∈ T
    · simp only [mvPolyElimInr_3, coeffAux_4, aeval_X, h, ↓reduceIte, AlgHom.toRingHom_eq_coe,
        mvPolyElimInr, elimInr_46, ↓reduceDIte, map_C, RingHom.coe_coe, C_inj]
      exact (depEqCoeff K (fun _ : T => m + 1) (fun l => x l) ⟨(⟨v.1.1, h⟩, v.1.2), v.2⟩).symm
    · simp [mvPolyElimInr_3, mvPolyElimInr, h]
/-- 用归纳法证明和式恒等式。 -/
private theorem addEqEval_2 {p : ℕ} {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (T : Finset ι) (x : Pt p ι Ω)
    (u : MvPolynomial (inrE fun _ : ι => m + 1) (MvPolynomial (inrE fun _ : T => m + 1) K)) :
    ev K (fun _ : ι => m + 1) x (mvPolyElimInr_8 T u) =
      eval (coeffAux_4 x) (map (ev K (fun _ : T => m + 1) fun l => x l).toRingHom u) := by
  induction u using MvPolynomial.induction_on with
  | C r =>
    have hr : (ev K (fun _ : ι => m + 1) x).comp (rename (elimInr_41 T)) =
        ev K (fun _ : T => m + 1) fun l => x l := by
      apply MvPolynomial.algHom_ext
      intro w
      simp only [AlgHom.comp_apply, rename_X, depEqCoeff]
      rfl
    simp only [mvPolyElimInr_8, coe_eval₂Hom, eval₂_C, map_C, eval_C]
    exact DFunLike.congr_fun hr r
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    simp [mvPolyElimInr_8, ev, coeffAux_4]
/-- 逐点验证PrimeInjectiveCond_2。 -/
theorem htmemToRingHom : PrimeInjectiveCond_2 := by
  intro p _ m K Ω ι _ _ _ _ T x hInj G f s hs hmem
  obtain ⟨t, ht, htmemImpl⟩ := evalNeIdeal_3
    (ev K (fun _ : T => m + 1) fun l => x l).toRingHom hInj (mvPolyElimInr T '' G) (mvPolyElimInr T f) s
    (coeffAux_4 x) hs (by
      have hfunAux : ⇑(mvPolyElimInr_3 T x) = fun q =>
          map (ev K (fun _ : T => m + 1) fun l => x l).toRingHom (mvPolyElimInr T q) :=
        funext (toRingHomEq_3 T x)
      rw [hfunAux] at hmem
      simpa only [Set.image_image] using hmem)
  refine ⟨mvPolyElimInr_8 T t, ?_, ?_⟩
  · rw [addEqEval_2]
    exact ht
  · have h := Ideal.mem_map_of_mem (mvPolyElimInr_8 T) htmemImpl
    rw [Ideal.map_span, Set.image_image] at h
    simp only [qEq_10, Set.image_id'] at h
    rwa [map_mul, qEq_10] at h
end Arithmetic.V.SubIffFam
end
end
section
namespace Arithmetic.V.SubIffFam
/-- 由htmemToRingHom推出ArithCond_28。 -/
theorem arithmeticCond_17 : ArithCond_28 :=
  charPCharPOfInjectiveAlgebraMap_2 charPCharPOfInjectiveAlgebraMap htmemToRingHom
end Arithmetic.V.SubIffFam
end
end

/- P.M58875 -/
/- 构造维特坐标上的辅助多项式并估计其消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP
open Arithmetic.submoduleMatrix.Core (rowAux)
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
namespace PrimeCharPCond_12
/-- 化简后证明乘积恒等式。 -/
lemma mulEq_163 (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (c : S) (d : μ → S) :
    elimInrSuccPos m (fun a => c * d a) = C c * elimInrSuccPos m d := by
  simp only [elimInrSuccPos, map_mul, Finset.mul_sum, mul_assoc]
/-- 以求和定义mvPolyWittVector_6。 -/
def mvPolyWittVector_6 {p : ℕ} [Fact p.Prime] {ι : Type} {Ω : Type} [CommRing Ω] (u v : WittVector p Ω) (M :
    ℕ) (e : ℤ)
    (l : ι) : MvPolynomial (Option ι) (WittVector p Ω) :=
  X none ^ e.toNat * X (some l) *
    (C v * ∑ i ∈ Finset.range (M + 1), (-(C v * (X none - C u))) ^ i) ^ (-e).toNat
/-- 改写后证明系数恒等式。 -/
lemma powerSeriesEq {p : ℕ} [Fact p.Prime] {σ Ω : Type} [CommRing Ω]
    (sm41 : σ → WittVector p Ω) (P : MvPolynomial σ (WittVector p Ω)) :
    (eval sm41 P).coeff 0 = eval (fun o => (sm41 o).coeff 0) (MvPolynomial.map WittVector.constantCoeff
        P) := by
  rw [eval_map, ← WittVector.constantCoeff_apply, MvPolynomial.eval, coe_eval₂Hom, hom_eval₂]
  rfl
/-- 改写后证明和式为一。 -/
lemma evalEqOne_2 {σ Ω : Type} [CommRing Ω] (u₀ v₀ : Ω) (M : ℕ) (o : σ) (b : σ → Ω)
    (hb : b o = u₀) :
    eval b (∑ i ∈ Finset.range (M + 1), (-(C v₀ * (X o - C u₀))) ^ i) = 1 := by
  simp only [map_sum, map_pow, map_neg, map_mul, map_sub, eval_C, eval_X, hb, sub_self, mul_zero,
    neg_zero]
  rw [Finset.sum_eq_single 0 (fun i _ hi => zero_pow hi) (by simp)]
  simp
/-- 由整数约束推出和式恒等式。 -/
lemma evalEq_153 {σ Ω : Type} [CommRing Ω] (u₀ v₀ : Ω) (M : ℕ)
    (hM : 1 ≤ M) (o : σ) (b : σ → Ω) (hb : b o = u₀) :
    eval b (pderiv o (∑ i ∈ Finset.range (M + 1), (-(C v₀ * (X o - C u₀))) ^ i)) = -v₀ := by
  classical
  simp only [map_sum, Derivation.leibniz_pow, map_neg, Derivation.leibniz, pderiv_C, map_sub,
      pderiv_X,
    Pi.single_eq_same, add_zero, sub_zero, smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast,
    eval_C, eval_X, hb, sub_self, mul_zero, neg_zero, map_pow, mul_one]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro i _ hi
    rcases Nat.lt_or_gt_of_ne hi with h | h
    · interval_cases i; simp
    · rw [zero_pow (by omega)]; simp
  · intro h; simp at h; omega
/-- 化简后证明和式为零。 -/
lemma pderivEqZero_11 {σ Ω : Type} [CommRing Ω] (u₀ v₀ : Ω) (M : ℕ) (o o' : σ)
    (h : o' ≠ o) :
    pderiv o' (∑ i ∈ Finset.range (M + 1), (-(C v₀ * (X o - C u₀))) ^ i) = 0 := by
  classical
  simp [map_sum, h.symm]
/-- 逐点验证coeff等条件同时成立。 -/
lemma coeffEq_88 (hL : PrimeCharPCond_4) {p : ℕ} [Fact p.Prime] {m : ℕ} {ι μ Ω : Type} [Finite ι]
    [Fintype μ] [Field Ω] [CharP Ω p] (e : ι → ℤ) (x u' : Pt p ι Ω) (u v : WittVector p Ω)
    (y : Option ι → μ → Ω) (M : ℕ) (huv : u * v = 1)
    (hM : 1 ≤ M) (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) :
    EffectiveCurveHeights p m x (fun l a => (x l).coeff 0 * (y (some l) a + e l * y none a / u.coeff 0))
      (fun l => eval₂ (WittVector.map C) (fun o : Option ι => o.elim (wittVector_9 m u (y none))
        fun l => wittVector_9 m (u' l) fun a => (u' l).coeff 0 * y (some l) a) (mvPolyWittVector_6 u v M (e l) l))
            ∧
    ∀ l, constantCoeff ((eval₂ (WittVector.map C) (fun o : Option ι => o.elim (wittVector_9 m u (y none))
        fun l => wittVector_9 m (u' l) fun a => (u' l).coeff 0 * y (some l) a) (mvPolyWittVector_6 u v M (e l)
            l)).coeff 0) =
      (x l).coeff 0 := by
  have := Fintype.ofFinite ι
  classical
  set sm41 : Option ι → WittVector p Ω := fun o => o.elim u u' with hxb
  set Jb : Option ι → μ → Ω := fun o a => o.elim (y none a) fun l => (u' l).coeff 0 * y (some l) a
      with hJb
  set wittVectorElim : Option ι → WittVector p (psIdl Ω fun _ : μ => m + 1) := fun o => o.elim (wittVector_9 m u (y
      none))
    fun l => wittVector_9 m (u' l) fun a => (u' l).coeff 0 * y (some l) a with hSpanEqSpanMono
  obtain ⟨h1, h2⟩ := hL p m Ω (Option ι) μ sm41 Jb
  have h1Impl : EffectiveCurveHeights p m sm41 Jb wittVectorElim := by
    convert h1 using 1
    funext o
    rcases o with _ | l <;> rfl
  have hL2 := h2 wittVectorElim h1Impl ι fun l => mvPolyWittVector_6 u v M (e l) l
  have hu0 : u.coeff 0 * v.coeff 0 = 1 := by
    have := congrArg (fun z => WittVector.constantCoeff z) huv
    simpa only [map_mul, map_one, WittVector.constantCoeff_apply] using this
  have hxe : ∀ l, eval sm41 (mvPolyWittVector_6 u v M (e l) l) = x l := by
    intro l
    have h3 : eval sm41 (mvPolyWittVector_6 u v M (e l) l) = u ^ (e l).toNat * u' l * v ^ (-e l).toNat := by
      simp only [mvPolyWittVector_6, map_mul, map_pow, eval_X, eval_C]
      rw [evalEqOne_2 u v M none sm41 rfl, mul_one]
      rfl
    rw [h3]
    calc u ^ (e l).toNat * u' l * v ^ (-e l).toNat
        = (x l * u ^ (-e l).toNat) * v ^ (-e l).toNat := by rw [hxu l]
      _ = x l * (u * v) ^ (-e l).toNat := by ring
      _ = x l := by rw [huv, one_pow, mul_one]
  set b0A : Option ι → Ω := fun o => (sm41 o).coeff 0 with hb0Aux
  set sf4 : ι → MvPolynomial (Option ι) Ω := fun l =>
    X none ^ (e l).toNat * X (some l) * (C (v.coeff 0) * ∑ i ∈ Finset.range (M + 1),
      (-(C (v.coeff 0) * (X none - C (u.coeff 0)))) ^ i) ^ (-e l).toNat with hF0
  have hFinrankBoundEqMvPoly : ∀ l, MvPolynomial.map WittVector.constantCoeff (mvPolyWittVector_6 u v M (e l) l) = sf4 l := by
    intro l
    simp [mvPolyWittVector_6, hF0, map_sum, WittVector.constantCoeff_apply]
  have hx0 : ∀ l, (x l).coeff 0 = u.coeff 0 ^ (e l).toNat * (u' l).coeff 0 * v.coeff 0 ^ (-e
      l).toNat := by
    intro l
    rw [← hxe l, powerSeriesEq, hFinrankBoundEqMvPoly, hF0]
    simp only [map_mul, map_pow, eval_X, eval_C]
    rw [evalEqOne_2 (u.coeff 0) (v.coeff 0) M none (fun o => (sm41 o).coeff 0) rfl, mul_one]
    rfl
  refine ⟨?_, fun l => ?_⟩
  · have hJA : (fun i k => ∑ o, (eval sm41 (pderiv o (mvPolyWittVector_6 u v M (e i) i))).coeff 0 * Jb o k) =
        fun l a => (x l).coeff 0 * (y (some l) a + e l * y none a / u.coeff 0) := by
      funext l a
      simp only [powerSeriesEq, ← pderiv_map, hFinrankBoundEqMvPoly]
      rw [Fintype.sum_option, Finset.sum_eq_single l]
      · have hs := evalEqOne_2 (u.coeff 0) (v.coeff 0) M none (fun o => (sm41 o).coeff 0) rfl
        have hd := evalEq_153 (u.coeff 0) (v.coeff 0) M hM none (fun o => (sm41 o).coeff
            0) rfl
        have hz := pderivEqZero_11 (u.coeff 0) (v.coeff 0) M none (some l) (by simp)
        simp only [hF0, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, pderiv_C, hz,
            map_add, map_mul,
          map_pow, smul_eq_mul, nsmul_eq_mul, eval_X, eval_C, map_natCast, hs, hd, smul_zero,
              mul_zero,
          (add_zero), zero_add, mul_one]
        simp only [Pi.single_apply, ite_true, reduceCtorEq, ite_false, mul_zero, add_zero, zero_add,
          mul_one, hJb, hxb, Option.elim, hx0, map_one, map_zero]
        have hu : u.coeff 0 ≠ 0 := left_ne_zero_of_mul_eq_one hu0
        have hvAux : v.coeff 0 = (u.coeff 0)⁻¹ := eq_inv_of_mul_eq_one_right hu0
        rw [hvAux]
        rcases le_or_gt 0 (e l) with he | he
        · have h1 : (-e l).toNat = 0 := by omega
          obtain ⟨n, hn⟩ : ∃ n : ℕ, e l = n := ⟨(e l).toNat, (Int.toNat_of_nonneg he).symm⟩
          rw [h1, hn, Int.toNat_natCast]
          rcases n with _ | n
          · simp
          · simp only [pow_zero, Nat.cast_zero, zero_mul, mul_one, Nat.add_sub_cancel,
              Int.cast_natCast]
            field_simp
            ring
        · have h1 : (e l).toNat = 0 := by omega
          obtain ⟨n, hn⟩ : ∃ n : ℕ, e l = -n := ⟨(-e l).toNat, by omega⟩
          rw [h1, hn, neg_neg, Int.toNat_natCast]
          rcases n with _ | n
          · simp at hn; omega
          · simp only [pow_zero, Nat.cast_zero, zero_mul, one_mul, Nat.add_sub_cancel,
              Int.cast_neg, Int.cast_natCast]
            have hinv := mul_inv_cancel₀ hu
            field_simp
            push_cast
            linear_combination ((u' l).coeff 0 * ((n : Ω) + 1) * (u.coeff 0)⁻¹ ^ n * y none a) *
                hinv
      · intro l' _ hl'
        have hz := pderivEqZero_11 (u.coeff 0) (v.coeff 0) M none (some l') (by simp)
        simp [hF0, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, hz, hl'.symm]
      · simp
    have hxf : (fun i => eval sm41 (mvPolyWittVector_6 u v M (e i) i)) = x := funext hxe
    rw [hxf, hJA] at hL2
    exact hL2
  · have : ∀ P : MvPolynomial (Option ι) (WittVector p Ω), MvPolynomial.constantCoeff
      (WittVector.constantCoeff
        (eval₂ (WittVector.map C) wittVectorElim P)) = eval b0A (MvPolynomial.map WittVector.constantCoeff P)
            := by
      intro P
      rw [eval_map]
      change (MvPolynomial.constantCoeff.comp WittVector.constantCoeff) (eval₂ _ wittVectorElim P) = _
      rw [hom_eval₂]
      have hb : ∀ o, MvPolynomial.constantCoeff (WittVector.constantCoeff (wittVectorElim o)) = b0A o := by
        intro o
        rcases o with _ | l
        · simp [hSpanEqSpanMono, WittVector.constantCoeff_apply, wittVectorEqCoeff_5, constantCoeffEqZero_2,
            hb0Aux, hxb]
        · simp [hSpanEqSpanMono, WittVector.constantCoeff_apply, wittVectorEqCoeff_5, constantCoeffEqZero_2,
            hb0Aux, hxb]
      congr 1
      · ext c
        simp [WittVector.constantCoeff_apply, WittVector.map_coeff]
      · funext o; exact hb o
    rw [← hxe l, powerSeriesEq, hFinrankBoundEqMvPoly, ← WittVector.constantCoeff_apply, this, hFinrankBoundEqMvPoly]
/-- 组合各分量定义mvPolyAux_97。 -/
def mvPolyAux_97 (p : ℕ) (m : ℕ) (μ Ω : Type) [CommRing Ω] :
    WVD.MulSubgroups (psIdl Ω fun _ : μ => m + 1) where
  F γ :=
    { carrier := {P | ∀ a ∈ P.support, γ ≤ (finsuppWeight_2 p m a : ℤ)}
      zero_mem' := by simp
    , add_mem' := by
        classical
        intro P P' hP hP' a ha
        rcases Finset.mem_union.mp (support_add ha) with h | h
        · exact hP a h
        · exact hP' a h
      neg_mem' := by
        intro P hP a ha
        rw [support_neg] at ha
        exact hP a ha }
  one := by
    classical
    intro a ha
    have : a = 0 := by
      by_contra h'
      apply mem_support_iff.mp ha
      rw [coeff_one, ite_eq_right (Ne.symm h')]
    subst this
    simp [finsuppWeight_2]
  mul := by
    classical
    intro x y P P' hP hP' a ha
    obtain ⟨c₁, h₁, c₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul P P' ha)
    have h3 : finsuppWeight_2 p m (c₁ + c₂) = finsuppWeight_2 p m c₁ + finsuppWeight_2 p m c₂ := by
      unfold finsuppWeight_2; rw [map_add]
    rw [h3]
    push_cast
    exact add_le_add (hP c₁ h₁) (hP' c₂ h₂)
/-- 用反证法证明属于mvPolyAux_97。 -/
lemma mvPolyMembership_26 {p : ℕ} {m : ℕ} {μ Ω : Type} [CommRing Ω] (r : Ω) :
    C r ∈ (mvPolyAux_97 p m μ Ω).F 0 := by
  classical
  intro a ha
  have : a = 0 := by
    by_contra h'
    apply mem_support_iff.mp ha
    rw [coeff_C, ite_eq_right (Ne.symm h')]
  subst this
  simp [finsuppWeight_2]
/-- 由多项式不等式推出属于idealAux_9。 -/
lemma coeffMemIdeal_3 {p : ℕ} [Fact p.Prime] {m : ℕ} {μ Ω : Type} [CommRing Ω] (w n : ℕ)
    (hn : w < n) {z : WittVector p (psIdl Ω fun _ : μ => m + 1)} (hz : WVD.AnalyticAtH (mvPolyAux_97 p m μ Ω) 1 m
        z) :
    ∀ j < m + 1, (z ^ n).coeff j ∈ idealAux_9 p m μ Ω w := by
  intro j hj
  have h := hz.pow n j (Nat.lt_succ_iff.mp hj)
  rw [idealIffSupport_2]
  intro a ha
  have h1 := h a ha
  have h2 : (1 : ℤ) ≤ (p : ℤ) ^ j := one_le_pow₀ (by exact_mod_cast (Nat.Prime.pos Fact.out))
  have h3 : (n : ℤ) * 1 * (p : ℤ) ^ j ≥ (n : ℤ) := by nlinarith
  have : (n : ℤ) ≤ (finsuppWeight_2 p m a : ℤ) := le_trans h3 h1
  omega
/-- 由多项式不等式推出WVD.AnalyticAtH。 -/
lemma mvPolyWittVector_12 {p : ℕ} [Fact p.Prime] {m : ℕ} {μ Ω : Type} [Fintype μ] [CommRing Ω]
    (a : WittVector p Ω) (c : μ → Ω) :
    WVD.AnalyticAtH (mvPolyAux_97 p m μ Ω) 1 m (wittVector_9 m a c - WittVector.map C a) := by
  classical
  rw [wittVector_9, add_sub_cancel_left]
  have hC : ∀ r : Ω, C r ∈ (mvPolyAux_97 p m μ Ω).F 0 := mvPolyMembership_26
  have huni : ∀ k : μ, WVD.AnalyticAtH (mvPolyAux_97 p m μ Ω) 1 m (aevalId p (fun _ : μ => m + 1) Ω k) := by
    intro k j hj a ha
    simp only [aevalId, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)] at ha
    have ha2Aux : a ∈ ({Finsupp.single _ 1} : Finset _) := support_monomial_subset ha
    rw [Finset.mem_singleton] at ha2Aux
    subst ha2Aux
    unfold finsuppWeight_2 depAux_2
    erw [Finsupp.weight_single]
    simp only [one_mul, smul_eq_mul]
    push_cast
    have : (1 : ℤ) ≤ ((m + 1 - j : ℕ) : ℤ) := by omega
    nlinarith [pow_pos (show (0 : ℤ) < p by exact_mod_cast (Nat.Prime.pos Fact.out)) j]
  refine Finset.sum_induction _ (WVD.AnalyticAtH (mvPolyAux_97 p m μ Ω) 1 m) (fun _ _ h h' => h.add h') ?_ ?_
  · intro j _ a ha; simp at ha
  · intro k _
    have := (WVD.AnalyticAtH.lamVec (m := m) (p := p) (hC (c k))).mul (huni k)
    simpa using this
/-- 改写后证明WVD.AnalyticAtH。 -/
lemma wittVectorGt_3 {p : ℕ} [Fact p.Prime] {m : ℕ} {μ Ω : Type} [CommRing Ω] (v : WittVector p Ω) :
    WVD.AnalyticAtH (mvPolyAux_97 p m μ Ω) 0 m (WittVector.map (C : Ω →+* psIdl Ω fun _ : μ => m + 1) v) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact mvPolyMembership_26 _
/-- 由整数约束推出rowAux。 -/
lemma wittVectorGtCoeff {p : ℕ} [Fact p.Prime] {m : ℕ} {ι μ Ω : Type} [Fintype μ] [Field Ω]
    (e : ι → ℤ) (u' : Pt p ι Ω) (u v : WittVector p Ω) (y : Option ι → μ → Ω) (w : ℕ) (huv : u * v
        = 1)
    (l : ι) :
    rowAux (m + 1) (WittVector.map (Ideal.Quotient.mk (idealAux_9 p m μ Ω w))
            (eval₂ (WittVector.map C) (fun o : Option ι => o.elim (wittVector_9 m u (y none))
              fun l => wittVector_9 m (u' l) fun a => (u' l).coeff 0 * y (some l) a) (mvPolyWittVector_6 u v (w + 1)
                  (e l) l) *
              wittVector_9 m u (y none) ^ (-e l).toNat))
      (WittVector.map (Ideal.Quotient.mk (idealAux_9 p m μ Ω w))
        (wittVector_9 m u (y none) ^ (e l).toNat * wittVector_9 m (u' l) fun a => (u' l).coeff 0 * y (some l)
            a)) := by
  set U := wittVector_9 m u (y none) with hU
  set U' := wittVector_9 m (u' l) fun a => (u' l).coeff 0 * y (some l) a with hU'
  set z := WittVector.map (C : Ω →+* psIdl Ω fun _ : μ => m + 1) v * (U - WittVector.map C u) with hz
  set mk := Ideal.Quotient.mk (idealAux_9 p m μ Ω w)
  set φ := (WittVector.truncate (p := p) (m + 1)).comp (WittVector.map mk) with hφ
  have hzI : WVD.AnalyticAtH (mvPolyAux_97 p m μ Ω) 1 m z := by
    have := (wittVectorGt_3 (m := m) (μ := μ) v).mul (mvPolyWittVector_12 (m := m) u (y none))
    simpa using this
  have hz0Aux : φ ((-z) ^ (w + 2)) = 0 := by
    have h1 : rowAux (m + 1) (WittVector.map mk (z ^ (w + 2))) 0 := by
      intro j hj
      rw [WittVector.map_coeff, WittVector.zero_coeff, Ideal.Quotient.eq_zero_iff_mem]
      exact coeffMemIdeal_3 w (w + 2) (by omega) hzI j hj
    rw [wittVectorIff, map_zero] at h1
    rw [neg_pow, map_mul, hφ, RingHom.comp_apply, RingHom.comp_apply, h1, mul_zero]
  have hgU : (WittVector.map C v * ∑ i ∈ Finset.range (w + 1 + 1), (-z) ^ i) * U = 1 - (-z) ^ (w +
      2) := by
    have h1 : WittVector.map (C : Ω →+* psIdl Ω fun _ : μ => m + 1) v * U = 1 + z := by
      rw [hz, mul_sub, ← map_mul, mul_comm v u, huv, map_one]; ring
    have := mul_neg_geom_sum (-z) (w + 2)
    rw [sub_neg_eq_add] at this
    rw [← this, ← h1]; ring
  have hE : eval₂ (WittVector.map C) (fun o : Option ι => o.elim U fun l => wittVector_9 m (u' l)
      fun a => (u' l).coeff 0 * y (some l) a) (mvPolyWittVector_6 u v (w + 1) (e l) l) =
      U ^ (e l).toNat * U' * (WittVector.map C v * ∑ i ∈ Finset.range (w + 1 + 1), (-z) ^ i) ^ (-e
          l).toNat := by
    simp [mvPolyWittVector_6, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_sum, eval₂_neg, eval₂_sub, hz,
        hU']
  rw [wittVectorIff]
  change φ _ = φ _
  rw [hE, mul_assoc, ← mul_pow, hgU, map_mul, map_pow, map_sub, map_one, hz0Aux, sub_zero, one_pow,
      mul_one]
/-- 由ofFinite推出所需的x'存在。 -/
lemma coeffEq_38 (hL : PrimeCharPCond_4) {p : ℕ} [Fact p.Prime] {m : ℕ} {ι μ Ω : Type} [Finite ι]
    [Fintype μ] [Field Ω] [CharP Ω p] (e : ι → ℤ) (x u' : Pt p ι Ω) (u : WittVector p Ω)
    (y : Option ι → μ → Ω) (w : ℕ) (hu : u.coeff 0 ≠ 0)
    (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) :
    ∃ x' : Pt p ι (psIdl Ω fun _ : μ => m + 1),
      EffectiveCurveHeights p m x (fun l a => (x l).coeff 0 * (y (some l) a + e l * y none a / u.coeff 0)) x' ∧
      (∀ l, constantCoeff ((x' l).coeff 0) = (x l).coeff 0) ∧
      ∀ l, rowAux (m + 1)
        (WittVector.map (Ideal.Quotient.mk (idealAux_9 p m μ Ω w)) (x' l * wittVector_9 m u (y none) ^ (-e
            l).toNat))
        (WittVector.map (Ideal.Quotient.mk (idealAux_9 p m μ Ω w))
          (wittVector_9 m u (y none) ^ (e l).toNat * wittVector_9 m (u' l) fun a => (u' l).coeff 0 * y (some l)
              a)) := by
  have := Fintype.ofFinite ι
  obtain ⟨v, huv⟩ := (WittVector.isUnit_of_coeff_zero_ne_zero u hu).exists_right_inv
  obtain ⟨hlinAux, h0⟩ := coeffEq_88 (m := m) hL e x u' u v y (w + 1) huv (Nat.succ_le_succ
      (Nat.zero_le w)) hxu
  exact ⟨_, hlinAux, h0, fun l => wittVectorGtCoeff e u' u v y w huv l⟩
end PrimeCharPCond_12
end Arithmetic.V.SubIffFam
end
end
end

/- P.M75903 -/
/- 构造维特坐标上的辅助多项式并估计其消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP
open Arithmetic.submoduleMatrix.Core (rowAux)
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
open Arithmetic.V.SubIffFam.PrimeCharPCond_12
/-- 逐点验证系数恒等式。 -/
private lemma coeffEq_81 (hL : PrimeCharPCond_4) (hI : PrimeShiftCond) {p : ℕ} [Fact p.Prime] {m : ℕ}
    {K ι μ : Type} [Field K] [CharP K p] [Fintype ι] [Fintype μ] (Q : MatCoeffCarrier K (m + 1) ι) (D : ℕ)
    (e : ι → ℤ) (ε N : ℕ) (R : psIdl K fun _ : Option ι ⊕ ι => m + 1)
    (hR : ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : Pt p ι A) (u : WittVector p A) (t : ι →
        A),
      (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) → (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^
          ε) →
      (∀ l, rowAux (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
      u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
            R)
    (Ω : Type) [Field Ω] [Algebra K Ω] (x u' t : Pt p ι Ω) (u : WittVector p Ω)
    (y : Option ι → μ → Ω) (I : ProjH fun _ : μ => m + 1)
    (hx : ∀ l, (x l).coeff 0 ≠ 0) (hu : u.coeff 0 ≠ 0) (ht : ∀ l, t l * u' l = u ^ ε)
    (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) (hy : ε ≠ 0 → ∀ a, y none a = 0)
    (hA : HermiteH p m (finsuppWeight_2 p m I) (shift p m x Q)) :
    u.coeff 0 ^ (N * p ^ m) * (degNeEval p m (fun l a => (x l).coeff 0 *
        (y (some l) a + e l * y none a / u.coeff 0)) (zRange p m (finsuppWeight_2 p m I) (shift p m x
            Q))).coeff I =
      (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        (ev K _ (elimWittVector p m (finsuppWeight_2 p m I) u u' (fun l => (t l).coeff 0) y) R).coeff I := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set w := finsuppWeight_2 p m I with hw
  obtain ⟨x', hlinAux, hx0, hrel⟩ := coeffEq_38 (m := m) hL e x u' u y w hu hxu
  obtain ⟨hAb, nonnegativeLeMax⟩ := hI p m K Ω ι μ Q x _ x' w hA hlinAux
  set mk := Ideal.Quotient.mk (idealAux_9 p m μ Ω w) with hmkImpl
  set U := wittVector_9 m u (y none) with hU
  set U' : Pt p ι (psIdl Ω fun _ : μ => m + 1) := fun l => wittVector_9 m (u' l) fun a => (u' l).coeff 0 * y
      (some l) a
    with hU'
  set T : ι → psIdl Ω fun _ : μ => m + 1 := fun l => mvPolyAux_174 m w ((t l).coeff 0) (y (some l)) with hT
  have hU0Aux : U.coeff 0 = C (u.coeff 0) + elimInrSuccPos m (y none) := wittVectorEqCoeff_5 m u _
  have hcU : constantCoeff (U.coeff 0) = u.coeff 0 := by
    rw [hU0Aux, map_add, constantCoeffEqZero_2, constantCoeff_C, add_zero]
  have hIdealEqRingHom : (Ideal.Quotient.mkₐ K (idealAux_9 p m μ Ω w)).toRingHom = mk := RingHom.ext fun _ =>
      rfl
  have key := hR ((psIdl Ω fun _ : μ => m + 1) ⧸ idealAux_9 p m μ Ω w) (Pt.map mk x') (Pt.map mk U')
    (WittVector.map mk U) (fun l => mk (T l))
    (fun l => by
      rw [Pt.map, WittVector.map_coeff]
      exact isUnitIdeal (by rw [hx0]; exact hx l))
    (by
      rw [WittVector.map_coeff]
      exact isUnitIdeal (by rw [hcU]; exact hu))
    (fun l => by
      have h0 : (t l).coeff 0 * (u' l).coeff 0 = u.coeff 0 ^ ε := by
        have := congrArg (fun z => WittVector.constantCoeff z) (ht l)
        simp only [map_mul, map_pow, WittVector.constantCoeff_apply] at this
        exact this
      have hCoeff13 : (U' l).coeff 0 = C ((u' l).coeff 0) * (1 + elimInrSuccPos m (y (some l))) := by
        rw [hU', wittVectorEqCoeff_5, mulEq_163]; ring
      rw [Pt.map, WittVector.map_coeff, WittVector.map_coeff, ← map_mul, ← map_pow, hCoeff13, hT]
      simp only [mvPolyAux_174]
      have hg : C ((t l).coeff 0) * (∑ i ∈ Finset.range (w + 1), (-elimInrSuccPos m (y (some l))) ^ i) *
          (C ((u' l).coeff 0) * (1 + elimInrSuccPos m (y (some l)))) =
          C (u.coeff 0 ^ ε) - C (u.coeff 0 ^ ε) * (-elimInrSuccPos m (y (some l))) ^ (w + 1) := by
        rw [← h0, map_mul]
        have := mul_neg_geom_sum (-elimInrSuccPos m (y (some l))) (w + 1)
        rw [sub_neg_eq_add] at this
        linear_combination (C ((t l).coeff 0) * C ((u' l).coeff 0)) * this
      rw [hg, map_sub, map_mul, (Ideal.Quotient.eq_zero_iff_mem).mpr
        (powMemIdeal_2 (by rw [map_neg, constantCoeffEqZero_2, neg_zero]) w), mul_zero,
            sub_zero]
      rcases eq_or_ne ε 0 with h | h
      · simp [h]
      · rw [hU0Aux, show y none = fun _ => 0 from funext (hy h)]
        simp [elimInrSuccPos, map_pow])
    (fun l => by
      have := hrel l
      simpa only [map_mul, map_pow, Pt.map] using this)
  have hL' : mk (U.coeff 0 ^ (N * p ^ m) * ev K _ x' Q) =
      mk ((∏ l, (x' l).coeff 0) ^ (D * p ^ m) * ev K _ (elimWittVector p m w u u' (fun l => (t l).coeff
          0) y) R) := by
    have e1 : ev K _ (Pt.map mk x') Q = mk (ev K _ x' Q) := by
      rw [← hIdealEqRingHom, ← aevalEq_11]; rfl
    have e2 : ev K _ (Sum.elim (fun o : Option ι => o.elim (WittVector.map mk U) (Pt.map mk U'))
        fun l => WittVector.teichmuller p (mk (T l))) R =
        mk (ev K _ (elimWittVector p m w u u' (fun l => (t l).coeff 0) y) R) := by
      refine Eq.trans (congrArg (fun z => ev K (fun _ : Option ι ⊕ ι => m + 1) z R) (funext fun z
          => ?_))
        (aevalEq_11 (Ideal.Quotient.mkₐ K (idealAux_9 p m μ Ω w)) _ R).symm
      rw [hIdealEqRingHom]
      rcases z with (_ | l) | l
      · rfl
      · rfl
      · change WittVector.teichmuller p _ = WittVector.map _ (WittVector.teichmuller p _)
        rw [WittVector.map_teichmuller]
    rw [e1, e2] at key
    simpa only [map_mul, map_pow, map_prod, Pt.map, WittVector.map_coeff] using key
  have hb : constantCoeff ((∏ l, (x' l).coeff 0) ^ (D * p ^ m)) ≠ 0 := by
    rw [map_pow, map_prod]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun l _ => by rw [hx0]; exact hx l)
  have hc := constantCoeffEq_4 hAb hL' hb rfl
  rw [map_pow, hcU, map_pow, map_prod] at hc
  simp only [hx0] at hc
  rw [← hc, ← nonnegativeLeMax]
  simp only [zRange, coeff_weightedHomogeneousComponent]
  split_ifs with h
  · rfl
  · exact (h rfl).elim
/-- 逐点定义finsuppWeight_3。 -/
private def finsuppWeight_3 (p : ℕ) {ζ : Type} {dep : ζ → ℕ} (a : ProjH dep) : ℕ :=
  Finsupp.weight (fun v : inrE dep => p ^ v.1.2) a
/-- 由x.support构造depAux_53。 -/
private def depAux_53 (p : ℕ) {ζ : Type} (dep : ζ → ℕ) (K : Type) [CommRing K] (γ : ℤ) : Set (psIdl K dep)
    :=
  {x | ∀ a ∈ x.support, (finsuppWeight_3 p a : ℤ) ≤ γ}
/-- 由整数约束推出属于depAux_53。 -/
private lemma mulMemDep_11 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
    {x y : psIdl K dep} (hx : x ∈ depAux_53 p dep K γ) (hy : y ∈ depAux_53 p dep K δ) :
    x * y ∈ depAux_53 p dep K (γ + δ) := by
  classical
  intro a ha
  obtain ⟨a₁, h₁, a₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul x y ha)
  have e₁ := hx a₁ h₁
  have e₂ := hy a₂ h₂
  unfold finsuppWeight_3 at e₁ e₂ ⊢
  rw [map_add, Nat.cast_add]
  omega
/-- 由ha推出属于depAux_53。 -/
private lemma depBound_6 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
    {x : psIdl K dep} (hx : x ∈ depAux_53 p dep K γ) (h : γ ≤ δ) : x ∈ depAux_53 p dep K δ :=
  fun a ha => (hx a ha).trans h
/-- 改写后证明属于depAux_53。 -/
private lemma depMembership_20 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [Field K] (v : inrE dep) :
    X v ∈ depAux_53 p dep K (p ^ v.1.2 : ℕ) := by
  intro a ha
  rw [support_X, Finset.mem_singleton] at ha
  subst ha
  simp [finsuppWeight_3, Finsupp.weight_apply, Finsupp.sum_single_index]
/-- 逐点定义dep4。 -/
private def dep4 (p m : ℕ) (ζ μ K : Type) [Field K] :
    WVD.MulSubgroups (psIdl (psIdl K fun _ : ζ => m + 1) fun _ : μ => m + 1) where
  F γ :=
    { carrier := {P | ∀ b, P.coeff b ∈ depAux_53 p (fun _ : ζ => m + 1) K (γ + finsuppWeight_3 p b)}
    , add_mem' := fun {P Q} hP hQ b a ha => by
        classical
        rw [show (P + Q).coeff b = P.coeff b + Q.coeff b by simp] at ha
        rcases Finset.mem_union.mp (support_add ha) with h | h
        · exact hP b a h
        · exact hQ b a h
      zero_mem' := fun b a ha => by simp at ha
      neg_mem' := fun {P} hP b a ha => by
        rw [coeff_neg, support_neg] at ha
        exact hP b a ha }
  one := fun b a ha => by
    classical
    rw [coeff_one] at ha
    split_ifs at ha with h
    · subst h
      rw [support_one, Finset.mem_singleton] at ha
      subst ha
      simp [finsuppWeight_3]
    · simp at ha
  mul := fun {x y P Q} hP hQ b a ha => by
    classical
    rw [coeff_mul] at ha
    obtain ⟨⟨b₁, b₂⟩, hb, ha'⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum ha)
    have h := mulMemDep_11 (hP b₁) (hQ b₂) a ha'
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hb
    have : finsuppWeight_3 p b = finsuppWeight_3 p b₁ + finsuppWeight_3 p b₂ := by rw [← hb]; unfold finsuppWeight_3; rw [map_add]
    rw [this, Nat.cast_add]
    linarith
/-- 由线性关系推出Monotone。 -/
private lemma monotoneDep (p m : ℕ) (ζ μ K : Type) [Field K] : Monotone (dep4 p m ζ μ K).F :=
  fun _ _ h _ hP b => depBound_6 (hP b) (by linarith)
/-- 改写后证明属于dep4。 -/
private lemma addMemDep_2 {p m : ℕ} {ζ μ K : Type} [Field K] {γ : ℤ} {c : psIdl K fun _ : ζ => m + 1}
    (hc : c ∈ depAux_53 p _ K γ) : (C c : psIdl _ fun _ : μ => m + 1) ∈ (dep4 p m ζ μ K).F γ := by
  classical
  intro b a ha
  rw [coeff_C] at ha
  split_ifs at ha with h
  · subst h
    simpa [finsuppWeight_3] using hc a ha
  · simp at ha
/-- 改写后证明属于dep4。 -/
private lemma addMemDep {p m : ℕ} {ζ μ K : Type} [Field K] (v : inrE fun _ : μ => m + 1) :
    (X v : psIdl (psIdl K fun _ : ζ => m + 1) fun _ : μ => m + 1) ∈
      (dep4 p m ζ μ K).F (-(p ^ v.1.2 : ℕ) : ℤ) := by
  classical
  intro b a ha
  rw [coeff_X] at ha
  split_ifs at ha with h
  · subst h
    rw [support_one, Finset.mem_singleton] at ha
    subst ha
    simp [finsuppWeight_3, Finsupp.weight_apply, Finsupp.sum_single_index]
  · simp at ha
/-- 用归纳法证明WVD.AnalyticAtH。 -/
private lemma sumMembership_30 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} {γ : ℤ} {m : ℕ}
    {α : Type} (s : Finset α) (f : α → WittVector p S) (h : ∀ i ∈ s, WVD.AnalyticAtH Φ γ m (f i)) :
    WVD.AnalyticAtH Φ γ m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro j _; simp [(Φ.F _).zero_mem]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun i hi' => h i (Finset.mem_insert_of_mem
        hi'))
/-- 化简后证明WVD.AnalyticAtH。 -/
private lemma univGt {p : ℕ} {m : ℕ} {ζ μ K : Type} [Field K] (k : μ) :
    WVD.AnalyticAtH (dep4 p m ζ μ K) (-1) m (aevalId p (fun _ : μ => m + 1) (psIdl K fun _ : ζ => m + 1) k) := by
  intro j hj
  simp only [aevalId, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  have := addMemDep (p := p) (ζ := ζ) (K := K) (⟨(k, j), Nat.lt_succ_of_le hj⟩ : inrE fun _ : μ
      => m + 1)
  simpa using this
/-- 改写后证明WVD.AnalyticAtH。 -/
private lemma depWittVector_3 {p : ℕ} [Fact p.Prime] {m : ℕ} {ζ μ K : Type} [Field K] [Fintype μ]
    (a : WittVector p (psIdl K fun _ : ζ => m + 1)) (c : μ → psIdl K fun _ : ζ => m + 1)
    (ha : ∀ j ≤ m, a.coeff j ∈ depAux_53 p _ K (p ^ j : ℕ)) (hc : ∀ k, c k ∈ depAux_53 p _ K 2) :
    WVD.AnalyticAtH (dep4 p m ζ μ K) 1 m (wittVector_9 m a c) := by
  unfold wittVector_9
  refine WVD.AnalyticAtH.add ?_ (sumMembership_30 _ _ fun k _ => ?_)
  · intro j hj
    rw [WittVector.map_coeff]
    have := addMemDep_2 (μ := μ) (ha j hj)
    simpa using this
  · have h := (WVD.AnalyticAtH.lamVec (m := m) (p := p) (addMemDep_2 (μ := μ) (hc k))).mul (univGt (p :=
      p) (ζ := ζ) (K := K) k)
    norm_num at h
    exact h
/-- 用归纳法证明属于Φ.F。 -/
private lemma powMembership_4 {S : Type} [CommRing S] (Φ : WVD.MulSubgroups S) {x : S} (hx : x ∈ Φ.F 0) (n : ℕ) :
    x ^ n ∈ Φ.F 0 := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ]; simpa using Φ.mul ih hx
/-- 化简后证明属于dep4。 -/
private lemma depMembership_26 {p m w : ℕ} {ζ μ K : Type} [Field K] [Fintype μ]
    {t : psIdl K fun _ : ζ => m + 1} {c : μ → psIdl K fun _ : ζ => m + 1} (ht : t ∈ depAux_53 p _ K 1)
    (hc : ∀ k, c k ∈ depAux_53 p _ K 1) : mvPolyAux_174 m w t c ∈ (dep4 p m ζ μ K).F 1 := by
  unfold mvPolyAux_174
  have hL : elimInrSuccPos m c ∈ (dep4 p m ζ μ K).F 0 := by
    unfold elimInrSuccPos
    refine AddSubgroup.sum_mem _ fun k _ => ?_
    have := (dep4 p m ζ μ K).mul (addMemDep_2 (μ := μ) (hc k))
      (addMemDep (p := p) (ζ := ζ) (K := K) (⟨(k, 0), Nat.succ_pos m⟩ : inrE fun _ : μ => m + 1))
    simpa using this
  have hs : ∑ i ∈ Finset.range (w + 1), (-elimInrSuccPos m c) ^ i ∈ (dep4 p m ζ μ K).F 0 :=
    AddSubgroup.sum_mem _ fun i _ => powMembership_4 _ (AddSubgroup.neg_mem _ hL) i
  simpa using (dep4 p m ζ μ K).mul (addMemDep_2 (μ := μ) ht) hs
/-- 化简后证明属于depAux_53。 -/
private lemma aevalEqMemDep {p m : ℕ} {ζ K : Type} [Field K] (v : ζ) (j : ℕ) (hj : j ≤ m) :
    (aevalId p (fun _ : ζ => m + 1) K v).coeff j ∈ depAux_53 p (fun _ : ζ => m + 1) K (p ^ j : ℕ) := by
  have h := depMembership_20 (p := p) (K := K) (dep := fun _ : ζ => m + 1) ⟨(v, j), Nat.lt_succ_of_le hj⟩
  simp only [aevalId, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  exact h
/-- 化简后证明属于depAux_53。 -/
private lemma aevalEqMemPow {p m : ℕ} {ζ K : Type} [Field K] (v : ζ) :
    (aevalId p (fun _ : ζ => m + 1) K v).coeff 0 ∈ depAux_53 p (fun _ : ζ => m + 1) K 1 := by
  simpa using aevalEqMemDep (p := p) (K := K) v 0 (Nat.zero_le m)
/-- 清分母后证明幂恒等式。 -/
private lemma powEqFinsupp {p m : ℕ} [Fact p.Prime] {ζ : Type} (a : ProjH fun _ : ζ => m + 1) :
    idlEqP p 1 a * (p : ℝ) ^ m = finsuppWeight_3 p a := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [idlEqP, finsuppWeight_3, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [natBd, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring
/-- 化简后证明幂恒等式。 -/
private lemma finsuppEqFinsuppWeight {p : ℕ} {ζ : Type} {dep : ζ → ℕ} (a : ProjH dep) :
    Finsupp.weight (fun v : inrE dep => ((p ^ v.1.2 : ℕ) : ℤ)) a = (finsuppWeight_3 p a : ℤ) := by
  simp only [finsuppWeight_3, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, nsmul_eq_mul, smul_eq_mul,
    Nat.cast_mul]
/-- 由多项式不等式推出univ。 -/
private lemma univAux_13 {p : ℕ} [Fact p.Prime] {m : ℕ} {K ι μ : Type} [Field K]
    [Fintype μ] (k θ : ℕ) (R : psIdl K fun _ : Option ι ⊕ ι => m + 1)
    (hR : R ∈ smDep p (fun _ : Option ι ⊕ ι => m + 1) K 1 k) (I : ProjH fun _ : μ => m + 1)
    (hI : idlEqP p 1 I ≤ θ) :
    let univ := aevalId p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K
    (ev K _ (elimWittVector p m (finsuppWeight_2 p m I) (univ (.inl (.inl none))) (fun l => univ (.inl (.inl
        (some l))))
      (fun l => (univ (.inl (.inr l))).coeff 0) (fun o a => (univ (.inr (o, a))).coeff 0)) R).coeff
          I ∈
      smDep p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K 1 (k + θ : ℕ) := by
  intro univ
  have hΦ := monotoneDep p m ((Option ι ⊕ ι) ⊕ Option ι × μ) μ K
  set Φ := dep4 p m ((Option ι ⊕ ι) ⊕ Option ι × μ) μ K with depAux_147
  have hargs : ∀ z, WVD.AnalyticAtH Φ 1 m (elimWittVector p m (finsuppWeight_2 p m I) (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0)
      (fun o a => (univ (.inr (o, a))).coeff 0) z) := by
    rintro ((_ | l) | l)
    · exact depWittVector_3 _ _ (fun j hj => aevalEqMemDep _ j hj)
        (fun k => depBound_6 (aevalEqMemPow _) (by norm_num))
    · have hc : ∀ b, (univ (.inl (.inl (some l)))).coeff 0 * (univ (.inr (some l, b))).coeff 0 ∈
          depAux_53 p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K 2 := fun b => by
        have h := mulMemDep_11
          (aevalEqMemPow (p := p) (K := K) (m := m) (ζ := (Option ι ⊕ ι) ⊕ Option ι × μ)
            (.inl (.inl (some l))))
          (aevalEqMemPow (p := p) (K := K) (m := m) (ζ := (Option ι ⊕ ι) ⊕ Option ι × μ)
            (.inr (some l, b)))
        norm_num at h
        exact h
      exact depWittVector_3 _ _ (fun j hj => aevalEqMemDep _ j hj) hc
    · exact WVD.AnalyticAtH.lamVec (depMembership_26 (aevalEqMemPow _) fun k => aevalEqMemPow _)
  have hG : ev K _ (elimWittVector p m (finsuppWeight_2 p m I) (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0)
      (fun o a => (univ (.inr (o, a))).coeff 0)) R ∈ Φ.F ((k * p ^ m : ℕ) : ℤ) := by
    refine WVD.MulSubgroups.mvPLeSupp Φ hΦ ?_ (fun v => ((p ^ v.1.2 : ℕ) : ℤ)) _ _ R ?_ ?_
    · intro c
      classical
      rw [MvPolynomial.algebraMap_apply]
      refine addMemDep_2 (γ := 0) ?_
      intro a ha
      rw [MvPolynomial.algebraMap_apply, mem_support_iff, coeff_C] at ha
      split_ifs at ha with h
      · subst h; simp [finsuppWeight_3]
      · exact absurd rfl ha
    · intro v _
      have := hargs v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
      simpa using this
    · intro a ha
      rw [finsuppEqFinsuppWeight]
      have h1 := hR ha
      simp only [Set.mem_ofPred_eq] at h1
      have h2 := powEqFinsupp (p := p) a
      have hpmAux : (0 : ℝ) < (p : ℝ) ^ m := by
        have := (Fact.out : p.Prime).pos; positivity
      have : (finsuppWeight_3 p a : ℝ) ≤ k * (p : ℝ) ^ m := by
        rw [← h2]; exact mul_le_mul_of_nonneg_right h1 hpmAux.le
      exact_mod_cast this
  rw [smDep, mem_restrictSupport_iff]
  intro a ha
  have h1 := hG I a ha
  have h2 := powEqFinsupp (p := p) a
  have h3 := powEqFinsupp (p := p) I
  have hpmAux : (0 : ℝ) < (p : ℝ) ^ m := by
    have := (Fact.out : p.Prime).pos; positivity
  change idlEqP p 1 a ≤ ((k + θ : ℕ) : ℝ)
  have h1Impl : (finsuppWeight_3 p a : ℝ) ≤ k * (p : ℝ) ^ m + finsuppWeight_3 p I := by exact_mod_cast h1
  have h4 : idlEqP p 1 I * (p : ℝ) ^ m ≤ θ * (p : ℝ) ^ m := mul_le_mul_of_nonneg_right hI hpmAux.le
  have : idlEqP p 1 a * (p : ℝ) ^ m ≤ ((k + θ : ℕ) : ℝ) * (p : ℝ) ^ m := by
    push_cast; nlinarith
  exact le_of_mul_le_mul_right this hpmAux
/-- 逐点验证ArithCond_61。 -/
theorem univCoeffEq : ArithCond_61 := by
  intro hL hI p _ m K ι μ _ _ _ _ Q D k θ e ε N I hT hθ
  obtain ⟨R, aevalCoeff_5, hR⟩ := hT
  refine ⟨_, univAux_13 k θ R aevalCoeff_5 I hθ, ?_⟩
  intro Ω _ _ x u' t u y w hx hu ht hxu hy hA hw
  have hww : w = finsuppWeight_2 p m I := hw.symm
  subst hww
  rw [coeffEq_81 hL hI Q D e ε N R hR Ω x u' t u (fun o a => (y (o, a)).coeff 0) I hx hu ht hxu
    (fun h a => by simp [hy h a]) hA]
  congr 1
  set φ := ev K (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1)
    (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) with hφ
  have hφc : ∀ P : psIdl (psIdl K fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) fun _ : μ => m + 1,
      φ (P.coeff I) = (MvPolynomial.mapAlgHom φ P).coeff I := fun P => by
    rw [MvPolynomial.mapAlgHom_apply, coeff_map]; rfl
  have hmapAux : (MvPolynomial.mapAlgHom (σ := inrE fun _ : μ => m + 1) φ).toRingHom =
      MvPolynomial.map (φ : _ →+* Ω) := RingHom.ext fun P => by simp
  rw [hφc, aevalEq_11 (MvPolynomial.mapAlgHom φ), hmapAux, mvPolyEqWittVector]
  have hX : ∀ v : (Option ι ⊕ ι) ⊕ Option ι × μ, ∀ j (hj : j < m + 1),
      φ (X (σ := inrE fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) ⟨(v, j), hj⟩) =
        (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y v).coeff j := by
    intro v j hj
    rw [hφ]
    unfold ev
    erw [aeval_X]
  have hE : ∀ v, rowAux (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y v)
      (WittVector.map (φ : _ →+* Ω) (aevalId p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K v))
          := by
    intro v j hj
    rw [WittVector.map_coeff]
    simp only [aevalId, WittVector.coeff_mk, dite_eq_left hj]
    exact (hX v j hj).symm
  have h0 : ∀ v, (WittVector.map (φ : _ →+* Ω)
      (aevalId p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K v)).coeff 0 =
        (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y v).coeff 0 :=
    fun v => ((hE v) 0 (Nat.succ_pos m)).symm
  have hc := evalEqWittVectorEq (K := K) m (finsuppWeight_2 p m I) (hE (.inl (.inl none)))
    (fun l => hE (.inl (.inl (some l)))) (fun l => (h0 (.inl (.inl (some l)))).symm)
    (fun l => (t l).coeff 0) (fun o a => (y (o, a)).coeff 0) R
  refine Eq.trans (congrArg (fun P => P.coeff I) hc) ?_
  have ht0Aux : (fun l => (t l).coeff 0) = (φ : _ →+* Ω) ∘ fun l =>
      (aevalId p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K (.inl (.inr l))).coeff 0 :=
    funext fun l => (h0 (.inl (.inr l))).symm.trans (by rw [WittVector.map_coeff]; rfl)
  have hy0 : (fun o a => (y (o, a)).coeff 0) = fun o a => (φ : _ →+* Ω)
      ((aevalId p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K (.inr (o, a))).coeff 0) :=
    funext fun o => funext fun a => (h0 (.inr (o, a))).symm.trans (by rw [WittVector.map_coeff])
  rw [ht0Aux, hy0]
end Arithmetic.V.SubIffFam
end
end
end

/- P.M30413 -/
/- 构造维特坐标上的辅助多项式并估计其消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam.AevalEqBindAlgHomCTheory
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.submoduleMatrix.Core (rowAux)
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
/-- 逐点定义finsuppWeight_4。 -/
def finsuppWeight_4 (p m : ℕ) {κ : Type} (a : ProjH fun _ : κ => m + 1) : ℕ :=
  Finsupp.weight (fun v : inrE fun _ : κ => m + 1 => depAux_2 p m v.1.2) a
/-- 逐点定义sumElimAux。 -/
def sumElimAux (p m : ℕ) {μ ν : Type} (a : ProjH fun _ : μ ⊕ ν => m + 1) : ℕ :=
  Finsupp.weight
    (fun v : inrE fun _ : μ ⊕ ν => m + 1 => Sum.elim (fun _ => 0) (fun _ => p ^ v.1.2) v.1.1) a
/-- 组合各分量定义idealAux_9。 -/
def idealAux_9 (p m : ℕ) (μ ν Ω : Type) [Field Ω] (t d : ℕ) :
    Ideal (psIdl Ω fun _ : μ ⊕ ν => m + 1) :=
  { carrier := {P | ∀ a ∈ P.support, d ≤ sumElimAux p m a ∨ t ≤ finsuppWeight_4 p m a}
    zero_mem' := by simp
  , add_mem' := by
      classical
      intro P Q hP hQ a ha
      rcases Finset.mem_union.1 (support_add ha) with h | h
      · exact hP a h
      · exact hQ a h
    smul_mem' := by
      classical
      intro c P hP a ha
      rw [smul_eq_mul] at ha
      obtain ⟨b, -, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul c P ha)
      rcases hP a' ha' with h | h
      · left
        exact h.trans (by unfold sumElimAux; rw [map_add]; exact Nat.le_add_left _ _)
      · right
        exact h.trans (by unfold finsuppWeight_4; rw [map_add]; exact Nat.le_add_left _ _) }
/-- 组合各分量定义idealAux_11。 -/
def idealAux_11 (p m : ℕ) (κ S : Type) [CommRing S] (t : ℕ) : Ideal (psIdl S fun _ : κ => m + 1) :=
  { carrier := {P | HermiteH p m t P}
    zero_mem' := by simp [HermiteH]
  , add_mem' := by
      classical
      intro P Q hP hQ a ha
      rcases Finset.mem_union.1 (support_add ha) with h | h
      · exact hP a h
      · exact hQ a h
    smul_mem' := by
      classical
      intro c P hP a ha
      rw [smul_eq_mul] at ha
      obtain ⟨b, -, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul c P ha)
      exact (hP a' ha').trans (by rw [map_add]; exact Nat.le_add_left _ _) }
/-- 取elimInr_23为⟨(.inl v.1.1, v.1.2), v.2⟩。 -/
def elimInr_23 {μ ν : Type} (v : inrE fun _ : μ => m + 1) : inrE fun _ : μ ⊕ ν => m + 1 :=
  ⟨(.inl v.1.1, v.1.2), v.2⟩
/-- 逐点定义polynomialAux_21。 -/
def polynomialAux_21 (p m : ℕ) (μ ν Ω : Type) [Field Ω] :
    (psIdl Ω fun _ : μ ⊕ ν => m + 1) →ₐ[Ω] Polynomial (psIdl Ω fun _ : μ ⊕ ν => m + 1) :=
  aeval fun v =>
    Polynomial.X ^ Sum.elim (fun _ => 0) (fun _ => p ^ v.1.2) v.1.1 * Polynomial.C (X v)
/-- 逐点定义mvPolyWittVector_10。 -/
def mvPolyWittVector_10 {K Ω σ ν : Type} [Field K] [Field Ω] [Algebra K Ω]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) :
    σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p Ω) :=
  Sum.elim 0 fun i => (ρ i).map (WittVector.map (algebraMap K Ω))
omit [Fact p.Prime] in
/-- 由定义得属于idealAux_9。 -/
theorem idealIffSupport {μ ν Ω : Type} [Field Ω] {t d : ℕ}
    {P : psIdl Ω fun _ : μ ⊕ ν => m + 1} :
    P ∈ idealAux_9 p m μ ν Ω t d ↔ ∀ a ∈ P.support, d ≤ sumElimAux p m a ∨ t ≤ finsuppWeight_4 p m a :=
  Iff.rfl
omit [Fact p.Prime] in
/-- 由整数约束推出属于idealAux_9。 -/
theorem mulMemIdeal_2 {μ ν Ω : Type} [Field Ω] {t d e : ℕ} {P P' : psIdl Ω fun _ : μ ⊕ ν => m + 1}
    (hP : P ∈ idealAux_9 p m μ ν Ω t d) (hP' : P' ∈ idealAux_9 p m μ ν Ω t e) :
    P * P' ∈ idealAux_9 p m μ ν Ω t (d + e) := by
  classical
  rw [idealIffSupport] at hP hP' ⊢
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul P P' ha)
  have hr : sumElimAux p m (b + c) = sumElimAux p m b + sumElimAux p m c := by
    simp only [sumElimAux, map_add]
  have hl : finsuppWeight_4 p m (b + c) = finsuppWeight_4 p m b + finsuppWeight_4 p m c := by
    simp only [finsuppWeight_4, map_add]
  rcases hP b hb with h1 | h1 <;> rcases hP' c hc with h2 | h2 <;>
    first | (left; omega) | (right; omega)
omit [Fact p.Prime] in
/-- 由mpr推出属于idealAux_9。 -/
theorem pMemIdeal_3 {μ ν Ω : Type} [Field Ω] {t : ℕ} (P : psIdl Ω fun _ : μ ⊕ ν => m + 1) :
    P ∈ idealAux_9 p m μ ν Ω t 0 :=
  idealIffSupport.mpr fun _ _ => Or.inl (Nat.zero_le _)
omit [Fact p.Prime] in
/-- 改写后证明idealAux_9的上界。 -/
theorem idealBound_17 {μ ν Ω : Type} [Field Ω] {t d d' : ℕ} (h : d' ≤ d) :
    idealAux_9 p m μ ν Ω t d ≤ idealAux_9 p m μ ν Ω t d' := by
  intro P hP
  rw [idealIffSupport] at hP ⊢
  intro a ha
  rcases hP a ha with h1 | h1
  · exact Or.inl (h.trans h1)
  · exact Or.inr h1
omit [Fact p.Prime] in
/-- 改写后证明sumElimAux恒等式。 -/
theorem sumElimEqInr {μ ν : Type} [Fintype ν] [DecidableEq μ] [DecidableEq ν]
    (a : ProjH fun _ : μ ⊕ ν => m + 1) : sumElimAux p m a = ∑ k, domDeg p a (.inr k) := by
  simp only [sumElimAux, domDeg, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rcases v with ⟨⟨l | k, j⟩, hj⟩
  · simp
  · simp
omit [Fact p.Prime] in
/-- 用归纳法证明属于idealAux_9。 -/
theorem powMemIdeal_2 {μ ν Ω : Type} [Field Ω] {t d : ℕ} {P : psIdl Ω fun _ : μ ⊕ ν => m + 1}
    (h : P ∈ idealAux_9 p m μ ν Ω t d) (e : ℕ) : P ^ e ∈ idealAux_9 p m μ ν Ω t (e * d) := by
  induction e with
  | zero => simpa using pMemIdeal_3 (p := p) (t := t) (1 : psIdl Ω fun _ : μ ⊕ ν => m + 1)
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact mulMemIdeal_2 ih h
omit [Fact p.Prime] in
/-- 用归纳法证明属于idealAux_9。 -/
theorem prodMemIdeal {μ ν ν' Ω : Type} [Field Ω] {t : ℕ}
    (g : (inrE fun _ : ν' => m + 1) → psIdl Ω fun _ : μ ⊕ ν => m + 1)
    (hg : ∀ u, g u ∈ idealAux_9 p m μ ν Ω t (p ^ u.1.2)) (a : ProjH fun _ : ν' => m + 1) :
    a.prod (fun u e => g u ^ e) ∈ idealAux_9 p m μ ν Ω t (a.sum fun u e => e * p ^ u.1.2) := by
  classical
  unfold Finsupp.prod Finsupp.sum
  induction a.support using Finset.induction_on with
  | empty => simpa using pMemIdeal_3 (p := p) (t := t) (1 : psIdl Ω fun _ : μ ⊕ ν => m + 1)
  | insert u s hu ih =>
    rw [Finset.prod_insert hu, Finset.sum_insert hu]
    exact mulMemIdeal_2 (powMemIdeal_2 (hg u) _) ih
/-- 清分母后证明属于idealAux_9。 -/
theorem aevalMemIdeal {K μ ν ν' Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {t θ : ℕ}
    (g : (inrE fun _ : ν' => m + 1) → psIdl Ω fun _ : μ ⊕ ν => m + 1)
    (hg : ∀ u, g u ∈ idealAux_9 p m μ ν Ω t (p ^ u.1.2))
    {P : psIdl K fun _ : ν' => m + 1} (hP : P ∈ smDep3 p (fun _ : ν' => m + 1) K 1 θ) :
    aeval g P ∈ idealAux_9 p m μ ν Ω t (θ * p ^ m) := by
  classical
  unfold smDep3 at hP
  rw [mem_restrictSupport_iff] at hP
  rw [P.as_sum, map_sum]
  refine Ideal.sum_mem _ fun a ha => ?_
  rw [aeval_monomial]
  refine Ideal.mul_mem_left _ _ (idealBound_17 ?_ (prodMemIdeal g hg a))
  have hdegAux : (θ : ℝ) ≤ idlEqP p (1 : ν' → ℝ) a := hP (Finset.mem_coe.2 ha)
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have key : idlEqP p (1 : ν' → ℝ) a * (p : ℝ) ^ m = ((a.sum fun u e => e * p ^ u.1.2 : ℕ) : ℝ) := by
    simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum, Nat.cast_mul,
      Nat.cast_pow, natBd, Pi.one_apply, one_mul, nsmul_eq_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    field_simp
    ring
  have h2 : (θ : ℝ) * (p : ℝ) ^ m ≤ ((a.sum fun u e => e * p ^ u.1.2 : ℕ) : ℝ) := by
    rw [← key]; exact mul_le_mul_of_nonneg_right hdegAux (by positivity)
  exact_mod_cast h2
/-- 用归纳法证明属于给定集合。 -/
theorem evalMemI {A B ι : Type} [CommRing A] [CommRing B] (c : A →+* B) (a h : ι → B)
    (I : Ideal B) (hh : ∀ l, h l ∈ I) (f : MvPolynomial ι A) :
    eval₂ c (a + h) f - eval₂ c a f ∈ I := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg =>
    have : eval₂ c (a + h) (f + g) - eval₂ c a (f + g) =
        (eval₂ c (a + h) f - eval₂ c a f) + (eval₂ c (a + h) g - eval₂ c a g) := by
      simp only [eval₂_add]; ring
    rw [this]
    exact I.add_mem hf hg
  | mul_X f n hf =>
    have : eval₂ c (a + h) (f * X n) - eval₂ c a (f * X n) =
        (eval₂ c (a + h) f - eval₂ c a f) * a n + eval₂ c (a + h) f * h n := by
      simp only [eval₂_mul, eval₂_X, Pi.add_apply]; ring
    rw [this]
    exact I.add_mem (I.mul_mem_right _ hf) (I.mul_mem_left _ (hh n))
/-- 用外延性验证系数恒等式。 -/
theorem coeffEq_28 {S : Type} [CommRing S] (a b : WittVector p S) (j : ℕ)
    (h : ∀ r ≤ j, a.coeff r = 0) : (a + b).coeff j = b.coeff j := by
  have ha : WittVector.truncate (j + 1) a = 0 := by
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero]
    exact h i (Nat.lt_succ_iff.mp i.2)
  have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)))
    (map_add (WittVector.truncate (p := p) (R := S) (j + 1)) a b)
  rw [ha, zero_add, WittVector.coeff_truncate, WittVector.coeff_truncate] at this
  exact this
/-- 逐点验证系数恒等式。 -/
theorem evalEq_79 {A S ι : Type} [CommRing A] [CommRing S] (c : A →+* WittVector p S)
    (x y : Pt p ι S) (f : MvPolynomial ι A) (j : ℕ)
    (h : ∀ l, ∀ r ≤ j, (x l).coeff r = (y l).coeff r) :
    (eval₂ c x f).coeff j = (eval₂ c y f).coeff j := by
  have hxy : (⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ x) =
      ⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ y := by
    funext l
    refine TruncatedWittVector.ext fun i => ?_
    simp only [Function.comp_apply, WittVector.coeff_truncate]
    exact h l i (Nat.lt_succ_iff.mp i.2)
  have key : WittVector.truncate (j + 1) (eval₂ c x f) =
      WittVector.truncate (j + 1) (eval₂ c y f) := by
    rw [eval₂_comp_left, eval₂_comp_left, hxy]
  have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
  simpa only [WittVector.coeff_truncate] using this
/-- 用外延性验证系数恒等式。 -/
theorem aevalEqEqCoeff {K ι S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : Pt p ι S) (f : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j ≤ m) :
    ev K (fun _ : ι => m + 1) x ((mvPolyWittVector p K (aevalId p (fun _ : ι => m + 1) K) f).coeff j) =
      (mvPolyWittVector p K x f).coeff j := by
  set φ := APF.PPM.WCP.ev (p := p) K (fun _ : ι => m + 1) x with hφ
  have hmapAux : (WittVector.map (p := p) φ.toRingHom).comp
      (WittVector.map (algebraMap K (psIdl K fun _ : ι => m + 1))) =
        WittVector.map (p := p) (algebraMap K S) := by
    refine RingHom.ext fun a => WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  have h1 :
      φ ((mvPolyWittVector p K (APF.PPM.WCP.aevalId p (fun _ : ι => m + 1) K) f).coeff j) =
      (WittVector.map (p := p) φ.toRingHom
        (mvPolyWittVector p K (APF.PPM.WCP.aevalId p (fun _ : ι => m + 1) K) f)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1]
  simp only [Arithmetic.submoduleMatrix.RationalPointAux.mvPolyWittVector, coe_eval₂Hom]
  rw [eval₂_comp_left, hmapAux]
  refine evalEq_79 _ _ _ f j fun l r hr => ?_
  simp only [Function.comp_apply, WittVector.map_coeff, APF.PPM.WCP.aevalId,
    WittVector.coeff_mk]
  split
  · rw [hφ, APF.PPM.WCP.ev]
    exact MvPolynomial.aeval_X _ _
  · omega
omit [Fact p.Prime] in
/-- 用外延性验证Function.Injective。 -/
theorem injectiveElimInr_4 {μ ν : Type} : Function.Injective (elimInr_23 (m := m) (μ := μ) (ν := ν)) := by
  intro a b h
  have h' := congrArg Subtype.val h
  simp only [elimInr_23, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact Subtype.ext (Prod.ext h'.1 h'.2)
omit [Fact p.Prime] in
/-- 改写后证明HermiteH。 -/
theorem renameElimInr_2 {μ ν S : Type} [CommRing S] {t : ℕ} {P : psIdl S fun _ : μ => m + 1}
    (h : HermiteH p m t P) : HermiteH p m t (rename (elimInr_23 (m := m) (ν := ν)) P) := by
  classical
  intro a ha
  rw [support_rename_of_injective injectiveElimInr_4, Finset.mem_image] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  have := h b hb
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
  simpa [Finsupp.weight_apply, elimInr_23] using this
/-- 用外延性验证Sum.elim。 -/
theorem wittVectorGt_2 {ι μ ν S : Type} [CommRing S] [Fintype μ] [Fintype ν] (x : Pt p ι S)
    (J : ι → μ → S) (x₀ : Pt p ι (psIdl S fun _ : μ => m + 1)) (h : EffectiveCurveHeights p m x J x₀) :
    EffectiveCurveHeights p m x (fun l => Sum.elim (J l) (0 : ν → S))
      fun l => WittVector.map (rename (elimInr_23 (m := m) (ν := ν))).toRingHom (x₀ l) := by
  intro v
  have hvAux := renameElimInr_2 (ν := ν) (h v)
  have hC : WittVector.map (C : S →+* psIdl S fun _ : μ ⊕ ν => m + 1) (x v.1.1) =
      WittVector.map (rename (elimInr_23 (m := m) (ν := ν))).toRingHom
        (WittVector.map C (x v.1.1)) := by
    ext n; simp [WittVector.map_coeff]
  rw [hC, ← map_sub, WittVector.map_coeff]
  convert hvAux using 1
  rw [map_sub]
  congr 1
  simp only [degNeEval, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, C_0,
    zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), zero_mul, Finset.sum_const_zero,
    (add_zero), aeval_eq_bind₁, bind₁_X_right, map_sum, map_mul, map_pow, algHom_C, algebraMap_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  exact (rename_X (R := S) (elimInr_23 (m := m) (ν := ν))
    (⟨(k, v.1.2), v.2⟩ : inrE fun _ : μ => m + 1)).symm
omit [Fact p.Prime] in
/-- 由degNeEval推出degNeEval恒等式。 -/
theorem sumEq_35 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (v : inrE fun _ : ι => m + 1) :
    degNeEval p m J (X v) = ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩ := by
  unfold degNeEval
  exact aeval_X _ _
/-- 逐点验证J₀。 -/
theorem ofFiniteElim (hlength : PrimeCharPCond_4) {ι κ S : Type} [CommRing S] [CharP S p] [Finite ι]
    [Fintype κ] (x : Pt p ι S) (J₀ J₁ : ι → κ → S) (x₁ y : Pt p ι (psIdl S fun _ : κ => m + 1))
    (h₁ : EffectiveCurveHeights p m x J₀ x₁) (h₂ : EffectiveCurveHeights p m 0 J₁ y) : EffectiveCurveHeights p m x (J₀ + J₁) (x₁ + y) := by
  classical
  have := Fintype.ofFinite ι
  have hz : EffectiveCurveHeights p m (Sum.elim x 0) (Sum.elim J₀ J₁) (Sum.elim x₁ y) := by
    rintro ⟨⟨l | l, j⟩, hj⟩
    · have := h₁ ⟨(l, j), hj⟩
      erw [sumEq_35] at this ⊢
      simpa using this
    · have := h₂ ⟨(l, j), hj⟩
      erw [sumEq_35] at this ⊢
      simpa using this
  have h := (hlength p m S (ι ⊕ ι) κ (Sum.elim x 0) (Sum.elim J₀ J₁)).2 _ hz ι
    (fun l => X (.inl l) + X (.inr l))
  have e1 : (fun i => eval (Sum.elim x 0)
      (X (.inl i) + X (.inr i) : MvPolynomial (ι ⊕ ι) (WittVector p S))) = x := by
    funext i; simp
  have e2 : (fun i k => ∑ l, (eval (Sum.elim x 0) (pderiv l
      (X (.inl i) + X (.inr i) : MvPolynomial (ι ⊕ ι) (WittVector p S)))).coeff 0 *
        Sum.elim J₀ J₁ l k) = J₀ + J₁ := by
    funext i k
    have hc : ∀ a : ι,
        (if i = a then (1 : WittVector p S) else 0).coeff 0 = if i = a then 1 else 0 :=
      fun a => by split_ifs <;> simp
    simp [pderiv_X, Pi.single_apply, Fintype.sum_sum_type, hc]
  have e3A : (fun i => eval₂ (WittVector.map C) (Sum.elim x₁ y)
      (X (.inl i) + X (.inr i) : MvPolynomial (ι ⊕ ι) (WittVector p S))) = x₁ + y := by
    funext i; simp
  rw [e1, e2, e3A] at h
  exact h
/-- 用反证法证明系数恒等式。 -/
theorem constantCoeffEqCoeff_2 {K ι κ Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Fintype κ]
    (x : Pt p ι Ω) (J : ι → κ → Ω) (x' : Pt p ι (psIdl Ω fun _ : κ => m + 1)) (h : EffectiveCurveHeights p m x J x')
    (f : MvPolynomial ι (WittVector p K)) :
    constantCoeff ((mvPolyWittVector p K x' f).coeff 0) = (mvPolyWittVector p K x f).coeff 0 := by
  have h0 : ∀ l, constantCoeff ((x' l).coeff 0) = (x l).coeff 0 := by
    intro l
    have hA := h ⟨(l, 0), Nat.succ_pos m⟩
    have hc : constantCoeff ((x' l - WittVector.map C (x l)).coeff 0 -
        degNeEval p m J (X ⟨(l, 0), Nat.succ_pos m⟩)) = 0 := by
      by_contra hNeA
      have := hA 0 (by rw [mem_support_iff, ← constantCoeff_eq]; exact hNeA)
      simp at this
    have hs : ∀ a b : WittVector p (psIdl Ω fun _ : κ => m + 1),
        (a - b).coeff 0 = a.coeff 0 - b.coeff 0 := fun a b => by
      simpa [WittVector.constantCoeff_apply] using map_sub WittVector.constantCoeff a b
    erw [sumEq_35] at hc
    rw [hs] at hc
    simp only [WittVector.map_coeff, pow_zero, pow_one, map_sub, constantCoeff_C, map_sum,
      map_mul] at hc
    rw [Finset.sum_eq_zero (fun k _ => by erw [constantCoeff_X]; exact mul_zero _)] at hc
    rw [sub_zero] at hc
    exact sub_eq_zero.mp hc
  have hmapAux : (WittVector.map (p := p) (constantCoeff : (psIdl Ω fun _ : κ => m + 1) →+* Ω)).comp
      (WittVector.map (algebraMap K (psIdl Ω fun _ : κ => m + 1))) =
        WittVector.map (p := p) (algebraMap K Ω) := by
    ext a n
    simp [WittVector.map_coeff]
  calc constantCoeff ((mvPolyWittVector p K x' f).coeff 0)
      = (WittVector.map (p := p) (constantCoeff : (psIdl Ω fun _ : κ => m + 1) →+* Ω)
          (mvPolyWittVector p K x' f)).coeff 0 := by
        rw [WittVector.map_coeff]
    _ = (eval₂ (WittVector.map (algebraMap K Ω))
          (fun l => WittVector.map constantCoeff (x' l)) f).coeff 0 := by
        simp only [mvPolyWittVector, coe_eval₂Hom]
        rw [eval₂_comp_left, hmapAux]
        rfl
    _ = (mvPolyWittVector p K x f).coeff 0 := by
        simp only [mvPolyWittVector, coe_eval₂Hom]
        refine evalEq_79 _ _ _ _ 0 fun l r hr => ?_
        obtain rfl := Nat.le_zero.mp hr
        rw [WittVector.map_coeff, h0]
end Arithmetic.V.SubIffFam.AevalEqBindAlgHomCTheory
end
end
end
