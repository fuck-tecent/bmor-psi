import Conjectures.Goldbach.AlreadFieldsDiscriminant.RingOfIntegersGenerators3
import Conjectures.Goldbach.AlreadFieldsDiscriminant.GeneralPosition

/-!
数域 abc 不等式，判别式项与次数项的分离。
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
移植至 4.36.0，沿用有理数证明中的公共结构，改写记号和实例，并补充中文说明。
原文件位于 Arithmetic/project-13/src 下，各节前的编号对应原路径。
-/

/- P.M38318 -/
/- 用相对维数条件推导零空间中的消失结论。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 finrankAux)
/-- 要求l'等条件同时成立。 -/
def MatrixIntermediateFieldCond_3 : Prop := (∀ l l' M M', l ≤ l' → M ≤ M' → arTuple4 l M ≤ arTuple4 l' M') ∧
  ∀ l M, arTuple4 l M ≤ (8 * M + 8) ^ (3 ^ l)
end Arithmetic.ConstTuple
end
end

/- P.M02278 -/
/- 用相对维数条件推导零空间中的消失结论。 -/
section
namespace Arithmetic.ConstTuple
/-- 由定义得arTuple4为零。 -/
theorem valueEqZero_848 (M : ℕ) : arTuple4 0 M = 0 := rfl
/-- 由定义得和式恒等式。 -/
theorem addEqPow_48 (l M : ℕ) : arTuple4 (l + 1) M = 2 * M + arTuple4 l (8 * (2 * M + 1) ^ 2) := rfl
/-- 由整数约束推出arTuple4的上界。 -/
theorem powLePowLeftLe : ∀ (l M M' : ℕ), M ≤ M' → arTuple4 l M ≤ arTuple4 l M'
  | 0, M, M', _ => by simp [valueEqZero_848]
  | l + 1, M, M', h => by
    rw [addEqPow_48, addEqPow_48]
    have h1 : 8 * (2 * M + 1) ^ 2 ≤ 8 * (2 * M' + 1) ^ 2 := by
      have : 2 * M + 1 ≤ 2 * M' + 1 := by omega
      have := Nat.pow_le_pow_left this 2
      omega
    have h2 := powLePowLeftLe l _ _ h1
    omega
/-- 由多项式不等式推出arTuple4的上界。 -/
theorem addBound_555 (l M : ℕ) : arTuple4 l M ≤ arTuple4 (l + 1) M := by
  rw [addEqPow_48]
  have h1 : M ≤ 8 * (2 * M + 1) ^ 2 := by nlinarith
  have h2 := powLePowLeftLe l _ _ h1
  omega
/-- 用归纳法证明arTuple4的上界。 -/
theorem reflLeRflLe (M l l' : ℕ) (h : l ≤ l') : arTuple4 l M ≤ arTuple4 l' M := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (addBound_555 _ M)
/-- 由多项式不等式推出幂的上界。 -/
theorem powBoundAux_1756 (a b : ℕ) : ∀ k : ℕ, 1 ≤ k → a ^ k + b ≤ (a + b) ^ k
  | 0, h => absurd h (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := powBoundAux_1756 a b (k + 1) (by omega)
    have e1 : a ^ (k + 2) = a ^ (k + 1) * a := pow_succ a (k + 1)
    have e2 : (a + b) ^ (k + 2) = (a + b) ^ (k + 1) * (a + b) := pow_succ (a + b) (k + 1)
    have h3 : (a ^ (k + 1) + b) * (a + b) ≤ (a + b) ^ (k + 1) * (a + b) :=
      Nat.mul_le_mul_right _ ih
    have h4 : b ≤ b * b := Nat.le_mul_self b
    rw [e1, e2]
    nlinarith [Nat.zero_le (a ^ (k + 1) * b), Nat.zero_le (b * a)]
/-- 由多项式不等式推出幂的上界。 -/
theorem powBoundAux_1366 (M : ℕ) : 8 * (8 * (2 * M + 1) ^ 2) + 8 + 2 * M ≤ (8 * M + 8) ^ 3 := by
  nlinarith [Nat.zero_le (M * M * M), Nat.zero_le (M * M), Nat.zero_le M]
/-- 由整数约束推出arTuple4的上界。 -/
theorem powBoundAux_1659 : ∀ (l M : ℕ), arTuple4 l M ≤ (8 * M + 8) ^ (3 ^ l)
  | 0, M => by simp [valueEqZero_848]
  | l + 1, M => by
    rw [addEqPow_48]
    set X := 8 * (2 * M + 1) ^ 2 with hX
    have ih := powBoundAux_1659 l X
    have hk : 1 ≤ 3 ^ l := Nat.one_le_pow _ _ (by norm_num)
    have h1 : (8 * X + 8) ^ (3 ^ l) + 2 * M ≤ (8 * X + 8 + 2 * M) ^ (3 ^ l) :=
      powBoundAux_1756 _ _ _ hk
    have h2 : (8 * X + 8 + 2 * M) ^ (3 ^ l) ≤ ((8 * M + 8) ^ 3) ^ (3 ^ l) :=
      Nat.pow_le_pow_left (by rw [hX]; exact powBoundAux_1366 M) _
    have h3 : ((8 * M + 8) ^ 3) ^ (3 ^ l) = (8 * M + 8) ^ (3 ^ (l + 1)) := by
      rw [← pow_mul, pow_succ 3 l, Nat.mul_comm (3 ^ l) 3]
    omega
/-- 由l'推出该结论。 -/
theorem powBoundLeTrans : MatrixIntermediateFieldCond_3 := by
  refine ⟨fun l l' M M' hl hM => ?_, powBoundAux_1659⟩
  exact le_trans (powLePowLeftLe l M M' hM) (reflLeRflLe M' l l' hl)
end Arithmetic.ConstTuple
end

/- P.M56307 -/
/- 用相对维数条件推导零空间中的消失结论。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
section hsAux_3
open WVD MvPolynomial
open scoped Polynomial
/-- 用归纳法证明所需的H存在。 -/
theorem constantCoeffEqZero_8 (l M : ℕ) : ∀ {σ α k : Type} [Field k] [Infinite k] {w rk : σ → ℕ}
    {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}, LocSm2 w rk T →
    ∀ (P : MvPolynomial σ k) (N s : ℕ), P ≠ 0 → P ∈ supported k {v | rk v < l} → PolyH w N P →
      0 < s → N ≤ M * s → ∃ H : MvPolynomial σ k, H ≠ 0 ∧ PolyH w (arTuple4 l M) H ∧
        ∀ τ, ConstSaturation rk τ → TopConst T τ → SuppFinsupp w s (τ P) → constantCoeff (τ H) = 0 := by
  induction l generalizing M with
  | zero =>
    intro σ α k _ _ w rk T hT P N s hP hl hN hs hM
    refine ⟨1, one_ne_zero, ?_, ?_⟩
    · simpa [arTuple4] using PolyH.C (w := w) 0 (1 : k)
    · intro τ _ _ h
      exfalso
      have h0 : ({v | rk v < 0} : Set σ) = ∅ := by simp
      rw [h0, supported_empty, Algebra.mem_bot] at hl
      obtain ⟨c, rfl⟩ := hl
      rw [AlgHom.commutes] at h
      have hc : c ≠ 0 := by rintro rfl; simp at hP
      have := h 0 (by simp [mem_support_iff, hc])
      simp at this
      omega
  | succ l ih =>
    intro σ α k _ _ w rk T hT P N s hP hl hN hs hM
    obtain ⟨H, U, P₁, r, hH, hAevalEqAlgebraMap_4, hPU, hSphereMembership_3, hmul⟩ := split w hP hN hs hM
    have hd : P₁ ∣ P := ⟨U, by rw [hPU, mul_comm]⟩
    have hP₁ : P₁ ≠ 0 := by rintro rfl; simp at hPU; exact hP hPU
    have hN₁ := hN.actA hP hd
    have hl₁ := qMemSupp hl hP hd
    obtain ⟨Q, hPQ, polyH12, hQl, hQ⟩ := evalEqZero13 (t := (s - 1) / 2) hT hP₁ hN₁ hl₁
      (fun F a hF hFa => by have := hmul F a hF hFa; omega)
    have hs' : 0 < s - (s - 1) / 2 := by omega
    have hM' : N ≤ 2 * M * (s - (s - 1) / 2) := by
      calc N ≤ M * s := hM
        _ ≤ M * (2 * (s - (s - 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    obtain ⟨R, N', s', hR, lastAux_6, commuteAux_56, hs'', latticeCondM, castAux_96⟩ :=
      elim hT.hValuePos_10 hT.iEqJ hP₁ hPQ hl₁ hQl hN₁ polyH12 hs' hM'
    obtain ⟨H', hHAux, hMulVecMulVecEq, hHHHs⟩ := ih (8 * (2 * M + 1) ^ 2) hT R N' s' hR lastAux_6 commuteAux_56 hs'' latticeCondM
    refine ⟨H * H', mul_ne_zero hH hHAux, ?_, fun τ ht hc h => ?_⟩
    · show PolyH w (2 * M + arTuple4 l (8 * (2 * M + 1) ^ 2)) (H * H')
      exact hAevalEqAlgebraMap_4.mul hMulVecMulVecEq
    rw [map_mul, map_mul]
    by_cases hU : constantCoeff (τ U) = 0
    · obtain ⟨G, hG⟩ := hSphereMembership_3
      have : constantCoeff (τ H) ^ r = 0 := by
        rw [← map_pow, ← map_pow, hG, map_mul, map_mul, hU, zero_mul]
      rw [eq_zero_of_pow_eq_zero this, zero_mul]
    · rw [hPU, map_mul] at h
      have h₁ := h.aAux hU
      rw [hHHHs τ ht hc (castAux_96 τ ht (h₁.mono (by omega)) (hQ τ hc s h₁)), mul_zero]
end hsAux_3
section hsAux_4
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 finrankAux)
/-- 用反证法证明两项为零。 -/
theorem qEqZero_4 (d n M : ℕ) : ∀ (p : ℕ) [Fact p.Prime], arTuple2 d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : psIdl K fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ smDep p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ arTuple2 d n M) → Q ∈ smDep4 _ K (wittVec2 p K ω) 1 θ) →
          Q = 0 := by
  intro p _ hAdjoinMembership K _ _ _ N θ Q hθ hN hQ hω
  have hMulEq_149 : arTuple4 (n * d) M < p := hAdjoinMembership
  by_contra hAevalGtElim
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ n / p := by positivity
  have hNsCore : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    refine Nat.floor_le_of_le ?_
    have h1 := (Nat.lt_floor_add_one (θ * ((p : ℝ) ^ n / p))).le
    calc N * ((p : ℝ) ^ n / p) ≤ M * θ * ((p : ℝ) ^ n / p) := mul_le_mul_of_nonneg_right hN hq
      _ = M * (θ * ((p : ℝ) ^ n / p)) := mul_assoc _ _ _
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg M)
  obtain ⟨H, hH, hAevalEqAlgebraMap_4, hPeriodicEq_2⟩ := constantCoeffEqZero_8 (n * d) M (WVD.dep37 (p := p) (n := d) (k := K))
      (rename ArFm.polyMvP3 Q) _ _
    (fun h => hAevalGtElim (rename_injective ArFm.polyMvP3 ArFm.injInr3 (by simpa using h)))
    (ArFm.renameMemSupp Q) (ArFm.renameA hQ) (Nat.succ_pos _) hNsCore
  obtain ⟨H₀, rfl, hdegAux⟩ := WVD.LeNeZeroRenameEq.renameEqDeg hMulEq_149 hAevalEqAlgebraMap_4
  refine hH ?_
  rw [ArFm.gEqZero3 hMulEq_149 hdegAux fun ω h => ?_, map_zero]
  have h2 := hPeriodicEq_2 (WVD.trans (wittVec2 p K ω)) (WVD.suppToSubr _) (WVD.shiftGt4 _) (by
    rw [ArFm.rename4]
    exact ArFm.rename2 hθ (hω ω h))
  rw [WVD.constCoeff3, WVD.ev, aeval_rename] at h2
  simpa [Function.comp_def, wittVecE8, aeval_eq_eval] using h2
end hsAux_4
end Arithmetic.ConstTuple
end
end

/- P.M60053 -/
/- 用相对维数条件推导零空间中的消失结论。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 finrankAux)
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {K : Type} [Field K]
/-- 用反证法证明维数的上界。 -/
theorem finrankLeDep {b : Submodule K (DualCarrier p dep K N)} {F : psIdl K dep} {z : Pt p ι K} {θ : ℝ}
    (hF : ev K dep z F ≠ 0) (hb : ∀ Q ∈ smDep6 p dep K 1 θ, F * Q ∈ mvPolyIffAeval p dep K N b) :
    (Module.finrank K (smDep6 p dep K 1 θ) : ℝ) ≤
        finrankAux (natEqPoly p dep K N (smDep4 dep K z (valLtOne2 Finset.univ) θ)) b := by
  have hF0 : F ≠ 0 := by
    rintro rfl
    simp at hF
  have hinj : Function.Injective (LinearMap.mulLeft K F) := fun a b h => mul_left_cancel₀ hF0 h
  have h1 : valLtOne2 (Finset.univ : Finset ι) = 1 := by
    funext l
    simp [valLtOne2]
  have := finrankBound_25 (a := natEqPoly p dep K N (smDep4 dep K z (valLtOne2 Finset.univ) θ)) (b := b)
    (M := (smDep6 p dep K 1 θ).map (LinearMap.mulLeft K F))
        (by rintro _ ⟨Q, hQ, rfl⟩; exact hb Q hQ) (by
      rw [depEq_12, h1, Submodule.disjoint_def]
      rintro _ ⟨Q, hQ, rfl⟩ ⟨h2, -⟩
      have h3 : algIndepEqZero dep K z Q ∈ smDep7 p dep K 1 θ := qMemDep_7 hF h2
      have h4 := depMem16 (fun _ => zero_le_one) z hQ
      have h5 : algIndepEqZero dep K z Q = 0 := by
        by_contra h6Aux
        obtain ⟨a, ha⟩ := support_nonempty.2 h6Aux
        exact lt_asymm (depIffSupp5.1 h3 a ha) (depIffSupp4.1 h4 a ha)
      have h7 := trdeg2 (-z) z Q
      rw [h5, map_zero, neg_add_cancel, depEqHom] at h7
      simp [show Q = 0 from h7])
  rw [← (Submodule.equivMapOfInjective _ hinj _).finrank_eq] at this
  rw [finrankAux, le_sub_iff_add_le]
  exact_mod_cast this
end
end Arithmetic.ConstTuple
end
end

/- P.M81492 -/
/- 分离数域次数、判别式与显式常数的贡献。 -/
section
noncomputable section
namespace APF.PPM.WCP.SigDep
open MvPolynomial WVD
section opTgt
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} {m : ℕ} {a a' b b' : WittVector p S}
/-- 汇集base、diff等数据。 -/
structure SuccH (Φ : WVD.MulSubgroups S) (m : ℕ) (a b : WittVector p S) : Prop where
  base : AnalyticAtH Φ 0 m b
  diff : AnalyticAtH Φ (-1) m (a - b)
/-- 化简后证明AnalyticAtH。 -/
theorem SuccH.left (hm : Monotone Φ.F) (h : SuccH Φ m a b) : AnalyticAtH Φ 0 m a := by
  simpa using (h.diff.mono hm (by norm_num : (-1 : ℤ) ≤ 0)).add h.base
/-- 整理多项式得SuccH。 -/
theorem SuccH.midFldGt (h : SuccH Φ m a b) (h' : SuccH Φ m a' b') : SuccH Φ m (a - a') (b - b') := by
  refine ⟨by simpa [sub_eq_add_neg] using h.base.add h'.base.exAlgClos, ?_⟩
  have : a - a' - (b - b') = a - b + -(a' - b') := by ring
  rw [this]
  exact h.diff.add h'.diff.exAlgClos
/-- 整理多项式得SuccH。 -/
theorem SuccH.mul (hm : Monotone Φ.F) (h : SuccH Φ m a b) (h' : SuccH Φ m a' b') : SuccH Φ m (a * a') (b * b') := by
  refine ⟨(h.base.mul h'.base).ofeqA (by simp), ?_⟩
  have : a * a' - b * b' = (a - b) * a' + b * (a' - b') := by ring
  rw [this]
  exact ((h.diff.mul (h'.left hm)).ofeqA (by simp)).add ((h.base.mul h'.diff).ofeqA (by simp))
/-- 用归纳法证明SuccH。 -/
theorem SuccH.pow (hm : Monotone Φ.F) (h : SuccH Φ m a b) (e : ℕ) : SuccH Φ m (a ^ e) (b ^ e) := by
  induction e with
  | zero => exact ⟨by simpa using AnalyticAtH.ackMem, by simpa using AnalyticAtH.aevalIff⟩
  | succ e ih => rw [pow_succ, pow_succ]; exact ih.mul hm h
end opTgt
/-- 取evalIffEval为![![1, 0, 1] v, 4, 5]。 -/
def evalIffEval (v : Fin 3) : Fin 3 → Fin 7 := ![![1, 0, 1] v, 4, 5]
/-- 取differentiableOnE为![0, 1]。 -/
def differentiableOnE : Fin 2 → Fin 7 := ![0, 1]
/-- 由revert推出evalIffEval不等。 -/
theorem parNeZero (v k : Fin 3) : evalIffEval v k ≠ 6 := by revert v k; decide
/-- 由revert推出differentiableOnE不等。 -/
theorem revertAckMembershipNe (k : Fin 2) : differentiableOnE k ≠ 6 := by revert k; decide
/-- 由revert推出属于ackMem。 -/
theorem ackMembershipMembership (v k : Fin 3) : evalIffEval v k ∈ ackMem := by revert v k; decide
/-- 由revert推出属于ackMem。 -/
theorem ackMembershipMembership_2 (k : Fin 2) : differentiableOnE k ∈ ackMem := by revert k; decide
/-- 由ite_eq_right推出depAux_17恒等式。 -/
theorem nEq_31 {n : ℕ} {l : Fin 7} (h : l ≠ 6) : depAux_17 n l = n := ite_eq_right h
/-- 由整数约束推出和式的上界。 -/
theorem addBound_93 (m : ℕ) (l : Fin 7) : depAux_17 (m + 1) l ≤ m + 1 := by unfold depAux_17; split_ifs <;> omega
/-- 由nEq_31推出depA恒等式。 -/
theorem nEqEq_2 (n : ℕ) (v k : Fin 3) : depA 3 n k = depAux_17 n (evalIffEval v k) := (nEq_31 (parNeZero v k)).symm
/-- 由nEq_31推出depA恒等式。 -/
theorem nEqEq (n : ℕ) (k : Fin 2) : depA 2 n k = depAux_17 n (differentiableOnE k) := (nEq_31 (revertAckMembershipNe k)).symm
section ring
variable {A B : Type} [CommRing A] [CommRing B] (v : Fin 3) (e : ℕ)
/-- 逐点定义singleAux。 -/
def singleAux (w : Fin 7 → A) (k : Fin 2) : A := sig v e (fun i => w (evalIffEval v i)) (differentiableOnE k)
/-- 化简后证明sig恒等式。 -/
theorem sigE (f : A →+* B) (z : Fin 3 → A) (k : Fin 2) :
    f (sig v e z (differentiableOnE k)) = sig v e (fun i => f (z i)) (differentiableOnE k) := by
  fin_cases v <;> fin_cases k <;> simp [sig, differentiableOnE]
/-- 由sigE推出singleAux恒等式。 -/
theorem singleEq_83 (f : A →+* B) (w : Fin 7 → A) (k : Fin 2) : f (singleAux v e w k) = singleAux v e (fun l => f (w l)) k :=
  sigE v e f _ k
/-- 逐点验证singleAux恒等式。 -/
theorem singleEqSig (z : Fin 3 → A) (k : Fin 2) : singleAux v e (sig v e z) k = sig v e z (differentiableOnE k) := by
  have : (fun i => sig v e z (evalIffEval v i)) = z := by
    funext i
    fin_cases v <;> fin_cases i <;> rfl
  rw [singleAux, this]
end ring
section lmIff
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} {m : ℕ} (v : Fin 3) (e : ℕ)
/-- 由整数约束推出AnalyticAtH。 -/
theorem sigAux_3 (hm : Monotone Φ.F) {z : Fin 3 → WittVector p S} (hz : ∀ i, AnalyticAtH Φ 1 m (z i)) (k : Fin 2) :
    AnalyticAtH Φ (e + 1 : ℕ) m (sig v e z (differentiableOnE k)) := by
  have h0 : AnalyticAtH Φ (e + 1 : ℕ) m (z 0) := (hz 0).mono hm (by omega)
  have h1 : AnalyticAtH Φ (e + 1 : ℕ) m (z 1 ^ e * z 2) := (((hz 1).pow e).mul (hz 2)).ofeqA (by simp)
  have h2 : AnalyticAtH Φ (e + 1 : ℕ) m (z 1 ^ e * z 2 - z 0) := by rw [sub_eq_add_neg]; exact h1.add h0.exAlgClos
  fin_cases v <;> fin_cases k
  · exact h1
  · exact h0
  · exact h0
  · exact h1
  · exact h2
  · exact h0
/-- 由h0推出SuccH。 -/
theorem sigAux_4 (hm : Monotone Φ.F) {z z' : Fin 3 → WittVector p S} (hz : ∀ i, SuccH Φ m (z i) (z' i)) (k : Fin 2) :
    SuccH Φ m (sig v e z (differentiableOnE k)) (sig v e z' (differentiableOnE k)) := by
  have h0 := hz 0
  have h1 := ((hz 1).pow hm e).mul hm (hz 2)
  have h2 := h1.midFldGt h0
  fin_cases v <;> fin_cases k
  · exact h1
  · exact h0
  · exact h0
  · exact h1
  · exact h2
  · exact h0
end lmIff
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} (v : Fin 3) (e : ℕ)
variable (p K m) in
/-- 逐点定义srMem。 -/
def srMem : Pt p (Fin 2) (psIdl K (depAux_17 (m + 1))) :=
  fun k => aevalId p (depAux_17 (m + 1)) K (differentiableOnE k) - singleAux v e (aevalId p (depAux_17 (m + 1)) K) k
variable (K m) in
/-- 由rename构造fIff。 -/
def fIff : psIdl K (depA 3 (m + 1)) →ₐ[K] psIdl K (depAux_17 (m + 1)) := rename (elimInrDep2 (evalIffEval v) (nEqEq_2 (m + 1) v))
/-- 逐点验证fIff恒等式。 -/
theorem fIffEqSingle (Q : psIdl K (depA 2 (m + 1))) :
    fIff K m v (ev K _ (sigA p K m v e) Q) = ev K _ (singleAux v e (aevalId p (depAux_17 (m + 1)) K)) Q := by
  rw [sfE]
  congr 2
  funext k
  have hx : sigA p K m v e k = sig v e (aevalId p (depA 3 (m + 1)) K) (differentiableOnE k) := by fin_cases k <;> rfl
  rw [Pt.map, hx, sigE, singleAux]
  congr 1
  funext i
  exact wittEqEval (nEqEq_2 (m + 1) v) i
/-- 化简后证明AnalyticAtH。 -/
theorem univGt {l : Fin 7} (hl : l ≠ 6) :
    AnalyticAtH (dep4 p (depAux_17 (m + 1)) K (m + 1) Finset.univ) 1 m (aevalId p (depAux_17 (m + 1)) K l) := by
  simpa [nEq_31 hl] using depMem3 (p := p) (dep := depAux_17 (m + 1)) (K := K) (n := m + 1) Finset.univ l m
/-- 由sigAux_3推出AnalyticAtH。 -/
theorem depUniv_3 (k : Fin 2) : AnalyticAtH (dep4 p (depAux_17 (m + 1)) K (m + 1) Finset.univ) (e + 1 : ℕ) m
    (singleAux v e (aevalId p (depAux_17 (m + 1)) K) k) :=
  sigAux_3 v e monotoneDep (fun i => univGt (parNeZero v i)) k
/-- 由整数约束推出AnalyticAtH。 -/
theorem depUniv_2 (k : Fin 2) :
    AnalyticAtH (dep4 p (depAux_17 (m + 1)) K (m + 1) Finset.univ) (e + 1 : ℕ) m (srMem p K m v e k) := by
  rw [srMem, sub_eq_add_neg]
  exact ((univGt (revertAckMembershipNe k)).mono monotoneDep (by omega)).add (depUniv_3 v e k).exAlgClos
/-- 由整数约束推出SuccH。 -/
theorem depAckMembership_2 (y : Pt p (Fin 7) K) {l : Fin 7} (hl : l ≠ 6) (hl' : l ∈ ackMem) :
    SuccH (dep10 (depAux_17 (m + 1)) K (m + 1) ackMem y) m (aevalId p (depAux_17 (m + 1)) K l)
      (Pt.map (C : K →+* psIdl K (depAux_17 (m + 1))) y l) := by
  refine ⟨AnalyticAtH.coeffEqSupp (algebraMapMemDep_2 y) (y l), ?_⟩
  simpa [nEq_31 hl, hl'] using depMem9 (dep := depAux_17 (m + 1)) (n := m + 1) ackMem y l (m := m)
    (by rw [nEq_31 hl]; omega)
/-- 改写后证明AnalyticAtH。 -/
theorem depAckMembership (z : Fin 3 → ℤ) (k : Fin 2) :
    AnalyticAtH (dep10 (depAux_17 (m + 1)) K (m + 1) ackMem (wittVec2 p K (sig v e z))) (-1) m (srMem p K m v e k) := by
  set y := wittVec2 p K (sig v e z) with hy
  have h1 := depAckMembership_2 (m := m) y (revertAckMembershipNe k) (ackMembershipMembership_2 k)
  have h2 := sigAux_4 v e (monotoneDep_2 y) (fun i => depAckMembership_2 (m := m) y (parNeZero v i) (ackMembershipMembership v i)) k
  have h3 := (h1.midFldGt h2).diff
  have h4 : singleAux v e (Pt.map (C : K →+* psIdl K (depAux_17 (m + 1))) y) k = Pt.map (C : K →+* psIdl K (depAux_17 (m + 1))) y (differentiableOnE k) := by
    rw [hy, Pt.wittVecE4]
    have := singleEq_83 v e (Int.castRingHom (WittVector p (psIdl K (depAux_17 (m + 1))))) (sig v e z) k
    rw [singleEqSig] at this
    exact this.symm
  rw [singleAux] at h4
  rwa [h4, sub_self, sub_zero] at h3
/-- 逐点验证和式恒等式。 -/
theorem aevalEqEqSupport (P : psIdl K (depA 2 (m + 1))) :
    ev K _ (fun k => aevalId p (depAux_17 (m + 1)) K (differentiableOnE k)) P = ∑ I ∈ (isRelBind p _ K P).support,
      fIff K m v (ev K _ (sigA p K m v e) (D p K I P)) * ev K _ (srMem p K m v e) (monomial I 1) := by
  have : (fun k => aevalId p (depAux_17 (m + 1)) K (differentiableOnE k)) = singleAux v e (aevalId p (depAux_17 (m + 1)) K) + srMem p K m v e := by
    funext k; simp [srMem]
  rw [this, eval10 _ _ P subset_rfl]
  simp only [fIffEqSingle]
/-- 整理多项式得属于smDep。 -/
theorem fIffMemSubmDep {P : psIdl K (depA 2 (m + 1))} {δ : ℝ} (hδ : P ∈ smDep p _ K 1 δ) (I : ProjH (depA 2 (m + 1))) :
    fIff K m v (ev K _ (sigA p K m v e) (D p K I P)) * ev K _ (srMem p K m v e) (monomial I 1) ∈
      smDep p (depAux_17 (m + 1)) K 1 ((e + 1) * δ) := by
  classical
  have h1 := depMemDep (addBound_93 m) (depUniv_3 v e) (depMem I hδ)
  have hI : (monomial I 1 : psIdl K (depA 2 (m + 1))) ∈ smDep p _ K 1 (idlEqP p 1 I) :=
    depIffSupp.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  have h2 := depMemDep (addBound_93 m) (depUniv_2 v e) hI
  rw [fIffEqSingle]
  convert mulDep h1 h2 using 2
  push_cast; ring
/-- 由qDep2推出属于smDep4。 -/
theorem subringMembershipMemSubmDep (z : Fin 3 → ℤ) {θ : ℝ} {I : ProjH (depA 2 (m + 1))} (hI : θ < idlEqP p 1 I) :
    ev K _ (srMem p K m v e) (monomial I 1) ∈ smDep4 _ K (wittVec2 p K (sig v e z)) (valLtOne2 ackMem) θ :=
  qDep2 (depMemSubmDep_5 (addBound_93 m) (depAckMembership v e z) I) hI
end APF.PPM.WCP.SigDep
end
end

/- P.M87969 -/
/- 逐个消去维特坐标，控制导数理想与加权次数。 -/
section
noncomputable section
namespace APF.PPM.WCP.SigDep
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} (v : Fin 3) (e : ℕ)
variable (m) in
/-- 取elimInr_9为⟨(4, 0), Nat.succ_pos m⟩。 -/
def elimInr_9 : inrE (depAux_17 (m + 1)) := ⟨(4, 0), Nat.succ_pos m⟩
variable (p K m) in
/-- 用幂运算定义stabRenaming。 -/
def stabRenaming : psIdl K (depAux_17 (m + 1)) := X (elimInr_9 m) ^ p ^ m - X (elimInr_5 (m + 1))
/-- 清分母后证明幂为一。 -/
theorem elimInrEqOne_2 : ((p ^ m : ℕ) : ℝ) * natBd p (elimInr_9 m) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have : natBd p (elimInr_9 m) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1) := rfl
  rw [this]
  push_cast
  field_simp
  ring
/-- 改写后证明和式为一。 -/
theorem elimInrEqOne : natBd p (elimInr_5 (m + 1)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have : natBd p (elimInr_5 (m + 1)) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ 1 := rfl
  rw [this, div_self (pow_ne_zero _ hp)]
/-- 由sub_mem推出属于smDep2。 -/
theorem matrixZModMemSubmDep_2 {ω : Fin 7 → ℝ} (h4 : ω 4 = 1) (h6Aux : ω 6 = 1) : stabRenaming p K m ∈ smDep2 p _ K ω 1 := by
  refine sub_mem ?_ ?_
  · have := depDep2 (p := p) (K := K) (ω := ω) (elimInr_9 m) (p ^ m)
    rwa [show ω (elimInr_9 m).1.1 = 1 from h4, one_mul, elimInrEqOne_2] at this
  · have := depDep2 (p := p) (K := K) (ω := ω) (elimInr_5 (m + 1)) 1
    rwa [show ω (elimInr_5 (m + 1)).1.1 = 1 from h6Aux, elimInrEqOne, pow_one, Nat.cast_one, mul_one, mul_one] at this
/-- 由depDep2推出属于smDep2。 -/
theorem elimInrMemSubmDep_2 {ω : Fin 7 → ℝ} (h6Aux : ω 6 = 1) (k : ℕ) :
    (X (elimInr_5 (m + 1)) ^ k : psIdl K (depAux_17 (m + 1))) ∈ smDep2 p _ K ω k := by
  have := depDep2 (p := p) (K := K) (ω := ω) (elimInr_5 (m + 1)) k
  rwa [show ω (elimInr_5 (m + 1)).1.1 = 1 from h6Aux, elimInrEqOne, mul_one, mul_one] at this
/-- 改写后证明algIndepEqZero恒等式。 -/
theorem depEq_35 {ι : Type} {dep : ι → ℕ} (y : ι → ℤ) (w : inrE dep) (h : w.1.2 = 0) :
    algIndepEqZero dep K (wittVec2 p K y) (X w) = C (y w.1.1 : K) + X w := by
  have hX : (aevalId p dep K w.1.1).coeff w.1.2 = X w := by rw [← depEqCoeff (K := K), depEqQ]
  rw [algIndepEqZero, depEqCoeff, ← hX, h, Pi.add_apply, WittVector.add_coeff_zero, Pt.map, WittVector.map_coeff, wittVecE8]
/-- 整理多项式得algIndepEqZero恒等式。 -/
theorem wittVectorEqMatrixZMod [CharP K p] (z : Fin 3 → ℤ) : algIndepEqZero _ K (wittVec2 p K (sig v e z)) (stabRenaming p K m) = stabRenaming p K m := by
  have hz : ((z 1 : ℤ) : K) ^ p ^ m = z 1 := map_intCast (iterateFrobenius K p m) (z 1)
  have h4 : algIndepEqZero _ K (wittVec2 p K (sig v e z)) (X (elimInr_9 m)) = C (z 1 : K) + X (elimInr_9 m) := depEq_35 (sig v e z) _ rfl
  have h6Aux : algIndepEqZero _ K (wittVec2 p K (sig v e z)) (X (elimInr_5 (m + 1))) = C (z 1 : K) + X (elimInr_5 (m + 1)) :=
    depEq_35 (sig v e z) _ rfl
  rw [stabRenaming, map_sub, map_pow, h4, h6Aux, add_pow_char_pow, ← map_pow, hz]
  ring
/-- 改写后证明属于smDep4。 -/
theorem matrixZModMemSubmDep [CharP K p] (z : Fin 3 → ℤ) {θ : ℝ} {i : ℕ} (hi : θ < i) :
    stabRenaming p K m ^ i ∈ smDep4 _ K (wittVec2 p K (sig v e z)) (valLtOne2 ackMem) θ := by
  show algIndepEqZero _ K (wittVec2 p K (sig v e z)) (stabRenaming p K m ^ i) ∈ smDep7 p _ K (valLtOne2 ackMem) θ
  rw [map_pow, wittVectorEqMatrixZMod]
  have h := matrixZModMemSubmDep_2 (p := p) (K := K) (m := m) (ω := valLtOne2 ackMem) (by simp [valLtOne2, ackMem]) (by simp [valLtOne2, ackMem])
  exact qDep2 (qDep5 (powDep2 h i)) (by simpa using hi)
/-- 分情形证明属于Fin。 -/
theorem split [CharP K p] {g θ N : ℝ} {k : ℕ} (hk : g + θ < k) {B : psIdl K (depAux_17 (m + 1))}
    (hB : X (elimInr_9 m) ^ (p ^ m * k) * B ∈ smDep5 p _ K N) :
    X (elimInr_9 m) ^ (p ^ m * k) * B ∈ ((⨅ z : Fin 3 → ℤ, smDep4 _ K (wittVec2 p K (sig v e z)) (valLtOne2 ackMem) θ) ⊓ smDep5 p _ K N) ⊔
      (smDep7 p _ K (valLtOne2 {6}) g ⊓ smDep5 p _ K N) := by
  have hB' : B ∈ smDep6 p _ K 1 (N - k) := by
    have := qMemSubmDep_10 hB
    rwa [Pi.one_apply, one_mul, Nat.cast_mul, mul_right_comm, elimInrEqOne_2, one_mul] at this
  have hx : (X (elimInr_9 m) ^ p ^ m : psIdl K (depAux_17 (m + 1))) = stabRenaming p K m + X (elimInr_5 (m + 1)) := by rw [stabRenaming, sub_add_cancel]
  rw [pow_mul, hx, add_pow, Finset.sum_mul]
  refine sum_mem fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have hN : stabRenaming p K m ^ i * X (elimInr_5 (m + 1)) ^ (k - i) * B ∈ smDep5 p _ K N := by
    have h := mulDep3 (powDep2 (matrixZModMemSubmDep_2 (p := p) (K := K) (m := m) (ω := 1) rfl rfl) i) (elimInrMemSubmDep_2 rfl (k - i))
    convert mulMemDep_9 (qDep h) hB' using 2
    rw [Nat.cast_sub hik]; ring
  by_cases hθ : θ < i
  · refine Submodule.mem_sup_left ⟨(Submodule.mem_iInf _).2 fun z => ?_, hN⟩
    rw [mul_assoc]
    exact mulDep5 (valNonneg21 _) (matrixZModMemSubmDep v e z hθ) _
  · refine Submodule.mem_sup_right ⟨?_, hN⟩
    rw [mul_comm (stabRenaming p K m ^ i), mul_assoc]
    refine mulSmDep (valNonneg21 _) (qDep2 (qDep5 (elimInrMemSubmDep_2 (by simp [valLtOne2]) (k - i))) ?_) _
    rw [Nat.cast_sub hik]
    linarith [not_lt.1 hθ]
omit [Fact p.Prime] in
/-- 由rename_X推出fIff恒等式。 -/
theorem fIffEqElimInr : fIff K m v (X (succPos m)) = X (elimInr_9 m) := rename_X _ _
/-- 改写后证明elimInr_9。 -/
theorem elimInrDvdFIff {A : psIdl K (depA 3 (m + 1))} {s : ℝ} (hA : A ∈ sm101 p K m s) :
    X (elimInr_9 m) ^ (p ^ m * ⌊s⌋₊) ∣ fIff K m v A := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [← fIffEqElimInr v, ← map_pow]
  refine map_dvd _ (powDvdA2 fun a ha => ?_)
  have h1 : s ≤ (a (succPos m) : ℝ) / (p : ℝ) ^ m := hA ha
  have h2 : (⌊s⌋₊ : ℝ) ≤ (a (succPos m) : ℝ) / (p : ℝ) ^ m :=
    (Nat.cast_le.2 (Nat.floor_mono h1)).trans (Nat.floor_le (by positivity))
  rw [le_div_iff₀ (by positivity), mul_comm] at h2
  exact_mod_cast h2
end APF.PPM.WCP.SigDep
end
end

/- P.M96923 -/
/- 逐个消去维特坐标，控制导数理想与加权次数。 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)
/-- 由ev构造supId。 -/
def supId : psIdl K (depA 2 (m + 1)) →ₐ[K] psIdl K (depAux_17 (m + 1)) :=
  ev K _ ![aevalId p (depAux_17 (m + 1)) K 0, aevalId p (depAux_17 (m + 1)) K 1]
/-- 用下确界定义submAux_314。 -/
def submAux_314 (v : Fin 3) (e : ℕ) (θ : ℝ) : Submodule K (psIdl K (depAux_17 (m + 1))) :=
  ⨅ z : Fin 3 → ℤ, smDep4 _ K (wittVec2 p K (sig v e z)) (valLtOne2 ackMem) θ
/-- 用下确界定义submAux_210。 -/
def submAux_210 (v : Fin 3) (θ : ℝ) : Submodule K (psIdl K (depAux_17 (m + 1))) :=
  ⨅ z : Fin 2 → ℤ, smDep4 _ K (wittVec2 p K (univToList_2 v z)) (valLtOne2 Finset.univ) θ
variable {p K m}
omit [Fact p.Prime] in
/-- 逐点验证supId恒等式。 -/
private theorem supEqEqAevalEq : supId p K m = ev K _ fun k => aevalId p (depAux_17 (m + 1)) K (SigDep.differentiableOnE k) := by
  rw [supId]
  congr 1
  funext k
  fin_cases k <;> rfl
/-- 逐点验证属于smDep。 -/
theorem supEq_7 {ω : Fin 7 → ℝ} {γ : ℝ} {P : psIdl K (depA 2 (m + 1))} (h : P ∈ smDep p _ K ![ω 0, ω 1] γ) :
    supId p K m P ∈ smDep p _ K ω γ := by
  have hω : ![ω 0, ω 1] = fun k => ω (SigDep.differentiableOnE k) := by funext k; fin_cases k <;> rfl
  rw [supEqEqAevalEq, SigDep.evalEqRename (SigDep.nEqEq (m + 1))]
  exact SigDep.renameSmDep _ (hω ▸ h)
/-- 分情形证明属于submAux_314。 -/
theorem supEqMemSubm [CharP K p] {v : Fin 3} {e : ℕ} (he : 1 ≤ e) {g₀ g θ δ ρ N : ℝ} {P : psIdl K (depA 2 (m + 1))}
    {R : psIdl K (depAux_17 (m + 1))} (hP : P ∈ sm122 p K m v e g₀) (hδ : P ∈ smDep p _ K 1 δ) (hR : R ∈ smDep p _ K 1 ρ)
    (hθ : 0 ≤ θ) (hg : g + θ + (e + m + 1) * θ + 1 ≤ g₀) (hN : (e + 1) * δ + ρ < N) :
    supId p K m P * R ∈ (submAux_314 p K m v e θ ⊓ smDep5 p _ K N) ⊔ (smDep7 p _ K (valLtOne2 {6}) g ⊓ smDep5 p _ K N) := by
  rw [supEqEqAevalEq, SigDep.aevalEqEqSupport v e, Finset.sum_mul]
  refine sum_mem fun I _ => ?_
  have hdegAux := SigDep.qDep3 (mulDep (SigDep.fIffMemSubmDep v e hδ I) hR) hN
  by_cases hI : θ < idlEqP p 1 I
  ·
    refine Submodule.mem_sup_left ⟨(Submodule.mem_iInf _).2 fun z => ?_, hdegAux⟩
    rw [mul_comm (SigDep.fIff K m v _), mul_assoc]
    exact mulDep5 (SigDep.valNonneg21 _) (SigDep.subringMembershipMemSubmDep v e z hI) _
  ·
    obtain ⟨B, hB⟩ := SigDep.elimInrDvdFIff v (smIffSig.1 hP I)
    have hk : g + θ < ⌊g₀ - (e + m + 1) * idlEqP p 1 I⌋₊ := by
      have h1 : (e + m + 1 : ℝ) * idlEqP p 1 I ≤ (e + m + 1) * θ :=
        mul_le_mul_of_nonneg_left (not_lt.1 hI) (by positivity)
      linarith [Nat.sub_one_lt_floor (g₀ - (e + m + 1) * idlEqP p 1 I)]
    rw [hB, mul_assoc, mul_assoc] at hdegAux ⊢
    exact SigDep.split v e hk hdegAux
end APF.PPM.WCP
end
end

/- P.M67784 -/
/- 估计数域上用消失条件构造的格表达式。 -/
section
noncomputable section
namespace APF.PPM.WCP.SuppWt
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {ω ω' : ι → ℝ} {γ γ' : ℝ} {Q R : psIdl K dep}
/-- 由depIffSupp4.2推出属于smDep6。 -/
theorem qMemSubmDep_11 (hω : ∀ l, ω l ≤ ω' l) (hγ : γ ≤ γ') (h : Q ∈ smDep6 p dep K ω' γ) : Q ∈ smDep6 p dep K ω γ' :=
  depIffSupp4.2 fun a ha => ((suppLeSumLe hω a).trans_lt (depIffSupp4.1 h a ha)).trans_le hγ
/-- 由depIffSupp3.2推出属于smDep3。 -/
theorem qDep5 (h : Q ∈ smDep2 p dep K ω γ) : Q ∈ smDep3 p dep K ω γ :=
  depIffSupp3.2 fun a ha => (depIffSupp2.1 h a ha).ge
/-- 由depIffSupp3.2推出属于smDep3。 -/
theorem qMemSubmDep_13 (hω : ∀ l, 0 ≤ ω l) (Q : psIdl K dep) : Q ∈ smDep3 p dep K ω 0 :=
  depIffSupp3.2 fun a _ => degNonneg hω a
/-- 化简后证明属于smDep2。 -/
theorem depMembership_12 (ω : ι → ℝ) (v : inrE dep) : (X v : psIdl K dep) ∈ smDep2 p dep K ω (ω v.1.1 * natBd p v) :=
  depIffSupp2.2 fun a ha => by
    have : a = Finsupp.single v 1 := by
      classical
      exact Finset.mem_singleton.1 (support_monomial_subset ha)
    simp [this, idlEqP, Finsupp.weight_apply]
variable [DecidableEq ι]
/-- 由valLtOne2推出valLtOne2的上界。 -/
theorem unfoldLe_3 (T : Finset ι) (l : ι) : valLtOne2 T l ≤ (1 : ι → ℝ) l := by
  unfold valLtOne2; split_ifs <;> norm_num
section point
variable {d m : ℕ}
/-- 改写后证明属于Φ.F。 -/
theorem depMemFinsupp {S : Type} [CommRing S] [Algebra K S] {Φ : WVD.MulSubgroups S} (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : Pt p (Fin d) S} {g : ℤ} (hz : ∀ l, WVD.AnalyticAtH Φ g m (z l))
    (I : ProjH (depA d (m + 1))) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (domDeg p I l : ℤ)) :=
  depMem7 Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    classical
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]
/-- 整理多项式得和式恒等式。 -/
private theorem sumEqMul_5 (g : ℤ) (I : ProjH (depA d (m + 1))) :
    ((g * ∑ l, (domDeg p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * idlEqP p 1 I := by
  rw [depE]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring
/-- 改写后证明属于smDep。 -/
theorem depMemSubmDep_13 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : Pt p (Fin d) (psIdl K dep)} {g : ℤ}
    (hz : ∀ l, WVD.AnalyticAtH (dep4 p dep K (m + 1) T) g m (z l)) (I : ProjH (depA d (m + 1))) (c : K) :
    ev K _ z (monomial I c) ∈ smDep p dep K (valLtOne2 T) (g * idlEqP p 1 I) := by
  rw [← sumEqMul_5]
  exact qDep4 hn (depMemFinsupp (Φ := dep4 p dep K (m + 1) T) (WVD.monotoneMvP _)
    (fun c => WVD.mvPMem _ c) hz I c)
/-- 改写后证明属于smDep。 -/
theorem depMemDep (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : Pt p (Fin d) (psIdl K dep)} {g : ℤ} (hg : 0 ≤ g)
    (hz : ∀ l, WVD.AnalyticAtH (dep4 p dep K (m + 1) T) g m (z l)) {A : psIdl K (depA d (m + 1))}
    (hA : A ∈ smDep p _ K 1 γ) : ev K _ z A ∈ smDep p dep K (valLtOne2 T) (g * γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => qMemDep2 (fun _ => le_rfl) ?_ (depMemSubmDep_13 hn hz a _)
  exact mul_le_mul_of_nonneg_left (depIffSupp.1 hA a ha) (by exact_mod_cast hg)
/-- 改写后证明属于smDep4。 -/
theorem monomialMemSubmDep (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {y : Pt p ι K} {z : Pt p (Fin d) (psIdl K dep)}
    (hz : ∀ l, WVD.AnalyticAtH (dep10 dep K (m + 1) T y) (-1) m (z l)) {I : ProjH (depA d (m + 1))} (hI : γ < idlEqP p 1 I) :
    ev K _ z (monomial I 1) ∈ smDep4 dep K y (valLtOne2 T) γ := by
  have h := depMemFinsupp (K := K) (Φ := dep10 dep K (m + 1) T y)
    (fun _ _ hxy _ hP => WVD.monotoneMvP _ hxy hP)
    (fun c => by
      show algIndepEqZero dep K y (algebraMap K _ c) ∈ (WVD.mvP14 K _).F 0
      rw [AlgHom.commutes]
      exact WVD.mvPMem _ c) hz I 1
  rw [neg_mul] at h
  have h' := depDep7 hn h
  rw [sumEqMul_5, Int.cast_one, one_mul] at h'
  exact qDep2 hI h'
end point
end APF.PPM.WCP.SuppWt
end
end

/- P.M14841 -/
/- 在维特坐标中验证消失条件与加权次数界。 -/
section
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
  {rr : Pt p κ (psIdl K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → psIdl K fun _ : ι => n}
/-- 由hQ推出smDep的上界。 -/
theorem submDepBound_4 {ω : ι → ℝ} {a b : ℝ} (h : a ≤ b) :
    smDep p (fun _ : ι => n) K ω a ≤ smDep p (fun _ : ι => n) K ω b := by
  intro Q hQ
  exact depIffSupp.2 fun x hx => (depIffSupp.1 hQ x hx).trans h
/-- 由2推出乘积的上界。 -/
theorem mulLeAdd_48 {ω : ι → ℝ} {a b : ℝ} :
    smDep p (fun _ : ι => n) K ω a * smDep p (fun _ : ι => n) K ω b ≤
            smDep p (fun _ : ι => n) K ω (a + b) :=
  Submodule.mul_le.2 fun _ hQ _ hR => mulDep hQ hR
/-- 由2推出乘积的上界。 -/
theorem mulBoundAux_241 {A : Type} [CommRing A] [Algebra K A] {M N P Q : Submodule K A}
    (h₁ : M ≤ P) (h₂ : N ≤ Q) :
    M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)
/-- 改写后证明属于Arithmetic.null。 -/
theorem xMemArith_3 {j : ℕ} {x : psIdl K fun _ : ι => n} (h1 : x ∈ smDep p (fun _ : ι => n) K 1 k)
    (h2 : x ∈ smDep p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U j) *
      smDep p (fun _ : ι => n) K 1 k) :
    x ∈ Arithmetic.null p K n k rr τ γ U (j + 1) := by
  rw [Arithmetic.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2
      ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)
/-- 用归纳法证明属于Arithmetic.null。 -/
theorem arithMembership {d kkA : ℕ} (F : ℕ → psIdl K fun _ : ι => n) (hd : 1 ≤ d) (hk : 2 * kkA ≤ k)
    (h0 : F 0 ∈ (Arithmetic.null p K n k rr τ γ U 1 ⊔ sm15 p K n k rr) * smDep p (fun _ : ι => n) K 1
        (kkA : ℝ))
    (hs : ∀ j < d, ∀ f, F (j + 1) ∈ (Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔
      Submodule.span K {F j}) * smDep p (fun _ : ι => n) K 1 (kkA : ℝ))
    (hdegAux : ∀ j, 1 ≤ j → j ≤ d →
      F j ∈ smDep p (fun _ : ι => n) K 1 (k : ℝ) ∧ F j ∈ smDep p (fun _ : ι => n) K τ (γ j)) :
    F d ∈ Arithmetic.null p K n k rr τ γ U (d + 1) := by
  have hkkCore : (kkA : ℝ) ≤ k := by exact_mod_cast (by omega : kkA ≤ k)
  have h2 : (kkA : ℝ) + kkA ≤ k := by exact_mod_cast (by omega : kkA + kkA ≤ k)
  have hD : smDep p (fun _ : ι => n) K 1 (kkA : ℝ) ≤ smDep p (fun _ : ι => n) K 1 (k : ℝ) :=
      submDepBound_4 hkkCore
  have key : ∀ j, 1 ≤ j → j ≤ d → F j ∈ Arithmetic.null p K n k rr τ γ U (j + 1) := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ hjd
      obtain ⟨hd1Core, hd2Core⟩ := hdegAux (j + 1) (by omega) hjd
      refine xMemArith_3 hd1Core hd2Core fun f => ?_
      have hA : Submodule.span K {U (j + 1) f} ≤
          Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1) :=
        le_sup_left.trans le_sup_left
      have hB : sm15 p K n k rr ≤
          Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1) :=
        le_sup_right.trans le_sup_left
      have hC : Arithmetic.null p K n k rr τ γ U (j + 1) ≤
          Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1) :=
        le_sup_right
      have hF : Submodule.span K {F j} * smDep p (fun _ : ι => n) K 1 (kkA : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1)) *
            smDep p (fun _ : ι => n) K 1 (k : ℝ) := by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · have hs0 : Submodule.span K {F 0} ≤
              (Arithmetic.null p K n k rr τ γ U 1 ⊔ sm15 p K n k rr) * smDep p (fun _ : ι => n) K 1
                  (kkA : ℝ) :=
            (Submodule.span_singleton_le_iff_mem _ _).2 h0
          calc Submodule.span K {F 0} * smDep p (fun _ : ι => n) K 1 (kkA : ℝ)
              ≤ (Arithmetic.null p K n k rr τ γ U 1 ⊔ sm15 p K n k rr) * smDep p (fun _ : ι => n) K 1
                  (kkA : ℝ) *
                  smDep p (fun _ : ι => n) K 1 (kkA : ℝ) := mulBoundAux_241 hs0 le_rfl
            _ = (Arithmetic.null p K n k rr τ γ U 1 ⊔ sm15 p K n k rr) *
                (smDep p (fun _ : ι => n) K 1 (kkA : ℝ) *
                  smDep p (fun _ : ι => n) K 1 (kkA : ℝ)) := mul_assoc _ _ _
            _ ≤ _ := mulBoundAux_241 (sup_le hC hB) (mulLeAdd_48.trans (submDepBound_4 h2))
        · have hs1 : Submodule.span K {F j} ≤
              Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U
                  (j + 1) :=
            ((Submodule.span_singleton_le_iff_mem _ _).2 (ih hj (by omega))).trans hC
          exact mulBoundAux_241 hs1 hD
      have hallAux : (Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Submodule.span K {F j}) *
          smDep p (fun _ : ι => n) K 1 (kkA : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1)) *
            smDep p (fun _ : ι => n) K 1 (k : ℝ) := by
        rw [Submodule.sup_mul, Submodule.sup_mul]
        exact sup_le (sup_le (mulBoundAux_241 hA hD) (mulBoundAux_241 hB hD)) hF
      exact hallAux (hs j (by omega) f)
  exact key d hd le_rfl
end
end Arithmetic.A
end
end

/- P.M28530 -/
/- 在维特坐标中验证消失条件与加权次数界。 -/
section
namespace Arithmetic.E.MonicCond
/-- 用幂运算定义mBCore。 -/
def mBCore (b l : ℕ) : ℕ := 4 ^ ((l + b + 1) / 2) - 1
/-- 取boundedDegreeMvPoly_6为6。 -/
def boundedDegreeMvPoly_6 : ℕ := 6
/-- 取mvPolyBound为22。 -/
def mvPolyBound : ℕ := 22
/-- 由mvPolyBound构造isAdicCompleteIdeal_2。 -/
def isAdicCompleteIdeal_2 : ℕ := boundedDegreeMvPoly_6 + 1 + 2 * mvPolyBound
/-- 取submAux_50为isAdicCompleteIdeal_2 + 3。 -/
def submAux_50 : ℕ := isAdicCompleteIdeal_2 + 3
/-- 取inlAux_6为mBCore boundedDegreeMvPoly_6 l。 -/
def inlAux_6 (l : ℕ) : ℕ := mBCore boundedDegreeMvPoly_6 l
end Arithmetic.E.MonicCond
end

/- P.M98974 -/
/- 在维特坐标中验证消失条件与加权次数界。 -/
section
open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.MonicCond
open APF.PPM.WCP
/-- 要求所需的x存在。 -/
def ArithMonicCondCond_4 (n q c m l : ℕ) : Prop :=
  ∀ p : ℕ, 0 < p → ∀ T : ℕ, (m + 1) * (m + 2) * p ^ m ≤ T → ∃ x : ℝ≥0∞, 0 < x ∧ x < 1 ∧
    (q : ℝ≥0∞) * (∑ i : Fin n, WVD.eNNRealLeMetric (m := m) x (WVD.wittVector_10 p)
        (fun a => WVD.ProjH.wt (WVD.wittVector_8 p i) a < l * T)
      + ∑ i : Fin n, WVD.eNNRealLeMetric (m := m) x (WVD.wittVector_10 p)
          (fun a => (l + c) * T < WVD.ProjH.wt (WVD.wittVector_8 p i) a)
      + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, WVD.eNNRealLeMetric (m := m) x (WVD.wittVector_18 p)
          (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i,
              e i < WVD.ProjH.wt (WVD.wyA p i0) a))
    < WVD.eNNRealLeMetric (n := n) (m := m) x (WVD.wittVector_10 p) (fun _ => True)
/-- 要求ArithMonicCondCond_4。 -/
def ArithMonicCondCond_6 (n q b c' : ℕ) : Prop :=
  8 * q * n ≤ 2 ^ b → 8 * q * n * 2 ^ n * 2 ^ ((b + 1) * n) ≤ 2 ^ c' →
    ∀ l : ℕ, ArithMonicCondCond_4 n q (b + 1 + 2 * c') (mBCore b l) l
/-- 要求ArithMonicCondCond_6。 -/
def LiftCountCond : Prop := ∀ n q b c' : ℕ, ArithMonicCondCond_6 n q b c'
/-- 要求所需的P存在。 -/
def PrimeCharPCond_189 (n q c m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (T : ℕ), (m + 1) * (m + 2) * p ^ m ≤ T →
      ∀ (k : Type) [Field k] [CharP k p]
    (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)), ∃ P,
        WVD.elim2 B' m (l * T) ((l + c) * T) T P
/-- 要求PrimeCharPCond_189。 -/
def ArithMonicCondCond_3 : Prop := ∀ n q c m l : ℕ, ArithMonicCondCond_4 n (q + 1) c m l → PrimeCharPCond_189 n q c m l
/-- 要求所需的P存在。 -/
def PrimeInfiniteCond_3 (s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r T : ℕ), r < p →
    (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ sm14 p K m r l T s
/-- 要求PrimeInfiniteCond_3。 -/
def ArithMonicCondCond_2 : Prop := ∀ c m l : ℕ, PrimeCharPCond_189 2 3 c m l → PrimeInfiniteCond_3 (c + 2) m l
end Arithmetic.E.MonicCond
end
end

/- P.M40608 -/
/- 在维特坐标中验证消失条件与加权次数界。 -/
section
section
open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.MonicCond.WinWt
open Arithmetic.E.MonicCond
open WVD WVD.CountCore
/-- 用反证法证明LiftCountCond。 -/
theorem arithBoundedDegree : LiftCountCond := by
  intro n q b c' hb hc' l p hp T hT
  classical
  have h1 : l + b ≤ 2 * ((l + b + 1) / 2) := by omega
  have h2 : 2 * ((l + b + 1) / 2) ≤ l + b + 1 := by omega
  unfold mBCore at hT ⊢
  generalize (l + b + 1) / 2 = h at h1 h2 hT ⊢
  set m := 4 ^ h - 1 with hm
  have h4 : m + 1 = 4 ^ h := by have := Nat.one_le_pow h 4 (by norm_num); omega
  have h4Core : (4 : ℕ) ^ h = 2 ^ (2 * h) := by rw [pow_mul]; norm_num
  have hT0Aux : 0 < T := lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (pow_pos hp _)) hT
  set z : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ ((1 : ℝ) / ((2 * T : ℕ) : ℝ)) with ratFunc_83
  have hz : z ^ (2 * T) = 2⁻¹ := by
    rw [ratFunc_83, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    have : (1 : ℝ) / ((2 * T : ℕ) : ℝ) * ((2 * T : ℕ) : ℝ) = 1 := by
      rw [div_mul_cancel₀]; exact_mod_cast (by omega : 2 * T ≠ 0)
    rw [this, ENNReal.rpow_one]
  have hz0Aux : 0 < z := ENNReal.rpow_pos (by simp) (by simp)
  have hz1Aux : z < 1 := ENNReal.rpow_lt_one (ENNReal.inv_lt_one.2 (by norm_num))
    (div_pos one_pos (by exact_mod_cast (by omega : 0 < 2 * T)))
  have hx0 : 0 < z ^ 2 := pos_iff_ne_zero.2 (pow_ne_zero 2 hz0Aux.ne')
  have hx1 : z ^ 2 < 1 := pow_lt_one₀ (by positivity) hz1Aux two_ne_zero
  have hxTAux : (z ^ 2) ^ T = 2⁻¹ := by rw [← pow_mul]; exact hz
  obtain ⟨hF0, hFtCore⟩ := valueNeZero_59 (n := n) (m := m) hp hx1
  set F := eNNRealLeMetric (n := n) (m := m) (z ^ 2) (wittVector_10 p) (fun _ => True) with hArgEq
  refine ⟨z ^ 2, hx0, hx1, ?_⟩
  have t1 : ∀ i : Fin n, 2 ^ b * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
      (fun a => a.wt (wittVector_8 p i) < l * T) ≤ 2 * F := by
    intro i
    have hl := addGeMul (l := l) hp hxTAux hT i
    apply equivEqZero l
    have hc : (2 : ℝ≥0∞) ^ (l + b) ≤ ((m + 2 : ℕ) : ℝ≥0∞) := by
      have : 2 ^ (l + b) ≤ m + 2 := by
        calc 2 ^ (l + b) ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) h1
          _ = m + 1 := by rw [h4, h4Core]
          _ ≤ m + 2 := by omega
      exact_mod_cast this
    calc 2 ^ l * (2 ^ b * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p) (fun a => a.wt (wittVector_8 p i) < l * T))
        = 2 ^ (l + b) * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p) (fun a => a.wt (wittVector_8 p i) < l * T) := by
          rw [pow_add, mul_assoc]
      _ ≤ ((m + 2 : ℕ) : ℝ≥0∞) * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => a.wt (wittVector_8 p i) < l * T) := by gcongr
      _ ≤ 2 * 2 ^ l * F := hl
      _ = 2 ^ l * (2 * F) := by ring
  have t2 : ∀ i : Fin n, 2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
      (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i)) ≤ 2 * F := by
    intro i
    have hu := mat88 (u := h + c') hp hz h4.le i
    apply equivEqZero h
    have hmono := sumLeSumOfSubsetOfNonnegLogNonnegLe (m := m) (z ^ 2) (wittVector_10 p)
      (A := fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i))
      (B := fun a => 2 * (h + c') * T < a.wt (wittVector_8 p i)) (fun a ha => lt_of_le_of_lt (by
        calc 2 * (h + c') * T = 2 * h * T + 2 * c' * T := by ring
          _ ≤ (l + b + 1) * T + 2 * c' * T := by gcongr
          _ = (l + (b + 1 + 2 * c')) * T := by ring) ha)
    calc 2 ^ h * (2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i)))
        = 2 ^ (h + c') * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i)) := by rw [pow_add, mul_assoc]
      _ ≤ 2 ^ (h + c') * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => 2 * (h + c') * T < a.wt (wittVector_8 p i)) := by gcongr
      _ ≤ 2 * 2 ^ h * F := hu
      _ = 2 ^ h * (2 * F) := by ring
  have hcast : ((m + 1 : ℕ) : ℝ≥0∞) ^ n ≤ 2 ^ (l * n) * 2 ^ ((b + 1) * n) := by
    have : (m + 1) ^ n ≤ 2 ^ (l * n) * 2 ^ ((b + 1) * n) := by
      rw [h4, h4Core, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num)
        (le_of_le_of_eq (Nat.mul_le_mul_right n h2) (by ring))
    exact_mod_cast this
  have t3A : ∀ (e : Fin n → ℕ) (i0 : Fin n), 2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0))
      ≤ (2⁻¹) ^ (∑ i, e i) * (2 * 2 ^ ((b + 1) * n) * F) := by
    intro e i0
    set E := ∑ i, e i with hE
    have hu := wittVector_35 (u := h + c' + E) (l := l) hp hz h4.le i0
    have hmono := sumLeSumOfSubsetOfNonnegLogNonnegLe (m := m) (z ^ 2) (wittVector_18 p)
      (A := fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * E < a.wt (wyA p i0))
      (B := fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * (h + c' + E) * T < a.wt (wyA p i0))
      (fun a ha => ⟨ha.1, lt_of_le_of_lt (by
        calc 2 * (h + c' + E) * T = 2 * h * T + (2 * c' * T + 2 * T * E) := by ring
          _ ≤ (l + b + 1) * T + (2 * c' * T + 2 * T * E) := by gcongr
          _ = (l + (b + 1 + 2 * c')) * T + 2 * T * E := by ring) ha.2⟩)
    set S := eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * E < a.wt (wyA p i0)) with hS
    have hE2Core : 2 ^ E * (2 ^ c' * S) ≤ 2 * 2 ^ ((b + 1) * n) * F := by
      apply equivEqZero (h + l * n)
      calc 2 ^ (h + l * n) * (2 ^ E * (2 ^ c' * S)) = 2 ^ (h + c' + E) * 2 ^ (l * n) * S := by ring
        _ ≤ 2 ^ (h + c' + E) * 2 ^ (l * n) * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * (h + c' + E) * T < a.wt (wyA p i0)) := by
          gcongr
        _ ≤ 2 * 2 ^ h * ((m + 1 : ℕ) : ℝ≥0∞) ^ n * F := hu
        _ ≤ 2 * 2 ^ h * (2 ^ (l * n) * 2 ^ ((b + 1) * n)) * F := by gcongr
        _ = 2 ^ (h + l * n) * (2 * 2 ^ ((b + 1) * n) * F) := by ring
    calc 2 ^ c' * S = (2⁻¹) ^ E * (2 ^ E * (2 ^ c' * S)) := by
          rw [← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
            one_pow, one_mul]
      _ ≤ _ := by gcongr
  have s1 : 4 * ((q : ℝ≥0∞) * ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
      (fun a => a.wt (wittVector_8 p i) < l * T)) ≤ F := by
    apply equivEqZero b
    calc 2 ^ b * (4 * ((q : ℝ≥0∞) * ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => a.wt (wittVector_8 p i) < l * T)))
        = 4 * q * ∑ i : Fin n, 2 ^ b * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => a.wt (wittVector_8 p i) < l * T) := by rw [← Finset.mul_sum]; ring
      _ ≤ 4 * q * ∑ i : Fin n, 2 * F := by
          gcongr 4 * q * ?_; exact Finset.sum_le_sum fun i _ => t1 i
      _ = ((8 * q * n : ℕ) : ℝ≥0∞) * F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ b * F := by gcongr; exact_mod_cast hb
  have s2 : 4 * ((q : ℝ≥0∞) * ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
      (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i))) ≤ F := by
    apply equivEqZero c'
    calc 2 ^ c' * (4 * ((q : ℝ≥0∞) * ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i))))
        = 4 * q * ∑ i : Fin n, 2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 4 * q * ∑ i : Fin n, 2 * F := by
          gcongr 4 * q * ?_; exact Finset.sum_le_sum fun i _ => t2 i
      _ = ((8 * q * n : ℕ) : ℝ≥0∞) * F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ c' * F := by
          gcongr
          exact_mod_cast le_trans (le_trans (Nat.le_mul_of_pos_right _ (by positivity))
            (Nat.le_mul_of_pos_right _ (by positivity))) hc'
  have s3A : 4 * ((q : ℝ≥0∞) * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0))) ≤ F := by
    apply equivEqZero c'
    calc 2 ^ c' * (4 * ((q : ℝ≥0∞) * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, eNNRealLeMetric (m := m) (z ^ 2)
          (wittVector_18 p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
            (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0))))
        = 4 * q * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, 2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2)
          (wittVector_18 p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
            (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0)) := by
          simp_rw [← Finset.mul_sum]; rw [ENNReal.tsum_mul_left]; ring
      _ ≤ 4 * q * ∑' e : Fin n → ℕ, ∑ i0 : Fin n,
          (2⁻¹) ^ (∑ i, e i) * (2 * 2 ^ ((b + 1) * n) * F) := by
          gcongr 4 * q * ?_
          exact ENNReal.tsum_le_tsum fun e => Finset.sum_le_sum fun i0 _ => t3A e i0
      _ = 4 * q * (n * (2 * 2 ^ ((b + 1) * n) * F) *
          ∑' e : Fin n → ℕ, (2⁻¹ : ℝ≥0∞) ^ (∑ i, e i)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          congr 1
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun e => by ring
      _ = ((8 * q * n * 2 ^ n * 2 ^ ((b + 1) * n) : ℕ) : ℝ≥0∞) * F := by
          rw [sumEqPow_3]; push_cast; ring
      _ ≤ 2 ^ c' * F := by gcongr; exact_mod_cast hc'
  have key := add_le_add (add_le_add s1 s2) s3A
  have ltTransPolyEqLt : 3 * F < 4 * F := by
    rw [mul_comm 3, mul_comm 4]; exact ENNReal.mul_lt_mul_right hF0 hFtCore (by norm_num)
  by_contra hNeA
  push Not at hNeA
  have : 4 * F ≤ 3 * F := by
    calc 4 * F ≤ 4 * ((q : ℝ≥0∞) * (∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => a.wt (wittVector_8 p i) < l * T)
        + ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i))
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
              (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0)))) := by
          gcongr
      _ = _ := by ring
      _ ≤ F + F + F := key
      _ = 3 * F := by ring
  exact absurd ltTransPolyEqLt (not_lt.2 this)
end Arithmetic.E.MonicCond.WinWt
end
end
section
open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.MonicCond.WinWt
open Arithmetic.E.MonicCond
open WVD WVD.EmbDomainInjectiveTsumSum in
/-- 逐步推得ArithMonicCondCond_3。 -/
theorem outPrime_3 : ArithMonicCondCond_3 := by
  classical
  intro n q c m l hm p _ T hT k _ _ B'
  obtain ⟨x, hx0, hx1, hx⟩ := hm p (Fact.out : p.Prime).pos T hT
  obtain ⟨u, hu0, hu⟩ := actEqY (A := ProjH n m) (C := Option (Fin q) × IsCMCond_2 p n m l c T)
    (k := k) (fun a => a.wt (wittVector_10 p)) (fun cc => subMemL p n m l c T cc.2) hx0 hx1
    (by rw [isCMCondEqSum]; simpa [eNNRealLeMetric] using hx)
    (fun cc a' => algebraMapLeMul p n m l c T (cc.1.elim 1 B') cc.2 a')
    (fun cc a' h => subMembershipBound_2 _ cc.2 a' h)
  have hnone : ∀ cc, (u.sum fun a t => t * algebraMapLeMul p n m l c T (1 : Matrix (Fin n) (Fin n)
      (WittVector p k)) cc a) = 0 := fun cc => hu (none, cc)
  have hsome : ∀ b cc, (u.sum fun a t => t * algebraMapLeMul p n m l c T (B' b) cc a) = 0 :=
    fun b cc => hu (some b, cc)
  refine ⟨starRingEndEqPadicAlgCl u, valueNeZero_61 hu0, supportedMembership_4 u, ?_, fun b i => polynomialCondArith (hsome b) i,
    fun b e i0 i => arithActionChart (B' b) e i0 i (insertGtMul (hsome b) i),
    fun b e i0 => polynomialCondArith_2 (hsome b) e i0⟩
  intro d hd
  obtain ⟨a, rfl⟩ := supEqEqD (supportedMembership_4 u) hd
  have hupAux : ∀ i, a.wt (wittVector_8 p i) ≤ (l + c) * T := fun i => by
    have := polynomialCondArith hnone i (supId a) (by rwa [arEqEval, depEqQ])
    rwa [finsuppEq_24] at this
  rw [finsuppEq_24, depEqSum]
  calc ∑ i, a.wt (wittVector_8 p i) ≤ ∑ _i : Fin n, (l + c) * T := Finset.sum_le_sum fun i _ => hupAux i
    _ = n * ((l + c) * T) := by simp
open APF.PPM.WCP in
/-- 由多项式不等式推出ArithMonicCondCond_2。 -/
theorem mulLeMulRightMatrix : ArithMonicCondCond_2 := by
  intro c m l hm p _ K _ _ _ r T hr hT
  obtain ⟨P, hP⟩ := hm p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K
      (XNeZeroWt.mat227 (WittVector p K))
  obtain ⟨Q, rfl⟩ := XNeZeroWt.elimInrIffLab hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hT0Aux : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), pMemSm.2 ⟨fun i => depIffSupp.2 fun a ha => ?_, ?_⟩⟩
  · have hupAux := hP.up 0 i
    rw [show XNeZeroWt.mat227 (WittVector p K) 0 = 1 from rfl, WVD.arEqEval, WVD.depEqQ] at hupAux
    have hinj : Function.Injective fun v : inrE (depA 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := hupAux _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
    rw [XNeZeroWt.finsuppEq_14, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  · intro v e he torsionPoints_2
    refine smIffSig.2 fun I a ha => ?_
    have h := XNeZeroWt.addLeSuccPos hP v (Nat.not_dvd_of_pos_of_lt he (torsionPoints_2.trans_lt hr)) I ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg hT0Aux (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change (_ : ℝ) ≤ _
    rw [XNeZeroWt.sum14, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _),
        div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith
end Arithmetic.E.MonicCond.WinWt
end
end
end

/- P.M18430 -/
/- 逐个消去维特坐标，控制导数理想与加权次数。 -/
section
namespace Arithmetic.WittVan
/-- 用幂运算定义factorialAux_119。 -/
def factorialAux_119 (s m l : ℕ) : ℕ := fac5 2 m (2 * (8 * (m + 1) ^ 2 * (l + s)))
/-- 由factorialAux_119构造factorialAux_7。 -/
def factorialAux_7 (l : ℕ) : ℕ := factorialAux_119 (E.MonicCond.isAdicCompleteIdeal_2 + 2) (E.MonicCond.inlAux_6 l) l
end Arithmetic.WittVan
open MvPolynomial
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
/-- 要求所需的P存在。 -/
def PrimeInfiniteCond (s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r : ℕ), r < p →
    ∃ P, P ≠ 0 ∧ P ∈ sm14 p K m r l (8 * (m + 1) ^ 2 : ℕ) s
/-- 要求IsDomIsUnit。 -/
def FactorialCond : Prop := ∀ s m l : ℕ, 0 < s → PrimeInfiniteCond s m l →
    modularCard.IsDomIsUnit (s + 1) l m (factorialAux_119 s m l)
end Arithmetic.WittVan
end
end

/- P.M00775 -/
/- 逐个消去维特坐标，控制导数理想与加权次数。 -/
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
/-- 要求FactorialCond。 -/
def FactorialCondMonicCond_6 : Prop := MvPIsHom → FactorialCond
/-- 要求MvPMonic。 -/
def FactorialCondMonicCond_3 : Prop := FactorialCond → MvPMonic E.MonicCond.submAux_50 E.MonicCond.inlAux_6 factorialAux_7
end Arithmetic.WittVan
end
end

/- P.M58460 -/
/- 逐个消去维特坐标，控制导数理想与加权次数。 -/
section
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
section mvPolyAux_91
variable {σ K L : Type} [CommRing K] [CommRing L] [Algebra K L]
/-- 以求和定义mvPolyAux_91。 -/
private def mvPolyAux_91 (ℓ : L →ₗ[K] K) (F : MvPolynomial σ L) : MvPolynomial σ K :=
  ∑ a ∈ F.support, monomial a (ℓ (F.coeff a))
/-- 改写后证明系数恒等式。 -/
private theorem mvPolyEqCoeff_4 (ℓ : L →ₗ[K] K) (F : MvPolynomial σ L) (b : σ →₀ ℕ) :
    (mvPolyAux_91 ℓ F).coeff b = ℓ (F.coeff b) := by
  classical
  simp only [mvPolyAux_91, coeff_sum, coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, map_zero]
/-- 用外延性验证和式恒等式。 -/
private theorem mvPolyEq_126 (ℓ : L →ₗ[K] K) (F G : MvPolynomial σ L) :
    mvPolyAux_91 ℓ (F + G) = mvPolyAux_91 ℓ F + mvPolyAux_91 ℓ G := by
  ext b
  simp [mvPolyEqCoeff_4]
/-- 用外延性验证mvPolyAux_91恒等式。 -/
private theorem mvPolyEqMonomial_14 (ℓ : L →ₗ[K] K) (a : σ →₀ ℕ) (c : L) :
    mvPolyAux_91 ℓ (monomial a c) = monomial a (ℓ c) := by
  classical
  ext b
  rw [mvPolyEqCoeff_4, coeff_monomial, coeff_monomial]
  split_ifs
  · rfl
  · exact map_zero ℓ
/-- 用外延性验证乘积恒等式。 -/
private theorem mvPolyEq_243 (ℓ : L →ₗ[K] K) (F : MvPolynomial σ K) (G : MvPolynomial σ L) :
    mvPolyAux_91 ℓ (map (algebraMap K L) F * G) = F * mvPolyAux_91 ℓ G := by
  classical
  ext b
  rw [mvPolyEqCoeff_4, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, mvPolyEqCoeff_4, ← Algebra.smul_def, map_smul, smul_eq_mul]
end mvPolyAux_91
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K L : Type} [Field K] [Field L]
  [Algebra K L]
omit [Fact p.Prime] in
/-- 改写后证明grpOver恒等式。 -/
private theorem grpOverEq_5 (R : Type) [Field R] (c : R) : grpOver p dep R (C c) = C c := by
  rw [grpOver, aeval_C, algebraMap_eq]
omit [Fact p.Prime] in
/-- 化简后证明系数恒等式。 -/
private theorem algebraMapEqAevalEq (l : ι) :
    map (algebraMap K L) ((aevalId p dep K l).coeff 0) = (aevalId p dep L l).coeff 0 := by
  simp only [aevalId, WittVector.coeff_mk]
  split_ifs
  · exact map_X _ _
  · exact map_zero _
omit [Fact p.Prime] in
/-- 用归纳法证明map恒等式。 -/
private theorem algebraMapEqGrpOver (g : MvPolynomial ι K) :
    map (algebraMap K L) (grpOver p dep K g) = grpOver p dep L (map (algebraMap K L) g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [grpOver, algebraMap_eq]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X g l ih =>
    rw [map_mul, map_mul, ih, map_mul, map_X, map_mul]
    simp only [grpOver, aeval_X, map_pow, algebraMapEqAevalEq]
omit [Fact p.Prime] in
/-- 用归纳法证明mvPolyAux_91恒等式。 -/
private theorem mvPolyEqGrpOver_2 (ℓ : L →ₗ[K] K) (h : MvPolynomial ι L) :
    mvPolyAux_91 ℓ (grpOver p dep L h) = grpOver p dep K (mvPolyAux_91 ℓ h) := by
  induction h using MvPolynomial.induction_on' with
  | monomial a c =>
    have e : ∀ (R : Type) [CommRing R] (c : R), (monomial a c : MvPolynomial ι R) =
        C c * monomial a 1 :=
      fun R _ c => by rw [C_mul_monomial, mul_one]
    rw [mvPolyEqMonomial_14, e L c, e K (ℓ c), map_mul, map_mul, grpOverEq_5, grpOverEq_5]
    have h1 : (monomial a 1 : MvPolynomial ι L) = map (algebraMap K L) (monomial a 1) := by
      rw [map_monomial, (algebraMap K L).map_one]
    rw [h1, ← algebraMapEqGrpOver, mul_comm, mvPolyEq_243, ← monomial_zero', mvPolyEqMonomial_14,
        monomial_zero', mul_comm]
  | add f g hf hg => rw [map_add, mvPolyEq_126, hf, hg, mvPolyEq_126, map_add]
/-- 用归纳法证明属于idealDep。 -/
private theorem mvPolyMemIdealDep (ℓ : L →ₗ[K] K) {c : ℝ} {Q : psIdl K dep} {x : psIdl L dep}
    (hx : x ∈ idealDep p c (map (algebraMap K L) Q)) : mvPolyAux_91 ℓ x ∈ idealDep p c Q := by
  suffices h : ∀ G : psIdl L dep, mvPolyAux_91 ℓ (G * x) ∈ idealDep p c Q by simpa using h 1
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨I, hI, rfl⟩ := hy
    intro G
    rw [mvP45, mul_comm, mvPolyEq_243]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨I, hI, rfl⟩)
  | zero =>
    intro G
    rw [mul_zero, show mvPolyAux_91 ℓ (0 : psIdl L dep) = 0 by ext b; simp [mvPolyEqCoeff_4]]
    exact zero_mem _
  | add y z _ _ hy hz => intro G; rw [mul_add, mvPolyEq_126]; exact add_mem (hy G) (hz G)
  | smul a y _ ih => intro G; rw [smul_eq_mul, ← mul_assoc]; exact ih _
/-- 用反证法证明FacMonic2。 -/
theorem algebraicClosureCharP : FacMonic2 := by
  intro hc p _ K _ _ r m N Q γ hN hb hQ hγ hExpLeN
  let L := AlgebraicClosure K
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hQ' : map (algebraMap K L) Q ≠ 0 := by
    rw [Ne, ← map_zero (map (algebraMap K L) : MvPolynomial _ K →+* _)]
    exact (map_injective _ (algebraMap K L).injective).ne hQ
  have hγ' : map (algebraMap K L) Q ∈ smDep2 p _ L 1 γ := by
    rw [smDep2, mem_restrictSupport_iff, support_map_of_injective _ (algebraMap K L).injective]
    exact (mem_restrictSupport_iff K).1 hγ
  obtain ⟨h, δ, h0, hh, hδ, hmem⟩ := hc p L r m N _ γ hN hb hQ' hγ' hExpLeN
  obtain ⟨a, ha⟩ := ne_zero_iff.1 h0
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual K L, ℓ (h.coeff a) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact ha ((Module.forall_dual_apply_eq_zero_iff K _).1 hn)
  refine ⟨mvPolyAux_91 ℓ h, δ, fun e => hℓ ?_, fun d hd => hh fun e => hd ?_, hδ, ?_⟩
  · rw [← mvPolyEqCoeff_4, e]
    rfl
  · rw [mvPolyEqCoeff_4, e, map_zero]
  · rw [← mvPolyEqGrpOver_2]
    exact mvPolyMemIdealDep ℓ hmem
end Arithmetic.WittVan
end
end
section
open MvPolynomial Finsupp APF.PPM.WCP
noncomputable section
namespace Arithmetic.WittVan
/-- 由多项式不等式推出该结论。 -/
theorem submDistinctSupportNonempty : FactorialCondMonicCond_6 := by
  intro hE s m l hs hC p _ K _ _ _ r hr hp
  obtain ⟨P, hP0, hP⟩ := hC p K r hr
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := submDistinct hP hP0
  have hExpLeN : γ ≤ ((2 * ((8 * (m + 1) ^ 2 : ℕ) * (l + s)) : ℕ) : ℝ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := depIffSupp.1 (submLeAdd h1) a ha
    rw [depIffSupp2.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  have hN : 1 ≤ 2 * ((8 * (m + 1) ^ 2 : ℕ) * (l + s)) := by
    have : 0 < 8 * (m + 1) ^ 2 := by positivity
    have : 1 ≤ l + s := by omega
    nlinarith
  obtain ⟨h, δ, listHeightLog, hh, hδ, hI⟩ := hE p K 2 m _ P₁ γ hN hp h0 hγ hExpLeN
  refine ⟨h, δ, listHeightLog, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (rMemSm hγ (grpDep (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hI, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have := submMembership_23 h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this
end Arithmetic.WittVan
end
end
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
/-- 由多项式不等式推出该结论。 -/
theorem monicCondInl : FactorialCondMonicCond_3 := by
  intro hc l
  have hpc : E.MonicCond.PrimeInfiniteCond_3 (E.MonicCond.isAdicCompleteIdeal_2 + 2) (E.MonicCond.inlAux_6 l) l :=
    E.MonicCond.WinWt.mulLeMulRightMatrix _ _ _ (E.MonicCond.WinWt.outPrime_3 2 3 _ _ _ (E.MonicCond.WinWt.arithBoundedDegree 2 4 E.MonicCond.boundedDegreeMvPoly_6 E.MonicCond.mvPolyBound
      (by norm_num [E.MonicCond.boundedDegreeMvPoly_6]) (by norm_num [E.MonicCond.boundedDegreeMvPoly_6, E.MonicCond.mvPolyBound]) l))
  refine hc (E.MonicCond.isAdicCompleteIdeal_2 + 2) (E.MonicCond.inlAux_6 l) l (Nat.succ_pos _) fun p _ K _ _ _ r hr => ?_
  exact hpc p K r _ hr (by nlinarith)
end Arithmetic.WittVan
end
end
end

/- P.M81542 -/
/- 逐个消去维特坐标，控制导数理想与加权次数。 -/
section
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP APF.PPM.WCP.DepVec
/-- 由mapAlgHom构造subalgebraAux_131。 -/
private abbrev subalgebraAux_131 (K : Type) [Field K] {r n : ℕ} (S : Set (inrE (depA r n))) :
    Subalgebra K (psIdl (psIdl K (depA r n)) (depA r n)) :=
  (MvPolynomial.mapAlgHom (σ := inrE (depA r n)) (supported K S).val).range
/-- 整理多项式得属于subalgebraAux_131。 -/
private theorem subalgebraMembership_14 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {r n : ℕ}
    {S : Set (inrE (depA r n))}
    (hS : ElimInrH S) {u : inrE (depA r n)} (hu : u ∈ S) :
    isRelBind p (depA r n) K (X u) ∈ subalgebraAux_131 K S := by
  have hC : ∀ t ∈ S, C (X t) ∈ subalgebraAux_131 K S := fun t ht =>
    ⟨C ⟨X t, mvPSupported2 ht⟩, by simp⟩
  have hX : ∀ t, (X t : psIdl (psIdl K (depA r n)) (depA r n)) ∈ subalgebraAux_131 K S :=
      fun t => ⟨X t, by simp⟩
  have hc : dep6 p K u ∈ subalgebraAux_131 K S :=
    depMemA u (subalgebraAux_131 K S).toSubring
      (fun t ht => hC t (hS u hu t ht.1 ht.2.le)) fun t _ => hX t
  have h : isRelBind p (depA r n) K (X u) = dep6 p K u + C (X u) + X u := by rw [dep6]; ring
  rw [h]
  exact add_mem (add_mem hc (hC u hu)) (hX u)
/-- 改写后证明PrSupported。 -/
theorem supportedSubalgebra : PrSupported := by
  intro p _ K _ r n S hS I F hF
  have hle : supported K S ≤ (subalgebraAux_131 K S).comap (isRelBind p (depA r n) K) :=
    Algebra.adjoin_le (by rintro _ ⟨u, hu, rfl⟩; exact subalgebraMembership_14 p K hS hu)
  obtain ⟨G, hG⟩ := hle hF
  have hG' : MvPolynomial.mapAlgHom (supported K S).val G = isRelBind p (depA r n) K F := hG
  change ((isRelBind p (depA r n) K) F).coeff I ∈ supported K S
  rw [← hG']
  simp [MvPolynomial.mapAlgHom]
end Arithmetic.WittVan
end
end
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
/-- 用归纳法证明系数恒等式。 -/
private theorem killComplEqCoeff {R σ τ : Type} [CommRing R] {f : σ → τ} (hf : Function.Injective f)
    (β : σ →₀ ℕ) (G : MvPolynomial τ R) : (killCompl hf G).coeff β = G.coeff (β.mapDomain f) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial s c =>
    by_cases hs : ↑s.support ⊆ Set.range f
    · rw [← mapDomain_comapDomain f hf s hs, killCompl_monomial_mapDomain, coeff_monomial,
          coeff_monomial]
      simp only [(mapDomain_injective hf).eq_iff]
    · have hNeA : s ≠ β.mapDomain f := by
        rintro rfl
        refine hs fun x hx => ?_
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hx)
        exact ⟨y, rfl⟩
      rw [killCompl_monomial_eq_zero_of_not_subset hf c hs, coeff_monomial]
      simp [hNeA]
  | add G H hG hH => simp [hG, hH]
/-- 改写后证明weight恒等式。 -/
private theorem finsupp6 {σ τ : Type} (g : σ → τ) (w : τ → ℕ) (β : σ →₀ ℕ) :
    weight w (β.mapDomain g) = weight (w ∘ g) β := by
  rw [weight_apply, weight_apply, sum_mapDomain_index (by simp) (by simp [add_mul])]
  rfl
/-- 改写后证明幂恒等式。 -/
private theorem finsuppEqSum5 (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    (a : ProjH dep) :
    weight (fun v : inrE dep => p ^ v.1.2) a = ∑ l, domDeg p a l := by
  simp only [domDeg, weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp
/-- 改写后证明幂恒等式。 -/
private theorem weightEq_2 (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    {a b c : ProjH dep}
    (h : domDeg p b = domDeg p a + domDeg p c) :
    weight (fun v : inrE dep => p ^ v.1.2) b =
      weight (fun v : inrE dep => p ^ v.1.2) a + weight (fun v : inrE dep => p ^ v.1.2) c := by
  rw [finsuppEqSum5, finsuppEqSum5, finsuppEqSum5, h, ← Finset.sum_add_distrib]
  rfl
/-- 化简后证明幂的上界。 -/
private theorem powBoundAux_803 (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {a : ProjH dep}
    {u : inrE dep}
    (hu : a u ≠ 0) : p ^ u.1.2 ≤ domDeg p a u.1.1 := by
  have h := le_weight_of_ne_zero' (fun v : inrE dep => if v.1.1 = u.1.1 then p ^ v.1.2 else 0) hu
  simpa [domDeg] using h
/-- 化简后证明domDeg恒等式。 -/
private theorem finsuppEqSingle (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (v : inrE dep) (l : ι) :
    domDeg p (Finsupp.single v 1) l = if v.1.1 = l then p ^ v.1.2 else 0 := by
  simp [domDeg, weight_single]
/-- 改写后证明domDeg恒等式。 -/
private theorem finsuppEqAdd_11 {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type}
    [Field K]
    {I a : ProjH dep} {v : inrE dep} (ha : a ∈ (D p K I (X v)).support) :
    domDeg p (Finsupp.single v 1) = domDeg p a + domDeg p I := by
  obtain ⟨b, hb, e⟩ := add12 ha
  rw [support_X, Finset.mem_singleton] at hb
  rwa [hb] at e
/-- 由killCompl构造depMvPoly_3。 -/
private def depMvPoly_3 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} {dep : ι → ℕ}
    (S : Set (inrE dep)) :
    psIdl K dep →ₐ[K] MvPolynomial {v // v ∉ S} (psIdl K dep) :=
  ((killCompl (R := psIdl K dep) Subtype.val_injective).restrictScalars K).comp (isRelBind p dep K)
/-- 验证系数恒等式。 -/
private theorem coeffEqMapDomain {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
    (S : Set (inrE dep)) (Q : psIdl K dep) (β : {v // v ∉ S} →₀ ℕ) :
    (depMvPoly_3 p K S Q).coeff β = D p K (β.mapDomain Subtype.val) Q :=
  killComplEqCoeff _ _ _
/-- 用反证法证明PrMvP13。 -/
theorem coeffCMapDomainZero : PrMvP13 := by
  intro p _ K _ r n S hS
  classical
  refine ⟨depMvPoly_3 p K S, ⟨fun v hvAux => ?_, fun v β hβ => ?_, fun Q y hQ β a ha => ?_⟩,
      coeffEqMapDomain S⟩
  · have hvSCore : v ∈ S := by
      by_contra h
      exact hvAux ⟨⟨v, h⟩, rfl⟩
    ext β : 1
    rw [coeffEqMapDomain, coeff_C]
    split_ifs with h0
    · subst h0
      rw [mapDomain_zero, depEqOne]
      rfl
    · by_contra hNeA
      obtain ⟨a, ha⟩ := ne_zero_iff.1 hNeA
      obtain ⟨u, hu⟩ : ∃ u, β u ≠ 0 := by
        by_contra h
        push Not at h
        exact h0 (Finsupp.ext fun u => (h u).symm)
      have e := congrFun (finsuppEqAdd_11 (MvPolynomial.mem_support_iff.2 ha)) u.1.1.1
      have h1 := powBoundAux_803 p (a := β.mapDomain Subtype.val) (u := u.1)
        (by rwa [mapDomain_apply_of_injective Subtype.val_injective])
      rw [finsuppEqSingle, Pi.add_apply] at e
      have hp := (Fact.out : p.Prime).one_lt
      split_ifs at e with ht
      · have hlt : v.1.2 < u.1.1.2 := by
          by_contra hle
          exact u.2 (hS v hvSCore u.1 ht.symm (not_lt.1 hle))
        have := Nat.pow_lt_pow_right hp hlt
        omega
      · have : 0 < p ^ u.1.1.2 := Nat.pow_pos (by omega)
        omega
  · simp only [Function.Embedding.coe_subtype] at hβ ⊢
    rw [MvPolynomial.mem_support_iff, coeff_sub, coeffEqMapDomain] at hβ
    rw [← finsupp6]
    by_cases hb : β = Finsupp.single v 1
    · subst hb
      rw [mapDomain_single, (finsupp18 (p := p) (K := K) v.1 v.1).1 rfl, coeff_X] at hβ
      simp at hβ
    · have hX : (X v : MvPolynomial {v // v ∉ S} (psIdl K (depA r n))).coeff β = 0 := by
        rw [coeff_X]
        simp [Ne.symm hb]
      rw [hX, sub_zero] at hβ
      have hI : β.mapDomain Subtype.val ≠ Finsupp.single v.1 1 := by
        rw [← mapDomain_single]
        exact fun h => hb (mapDomain_injective Subtype.val_injective h)
      obtain ⟨a, ha⟩ := ne_zero_iff.1 hβ
      have e := weightEq_2 p (finsuppEqAdd_11 (MvPolynomial.mem_support_iff.2 ha))
      rw [weight_single, smul_eq_mul, one_mul] at e
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [← constantCoeff_eq, constEqCoeff, coeff_X] at ha
        simp [Ne.symm hI] at ha
      obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.2 ha0
      have h1 := le_weight_of_ne_zero' (fun v : inrE (depA r n) => p ^ v.1.2)
          (Finsupp.mem_support_iff.1 hu)
      have : 0 < p ^ u.1.2 := Nat.pow_pos (Fact.out : p.Prime).pos
      beta_reduce at h1 e ⊢
      omega
  · simp only [Function.Embedding.coe_subtype]
    rw [coeffEqMapDomain] at ha
    obtain ⟨b, hb, e⟩ := add12 ha
    rw [← finsupp6, ← weightEq_2 p e]
    exact hQ b hb
end Arithmetic.WittVan
end
end
end

/- P.M71548 -/
/- 逐个消去维特坐标，控制导数理想与加权次数。 -/
section
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
end Arithmetic.WittVan
end
end
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ} {q : Ideal (psIdl K (depA r n))}
/-- 改写后证明Ar40。 -/
private theorem mapAddAddMem {θ : ℝ} {A B : psIdl K (depA r n)} (hA : Ar40 p q θ A)
    (hB : Ar40 p q θ B) :
    Ar40 p q θ (A + B) := fun I hI => by
  rw [map_add]
  exact q.add_mem (hA I hI) (hB I hI)
/-- 分情形证明Ar40。 -/
private theorem idealSumMem {s t : ℝ} {A B : psIdl K (depA r n)} (hA : Ar40 p q s A)
    (hB : Ar40 p q t B) :
    Ar40 p q (s + t) (A * B) := by
  classical
  intro I hI
  rw [mulEqHasAntidiagonal]
  refine Ideal.sum_mem _ fun x hx => ?_
  have hdegAux : idlEqP p 1 x.1 + idlEqP p 1 x.2 = idlEqP p 1 I := by
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, mLeAdd]
  by_cases h₁ : idlEqP p 1 x.1 ≤ s
  · exact Ideal.mul_mem_right _ _ (hA _ h₁)
  · exact Ideal.mul_mem_left _ _ (hB _ (by linarith))
/-- 用归纳法证明PrIdeal。 -/
theorem baseExistsEqAddOfLe : PrIdeal := by
  intro p _ K _ r n q Q R c δ ρ hρ hq hR
  have base : ∀ A ∈ idealDep p c Q, Ar40 p q δ A := fun A hA I hI =>
    hq (FinsuppWt.idealBd (by linarith) Q (FinsuppWt.idealDepMem hA I))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hρ
  induction k generalizing R with
  | zero => simpa using base R (by simpa using hR)
  | succ k ih =>
    rw [pow_succ] at hR
    have h : Ar40 p q ((k + 1 : ℕ) * δ + δ) R :=
      Submodule.mul_induction_on hR (fun a ha b hb =>
          idealSumMem (ih a (Nat.succ_pos k) ha) (base b hb))
        fun x y hx hy => mapAddAddMem hx hy
    convert h using 2
    push_cast
    ring
end Arithmetic.WittVan
end
end
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
variable {σ A : Type} [CommRing A]
/-- 分情形证明系数恒等式。 -/
private theorem coeffEqWeightedHomogeneous (w : σ → ℝ) (F G : MvPolynomial σ A) (m n : ℝ)
    (hF : ∀ x ∈ F.support, m ≤ weight w x) (hG : ∀ y ∈ G.support, n ≤ weight w y) (c : σ →₀ ℕ)
    (hc : weight w c = m + n) :
    (F * G).coeff c = (weightedHomogeneousComponent w m F * weightedHomogeneousComponent w n
        G).coeff c := by
  classical
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun idealQuotient hxy => ?_
  have hsum : weight w idealQuotient.1 + weight w idealQuotient.2 = m + n := by
    rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hxy, hc]
  rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
  by_cases hx : F.coeff idealQuotient.1 = 0
  · simp [hx]
  by_cases hy : G.coeff idealQuotient.2 = 0
  · simp [hy]
  have h1 := hF _ (MvPolynomial.mem_support_iff.mpr hx)
  have h2 := hG _ (MvPolynomial.mem_support_iff.mpr hy)
  simp [show weight w idealQuotient.1 = m by linarith, show weight w idealQuotient.2 = n by linarith]
/-- 改写后证明所需的c存在。 -/
private theorem weightBound [IsDomain A] (w : σ → ℝ) (F G : MvPolynomial σ A) (a : σ →₀ ℕ)
    (ha : a ∈ F.support) (b : σ →₀ ℕ) (hb : b ∈ G.support) :
    ∃ c ∈ (F * G).support, weight w c ≤ weight w a + weight w b := by
  classical
  obtain ⟨a₀, ha₀, hminAux⟩ := F.support.exists_min_image (weight w) ⟨a, ha⟩
  obtain ⟨b₀, hb₀, hSupportExistsMinImage⟩ := G.support.exists_min_image (weight w) ⟨b, hb⟩
  set F₀ := weightedHomogeneousComponent w (weight w a₀) F
  set G₀ := weightedHomogeneousComponent w (weight w b₀) G
  have hF₀ : F₀ ≠ 0 := fun h => by
    have := congrArg (fun P : MvPolynomial σ A => P.coeff a₀) h
    rw [coeff_weightedHomogeneousComponent] at this
    simp at this
    exact MvPolynomial.mem_support_iff.mp ha₀ this
  have hG₀ : G₀ ≠ 0 := fun h => by
    have := congrArg (fun P : MvPolynomial σ A => P.coeff b₀) h
    rw [coeff_weightedHomogeneousComponent] at this
    simp at this
    exact MvPolynomial.mem_support_iff.mp hb₀ this
  obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr
      (mt MvPolynomial.support_eq_empty.mp (mul_ne_zero hF₀ hG₀))
  have hwc : weight w c = weight w a₀ + weight w b₀ :=
    ((weightedHomogeneousComponent_isWeightedHomogeneous _ F).mul
      (weightedHomogeneousComponent_isWeightedHomogeneous _ G)) (MvPolynomial.mem_support_iff.mp hc)
  refine ⟨c, ?_, ?_⟩
  · rw [MvPolynomial.mem_support_iff, coeffEqWeightedHomogeneous w F G _ _ hminAux hSupportExistsMinImage c hwc]
    exact MvPolynomial.mem_support_iff.mp hc
  · rw [hwc]
    exact add_le_add (hminAux a ha) (hSupportExistsMinImage b hb)
/-- 化简后证明weight恒等式。 -/
private theorem finsuppEq_38 (w : σ → ℝ) (c : σ →₀ ℕ) : weight (-w) c = -weight w c := by
  simp [weight_apply, Finsupp.sum]
/-- 由线性关系推出IsDomMvP。 -/
theorem weightBoundFinsuppEq : IsDomMvP := by
  intro σ A _ _ w F G a ha b hb
  refine ⟨weightBound w F G a ha b hb, ?_⟩
  obtain ⟨c, hc, hle⟩ := weightBound (-w) F G a ha b hb
  refine ⟨c, hc, ?_⟩
  simp only [finsuppEq_38] at hle
  linarith
end Arithmetic.WittVan
end
end
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ}
variable (p K) in
/-- 由MvPolynomial.map构造mvPolyElimInr_9。 -/
private def mvPolyElimInr_9 (q : Ideal (psIdl K (depA r n))) :
    psIdl K (depA r n) →+* MvPolynomial (inrE (depA r n)) (psIdl K (depA r n) ⧸ q) :=
  (MvPolynomial.map (Ideal.Quotient.mk q)).comp (isRelBind p (depA r n) K).toRingHom
/-- 改写后证明属于mvPolyElimInr_9。 -/
private theorem supportIff_8 (q : Ideal (psIdl K (depA r n))) (F : psIdl K (depA r n))
    (I : ProjH (depA r n)) :
    I ∈ (mvPolyElimInr_9 p K q F).support ↔ D p K I F ∉ q := by
  rw [MvPolynomial.mem_support_iff, Ne, ← Ideal.Quotient.eq_zero_iff_mem]
  exact Iff.rfl
variable (p K) in
/-- 要求所需的I存在。 -/
private def SupportCond_2 (q : Ideal (psIdl K (depA r n))) (F : psIdl K (depA r n)) : Prop :=
  ∃ I ∈ (mvPolyElimInr_9 p K q F).support, ∃ a ∈ F.support, idlEqP p 1 I ≤ idlEqP p 1 a / p
/-- 用反证法证明Ar96。 -/
theorem outPrime_5 : Ar96 := by
  intro ext p _ K _ r n q R θ hq hR hdegAux hind
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set w : inrE (depA r n) → ℝ := fun v => (1 : Fin r → ℝ) v.1.1 * natBd p v
  have hw : ∀ a : ProjH (depA r n), idlEqP p 1 a = weight w a := fun _ => rfl
  by_contra hcon
  push Not at hcon
  have key : ∀ x : psIdl K (depA r n), x ≠ 0 → x ∣ R → SupportCond_2 p K q x := by
    intro x
    refine UniqueFactorizationMonoid.induction_on_prime x (fun h => absurd rfl h) ?_ ?_
    · intro x hx _ _
      obtain ⟨c, hc, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 hx
      have hValueNonneg_47 : C c ∉ q := fun h => hq.ne_top (Ideal.eq_top_of_isUnit_mem q h (hc.map C))
      refine ⟨0, (supportIff_8 q _ 0).2 ?_, 0, ?_, by simp [idlEqP]⟩
      · have hcop : isRelBind p (depA r n) K (C c) = C (C c) := by
          rw [← algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_apply, algebraMap_eq]
        change (isRelBind p (depA r n) K (C c)).coeff 0 ∉ q
        rwa [hcop, coeff_zero_C]
      · rw [MvPolynomial.mem_support_iff, coeff_zero_C]
        exact hc.ne_zero
    · intro a f ha hf ih hfaCore hdivAux
      obtain ⟨I₂, hI₂, a₂, ha₂, hle₂⟩ := ih ha ((dvd_mul_left a f).trans hdivAux)
      obtain ⟨a₁, ha₁, hUnivGtGood⟩ := hcon f hf.irreducible ((dvd_mul_right f a).trans hdivAux)
      unfold Ar40 at hUnivGtGood
      push Not at hUnivGtGood
      obtain ⟨I₁, hle₁, hI₁⟩ := hUnivGtGood
      rw [← supportIff_8] at hI₁
      obtain ⟨c, hc, hcle⟩ := (ext _ _ w _ _ I₁ hI₁ I₂ hI₂).1
      obtain ⟨c', hc', hAlgebraMapEqBy_8⟩ := (ext _ _ w _ _ a₁ ha₁ a₂ ha₂).2
      refine ⟨c, by rwa [map_mul], c', hc', ?_⟩
      rw [hw, hw] at hle₁ hle₂ ⊢
      have h : (weight w a₁ + weight w a₂) / (p : ℝ) ≤ weight w c' / p := by gcongr
      rw [add_div] at h
      linarith
  obtain ⟨I, hI, a, ha, hle⟩ := key R hR dvd_rfl
  have hda : idlEqP p 1 a ≤ p * θ := ((mem_restrictSupport_iff K).1 hdegAux) ha
  have hθ : idlEqP p 1 I ≤ θ := by
    calc idlEqP p 1 I ≤ idlEqP p 1 a / p := hle
      _ ≤ p * θ / p := by gcongr
      _ = θ := by field_simp
  exact (supportIff_8 q R I).1 hI (hind I hθ)
end Arithmetic.WittVan
end
end
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
/-- 用外延性验证所需的G存在。 -/
private theorem powEqF {p : ℕ} [Fact p.Prime] {σ K : Type} [Field K] [CharP K p]
    [PerfectRing K p]
    (F : MvPolynomial σ K) (h : ∀ a ∈ F.support, ∀ v, p ∣ a v) : ∃ G : MvPolynomial σ K,
        G ^ p = F := by
  classical
  refine ⟨∑ a ∈ F.support, monomial (a.mapRange (· / p) (Nat.zero_div p))
      ((frobeniusEquiv K p).symm (F.coeff a)),
    ?_⟩
  rw [sum_pow_char]
  conv_rhs => rw [F.as_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : p • a.mapRange (· / p) (Nat.zero_div p) = a := by
    ext v
    simp [Nat.mul_div_cancel' (h a ha v)]
  rw [monomial_pow, ha', ← frobenius_def, frobenius_apply_frobeniusEquiv_symm]
/-- 用反证法证明PrIsCl4。 -/
theorem pushNotAux_2 : PrIsCl4 := by
  intro p _ K _ _ _ r n F hF
  by_contra h
  push Not at h
  have hD : ∀ v : inrE (depA r n), D p K (single v 1) F = 0 := by
    rintro ⟨⟨l, j⟩, hj⟩
    have h0 : 0 < depA r n l := by dsimp only at hj; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero j (Fact.out : p.Prime).ne_zero)
    have hz : D p K (single (⟨(l, 0), h0⟩ : inrE (depA r n)) 1) F = 0 := h _ rfl
    rw [← FinsuppWt.finsupp34 l h0 j hj, hk, pow_succ, Module.End.mul_apply]
    erw [hz, map_zero]
  have hdvd : ∀ a ∈ F.support, ∀ v, p ∣ a v := fun a ha v =>
    FinsuppWt.pDvd (pderivEqZero5 (p := p) (fun u _ => hD u) v rfl) ha
  obtain ⟨G, rfl⟩ := powEqF F hdvd
  exact not_irreducible_pow (Fact.out : p.Prime).one_lt.ne' hF
end Arithmetic.WittVan
end
end
end
