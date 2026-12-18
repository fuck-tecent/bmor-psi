import Conjectures.Goldbach.AlreadFieldsGeneral.GeneralPosition
import Conjectures.Goldbach.AlreadFieldsGeneral.TowerStepDistances
import Conjectures.Goldbach.AlreadFieldsGeneral.UltralimitSequences2

/-!
数域上的显式 abc 不等式。以下各节编号对应 Arithmetic/project-13/src 中的原文件。
Copyright 2026 Levent Alpöge，原作与匿名合作者及 Claude 合作完成。
Copyright 2026 Andrew V. Sutherland，可读版及名称对照表。
https://github.com/AndrewVSutherland/alpoge-anon-claude
依据 Apache License 2.0 移植至 4.36.0，合并相邻模块，改写部分证明并补充中文注释。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache License 2.0 授权。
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

/- P.M22662 -/
/- 控制素数集上剩余映射的累计误差。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
omit [Fact p.Prime] [NeZero p] in
/-- 由多项式不等式推出所需的c存在。 -/
theorem addLeCard_6 {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (hNeA : α ≠ γ) (a : σ × Fin n → ℝ≥0)
    (ha : SubMem (fun j => a (α, j)) fun j => a (γ, j)) (k : ℕ) : ∃ c : ℝ,
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (η : ℝ) (Λ : Finset ℝ) (𝒥 : ResGeo.ExpSr W n η Λ) (l : ℝ),
      𝒥.SmMod2 → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ ResGeo.hiEnd η x ≤ l) → 2 * k + 8 ≤ p →
      Ar5 (limNe 𝒥) (∑ x ∈ Λ, ResGeo.lo η x ^ 2 * ResGeo.winMass η) α γ a k
        (η * (n * ∑ x ∈ Λ, ResGeo.lo η x ^ 2 * ResGeo.winMass η) + c * (Λ.card + 1) ^ 2 * l ^ 2 / p) := by
  obtain ⟨b, c, hc, hb, hENNRealGt, parts⟩ := CombToNNRealThry.cardBdE3 hNeA ha
  refine ⟨2 * n * k * (2 + 2 * n + n * ∑ q, a q), fun p _ _ W η Λ 𝒥 l hK hη existsCongr hl hp E N β χ s hE hN hβ hs => ?_⟩
  have dep : ∀ (l : Λ) m, subMemL (fun j => CombToNNRealThry.cardBd η Λ a (α, l, j)) (m + 1) ≤
      subMemL (fun j => CombToNNRealThry.cardBd η Λ a (γ, l, j)) m := fun l m => by
    rw [CombToNNRealThry.subMem5, CombToNNRealThry.subMem5]
    exact mul_le_mul_left (ha m).2.2 _
  have label : ∀ v, limNe 𝒥 (Function.update E α fun ω => E α ω + N v * E γ ω) a =
      𝒥.comb (CombToNNRealThry.evNIdl E α γ (zMod32 (N v))) (CombToNNRealThry.cardBd η Λ a) := fun v => by
    obtain ⟨χ', h⟩ := CombToNNRealThry.zMod34 (N v)
    simpa only [one_mul, CombToNNRealThry.expEqPoly] using CombToNNRealThry.comb3 hE hNeA 𝒥 isUnit_one h dep
  obtain ⟨χ', hχ⟩ := CombToNNRealThry.exliftA hs
  simp only [label]
  rw [CombToNNRealThry.expEqPoly, CombToNNRealThry.expEqPoly, CombToNNRealThry.comb3 hE hNeA 𝒥 hβ hχ dep, CombToNNRealThry.comb4 𝒥 hE, hENNRealGt,
    CombToNNRealThry.evalIdEqUniv hN fun t => 𝒥.comb (CombToNNRealThry.evNIdl E α γ t) (CombToNNRealThry.cardBd η Λ a)]
  have card : (Finset.univ.map ⟨_, hN⟩).card = k := by simp
  have main := CombToNNRealThry.sumEqCard 𝒥 hE hNeA hK hη existsCongr hl (b := CombToNNRealThry.cardBd η Λ b)
    (fun l m => by simp only [CombToNNRealThry.completionE, CombToNNRealThry.subMem5, hb, sub_self]) hc (parts η Λ) (card.symm ▸ hp) s
  have size := (CombToNNRealThry.sumBd29 (Finset.univ.map ⟨_, hN⟩) _ s).trans (Finset.sum_le_card_nsmul _ _ _ fun t _ =>
    CombToNNRealThry.combLeCard 𝒥 (CombToNNRealThry.zInfty hE hNeA t) hη existsCongr hl a)
  rw [card] at main size
  refine le_trans ?_ main
  have hκ : 0 ≤ ∑ x ∈ Λ, ResGeo.lo η x ^ 2 * ResGeo.winMass η :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (CombToNNRealThry.valNonneg31 hη existsCongr)
  have hsum : (∑ j, c j : ℝ) ≤ n := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (c j : ℝ)) 1 fun j _ => hc j
  have err := CombToNNRealThry.numNonneg (n := n) (k := k) (S := ∑ q, a q) (p := p) (by positivity)
    (CombToNNRealThry.cardNonneg hη existsCongr hl) (size.trans_eq (nsmul_eq_mul _ _))
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hsum (mul_nonneg hη.le hκ)]
end APF.Ultralimits
end
end

/- P.M36861 -/
/- 控制素数集上剩余映射的累计误差。 -/
section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.BddDeg
open UFTopUnif
variable {A : AGG} {d : ArakDeg A} {R : UFTopUnif} {b C : ℕ} {Λ : ℝ → Finset ℝ}
  {ζ : ℝ → ∀ P : Nat.Primes, BotCases (p := P) (A.res P) R.n} {κ : ℝ}
/-- 由eventually推出R.J。 -/
theorem filter3 {q : ℝ → Prop} (h : ∀ᶠ J in atTop, q J) : ∀ᶠ i in (R.U : Filter ℕ), q (R.J i) := tendstoFilter.eventually h
/-- 沿滤子验证幂的上界。 -/
theorem powBoundAux_316 :
    ∀ᶠ p in R.filterPrimes, R.J p.1 ^ 10 ≤ ((p.2 : ℕ) : ℝ) ∧ ((p.2 : ℕ) : ℝ) ≤ 2 * R.J p.1 ^ 10 := by
  rw [R.filterPrimesIffPrime]
  filter_upwards [R.aMembershipEventuallyMem, R.tendstoFilter_4.eventually (filter3 (eventually_ge_atTop 1))] with p h hJA _
  exact ⟨(R.prLePow h hJA).2.1, (R.prLePow h hJA).2.2.1⟩
/-- 沿滤子验证R.J的上界。 -/
theorem filterPrimes_6 : ∀ᶠ p in R.filterPrimes, R.J p.1 ≤ ((p.2 : ℕ) : ℝ) := by
  filter_upwards [powBoundAux_316, R.tendstoFilterPrimes.eventually (filter3 (eventually_ge_atTop 1))] with p h hJA
  exact (le_self_pow₀ hJA (by norm_num)).trans h.1
/-- 沿滤子验证SmOnePt。 -/
theorem filterPrimesSubringMembership (hT : ∀ᶠ J in atTop, PrimesResErr d b C J (Λ J) (ζ J)) : ∀ᶠ p in R.filterPrimes,
    SmOnePt (ζ (R.J p.1) p.2) (zilberHeights (R.J p.1) (Λ (R.J p.1))) (srMem3 (R.J p.1) (Λ (R.J p.1))) (lePrimes b (R.J p.1)) := by
  filter_upwards [powBoundAux_316, R.tendstoFilterPrimes.eventually (filter3 hT)] with p window h
  obtain ⟨𝒥, hζ, -⟩ := h.matNeZero
  have := sumMem5 (𝒥 p.2 window.1 window.2) (lePrimes b (R.J p.1)) (valNonneg19 h.largeAux)
    fun x hx => ⟨(h.mem x hx).1, (h.mem x hx).2.trans logBd17⟩
  rwa [← (hζ p.2 window.1 window.2).2] at this
/-- 由多项式不等式推出基数的上界。 -/
theorem subringMembershipLePow (hT : ∀ᶠ J in atTop, PrimesResErr d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => zilberHeights J (Λ J) / (lePrimes b J : ℝ) ^ 2) atTop (𝓝 κ)) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in atTop, ∀ P : ℝ, J ≤ P → srMem J * (R.n * zilberHeights J (Λ J)) + c * ((Λ J).card + 1) ^ 2 * (lePrimes b J : ℝ) ^ 2 / P ≤
      ε * (lePrimes b J : ℝ) ^ 2 := by
  have small := (tendstoSubringMembership.mul (hκ.const_mul (R.n : ℝ))).add ((tendstoGtLog_17 6).const_mul |c|)
  rw [zero_mul, mul_zero, add_zero] at small
  filter_upwards [hT, small.eventually_le_const hε, eventually_gt_atTop 0] with J h le hJA P hP
  have lam := oneLePowLogBoundLe (b := b) h.largeAux
  have ht := h.largeAux
  have card : ((Λ J).card + 1 : ℝ) ≤ Real.log J ^ 3 := by nlinarith [h.card]
  have second : c * ((Λ J).card + 1) ^ 2 / P ≤ |c| * (Real.log J ^ 6 / J) := by
    rw [mul_div_assoc, show 6 = 3 * 2 from rfl, pow_mul]
    refine (mul_le_mul_of_nonneg_right (le_abs_self c) (div_nonneg (sq_nonneg _) (hJA.le.trans hP))).trans ?_
    gcongr
  rw [← div_le_iff₀ (by positivity), add_div, mul_div_assoc, mul_div_assoc, div_right_comm,
    mul_div_cancel_right₀ _ (by positivity)]
  linarith
/-- 沿滤子验证Ar5。 -/
theorem filterPrimes_5 (hT : ∀ᶠ J in atTop, PrimesResErr d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => zilberHeights J (Λ J) / (lePrimes b J : ℝ) ^ 2) atTop (𝓝 κ))
    {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n → ℝ≥0} (k : ℕ) {ε : ℝ} (hNeA : α ≠ γ)
    (ha : SubMem (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) : ∀ᶠ p in R.filterPrimes,
      Ar5 (ζ (R.J p.1) p.2) (zilberHeights (R.J p.1) (Λ (R.J p.1))) α γ a k (ε * (lePrimes b (R.J p.1) : ℝ) ^ 2) := by
  obtain ⟨c, hc⟩ := addLeCard_6 hNeA a ha k
  filter_upwards [powBoundAux_316, filterPrimes_6, R.tendstoFilterPrimes.eventually (filter3 (hT.and ((subringMembershipLePow hT hκ c hε).and
    (eventually_ge_atTop ((2 * k + 8 : ℕ) : ℝ)))))] with p window hP ⟨h, err, hk⟩
  obtain ⟨𝒥, hζ, -⟩ := h.matNeZero
  have main := hc p.2 _ _ _ (𝒥 p.2 window.1 window.2) (lePrimes b (R.J p.1)) (hζ _ _ _).1 (valNonneg19 h.largeAux).1
    (valNonneg19 h.largeAux).2 (fun x hx => ⟨(h.mem x hx).1, (h.mem x hx).2.trans logBd17⟩) (Nat.cast_le.1 (hk.trans hP))
  rw [← (hζ p.2 window.1 window.2).2] at main
  intro E N β χ s hE hN hβ hs
  exact le_trans (sub_le_sub_left (err _ hP) _) (main E N β χ s hE hN hβ hs)
/-- 由线性关系推出所需的E存在。 -/
theorem zModLePow_3 {z : ℕ → ℝ} (hz : R.FilterLogCond z) :
    ∃ E : ∀ p : ℕ × Nat.Primes, Unit → MSS → ZMod ((p.2 : ℕ) ^ R.n), (∀ p, LocU fun ω α => E p α ω) ∧
      ∀ᶠ p in R.filterPrimes, (eventProb fun ω => ∃ α, E p α ω ≠ (ResGeo.sm60 (z p.1) 0 ω : ZMod _)) ≤ (R.J p.1)⁻¹ ^ 4 := by
  choose E valE2 hE using fun p : ℕ × Nat.Primes => zLeExp (z p.1) ((p.2 : ℕ) ^ R.n)
  refine ⟨E, valE2, ?_⟩
  have power : ∀ᶠ p in R.filterPrimes, R.J p.1 * (((p.2 : ℕ) ^ (R.n + 1) : ℕ) : ℝ) ≤ Real.exp (R.logA17 p.1) :=
    IdxDiscrete.powLeExp_9 (R := { R with n := R.n + 1 })
  filter_upwards [power, powBoundAux_316, R.tendstoFilterPrimes.eventually (hz.1.and (hz.valNonneg3.and
    (filter3 (eventually_ge_atTop 2))))] with p hp window ⟨low, h₀, hJA⟩
  refine (hE p h₀).trans ?_
  have four : R.J p.1 ^ 4 ≤ (p.2 : ℕ) := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans window.1
  rw [inv_pow, div_le_iff₀ (Real.exp_pos _), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (hp.trans (Real.exp_le_exp.2 low))
  push_cast
  rw [pow_succ _ R.n, mul_assoc]
  gcongr
/-- 沿滤子验证lePrimes恒等式。 -/
theorem fEq_30 {ι : Type} {l : Filter ι} {J f : ι → ℝ} (hJA : Tendsto J l atTop)
    (h : ∀ᶠ x in l, |f x| ≤ 10 * (Real.log (J x))⁻¹ * Real.log (J x) ^ b) :
    f =o[l] fun x => (lePrimes b (J x) : ℝ) := by
  refine .of_bound fun ε hε => ?_
  have small := (tendstoGtLog_14.comp hJA).const_mul 10
  rw [mul_zero] at small
  filter_upwards [h, small.eventually_le_const hε, hJA.eventually_ge_atTop 1] with x hx le one
  rw [Real.norm_natCast]
  exact hx.trans (mul_le_mul le logBd17 (pow_nonneg (Real.log_nonneg one) b) hε.le)
/-- 由线性关系推出幂的上界。 -/
theorem powBoundAux_789 {t : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) : t ^ 2 ≤ t⁻¹ * t ^ b := by
  rw [← div_eq_inv_mul, le_div_iff₀ (by linarith), ← pow_succ]
  exact pow_le_pow_right₀ (by linarith) hb
/-- 清分母后证明幂的上界。 -/
theorem powBoundAux_856 {t e : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) (he : e ≤ 1) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √e) ≤ 10 * t⁻¹ * t ^ b := by
  have t₀ : 0 < t := by linarith
  have root : t ^ 2 * √e ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 he) (sq_nonneg t)
  have inv : t ^ 2 * t⁻¹ ^ 5 ≤ t⁻¹ := by
    rw [show t ^ 2 * t⁻¹ ^ 5 = t⁻¹ ^ 3 by field_simp]
    exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
  linarith [powBoundAux_789 ht hb, mul_le_mul_of_nonneg_right inv (pow_pos t₀ b).le]
section Lift
variable {c : ℝ} {j : Fin R.n} {z : ℕ → ℝ} {L : smVarieties} {y : ℕ → A.M.F} {suppLeLog : ℕ → Finset ℕ} {err : ℕ → Nat.Primes → ℝ}
/-- 分情形证明所需的f存在。 -/
theorem matE54 {ι β : Type*} {l : Filter ι} {p q : ι → β → Prop} (elimEtaleLam : ∀ i, ∃ x, p i x)
    (h : ∀ᶠ i in l, ∃ x, p i x ∧ q i x) : ∃ f : ι → β, (∀ i, p i (f i)) ∧ ∀ᶠ i in l, q i (f i) := by
  have all : ∀ i, ∃ x, p i x ∧ ((∃ x, p i x ∧ q i x) → q i x) := fun i => by
    by_cases good : ∃ x, p i x ∧ q i x
    · exact good.imp fun _ hx => ⟨hx.1, fun _ => hx.2⟩
    · exact (elimEtaleLam i).imp fun _ hx => ⟨hx, fun h => absurd h good⟩
  choose f hp hq using all
  exact ⟨f, hp, h.mono hq⟩
/-- 由线性关系推出所需的y存在。 -/
theorem existsErrPrimes (hA : d.NumMap c) (hT : ∀ᶠ J in atTop, PrimesResErr d b C J (Λ J) (ζ J)) (hz : R.FilterLogCond z)
    (j : Fin R.n) : ∃ (y : ℕ → A.M.F) (suppLeLog : ℕ → Finset ℕ) (err : ℕ → Nat.Primes → ℝ),
      (∀ i, A.IsFinGenerated (y i) ∧ BinFm.IntStep (y i) ⌊Real.log (R.J i) ^ (b + 5)⌋₊) ∧ ∀ᶠ i in (R.U : Filter ℕ),
        PrimesSmErr d c b C (R.J i) (zilberHeights (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i) (ResGeo.sm60 (z i) 0) (y i) (suppLeLog i)
          (err i) := by
  obtain ⟨c', hc', high⟩ := hz.2
  obtain ⟨f, hf⟩ := matE54 (l := (R.U : Filter ℕ))
    (p := fun i (x : A.M.F × Finset ℕ × (Nat.Primes → ℝ)) => A.IsFinGenerated x.1 ∧ BinFm.IntStep x.1 ⌊Real.log (R.J i) ^ (b + 5)⌋₊)
    (q := fun i x => PrimesSmErr d c b C (R.J i) (zilberHeights (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i) (ResGeo.sm60 (z i) 0)
      x.1 x.2.1 x.2.2) (fun _ => ⟨(0, ∅, 0), .aevalIff, BinFm.IntStep.aevalIff.lam2 (Nat.zero_le _)⟩) (by
    filter_upwards [filter3 hT, hz.1, high, hz.valNonneg3, filter3 (eventually_ge_atTop 0),
      filter3 (Real.tendsto_log_atTop.eventually_ge_atTop C)] with i h low high h₀ hJA hC
    have above : C * Real.log (R.J i) ≤ z i := by
      rw [logA17, sq] at low
      exact (mul_le_mul_of_nonneg_right hC (by linarith [h.largeAux])).trans low
    obtain ⟨y, suppLeLog, err, hy⟩ := h.exErrLog hA j above
      (high.trans (mul_le_mul_of_nonneg_right hc'.le hJA)) (ResGeo.sm83 hJA h₀ 0)
    exact ⟨(y, suppLeLog, err), hy⟩)
  exact ⟨fun i => (f i).1, fun i => (f i).2.1, fun i => (f i).2.2, hf⟩
/-- 清分母后证明所需的g存在。 -/
theorem exceptionalLeHt (hc : 0 ≤ c) (hκ : Tendsto (fun J => zilberHeights J (Λ J) / (lePrimes b J : ℝ) ^ 2) atTop (𝓝 κ))
    (hz : R.FilterLogCond z) (h : ∀ᶠ i in (R.U : Filter ℕ), PrimesSmErr d c b C (R.J i) (zilberHeights (R.J i) (Λ (R.J i))) (ζ (R.J i)) j
      (z i) (L i) (y i) (suppLeLog i) (err i)) :
    ∃ g : ℕ → ℝ, Tendsto g (R.U : Filter ℕ) (𝓝 ((j + 1) * κ * R.logLeRk2 z)) ∧ ∀ᶠ i in (R.U : Filter ℕ),
      ∀ T : Finset Nat.Primes,
        d.D (y i) + ∑ P ∈ T, err i P * Real.log P ≤ g i * ((lePrimes b (R.J i) : ℝ) ^ 2 * R.J i) := by
  have factor : Tendsto (fun J : ℝ => 1 + 3 / √(Real.log J)) atTop (𝓝 (1 + 0)) :=
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)).const_add 1
  have main := (((factor.mul_const ((j : ℕ) + 1 : ℝ)).mul hκ).comp R.tendstoFilter).mul hz.tendstoGtTop5
  have powLeAdd := (((tendstoGtLog_17 (2 + b + C)).const_mul 2).add
    ((tendstoGtLog_17 (2 + (b + 5) * 2)).const_mul (4 * c))).comp R.tendstoFilter
  have both := main.add powLeAdd
  simp only [add_zero, mul_zero, one_mul] at both
  refine ⟨_, both, ?_⟩
  filter_upwards [h, filter3 (Real.tendsto_log_atTop.eventually_ge_atTop 3), filter3 (eventually_gt_atTop 0)]
    with i hi ht hJA T
  refine (hi.height T).trans ?_
  have lam := oneLePowLogBoundLe (b := b) ht
  simp only [Function.comp]
  set t := Real.log (R.J i)
  set l : ℝ := (lePrimes b (R.J i) : ℝ)
  have sumSm2 : 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) ≤
      2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) * l ^ 2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ lam)
  refine (add_le_add le_rfl sumSm2).trans_eq ?_
  field_simp
  ring
/-- 清分母后证明距离恒等式。 -/
theorem distEq_20 (hb : 3 ≤ b) (h : ∀ᶠ i in (R.U : Filter ℕ), PrimesSmErr d c b C (R.J i) (zilberHeights (R.J i) (Λ (R.J i)))
      (ζ (R.J i)) j (z i) (L i) (y i) (suppLeLog i) (err i))
    (polyMvP2 : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤ R.J i ^ 4)
    {E : ∀ p : ℕ × Nat.Primes, Unit → MSS → ZMod ((p.2 : ℕ) ^ R.n)} (valE2 : ∀ p, LocU fun ω α => E p α ω)
    (hat : ∀ᶠ p in R.filterPrimes, (eventProb fun ω => ∃ α, E p α ω ≠ (L p.1 ω : ZMod _)) ≤ (R.J p.1)⁻¹ ^ 4) :
    (fun p => dist (A.reduceFil p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.filterPrimes]
      fun p => (lePrimes b (R.J p.1) : ℝ) := by
  have share : Tendsto (fun i => 2 * (Real.log (R.J i))⁻¹ ^ 3) (R.U : Filter ℕ) (𝓝 0) := by
    simpa only [zero_pow three_ne_zero, mul_zero, Function.comp] using
      ((tendstoGtLog_14.comp R.tendstoFilter).pow 3).const_mul 2
  have good : ∀ᶠ p in R.filterPrimes, (p.2 : ℕ) ∉ suppLeLog p.1 :=
    R.filterPrimesIffPrime.2 ((R.tendstoIffSqueezeZeroNotMem suppLeLog _ share (h.mono fun i hi => hi.hCardLeLog)).mono fun _ hp _ => hp)
  refine fEq_30 (R.tendstoFilter.comp R.tendstoFilterPrimes) ?_
  filter_upwards [good, hat, powBoundAux_316, R.powBoundAux_58 err (h.mono fun i hi => hi.valueNonneg_13) polyMvP2,
    R.tendstoFilterPrimes.eventually (h.and (filter3 ((Real.tendsto_log_atTop.eventually_ge_atTop 3).and
      ((logLePow_6 (b + 5) one_pos).and (eventually_ge_atTop 8)))))]
    with p good hat window small ⟨sum, ht, range, hJA⟩
  rw [abs_of_nonneg dist_nonneg]
  refine (sum.red p.2 window.1 window.2 good _ (valE2 p) hat).trans (powBoundAux_856 ht hb ?_)
  rw [Real.rpow_one] at range
  calc 8 * Real.log (R.J p.1) ^ (b + 5) * err p.1 p.2 ≤ R.J p.1 * R.J p.1 * (1 / R.J p.1 ^ 2) := by
        have := sum.valueNonneg_13 p.2
        gcongr
    _ = 1 := by field_simp
/-- 由线性关系推出所需的L存在。 -/
theorem exliftA (hA : d.NumMap c) (hb : 3 ≤ b) (hT : ∀ᶠ J in atTop, PrimesResErr d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => zilberHeights J (Λ J) / (lePrimes b J : ℝ) ^ 2) atTop (𝓝 κ)) (hz : R.FilterLogCond z) (j : Fin R.n) :
    ∃ (L : smVarieties) (y : ℕ → A.M.F) (E : _), R.MesUnif L z ∧ IntLog d R (fun i => lePrimes b (R.J i)) y ∧
      ultralimit R.U (fun i => d.D (y i) / ((lePrimes b (R.J i) : ℝ) ^ 2 * R.J i)) ≤ (j + 1) * κ * R.logLeRk2 z ∧
      R.FilterPrimesPrimes (fun _ : Unit => L) E ∧
      (fun p => dist (A.reduceFil p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.filterPrimes]
        fun p => (lePrimes b (R.J p.1) : ℝ) := by
  have largeAux := filter3 (R := R) (Real.tendsto_log_atTop.eventually_ge_atTop 3)
  obtain ⟨y, suppLeLog, err, fin, sum⟩ := existsErrPrimes hA hT hz j
  obtain ⟨g, lim, bound⟩ := exceptionalLeHt hA.nonneg hκ hz sum
  set K := (j + 1) * κ * R.logLeRk2 z + 1
  have hK := lim.eventually_le_const (lt_add_one _)
  have pos : ∀ᶠ i in (R.U : Filter ℕ), 0 < (lePrimes b (R.J i) : ℝ) ^ 2 * R.J i := by
    filter_upwards [largeAux, filter3 (eventually_gt_atTop 0)] with i ht hJA
    exact mul_pos (pow_pos (one_pos.trans_le (oneLePowLogBoundLe ht)) 2) hJA
  have height : ∀ᶠ i in (R.U : Filter ℕ), d.D (y i) / ((lePrimes b (R.J i) : ℝ) ^ 2 * R.J i) ≤ g i := by
    filter_upwards [bound, pos] with i hi h₀
    simpa only [div_le_iff₀ h₀, Finset.sum_empty, add_zero] using hi ∅
  have hPowEqBy_674 : ∀ᶠ i in (R.U : Filter ℕ), |d.D (y i) / ((lePrimes b (R.J i) : ℝ) ^ 2 * R.J i)| ≤ K := by
    filter_upwards [height, hK, pos] with i hi le h₀
    exact (abs_of_nonneg (div_nonneg (d.valNonneg4 (fin i).1) h₀.le)).trans_le (hi.trans le)
  have polyMvP2 : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤ R.J i ^ 4 := by
    filter_upwards [bound, hK, pos, largeAux, filter3 (eventually_ge_atTop K), filter3 (eventually_ge_atTop 1),
      filter3 (logLePow_6 ((b + 1) * 2) one_pos)] with i hi le h₀ ht h₁ hJA lam T
    rw [Real.rpow_one, pow_mul] at lam
    have sq : (lePrimes b (R.J i) : ℝ) ^ 2 ≤ R.J i := (pow_le_pow_left₀ (Nat.cast_nonneg _) (logBound_87 ht) 2).trans lam
    calc ∑ P ∈ T, err i P * Real.log P ≤ g i * ((lePrimes b (R.J i) : ℝ) ^ 2 * R.J i) := by
          linarith [hi T, d.valNonneg4 (fin i).1]
      _ ≤ R.J i * (R.J i * R.J i) := by
          gcongr
          exact le.trans h₁
      _ = R.J i ^ 3 := by ring
      _ ≤ R.J i ^ 4 := pow_le_pow_right₀ hJA (by norm_num)
  obtain ⟨E, valE2, hat⟩ := zModLePow_3 hz
  refine ⟨fun i => ResGeo.sm60 (z i) 0, y, E, ?_, ⟨fun i => (fin i).1, ⟨_, fun i => (fin i).2, ?_⟩, ?_, ?_⟩,
    le_of_tendsto_of_tendsto (tendstoTendstoGt R.U hPowEqBy_674) lim height, ⟨.of_forall valE2, ?_⟩,
    distEq_20 hb sum polyMvP2 valE2 hat⟩
  · exact monoValueNonneg_4 (fun i => loc9 _) hz
      (zeroGt.mono' (.of_forall fun _ => valNonneg27 _ _) (hz.valNonneg3.mono fun _ => mesNonpos))
  · refine .of_bound' ?_
    filter_upwards [largeAux, filter3 (logLePow_6 (b + 5) (by norm_num : (0 : ℝ) < 1 / 10))] with i ht le
    rw [Real.norm_natCast]
    exact (Nat.floor_le (by positivity)).trans (le.trans (le_abs_self _))
  · refine fEq_30 R.tendstoFilter ?_
    filter_upwards [sum, largeAux] with i hi ht
    linarith [hi.mean, powBoundAux_789 ht hb, sq_nonneg (Real.log (R.J i))]
  · refine .of_bound K ?_
    filter_upwards [hPowEqBy_674, pos] with i hi h₀
    rwa [abs_div, div_le_iff₀ (abs_pos.2 h₀.ne')] at hi
  · refine IdxDiscrete.fEq_5 (isBigO_refl _ _) (fun _ => IdxDiscrete.valNonneg6 _) ?_
    filter_upwards [hat, R.tendstoFilterPrimes.eventually (filter3 (eventually_ge_atTop 1))] with p hp hJA
    rw [one_div]
    exact hp.trans (pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ hJA) (by norm_num))
end Lift
end APF.Ultralimits.BddDeg
end
end

/- P.M95714 -/
/- 控制素数集上剩余映射的累计误差。 -/
section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.SideWindows
open Ultralimits RMA
/-- 化简后证明eNNRealLeMetric恒等式。 -/
theorem matEqRange (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) : Ultralimits.eNNRealLeMetric n κ a = Ultralimits.eNNRealLeMetric n 1 a * κ := by
  simp only [Ultralimits.eNNRealLeMetric, Finset.sum_mul, mul_one]
section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
/-- 整理多项式得幂恒等式。 -/
theorem zetaEqMul {ζ : BotCases W n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : SmOnePt ζ κ κ₁ l) {E : σ → MSS → ZMod (p ^ n)}
    (hE : LocU fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    radius (ζ E a) ^ 2 = (∑ x, ∑ y, (a x : ℝ) * cardEqT σ n 1 x y * a y) * κ := by
  rw [← matEqPow, h.gram E a a hE]
  simp only [Finset.sum_mul, IsBigAsymptotics.ofApplyEqRange σ n κ]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
/-- 由多项式不等式推出Ar5。 -/
theorem addGt_67 {ζ ζ' : BotCases W n} {κ κ' e δ r : ℝ} {α γ : σ} (hNeA : α ≠ γ) {a : σ × Fin n → ℝ≥0} {k : ℕ}
    (opTgt : ∀ E : σ → MSS → ZMod (p ^ n), (LocU fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ δ)
    (size : ∀ E : σ → MSS → ZMod (p ^ n), (LocU fun ω α => E α ω) → radius (ζ E a) ≤ r)
    (h : Ar5 ζ κ α γ a k e) :
    Ar5 ζ' κ' α γ a k (e + (Ultralimits.eNNRealLeMetric n 1 (fun j => a (α, j)) - Ultralimits.eNNRealLeMetric n 1 fun j => a (γ, j)) * (κ - κ') +
      2 * k * (δ * (2 * r + δ))) := by
  intro E N β χ s hE hN hβ hs
  have main := h E N β χ s hE hN hβ hs
  have label : ∀ v, LocU fun ω δ => Function.update E α (fun ω => E α ω + N v * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using CombToNNRealThry.updateGt hE hNeA isUnit_one (N v)
  have test := CombToNNRealThry.updateGt hE hNeA hβ χ
  have inj : Function.Injective fun v => oneCl (zMod32 (N v)) := CombToNNRealThry.injGtMod.comp hN
  have hδ : 0 ≤ δ := dist_nonneg.trans (opTgt E hE)
  have hr : 0 ≤ r := (valNN _).trans (size E hE)
  have logGt_2 : ∀ E : σ → MSS → ZMod (p ^ n), (LocU fun ω α => E α ω) → radius (ζ' E a) ≤ radius (ζ E a) + δ :=
    fun E hE => (dist_triangle _ (ζ E a) _).trans (by linarith [opTgt E hE, show dist (ζ E a) 0 = radius (ζ E a) from rfl])
  obtain ⟨evalBd, bound⟩ := distBd22 p inj (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a)
    (fun v => ζ' (Function.update E α fun ω => E α ω + N v * E γ ω) a) (oneCl s)
  have hEvalBoundEq := evalBd.trans (Finset.sum_le_card_nsmul _ _ δ fun v _ => (dist_comm _ _).trans_le (opTgt _ (label v)))
  have bound' := bound.trans (Finset.sum_le_card_nsmul _ _ r fun v _ => size _ (label v))
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hEvalBoundEq bound'
  set h := evalE7 p (fun v => oneCl (zMod32 (N v))) (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a) (oneCl s)
  set h' := evalE7 p (fun v => oneCl (zMod32 (N v))) (fun v => ζ' (Function.update E α fun ω => E α ω + N v * E γ ω) a) (oneCl s)
  set w := ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  set w' := ζ' (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  have first : cPair h w - cPair h w' ≤ k * r * δ := (matLeDist h w w').trans
    (mul_le_mul bound' (dist_comm w w' ▸ opTgt _ test) dist_nonneg (by positivity))
  have second : cPair w' h - cPair w' h' ≤ (r + δ) * (k * δ) := (matLeDist w' h h').trans
    (mul_le_mul ((logGt_2 _ test).trans (by linarith [size _ test])) hEvalBoundEq dist_nonneg (by positivity))
  have square : radius (ζ' E a) ^ 2 ≤ radius (ζ E a) ^ 2 + δ * (2 * r + δ) := by
    have := pow_le_pow_left₀ (valNN _) (logGt_2 E hE) 2
    nlinarith [mul_le_mul_of_nonneg_left (size E hE) hδ]
  rw [matE w' h, matE w' h'] at second
  rw [matEqRange n κ, matEqRange n κ] at main
  rw [matEqRange n κ', matEqRange n κ']
  nlinarith [mul_le_mul_of_nonneg_left square (Nat.cast_nonneg (α := ℝ) k)]
end Prime
variable {R : UFTopUnif} (S : IndepH R) {ζ : ∀ p : ℕ × Nat.Primes, BotCases (p := p.2) (S.A.res p.2) R.n}
/-- 要求距离的上界。 -/
abbrev resFilterPrimes (ζ : ∀ p : ℕ × Nat.Primes, BotCases (p := p.2) (S.A.res p.2) R.n) : Prop :=
  ∀ ε > 0, ∀ᶠ p in R.filterPrimes, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → MSS → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), LocU (fun ω α => E α ω) →
    dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1
/-- 沿滤子验证所需的c存在。 -/
theorem lamBound_41 {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ × Fin R.n → ℝ≥0) : ∃ c : ℝ, ∀ᶠ p in R.filterPrimes,
    ∀ E : σ → MSS → ZMod ((p.2 : ℕ) ^ R.n), (LocU fun ω α => E α ω) → radius (S.ζ p E a) ≤ c * S.lam p.1 := by
  set g := ∑ x, ∑ y, (a x : ℝ) * cardEqT σ R.n 1 x y * a y
  refine ⟨√(g * S.κ + 1), ?_⟩
  filter_upwards [((S.hTendstoGtLam.comp R.tendstoFilterPrimes).const_mul g).eventually_le_const (lt_add_one _), S.lam3,
    IsBigAsymptotics.lamStrictBd (S := S)] with p hp hζ pos E hE
  rw [Function.comp_apply, ← mul_div_assoc, ← zetaEqMul hζ hE, ← div_pow] at hp
  exact (div_le_iff₀ pos).1 (Real.le_sqrt_of_sq_le hp)
variable {S}
/-- 由多项式不等式推出Ar5。 -/
theorem filterPrimesLam {mvPolynomialIff : ℕ → ℝ} (lim : Tendsto (fun i => mvPolynomialIff i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (opTgt : resFilterPrimes S ζ) {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n → ℝ≥0} (k : ℕ) {ε : ℝ}
    (hNeA : α ≠ γ) (ha : SubMem (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) :
    ∀ᶠ p in R.filterPrimes, Ar5 (ζ p) (mvPolynomialIff p.1) α γ a k (ε * (S.lam p.1 : ℝ) ^ 2) := by
  obtain ⟨c, size⟩ := lamBound_41 S a
  set t := ∑ q, (a q : ℝ)
  set m := Ultralimits.eNNRealLeMetric R.n 1 (fun j => a (α, j)) - Ultralimits.eNNRealLeMetric R.n 1 fun j => a (γ, j)
  have analyticAtEqEval : 0 < ε / 3 := by positivity
  have cont : Tendsto (fun x : ℝ => 2 * k * (x * t * (2 * c + x * t))) (𝓝[>] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun x : ℝ => 2 * k * (x * t * (2 * c + x * t))).tendsto' 0 _ (by simp)).mono_left
      nhdsWithin_le_nhds
  obtain ⟨x, small, hx⟩ := ((cont.eventually_le_const analyticAtEqEval).and self_mem_nhdsWithin).exists
  have logA := ((S.hTendstoGtLam.sub lim).const_mul m).comp R.tendstoFilterPrimes
  rw [sub_self, mul_zero] at logA
  filter_upwards [S.rangeAux_3 α γ a k _ hNeA ha analyticAtEqEval, opTgt x hx, size, logA.eventually_le_const analyticAtEqEval, IsBigAsymptotics.lamStrictBd (S := S)]
    with p toLexE opTgt size logA pos E N β χ s hE hN hβ hs
  refine le_trans (sub_le_sub_left ?_ _) (addGt_67 hNeA (fun E => opTgt E a) size toLexE E N β χ s hE hN hβ hs)
  rw [Function.comp_apply, ← sub_div, ← mul_div_assoc, div_le_iff₀ (by positivity)] at logA
  nlinarith [mul_le_mul_of_nonneg_right small (sq_nonneg (S.lam p.1 : ℝ))]
/-- 沿滤子验证距离恒等式。 -/
theorem distEqFilterPrimes_2 (opTgt : resFilterPrimes S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → MSS → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.filterPrimes, LocU fun ω α => E p α ω) (j : Fin R.n) :
    (fun p => dist (ζ p (E p) (Pi.single ((), j) 1)) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.filterPrimes]
      fun p => (S.lam p.1 : ℝ) := by
  refine .of_bound fun ε hε => ?_
  filter_upwards [opTgt ε hε, hE] with p opTgt hE
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast]
  refine (opTgt (E p) _ hE).trans_eq ?_
  rw [← NNReal.coe_sum, Finset.sum_pi_single']
  simp
/-- 由trans_isLittleO推出距离恒等式。 -/
theorem distEqFilterPrimes (opTgt : resFilterPrimes S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → MSS → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.filterPrimes, LocU fun ω α => E p α ω) {j : Fin R.n} {w : ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F}
    (red : (fun p => dist (w p) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ)) :
    (fun p => dist (w p) (ζ p (E p) (Pi.single ((), j) 1))) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ) :=
  IsBigO.trans_isLittleO (.of_bound' (.of_forall fun _ => (Real.norm_of_nonneg dist_nonneg).trans_le
    ((dist_triangle_right _ _ _).trans (le_abs_self _)))) (red.add (distEqFilterPrimes_2 opTgt hE j))
end APF.PPM.SideWindows
end
end

/- P.M85888 -/
/- 用素分解及无穷位估计理想的对数范数。 -/
section
noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularCard
open APF.PPM.RadicalEqProdPrimeFactorsRadical (ex)
/-- 取对数定义normFinrank。 -/
def normFinrank {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ :=
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)|
/-- 以求和定义该量。 -/
def uniqueFactorizationMonoidAux {F : Type} [Field F] [NumberField F] (I : Ideal (𝓞 F)) : ℝ :=
  ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset, Real.log (Ideal.absNorm P : ℝ)
/-- 要求乘积的上界。 -/
def MaxDerivationCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
  localHeight (x * y) ≤ localHeight x + localHeight y ∧ localHeight (x + y) ≤ max (localHeight x) (localHeight y) + 1 ∧ localHeight (-x) = localHeight x ∧ 0 ≤ localHeight x ∧
  (y ≠ 0 → localHeight x ≤ localHeight (x * y) + ((finrank ℚ F : ℝ) - 1) * localHeight y) ∧
  (x ≠ 0 → 0 ≤ normFinrank x ∧ normFinrank x ≤ finrank ℚ F * localHeight x) ∧
      (x ≠ 0 → y ≠ 0 → normFinrank (x * y) = normFinrank x + normFinrank y) ∧
  ∀ n : ℤ, localHeight (n : 𝓞 F) = intHt n ∧ normFinrank (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)|
/-- 要求对数恒等式。 -/
def NumberFieldFinrankCond_62 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), c ≠ 0 →
  finrank ℚ F * AbcStatement.ht ((a : F) / c) + Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) =
    normFinrank c + ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w ((a : F) / c)))
/-- 要求所需的U存在。 -/
def PairwiseCoprimeCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ I :
    Ideal (𝓞 F), I ≠ ⊥ →
  ∃ U : Fin (r ^ 2 + 1) → Ideal (𝓞 F), (∏ j, U j ^ ex r j) ∣ I ∧
    (1 - 2 / (r : ℝ)) * Real.log (Ideal.absNorm I : ℝ) - uniqueFactorizationMonoidAux I ≤
      ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (U j) : ℝ)
/-- 要求和式的上界。 -/
def NumMap : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : F),
  AbcStatement.ht (y + 1) ≤ AbcStatement.ht y + Real.log 2 ∧ AbcStatement.ht (2 * y) ≤ AbcStatement.ht y + Real.log 2 ∧
  AbcStatement.ht y⁻¹ = AbcStatement.ht y ∧ AbcStatement.ht (y ^ 2) = 2 * AbcStatement.ht y ∧ AbcStatement.ht (-y) = AbcStatement.ht y
end Arithmetic.F
end
end

/- P.M01568 -/
/- 用素分解及无穷位估计理想的对数范数。 -/
section
noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularCard
namespace NormEqProdEmbeddingsHxy
variable {F : Type} [Field F] [NumberField F]
/-- 由norm_le_pi_norm推出范数的上界。 -/
theorem normLeHouse (x : F) (φ : F →+* ℂ) : ‖φ x‖ ≤ house x :=
  norm_le_pi_norm (canonicalEmbedding F x) φ
/-- 由hB推出共轭绝对值的上界。 -/
theorem heightLeFinrank_4 (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) : house x ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).2 fun φ => h φ
/-- 由AlgHom.card推出基数恒等式。 -/
theorem comapEqMul : Fintype.card (F →ₐ[ℚ] ℂ) = finrank ℚ F := AlgHom.card ℚ F ℂ
/-- 由Algebra.norm推出Algebra.norm的上界。 -/
theorem absNormBound (x : 𝓞 F) (hx : x ≠ 0) : (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h : Algebra.norm ℤ x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
  exact_mod_cast Int.one_le_abs h
/-- 改写后证明范数恒等式。 -/
theorem prodEqNorm (x : 𝓞 F) :
    ∏ σ : F →ₐ[ℚ] ℂ, ‖σ (x : F)‖ = |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← h1]
    simp
  rw [h3, Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F), norm_prod]
/-- 改写后证明乘积的上界。 -/
theorem mulLeAdd_4 (x y : 𝓞 F) : localHeight (x * y) ≤ localHeight x + localHeight y := by
  have h : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
    refine heightLeFinrank_4 _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun φ => ?_
    have : φ ((x * y : 𝓞 F) : F) = φ x * φ y := map_mul φ (x : F) y
    rw [this, norm_mul]
    exact mul_le_mul (normLeHouse _ φ) (normLeHouse _ φ) (norm_nonneg _) (norm_nonneg _)
  unfold localHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact h.trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) (by positivity))
/-- 由线性关系推出和式的上界。 -/
theorem addLeMax_9 (x y : 𝓞 F) : localHeight (x + y) ≤ max (localHeight x) (localHeight y) + 1 := by
  have h : house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
    refine heightLeFinrank_4 _ (add_nonneg (norm_nonneg _) (norm_nonneg _)) fun φ => ?_
    have : φ ((x + y : 𝓞 F) : F) = φ x + φ y := map_add φ (x : F) y
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add (normLeHouse _ φ) (normLeHouse _ φ))
  have hm : max 1 (house ((x + y : 𝓞 F) : F)) ≤
      2 * max (max 1 (house (x : F))) (max 1 (house (y : F))) := by
    have h1 := le_max_right (1:ℝ) (house (x : F))
    have h2 := le_max_right (1:ℝ) (house (y : F))
    have h0 := le_max_left (1:ℝ) (house (x : F))
    have h3 := le_max_left (max 1 (house (x : F))) (max 1 (house (y : F)))
    have h4 := le_max_right (max 1 (house (x : F))) (max 1 (house (y : F)))
    refine max_le ?_ ?_ <;> linarith
  have hpos : 0 < max (max 1 (house (x : F))) (max 1 (house (y : F))) := by positivity
  have hl2Aux : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  have hlm : Real.log (max (max 1 (house (x : F))) (max 1 (house (y : F)))) ≤
      max (localHeight x) (localHeight y) := by
    rcases le_total (max 1 (house (x : F))) (max 1 (house (y : F))) with h' | h'
    · rw [max_eq_right h']; exact le_max_right _ _
    · rw [max_eq_left h']; exact le_max_left _ _
  calc localHeight (x + y) ≤ Real.log (2 * max (max 1 (house (x : F))) (max 1 (house (y : F)))) :=
        Real.log_le_log (by positivity) hm
    _ = Real.log 2 + Real.log (max (max 1 (house (x : F))) (max 1 (house (y : F)))) :=
        Real.log_mul (by norm_num) hpos.ne'
    _ ≤ max (localHeight x) (localHeight y) + 1 := by linarith
/-- 改写后证明localHeight恒等式。 -/
theorem houseCanonicalEmbeddingEq (x : 𝓞 F) : localHeight (-x) = localHeight x := by
  have : house ((-x : 𝓞 F) : F) = house (x : F) := by
    show ‖canonicalEmbedding F (-(x : F))‖ = ‖canonicalEmbedding F (x : F)‖
    rw [map_neg, norm_neg]
  unfold localHeight
  rw [this]
/-- 借助单调性证明localHeight的上界。 -/
theorem finrankBound_47 (x y : 𝓞 F) (hy : y ≠ 0) :
    localHeight x ≤ localHeight (x * y) + ((finrank ℚ F : ℝ) - 1) * localHeight y := by
  classical
  have hMaxEqLeMaxLeft_4 : (1:ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
  have hN := prodEqNorm y
  have hN1 := absNormBound y hy
  have hxy : ((x * y : 𝓞 F) : F) = (x : F) * (y : F) := rfl
  have key : ∀ φ : F →+* ℂ, ‖φ (x : F)‖ ≤
      max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
    intro φ
    let σ : F →ₐ[ℚ] ℂ := φ.toRatAlgHom
    have hs := Finset.mul_prod_erase (Finset.univ : Finset (F →ₐ[ℚ] ℂ)) (fun τ => ‖τ (y : F)‖)
      (Finset.mem_univ σ)
    have hrestA : ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ, ‖τ (y : F)‖ ≤
        max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
      calc ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ, ‖τ (y : F)‖
          ≤ ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ, max 1 (house (y : F)) :=
            by gcongr with τ; exact (normLeHouse (y : F) τ.toRingHom).trans (le_max_right _ _)
        _ = max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ σ), Finset.card_univ,
              comapEqMul]
    have hP : 1 ≤ ∏ τ : F →ₐ[ℚ] ℂ, ‖τ (y : F)‖ := by rw [hN]; exact hN1
    have hxy' : ‖σ (x : F)‖ * ‖σ (y : F)‖ ≤ max 1 (house ((x * y : 𝓞 F) : F)) := by
      rw [← norm_mul, ← map_mul, ← hxy]
      exact (normLeHouse _ σ.toRingHom).trans (le_max_right _ _)
    calc ‖φ (x : F)‖ = ‖σ (x : F)‖ := rfl
      _ ≤ ‖σ (x : F)‖ * ∏ τ : F →ₐ[ℚ] ℂ, ‖τ (y : F)‖ := le_mul_of_one_le_right (norm_nonneg _) hP
      _ = ‖σ (x : F)‖ * ‖σ (y : F)‖ * ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ,
          ‖τ (y : F)‖ := by
          rw [mul_assoc, hs]
      _ ≤ max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) :=
          mul_le_mul hxy' hrestA (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  have hB : 0 ≤ max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
    positivity
  have hx : max 1 (house (x : F)) ≤
      max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) :=
    max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ hMaxEqLeMaxLeft_4)) (heightLeFinrank_4 _ hB key)
  have hd1Core : 1 ≤ finrank ℚ F := Module.finrank_pos
  calc localHeight x ≤ Real.log (max 1 (house ((x * y : 𝓞 F) : F)) * max 1
        (house (y : F)) ^ (finrank ℚ F - 1)) :=
        Real.log_le_log (by positivity) hx
    _ = localHeight (x * y) + ((finrank ℚ F : ℝ) - 1) * localHeight y := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_sub hd1Core,
            Nat.cast_one]
        rfl
/-- 由h1推出维数非负。 -/
theorem finrankNonneg_2 (x : 𝓞 F) (hx : x ≠ 0) : 0 ≤ normFinrank x ∧ normFinrank x ≤ finrank ℚ F * localHeight x := by
  have h1 := absNormBound x hx
  refine ⟨Real.log_nonneg h1, le_trans ?_ (normLeFinrank x)⟩
  unfold normFinrank intHt
  exact Real.log_le_log (lt_of_lt_of_le one_pos h1) (le_max_right _ _)
/-- 改写后证明秩恒等式。 -/
theorem mulEqAdd_61 (x y : 𝓞 F) (hx : x ≠ 0) (hy : y ≠ 0) : normFinrank (x * y) =
    normFinrank x + normFinrank y := by
  have h1 := absNormBound x hx
  have h2 := absNormBound y hy
  unfold normFinrank
  rw [map_mul, Int.cast_mul, abs_mul,
    Real.log_mul (ne_of_gt (lt_of_lt_of_le one_pos h1)) (ne_of_gt (lt_of_lt_of_le one_pos h2))]
/-- 改写后证明localHeight恒等式。 -/
theorem arithEqLog (n : ℤ) : localHeight (n : 𝓞 F) = intHt n := by
  have hφ : ∀ φ : F →+* ℂ, φ (((n : 𝓞 F)) : F) = (n : ℂ) := fun φ => by simp
  have hle' : house (((n : 𝓞 F)) : F) ≤ |(n : ℝ)| :=
    heightLeFinrank_4 _ (abs_nonneg _) fun φ => by rw [hφ, Complex.norm_intCast]
  have hNeA : Nonempty (F →ₐ[ℚ] ℂ) := by
    rw [← Fintype.card_pos_iff, comapEqMul]
    exact Module.finrank_pos
  obtain ⟨σ⟩ := hNeA
  have hgeAux : |(n : ℝ)| ≤ house (((n : 𝓞 F)) : F) := by
    have := normLeHouse (((n : 𝓞 F)) : F) σ.toRingHom
    rwa [hφ, Complex.norm_intCast] at this
  unfold localHeight intHt
  rw [le_antisymm hle' hgeAux]
/-- 改写后证明秩恒等式。 -/
theorem finrankEq_54 (n : ℤ) : normFinrank (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)| := by
  unfold normFinrank
  rw [← eq_intCast (algebraMap ℤ (𝓞 F)) n, Algebra.norm_algebraMap, RingOfIntegers.rank,
    Int.cast_pow, abs_pow, Real.log_pow]
end NormEqProdEmbeddingsHxy
/-- 由mulLeAdd_4推出MaxDerivationCond。 -/
theorem finrankBoundFinrankNonneg : MaxDerivationCond := by
  intro F _ _ x y
  exact ⟨NormEqProdEmbeddingsHxy.mulLeAdd_4 x y, NormEqProdEmbeddingsHxy.addLeMax_9 x y, NormEqProdEmbeddingsHxy.houseCanonicalEmbeddingEq x,
      valueNonneg_7 x,
    fun hy => NormEqProdEmbeddingsHxy.finrankBound_47 x y hy, fun hx => NormEqProdEmbeddingsHxy.finrankNonneg_2 x hx,
    fun hx hy => NormEqProdEmbeddingsHxy.mulEqAdd_61 x y hx hy,
    fun n => ⟨NormEqProdEmbeddingsHxy.arithEqLog n, NormEqProdEmbeddingsHxy.finrankEq_54 n⟩⟩
end Arithmetic.F
end
end

/- P.M79669 -/
/- 用素分解及无穷位估计理想的对数范数。 -/
section
noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularCard
open APF.PPM.RadicalEqProdPrimeFactorsRadical (ex)
section DvdNotDvdNotUnit
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明秩恒等式。 -/
theorem normFinrankEqLog (x : 𝓞 F) : normFinrank x = Real.log (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
  unfold normFinrank
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
/-- 改写后证明乘积恒等式。 -/
theorem idealEq_60 {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) :
    Ideal.absNorm (Ideal.span {∏ j, u j ^ k j}) = ∏ j, Ideal.absNorm (Ideal.span {u j}) ^ k j := by
  rw [← Ideal.prod_span_singleton, map_prod]
  simp only [← Ideal.span_singleton_pow, map_pow]
/-- 改写后证明乘积恒等式。 -/
theorem normFinrankEq {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) (hu : ∀ j, u j ≠ 0) :
    normFinrank (∏ j, u j ^ k j) = ∑ j, (k j : ℝ) * normFinrank (u j) := by
  have hn : ∀ j, (Ideal.absNorm (Ideal.span {u j}) : ℝ) ≠ 0 := fun j => by
    rw [Nat.cast_ne_zero, ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hu j
  rw [normFinrankEqLog, idealEq_60]
  push_cast
  rw [Real.log_prod (fun j _ => pow_ne_zero _ (hn j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.log_pow, normFinrankEqLog]
/-- 用归纳法证明和式恒等式。 -/
theorem rangeEqAdd_9 (n : ℕ) : (∑ i ∈ Finset.range n, (i + 1)) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
/-- 由多项式不等式推出和式的上界。 -/
theorem sumLePow_8 {r : ℕ} (hr : 2 ≤ r) : ∑ j, ex r j ≤ r ^ 4 := by
  rw [Fin.sum_univ_succ]
  have h0 : ex r 0 = r := by simp [ex]
  have h1 : ∀ i : Fin (r ^ 2), ex r i.succ = (i : ℕ) + 1 := fun i => by
    simp [ex, Fin.succ_ne_zero]
  simp only [h0, h1]
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) (r ^ 2)]
  have h2 := rangeEqAdd_9 (r ^ 2)
  have h3 : 4 ≤ r ^ 2 := by nlinarith
  have h4 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
  have h5 : 4 * r ^ 2 ≤ r ^ 4 := by rw [h4]; exact Nat.mul_le_mul_right _ h3
  have h6Aux : 2 * r ≤ r ^ 2 := by nlinarith
  nlinarith
/-- 改写后证明localHeight非正。 -/
theorem valueNonpos_20 (hL : MaxDerivationCond) : localHeight (1 : 𝓞 F) ≤ 0 := by
  have h := ((hL F 0 0).2.2.2.2.2.2.2 1).1
  rw [Int.cast_one] at h
  rw [h]; simp [intHt]
/-- 用归纳法证明幂的上界。 -/
theorem powLeMul_21 (hL : MaxDerivationCond) (x : 𝓞 F) (k : ℕ) : localHeight (x ^ k) ≤ k * localHeight x := by
  induction k with
  | zero => simpa using valueNonpos_20 hL
  | succ k ih => rw [pow_succ]; push_cast; linarith [(hL F (x ^ k) x).1]
/-- 用归纳法证明乘积的上界。 -/
theorem prodLeSum_4 (hL : MaxDerivationCond) {ι : Type} (s : Finset ι) (u : ι → 𝓞 F) (k : ι → ℕ) :
    localHeight (∏ j ∈ s, u j ^ k j) ≤ ∑ j ∈ s, (k j : ℝ) * localHeight (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using valueNonpos_20 hL
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [(hL F (u a ^ k a) (∏ j ∈ s, u j ^ k j)).1, powLeMul_21 hL (u a) (k a)]
end DvdNotDvdNotUnit
end Arithmetic.F
end
end

/- P.M91635 -/
/- 用素分解及无穷位估计理想的对数范数。 -/
section
noncomputable section
namespace Arithmetic.F
open NumberField Module
section aux
variable {K : Type} [Field K] [NumberField K]
/-- 改写后证明该量非负。 -/
private lemma valueNonneg_222 (w : FinitePlace K) (x : K) : 0 ≤ w x := by
  rw [← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply]; exact norm_nonneg _
/-- 改写后证明至多为一。 -/
private lemma oneBound_180 (w : FinitePlace K) (r : 𝓞 K) : w (r : K) ≤ 1 := by
  rw [← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply]
  exact FinitePlace.norm_le_one K w.maximalIdeal r
/-- 用归纳法证明幂的上界。 -/
private lemma maxBound_41 (w : FinitePlace K) (a c : 𝓞 K) :
    ∀ (n : ℕ) (y : 𝓞 K), y ∈ (Ideal.span {a, c}) ^ n → w (y : K) ≤ max (w a) (w c) ^ n := by
  intro n
  induction n with
  | zero => intro y _; simpa using oneBound_180 w y
  | succ n ih =>
    intro y hy
    rw [pow_succ] at hy
    refine Submodule.mul_induction_on (C := fun (y : 𝓞 K) => w (y : K) ≤ max (w a) (w c) ^ (n + 1))
        hy ?_ ?_
    · intro x hx z hz
      obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.mp hz
      have h1 := ih x hx
      have h2 : w ((r • a + s • c : 𝓞 K) : K) ≤ max (w a) (w c) := by
        have e : ((r • a + s • c : 𝓞 K) : K) = (r : K) * a + (s : K) * c := by
          simp [smul_eq_mul]
        rw [e]
        refine (FinitePlace.add_le w _ _).trans (max_le_max ?_ ?_)
        · rw [map_mul]; exact mul_le_of_le_one_left (valueNonneg_222 w _) (oneBound_180 w r)
        · rw [map_mul]; exact mul_le_of_le_one_left (valueNonneg_222 w _) (oneBound_180 w s)
      have e2 : ((x * (r • a + s • c) : 𝓞 K) : K) = (x : K) * ((r • a + s • c : 𝓞 K) : K) := by
        push_cast; ring
      rw [e2, map_mul, pow_succ]
      exact mul_le_mul h1 h2 (valueNonneg_222 w _)
          (pow_nonneg (le_max_of_le_left (valueNonneg_222 w _)) _)
    · intro x z hx hz
      have e : ((x + z : 𝓞 K) : K) = (x : K) + z := by push_cast; ring
      rw [e]
      exact (FinitePlace.add_le w _ _).trans (max_le hx hz)
end aux
section aux2
variable {K : Type} [Field K] [NumberField K]
/-- 用外延性验证所需的n存在。 -/
private lemma powEqIdeal_2 (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ∃ n : ℕ, 0 < n ∧ ∃ g : 𝓞 K, I ^ n = Ideal.span {g} := by
  have hI' : I ∈ nonZeroDivisors (Ideal (𝓞 K)) := mem_nonZeroDivisors_of_ne_zero hI
  refine ⟨Fintype.card (ClassGroup (𝓞 K)), Fintype.card_pos, ?_⟩
  have h1 : ClassGroup.mk0 (⟨I, hI'⟩ ^ Fintype.card (ClassGroup (𝓞 K))) = 1 := by
    rw [map_pow]; exact pow_card_eq_one
  have e : (⟨I, hI'⟩ : nonZeroDivisors (Ideal (𝓞 K))) ^ Fintype.card (ClassGroup (𝓞 K)) =
      ⟨I ^ Fintype.card (ClassGroup (𝓞 K)), pow_mem hI' _⟩ := Subtype.ext (by simp)
  rw [e, ClassGroup.mk0_eq_one_iff] at h1
  obtain ⟨g, hg⟩ := h1
  exact ⟨g, hg⟩
/-- 改写后证明幂恒等式。 -/
private lemma maxEq_40 (w : FinitePlace K) (a c g : 𝓞 K) (n : ℕ)
    (hg : (Ideal.span {a, c}) ^ n = Ideal.span {g}) :
    max (w a) (w c) ^ n = w (g : K) := by
  apply le_antisymm
  · have key : ∀ y : 𝓞 K, y ∈ Ideal.span {a, c} → w (y : K) ^ n ≤ w (g : K) := by
      intro y hy
      have hm : y ^ n ∈ Ideal.span {g} := hg ▸ Ideal.pow_mem_pow hy n
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hm
      have e : (s : K) * g = (y : K) ^ n := by exact_mod_cast congrArg (fun t : 𝓞 K => (t : K)) hs
      rw [← map_pow, ← e, map_mul]
      exact mul_le_of_le_one_left (valueNonneg_222 w _) (oneBound_180 w s)
    rcases le_total (w a) (w c) with h | h
    · rw [max_eq_right h]; exact key c (Ideal.subset_span (by simp))
    · rw [max_eq_left h]; exact key a (Ideal.subset_span (by simp))
  · exact maxBound_41 w a c n g (hg ▸ Ideal.mem_span_singleton_self g)
end aux2
section aux3
variable {K : Type} [Field K] [NumberField K]
/-- 清分母后证明乘积恒等式。 -/
private lemma finitePlaceEq_2 (a c : 𝓞 K) (hc : c ≠ 0) :
    (∏ᶠ w : FinitePlace K, max (w ((a : K) / c)) 1) * (Ideal.absNorm (Ideal.span {a, c}) : ℝ) =
      |((Algebra.norm ℤ c : ℤ) : ℝ)| := by
  set I : Ideal (𝓞 K) := Ideal.span {a, c} with hIdef
  have hCEq_3 : c ∈ I := Ideal.subset_span (by simp)
  have hI : I ≠ ⊥ := by
    intro h; rw [h, Ideal.mem_bot] at hCEq_3; exact hc hCEq_3
  obtain ⟨n, hn, g, hg⟩ := powEqIdeal_2 I hI
  have hg0 : g ≠ 0 := by
    intro h0
    have hm : c ^ n ∈ Ideal.span {g} := hg ▸ Ideal.pow_mem_pow hCEq_3 n
    rw [h0, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] at hm
    exact hc (pow_eq_zero_iff hn.ne' |>.mp hm)
  have hcKCore : (c : K) ≠ 0 := by exact_mod_cast hc
  have hToNatEq : (g : K) ≠ 0 := by exact_mod_cast hg0
  have hy : (g : K) / (c : K) ^ n ≠ 0 := div_ne_zero hToNatEq (pow_ne_zero _ hcKCore)
  have hw : ∀ w : FinitePlace K, max (w ((a : K) / c)) 1 ^ n = w ((g : K) / (c : K) ^ n) := by
    intro w
    have hwc : 0 < w (c : K) := lt_of_le_of_ne (valueNonneg_222 w _) (fun h => by
      have h1 : w ((c : K) * (c : K)⁻¹) = 1 := by rw [mul_inv_cancel₀ hcKCore, map_one]
      rw [map_mul, ← h, zero_mul] at h1; exact zero_ne_one h1)
    have e1 : max (w ((a : K) / c)) 1 = max (w a) (w c) / w c := by
      rw [map_div₀, ← max_div_div_right hwc.le, div_self hwc.ne']
    rw [e1, div_pow, maxEq_40 w a c g n hg, map_div₀, map_pow]
  have hfin : Function.HasFiniteMulSupport (fun w : FinitePlace K => max (w ((a : K) / c)) 1) := by
    have hs := FinitePlace.hasFiniteMulSupport hy
    refine Set.Finite.subset hs ?_
    intro w hw1
    simp only [Function.mem_mulSupport] at hw1 ⊢
    rw [← hw w]
    have h1 : 1 < max (w ((a : K) / c)) 1 := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hw1)
    exact (one_lt_pow₀ h1 hn.ne').ne'
  have hP : (∏ᶠ w : FinitePlace K, max (w ((a : K) / c)) 1) ^ n =
      ((|(Algebra.norm ℚ ((g : K) / (c : K) ^ n))|⁻¹ : ℚ) : ℝ) := by
    rw [finprod_pow hfin, ← FinitePlace.prod_eq_inv_abs_norm hy]
    exact finprod_congr hw
  have hN : ((Ideal.absNorm I : ℕ) : ℝ) ^ n = |((Algebra.norm ℤ g : ℤ) : ℝ)| := by
    rw [← Nat.cast_pow, ← map_pow, hg, Ideal.absNorm_span_singleton]
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hNBound_5 : ((Algebra.norm ℤ c : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (Algebra.norm_ne_zero_iff.mpr hc)
  have hUnivGtGood_2 : ((Algebra.norm ℤ g : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast (Algebra.norm_ne_zero_iff.mpr hg0)
  have hgq : Algebra.norm ℚ (g : K) = ((Algebra.norm ℤ g : ℤ) : ℚ) := (Algebra.coe_norm_int g).symm
  have hcqCore : Algebra.norm ℚ (c : K) = ((Algebra.norm ℤ c : ℤ) : ℚ) := (Algebra.coe_norm_int c).symm
  have hNormNeNormNeZeroIff_3 : ((Algebra.norm ℤ c : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast (Algebra.norm_ne_zero_iff.mpr hc)
  have hq : Algebra.norm ℚ ((g : K) / (c : K) ^ n) =
      ((Algebra.norm ℤ g : ℤ) : ℚ) / ((Algebra.norm ℤ c : ℤ) : ℚ) ^ n := by
    rw [eq_div_iff (pow_ne_zero _ hNormNeNormNeZeroIff_3), ← hgq, ← hcqCore, ← map_pow (Algebra.norm ℚ) (c : K) n,
        ← map_mul,
      div_mul_cancel₀ _ (pow_ne_zero _ hcKCore)]
  rw [hq] at hP
  push_cast at hP
  have hSumMemRange : 0 ≤ ∏ᶠ w : FinitePlace K, max (w ((a : K) / c)) 1 :=
    finprod_nonneg (fun w => le_trans zero_le_one (le_max_right _ _))
  refine (pow_left_inj₀ (mul_nonneg hSumMemRange (Nat.cast_nonneg _)) (abs_nonneg _) hn.ne').mp ?_
  rw [mul_pow, hP, hN, abs_div, abs_pow]
  field_simp
end aux3
/-- 清分母后证明该结论。 -/
theorem finrankCastPos_2 : NumberFieldFinrankCond_62 := by
  intro F _ _ a c hc
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have h1 : (finrank ℚ F : ℝ) * AbcStatement.ht ((a : F) / c) = Height.logHeight₁ ((a : F) / c) := by
    unfold AbcStatement.ht; field_simp
  have h2 : Height.logHeight₁ ((a : F) / c) = Real.log (Height.mulHeight₁ ((a : F) / c)) := rfl
  rw [h1, h2, NumberField.mulHeight₁_eq]
  have hinf : 0 < ∏ v : InfinitePlace F, max (v ((a : F) / c)) 1 ^ v.mult :=
    Finset.prod_pos (fun v _ => pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _)
  have hLogEq_63 : Real.log (∏ v : InfinitePlace F, max (v ((a : F) / c)) 1 ^ v.mult) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w ((a : F) / c))) := by
    rw [Real.log_prod (fun v _ => (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _).ne')]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Real.log_pow, max_comm]
  have hCEq_3 : c ∈ Ideal.span {a, c} := Ideal.subset_span (by simp)
  have hI : Ideal.span {a, c} ≠ ⊥ := by
    intro h; rw [h, Ideal.mem_bot] at hCEq_3; exact hc hCEq_3
  have hIdealEqPosOfNeZero_2 : (0 : ℝ) < Ideal.absNorm (Ideal.span {a, c}) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)))
  have hNBound_5 : 0 < |((Algebra.norm ℤ c : ℤ) : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast Algebra.norm_ne_zero_iff.mpr hc)
  have hFinitePlaceEq_5 : (∏ᶠ w : FinitePlace F, max (w ((a : F) / c)) 1) =
      |((Algebra.norm ℤ c : ℤ) : ℝ)| / (Ideal.absNorm (Ideal.span {a, c}) : ℝ) := by
    rw [eq_div_iff hIdealEqPosOfNeZero_2.ne']; exact finitePlaceEq_2 a c hc
  rw [Real.log_mul hinf.ne' (by rw [hFinitePlaceEq_5]; exact (div_pos hNBound_5 hIdealEqPosOfNeZero_2).ne'), hFinitePlaceEq_5,
    Real.log_div hNBound_5.ne' hIdealEqPosOfNeZero_2.ne', hLogEq_63]
  unfold normFinrank
  ring
end Arithmetic.F
end
end

/- P.M82907 -/
/- 用素分解及无穷位估计理想的对数范数。 -/
section
noncomputable section
namespace Arithmetic.F
open NumberField UniqueFactorizationMonoid
open APF.PPM.RadicalEqProdPrimeFactorsRadical (ex idlInc pNeDeg)
namespace ProdMultisetCountCountPos
/-- 化简后证明ex恒等式。 -/
theorem idealInclusionEq_17 {r v : ℕ} (hvAux : 0 < v) (h : v ≤ r ^ 2) : ex r (idlInc r v) = v ∧
    pNeDeg r v = 1 := by
  have : (⟨v, Nat.lt_succ_of_le h⟩ : Fin (r ^ 2 + 1)) ≠ 0 := fun e => hvAux.ne' (congrArg Fin.val e)
  simp only [ex, idlInc, pNeDeg, h, ↓reduceDIte, ↓reduceIte, this, and_self]
/-- 化简后证明ex恒等式。 -/
theorem idealInclusionEq_14 {r v : ℕ} (h : r ^ 2 < v) : ex r (idlInc r v) = r ∧ pNeDeg r v = v / r := by
  simp only [ex, idlInc, pNeDeg, h.not_ge, ↓reduceDIte, ↓reduceIte, and_self]
/-- 改写后证明乘积的上界。 -/
theorem idealInclusionLeV {r v : ℕ} (hvAux : 0 < v) : ex r (idlInc r v) * pNeDeg r v ≤ v := by
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(idealInclusionEq_17 hvAux h).2, (idealInclusionEq_17 hvAux h).1, mul_one]
  · rw [(idealInclusionEq_14 h).2, (idealInclusionEq_14 h).1]
    exact Nat.mul_div_le v r
/-- 由线性关系推出乘积的上界。 -/
theorem mulLeIdealInclusion {r : ℕ} (hr : 1 ≤ r) {v : ℕ} (hvAux : 0 < v) :
    (v : ℝ) - 1 - 2 / r * v ≤ ((ex r (idlInc r v) : ℝ) - 1) * pNeDeg r v := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(idealInclusionEq_17 hvAux h).2, (idealInclusionEq_17 hvAux h).1, Nat.cast_one, mul_one]
    exact sub_le_self _ (by positivity)
  · rw [(idealInclusionEq_14 h).2, (idealInclusionEq_14 h).1]
    have h₁ : (v : ℝ) ≤ r * (v / r : ℕ) + r := by exact_mod_cast (Nat.lt_mul_div_succ v hr).le
    have h₂ : ((v / r : ℕ) : ℝ) ≤ v / r := Nat.cast_div_le
    have h₃ : (r : ℝ) ≤ v / r := by
      rw [le_div_iff₀ hr', ← sq]
      exact_mod_cast h.le
    have h₄ : 2 / (r : ℝ) * v = 2 * (v / r) := by ring
    linarith
variable {F : Type} [Field F] [NumberField F] [DecidableEq (Ideal (𝓞 F))]
/-- 以乘积定义idealAux_22。 -/
def idealAux_22 (r : ℕ) (I : Ideal (𝓞 F)) (j : Fin (r ^ 2 + 1)) : Ideal (𝓞 F) :=
  ∏ P ∈ (normalizedFactors I).toFinset with idlInc r ((normalizedFactors I).count P) = j,
    P ^ pNeDeg r ((normalizedFactors I).count P)
/-- 由2推出normalizedFactors为正。 -/
theorem normalizedFactorsPos {I P : Ideal (𝓞 F)} (hP : P ∈ (normalizedFactors I).toFinset) :
    0 < (normalizedFactors I).count P :=
  Multiset.count_pos.2 (Multiset.mem_toFinset.1 hP)
/-- 由h0推出绝对范数非零。 -/
theorem idealNeZero_2 {I P : Ideal (𝓞 F)} (hP : P ∈ (normalizedFactors I).toFinset) :
    (Ideal.absNorm P : ℝ) ≠ 0 := by
  have h0 : P ≠ ⊥ := (prime_of_normalized_factor P (Multiset.mem_toFinset.1 hP)).ne_zero
  exact Nat.cast_ne_zero.2 fun e => h0 (Ideal.absNorm_eq_zero_iff.1 e)
/-- 改写后证明对数恒等式。 -/
theorem logEq_74 (t : Finset (Ideal (𝓞 F))) (e : Ideal (𝓞 F) → ℕ)
    (ht : ∀ P ∈ t, (Ideal.absNorm P : ℝ) ≠ 0) :
    Real.log (Ideal.absNorm (∏ P ∈ t, P ^ e P) : ℝ) =
      ∑ P ∈ t, (e P : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
  rw [map_prod, Nat.cast_prod, Real.log_prod fun P hP => ?_]
  · refine Finset.sum_congr rfl fun P _ => ?_
    rw [map_pow, Nat.cast_pow, Real.log_pow]
  · rw [map_pow, Nat.cast_pow]
    exact pow_ne_zero _ (ht P hP)
/-- 改写后证明属于normalizedFactors。 -/
theorem normalizedFactorsEqI {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    ∏ P ∈ (normalizedFactors I).toFinset, P ^ (normalizedFactors I).count P = I := by
  rw [← Finset.prod_multiset_count]
  exact associated_iff_eq.1 (prod_normalizedFactors hI)
/-- 改写后证明乘积恒等式。 -/
theorem idealEqNormalizedFactors (r : ℕ) (I : Ideal (𝓞 F)) :
    ∏ j, idealAux_22 r I j ^ ex r j = ∏ P ∈ (normalizedFactors I).toFinset,
      P ^ (ex r (idlInc r ((normalizedFactors I).count P)) * pNeDeg r
          ((normalizedFactors I).count P)) := by
  rw [← Finset.prod_fiberwise (normalizedFactors I).toFinset
    (fun P => idlInc r ((normalizedFactors I).count P))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [idealAux_22, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun P hP => ?_
  rw [(Finset.mem_filter.1 hP).2, ← pow_mul, mul_comm]
/-- 改写后证明对数恒等式。 -/
theorem logEqNormalizedFactors (r : ℕ) (I : Ideal (𝓞 F)) (j : Fin (r ^ 2 + 1)) :
    Real.log (Ideal.absNorm (idealAux_22 r I j) : ℝ) =
      ∑ P ∈ (normalizedFactors I).toFinset with idlInc r ((normalizedFactors I).count P) = j,
        (pNeDeg r ((normalizedFactors I).count P) : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
  rw [idealAux_22]
  exact logEq_74 _ _ fun P hP => idealNeZero_2 (Finset.mem_filter.1 hP).1
end ProdMultisetCountCountPos
open ProdMultisetCountCountPos in
/-- 整理多项式得PairwiseCoprimeCond。 -/
theorem primeFactorsFactorization : PairwiseCoprimeCond := by
  intro F _ _ r hr I hI
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr
  refine ⟨idealAux_22 r I, ?_, ?_⟩
  · rw [idealEqNormalizedFactors]
    conv_rhs => rw [← normalizedFactorsEqI hI]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun P hP => pow_dvd_pow _ (idealInclusionLeV (normalizedFactorsPos hP))
  · have hLogEqArith : Real.log (Ideal.absNorm I : ℝ) = ∑ P ∈ (normalizedFactors I).toFinset,
        ((normalizedFactors I).count P : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
      conv_lhs => rw [← normalizedFactorsEqI hI]
      exact logEq_74 _ _ fun P hP => idealNeZero_2 hP
    have hR : ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (idealAux_22 r I j) : ℝ) =
        ∑ P ∈ (normalizedFactors I).toFinset,
            ((ex r (idlInc r ((normalizedFactors I).count P)) : ℝ) - 1) *
          ((pNeDeg r ((normalizedFactors I).count P) : ℝ) * Real.log (Ideal.absNorm P : ℝ)) := by
      simp_rw [logEqNormalizedFactors, Finset.mul_sum]
      rw [← Finset.sum_fiberwise (normalizedFactors I).toFinset
        (fun P => idlInc r ((normalizedFactors I).count P))]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun P hP => ?_
      rw [(Finset.mem_filter.1 hP).2]
    rw [hR, hLogEqArith, uniqueFactorizationMonoidAux, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun P hP => ?_
    have h1 := mulLeIdealInclusion hr1 (normalizedFactorsPos hP)
    have h2 : 0 ≤ Real.log (Ideal.absNorm P : ℝ) := Real.log_natCast_nonneg _
    have h3 := mul_le_mul_of_nonneg_right h1 h2
    calc (1 - 2 / (r : ℝ)) * (((normalizedFactors I).count P : ℝ) * Real.log
          (Ideal.absNorm P : ℝ)) -
          Real.log (Ideal.absNorm P : ℝ)
        = (((normalizedFactors I).count P : ℝ) - 1 - 2 / r * ((normalizedFactors I).count P : ℝ)) *
            Real.log (Ideal.absNorm P : ℝ) := by ring
      _ ≤ _ := h3
      _ = _ := by ring
end Arithmetic.F
end
end

/- P.M44652 -/
/- 用素分解及无穷位估计理想的对数范数。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial NumberField
/-- 以求和定义evalNe2。 -/
def evalNe2 {R σ : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ m ∈ P.support, monomial m (P.coeff m * Δ ^ (e - m.sum fun _ t => t))
end Arithmetic
end
end
end

/- P.M43051 -/
/- 用整数基作限制标量，比较数域和有理数上的数据。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
namespace HouseNormMulLe
open APF MvPolynomial NumberField
section House
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明共轭绝对值的上界。 -/
theorem houseBound_3 (x y : F) : house (x * y) ≤ house x * house y := by
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _
/-- 由house推出共轭绝对值非负。 -/
theorem houseNonneg (x : F) : 0 ≤ house x := by
  unfold house
  exact norm_nonneg _
/-- 改写后证明共轭绝对值的上界。 -/
theorem scaleRootsIffEval {α : Type} (s : Finset α) (f : α → F) : house (∑ a ∈ s, f a) ≤ ∑ a ∈ s,
    house (f a) := by
  unfold house
  rw [map_sum]
  exact norm_sum_le _ _
/-- 改写后证明共轭绝对值的上界。 -/
theorem hint (n : ℤ) : house ((n : F)) ≤ |(n : ℝ)| := by
  unfold house
  rw [map_intCast]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun i => ?_)
  simp
/-- 化简后证明共轭绝对值至多为一。 -/
theorem honeA : house (1 : F) ≤ 1 := by
  have := hint (F := F) 1
  simpa using this
/-- 用归纳法证明共轭绝对值的上界。 -/
theorem hpowA (x : F) (e : ℕ) : house (x ^ e) ≤ house x ^ e := by
  induction e with
  | zero => simpa using honeA
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (houseBound_3 _ _).trans (mul_le_mul_of_nonneg_right ih (houseNonneg _))
end House
end HouseNormMulLe
end Arithmetic
end
end
end

/- P.M37527 -/
/- 用整数基作限制标量，比较数域和有理数上的数据。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
namespace NormMulLeNormSumLe
open NumberField Polynomial
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明共轭绝对值的上界。 -/
theorem houseBound_3 (x y : F) : house (x * y) ≤ house x * house y := by
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _
/-- 由house推出共轭绝对值非负。 -/
theorem houseNonneg (x : F) : 0 ≤ house x := by
  unfold house
  exact norm_nonneg _
/-- 改写后证明共轭绝对值的上界。 -/
theorem scaleRootsIffEval {α : Type} (s : Finset α) (g : α → F) : house (∑ a ∈ s, g a) ≤ ∑ a ∈ s,
    house (g a) := by
  unfold house
  rw [map_sum]
  exact norm_sum_le _ _
/-- 改写后证明共轭绝对值的上界。 -/
theorem hint (n : ℤ) : house ((n : F)) ≤ |(n : ℝ)| := by
  unfold house
  rw [map_intCast]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun i => ?_)
  simp
/-- 化简后证明共轭绝对值至多为一。 -/
theorem honeA : house (1 : F) ≤ 1 := by
  have := hint (F := F) 1
  simpa using this
/-- 用归纳法证明共轭绝对值的上界。 -/
theorem hpowA (x : F) (e : ℕ) : house (x ^ e) ≤ house x ^ e := by
  induction e with
  | zero => simpa using honeA
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (houseBound_3 _ _).trans (mul_le_mul_of_nonneg_right ih (houseNonneg _))
end NormMulLeNormSumLe
end Arithmetic
end
end
end

/- P.M93498 -/
/- 用整数基作限制标量，比较数域和有理数上的数据。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial NumberField
/-- 以求和定义wittVectorAevalEq_2。 -/
def wittVectorAevalEq_2 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) :
    psIdl K (fun _ : ι × Fin d => n) →ₐ[K] psIdl K (fun _ : ι × Fin d => n) :=
  ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d,
    WittVector.map (C : K →+* psIdl K (fun _ : ι × Fin d => n)) (c q.2 a) * aevalId p
        (fun _ : ι × Fin d => n) K (q.1, a))
end Arithmetic
end
end
end

/- P.M34589 -/
/- 用正特征中的展开和消元传递加权条件。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial
/-- 以求和定义wittVector_15。 -/
def wittVector_15 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) :
    WittVector p S :=
  ∑ k ∈ Finset.range n, (-1) ^ k * WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) *
    (D - WittVector.teichmuller p (D.coeff 0)) ^ k
end Arithmetic.submoduleMatrix.ConstSaturation
end
end
end

/- P.M48956 -/
/- 用正特征中的展开和消元传递加权条件。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial
section Inverse
variable {p : ℕ} [Fact p.Prime]
/-- 整理多项式得属于Finset.range。 -/
theorem rangeEqPow_4 {A : Type*} [CommRing A] (t y : A) (n : ℕ) :
    (t + y) * ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (n - 1 - i) * y ^ i = t ^ n - (-y) ^ n := by
  have h := geom_sum₂_mul (-y) t n
  have e : ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (n - 1 - i) * y ^ i =
      ∑ i ∈ Finset.range n, (-y) ^ i * t ^ (n - 1 - i) :=
    Finset.sum_congr rfl fun i _ => by rw [neg_pow]; ring
  rw [e]
  linear_combination (-1 : A) * h
/-- 改写后证明乘积恒等式。 -/
theorem wittVectorEq_45 {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) :
    D * wittVector_15 n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have h := rangeEqPow_4 (WittVector.teichmuller p (D.coeff 0))
    (D - WittVector.teichmuller p (D.coeff 0)) n
  have e : WittVector.teichmuller p (D.coeff 0) + (D - WittVector.teichmuller p (D.coeff 0)) =
      D := by abel
  rw [e] at h
  exact h
/-- 用归纳法证明系数为零。 -/
theorem wittVectorEqZero_8 {S : Type} [CommRing S] [CharP S p] (n : ℕ)
    (D : WittVector p S) {j : ℕ}
    (hj : j < n) : ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n).coeff j = 0 := by
  have h1 : WVD.ToSum.Z 1 (-(D - WittVector.teichmuller p (D.coeff 0))) := by
    intro i hi
    obtain rfl : i = 0 := by omega
    show WittVector.constantCoeff (-(D - WittVector.teichmuller p (D.coeff 0))) = 0
    rw [map_neg, map_sub]
    show -(D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0) = 0
    rw [WittVector.teichmuller_coeff_zero, sub_self, neg_zero]
  have hpowA : ∀ m : ℕ, WVD.ToSum.Z m ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ m) := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih => rw [pow_succ]; exact WVD.ToSum.Z.mul ih h1
  exact hpowA n j hj
/-- 改写后证明乘积恒等式。 -/
theorem wittVectorEq_33 {S : Type} [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S) :
    WittVector.truncate n (D * wittVector_15 n D) =
      WittVector.truncate n (WittVector.teichmuller p (D.coeff 0) ^ n) := by
  have hz : WittVector.truncate n ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n) =
      WittVector.truncate n (0 : WittVector p S) :=
    DepVec.wittIffCoeff.2 fun j hj => by
      rw [WittVector.zero_coeff]; exact wittVectorEqZero_8 n D hj
  rw [wittVectorEq_45, map_sub, hz, map_zero, sub_zero]
/-- 由整数约束推出WVD.AnalyticAtH。 -/
theorem wittVector_55 {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} {m : ℕ} (n : ℕ) {D : WittVector p S}
    (hD : WVD.AnalyticAtH Φ 1 m D) : WVD.AnalyticAtH Φ ((n : ℤ) - 1) m (wittVector_15 n D) := by
  have h0 : D.coeff 0 ∈ Φ.F 1 := by simpa using hD 0 (Nat.zero_le _)
  have ht : WVD.AnalyticAtH Φ 1 m (WittVector.teichmuller p (D.coeff 0)) := WVD.AnalyticAtH.lamVec h0
  have hs : WVD.AnalyticAtH Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]; exact hD.add ht.exAlgClos
  have hneg : WVD.AnalyticAtH Φ 0 m (-1 : WittVector p S) := (WVD.AnalyticAtH.ackMem (Φ := Φ) (m := m)).exAlgClos
  refine WVD.AnalyticAtH.mprA fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  exact (((hneg.pow i).mul (ht.pow (n - 1 - i))).mul (hs.pow i)).ofeqA (by omega)
end Inverse
end Arithmetic.submoduleMatrix.ConstSaturation
end
end
end

/- P.M87443 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.PrimesMass
variable {R : UFTopUnif} {S : IndepH R} {k : ℕ} {x z : S.X} {u h w : S.TorH} {δ μ : ℕ × Nat.Primes → ℝ} {tendstoGtCoeff m : ℝ}
/-- 清分母后证明幂的上界。 -/
private theorem powLeMatrix_23 (hk : 0 < k) (hx : S.KillingSm x u) (hz : S.KillingSm z w)
    (opTgt : ∀ᶠ p in R.filterPrimes, dist (u p) (h p) ≤ δ p)
    (hδ : Tendsto (fun p => δ p / S.lam p.1) R.filterPrimes (𝓝 (k * tendstoGtCoeff)))
    (hμ : Tendsto (fun p => μ p / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes (𝓝 m))
    (norm : ∀ᶠ p in R.filterPrimes, RMA.radius (h p) ≤ k * RMA.radius (w p)) {ε : ℝ}
    (c2 : ∀ᶠ p in R.filterPrimes, k * RMA.radius (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 ≤ RMA.cPair (h p) (w p)) :
    k * radius z ^ 2 - (m + ε) - k * tendstoGtCoeff * radius z ≤ cPair x z ∧ dist ((k : ℝ≥0)⁻¹ • x) z ≤ tendstoGtCoeff + √(2 * (m + ε) / k) := by
  have powNeZero : ∀ᶠ p in R.filterPrimes, (0 : ℝ) < S.lam p.1 ∧
      k * RMA.radius (w p) ^ 2 - (μ p + ε * (S.lam p.1 : ℝ) ^ 2) - δ p * RMA.radius (w p) ≤ RMA.cPair (u p) (w p) ∧
      dist ((k : ℝ≥0)⁻¹ • u p) (w p) ≤ δ p / k + √(2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k) := by
    filter_upwards [opTgt, norm, c2, R.tendstoFilterPrimes.eventually (TransIsLtOne.lamBound_3 S)] with p opTgt norm c2 one
    exact ⟨by linarith, powLeMat10 hk norm rfl (by rwa [← sub_sub]) opTgt⟩
  constructor
  · refine le_of_tendsto_of_tendsto ((((hz.tendstoGtLam.pow 2).const_mul (k : ℝ)).sub (hμ.add_const ε)).sub
      (hδ.mul hz.tendstoGtLam)) (hx.tendstoGtLim hz) (powNeZero.mono fun p ⟨pos, prod, _⟩ => ?_)
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right prod (sq_nonneg _))
    field_simp
  · have bound := (hδ.div_const k).add (((hμ.add_const ε).const_mul 2).div_const k).sqrt
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hk.ne')] at bound
    refine le_of_tendsto_of_tendsto ((hx.smul _).tendstoGtDist hz) bound (powNeZero.mono fun p ⟨pos, _, completionE⟩ => ?_)
    refine (div_le_div_of_nonneg_right completionE pos.le).trans (le_of_eq ?_)
    have root : 2 * (μ p / (S.lam p.1 : ℝ) ^ 2 + ε) / k =
        2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k / (S.lam p.1 : ℝ) ^ 2 := by field_simp
    simp only [root]
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq pos.le, add_div, div_right_comm]
/-- 由线性关系推出幂的上界。 -/
theorem comapSmId7 (hk : 0 < k) (hx : S.KillingSm x u) (hz : S.KillingSm z w) (opTgt : ∀ᶠ p in R.filterPrimes, dist (u p) (h p) ≤ δ p)
    (hδ : Tendsto (fun p => δ p / S.lam p.1) R.filterPrimes (𝓝 (k * tendstoGtCoeff)))
    (hμ : Tendsto (fun p => μ p / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes (𝓝 m))
    (norm : ∀ᶠ p in R.filterPrimes, RMA.radius (h p) ≤ k * RMA.radius (w p))
    (c2 : ∀ ε > 0, ∀ᶠ p in R.filterPrimes,
      k * RMA.radius (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 ≤ RMA.cPair (h p) (w p)) :
    k * radius z ^ 2 - m - k * tendstoGtCoeff * radius z ≤ cPair x z ∧ dist ((k : ℝ≥0)⁻¹ • x) z ≤ tendstoGtCoeff + √(2 * m / k) := by
  have all := fun ε hε => powLeMatrix_23 hk hx hz opTgt hδ hμ norm (c2 ε hε)
  refine ⟨le_of_forall_pos_le_add fun ε hε => by linarith [(all ε hε).1], ?_⟩
  have cont : Tendsto (fun ε : ℝ => tendstoGtCoeff + √(2 * (m + ε) / k)) (𝓝 0) (𝓝 (tendstoGtCoeff + √(2 * m / k))) :=
    (by fun_prop : Continuous fun ε : ℝ => tendstoGtCoeff + √(2 * (m + ε) / k)).tendsto' 0 _ (by rw [add_zero])
  exact ge_of_tendsto (cont.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (eventually_nhdsWithin_of_forall fun ε hε => (all ε hε).2)
/-- 化简后证明Tendsto。 -/
theorem tendstoGtLam4 (S : IndepH R) (a : Fin R.n → ℝ≥0) :
    Tendsto (fun p : ℕ × Nat.Primes => eNNRealLeMetric R.n (S.mvPolynomialIff p.1) a / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes (𝓝 (eNNRealLeMetric R.n S.κ a)) := by
  simp only [eNNRealLeMetric, Finset.sum_div, mul_div_assoc]
  exact tendsto_finsetSum _ fun j _ => (S.hTendstoGtLam.comp R.tendstoFilterPrimes).const_mul _
end APF.Ultralimits.PrimesMass
end
end
