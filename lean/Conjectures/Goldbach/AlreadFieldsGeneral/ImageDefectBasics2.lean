import Conjectures.Goldbach.AlreadFieldsGeneral.DenominatorBounds
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives3
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives4
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives5
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives6
import Conjectures.Goldbach.AlreadFieldsGeneral.ImageDefectSums
import Conjectures.Goldbach.AlreadFieldsGeneral.LiftsAndGenerators
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations
import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldGaussianGeometry3
import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldGaussianGeometry4
import Conjectures.Goldbach.AlreadFieldsGeneral.PrimeResidueTransfer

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

/- P.M06278 -/
/- 处理正特征下消元的系数界。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.V.AlgOfSizeQuotOfSizeCond Arithmetic.V.EffectiveForm.MatFld
open Arithmetic.V.AlgOfSizeQuotOfSizeCond.MemMulMemMulInductionOn
open Arithmetic.submoduleMatrix.ConstSaturation in
/-- 由denNum推出该结论。 -/
private theorem denNumHjDep : BallEtaleSizedIteratesData :=
  denNum (primeCharP_10 arithSubmMatrix_11 castPosOut_2 systemAux hjDep
    denNum_5 arithSubmMatrix_12 denNum_6 denNum_3 denNum_4 denNum_7)
    primeCharP_9 primeCharP_8 primeCharP_2 clear
/-- 用归纳法证明SubmDenCond。 -/
private theorem denNum_12 (hGGIndepHspanHsize : BallEtaleSizedIteratesData) {n : ℕ} (N : ℕ) (hn : 0 < n) (k κ a b : ℕ)
    (hb : b = a * (N + κ + 2 * k + 1) + 1) (p : ℕ) [Fact p.Prime] (K α β σ : Type) [Field K]
    [CharP K p] [Finite α] [Finite β] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K))
    (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ) (hden : den.totalDegree ≤ N)
    (hnum : ∀ l, (num l).totalDegree ≤ N) (hEq34 : aevalEqInl p K n (β := β) den ≠ 0)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (hfam : MvPDen p K n den num e u τ γ κ k) :
    SubmDenCond p K n den num e u τ (a * γ + t₀ * (((n * N + N + 1) * 1 : ℕ) : ℝ)) a a κ
      (n * (b - 1) + n + a) (b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have hb1 : 1 ≤ b := by omega
  have hab : ∀ x : ℕ, x ≤ N + κ + 2 * k + 1 → a * x ≤ b := fun x hx =>
    hb ▸ (Nat.mul_le_mul_left a hx).trans (Nat.le_succ _)
  classical
  obtain ⟨m, P, R, A, h, hPR, listHeightLog, hhom, hY⟩ := hfam
  obtain ⟨hPull_12, -, -, hdiscAux_3, -⟩ := hGGIndepHspanHsize p K n
  obtain ⟨T, hCoefficientNormDen_2, coefficientNormAux, hNatDegreeEq_2, hCoefficientNormDen⟩ := hPull_12 α β den num N 1 hn one_pos hden hnum hEq34
  set k' : ℕ := b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1 with hk'
  set D := aevalEqInl p K n (β := β) den with denAux_12
  set H : MatCoeffCarrier K n (α ⊕ β) := grpOver p _ K (rename (fun s => Sum.inl (e s)) h) with hP3
  set sm41 : MatCoeffCarrier K n (α ⊕ β) := aevalEqInl_2 p K n (β := β) u with hxb
  have ht₀ : 0 ≤ t₀ := (hτ (.inl u)).1.trans (hτ (.inl u)).2
  have honeA : ∀ l : α ⊕ β, 0 ≤ (1 : α ⊕ β → ℝ) l ∧ (1 : α ⊕ β → ℝ) l ≤ 1 :=
      fun _ => ⟨zero_le_one, le_rfl⟩
  have hD : D ∈ smDep p (fun _ : α ⊕ β => n) K 1 N := denSubmDep hn hden
  have hH : H ∈ smDep p (fun _ : α ⊕ β => n) K 1 κ := by
    have h1 := grpDep (p := p) (K := K) (dep := fun _ : α ⊕ β => n) (fun _ => hn)
        (hhom.rename_isHomogeneous
      (f := fun s => (Sum.inl (e s) : α ⊕ β)))
    exact depIffSupp.2 fun c hc => le_of_eq (depIffSupp2.1 h1 c hc)
  have hSubmEqInl : sm41 ∈ smDep p (fun _ : α ⊕ β => n) K 1 1 := submDepMembership_3 hn (Sum.inl u : α ⊕ β)
  have hXMemSubmDep : ∀ x : MatCoeffCarrier K n α, x ∈ smDep p _ K 1 (a * k) →
      pull p K n Sum.inl x ∈ smDep p (fun _ : α ⊕ β => n) K 1 (a * k) :=
    fun x hx => (hdiscAux_3 Sum.inl Sum.inl_injective).1 1 _ x hx
  have ncardAux_5 : ∀ x : MatCoeffCarrier K n (α ⊕ β), x ∈ smDep p _ K 1 (a * k) → T x ∈ smDep p _ K 1 k' := fun x hx =>
    qMemDep (hNatDegreeEq_2 1 1 _ x zero_le_one honeA hx) (by
      have h1 : a * k + (n * N + N + 1) * 1 ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2 ⊢
      linarith)
  let 𝒳 : Submodule K (MatCoeffCarrier K n (α ⊕ β)) :=
      Submodule.span K (Set.range fun f : Fin a → Fin m => T (∏ j, P (f j)))
  have hgen : ∀ f : Fin a → Fin m, T (∏ j, P (f j)) ∈ 𝒳 := fun f => Submodule.subset_span ⟨f, rfl⟩
  have hRelEq_5 : ∀ c : ℕ, maxIdealId p K n ((1 : ℕ) : ℝ) c (rel p K n den num) =
      sm15 p K n c (rel p K n den num) :=
    fun c => by simp only [maxIdealId, sm15, Nat.cast_one]
  refine ⟨𝒳, ?_, ?_, ?_, h, listHeightLog, hhom, ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact ncardAux_5 _ (prodMemSubmDep _ fun j => (hPR (f j)).2.1)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact hNatDegreeEq_2 τ t₀ _ _ ht₀ hτ (prodMemSubmDep _ fun j => (hPR (f j)).1)
  · have gen : ∀ f : Fin a → Fin m, ∃ B ∈ smDep p (fun _ : α ⊕ β => n) K 1 k',
        D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - sm41 ^ a * B) ∈
          sm15 p K n k' (rel p K n den num) * smDep p _ K 1 k' := by
      intro f
      refine ⟨T (∏ j, R (f j)), ncardAux_5 _ (prodMemSubmDep _ fun j => (hPR (f j)).2.2.1), ?_⟩
      have hvan := evalCondDen_2 (den := den) (num := num) (fun j => P (f j))
          (fun j => R (f j)) sm41
        fun j => (hPR (f j)).2.2.2.2
      have hdegAux : ∏ j, P (f j) - sm41 ^ a * ∏ j, R (f j) ∈ smDep p (fun _ : α ⊕ β => n) K 1 b := by
        refine sub_mem (qMemDep (prodMemSubmDep _ fun j => (hPR (f j)).2.1) ?_)
          (qMemDep (mulDep (powDep hSubmEqInl a)
              (prodMemSubmDep _ fun j => (hPR (f j)).2.2.1)) ?_)
        · exact_mod_cast hab k (by omega)
        · have := hab (1 + k) (by omega)
          have h' : ((a * (1 + k) : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast this
          push_cast at h' ⊢
          linarith [h']
      have hT := hCoefficientNormDen b _ hb1 hdegAux hvan
      rw [hRelEq_5] at hT
      have sumCond_5 : T (∏ j, P (f j) - sm41 ^ a * ∏ j, R (f j)) =
          T (∏ j, P (f j)) - sm41 ^ a * T (∏ j, R (f j)) := by
        rw [map_sub, hxb, pullInl, ← map_pow, hCoefficientNormDen_2]
      rw [sumCond_5] at hT
      have hmul := mulMemDep_2 hT (powDep hD (n + a))
      have heq : D ^ (n * (b - 1)) * (T (∏ j, P (f j)) - sm41 ^ a * T (∏ j, R (f j))) * D ^ (n + a) =
          D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - sm41 ^ a * T (∏ j, R (f j))) := by ring
      rw [heq] at hmul
      refine submBound_11 _ (by rw [hk']; omega) ?_ hmul
      have h1 : b + n * N * b + (a + n) * N ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2 ⊢
      linarith
    intro Q hQ
    induction hQ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      exact gen f
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨B₁, hB₁, h₁⟩ := hx
      obtain ⟨B₂, hB₂, h₂⟩ := hy
      refine ⟨B₁ + B₂, add_mem hB₁ hB₂, ?_⟩
      have e : D ^ (n * (b - 1) + n + a) * (x + y - sm41 ^ a * (B₁ + B₂)) =
          D ^ (n * (b - 1) + n + a) * (x - sm41 ^ a * B₁) + D ^ (n * (b - 1) + n + a) *
              (y - sm41 ^ a * B₂) := by ring
      rw [e]
      exact add_mem h₁ h₂
    | smul c x _ hx =>
      obtain ⟨B, hB, h₁⟩ := hx
      refine ⟨c • B, Submodule.smul_mem _ c hB, ?_⟩
      have e : D ^ (n * (b - 1) + n + a) * (c • x - sm41 ^ a * (c • B)) =
          c • (D ^ (n * (b - 1) + n + a) * (x - sm41 ^ a * B)) := by
        simp only [Algebra.smul_def]
        ring
      rw [e]
      exact Submodule.smul_mem _ c h₁
  · set Y : MatCoeffCarrier K n (α ⊕ β) := ∑ i, pull p K n Sum.inl (A i) * P i with hAlgebraMapEqAeval
    have hLamEq : Y ^ a = ∑ f : Fin a → Fin m, pull p K n Sum.inl (∏ j, A (f j)) * ∏ j, P (f j) := by
      rw [hAlgebraMapEqAeval, ← Fin.prod_const, Finset.prod_univ_sum (fun _ => Finset.univ)
        (fun _ i => pull p K n Sum.inl (A i) * P i), Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib, map_prod]
    have hvan : EvalCond p K n den num ((D * H) ^ a - Y ^ a) := evalCondDen_3 a hY
    have hSgEqSm : Y ∈ smDep p (fun _ : α ⊕ β => n) K 1 (k + k) :=
      Submodule.sum_mem _ fun i _ => mulDep
          ((hdiscAux_3 Sum.inl Sum.inl_injective).1 1 _ _ (hPR i).2.2.2.1) (hPR i).2.1
    have hdegAux : (D * H) ^ a - Y ^ a ∈ smDep p (fun _ : α ⊕ β => n) K 1 b := by
      refine sub_mem (qMemDep (powDep (mulDep hD hH) a) ?_)
          (qMemDep (powDep hSgEqSm a) ?_)
      · exact_mod_cast hab (N + κ) (by omega)
      · exact_mod_cast hab (k + k) (by omega)
    have hT := hCoefficientNormDen b _ hb1 hdegAux hvan
    rw [hRelEq_5] at hT
    have realAux_52 : (D * H) ^ a = pull p K n Sum.inl
        (((mvPolyWittVector p K (aevalId p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1) * grpOver p _ K
            (rename e h)) ^ a) := by
      rw [map_pow, map_mul, (hdiscAux_3 Sum.inl Sum.inl_injective).2.2.2.1, rename_rename,
          ← denPull]
      rfl
    have hPowEq_47 : T ((D * H) ^ a) = (D * H) ^ a * D ^ (n * 1) := by
      conv_lhs => rw [← mul_one ((D * H) ^ a), realAux_52, hCoefficientNormDen_2, coefficientNormAux, ← realAux_52]
    have hTY : T (Y ^ a) = ∑ f : Fin a → Fin m,
        pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j)) := by
      rw [hLamEq, map_sum]
      exact Finset.sum_congr rfl fun f _ => hCoefficientNormDen_2 _ _
    have heq : D ^ (n * (b - 1) + n + a) * H ^ a =
        D ^ (n * (b - 1)) * T ((D * H) ^ a - Y ^ a) +
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) *
              (D ^ (n * (b - 1)) * pull p K n Sum.inl (∏ j, A (f j))) := by
      rw [map_sub, hPowEq_47, hTY, mul_sub, Finset.mul_sum]
      have : ∑ f : Fin a → Fin m, D ^ (n * (b - 1)) *
          (pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j))) =
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) *
              (D ^ (n * (b - 1)) * pull p K n Sum.inl (∏ j, A (f j))) :=
        Finset.sum_congr rfl fun f _ => by ring
      rw [this]
      ring
    rw [heq]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => ?_)
    · refine (mul_le_mul' le_sup_right le_rfl :
        sm15 p K n k' (rel p K n den num) * smDep p _ K 1 k' ≤
            (𝒳 ⊔ sm15 p K n k' (rel p K n den num)) * _) ?_
      refine submBound_11 _ (by rw [hk']; omega) ?_ hT
      have h1 : b + n * N * b ≤ k' := by rw [hk']; omega
      exact_mod_cast h1
    · refine Submodule.mul_mem_mul (le_sup_left (a := 𝒳) (hgen f)) ?_
      refine qMemDep (mulDep (powDep hD _)
          (hXMemSubmDep _ (prodMemSubmDep _ fun j => (hPR (f j)).2.2.2.1))) ?_
      have h1 : n * (b - 1) * N ≤ n * N * b := by
        rw [show n * (b - 1) * N = n * N * (b - 1) by ring]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : n * (b - 1) * N + a * k ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h3
      push_cast at h2 ⊢
      linarith
/-- 由整数约束推出幂的上界。 -/
private theorem powBoundAux_404 {A : ℕ} {G G' : ℕ → ℕ} (hG : MatIsSymmCases A G G') (x : ℕ) :
    (A + x + 2) ^ 9 ≤ G' x := by
  have hcastAux : ∀ y, (A + y + 2) ^ (A + 10) ^ 2 ≤ G y := hG.1.2
  have hpos : (A + 10) ^ 2 ≠ 0 := by positivity
  have hidAux : id ≤ G := fun y =>
    (Nat.le_add_left y A).trans ((Nat.le_succ _).trans ((Nat.le_succ _).trans
      ((Nat.le_self_pow hpos _).trans (hcastAux y))))
  have h8Aux : x ≤ G^[8] x := Function.id_le_iterate_of_id_le hidAux 8 x
  have h9Aux : G x ≤ G^[9] x := by
    rw [Function.iterate_succ_apply']
    exact hG.1.1 h8Aux
  have hexpAux : 9 ≤ (A + 10) ^ 2 :=
    (by norm_num : 9 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (Nat.le_add_left 10 A) 2)
  calc (A + x + 2) ^ 9 ≤ (A + x + 2) ^ (A + 10) ^ 2 := Nat.pow_le_pow_right (by omega) hexpAux
    _ ≤ G x := hcastAux x
    _ ≤ G^[9] x := h9Aux
    _ ≤ G' x := hG.2 x
/-- 由多项式不等式推出幂的上界。 -/
private theorem powBoundAux_476 {S : ℕ} (hS : 2 ≤ S) :
    4 * S ^ 4 + 5 * S ^ 3 + 10 * S ^ 2 + 4 * S + 2 ≤ S ^ 9 := by
  have h1 : 1 ≤ S := by omega
  have h2 : S ≤ S ^ 2 := by nlinarith
  have h3 : S ^ 2 ≤ S ^ 3 := by nlinarith
  have h4 : S ^ 3 ≤ S ^ 4 := by nlinarith
  have h5 : 32 ≤ S ^ 5 := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ S ^ 5 := Nat.pow_le_pow_left hS 5
  have h9Aux : S ^ 9 = S ^ 4 * S ^ 5 := by ring
  have h4Core : 1 ≤ S ^ 4 := by nlinarith
  rw [h9Aux]
  nlinarith
/-- 由多项式不等式推出PrimeCharPCond_23。 -/
theorem HeightResidueShortCoversData.leTransPowBound : IntermediateFieldSubmMatrixData PrimeCharPCond_23 := by
  intro A G G' hG n N hn
  refine ⟨(n * N + N + 1) * 1, ?_, fun k κ a => ?_⟩
  · refine le_trans ?_ (powBoundAux_404 hG (n + N))
    have hS : 2 ≤ A + (n + N) + 2 := by omega
    have hq := powBoundAux_476 hS
    have hn' : n ≤ A + (n + N) + 2 := by omega
    have hN' : N ≤ A + (n + N) + 2 := by omega
    have hm : n * N ≤ (A + (n + N) + 2) ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul hn' hN'
    nlinarith
  refine ⟨n * (a * (N + κ + 2 * k + 1) + 1 - 1) + n + a,
    (a * (N + κ + 2 * k + 1) + 1) + n * N * (a * (N + κ + 2 * k + 1) + 1) + (a + n) * N + a * k +
      (n * N + N + 1) * 1, ?_, fun p _ K α β σ _ _ _ _ den num e u τ γ t₀ hden hnum hEq34 hτ hfam =>
      denNum_12 denNumHjDep N hn k κ a _ rfl p K α β σ den num e u τ γ t₀ hden hnum
        hEq34 hτ hfam⟩
  refine le_trans ?_ (powBoundAux_404 hG (n + N + k + κ + a))
  set S := A + (n + N + k + κ + a) + 2 with hSdef
  have hS : 2 ≤ S := by omega
  have hnS : n ≤ S := by omega
  have hNS : N ≤ S := by omega
  have hkS : k ≤ S := by omega
  have hIntermediateFieldEqTop_4 : κ ≤ S := by omega
  have haS : a ≤ S := by omega
  rw [Nat.add_sub_cancel]
  calc n * (a * (N + κ + 2 * k + 1)) + n + a +
        ((a * (N + κ + 2 * k + 1) + 1) + n * N * (a * (N + κ + 2 * k + 1) + 1) + (a + n) * N +
          a * k + (n * N + N + 1) * 1)
      ≤ S * (S * (S + S + 2 * S + 1)) + S + S +
        ((S * (S + S + 2 * S + 1) + 1) + S * S * (S * (S + S + 2 * S + 1) + 1) + (S + S) * S +
          S * S + (S * S + S + 1) * 1) := by gcongr
    _ = 4 * S ^ 4 + 5 * S ^ 3 + 10 * S ^ 2 + 4 * S + 2 := by ring
    _ ≤ S ^ 9 := powBoundAux_476 hS
end Arithmetic.V.SubIffFam
end
end
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V.EffectiveForm
/-- 分情形证明mulHeight的上界。 -/
private theorem mulHeightLeTotalWeight_3 {K : Type} [Field K] [AdmissibleAbsValues K] {ι : Type}
    (n : ι → ℤ) {M : ℝ} (hM : 1 ≤ M) (hn : ∀ i, ((n i).natAbs : ℝ) ≤ M) :
    mulHeight (fun i => (n i : K)) ≤ M ^ totalWeight K := by
  rcases eq_or_ne (fun i => (n i : K)) 0 with h | h
  · rw [h, mulHeight_zero]
    exact one_le_pow₀ hM
  have : Nonempty ι := ⟨(Function.ne_iff.mp h).choose⟩
  rw [mulHeight_eq h]
  have hExpBound_8 (v : AbsoluteValue K ℝ) : ⨆ i, v (n i : K) ≤ M := by
    refine ciSup_le fun i => ?_
    refine le_trans ?_ (hn i)
    obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg (n i)
    · rw [hk, Int.cast_natCast, Int.natAbs_natCast]
      exact v.apply_nat_le_self k
    · rw [hk, Int.cast_neg, Int.cast_natCast, map_neg_eq_map, Int.natAbs_neg,
        Int.natAbs_natCast]
      exact v.apply_nat_le_self k
  have hnon (v : AdmissibleAbsValues.nonarchAbsVal (K := K)) : ⨆ i, v.val (n i : K) ≤ 1 := by
    refine ciSup_le fun i => ?_
    exact (AdmissibleAbsValues.isNonarchimedean _ v.prop).apply_intCast_le_one
      (by simp) (by simp) (fun x => map_neg_eq_map v.val x)
  have hsumAux : (AdmissibleAbsValues.archAbsVal.map fun v : AbsoluteValue K ℝ =>
      ⨆ i, v (n i : K)).prod ≤ M ^ totalWeight K := by
    calc _ ≤ (AdmissibleAbsValues.archAbsVal.map fun _ : AbsoluteValue K ℝ => M).prod :=
          Multiset.prod_map_le_prod_map₀ _ _
            (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _) fun v _ => hExpBound_8 v
      _ = M ^ totalWeight K := by
          rw [Multiset.map_const', Multiset.prod_replicate]
          rfl
  have hAdmissibleAbsValuesEqBy : ∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal (K := K), ⨆ i, v.val (n i : K) ≤ 1 := by
    by_cases hfin : (Function.mulSupport fun v : AdmissibleAbsValues.nonarchAbsVal (K := K) =>
        ⨆ i, v.val (n i : K)).Finite
    · rw [finprod_eq_prod _ hfin]
      exact Finset.prod_le_one₀ (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v.val _)
        fun v _ => hnon v
    · rw [finprod_of_infinite_mulSupport hfin]
  have hM0Aux : 0 ≤ M ^ totalWeight K := by positivity
  calc _ ≤ M ^ totalWeight K * 1 := by
        gcongr
        · exact finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _
    _ = M ^ totalWeight K := mul_one _
/-- 化简后证明基数的上界。 -/
private theorem supportLeTotalDegree {ι : Type} {g : ℕ} {P : MvPolynomial ι ℤ} (hP : BddDegA g P) :
    P.support.card ≤ 2 ^ g := by
  refine le_trans ?_ hP.2
  simpa using Finset.card_nsmul_le_sum P.support (fun m => (P.coeff m).natAbs) 1
    fun m hm => Int.natAbs_pos.mpr (mem_support_iff.mp hm)
/-- 分情形证明系数的上界。 -/
private theorem coeffLeSupport {ι : Type} {g : ℕ} {P : MvPolynomial ι ℤ} (hP : BddDegA g P)
    (m : ι →₀ ℕ) : (P.coeff m).natAbs ≤ 2 ^ g := by
  by_cases hm : m ∈ P.support
  · exact (Finset.single_le_sum (f := fun m => (P.coeff m).natAbs) (fun _ _ => Nat.zero_le _)
      hm).trans hP.2
  · rw [notMem_support_iff.mp hm]
    simp
/-- 用外延性验证乘积恒等式。 -/
private theorem prodEqPow_2 {K : Type} [CommMonoid K] (u : K) {n g : ℕ} (h : n ≤ g) :
    ∏ k : Fin g, (if (k : ℕ) < n then u else 1) = u ^ n := by
  rw [Fin.prod_univ_eq_prod_range (fun k => if k < n then u else 1) g, ← Finset.prod_filter]
  have hs : (Finset.range g).filter (· < n) = Finset.range n := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs, Finset.prod_const, Finset.card_range]
/-- 逐点验证对数高度的上界。 -/
private theorem logHeightBound_28 {K : Type} [Field K] [AdmissibleAbsValues K] {ι : Type}
    [Fintype ι] (w : ι → K) {g : ℕ} (S : Finset (ι →₀ ℕ)) (hS : ∀ m ∈ S, ∀ l, m l ≤ g) :
    logHeight (fun m : S => ∏ l, w l ^ (m : ι →₀ ℕ) l) ≤ g * ∑ l, logHeight₁ (w l) := by
  classical
  let x : ι → Fin 2 → K := fun l => ![w l, 1]
  let y : (ι → Fin 2) → K := fun i => ∏ l, x l (i l)
  let f : S → Fin g → ι → Fin 2 := fun m k l => if (k : ℕ) < (m : ι →₀ ℕ) l then 0 else 1
  have hx : ∀ l, x l ≠ 0 := fun l => Function.ne_iff.mpr ⟨1, by simp [x]⟩
  have hy : y ≠ 0 := Function.ne_iff.mpr ⟨fun _ => 1, by simp [y, x]⟩
  have hz : (fun m : S => ∏ l, w l ^ (m : ι →₀ ℕ) l) =
      (fun I : Fin g → ι → Fin 2 => ∏ k, y (I k)) ∘ f := by
    funext m
    simp only [Function.comp_apply, y, f]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [← prodEqPow_2 (w l) (hS m m.2 l)]
    refine Finset.prod_congr rfl fun k _ => ?_
    split_ifs <;> simp [x]
  have hY : logHeight y = ∑ l, logHeight₁ (w l) := by
    rw [logHeight_fun_prod_eq (x := x) hx]
    exact Finset.sum_congr rfl fun l _ => (logHeight₁_eq_logHeight (w l)).symm
  rw [hz]
  refine (logHeight_comp_le f _).trans (le_of_eq ?_)
  rw [logHeight_fun_prod_eq (x := fun _ : Fin g => y) fun _ => hy, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hY]
/-- 逐点验证对数高度的上界。 -/
private theorem logHeightLeTotalWeight_4 {K : Type} [Field K] [AdmissibleAbsValues K] {ι : Type}
    [Fintype ι] (w : ι → K) {g : ℕ} {a b : MvPolynomial ι ℤ} (ha : BddDegA g a)
    (hb : BddDegA g b) :
    logHeight₁ (aeval w a / aeval w b) ≤
      totalWeight K * (2 * g + 1) + g * ∑ l, logHeight₁ (w l) := by
  classical
  let S := a.support ∪ b.support
  let P : Fin 2 → MvPolynomial ι ℤ := ![a, b]
  have hP : ∀ j, BddDegA g (P j) := by
    intro j
    fin_cases j
    · exact ha
    · exact hb
  have err14 : ∀ j, (P j).support ⊆ S := by
    intro j
    fin_cases j
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  let A : Fin 2 × S → K := fun q => (((P q.1).coeff (q.2 : ι →₀ ℕ) : ℤ) : K)
  let z : S → K := fun m => ∏ l, w l ^ (m : ι →₀ ℕ) l
  have hsum : ∀ j, aeval w (P j) = ∑ m : S, A (j, m) * z m := by
    intro j
    rw [show aeval w (P j) = ∑ m ∈ (P j).support, ((P j).coeff m : K) * ∏ l, w l ^ m l by
      simp [aeval_def, eval₂_eq']]
    rw [Finset.sum_subset (err14 j) fun m _ hm => by simp [notMem_support_iff.mp hm]]
    exact (Finset.sum_coe_sort S fun m => ((P j).coeff m : K) * ∏ l, w l ^ m l).symm
  have periodPair : ![aeval w a, aeval w b] = fun j => ∑ m : S, A (j, m) * z m := by
    funext j
    rw [← hsum j]
    fin_cases j <;> rfl
  have hdegAux : ∀ m ∈ S, ∀ l, m l ≤ g := by
    intro m hm l
    rcases Finset.mem_union.mp hm with hm | hm
    · exact ((Finsupp.le_degree l m).trans (le_totalDegree hm)).trans ha.1
    · exact ((Finsupp.le_degree l m).trans (le_totalDegree hm)).trans hb.1
  have hLog3 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hcard : (Nat.card S : ℝ) ≤ 2 ^ (g + 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    have := (Finset.card_union_le a.support b.support).trans
      (add_le_add (supportLeTotalDegree ha) (supportLeTotalDegree hb))
    rw [pow_succ]
    exact_mod_cast this.trans (by omega)
  have hLogBound_40 : Real.log (Nat.card S) ≤ g + 1 := by
    rcases (Nat.card S).eq_zero_or_pos with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      positivity
    · calc Real.log (Nat.card S) ≤ Real.log (2 ^ (g + 1)) :=
            Real.log_le_log (by exact_mod_cast h0) hcard
        _ = (g + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
        _ ≤ (g + 1) * 1 := by gcongr
        _ = g + 1 := mul_one _
  have hA : logHeight A ≤ totalWeight K * g := by
    have hM := mulHeightLeTotalWeight_3 (K := K) (fun q : Fin 2 × S => (P q.1).coeff (q.2 : ι →₀ ℕ))
      (M := 2 ^ g) (one_le_pow₀ (by norm_num)) fun q => by
        exact_mod_cast coeffLeSupport (hP q.1) q.2
    rw [logHeight_eq_log_mulHeight]
    calc Real.log (mulHeight A) ≤ Real.log ((2 ^ g) ^ totalWeight K) :=
          Real.log_le_log (mulHeight_pos A) hM
      _ = totalWeight K * (g * Real.log 2) := by rw [Real.log_pow, Real.log_pow]
      _ ≤ totalWeight K * (g * 1) := by gcongr
      _ = totalWeight K * g := by rw [mul_one]
  have hz := logHeightBound_28 w S hdegAux
  have hw : (0 : ℝ) ≤ totalWeight K := Nat.cast_nonneg _
  rw [logHeight₁_div_eq_logHeight, periodPair]
  refine (logHeight_linearMap_apply_le A z).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hLogBound_40 hw]
/-- 由多项式不等式推出乘积的上界。 -/
private theorem addBound_240 {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') (b : ℕ) :
    2 * b + 1 ≤ G' b := by
  have hcastAux (c : ℕ) : (c + 2) ^ 2 ≤ arithAux a c := by
    unfold arithAux
    calc (c + 2) ^ 2 ≤ (a + c + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (a + c + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by
        calc 2 ≤ 10 ^ 2 := by norm_num
          _ ≤ (a + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2)
  have hidAux : id ≤ G := fun c => by
    have : c ≤ (c + 2) ^ 2 := by nlinarith
    exact this.trans ((hcastAux c).trans (h.1.2 c))
  calc 2 * b + 1 ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ G b := (hcastAux b).trans (h.1.2 b)
    _ ≤ G^[8] (G b) := Function.id_le_iterate_of_id_le hidAux 8 (G b)
    _ = G^[9] b := (Function.iterate_succ_apply G 8 b).symm
    _ ≤ G' b := h.2 b
/-- 将元素写成两个多项式求值的商，利用分母非零归约为乘法等式。 -/
theorem HeightResidueShortCoversData.hstepAeval : IntermediateFieldSubmMatrixData NumberFieldQuotOfSizeCond := by
  intro a G G' hstepA g F ι _ _ _ w x ⟨p, q, hp, hq, hq0Aux, hx⟩
  have hXEqDivMulCancel : x = aeval w p / aeval w q :=
    eq_div_of_mul_eq hq0Aux (by rw [mul_comm, hx])
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hmainA := logHeightLeTotalWeight_4 w hp hq
  rw [totalWeight_eq_finrank, ← hXEqDivMulCancel] at hmainA
  have hK : (2 * g + 1 : ℝ) ≤ G' g := by exact_mod_cast addBound_240 hstepA g
  set H := ∑ l, logHeight₁ (w l) with hP3
  have hH : 0 ≤ H := Finset.sum_nonneg fun l _ => zero_le_logHeight₁ (w l)
  unfold ht
  rw [← Finset.sum_div, div_le_iff₀ hd]
  have he : (G' g : ℝ) * (1 + H / finrank ℚ F) * finrank ℚ F =
      G' g * finrank ℚ F + G' g * H := by
    field_simp
  rw [he]
  have hg : (g : ℝ) ≤ G' g := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hK hd.le, mul_le_mul_of_nonneg_right hg hH]
end Arithmetic.V.SubIffFam
end
end
end

/- P.M20621 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond.ExplicitInequalitiesCore
open APF Arithmetic.V Arithmetic.V.UniformlyEncardCond Polynomial NumberField
/-- 分情形证明IdealMvPolyCond_9。 -/
theorem etaleLamElim : IdealMvPolyCond_9 := by
  intro γ σ ν ζ φ 𝒜 I M E τ ℬ e B δ C r ρ hE etaleLam hτ hℬ hB F _ _ J c t ϑ a b hD hc hcJ htJ hValuePos_4 hDne hW
      hβ hzf hzi hδ
  let t' : σ ⊕ Option ν → F := Sum.elim (fun l => t (.inl l)) fun o => o.elim ϑ fun l => t (.inr l)
  have ht't : t' ∘ Sum.map id some = t := by
    funext l
    cases l <;> rfl
  have hEvalDerivationEqZero : (𝒜.W.map (evalAt c t)).eval ϑ = 0 := by
    rw [eval_map]
    exact hW
  have hW' : (derivative (𝒜.W.map (evalAt c t))).eval ϑ ≠ 0 := by
    rw [derivative_map, eval_map]
    exact etaleLam F c t ϑ hc hDne hW
  have hN : 0 < 𝒜.W.natDegree := by
    rcases Nat.eq_zero_or_pos 𝒜.W.natDegree with h | h
    · have h1 := (Polynomial.Monic.natDegree_eq_zero 𝒜.monic).1 h
      rw [evalOver, h1, eval₂_one] at hW
      exact absurd hW one_ne_zero
    · exact h
  have hτ1 := mvPolyEqOne_2 hN hE hτ F
  have hBD : evalAt c t' ℬ.D ≠ 0 := by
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
  have hη : (𝒜.W.map (evalAt c t)).eval ϑ * u = 0 := by rw [hEvalDerivationEqZero, zero_mul]
  have hAD : evalAt c t 𝒜.D ≠ 0 := hDne
  have hDerivativeEq_6 : ∀ f, evalOver c t' 0 (ℬ.β f) / evalAt c t' ℬ.D =
      evalOver c t ϑ (𝒜.β f) / evalAt c t 𝒜.D := by
    intro f
    obtain ⟨-, hWittVectorEqEval, -⟩ := hvAux f
    have h := hWittVectorEqEval (evalOver c t' 0 (ℬ.β f) / evalAt c t' ℬ.D) (mul_div_cancel₀ _ hBD)
    rw [eq_div_iff hAD, mul_comm, h, eval_map]
    rfl
  have key : ∀ f (Z : Base 𝒜.W.natDegree M ζ → F),
      (∀ w, evalAt c t' ℬ.D * Z w = evalOver c t' 0 (ℬ.z f w)) →
      ∀ w, Z w = 0 ∨ Z w = 1 ∨ Z w = -1 ∨ ∃ i, Z w = evalOver c t ϑ (𝒜.z f i) / evalAt c t 𝒜.D := by
    intro f Z hZImpl
    obtain ⟨hLatticeEqBy, -, hCons⟩ := hvAux f
    obtain ⟨h1, h2, h3, h4⟩ := hCons Z hZImpl
    simp only [hη, neg_zero] at h1 h2 h3
    have hDerivationNeNeZero : ((𝒜.β f).map (evalAt c t)).eval ϑ ≠ 0 := hLatticeEqBy.ne_zero
    have hinl : ∀ j : Fin 𝒜.W.natDegree, Z (.inl j) = if (j : ℕ) + 1 =
        𝒜.W.natDegree then -1 else 0 := by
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
  have hZImpl : ∀ f w, evalAt c t' ℬ.D * (evalOver c t' 0 (ℬ.z f w) / evalAt c t' ℬ.D) =
      evalOver c t' 0 (ℬ.z f w) :=
    fun f w => by field_simp
  have hFinrankEq : AbcStatement.ht (0 : F) ≤ C * J := by
    have h0 : AbcStatement.ht (0 : F) = 0 := by simp [AbcStatement.ht, Height.logHeight₁_zero]
    have hn : 0 ≤ AbcStatement.ht ϑ := div_nonneg (Height.zero_le_logHeight₁ ϑ) (Nat.cast_nonneg _)
    rw [h0]
    exact hn.trans hValuePos_4
  refine hB F J c t' 0 a b hD hc hcJ ?_ hFinrankEq hBD ?_ ?_ ?_ ?_ ?_
  · rintro (l | _ | l)
    exacts [htJ _, hValuePos_4, htJ _]
  · rw [evalOver, hℬ.trivial, eval₂_X]
  · intro f h0
    have h := hDerivativeEq_6 f
    rw [h0, zero_div] at h
    exact div_ne_zero (hβ f) hAD h.symm
  · intro w i
    exact oneBound_9 w (hzf w) (key (b w) _ (hZImpl (b w)) i)
  · intro v i
    exact oneBound_56 v (hzi v) (key (a v) _ (hZImpl (a v)) i)
  · rw [show (fun f => evalOver c t' 0 (ℬ.β f) / evalAt c t' ℬ.D) = _ from funext hDerivativeEq_6]
    exact hδ
end Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond.ExplicitInequalitiesCore
end
noncomputable section
namespace Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond.ExplicitInequalitiesCore
open APF APF.PPM.WCP MvPolynomial NumberField Module Arithmetic.V Arithmetic.submoduleMatrix.RationalPointAux modularCard
open Arithmetic.V.AlgOfSizeQuotOfSizeCond (specialize SubmDenCond MvPDen MvPolyHomogCond_5)
open Arithmetic.V.EffectiveForm (BddDegA)
open Arithmetic.V.EffectiveForm.MatFld.LiftCond_15 (denNum_2 boundedDegree)
open Fintype (card)
namespace EffectiveFormLiftCond_3
/-- 由hL推出den。 -/
theorem denNum_9 (hL : NumberFieldLogFinrankCond) {γ α β F : Type} [Field F] [NumberField F]
    {den : MvPolynomial (γ ⊕ α) ℤ} {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' B B' : ℕ} {ρ J : ℝ}
    {c : γ → 𝓞 F}
    {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : 𝓞 F} (h : NumberFieldDenMvPolyMonData den num k B ρ J c z τ M)
    (hk : k ≤ k')
    (hB : B' ≤ B) (hJA : 0 ≤ J) : NumberFieldDenMvPolyMonData den num k' B' ρ J c z τ M where
  logA := ((hL F).2 B').2.2 B hB |>.trans h.logA
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  denNeZero := h.denNeZero
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) hJA)⟩
end EffectiveFormLiftCond_3
end Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond.ExplicitInequalitiesCore
end
noncomputable section
namespace Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond.ExplicitInequalitiesCore
open APF APF.PPM.WCP MvPolynomial NumberField Module Arithmetic.V Arithmetic.submoduleMatrix.RationalPointAux modularCard
  Arithmetic.V.AlgOfSizeQuotOfSizeCond
open AbcStatement (ht)
open Arithmetic.V.EffectiveForm (BddDegA NumberFieldQuotOfSizeCond)
open Fintype (card)
namespace EffectiveFormLiftCond
/-- 改写后证明AevalCond_2。 -/
theorem mulGt_16 {γ F R : Type} [Fintype γ] [Field F] [NumberField F] [CommRing R]
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → F} (hc : AevalCond_2 I c) (m : 𝓞 F) (y : γ → 𝓞 F)
    (hy : ∀ g, algebraMap (𝓞 F) F (y g) = algebraMap (𝓞 F) F m * c g) (s : 𝓞 F →+* R) (u : R)
    (hu : s m * u = 1) : AevalCond_2 I fun g => u * s (y g) := by
  intro P hP
  have h0 : aeval c P = 0 := hc P hP
  set D := P.totalDegree
  have hF := MvPowerSeriesCond.evalEqSupport (Int.castRingHom F) P D le_rfl (algebraMap (𝓞 F) F m) c
  rw [← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom, h0, mul_zero] at hF
  set X : 𝓞 F := ∑ a ∈ P.support, Int.castRingHom (𝓞 F) (P.coeff a) * m ^ (D - a.degree) * ∏ i,
      y i ^ a i
    with hX
  have hClosedBallMembership : X = 0 := by
    apply IsFractionRing.injective (𝓞 F) F
    rw [hX, map_zero, hF, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, hy]
  have hR := MvPowerSeriesCond.evalEqSupport (Int.castRingHom R) P D le_rfl (s m) fun g => u * s (y g)
  have hSumMemSupport : ∑ a ∈ P.support, Int.castRingHom R (P.coeff a) * s m ^ (D - a.degree) * ∏ i,
      (s m * (u * s (y i))) ^ a i
      = s X := by
    rw [hX, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, ← mul_assoc, hu, one_mul]
  rw [hSumMemSupport, hClosedBallMembership, map_zero, ← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom] at hR
  have hunit : IsUnit (s m ^ D) := (isUnit_iff_exists_inv.mpr ⟨u, hu⟩).pow D
  exact hunit.mul_right_eq_zero.mp hR
/-- 由线性关系推出秩的上界。 -/
theorem finrankFinrankPosLe {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : normFinrank x ≤ localHeight x := by
  have h := ((Arithmetic.V.AlgOfSizeQuotOfSizeCond.finrankFinrankPos F).2 x 0).2.2.2.2.2.2.1
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold normFinrank
  rw [div_le_iff₀ hd]
  linarith
end EffectiveFormLiftCond
end Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond.ExplicitInequalitiesCore
end
end

/- P.M97828 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
noncomputable section
namespace Arithmetic.VariantsCore.BelowCond
open NumberField Module Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond
open Arithmetic.modularCard (localHeight)
open AbcStatement (ht)
namespace EffectiveFormLiftCond_2
variable {F : Type} [Field F] [NumberField F]
/-- 由多项式不等式推出cfAux_2至少为一。 -/
theorem oneBound_11 (F : Type) [Field F] [NumberField F] : 1 ≤ cfAux_2 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h1 : 0 ≤ Real.log (finrank ℚ F : ℝ) := Real.log_nonneg hd
  have h2 := Arithmetic.AllDegreesForm.valueNonneg_11 F
  unfold cfAux_2
  nlinarith
/-- 改写后证明乘积的上界。 -/
theorem mulLeAdd_2 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h := Height.logHeight₁_mul_le x y
  rw [← IsCMCondIsAlgebraicCond.NumRk10.NumberFieldInfinitePlaceCond_11.finrankEqLog, ← IsCMCondIsAlgebraicCond.NumRk10.NumberFieldInfinitePlaceCond_11.finrankEqLog,
    ← IsCMCondIsAlgebraicCond.NumRk10.NumberFieldInfinitePlaceCond_11.finrankEqLog, ← mul_add] at h
  exact le_of_mul_le_mul_left h hd
/-- 整理多项式得幂恒等式。 -/
theorem powEqMul_3 (x : F) (n : ℕ) : ht (x ^ n) = n * ht x := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have h := Height.logHeight₁_pow x n
  rw [← IsCMCondIsAlgebraicCond.NumRk10.NumberFieldInfinitePlaceCond_11.finrankEqLog, ← IsCMCondIsAlgebraicCond.NumRk10.NumberFieldInfinitePlaceCond_11.finrankEqLog] at h
  apply mul_left_cancel₀ hd
  rw [h]; ring
/-- 改写后证明商的上界。 -/
theorem logBound_11 (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv]
  exact (mulLeAdd_2 x y⁻¹).trans_eq (by rw [(IsCMCondIsAlgebraicCond.NumRk10.heightLogHeight_2 F).1 y])
/-- 验证乘积的上界。 -/
theorem mulLeAdd_3 (x y : 𝓞 F) : localHeight (x * y) ≤ localHeight x + localHeight y := ((Arithmetic.V.AlgOfSizeQuotOfSizeCond.finrankFinrankPos F).2 x y).1
/-- 用归纳法证明幂的上界。 -/
theorem powLeMul (x : 𝓞 F) (n : ℕ) : localHeight (x ^ n) ≤ n * localHeight x := by
  induction n with
  | zero =>
    have h := ((Arithmetic.V.AlgOfSizeQuotOfSizeCond.finrankFinrankPos F).2 x x).2.2.2.2.2.2.2.2.2 1
    simp only [Int.cast_one] at h
    simp [h, Arithmetic.intHt]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [mulLeAdd_3 (x ^ n) x]
/-- 用归纳法证明和式的上界。 -/
theorem sumLeLog {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, localHeight (g i) ≤ B) :
    localHeight (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := ((Arithmetic.V.AlgOfSizeQuotOfSizeCond.finrankFinrankPos F).2 0 0).2.2.2.2.2.2.2.2.2 0
    simp only [Int.cast_zero] at h0
    simp [h0, Arithmetic.intHt, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := ((Arithmetic.V.AlgOfSizeQuotOfSizeCond.finrankFinrankPos F).2 (g a) (∑ i ∈ s, g i)).2.1
    push_cast
    have h4 : max (localHeight (g a)) (localHeight (∑ i ∈ s, g i)) ≤ B + s.card :=
        max_le (by linarith [s.card.cast_nonneg (α := ℝ)]) h2
    linarith
/-- 改写后证明Function.support。 -/
theorem supportGtLog_3 {x : F} (hx : x ≠ 0) :
    (Function.support fun w : FinitePlace F => Real.log (w x)).Finite := by
  refine (FinitePlace.hasFiniteMulSupport hx).subset fun w hw => ?_
  intro h
  apply hw
  simp only at h ⊢
  rw [h, Real.log_one]
/-- 由多项式不等式推出乘积的上界。 -/
theorem mulLePow_54 {a b e g A' s c' : ℝ} (ha : 0 ≤ a) (ha' : a ≤ A') (hb : 0 ≤ b) (hb' : b ≤ s)
    (he : 0 ≤ e)
    (heAux : e ≤ s) (hg : 0 ≤ g) (hg' : g ≤ c') : a * b * e * g ≤ A' * s ^ 2 * c' := by
  have h1 : a * b ≤ A' * s := mul_le_mul ha' hb' hb (ha.trans ha')
  have h2 : a * b * e ≤ A' * s * s := mul_le_mul h1 heAux he (by nlinarith)
  have h3 : a * b * e * g ≤ A' * s * s * c' :=
    mul_le_mul h2 hg' hg (mul_nonneg (mul_nonneg (ha.trans ha') (hb.trans hb')) (hb.trans hb'))
  linarith
/-- 化简后证明该量为正。 -/
theorem valuePos_109 (w : FinitePlace F) {x : F} (hx : x ≠ 0) : 0 < w x :=
  (by positivity : 0 ≤ w x).lt_of_ne (Ne.symm (by simpa using hx))
omit [NumberField F] in
/-- 化简后证明该量为正。 -/
theorem valuePos_162 (v : InfinitePlace F) {x : F} (hx : x ≠ 0) : 0 < v x :=
  (by positivity : 0 ≤ v x).lt_of_ne (Ne.symm (by simpa using hx))
/-- 由线性关系推出对数的上界。 -/
theorem finitePlaceLeCard {φ : Type} [Fintype φ] (A : ℕ) (R : ℝ) {U Θ : F} {n β : φ → F}
    (b : FinitePlace F → φ)
    (hU : U ≠ 0) (hΘ : Θ ≠ 0) (hn : ∀ f, n f ≠ 0) (hβ : ∀ f, β f ≠ 0)
    (hdivAux : ∀ w : FinitePlace F, w (U * (n (b w) ^ A / (β (b w) * Θ))) ≤ 1)
    (hfin : ∀ f (S : Finset (FinitePlace F)), (∀ w ∈ S, b w = f) → ∑ w ∈ S,
        -Real.log (w (n f)) ≤ R) :
    ∑ᶠ w : FinitePlace F, Real.log (w U) ≤
      A * (Fintype.card φ * R) + ∑ᶠ w : FinitePlace F, Real.log (w (β (b w))) +
        ∑ᶠ w : FinitePlace F, Real.log (w Θ) := by
  classical
  set S : Finset (FinitePlace F) := (supportGtLog_3 hU).toFinset ∪
      (supportGtLog_3 hΘ).toFinset ∪
    Finset.univ.biUnion fun f => (supportGtLog_3 (hβ f)).toFinset with hS
  have hsU : Function.support (fun w : FinitePlace F => Real.log (w U)) ⊆ S :=
      fun w hw => Finset.mem_coe.2 (by
    rw [hS]; exact Finset.mem_union_left _
        (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 hw)))
  have hSupportEqMemCoe : Function.support (fun w : FinitePlace F => Real.log (w Θ)) ⊆ S :=
      fun w hw => Finset.mem_coe.2 (by
    rw [hS]; exact Finset.mem_union_left _
        (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 hw)))
  have hSDistinct : Function.support (fun w : FinitePlace F => Real.log (w (β (b w)))) ⊆ S := fun w hw =>
    Finset.mem_coe.2 (by
      rw [hS]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b w, Finset.mem_univ _,
        (Set.Finite.mem_toFinset (supportGtLog_3 (hβ (b w)))).2 hw⟩))
  rw [finsum_eq_sum_of_support_subset _ hsU, finsum_eq_sum_of_support_subset _ hSDistinct,
    finsum_eq_sum_of_support_subset _ hSupportEqMemCoe]
  have hptAux : ∀ w : FinitePlace F, Real.log (w U) ≤
      -(A * Real.log (w (n (b w)))) + Real.log (w (β (b w))) + Real.log (w Θ) := fun w => by
    have h1 := hdivAux w
    have hU' := valuePos_109 w hU
    have hn' := valuePos_109 w (hn (b w))
    have hβ' := valuePos_109 w (hβ (b w))
    have hCarrierBound := valuePos_109 w hΘ
    simp only [map_mul, map_div₀, map_pow] at h1
    have h2 : Real.log (w U * (w (n (b w)) ^ A / (w (β (b w)) * w Θ))) ≤ 0 :=
      Real.log_nonpos (by positivity) h1
    rw [Real.log_mul hU'.ne' (by positivity), Real.log_div (by positivity) (by positivity),
        Real.log_pow,
      Real.log_mul hβ'.ne' hCarrierBound.ne'] at h2
    linarith
  have hsum : -∑ w ∈ S, Real.log (w (n (b w))) ≤ Fintype.card φ * R := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_fiberwise S b]
    calc ∑ f, ∑ w ∈ S with b w = f, -Real.log (w (n (b w)))
        = ∑ f, ∑ w ∈ S with b w = f, -Real.log (w (n f)) :=
          Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun w hw => by
            rw [(Finset.mem_filter.1 hw).2]
      _ ≤ ∑ _f : φ, R := Finset.sum_le_sum fun f _ => hfin f _ fun w hw =>
          (Finset.mem_filter.1 hw).2
      _ = Fintype.card φ * R := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  calc ∑ w ∈ S, Real.log (w U)
      ≤ ∑ w ∈ S, (-(A * Real.log (w (n (b w)))) + Real.log (w (β (b w))) + Real.log (w Θ)) :=
        Finset.sum_le_sum fun w _ => hptAux w
    _ = A * -∑ w ∈ S, Real.log (w (n (b w))) + ∑ w ∈ S, Real.log (w (β (b w))) +
        ∑ w ∈ S, Real.log (w Θ) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
            ← Finset.mul_sum]; ring
    _ ≤ A * (Fintype.card φ * R) + ∑ w ∈ S, Real.log (w (β (b w))) + ∑ w ∈ S, Real.log (w Θ) := by
        gcongr
/-- 由线性关系推出乘积的上界。 -/
theorem addLeFactorial {A k p c E J : ℝ} (hA : 0 ≤ A) (hk : 0 ≤ k) (hp : 0 ≤ p) (hc : 0 ≤ c)
    (hE : 1 ≤ E)
    (hELeJ : E ≤ J) :
    p * (A * ((k * c + 2) * J) + c * J +
        ((p + 2) * E + A * ((k * c + 2) * J) + (p * c + 2) * J + p) +
        (p * c + 2) * J) + (p + 5) * E ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * J ∧
      (k * c + 2) * J ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * J ∧
      (p + 2) * E ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * J ∧
      4 * E ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * E ∧
      (p + 2) * E + 2 * A * p * E + 2 * A ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * E := by
  set K := (A + 2) * (k + p + 2) ^ 2 * (c + 1) with hK
  have hJ0Aux : 0 ≤ J := by linarith
  have hE0 : 0 ≤ E := by linarith
  have hA' : A ≤ A + 2 := by linarith
  have hAddEqAddMem : (1 : ℝ) ≤ A + 2 := by linarith
  have mul8 : k ≤ k + p + 2 := by linarith
  have hps : p ≤ k + p + 2 := by linarith
  have h1s : (1 : ℝ) ≤ k + p + 2 := by linarith
  have hcc : c ≤ c + 1 := by linarith
  have lamAux_88 : (1 : ℝ) ≤ c + 1 := by linarith
  have m1 := mulLePow_54 hA hA' hp hps hk mul8 hc hcc
  have prodEqMul := mulLePow_54 hA hA' hp hps zero_le_one h1s zero_le_one lamAux_88
  have maxLeMaxRightMap := mulLePow_54 zero_le_one hAddEqAddMem hp hps zero_le_one h1s hc hcc
  have modelA := mulLePow_54 zero_le_one hAddEqAddMem hp hps hp hps zero_le_one lamAux_88
  have sizeAux := mulLePow_54 zero_le_one hAddEqAddMem hp hps hp hps hc hcc
  have modelAux_3 := mulLePow_54 zero_le_one hAddEqAddMem hp hps zero_le_one h1s zero_le_one lamAux_88
  have lieAux_5 := mulLePow_54 zero_le_one hAddEqAddMem zero_le_one h1s zero_le_one h1s zero_le_one lamAux_88
  have modelAux_4 := mulLePow_54 zero_le_one hAddEqAddMem hk mul8 zero_le_one h1s hc hcc
  rw [← hK] at m1 prodEqMul maxLeMaxRightMap modelA sizeAux modelAux_3 lieAux_5 modelAux_4
  have e1 : p * (p + 2) * E ≤ p * (p + 2) * J := mul_le_mul_of_nonneg_left hELeJ (by positivity)
  have e2 : (p + 5) * E ≤ (p + 5) * J := mul_le_mul_of_nonneg_left hELeJ (by positivity)
  have e3A : p * p ≤ p * p * J := le_mul_of_one_le_right (by positivity) (by linarith)
  have e4 : (p + 2) * E ≤ (p + 2) * J := mul_le_mul_of_nonneg_left hELeJ (by positivity)
  have e5 : 2 * A ≤ 2 * A * E := le_mul_of_one_le_right (by positivity) hE
  have j1A := mul_le_mul_of_nonneg_right m1 hJ0Aux
  have j2A := mul_le_mul_of_nonneg_right prodEqMul hJ0Aux
  have hValGtPS := mul_le_mul_of_nonneg_right maxLeMaxRightMap hJ0Aux
  have hPSGt := mul_le_mul_of_nonneg_right modelA hJ0Aux
  have gcdCond_10 := mul_le_mul_of_nonneg_right sizeAux hJ0Aux
  have hMulLeMulOfNonnegLeftEq_7 := mul_le_mul_of_nonneg_right modelAux_3 hJ0Aux
  have hMulLeMulOfNonnegRightEq_13 := mul_le_mul_of_nonneg_right lieAux_5 hJ0Aux
  have hMulLeMulOfNonnegRightEq_29 := mul_le_mul_of_nonneg_right modelAux_4 hJ0Aux
  have f2 := mul_le_mul_of_nonneg_right prodEqMul hE0
  have pairEq_2 := mul_le_mul_of_nonneg_right modelAux_3 hE0
  have valueEqZero_24 := mul_le_mul_of_nonneg_right lieAux_5 hE0
  have g2 : A * 1 * 1 * 1 ≤ K := mulLePow_54 hA hA' zero_le_one h1s zero_le_one h1s zero_le_one lamAux_88
  have hMulLeMulOfNonnegRightEq_2 := mul_le_mul_of_nonneg_right g2 hE0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
end EffectiveFormLiftCond_2
open EffectiveFormLiftCond_2 in
/-- 清分母后证明该结论。 -/
theorem oneBoundMax : EffectiveFormLiftCond_2 := by
  classical
  intro hden hdom hcomCore ζ φ _ _ A C F _ _ J z β a b hJA hz hβ hzb hza
  have hE1 := oneBound_11 F
  have hJ1 : 1 ≤ J := hE1.trans hJA
  have hJ0Aux : 0 ≤ J := by linarith
  have hc0 : 0 ≤ max C 0 := le_max_right _ _
  have hCc : C ≤ max C 0 := le_max_left _ _
  have hd0Aux : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hzcCore : ∀ f i, ht (z f i) ≤ max C 0 * J :=
      fun f i => (hz f i).trans (mul_le_mul_of_nonneg_right hCc hJ0Aux)
  have hCStrictBound : ∀ f, ht (β f) ≤ max C 0 * J :=
      fun f => (hβ f).2.trans (mul_le_mul_of_nonneg_right hCc hJ0Aux)
  obtain ⟨ν, hν⟩ : ∃ x : ℝ, x = ((Fintype.card ζ : ℝ) * max C 0 + 2) * J := ⟨_, rfl⟩
  have hAdjEq : ∀ f, ∑ i, ht (z f i) + 2 * cfAux_2 F ≤ ν := fun f => by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hzcCore f i
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    rw [hν]; nlinarith
  choose n w hLe_49 hlistAux hMinimalPeriod_2 using fun f => hden F ζ (z f) ν (hAdjEq f)
  have hn0Aux : ∀ f s, (n f s : F) ≠ 0 := fun f s h => (hLe_49 f s).1 (by exact_mod_cast h)
  obtain ⟨y, hy, hHlist_3⟩ := hdom F φ fun f => (n f true : F) ^ A / β f
  obtain ⟨Θ, hΘ⟩ : ∃ x : F, x = ∑ f, (y f : F) * n f true ^ A / β f := ⟨_, rfl⟩
  have hSingleEq_5 : ∑ f', (y f' : F) * ((n f' true : F) ^ A / β f') = Θ := by
    rw [hΘ]; exact Finset.sum_congr rfl fun f _ => (mul_div_assoc _ _ _).symm
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hx0 : ∀ f, (n f true : F) ^ A / β f ≠ 0 :=
      fun f => div_ne_zero (pow_ne_zero _ (hn0Aux f true)) (hβ f).1
  have hFrameEq_4 : Θ ≠ 0 := by
    intro h0
    have h := hHlist_3 v₀ (a v₀)
    rw [hSingleEq_5, h0, map_zero] at h
    exact (valuePos_162 v₀ (hx0 (a v₀))).not_ge h
  obtain ⟨g, U, M, μ, hU0Aux, hM0Aux, hHlist, hlist, hENNRealEq, hHlist_2⟩ :=
    hcomCore F φ fun f => (n f false : F) ^ A / (β f * Θ)
  have hIdealDistinct_4 : (U : F) ≠ 0 := fun h => hU0Aux (by exact_mod_cast h)
  obtain ⟨mes22, hDivPos3⟩ : ∃ x : ℝ, x = ((Fintype.card φ : ℝ) * max C 0 + 2) * J := ⟨_, rfl⟩
  have hSumEqBy_8 : ∑ f, ht ((β f)⁻¹) + 2 * cfAux_2 F ≤ mes22 := by
    have h := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) =>
      ((IsCMCondIsAlgebraicCond.NumRk10.heightLogHeight_2 F).1 (β f)).trans_le (hCStrictBound f)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    rw [hDivPos3]; nlinarith
  obtain ⟨D, q, hAdjoinMembership_3, -, -⟩ := hden F φ (fun f => (β f)⁻¹) mes22 hSumEqBy_8
  have hD0 : (D true : F) ≠ 0 := fun h => (hAdjoinMembership_3 true).1 (by exact_mod_cast h)
  have hquotAux_2 : ((∑ f, y f * n f true ^ A * q true f : 𝓞 F) : F) = D true * Θ := by
    rw [hΘ, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun f _ => ?_
    have hqf : ((q true f : 𝓞 F) : F) = D true * (β f)⁻¹ := ((hAdjoinMembership_3 true).2.2 f).1
    show (y f : F) * (n f true : F) ^ A * (q true f : F) = _
    rw [hqf]
    field_simp [(hβ f).1]
  have hCardEqBy_58 : 0 ≤ (Fintype.card φ + 2 : ℝ) * cfAux_2 F + A * ν + mes22 := by
    have : 0 ≤ mes22 := by rw [hDivPos3]; positivity
    have : 0 ≤ ν := by rw [hν]; positivity
    have : 0 ≤ cfAux_2 F := by linarith
    positivity
  have hSumBound_5 : localHeight (∑ f, y f * n f true ^ A * q true f) ≤
      ((Fintype.card φ + 2 : ℝ) * cfAux_2 F + A * ν + mes22) + Fintype.card φ := by
    have h := sumLeLog Finset.univ (fun f => y f * n f true ^ A * q true f) hCardEqBy_58 fun f _ => by
      have h1 := mulLeAdd_3 (y f * n f true ^ A) (q true f)
      have h2 := mulLeAdd_3 (y f) (n f true ^ A)
      have h3 := powLeMul (n f true) A
      have h4 : (A : ℝ) * localHeight (n f true) ≤ A * ν :=
          mul_le_mul_of_nonneg_left (hLe_49 f true).2.1 (Nat.cast_nonneg A)
      linarith [(hy f), ((hAdjoinMembership_3 true).2.2 f).2]
    rwa [Finset.card_univ] at h
  have hCardEqBy_85 : ht Θ ≤ ((Fintype.card φ + 2 : ℝ) * cfAux_2 F + A * ν + mes22 + Fintype.card φ) +
      mes22 := by
    have hq : Θ = ((∑ f, y f * n f true ^ A * q true f : 𝓞 F) : F) / D true := by
      rw [hquotAux_2]; field_simp
    rw [hq]
    have h1 := logBound_11 ((∑ f, y f * n f true ^ A * q true f : 𝓞 F) : F) (D true : F)
    have h2 := Arithmetic.V.AlgOfSizeQuotOfSizeCond.oneNeZeroHspanLe (∑ f, y f * n f true ^ A * q true f)
    have h3 := Arithmetic.V.AlgOfSizeQuotOfSizeCond.oneNeZeroHspanLe (D true)
    linarith [(hAdjoinMembership_3 true).2.1]
  have hMaxEq_10 : ∀ f, ht ((n f false : F) ^ A / (β f * Θ)) ≤ A * ν + max C 0 * J + ht Θ := fun f => by
    have h1 := logBound_11 ((n f false : F) ^ A) (β f * Θ)
    have h2 := mulLeAdd_2 (β f) Θ
    rw [powEqMul_3] at h1
    have h3 : (A : ℝ) * ht (n f false : F) ≤ A * ν := mul_le_mul_of_nonneg_left
      ((Arithmetic.V.AlgOfSizeQuotOfSizeCond.oneNeZeroHspanLe _).trans (hLe_49 f false).2.1) (Nat.cast_nonneg A)
    linarith [hCStrictBound f]
  have hCardBound_18 : ∑ f, ht ((n f false : F) ^ A / (β f * Θ)) + (Fintype.card φ + 5) * cfAux_2 F ≤
      Fintype.card φ * (A * ν + max C 0 * J +
          (((Fintype.card φ + 2 : ℝ) * cfAux_2 F + A * ν + mes22 +
        Fintype.card φ) + mes22)) + (Fintype.card φ + 5) * cfAux_2 F := by
    have h := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) =>
      (show ht ((n f false : F) ^ A / (β f * Θ)) ≤
          A * ν + max C 0 * J + (((Fintype.card φ + 2 : ℝ) * cfAux_2 F +
        A * ν + mes22 + Fintype.card φ) + mes22) by linarith [hMaxEq_10 f, hCardEqBy_85])
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    linarith
  obtain ⟨hK1, hK2, subgroupAux_124, extAux_14, hAnalyticAtEqFunProp⟩ := addLeFactorial (Nat.cast_nonneg A)
      (Nat.cast_nonneg (Fintype.card ζ))
    (Nat.cast_nonneg (Fintype.card φ)) hc0 hE1 hJA
  have ext15 : 100 * ((A + 2) * ((Fintype.card ζ : ℝ) + Fintype.card φ + 2) ^ 2 * (max C 0 + 1)) ≤
      (cardMax ζ φ A C : ℝ) := by
    unfold cardMax
    refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
    push_cast; ring
  have hNLeJ := mul_le_mul_of_nonneg_right ext15 hJ0Aux
  have intermediateFieldAux_132 := mul_le_mul_of_nonneg_right ext15 (by linarith : (0 : ℝ) ≤ cfAux_2 F)
  have hMulEq_202 : ∀ x ∈ U :: μ :: (Finset.univ.toList.map g), localHeight x ≤ cardMax ζ φ A C * J :=
      fun x hx => by
    have h := hlist x hx
    rw [hν, hDivPos3] at hCardBound_18
    linarith
  have hLogEq_25 := hMulEq_202 U List.mem_cons_self
  have hMemConsOfMemEq := hMulEq_202 μ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hCardMaxEq : ∀ f, localHeight (g f) ≤ cardMax ζ φ A C * J := fun f => hMulEq_202 (g f)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_map.2 ⟨f, Finset.mem_toList.2 (Finset.mem_univ f), rfl⟩)))
  have hinf : ∀ v : InfinitePlace F, A * (ν - 2) - Real.log (v (β (a v))) ≤ Real.log (v Θ) :=
      fun v => by
    have h := hHlist_3 v (a v)
    rw [hSingleEq_5] at h
    have hValuationLeOne := valuePos_162 v (hn0Aux (a v) true)
    have hWittVectorEqEval := valuePos_162 v (hβ (a v)).1
    simp only [map_div₀, map_pow] at h
    have h1 := Real.log_le_log (by positivity) h
    rw [Real.log_div (by positivity) hWittVectorEqEval.ne', Real.log_pow] at h1
    have h2 : (A : ℝ) * (ν - 2) ≤ A * Real.log (v (n (a v) true : F)) :=
      mul_le_mul_of_nonneg_left (hlistAux (a v) v fun i => hza v i) (Nat.cast_nonneg A)
    linarith
  have hmult : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hFinrankBound_3 : (finrank ℚ F : ℝ) * (A * (ν - 2)) - ∑ v : InfinitePlace F,
      v.mult * Real.log (v (β (a v))) ≤
      ∑ v : InfinitePlace F, v.mult * Real.log (v Θ) := by
    have h := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg (v.mult))
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmult] at h
    linarith
  have hLevelBound_2 := finitePlaceLeCard A (finrank ℚ F * (2 * cfAux_2 F)) b hIdealDistinct_4 hFrameEq_4 (fun f => hn0Aux f false)
    (fun f => (hβ f).1) (fun w => hHlist_2 w (b w))
    (fun f S hS => hMinimalPeriod_2 f S fun w hw i => by have h := hzb w i; rwa [hS w hw] at h)
  have hPU := IsCMCondIsAlgebraicCond.NumRk10.logProdAbsEqOne F (U : F) hIdealDistinct_4
  have evalAeval_9 := IsCMCondIsAlgebraicCond.NumRk10.logProdAbsEqOne F Θ hFrameEq_4
  have hlpAux : Arithmetic.intHt (Algebra.norm ℤ U) = ∑ v : InfinitePlace F, v.mult * Real.log (v (U : F)) :=
    ((Arithmetic.V.AlgOfSizeQuotOfSizeCond.finrankFinrankPos F).2 U U).2.2.2.2.2.2.2.1 hU0Aux
  have hkeyAux : Arithmetic.V.infinitePlaceMult_2 β a b ≤ Arithmetic.intHt
      (Algebra.norm ℤ U) - finrank ℚ F * A * ν + 2 * finrank ℚ F * A +
      2 * A * Fintype.card φ * finrank ℚ F * cfAux_2 F := by
    unfold Arithmetic.V.infinitePlaceMult_2
    linarith
  have hArithBound_3 : Arithmetic.V.infinitePlaceMult_2 β a b / finrank ℚ F ≤
      Arithmetic.intHt (Algebra.norm ℤ U) / finrank ℚ F - A * ν + 2 * A +
      2 * A * Fintype.card φ * cfAux_2 F := by
    rw [div_le_iff₀ hd0Aux]
    have e : Arithmetic.intHt (Algebra.norm ℤ U) / finrank ℚ F * finrank ℚ F = Arithmetic.intHt (Algebra.norm ℤ U) :=
      div_mul_cancel₀ _ hd0Aux.ne'
    linarith
  refine ⟨n, w, y, g, U, M, μ, ν, (Fintype.card φ + 2) * cfAux_2 F, fun f s => hLe_49 f s,
    fun f => ⟨hy f, hCardMaxEq f⟩, ?_, ?_, hU0Aux, hLogEq_25, hM0Aux, ?_, hMemConsOfMemEq, ?_, ?_, ?_⟩
  · rw [hν]; linarith
  · linarith
  · linarith
  · rw [← hΘ]; exact hFrameEq_4
  · rw [← hΘ, hENNRealEq]
    have h : (∑ f, (g f : F) * ((n f false : F) ^ A / (β f * Θ))) * Θ = ∑ f,
        (g f : F) * n f false ^ A / β f := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => ?_
      field_simp [(hβ f).1, hFrameEq_4]
    rw [← h]; ring
  · unfold Arithmetic.AllDegreesForm.normFinrank
    linarith
end Arithmetic.VariantsCore.BelowCond
end
end

/- P.M69665 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP Polynomial Arithmetic.V.UniformlyEncardCond
section Laws
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}
/-- 借助单调性证明OfEquivEquivCond。 -/
private theorem gcongrAux (hL : PrimeCharPCond_2) {c c' : ℝ} {a : WittVector p S} (h : OfEquivEquivCond p K n x c a)
    (hc : c ≤ c') : OfEquivEquivCond p K n x c' a := fun j hj => by
  have hle : c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤ c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by gcongr
  exact (hL p K n η S x).1 hle (h j hj)
/-- 由gcongrAux推出OfEquivEquivCond。 -/
private theorem gcongrAux_2 (hL : PrimeCharPCond_2) {c c' : ℕ} {a : WittVector p S}
    (h : OfEquivEquivCond p K n x c a)
    (hc : c ≤ c') : OfEquivEquivCond p K n x c' a :=
  gcongrAux hL h (Nat.cast_le.2 hc)
omit [CharP K p] in
/-- 改写后证明OfEquivEquivCond。 -/
private theorem wittVector_12 (c : ℝ) : OfEquivEquivCond p K n x c 0 := fun j _ => by
  rw [WittVector.zero_coeff]; exact Submodule.zero_mem _
/-- 改写后证明OfEquivEquivCond。 -/
private theorem castOne (hL : PrimeCharPCond_2) (l : η) : OfEquivEquivCond p K n x ((1 : ℕ) : ℝ) (x l) := by
  rw [Nat.cast_one]; exact (hL p K n η S x).2.2.2.1 l
/-- 由gcongrAux推出OfEquivEquivCond。 -/
private theorem wittVector_27 (hL : PrimeCharPCond_2) (c : ℕ) (m : ℤ) :
    OfEquivEquivCond p K n x c (m : WittVector p S) :=
  gcongrAux hL ((hL p K n η S x).2.2.2.2.1 m) (Nat.cast_nonneg c)
/-- 由hL推出OfEquivEquivCond。 -/
private theorem arithFixedDegree (hL : PrimeCharPCond_2) {c : ℕ} {a b : WittVector p S} (ha : OfEquivEquivCond p K n x c a)
    (hb : OfEquivEquivCond p K n x c b) : OfEquivEquivCond p K n x c (a + b) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a b ha hb).1
/-- 由hL推出OfEquivEquivCond。 -/
private theorem arithFixedDegree_4 (hL : PrimeCharPCond_2) {c : ℕ} {a : WittVector p S} (ha : OfEquivEquivCond p K n x c a) :
    OfEquivEquivCond p K n x c (-a) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a a ha ha).2
/-- 由hL推出OfEquivEquivCond。 -/
private theorem lenAux (hL : PrimeCharPCond_2) {c c' : ℕ} {a b : WittVector p S}
    (ha : OfEquivEquivCond p K n x c a)
    (hb : OfEquivEquivCond p K n x c' b) : OfEquivEquivCond p K n x (c + c' : ℕ) (a * b) :=
  (hL p K n η S x).2.2.2.2.2.2.1 c c' a b ha hb
/-- 由sum_induction推出OfEquivEquivCond。 -/
private theorem sumMembership_4 (hL : PrimeCharPCond_2) {c : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → WittVector p S)
    (h : ∀ i ∈ s, OfEquivEquivCond p K n x c (f i)) : OfEquivEquivCond p K n x c (∑ i ∈ s, f i) :=
  Finset.sum_induction f (OfEquivEquivCond p K n x c) (fun _ _ => arithFixedDegree hL) (wittVector_12 _) h
/-- 用归纳法证明OfEquivEquivCond。 -/
private theorem wittVectorSucc (hL : PrimeCharPCond_2) {c : ℕ} {a : WittVector p S} (ha : OfEquivEquivCond p K n x c a)
    (m : ℕ) :
    OfEquivEquivCond p K n x (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using wittVector_27 hL (x := x) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact lenAux hL ih ha
/-- 整理多项式得OfEquivEquivCond。 -/
private theorem evalAux_3 (hL : PrimeCharPCond_2) {c D : ℕ} (q : (WittVector p S)[X]) (θ : WittVector p S)
    (hq : ∀ m, OfEquivEquivCond p K n x c (q.coeff m)) (hθ : OfEquivEquivCond p K n x c θ) (hD : q.natDegree ≤ D) :
    OfEquivEquivCond p K n x ((D + 1) * c : ℕ) (q.eval θ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hD)]
  refine sumMembership_4 hL _ _ fun m hm => gcongrAux_2 hL
      (lenAux hL (hq m) (wittVectorSucc hL hθ m)) ?_
  have hm' : m + 1 ≤ D + 1 := Finset.mem_range.1 hm
  calc c + m * c = (m + 1) * c := by ring
    _ ≤ (D + 1) * c := Nat.mul_le_mul_right _ hm'
omit [CharP K p] in
/-- 改写后证明OfEquivEquivCond。 -/
private theorem wittVectorTeichmuller_2 {c : ℝ} {a : WittVector p S} (h : OfEquivEquivCond p K n x c a) :
    OfEquivEquivCond p K n x c (WittVector.teichmuller p (a.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [WittVector.teichmuller_coeff_zero]; exact h 0 hj
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hj0]; exact Submodule.zero_mem _
end Laws
section Roots
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [CommRing Ω] {N : ℕ}
/-- 由定义得constantCoeff恒等式。 -/
private theorem wittVectorEqCoeff_9 {R : Type} [CommRing R] (a : WittVector p R) :
    WittVector.constantCoeff a = a.coeff 0 := rfl
/-- 改写后证明系数恒等式。 -/
private theorem coeffEq_31 {R : Type} [CommRing R] (a : WittVector p R) (m : ℕ) :
    (a ^ m).coeff 0 = a.coeff 0 ^ m := by
  rw [← wittVectorEqCoeff_9, map_pow, wittVectorEqCoeff_9]
/-- 逐点定义proj。 -/
private abbrev proj (i : Fin N) : WittVector p (Fin N → Ω) →+* WittVector p Ω :=
  WittVector.map (Pi.evalRingHom (fun _ : Fin N => Ω) i)
/-- 由WittVector.map构造wittVec3。 -/
private abbrev wittVec3 : WittVector p Ω →+* WittVector p (Fin N → Ω) :=
  WittVector.map (Pi.constRingHom (Fin N) Ω)
/-- 化简后证明系数恒等式。 -/
private theorem coeffEqProj (a : WittVector p (Fin N → Ω)) (j : ℕ) (i : Fin N) :
    a.coeff j i = (proj i a).coeff j := by
  simp [WittVector.map_coeff]
/-- 逐点验证两项恒等式。 -/
private theorem wEq_3 {a b : WittVector p (Fin N → Ω)} (h : ∀ i, proj i a = proj i b) : a = b :=
  WittVector.ext fun j => funext fun i => by rw [coeffEqProj, coeffEqProj, h]
/-- 用外延性验证proj恒等式。 -/
private theorem projEqA (i : Fin N) (a : WittVector p Ω) : proj i (wittVec3 a) = a :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]
/-- 用外延性验证系数恒等式。 -/
private theorem projEq_9 (i : Fin N) (f : Fin N → WittVector p Ω) :
    proj i (WittVector.mk p fun j i => (f i).coeff j) = f i :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]
/-- 用外延性验证求值恒等式。 -/
private theorem projEqEval (i : Fin N) (q : (WittVector p Ω)[X]) (t : WittVector p (Fin N → Ω)) :
    proj i ((q.map wittVec3).eval t) = q.eval (proj i t) := by
  rw [← eval₂_at_apply, ← eval_map, Polynomial.map_map]
  congr 1
  have : (proj (p := p) (Ω := Ω) i).comp (wittVec3 (p := p) (Ω := Ω) (N := N)) = RingHom.id _ :=
      RingHom.ext (projEqA i)
  rw [this, Polynomial.map_id]
/-- 改写后证明系数恒等式。 -/
private theorem evalEq_76 (q : (WittVector p Ω)[X]) {a b : WittVector p Ω}
    (h : a.coeff 0 = b.coeff 0) :
    (q.eval a).coeff 0 = (q.eval b).coeff 0 := by
  have ha : (q.eval a).coeff 0 = (q.map WittVector.constantCoeff).eval (a.coeff 0) := by
    rw [eval_map, ← wittVectorEqCoeff_9 a, eval₂_at_apply]; rfl
  have hb : (q.eval b).coeff 0 = (q.map WittVector.constantCoeff).eval (b.coeff 0) := by
    rw [eval_map, ← wittVectorEqCoeff_9 b, eval₂_at_apply]; rfl
  rw [ha, hb, h]
/-- 改写后证明和式恒等式。 -/
private theorem wittVectorEqCoeff_8 {M : ℕ} (c : Fin (M + 1) → WittVector p Ω)
    (I : WittVector p (Fin N → Ω))
    (i : Fin N) : (∑ j : Fin (M + 1), wittVec3 (c j) * I ^ (j : ℕ)).coeff 0 i =
      ∑ j : Fin (M + 1), (c j).coeff 0 * I.coeff 0 i ^ (j : ℕ) := by
  rw [← wittVectorEqCoeff_9, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, wittVectorEqCoeff_9, wittVectorEqCoeff_9,
      WittVector.map_coeff]
  rfl
end Roots
/-- 整理多项式得和式恒等式。 -/
private theorem sumEqZ {F : Type} [Field F] {M : ℕ} {t z : F} (c : Fin (M + 1) → F)
    (ht : t ≠ 0)
    (h : t ^ M * z = ∑ j : Fin (M + 1), c j * t ^ (M - j)) : ∑ j : Fin (M + 1),
        c j * t⁻¹ ^ (j : ℕ) = z := by
  apply mul_left_cancel₀ (pow_ne_zero M ht)
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_sub₀ _ ht (Nat.lt_succ_iff.1 j.2), inv_pow]
  ring
section Bounds
/-- 由整数约束推出幂的上界。 -/
private theorem powBoundAux_440 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (x : ℕ) : (x + 2) ^ 3 ≤
    G x := by
  refine le_trans ?_ (hG.2 x)
  have h3 : 3 ≤ (a + 10) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2)
  calc (x + 2) ^ 3 ≤ (a + x + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3
/-- 由Nat.le_self_pow推出和式的上界。 -/
private theorem addBound_231 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (x : ℕ) : x + 2 ≤ G x :=
  le_trans (Nat.le_self_pow (by norm_num) _) (powBoundAux_440 hG x)
/-- 用归纳法证明幂的上界。 -/
private theorem xLePow_11 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (i x : ℕ) : x ≤ G^[i] x := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_trans (Nat.le_add_right _ 2) (addBound_231 hG _))
/-- 由多项式不等式推出乘积的上界。 -/
private theorem addBound_158 {a : ℕ} {G G' : ℕ → ℕ} (hS : MatIsSymmCases a G G') {N M k c₂ c₄ : ℕ}
    (h₂ : c₂ ≤ G (N + 2)) (h₄ : c₄ ≤ G (1 + (1 + M * c₂ + M * (N + 2)))) :
    c₄ * k + 1 + (N + 2 + 1) * (c₄ * k + 1) ≤ G' (N + M + k) := by
  obtain ⟨hG, hG'⟩ := hS
  have hc := powBoundAux_440 hG
  have hx := addBound_231 hG
  set b := N + M + k with hb
  set y₁ := G b
  set y₂ := G y₁
  set y₃ := G y₂
  set y₄ := G y₃
  have e₁ := hx b
  have e₂ := hx y₁
  have e₃ := hx y₂
  have e₄ := hx y₃
  have hc₂ : c₂ ≤ y₂ := h₂.trans (hG.1 (by omega))
  have ht : 1 + (1 + M * c₂ + M * (N + 2)) ≤ y₃ := by
    have hM : M ≤ y₂ := by omega
    have hN : N + 2 ≤ y₂ := by omega
    have m₁ : M * c₂ ≤ y₂ * y₂ := Nat.mul_le_mul hM hc₂
    have m₂ : M * (N + 2) ≤ y₂ * y₂ := Nat.mul_le_mul hM hN
    have toIntegerAux := hc y₂
    nlinarith
  have hc₄ : c₄ ≤ y₄ := h₄.trans (hG.1 ht)
  have hfin : c₄ * k + 1 + (N + 2 + 1) * (c₄ * k + 1) ≤ G y₄ := by
    have hk : k ≤ y₄ := by omega
    have hN : N + 4 ≤ y₄ + 4 := by omega
    have m₁ : c₄ * k ≤ y₄ * y₄ := Nat.mul_le_mul hc₄ hk
    have m₂ : (N + 4) * (c₄ * k + 1) ≤ (y₄ + 4) * (y₄ * y₄ + 1) := Nat.mul_le_mul hN (by omega)
    have toIntegerAux := hc y₄
    nlinarith
  have h5 : G y₄ = G^[5] b := rfl
  have h9Aux : G^[5] b ≤ G^[9] b := by
    rw [show 9 = 5 + 4 from rfl, Function.iterate_add_apply]
    exact hG.1.iterate 5 (xLePow_11 hG 4 b)
  rw [h5] at hfin
  exact hfin.trans (h9Aux.trans (hG' b))
end Bounds
/-- 逐点验证ArithCond_31。 -/
theorem addBoundSuccPos : ArithCond_31 := by
  intro a G G' hS hR N M n k hna hn
  obtain ⟨c₂, hWittVector_22, hc₂⟩ := hR N 2 n hna
  obtain ⟨c₄, hWittVector_24, hc₄⟩ := hR 1 (1 + M * c₂ + M * (N + 2)) n hna
  refine ⟨c₄ * k + 1, (N + 2 + 1) * (c₄ * k + 1), addBound_158 hS hWittVector_22 hWittVector_24,
      Nat.succ_pos _, ?_⟩
  intro p hp K hK hKpAux η ζ Ω mvPowerSeriesPderiv hKInclusion_2 x ε Z b R hw hx hZImpl aevalCoeff_5
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨g, hg⟩ : ∃ g : (WittVector p Ω)[X], g = ∏ i, (X - C (ε i)) := ⟨_, rfl⟩
  have hgm : g.Monic := hg ▸ monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)
  have hCoeffLeN : g.natDegree = N := by
    rw [hg, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)]; simp
  obtain ⟨e, he⟩ : ∃ e : Fin N → Ω, e = fun i => (ε i).coeff 0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin N → Ω, d = fun i => ((derivative g).eval (ε i)).coeff 0 := ⟨_, rfl⟩
  obtain ⟨v, hvAux⟩ : ∃ v : Fin N → Ω, v = fun i => (expBd ε i).coeff 0 := ⟨_, rfl⟩
  have hMulEq_28 : ∀ i, v i = d i * e i := fun i => by
    simp only [hvAux, hd, he, expBd, ← hg, WittVector.mul_coeff_zero]
  have hv0Aux : ∀ i, v i ≠ 0 := fun i => by rw [hvAux]; exact hw i
  have hd0Aux : ∀ i, d i ≠ 0 := fun i => by
    have h := hv0Aux i; rw [hMulEq_28 i] at h; exact left_ne_zero_of_mul h
  have he0 : ∀ i, e i ≠ 0 := fun i => by
    have h := hv0Aux i; rw [hMulEq_28 i] at h; exact right_ne_zero_of_mul h
  obtain ⟨u₀, minimalPeriodA⟩ : ∃ u₀ : Fin N → Ω, u₀ = fun i => (v i)⁻¹ := ⟨_, rfl⟩
  have hvu : v * u₀ = 1 := funext fun i => by
    simp only [Pi.mul_apply, Pi.one_apply, minimalPeriodA]; exact mul_inv_cancel₀ (hv0Aux i)
  have hcoefCore : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, OfEquivEquivCond p K n F ((1 : ℕ) : ℝ) (wittVec3 (x l))) →
        ∀ m, OfEquivEquivCond p K n F ((1 : ℕ) : ℝ) ((g.map wittVec3).coeff m) := by
    intro ι F hF m
    rw [coeff_map]
    rcases lt_trichotomy m N with hm | hm | hm
    · obtain ⟨l, hl⟩ := hx m hm
      rw [← hg] at hl; rw [hl]; exact hF l
    · have h1 : g.coeff N = 1 := by have h := hgm.coeff_natDegree; rwa [hCoeffLeN] at h
      rw [hm, h1, map_one]
      simpa using wittVector_27 (K := K)   (n := n) (x := F) monotoneWittVector 1 1
    · rw [coeff_eq_zero_of_natDegree_lt (hCoeffLeN ▸ hm), map_zero]; exact wittVector_12 _
  have hWittVector_3 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, OfEquivEquivCond p K n F ((1 : ℕ) : ℝ) (wittVec3 (x l))) →
        ∀ m, OfEquivEquivCond p K n F ((1 : ℕ) : ℝ) (((derivative g).map wittVec3).coeff m) := by
    intro ι F hF m
    rw [← derivative_map, coeff_derivative]
    have h1 : OfEquivEquivCond p K n F ((0 : ℕ) : ℝ) ((m : WittVector p (Fin N → Ω)) + 1) := by
      simpa using wittVector_27 (K := K) (n := n) (x := F) monotoneWittVector 0 (m + 1)
    simpa using lenAux monotoneWittVector (hcoefCore F hF (m + 1)) h1
  have hWittVectorEqNatDegreeMapLe : (g.map (wittVec3 (N := N))).natDegree ≤ N := natDegree_map_le.trans hCoeffLeN.le
  have hDLeN : ((derivative g).map (wittVec3 (N := N))).natDegree ≤ N :=
    natDegree_map_le.trans ((natDegree_derivative_le g).trans (by rw [hCoeffLeN]; exact Nat.sub_le N 1))
  have hWittVector : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      OfEquivEquivCond p K n F ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) →
        (∀ l, OfEquivEquivCond p K n F ((1 : ℕ) : ℝ) (wittVec3 (x l))) →
          OfEquivEquivCond p K n F ((N + 1) * 1 : ℕ)
              (((derivative g).map wittVec3).eval (WittVector.teichmuller p e)) :=
    fun F heAux hF => evalAux_3 monotoneWittVector _ _ (hWittVector_3 F hF) heAux hDLeN
  have hNatDegreeLeN : (((derivative g).map wittVec3).eval (WittVector.teichmuller p e)).coeff 0 = d :=
      funext fun i => by
    rw [coeffEqProj, projEqEval]
    simp only [proj, WittVector.map_teichmuller, hd]
    exact evalEq_76 _ (by simp [WittVector.teichmuller_coeff_zero, he])
  have hΛ : (((derivative g).map wittVec3).eval (WittVector.teichmuller p e) *
      WittVector.teichmuller p e).coeff 0 = v := by
    rw [WittVector.mul_coeff_zero, hNatDegreeLeN, WittVector.teichmuller_coeff_zero]
    funext i; exact (hMulEq_28 i).symm
  set F₁ : Option η → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p e) fun l => wittVec3 (x l)
  set F₂ : Option (Option η) → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u₀) F₁
  have hWittVectorEqGen : OfEquivEquivCond p K n F₁ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) := castOne monotoneWittVector none
  have hGenEq_2 : ∀ l, OfEquivEquivCond p K n F₁ ((1 : ℕ) : ℝ) (wittVec3 (x l)) :=
      fun l => castOne monotoneWittVector (some l)
  have hWittVectorEqGen_2 : OfEquivEquivCond p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p u₀) := castOne monotoneWittVector none
  have hWittVectorEqGen_3 : OfEquivEquivCond p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) :=
      castOne monotoneWittVector (some none)
  have hWittVectorEqCastOne : ∀ l, OfEquivEquivCond p K n F₂ ((1 : ℕ) : ℝ) (wittVec3 (x l)) :=
      fun l => castOne monotoneWittVector (some (some l))
  have hv₁ : OfEquivEquivCond p K n F₁ ((N + 2 : ℕ) : ℝ) (WittVector.teichmuller p v) := by
    have h := wittVectorTeichmuller_2 (lenAux monotoneWittVector (hWittVector F₁ hWittVectorEqGen hGenEq_2) hWittVectorEqGen)
    rw [hΛ] at h
    exact gcongrAux_2 monotoneWittVector h (by omega)
  set submonoidAux_6 := ((derivative g).map wittVec3).eval
      (WittVector.teichmuller p e) * WittVector.teichmuller p u₀ with poly118
  have hI : OfEquivEquivCond p K n F₂ ((N + 2 : ℕ) : ℝ) submonoidAux_6 :=
    gcongrAux_2 monotoneWittVector (lenAux monotoneWittVector (hWittVector F₂ hWittVectorEqGen_3 hWittVectorEqCastOne) hWittVectorEqGen_2) (by omega)
  have hI0 : submonoidAux_6.coeff 0 = fun i => (e i)⁻¹ := by
    rw [poly118, WittVector.mul_coeff_zero, hNatDegreeLeN, WittVector.teichmuller_coeff_zero]
    funext i
    simp only [Pi.mul_apply, minimalPeriodA]
    rw [hMulEq_28 i, mul_inv, ← mul_assoc, mul_inv_cancel₀ (hd0Aux i), one_mul]
  set wittVectorCoeff_6 : WittVector p (Fin N → Ω) := WittVector.mk p fun j i => (ε i).coeff j with hMatrixEq_4
  have hε0 : wittVectorCoeff_6.coeff 0 = e := by rw [hMatrixEq_4, WittVector.coeff_mk, he]
  have hDerivativeEq_5 : (((derivative g).map wittVec3).eval wittVectorCoeff_6).coeff 0 = d := funext fun i => by
    rw [coeffEqProj, projEqEval, hMatrixEq_4, projEq_9, hd]
  have hInfinitePlace : OfEquivEquivCond p K n F₂ c₂ wittVectorCoeff_6 := by
    refine hc₂ p K _ _ F₂ (g.map wittVec3) wittVectorCoeff_6 (e * u₀) hWittVectorEqNatDegreeMapLe
      (fun m => gcongrAux_2 monotoneWittVector (hcoefCore F₂ hWittVectorEqCastOne m) (by norm_num)) ?_ ?_ ?_ ?_
    · refine wEq_3 fun i => ?_
      rw [projEqEval, hMatrixEq_4, projEq_9, map_zero, hg, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    · rw [derivative_map, hDerivativeEq_5]
      funext i
      simp only [Pi.mul_apply, Pi.one_apply, minimalPeriodA]
      rw [hMulEq_28 i, mul_inv, mul_comm (d i)⁻¹, ← mul_assoc, mul_inv_cancel₀ (he0 i), one_mul,
        inv_mul_cancel₀ (hd0Aux i)]
    · rw [hε0]; exact gcongrAux_2 monotoneWittVector hWittVectorEqGen_3 (by norm_num)
    · rw [map_mul]; exact gcongrAux_2 monotoneWittVector (lenAux monotoneWittVector hWittVectorEqGen_3 hWittVectorEqGen_2) (by norm_num)
  set subringZMod : ζ → WittVector p (Fin N → Ω) :=
      fun w => WittVector.mk p fun j i => (Z i w).coeff j with hZModEqSubgroup
  have hZ0 : ∀ w, (∑ j : Fin (M + 1), wittVec3 (x (b w j)) * submonoidAux_6 ^ (j : ℕ)).coeff 0 = (subringZMod w).coeff 0 :=
      fun w => by
    funext i
    rw [wittVectorEqCoeff_8, hI0]
    simp only [hZModEqSubgroup, WittVector.coeff_mk, he]
    have hz := congrArg WittVector.constantCoeff (hZImpl i w)
    simp only [map_mul, map_pow, map_sum, wittVectorEqCoeff_9] at hz
    exact sumEqZ _ (by simpa [he] using he0 i) hz
  have hZc : ∀ w, OfEquivEquivCond p K n F₂ c₄ (subringZMod w) := fun w => by
    have hA : OfEquivEquivCond p K n F₂ (M * c₂ : ℕ) (wittVectorCoeff_6 ^ M) := wittVectorSucc monotoneWittVector hInfinitePlace M
    have hB : OfEquivEquivCond p K n F₂ (1 + M * c₂ : ℕ)
        (-(∑ j : Fin (M + 1), wittVec3 (x (b w j)) * wittVectorCoeff_6 ^ (M - j))) :=
      arithFixedDegree_4 monotoneWittVector (sumMembership_4 monotoneWittVector _ _ fun j _ => gcongrAux_2 monotoneWittVector
        (lenAux monotoneWittVector (hWittVectorEqCastOne _) (wittVectorSucc monotoneWittVector hInfinitePlace (M - j)))
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _))
    have hΨ : OfEquivEquivCond p K n F₂ (1 + M * (N + 2) : ℕ)
        (∑ j : Fin (M + 1), wittVec3 (x (b w j)) * submonoidAux_6 ^ (j : ℕ)) :=
      sumMembership_4 monotoneWittVector _ _ fun j _ => gcongrAux_2 monotoneWittVector
        (lenAux monotoneWittVector (hWittVectorEqCastOne _) (wittVectorSucc monotoneWittVector hI j))
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 j.2)) _)
    refine hc₄ p K _ _ F₂ (C (wittVectorCoeff_6 ^ M) * X + C
        (-(∑ j : Fin (M + 1), wittVec3 (x (b w j)) * wittVectorCoeff_6 ^ (M - j))))
      (subringZMod w) ((submonoidAux_6 ^ M).coeff 0) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      refine arithFixedDegree monotoneWittVector ?_ ?_
      · split_ifs
        · exact gcongrAux_2 monotoneWittVector hA ((Nat.le_add_left _ 1).trans (Nat.le_add_right _ _))
        · exact wittVector_12 _
      · split_ifs
        · exact gcongrAux_2 monotoneWittVector hB (Nat.le_add_right _ _)
        · exact wittVector_12 _
    · refine wEq_3 fun i => ?_
      rw [eval_add, eval_mul, eval_C, eval_X, eval_C]
      simp only [map_add, map_mul, map_pow, map_neg, map_sum, map_zero, hMatrixEq_4, hZModEqSubgroup, projEq_9,
          projEqA]
      rw [hZImpl i w, add_neg_cancel]
    · simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [coeffEq_31, coeffEq_31, hI0, hε0, ← mul_pow]
      have h1 : (fun i => (e i)⁻¹) * e = 1 := funext fun i => inv_mul_cancel₀ (he0 i)
      rw [h1, one_pow]
    · rw [← hZ0 w]
      exact gcongrAux_2 monotoneWittVector (wittVectorTeichmuller_2 hΨ)
        (Nat.add_le_add_right (Nat.le_add_right 1 _) _)
    · exact gcongrAux_2 monotoneWittVector (wittVectorTeichmuller_2 (wittVectorSucc monotoneWittVector hI M))
          (Nat.le_add_left _ _)
  have hSubringZModEq_2 : ev K (fun _ : ζ => n) subringZMod R = fun i => ev K _ (Z i) R := funext fun i => by
    change Pi.evalAlgHom K (fun _ => Ω) i (ev K _ subringZMod R) = ev K _ (Z i) R
    unfold ev
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 1
  have hmem : (fun i => ev K _ (Z i) R : Fin N → Ω) ∈ submAux_17 p K n F₂ ((c₄ * k + 1 : ℕ) : ℝ) := by
    have h := (monotoneWittVector p K n _ _ F₂).2.2.2.2.2.2.2 ζ subringZMod c₄ k hZc (Submodule.mem_map_of_mem aevalCoeff_5)
    rw [AlgHom.toLinearMap_apply, hSubringZModEq_2] at h
    exact (monotoneWittVector p K n _ _ F₂).1 (by push_cast; linarith) h
  have hclAux := submMemMap p K n (Option η) (Fin N → Ω) F₁ v u₀ (N + 2)
      (c₄ * k + 1) hn hvu hv₁ _ hmem
  have hCoeffEq_4 : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0 := by
    intro j hj
    obtain ⟨l, hl⟩ := hx j hj
    refine ⟨l, ?_⟩
    have h : ∏ i, (X - C (e i)) = (∏ i, (X - C (ε i))).map WittVector.constantCoeff := by
      simp [Polynomial.map_prod, he]
    rw [h, coeff_map, hl, wittVectorEqCoeff_9]
  have hfin := submMemMap_2 p K n N η Ω x e _ hn hCoeffEq_4 _ hclAux
  have key : ∑ i, (expBd ε i ^ (c₄ * k + 1)).coeff 0 ^ p ^ (n - 1) * ev K _ (Z i) R =
      ∑ i, (v ^ ((c₄ * k + 1) * p ^ (n - 1)) * fun i => ev K _ (Z i) R : Fin N → Ω) i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.mul_apply, Pi.pow_apply, pow_mul, coeffEq_31, hvAux]
  rw [key]
  exact hfin
end Arithmetic.V.SubIffFam
end
end
end

/- P.M56364 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
namespace ArithAllDegreesFormCond_74
/-- 由整数约束推出该结论。 -/
theorem memIdeal {R : Type} [CommRing R] {ℓ : ℕ} (hℓ : ℓ.Prime) {a b : R} (h : ArithAllDegreesFormCond_45 ℓ a b)
    (n : ℕ) :
    ArithAllDegreesFormCond_45 ℓ (a ^ n) (b ^ n) := by
  obtain ⟨x, y, m, hm, hxy⟩ := h
  have mem : (m : R) ^ (2 * n) ∈ Ideal.span ({a ^ n, b ^ n} : Set R) := by
    rw [← hxy]
    refine Ideal.add_pow_mem_of_pow_mem_of_le _ (m := n) (n := n) ?_ ?_ (by omega)
    · rw [mul_pow]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · rw [mul_pow]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 mem
  exact ⟨c, d, m ^ (2 * n), fun h => hm (hℓ.dvd_of_dvd_pow h), by rw [hcd, Nat.cast_pow]⟩
/-- 由hxy推出属于Ideal.span。 -/
theorem subMemIdeal_2 {R : Type} [CommRing R] {s Q : R} (h : IsCoprime s Q) (M M' : ℤ) :
    ((M - M' : ℤ) : R) ∈ Ideal.span ({s - M * Q, s - M' * Q} : Set R) := by
  obtain ⟨x, y, hxy⟩ := h
  refine Ideal.mem_span_pair.2 ⟨(M - M') * x - (y + x * M), y + x * M, ?_⟩
  push_cast
  linear_combination ((M : R) - M') * hxy
/-- 由sum_nonneg推出所需的c存在。 -/
theorem ptsLeEval {κ ι : Type} [Fintype κ] [Fintype ι] (f : κ → ι → ℝ) : ∃ c, 0 ≤ c ∧ ∀ p i,
    f p i ≤ c :=
  ⟨∑ p, ∑ i, |f p i|, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _,
      fun p i =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |f p i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun p => ∑ i, |f p i|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ p)))⟩
/-- 由hc推出A.B.relGrpOver_4不等。 -/
theorem comonNe {A : SmMask} (comonAux : MatrixSubCond_2 A.dg) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι A.psIdl) (S : A.M.Sub ι) (hS : A.B.StepGen S) (ℓ : Nat.Primes) :
        A.B.relGrpOver_4 ℓ t S ≠ ∞ := by
  obtain ⟨c, hc, hle⟩ := ptsLeEval fun p i => localHeight (t p i)
  exact (comonAux t S c ∅ hS hc hle).1 ℓ
/-- 由le_sup_right推出幂的上界。 -/
theorem matrixBound_189 (A : SmMask) (ℓ : Nat.Primes) (a : A.psIdl) (Z : ℕ → A.M.Sub Unit) (r : ℕ) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ r) (A.natNeEval2 ℓ).T.o ≤ subAux_103 A ℓ a Z r :=
  le_sup_right
/-- 由线性关系推出和式的上界。 -/
theorem eNNRealLeRel_4 (comonAux_2 : PrimesSubCond_17) (comonAux_3 : PrimesSubCond_8) (hVal : PrimesStepCond_2) {A : SmMask}
    {k R H : ℕ}
    {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.SaturatedFil k R H N z) (ℓ : Nat.Primes) (s : A.psIdl) (Q e : ℕ)
    (a : Fin k → A.psIdl) (U : A.M.Sub Unit) (ha : ∀ v, a v ≠ 0 ∧ ArithAllDegreesFormCond_72 ℓ (a v) (s - N v * Q))
    (hcoAux : Pairwise fun v w => ArithAllDegreesFormCond_45 ℓ (a v) (a w)) :
    ∑ v, ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ (a v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (FMS.rank U - FMS.rank ((z v).step ((R : ℝ) - i))) 0) ≤
      (A.natNeEval2 ℓ).T.rel (A.B.realize ℓ U) (A.B.op ℓ (BinFm.monomialRow (s, (Q : A.psIdl)) e)
          (A.B.realize ℓ (C.E.sections e))) := by
  refine (Finset.sum_le_sum fun v _ => comonAux_2 A ℓ (a v) (fun i => (z v).step ((R : ℝ) - i))
      (2 * R) U (ha v).1
    fun i i' h => (z v).anti (by have : (i : ℝ) ≤ i' := Nat.cast_le.2 h; linarith)).trans ?_
  exact comonAux_3 A ℓ k (fun v => a v ^ (2 * R))
      (fun v => subAux_103 A ℓ (a v) (fun i => (z v).step ((R : ℝ) - i)) (2 * R))
    _ U (fun v w hvw => memIdeal ℓ.2 (hcoAux hvw) (2 * R))
    fun v => ⟨matrixBound_189 _ _ _ _ _, hVal A C ℓ s (a v) Q e v (ha v).2⟩
end ArithAllDegreesFormCond_74
open ArithAllDegreesFormCond_74 in
/-- 由线性关系推出该结论。 -/
theorem subNeZeroLog : ArithAllDegreesFormCond_74 := by
  intro comonAux_2 comonAux_3 hVal cardCond_67 cardCond_68 cardCond A k R H N z C s Q coreAux_99 hNeA hQ hSMemQ
  obtain ⟨-, comonAux⟩ := coreAux_99
  set u : Fin k → A.psIdl := fun v => s - (N v : A.psIdl) * (Q : A.psIdl)
  have hu0 : ∀ v, u v ≠ 0 := fun v => sub_ne_zero.2 (hNeA v)
  have hX : 0 ≤ Real.log (2 * H) := by
    rcases Nat.eq_zero_or_pos H with h | h
    · simp [h]
    · exact Real.log_nonneg (by have : (1 : ℝ) ≤ H := Nat.one_le_cast.2 h; linarith)
  have pair : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ Real.log (2 * H) ∧
      (D : A.psIdl) ∈ Ideal.span {u v, u w} := by
    intro v w hvw
    have hD : N v - N w ≠ 0 := sub_ne_zero.2 (C.inj.ne hvw)
    refine ⟨N v - N w, hD, ?_, subMemIdeal_2 hSMemQ _ _⟩
    have hD' : ((N v - N w : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hD
    refine Real.log_le_log (abs_pos.2 hD') ?_
    have h₁ := C.le v
    have h₂ := C.le w
    have : |N v - N w| ≤ 2 * (H : ℤ) := (abs_sub _ _).trans (by linarith)
    rw [← Int.cast_abs]
    exact_mod_cast this
  obtain ⟨𝔓, a, hdivAux, ha, hcoAux, hx⟩ := cardCond_67 A.F k u (Real.log (2 * H)) hu0 hX pair
  refine ⟨𝔓, fun v => ∑ ℓ ∈ 𝔓, Real.log ℓ *
      (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ A.F),
    hdivAux, hx, ?_⟩
  obtain ⟨-, hint, -, existsSmall, -⟩ := cardCond A C s Q hNeA hQ
  set y := arFm2 C s Q with hy
  have hz : ∀ v, BinFm.IntStep (z v) R := fun v => by
    have := C.E.int v
    rwa [C.lab v, C.range v] at this
  have diffExp : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (Nat.one_le_cast.2 ℓ.2.one_lt.le)
  obtain ⟨-, hint, -, existsSmall, -⟩ := cardCond A C s Q hNeA hQ
  have hz : ∀ v, BinFm.IntStep (z v) R := fun v => by
    have := C.E.int v
    rwa [C.lab v, C.range v] at this
  have diffExp : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (Nat.one_le_cast.2 ℓ.2.one_lt.le)
  have key : ∀ j ∈ Finset.range (2 * (k * R)), ∀ ℓ ∈ 𝔓,
      ∑ v, (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (FMS.rank ((arFm2 C s Q).step ((k * R : ℕ) - (j : ℝ))) - FMS.rank
            ((z v).step ((R : ℝ) - i))) 0) ≤
      (A.B.relGrpOver_4 ℓ (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1)) (C.E.sections (j + 1))).toReal := by
    intro j _ ℓ _
    have hfin := comonNe comonAux (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1)) (C.E.sections (j + 1))
      (C.E.submSys2 (fun v => (C.E.fin v).2) (j + 1) (j + 1)).2 ℓ
    have hle := eNNRealLeRel_4 comonAux_2 comonAux_3 hVal C ℓ s Q (j + 1) (a ℓ)
        ((arFm2 C s Q).step ((k * R : ℕ) - (j : ℝ)))
      (ha ℓ) (hcoAux ℓ)
    rw [← (existsSmall j).2] at hle
    rw [← ENNReal.ofReal_le_iff_le_toReal hfin, ENNReal.ofReal_sum_of_nonneg fun v _ =>
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_dim))
        (Finset.sum_nonneg fun _ _ => le_max_right _ _)]
    rw [← (existsSmall j).2]
    exact hle
  have comon : ∀ v, ((k * R : ℝ) + (arFm2 C s Q).mom1) * (R - (z v).mom1) - radius
      (arFm2 C s Q).negShift * radius (z v).negShift ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ i ∈ Finset.range (2 * R),
        max (FMS.rank ((arFm2 C s Q).step ((k * R : ℕ) - (j : ℝ))) - FMS.rank
            ((z v).step ((R : ℝ) - i))) 0 := fun v => by
    have := cardCond_68 A (arFm2 C s Q) (z v) (k * R) R hint (hz v)
    push_cast at this ⊢
    exact this
  have hx0 : ∀ v, 0 ≤ ∑ ℓ ∈ 𝔓, Real.log ℓ *
      (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ A.F : ℝ) :=
    fun v => Finset.sum_nonneg fun ℓ _ => mul_nonneg (diffExp ℓ) (by positivity)
  have last : ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓, Real.log ℓ *
      ∑ v, (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (FMS.rank ((arFm2 C s Q).step ((k * R : ℕ) - (j : ℝ))) - FMS.rank
            ((z v).step ((R : ℝ) - i))) 0) ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓,
        Real.log ℓ * (A.B.relGrpOver_4 ℓ (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1)) (C.E.sections (j + 1))).toReal :=
    Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun ℓ hℓ =>
        mul_le_mul_of_nonneg_left (key j hj ℓ hℓ) (diffExp ℓ)
  beta_reduce
  refine le_trans (Finset.sum_le_sum (ι := Fin k) (N := ℝ) fun v _ =>
      mul_le_mul_of_nonneg_left (comon v) (hx0 v))
    (le_of_eq_of_le ?_ last)
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [SmMask.dim]
  ring
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF NumberField
variable {A : SmMask} {ℓ : Nat.Primes}
/-- 逐点定义subAux_170。 -/
private def subAux_170 (A : SmMask) (ℓ : Nat.Primes) (a : A.psIdl) (i : ℕ) : (A.natNeEval2 ℓ).T.toSMS.Sub Unit :=
  A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ i) (A.natNeEval2 ℓ).T.o
/-- 改写后证明A.B.op的上界。 -/
private theorem opSupSupEqRightLe {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.psIdl)
    {S S' : (A.natNeEval2 ℓ).T.toSMS.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  have e := A.B.op_sup ℓ t S S'
  rw [sup_eq_right.2 h] at e
  rw [e]
  exact le_sup_left
/-- 改写后证明A.B.realize的上界。 -/
private theorem subMonoLe (S : A.M.Sub Unit) : A.B.realize ℓ S ≤ (A.natNeEval2 ℓ).T.o := by
  rw [A.B.realize_eq_pl, ← (A.natNeEval2 ℓ).subE2]
  exact (A.natNeEval2 ℓ).realize.mono le_top
/-- 用外延性验证乘积恒等式。 -/
private theorem matrixEq_392 (b c : A.psIdl) :
    (Matrix.of fun _ _ : Unit => b) * (Matrix.of fun _ _ : Unit => c) = Matrix.of fun _ _ : Unit =>
        b * c := by
  ext
  simp [Matrix.mul_apply]
/-- 用外延性验证mvPolyFractionRing恒等式。 -/
private theorem matrixEq_517 (c : A.psIdl) :
    mvPolyFractionRing (Matrix.of fun _ _ : Unit => c) = (c : A.F) • (1 : Matrix Unit Unit A.F) := by
  ext
  simp [mvPolyFractionRing]
/-- 改写后证明A.B.op的上界。 -/
private theorem matrixBound_69 (c : A.psIdl) (S : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.realize ℓ S) ≤ A.B.realize ℓ S := by
  refine (A.B.matrixSub_2 ℓ _ S).trans ((A.B.realize ℓ).mono ?_)
  rw [matrixEq_517]
  exact (SMS.Sub.matLeS _ _ S).trans_eq (SMS.Sub.matEqS S)
/-- 由matrixBound_69推出A.B.op的上界。 -/
private theorem isoBound (c : A.psIdl) : A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.natNeEval2 ℓ).T.o ≤
    (A.natNeEval2 ℓ).T.o := by
  have h := matrixBound_69 (ℓ := ℓ) c ⊤
  rwa [A.B.realize_eq_pl, (A.natNeEval2 ℓ).subE2] at h
/-- 改写后证明subAux_170的上界。 -/
private theorem existsEqAddOfLePowAddLe (a : A.psIdl) {i j : ℕ} (h : i ≤ j) : subAux_170 A ℓ a j ≤
    subAux_170 A ℓ a i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [subAux_170, subAux_170, pow_add, ← matrixEq_392, A.B.op_mul]
  exact opSupSupEqRightLe _ (isoBound _)
/-- 由sup_le推出subAux_103的上界。 -/
private theorem addBound_116 (a : A.psIdl) {Z : ℕ → A.M.Sub Unit} (hZImpl : Monotone Z) {i r : ℕ} (hi : i < r) :
    subAux_103 A ℓ a Z r ≤ A.B.realize ℓ (Z i) ⊔ subAux_170 A ℓ a (i + 1) := by
  refine sup_le (Finset.sup_le fun j _ => ?_) (le_sup_of_le_right (existsEqAddOfLePowAddLe a hi))
  rcases le_or_gt j i with hj | hj
  · exact le_sup_of_le_left ((matrixBound_69 _ _).trans ((A.B.realize ℓ).mono (hZImpl hj)))
  · exact le_sup_of_le_right ((opSupSupEqRightLe _ (subMonoLe _)).trans (existsEqAddOfLePowAddLe a hj))
/-- 改写后证明幂恒等式。 -/
private theorem padicValIntEq_6 (a : A.psIdl) (n : ℕ) :
    (padicValInt ℓ (Algebra.norm ℤ (a ^ n)) : ℝ) = n * padicValInt ℓ (Algebra.norm ℤ a) := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rw [map_pow, padicValInt, padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul]
/-- 改写后证明交恒等式。 -/
private theorem relEqENNReal_36 (a : A.psIdl) (ha : a ≠ 0) (S : A.M.Sub Unit) (i : ℕ) :
    (A.natNeEval2 ℓ).T.rel (A.B.realize ℓ S ⊓ subAux_170 A ℓ a i) (subAux_170 A ℓ a (i + 1)) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * FMS.rank S) := by
  set c : ℝ := padicValInt ℓ (Algebra.norm ℤ a) / A.dim * FMS.rank S
  have hc : 0 ≤ c := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_dim))
      (FMS.valNonneg5 S)
  have scalar : ∀ n : ℕ, (A.natNeEval2 ℓ).T.rel (A.B.realize ℓ S) (subAux_170 A ℓ a n) =
      ENNReal.ofReal (n * c) := by
    intro n
    rw [subAux_170, A.B.hADistinct ℓ (a ^ n) S (pow_ne_zero n ha), padicValIntEq_6 a n]
    simp only [c, SmMask.dim]
    ring_nf
  have hle : subAux_170 A ℓ a (i + 1) ≤ subAux_170 A ℓ a i :=
      existsEqAddOfLePowAddLe a (Nat.le_succ i)
  have key := (A.natNeEval2 ℓ).T.rel_add (A := A.B.realize ℓ S) (inf_le_inf_left _ hle) inf_le_left
  have e : A.B.realize ℓ S ⊓ subAux_170 A ℓ a i ⊓ subAux_170 A ℓ a (i + 1) =
      A.B.realize ℓ S ⊓ subAux_170 A ℓ a (i + 1) := by
    rw [inf_assoc, inf_eq_right.2 hle]
  rw [(A.natNeEval2 ℓ).T.rel_inf, (A.natNeEval2 ℓ).T.rel_inf, ← e, (A.natNeEval2 ℓ).T.rel_inf, scalar, scalar,
      Nat.cast_succ, add_one_mul,
    ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hc) hc] at key
  exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 key).symm
/-- 改写后证明秩的上界。 -/
private theorem eNNRealLeRel_8 (a : A.psIdl) (ha : a ≠ 0) (Z : ℕ → A.M.Sub Unit) (i : ℕ) (U : A.M.Sub Unit) :
    ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * max (FMS.rank U - FMS.rank (Z i)) 0) ≤
      (A.natNeEval2 ℓ).T.rel (A.B.realize ℓ U ⊓ subAux_170 A ℓ a i)
        (A.B.realize ℓ (Z i) ⊔ subAux_170 A ℓ a (i + 1)) := by
  set P := A.B.realize ℓ U ⊓ subAux_170 A ℓ a i
  set Y := A.B.realize ℓ (Z i)
  set C := subAux_170 A ℓ a (i + 1)
  have hvAux : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / A.dim :=
      div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_dim)
  have hC : C ≤ subAux_170 A ℓ a i := existsEqAddOfLePowAddLe a (Nat.le_succ i)
  have triA := (A.natNeEval2 ℓ).T.relBd2 P (Y ⊓ subAux_170 A ℓ a i ⊔ C) C
  rw [(A.natNeEval2 ℓ).T.relE, relEqENNReal_36 a ha U i, relEqENNReal_36 a ha (Z i) i] at triA
  have hmodAux : Y ⊓ subAux_170 A ℓ a i ⊔ C = (Y ⊔ C) ⊓ subAux_170 A ℓ a i := by
    rw [sup_comm, ← sup_inf_assoc_of_le _ hC, sup_comm C]
  have hP : (A.natNeEval2 ℓ).T.rel P (Y ⊓ subAux_170 A ℓ a i ⊔ C) = (A.natNeEval2 ℓ).T.rel P (Y ⊔ C) := by
    refine (A.natNeEval2 ℓ).T.rel3 ?_
    rw [hmodAux, inf_comm (Y ⊔ C), ← inf_assoc,
        inf_eq_left.2 (inf_le_right : P ≤ subAux_170 A ℓ a i)]
  rw [hP] at triA
  refine le_trans ?_ (tsub_le_iff_right.2 triA)
  rw [← ENNReal.ofReal_sub _ (mul_nonneg hvAux (FMS.valNonneg5 _))]
  rcases le_total (FMS.rank U - FMS.rank (Z i)) 0 with h | h
  · simp [max_eq_right h]
  · rw [max_eq_left h, mul_sub]
/-- 用归纳法证明PrimesSubCond_17。 -/
theorem subAnti : PrimesSubCond_17 := by
  intro A ℓ a Z r U ha hZImpl
  set X := subAux_103 A ℓ a Z r
  set V := A.B.realize ℓ U
  set W : ℕ → (A.natNeEval2 ℓ).T.toSMS.Sub Unit := fun i => V ⊓ (X ⊔ subAux_170 A ℓ a i)
  have anti : ∀ {i j}, i ≤ j → W j ≤ W i :=
      fun h => inf_le_inf_left _ (sup_le_sup_left (existsEqAddOfLePowAddLe a h) _)
  have chain : ∀ n, (A.natNeEval2 ℓ).T.rel (W 0) (W n) = ∑ i ∈ Finset.range n,
      (A.natNeEval2 ℓ).T.rel (W i) (W (i + 1)) := by
    intro n
    induction n with
    | zero => simp [(A.natNeEval2 ℓ).T.rel_eq_zero_of_le le_rfl]
    | succ n ih => rw [Finset.sum_range_succ, ← ih,
                     (A.natNeEval2 ℓ).T.rel_add (anti (Nat.le_succ n)) (anti (Nat.zero_le n))]
  have step : ∀ i < r, ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * max
      (FMS.rank U - FMS.rank (Z i)) 0) ≤
      (A.natNeEval2 ℓ).T.rel (W i) (W (i + 1)) := by
    intro i hi
    have hle : X ⊔ subAux_170 A ℓ a (i + 1) ≤ X ⊔ subAux_170 A ℓ a i :=
      sup_le_sup_left (existsEqAddOfLePowAddLe a (Nat.le_succ i)) _
    have e : W (i + 1) = W i ⊓ (X ⊔ subAux_170 A ℓ a (i + 1)) := by
      simp only [W]
      rw [inf_assoc, inf_eq_right.2 hle]
    rw [e, (A.natNeEval2 ℓ).T.rel_inf]
    refine (eNNRealLeRel_8 a ha Z i U).trans ((A.natNeEval2 ℓ).T.relBd11 (inf_le_inf_left _ le_sup_right) ?_)
    exact sup_le (addBound_116 a hZImpl hi) le_sup_right
  have last : W r = V ⊓ X := by
    simp only [W]
    have h : subAux_170 A ℓ a r ≤ X := le_sup_right
    rw [sup_eq_left.2 h]
  have top : (A.natNeEval2 ℓ).T.rel (W 0) (W r) = (A.natNeEval2 ℓ).T.rel (W 0) X := by
    refine (A.natNeEval2 ℓ).T.rel3 ?_
    rw [last, ← inf_assoc, inf_eq_left.2 (inf_le_left : W 0 ≤ V)]
  have hvAux : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / A.dim :=
    div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_dim)
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hvAux (le_max_right _ _)]
  calc _ ≤ ∑ i ∈ Finset.range r, (A.natNeEval2 ℓ).T.rel (W i) (W (i + 1)) :=
        Finset.sum_le_sum fun i hi => step i (Finset.mem_range.1 hi)
    _ = (A.natNeEval2 ℓ).T.rel (W 0) X := (chain r).symm.trans top
    _ ≤ _ := (A.natNeEval2 ℓ).T.relBd3 inf_le_left X
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace ArithAllDegreesFormCond_73
variable {A : SmMask}
/-- 由整数约束推出和式的上界。 -/
theorem supportMonomialLeLog {s : A.psIdl} {Q : ℕ} (hQ : 0 < Q) (hs : house (s : A.F) ≤ Q) (j : ℕ)
    (i : Fin (j + 1)) :
    localHeight (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1) () i) ≤ j * Real.log Q := by
  have hQ1Aux : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have listHeightLog_2 : house ((Q : A.psIdl) : A.F) = Q := by
    rw [show ((Q : A.psIdl) : A.F) = ((Q : ℤ) : A.F) by push_cast; rfl, house_intCast]
    simp
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have key : house ((BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1) () i : A.psIdl) : A.F) ≤ (Q : ℝ) ^ j := by
    simp only [BinFm.monomialRow, map_mul, map_pow]
    calc house ((s : A.F) ^ (i : ℕ) * ((Q : A.psIdl) : A.F) ^ (j + 1 - 1 - i))
        ≤ house (s : A.F) ^ (i : ℕ) * house ((Q : A.psIdl) : A.F) ^ (j + 1 - 1 - i) :=
          (house_mul_le _ _).trans (mul_le_mul (house_pow _ _).le (house_pow _ _).le
            (house_nonneg _) (pow_nonneg (house_nonneg _) _))
      _ ≤ (Q : ℝ) ^ (i : ℕ) * (Q : ℝ) ^ (j - i) := by
          rw [listHeightLog_2, show j + 1 - 1 - (i : ℕ) = j - i by omega]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (house_nonneg _) hs _) (by positivity)
      _ = (Q : ℝ) ^ j := by rw [← pow_add, Nat.add_sub_cancel' hi]
  rw [localHeight, ← Real.log_pow]
  exact Real.log_le_log (by positivity) (max_le (one_le_pow₀ hQ1Aux) key)
/-- 由Matrix.map_mul推出乘积恒等式。 -/
theorem mulEq_230 {ι κ μ : Type} [Fintype κ] (a : Matrix μ κ A.psIdl) (b : Matrix κ ι A.psIdl) :
    mvPolyFractionRing (a * b) = mvPolyFractionRing a * mvPolyFractionRing b :=
  Matrix.map_mul
/-- 用外延性验证mvPolyFractionRing恒等式。 -/
theorem matrixEq_108 {ι κ : Type} (t : Matrix κ ι ℤ) : mvPolyFractionRing (matZ A.psIdl t) = matZ A.F t := by
  ext k i
  simp [matZ, mvPolyFractionRing]
/-- 用外延性验证BinFm.monomialRow恒等式。 -/
theorem supportMonomialEq_17 (e : ℕ) : BinFm.monomialRow ((0 : A.psIdl), (1 : A.psIdl)) e =
    matZ A.psIdl (BinFm.monomialRow ((0 : ℤ), (1 : ℤ)) e) := by
  ext k i
  simp [BinFm.monomialRow, matZ]
/-- 由线性关系推出A.B.grpPrimes的上界。 -/
theorem submSystemBound_5 (homMove : IsCoprimeMatrixCond) (himageA : ArFm28 A) {q : Nat.Primes} {n : A.X q}
    (matrixCond_91 : A.B.MatrixCond_4 q n) {s : A.psIdl} {Q j : ℕ} (hc : IsCoprime s (Q : A.psIdl))
    (S : A.M.Sub (Fin (j + 1)))
    (hfin : A.B.relGrpOver_4 q (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1)) S ≠ ∞) :
    A.B.grpPrimes q S n ≤ A.B.grpPrimes q (S ⊓ SMS.Sub.comap (mvPolyFractionRing (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1)))
        (⊥ : A.M.Sub Unit)) n +
      A.B.grpPrimes q (S.map (mvPolyFractionRing (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1))) : A.M.Sub Unit) n +
      (A.B.relGrpOver_4 q (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1)) S).toReal := by
  obtain ⟨m, m', hm⟩ := homMove A.psIdl s Q hc
  obtain ⟨hinv, htRank, -⟩ := hm (j + 1)
  set e₀ : Matrix Unit (Fin (j + 1)) ℤ := BinFm.monomialRow ((0 : ℤ), (1 : ℤ)) (j + 1)
  set t := BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1)
  set S₁ : A.M.Sub (Fin (j + 1)) := S.map (mvPolyFractionRing (m (j + 1)))
  have ht' : t = matZ A.psIdl e₀ * m (j + 1) := by rw [htRank, supportMonomialEq_17]
  have hfieldCore : mvPolyFractionRing t = matZ A.F e₀ * mvPolyFractionRing (m (j + 1)) := by
    rw [ht', mulEq_230, matrixEq_108]
  have himage : (S.map (mvPolyFractionRing t) : A.M.Sub Unit) = S₁.map (matZ A.F e₀) := by
    rw [hfieldCore, SMS.Sub.hIdL]
  have hSubmSystemEq_2 : (S ⊓ SMS.Sub.comap (mvPolyFractionRing t) (⊥ : A.M.Sub Unit)).map (mvPolyFractionRing (m (j + 1))) =
      S₁ ⊓ SMS.Sub.comap (matZ A.F e₀) (⊥ : A.M.Sub Unit) := by
    rw [hfieldCore, ← SMS.Sub.comapEqV, SMS.Sub.comapSm2]
  have hS := himageA.1.hMulEq_2 q (m (j + 1)) (m' (j + 1)) S n hinv matrixCond_91
  have hK := himageA.1.hMulEq_2 q (m (j + 1)) (m' (j + 1))
      (S ⊓ SMS.Sub.comap (mvPolyFractionRing t) (⊥ : A.M.Sub Unit)) n
    hinv matrixCond_91
  rw [hSubmSystemEq_2] at hK
  rw [← hS, ← hK, himage]
  have hbot : A.B.realize q (⊥ : A.M.Sub Unit) = ⊥ := by rw [A.B.realize_eq_pl, (A.natNeEval2 q).subEqBot]
  have hGrpOverEq_12 : A.B.realize q (S₁ ⊓ SMS.Sub.comap (matZ A.F e₀) (⊥ : A.M.Sub Unit)) =
      A.B.realize q S₁ ⊓ SMS.Sub.comap e₀ ⊥ := by
    rw [A.B.realize_inf_comap, hbot]
  have hle : (A.B.realize q S₁).map e₀ ≤ A.B.realize q (S₁.map (matZ A.F e₀)) := by
    have h := A.B.matrixSub_2 q (matZ A.psIdl e₀) S₁
    rwa [A.B.matrixAux_101, matrixEq_108] at h
  have hopAux : A.B.op q t (A.B.realize q S) ≤ (A.B.realize q S₁).map e₀ := by
    rw [ht', A.B.op_mul, A.B.matrixAux_101]
    exact SMS.Sub.monoE _ (A.B.matrixSub_2 q _ S)
  have hrel : (A.natNeEval2 q).T.rel (A.B.realize q (S₁.map (matZ A.F e₀))) ((A.B.realize q S₁).map e₀) ≤
      A.B.relGrpOver_4 q t S := by
    rw [NumberFieldPrimesPlaceDegData.relGrpOver_4, himage]
    exact RelEdist.relBd _ _ hopAux
  have hmainA := CSys.smsBd2 e₀ (A.B.isPurerank q S₁).1 (hGrpOverEq_12 ▸ (A.B.isPurerank q _).1)
    (A.B.isPurerank q (S₁.map (matZ A.F e₀))).1 hle (ne_top_of_le_ne_top hfin hrel) n.pt.2
  simp only [NumberFieldPrimesPlaceDegData.grpPrimes]
  rw [hGrpOverEq_12]
  linarith [ENNReal.toReal_mono hfin hrel]
end ArithAllDegreesFormCond_73
open ArithAllDegreesFormCond_73 in
/-- 由多项式不等式推出该结论。 -/
theorem logInsert : ArithAllDegreesFormCond_73 := by
  intro homMove A q n s Q j S 𝔓 himageA matrixCond_91 hQ hc hs injectiveWord hq t
  obtain ⟨hNeA, hvol⟩ := himageA.2 t S (j * Real.log Q) (insert q 𝔓) injectiveWord
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg Q)) fun _ i => supportMonomialLeLog hQ hs j i
  rw [Finset.sum_insert hq] at hvol
  have hb := submSystemBound_5 homMove himageA matrixCond_91 hc S (hNeA q)
  have hlg : FMS.rank (S.map (mvPolyFractionRing t) : A.M.Sub Unit) ≤ 1 := by
    have h := FMS.strictrank.monotone (le_top : (S.map (mvPolyFractionRing t) : A.M.Sub Unit) ≤ ⊤)
    rwa [FMS.rankmass, Fintype.card_unit, Nat.cast_one, one_mul, A.mass] at h
  have hPowLeJ_5 : 0 ≤ logFinrank_6 A.F := by unfold logFinrank_6; positivity
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hb hlq
  have h2 := mul_le_of_le_one_left hPowLeJ_5 hlg
  simp only [Fintype.card_fin, Fintype.card_unit] at hvol
  simp only [degLog, logFinrank_10]
  push_cast at hvol ⊢
  nlinarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
end

/- P.M39488 -/
/- 考察剪切变换下的距离与算术次数。 -/
section
namespace Arithmetic.E.PminBigOperators
open Arithmetic.E.InlH
/-- 要求SubmInjectiveCond。 -/
def SubmCondCond_5 : Prop := SubmCondZSubm → MaxCondCardCondCond → HeightTransferSubmCond → SubmInjectiveCond
/-- 要求SubmCond_14。 -/
def SubmCondCond_10 : Prop := SubmCondZSubm → MaxCondCardCondCond → HeightTransferSubmCond → SubmCond_14
/-- 要求ArithCond_65。 -/
def SubmCondCond_19 : Prop := SubmCondZSubm → MaxCondCardCondCond → HeightTransferSubmCond → ArithCond_65
/-- 要求该结论。 -/
def SubmCondCond_24 : Prop := SubmCondZSubm → MaxCondCardCondCond → HeightTransferSubmCond → SubmCond_14 → SubmSupportMonomialCond
/-- 要求SubmCond_18。 -/
def SubmCondCond_13 : Prop := SubmCondZSubm → MaxCondCardCondCond → HeightTransferSubmCond → SubmCond_14 → SubmCond_18
/-- 要求SubmPrimesCond。 -/
def SubmCondCond_4 : Prop := SubmCondZSubm → MaxCondCardCondCond → HeightTransferSubmCond → SubmCond_14 → SubmSupportMonomialCond → SubmCond_18 → SubmPrimesCond
/-- 要求该结论。 -/
def SubmCondCond_18 : Prop := SubmCondZSubm → MaxCondCardCondCond → HeightTransferSubmCond → NumberFieldFinrankCond_14
/-- 要求SubmPminCond。 -/
def SubmCondCond_3 : Prop := SubmCondZSubm → MaxCondCardCondCond → HeightTransferSubmCond → SubmCond_14 → SubmSupportMonomialCond → SubmPminCond
/-- 要求SubmLocCond_3。 -/
def SubmCondCond_6 : Prop := SubmCondZSubm → MaxCondCardCondCond → HeightTransferSubmCond → SubmCond_14 → SubmSupportMonomialCond → SubmCond_18 → ArithCond_65 →
    NumberFieldFinrankCond_14 → SubmPminCond → SubmLocCond_3
/-- 要求该结论。 -/
def ArithCond_112 : Prop := SubmCondZSubm → MaxCondCardCondCond → HeightTransferSubmCond → SubmCondCond → SubmContainsSpecialLinear
end Arithmetic.E.PminBigOperators
end

/- P.M55892 -/
/- 考察剪切变换下的距离与算术次数。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperators.WinWt.SubmPrimesCond
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.PminBigOperators
/-- 由多项式不等式推出距离的上界。 -/
theorem geodesicPt {L : Type} [CRL L] (v : GeoPlace L) (x0 x1 z : L2F L) (m : ℝ≥0) (X c : ℝ)
    (hClosedBallMembership : radius x0.negShift = X) (hX1 : radius x1.negShift = X) (hz : dist z x0 ≤ 2)
    (hb : (m : ℝ) * (X ^ 2 - 2 * X) - c ≤ v.b x1 (v.isUnitIffEval (m • z))) :
    dist (v.isUnitIffEval (m • x0)) (v.isUnitIffEval (m • x1)) ≤ 2 * m + √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
  have xNeZeroIsHomogeneousXNotMem : 0 ≤ X := hClosedBallMembership ▸ valNN _
  have m0 : (0 : ℝ) ≤ m := m.2
  have opTgt : dist (v.isUnitIffEval (m • x0)) (v.isUnitIffEval (m • z)) ≤ 2 * m := by
    refine (v.intgIdL _ _).1.trans ?_
    rw [L2F.eqNeSimpEq, L2F.eqNeSimpEq, RMA.distE]
    have h : dist x0.negShift z.negShift ≤ 2 := (L2F.distBd2 v.totalRank_eq_one x0 z).trans
        ((dist_comm x0 z).le.trans hz)
    nlinarith
  have e0 : dist (v.isUnitIffEval (m • x0)) L2Pt.o = m * X := by
    rw [v.dist5, L2F.eqNeSimpEq, RMA.val3, hClosedBallMembership]
  have ho : dist (v.isUnitIffEval (m • z)) L2Pt.o ≤ m * (X + 2) := by
    linarith [dist_triangle (v.isUnitIffEval (m • z)) (v.isUnitIffEval (m • x0)) L2Pt.o,
        dist_comm (v.isUnitIffEval (m • z)) (v.isUnitIffEval (m • x0))]
  have hvol := (v.intgIdL (m • z) (m • z)).2.1
  have limTop := (v.matEqDist (m • x1) (m • z)).2 _ hvol
  have bs : v.b (m • x1) (v.isUnitIffEval (m • z)) = m * v.b x1 (v.isUnitIffEval (m • z)) := by
    have h := v.natAbsEqMul m 0 x1 (v.isUnitIffEval (m • z))
    rwa [L2F.natAbsEqX] at h
  rw [bs, L2F.eqNeSimpEq, RMA.val3, hX1] at limTop
  have d0 := dist_nonneg (x := v.isUnitIffEval (m • z)) (y := L2Pt.o)
  have sq : dist (v.isUnitIffEval (m • z)) L2Pt.o ^ 2 ≤ (m * (X + 2)) ^ 2 := pow_le_pow_left₀ d0 ho 2
  have key : dist (v.isUnitIffEval (m • z)) (v.isUnitIffEval (m • x1)) ≤ √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    nlinarith [mul_le_mul_of_nonneg_left hb m0]
  linarith [dist_triangle (v.isUnitIffEval (m • x0)) (v.isUnitIffEval (m • z)) (v.isUnitIffEval (m • x1))]
/-- 清分母后证明SubmPrimesCond。 -/
theorem kposIsCoprimeZeroLeft (oneInfty2 : SubmCond_14) (onePtD : SubmSupportMonomialCond) (submCond_69 : SubmCond_18) : SubmPrimesCond := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S hy hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have valuationBound_17 : F.SrLam (0, 1) := ⟨isCoprime_zero_left.2 isUnit_one, one_ne_zero, fun v h => by
    have := hN v; rw [mul_one] at h; omega⟩
  have hAlgebraicClosureEq_2 := oneInfty2 F (0, 1) valuationBound_17
  obtain ⟨τ₀, nonneg, sum, law⟩ := S.hA.stepBd2 F.E (by simpa [atTopElim] using hAlgebraicClosureEq_2)
  have hCardLeR : F.E.sumR = k * ρ := by simp [BinFm.Data.sumR, F.range]
  refine ⟨τ₀, nonneg, fun t => (sum t).trans (le_of_eq ?_), fun ℓ u hu => ?_⟩
  · have hD : ∀ v, d.D (F.E.z v) = d.D y := fun v => by rw [F.lab]; exact d.actAbsEq _ hy
    simp only [hD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hCardLeR, F.diteEqLeftConstEq,
        SeparatedFamily.suppLeUniv]
    push_cast
    ring
  dsimp only
  have hIsCoprimeOneRightEq : F.SrLam ((u : ℤ), 1) := ⟨isCoprime_one_right, one_ne_zero, fun v h => by
    have := hN v; rw [mul_one] at h; omega⟩
  have hKposAux := oneInfty2 F ((u : ℤ), 1) hIsCoprimeOneRightEq
  obtain ⟨powMemSubm_2, isIntegralAux_15, -, -⟩ := onePtD F S (0, 1) hy valuationBound_17
  obtain ⟨z, sr8, -, totalDegreeEqElim, isIntegralAux⟩ := TransIsLtOne.exAlgRange d powMemSubm_2 ((k : ℝ≥0)⁻¹)
  have hSupportMonomialEqBy : BinFm.IntStep z (ρ + 1) := by
    have h := isIntegralAux _ isIntegralAux_15
    have e : ((((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * ρ : ℕ) : ℝ)) = ρ := by
      push_cast; field_simp
    rwa [e, Nat.ceil_natCast] at h
  have G := law (u : ℤ) ℓ z (ρ + 1) (by exact_mod_cast hu.ne') (by simpa [atTopElim] using hKposAux) sr8 hSupportMonomialEqBy
  have addBd2 := BinFm.addBd2 A.mass F.E.toData hk 1 (by simp) (by simpa [atTopElim] using hAlgebraicClosureEq_2) k (by simp)
      (by positivity) z (ρ + 1) hSupportMonomialEqBy
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
      neg_zero,
    NNReal.coe_natCast] at addBd2
  have short := L2F.distBd2 (A.pl ℓ).totalRank_eq_one z ((k : ℝ≥0)⁻¹ • F.E.rHBd (0, 1))
  rw [L2F.eqNeSimpEq] at short
  have e0 : F.fiber (0, 1) = F.E.rHBd (0, 1) := by
    simp only [SeparatedFamily.fiber, atTopElim, Int.cast_zero, Int.cast_one]
  have e1 : F.fiber ((u : ℤ), 1) = F.E.rHBd (((u : ℤ) : ℚ), 1) := by
    simp only [SeparatedFamily.fiber, atTopElim, Int.cast_one]
  have hDistEq_12 : dist z ((k : ℝ≥0)⁻¹ • F.E.rHBd (0, 1)) ≤ 2 := by rw [← e0]; exact totalDegreeEqElim
  have ContainsSpecialLinearPtsCond : 0 ≤ radius (F.E.rHBd (0, 1)).negShift := valNN _
  have hQ : radius (F.E.rHBd (0, 1)).negShift ^ 2 / k - 2 * radius (F.E.rHBd (0, 1)).negShift ≤
      (F.E.h A.mass).matUnder 1 z (ρ + 1) - z.mom1 * ∑ v, (F.E.z v).mom1 := by
    nlinarith [addBd2, mul_le_mul_of_nonneg_right (short.trans hDistEq_12) ContainsSpecialLinearPtsCond]
  rw [Nat.cast_add, Nat.cast_one] at G
  set m : ℝ≥0 := ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ≥0) with hm
  have mm : (m : ℝ) = ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ) := by
    rw [hm, NNReal.coe_natCast]
  have hb : (m : ℝ) * ((radius (F.fiber (0, 1)).negShift / k) ^ 2 - 2 * (radius (F.fiber (0, 1)).negShift / k)) -
      2 * ((ρ : ℝ) + 1) * τ₀ ℓ / k ≤ (A.pl ℓ).b ((k : ℝ≥0)⁻¹ • F.fiber ((u : ℤ), 1))
          ((A.pl ℓ).isUnitIffEval (m • z)) := by
    have h := (A.pl ℓ).natAbsEqMul (k : ℝ≥0)⁻¹ 0 (F.fiber ((u : ℤ), 1)) ((A.pl ℓ).isUnitIffEval (m • z))
    rw [L2F.natAbsEqX, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, e0, e1]
    have hm1 := mul_le_mul_of_nonneg_left hQ m.2
    rw [← mm] at G
    have hG : (m : ℝ) * (radius (F.E.rHBd (0, 1)).negShift ^ 2 / k - 2 * radius (F.E.rHBd (0, 1)).negShift) - 2 *
        ((ρ : ℝ) + 1) * τ₀ ℓ ≤
        (A.pl ℓ).b (F.E.rHBd (((u : ℤ) : ℚ), 1)) ((A.pl ℓ).isUnitIffEval (m • z)) :=
      (sub_le_sub_right hm1 (2 * ((ρ : ℝ) + 1) * τ₀ ℓ)).trans G
    have := mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have hClosedBallMembership : radius ((k : ℝ≥0)⁻¹ • F.fiber (0, 1)).negShift = radius (F.fiber (0, 1)).negShift / k := by
    rw [L2F.eqNeSimpEq, RMA.val3, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX1 : radius ((k : ℝ≥0)⁻¹ • F.fiber ((u : ℤ), 1)).negShift = radius (F.fiber (0, 1)).negShift / k := by
    rw [L2F.eqNeSimpEq, RMA.val3, submCond_69 F _ _ hIsCoprimeOneRightEq valuationBound_17, NNReal.coe_inv, NNReal.coe_natCast,
        inv_mul_eq_div]
  refine (geodesicPt (A.pl ℓ) _ _ z m _ _ hClosedBallMembership hX1 totalDegreeEqElim hb).trans (le_of_eq ?_)
  congr 2
  ring
/-- 由oneInfty2推出SubmCondCond_4。 -/
theorem arithFilter_7 : SubmCondCond_4 := fun _ _ _ oneInfty2 onePtD submCond_69 => kposIsCoprimeZeroLeft oneInfty2 onePtD submCond_69
end Arithmetic.E.PminBigOperators.WinWt.SubmPrimesCond
end
end

/- P.M07680 -/
/- 考察剪切变换下的距离与算术次数。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperators.WinWt.SubmPminCond
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.PminBigOperators
/-- 改写后证明和式恒等式。 -/
theorem sumEqMul_6 {A : AGG} (d : ArakDeg A) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16}
    {α γ : σ}
    {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : SeparatedFamily Z α γ y ρ k N H π') :
    ∑ v, d.D (F.E.z v) = k * d.D y := by
  have h : ∀ v, d.D (F.E.z v) = d.D y := by
    intro v
    have e := d.actAbsEq (F.g v)⁻¹ (F.E.fin v)
    rw [F.lab v] at e ⊢
    have back : A.toGsGeo.actFil (F.g v)⁻¹ (F.g v • y) = y := inv_smul_smul (F.g v) y
    rw [back] at e
    exact e.symm
  simp [h]
/-- 化简后证明F.E.sumR恒等式。 -/
theorem mulEq_120 {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ}
    {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : SeparatedFamily Z α γ y ρ k N H π') :
    (F.E.sumR : ℝ) = k * ρ := by
  show ((∑ v, F.E.R v : ℕ) : ℝ) = _
  simp [F.range]
/-- 由线性关系推出SubmCondCond_3。 -/
theorem completionEqGoodReduction : SubmCondCond_3 := by
  intro _hV hW fibreAux_2 backAux_2 hPresheafEq_2
  obtain ⟨-, -, -, -, -, -, -, -, -, primesCard, -, -, filterLeDivIff, filterPrimes_3, -⟩ := hW
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s T hok hH hT
  obtain ⟨-, hs2Core, elimNode⟩ := hok
  obtain ⟨evalA2, hEvalCompletionEq_2, hEvalCompletionEq, completionE⟩ := S.hA.goodReduction F.E
  have hCardLeR : (F.E.sumR : ℝ) = k * ρ := mulEq_120 F
  have hsum : ∀ t : Finset Nat.Primes, ∑ P ∈ t, evalA2 P * Real.log (P : ℕ) ≤
      2 * ((k : ℝ) * ρ) * F.suppLeUniv S := by
    intro t
    refine (hEvalCompletionEq t).trans (le_of_eq ?_)
    rw [hCardLeR, sumEqMul_6 d F, F.diteEqLeftConstEq]
    unfold SeparatedFamily.suppLeUniv
    ring
  have m1 := filterLeDivIff S evalA2 (2 * ((k : ℝ) * ρ) * F.suppLeUniv S) S.η hEvalCompletionEq_2 S.hValuePos_2 hsum
  have hM : ((max s.1.natAbs s.2.natAbs : ℕ) : ℝ) = Real.exp (ht s) := by
    unfold ht
    rw [Real.exp_log]
    exact Nat.cast_pos.2 (lt_of_lt_of_le (Int.natAbs_pos.2 hs2Core) (le_max_right _ _))
  have habs : ∀ x : ℤ, x.natAbs ≤ max s.1.natAbs s.2.natAbs → |(x : ℝ)| ≤ Real.exp (ht s) := by
    intro x hx
    have c : ((x.natAbs : ℕ) : ℝ) ≤ ((max s.1.natAbs s.2.natAbs : ℕ) : ℝ) := Nat.cast_le.2 hx
    rw [Nat.cast_natAbs] at c
    rw [← hM, ← Int.cast_abs]
    exact c
  have diffExp : 0 ≤ Real.log ((H : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg H : (0 : ℝ) ≤ H)])
  have e1 := habs s.1 (le_max_left _ _)
  have e2 := habs s.2 (le_max_right _ _)
  have hb2 : |(s.2 : ℝ)| ≤ Real.exp T := e2.trans (Real.exp_le_exp.2 (by linarith))
  have hbv : ∀ v, |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp T := by
    intro v
    have aevalAux_81 : |((N v : ℤ) : ℝ)| ≤ H := by
      rw [← Int.cast_abs]
      exact_mod_cast F.le v
    have hm : |((N v : ℤ) : ℝ) * s.2| ≤ H * Real.exp (ht s) := by
      rw [abs_mul]
      exact mul_le_mul aevalAux_81 e2 (abs_nonneg _) (Nat.cast_nonneg _)
    have hsub : |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp (ht s) + H * Real.exp (ht s) := by
      push_cast
      have a1 := le_abs_self (s.1 : ℝ)
      have a2 := neg_abs_le (s.1 : ℝ)
      have a3 := le_abs_self (((N v : ℤ) : ℝ) * s.2)
      have a4A := neg_abs_le (((N v : ℤ) : ℝ) * s.2)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    calc |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp (ht s) + H * Real.exp (ht s) := hsub
      _ = Real.exp (Real.log ((H : ℝ) + 1) + ht s) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
        ring
      _ ≤ Real.exp T := Real.exp_le_exp.2 (by linarith)
  have prodEqMul := filterPrimes_3 S s.2 T hs2Core (by push_cast; exact hb2)
  have maxLeMaxRightMap := primesCard S (Finset.univ : Finset (Fin k)) (2 * T)
    (fun v P => ¬ ((P : ℕ) : ℤ) ∣ (s.1 - N v * s.2) ∧
        IsUnit ((s.1 - N v * s.2 : ℤ) : ZMod ((P : ℕ) ^ n)))
    (fun v _ => filterPrimes_3 S (s.1 - N v * s.2) T (sub_ne_zero.2 (elimNode v))
        (by push_cast at hbv ⊢; exact hbv v))
  obtain ⟨B1A, c1, h1⟩ := m1
  obtain ⟨B2Core, c2, h2⟩ := prodEqMul
  obtain ⟨MatrixDetCond, c3A, h3⟩ := maxLeMaxRightMap
  refine ⟨B1A ∪ B2Core ∪ MatrixDetCond, ?_, ?_⟩
  · have u1 := Finset.card_union_le (B1A ∪ B2Core) MatrixDetCond
    have primrecGtUnpair := Finset.card_union_le B1A B2Core
    have hc : ((B1A ∪ B2Core ∪ MatrixDetCond).card : ℝ) ≤ B1A.card + B2Core.card + MatrixDetCond.card := by
      have : (B1A ∪ B2Core ∪ MatrixDetCond).card ≤ B1A.card + B2Core.card + MatrixDetCond.card := by omega
      exact_mod_cast this
    simp only [Finset.card_univ, Fintype.card_fin] at c3A
    calc ((B1A ∪ B2Core ∪ MatrixDetCond).card : ℝ) ≤ B1A.card + B2Core.card + MatrixDetCond.card := hc
      _ ≤ 2 * (2 * ((k : ℝ) * ρ) * F.suppLeUniv S) / S.η + 2 * T + k * (2 * T) := by linarith
      _ = _ := by ring
  · intro P hP hB
    simp only [Finset.mem_union, not_or] at hB
    obtain ⟨⟨hB1, hB2⟩, frameAux_3⟩ := hB
    have q1A : evalA2 P ≤ S.η := h1 P hP hB1
    obtain ⟨q2A, -⟩ := h2 P hP hB2
    have q3A := h3 P hP frameAux_3
    have hP2 : ((s.2 : ℤ) : ZMod (P : ℕ)) ≠ 0 :=
        fun e => q2A ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
    have hP1 : ∀ v, ((s.1 - N v * s.2 : ℤ) : ZMod (P : ℕ)) ≠ 0 := fun v e =>
      (q3A v (Finset.mem_univ _)).1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
    have hp : 2 * (H : ℤ) < ((P : ℕ) : ℤ) := by
      have := (S.hP P hP).1
      omega
    have hinj : Function.Injective (fun v => (N v : ZMod (P : ℕ))) := by
      intro v w e
      have e' : ((N v : ℤ) : ZMod (P : ℕ)) = ((N w : ℤ) : ZMod (P : ℕ)) := e
      have hd : ((P : ℕ) : ℤ) ∣ N w - N v := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e'
      obtain ⟨a1, a2⟩ := abs_le.1 (F.le v)
      obtain ⟨b1A, b2A⟩ := abs_le.1 (F.le w)
      have hlt : |N w - N v| < ((P : ℕ) : ℤ) := abs_lt.2 ⟨by omega, by omega⟩
      exact F.inj (Int.eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd hd hlt)).symm
    have opTgt := PrimesMass.distRes F.E F.exIsFac P (b := 4 * ((k : ℝ) * ρ) * S.η)
      (fun E' red off => ((completionE P E' red).2 s off).trans (by
        rw [hCardLeR]
        exact mul_le_mul_of_nonneg_left q1A (by positivity))) hinj hP2 hP1
    exact ⟨q2A, hinj, hP1, Real.le_sqrt_of_sq_le opTgt⟩
end Arithmetic.E.PminBigOperators.WinWt.SubmPminCond
end
end

/- P.M11380 -/
/- 考察剪切变换下的距离与算术次数。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperators.WinWt.SubmLocCond_3
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.PminBigOperators
/-- 改写后证明EsCore。 -/
theorem sEval (resAux_25 : NeZeroSubmCond_5) (resAux_22 : NeZeroSubmCond_4) (submCond_68 : SubmCond_29) (hCA : NumberFieldFinrankCond_14)
    {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F}
    {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : SeparatedFamily Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n)
    (s : ℤ × ℤ)
    (a : σ × Fin n → ℝ≥0) (e p : ℝ) (P : Nat.Primes) (hP : P ∈ S.W)
    (hn : 0 < n) (hαγ : α ≠ γ) (hk : 0 < k) (hAddLePmin : 2 * k + 8 ≤ S.pmin)
    (hint : SubMem (fun j => a (α, j)) (fun j => a (γ, j)))
    (subgroupEquiv_26 : ∀ (g : APF.Ultralimits.sgEquiv) E, ZModCond ((P : ℕ) ^ n) (submAux_21 g Z) E p →
        dist (A.reduceFil P (g • y)) (S.ζ P E a) ≤ e)
    (hnd : ¬ ((P : ℕ) : ℤ) ∣ s.2) (hinj : Function.Injective (fun v => (N v : ZMod P)))
    (hred : dist (A.reduceFil P (F.fiber s)) (evalE7 (K := AlgebraicClosure (ZMod P)) P
        (fun v => oneCl (N v : ZMod P))
        (fun v => A.reduceFil P (F.E.z v)) (oneCl ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η))
    (E : σ → MSS → ZMod ((P : ℕ) ^ n)) (hE : ZModCond ((P : ℕ) ^ n) Z E (p - π')) :
    let EsCore := Function.update E α fun ω =>
        (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω + (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω
    let r := radius (S.ζ P E a)
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := eNNRealLeMetric n S.κ (fun j => a (α, j)) - eNNRealLeMetric n S.κ (fun j => a (γ, j)) + S.hLamNonneg k
        (∑ x, (a x : ℝ))
    k * r ^ 2 - μ - δ * r ≤ cPair (A.reduceFil P (F.fiber s)) (S.ζ P EsCore a) ∧
      dist ((k : ℝ≥0)⁻¹ • A.reduceFil P (F.fiber s)) (S.ζ P EsCore a) ≤ δ / k + √(2 * μ / k) ∧
      radius (A.reduceFil P (F.fiber s)) ≤ k * r + δ := by
  have hu : ∀ v, dist (A.reduceFil P (F.E.z v))
      (S.ζ P (Function.update E α fun ω => E α ω + (N v : ZMod ((P : ℕ) ^ n)) * E γ ω) a) ≤ e := by
    intro v
    have h1 := resAux_25 ((P : ℕ) ^ n) Z E (p - π') α γ 1 (N v) hE hαγ
        (by rw [Int.cast_one]; exact isUnit_one)
    have h2 := resAux_22 ((P : ℕ) ^ n) _ (submAux_21 (F.g v) Z) _ (p - π') π' h1 (submCond_68 _ _ _ (F.off v))
    rw [sub_add_cancel] at h2
    have h3 := subgroupEquiv_26 (F.g v) _ h2
    simp only [Int.cast_one, one_mul] at h3
    rw [F.lab v]
    exact h3
  exact hCA (P : ℕ) (A.res P) n (S.ζ P) S.κ S.κ₁ S.lam α γ a k (S.hLamNonneg k (∑ x, (a x : ℝ))) e
    (√(4 * (k * ρ) * S.η)) E N s.1 s.2 (fun v => A.reduceFil P (F.E.z v)) (A.reduceFil P (F.fiber s))
    (S.lam3 P hP) (S.cbA P hP α γ a k hαγ hint hAddLePmin) hn hαγ hk hE.1 hinj hnd hu hred
/-- 改写后证明IsUnit。 -/
theorem isUnitZMod_2 (P : Nat.Primes) (n : ℕ) (b : ℤ) (h : ¬ ((P : ℕ) : ℤ) ∣ b) :
    IsUnit ((b : ℤ) : ZMod ((P : ℕ) ^ n)) := by
  have hp : Prime ((P : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp P.2
  have hc : IsCoprime (((P : ℕ) : ℤ) ^ n) b := (hp.coprime_iff_not_dvd.2 h).pow_left
  obtain ⟨u, v, huv⟩ := hc
  have h' := congrArg (Int.cast : ℤ → ZMod ((P : ℕ) ^ n)) huv
  push_cast at h'
  have h0 : ((P : ℕ) : ZMod ((P : ℕ) ^ n)) ^ n = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [h0, mul_zero, zero_add] at h'
  exact ⟨⟨_, _, (mul_comm _ _).trans h', h'⟩, rfl⟩
/-- 改写后证明SubmCondCond_6。 -/
theorem arithFilter_6 : SubmCondCond_6 := by
  intro hV hW hR _ _ _ _ hCA injectiveAlgebraMap_26
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, resAux_22, -, -, resAux_25, hRes_10, -,
      submCond_68, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, -, hRes_9, -, hRes_7, -⟩ := hW
  obtain ⟨-, -, -, -, -, transferAux_6, -, -, -, transferAux_5, -, -, transferAux_7, -⟩ := hR
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s a e p m T hn hαγ hLoc _ hrep hint hk hpmAux epAux_3 hT
  obtain ⟨hAddLePmin, hLogEqLogLeLog_2⟩ := hpmAux
  intro δ μ m'
  have h1 := transferAux_7 S Z (fun P E => S.ζ P E a) y e p m hrep (transferAux_5 S a).1 hLoc
  have h2 := injectiveAlgebraMap_26 F S s T epAux_3 hLogEqLogLeLog_2 hT
  obtain ⟨B, hB, hgood⟩ := hRes_9 S _ _ _ _ h1 h2
  have hB' : (B.card : ℝ) ≤ m' := hB.trans (add_assoc _ _ _).symm.le
  refine ⟨⟨B, hB', fun P hP logHt8 E' hEImpl => ?_⟩, fun m'' hF hcard => ?_⟩
  · obtain ⟨subgroupEquiv_26, hnd, hinj, -, hred⟩ := hgood P hP logHt8
    obtain ⟨E, hE, rfl⟩ := hRes_10 _ Z E' (p - π') α γ s.2 s.1 hαγ
        (isUnitZMod_2 P n s.2 hnd) hEImpl
    have hc := sEval resAux_25 resAux_22 submCond_68 hCA F S s a e p P hP hn hαγ hk hAddLePmin hint subgroupEquiv_26 hnd hinj
        hred E hE
    dsimp only at hc
    show dist (A.reduceFil P ((k : ℝ≥0)⁻¹ • F.fiber s)) _ ≤ _
    rw [AGG.resE]
    exact hc.2.1
  · obtain ⟨P, hP, ⟨subgroupEquiv_26, hnd, hinj, -, hred⟩, E, hE⟩ :=
      hRes_7 S _ _ (hRes_9 S _ _ _ _ ⟨B, hB', hgood⟩ hF) hcard
    have hc := sEval resAux_25 resAux_22 submCond_68 hCA F S s a e p P hP hn hαγ hk hAddLePmin hint subgroupEquiv_26 hnd hinj
        hred E hE
    dsimp only at hc
    obtain ⟨c1, -, c3A⟩ := hc
    have submSpanAux_53 := (resAux_25 _ Z E (p - π') α γ s.2 s.1 hE hαγ (isUnitZMod_2 P n s.2 hnd)).1
    obtain ⟨EsCore, hUpdate_14⟩ : ∃ EsCore, EsCore = Function.update E α fun ω =>
      (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω + (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω := ⟨_, rfl⟩
    rw [← hUpdate_14] at submSpanAux_53 c1
    have hr : radius (S.ζ P E a) = valLtOne S a 0 := (transferAux_6 S P E a a hP hE.1).2.1
    have hrs := (transferAux_6 S P _ a a hP submSpanAux_53).2.1
    have spanUniv_33 := (S.lam3 P hP).mean _ a submSpanAux_53
    have hip := L2F.matE23 (L := (A.res P).M.Sub Unit) (A.res P).mass (A.reduceFil P (F.fiber s))
        (S.ζ P EsCore a)
    rw [spanUniv_33, mul_zero, sub_zero] at hip
    have e2 : radius (A.reduceFil P (F.fiber s)).negShift = radius (F.fiber s).negShift := by
      rw [← ResGeo.Lift.res6, AGG.res3]
    rw [hr] at c1 c3A
    refine ⟨c1.trans ?_, (L2F.rBd2 (L := A.M.Sub Unit) A.mass _).trans ?_⟩
    · rw [← hip, ← e2, ← hrs]
      refine (le_abs_self _).trans ((matLeMul _ _).trans ?_)
      exact mul_le_mul_of_nonneg_left (L2F.rBd2 (L := (A.res P).M.Sub Unit) (A.res P).mass _)
          (valNN _)
    · rw [← AGG.res3 P (F.fiber s)]
      exact c3A
end Arithmetic.E.PminBigOperators.WinWt.SubmLocCond_3
end
end
