import Conjectures.Goldbach.AlreadFieldsFixed.WittUnitsAndDerivatives
import Conjectures.Goldbach.AlreadFieldsFixed.FractionalIdealCovers
import Conjectures.Goldbach.AlreadFieldsFixed.EliminationCoefficients
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldGeometry2

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 把覆盖的求值与有限素位的赋值比较，汇总分式理想产生的误差。 -/

/- P.M06278 -/
/- 在正特征下逐步消去多项式变量。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.V.DegreeOneTransfer Arithmetic.V.EffectiveForm.MatFld
open Arithmetic.V.DegreeOneTransfer.MemMulMemMulInductionOnTheory
open Arithmetic.submoduleMatrix.ConstSaturation in
/-- 由denNum推出该结论。 -/
private theorem denNumHjDep : BallEtaleSizedIteratesData :=
  denNum (primeCharP_10 arithmeticSubmodMatrix_11 castPosOut_2 systemAux hjDep
    denNum_5 arithmeticSubmodMatrix_12 denNum_6 denNum_3 denNum_4 denNum_7)
    primeCharP_9 primeCharP_8 primeCharP_2 clear
/-- 用归纳法证明SubmodDenCond。 -/
private theorem denNum_12 (hGGIndepHspanHsize : BallEtaleSizedIteratesData) {n : ℕ} (N : ℕ) (hn : 0 < n) (k κ a b : ℕ)
    (hb : b = a * (N + κ + 2 * k + 1) + 1) (p : ℕ) [Fact p.Prime] (K α β σ : Type) [Field K]
    [CharP K p] [Finite α] [Finite β] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K))
    (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ) (hden : den.totalDegree ≤ N)
    (hnum : ∀ l, (num l).totalDegree ≤ N) (hEq34 : aevalEqInl p K n (β := β) den ≠ 0)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (hfam : MvPDen p K n den num e u τ γ κ k) :
    SubmodDenCond p K n den num e u τ (a * γ + t₀ * (((n * N + N + 1) * 1 : ℕ) : ℝ)) a a κ
      (n * (b - 1) + n + a) (b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have hb1 : 1 ≤ b := by omega
  have hab : ∀ x : ℕ, x ≤ N + κ + 2 * k + 1 → a * x ≤ b := fun x hx =>
    hb ▸ (Nat.mul_le_mul_left a hx).trans (Nat.le_succ _)
  classical
  obtain ⟨m, P, R, A, h, hPR, listHeightLog, hhom, hY⟩ := hfam
  obtain ⟨hPull_12, -, -, hdiscAux_3, -⟩ := hGGIndepHspanHsize p K n
  obtain ⟨T, hCoeffNormDen_2, cofNorm, hNatDegreeEq_2, hCoeffNormDen⟩ := hPull_12 α β den num N 1 hn one_pos hden hnum hEq34
  set k' : ℕ := b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1 with hk'
  set D := aevalEqInl p K n (β := β) den with den12
  set H : MatCoeffCarrier K n (α ⊕ β) := grpOver p _ K (rename (fun s => Sum.inl (e s)) h) with hP3
  set sm41 : MatCoeffCarrier K n (α ⊕ β) := aevalEqInl_2 p K n (β := β) u with hxb
  have ht₀ : 0 ≤ t₀ := (hτ (.inl u)).1.trans (hτ (.inl u)).2
  have honeA : ∀ l : α ⊕ β, 0 ≤ (1 : α ⊕ β → ℝ) l ∧ (1 : α ⊕ β → ℝ) l ≤ 1 :=
      fun _ => ⟨zero_le_one, le_rfl⟩
  have hD : D ∈ smDep p (fun _ : α ⊕ β => n) K 1 N := denSubmodDep hn hden
  have hH : H ∈ smDep p (fun _ : α ⊕ β => n) K 1 κ := by
    have h1 := grpDep (p := p) (K := K) (dep := fun _ : α ⊕ β => n) (fun _ => hn)
        (hhom.rename_isHomogeneous
      (f := fun s => (Sum.inl (e s) : α ⊕ β)))
    exact depIffSupp.2 fun c hc => le_of_eq (depIffSupp2.1 h1 c hc)
  have hSubmodEqInl : sm41 ∈ smDep p (fun _ : α ⊕ β => n) K 1 1 := submodDepMembership_3 hn (Sum.inl u : α ⊕ β)
  have hXMemSubmodDep : ∀ x : MatCoeffCarrier K n α, x ∈ smDep p _ K 1 (a * k) →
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
    exact ncardAux_5 _ (prodMemSubmodDep _ fun j => (hPR (f j)).2.1)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact hNatDegreeEq_2 τ t₀ _ _ ht₀ hτ (prodMemSubmodDep _ fun j => (hPR (f j)).1)
  · have gen : ∀ f : Fin a → Fin m, ∃ B ∈ smDep p (fun _ : α ⊕ β => n) K 1 k',
        D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - sm41 ^ a * B) ∈
          sm15 p K n k' (rel p K n den num) * smDep p _ K 1 k' := by
      intro f
      refine ⟨T (∏ j, R (f j)), ncardAux_5 _ (prodMemSubmodDep _ fun j => (hPR (f j)).2.2.1), ?_⟩
      have hvan := evalCondDen_2 (den := den) (num := num) (fun j => P (f j))
          (fun j => R (f j)) sm41
        fun j => (hPR (f j)).2.2.2.2
      have hdegAux : ∏ j, P (f j) - sm41 ^ a * ∏ j, R (f j) ∈ smDep p (fun _ : α ⊕ β => n) K 1 b := by
        refine sub_mem (qMemDep (prodMemSubmodDep _ fun j => (hPR (f j)).2.1) ?_)
          (qMemDep (mulDep (powDep hSubmodEqInl a)
              (prodMemSubmodDep _ fun j => (hPR (f j)).2.2.1)) ?_)
        · exact_mod_cast hab k (by omega)
        · have := hab (1 + k) (by omega)
          have h' : ((a * (1 + k) : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast this
          push_cast at h' ⊢
          linarith [h']
      have hT := hCoeffNormDen b _ hb1 hdegAux hvan
      rw [hRelEq_5] at hT
      have sumCond_5 : T (∏ j, P (f j) - sm41 ^ a * ∏ j, R (f j)) =
          T (∏ j, P (f j)) - sm41 ^ a * T (∏ j, R (f j)) := by
        rw [map_sub, hxb, pullInl, ← map_pow, hCoeffNormDen_2]
      rw [sumCond_5] at hT
      have hmul := mulMemDep_2 hT (powDep hD (n + a))
      have heq : D ^ (n * (b - 1)) * (T (∏ j, P (f j)) - sm41 ^ a * T (∏ j, R (f j))) * D ^ (n + a) =
          D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - sm41 ^ a * T (∏ j, R (f j))) := by ring
      rw [heq] at hmul
      refine submodBound_11 _ (by rw [hk']; omega) ?_ hmul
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
    have hT := hCoeffNormDen b _ hb1 hdegAux hvan
    rw [hRelEq_5] at hT
    have realAux_52 : (D * H) ^ a = pull p K n Sum.inl
        (((mvPolyWittVector p K (aevalId p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1) * grpOver p _ K
            (rename e h)) ^ a) := by
      rw [map_pow, map_mul, (hdiscAux_3 Sum.inl Sum.inl_injective).2.2.2.1, rename_rename,
          ← denPull]
      rfl
    have hPowEq_47 : T ((D * H) ^ a) = (D * H) ^ a * D ^ (n * 1) := by
      conv_lhs => rw [← mul_one ((D * H) ^ a), realAux_52, hCoeffNormDen_2, cofNorm, ← realAux_52]
    have hTY : T (Y ^ a) = ∑ f : Fin a → Fin m,
        pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j)) := by
      rw [hLamEq, map_sum]
      exact Finset.sum_congr rfl fun f _ => hCoeffNormDen_2 _ _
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
      refine submodBound_11 _ (by rw [hk']; omega) ?_ hT
      have h1 : b + n * N * b ≤ k' := by rw [hk']; omega
      exact_mod_cast h1
    · refine Submodule.mul_mem_mul (le_sup_left (a := 𝒳) (hgen f)) ?_
      refine qMemDep (mulDep (powDep hD _)
          (hXMemSubmodDep _ (prodMemSubmodDep _ fun j => (hPR (f j)).2.2.2.1))) ?_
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
  have h4Impl : 1 ≤ S ^ 4 := by nlinarith
  rw [h9Aux]
  nlinarith
/-- 由多项式不等式推出PrimeCharPCond_23。 -/
theorem HeightResidueShortCoversData.leTransPowBound : IntermediateFieldSubmodMatrixData PrimeCharPCond_23 := by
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
  have hcastAux (c : ℕ) : (c + 2) ^ 2 ≤ arithmeticAux a c := by
    unfold arithmeticAux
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
/-- 清分母后证明该结论。 -/
theorem HeightResidueShortCoversData.hstepAeval : IntermediateFieldSubmodMatrixData NumFieldQuotOfSizeCond := by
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

/- P.M45028 -/
/- 在正特征下逐步消去多项式变量。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.V Arithmetic.V.DegreeOneTransfer
open Arithmetic.V.DegreeOneTransfer.DenCofCond Arithmetic.V.UniformlyEncardCond Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MatFld
open ResGeo (PFC)
variable {p : ℕ} [Fact p.Prime]
/-- 化简后证明幂恒等式。 -/
private lemma powEqElim {γ α R : Type} [CommRing R] (c : γ → R) (i : γ ⊕ α) (e : ℕ)
    (f : MvPolynomial (γ ⊕ α) ℤ) :
    specialize c (X i ^ e * f) = Sum.elim (fun j => C (c j)) X i ^ e * specialize c f := by
  simp [specialize]
/-- 用归纳法证明specialize的上界。 -/
private lemma monomialLeDegree {γ α R : Type} [CommRing R] (c : γ → R)
    (s : γ ⊕ α →₀ ℕ) (k : ℤ) : (specialize c (monomial s k)).totalDegree ≤ s.degree := by
  induction s using Finsupp.induction with
  | zero =>
    rw [monomial_zero', specialize, aeval_C, MvPolynomial.algebraMap_apply, totalDegree_C]
    exact Nat.zero_le _
  | single_add i e s _ _ ih =>
    rw [monomial_single_add, powEqElim, map_add, Finsupp.degree_single]
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ih)
    rcases i with j | l
    · rw [Sum.elim_inl, ← map_pow, totalDegree_C]
      exact Nat.zero_le _
    · rw [Sum.elim_inr, X_pow_eq_monomial]
      exact (totalDegree_monomial_le _ _).trans (by simp)
/-- 改写后证明specialize的上界。 -/
private lemma totalDegreeBound_8 {γ α R : Type} [CommRing R] (c : γ → R)
    (f : MvPolynomial (γ ⊕ α) ℤ) : (specialize c f).totalDegree ≤ f.totalDegree := by
  classical
  rw [f.as_sum, specialize, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  refine (monomialLeDegree c s _).trans (le_totalDegree ?_)
  rwa [← f.as_sum]
/-- 由多项式不等式推出乘积的上界。 -/
private lemma addBound_256 {a : ℕ} {G G' : ℕ → ℕ} (hG : MatIsSymmCases a G G') {n k g : ℕ} (hn : n ≤ g)
    (hk : k ≤ g) : n * k + 2 + g ≤ G' g := by
  have hcastAux : ∀ b, (b + 2) ^ 2 ≤ G b := fun b => calc
    (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      (le_trans (by norm_num : 2 ≤ 10 ^ 2) (Nat.pow_le_pow_left (by omega) 2))
    _ = arithmeticAux a b := rfl
    _ ≤ G b := hG.1.2 b
  have hidAux : id ≤ G := fun b => calc
    b ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ G b := hcastAux b
  calc n * k + 2 + g ≤ (g + 2) ^ 2 := by nlinarith [Nat.mul_le_mul hn hk]
    _ ≤ G g := hcastAux g
    _ ≤ G^[8] (G g) := Function.id_le_iterate_of_id_le hidAux 8 (G g)
    _ ≤ G' g := by rw [← Function.iterate_succ_apply]; exact hG.2 g
open Classical in
/-- 改写后证明ev等条件同时成立。 -/
private theorem subfieldEq_8 {γ σ ν ζ φ : Type} [Finite σ] [Finite ν] [Finite ζ] [Fintype φ]
    {𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ} {n k e : ℕ} {den cof : MvPolynomial (Option γ ⊕ LeadInlCarrier (σ ⊕ ν) φ) ℤ}
    {num : InrInlCarrier ζ φ → MvPolynomial (Option γ ⊕ LeadInlCarrier (σ ⊕ ν) φ) ℤ} (hn : 0 < n)
    (hW : 𝒜.W.natDegree = 1)
    (hP : XEqGetCond 𝒜 (n * k) e den cof num) {c' : Option γ → WittVector p (PFC p)}
    {c : γ → WittVector p (PFC p)} (hc : ∀ g, c' (some g) = c' none * c g) {m : ℕ}
    {A : Fin m → psIdl (PFC p) fun _ : σ => n} {R : Fin m → φ → psIdl (PFC p) fun _ : ζ => n}
    {h : MvPolynomial σ (PFC p)} (he : h.totalDegree ≤ e)
    (hvalAux : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PFC p) S] (x : Pt p (σ ⊕ ν) S)
      (Θ : WittVector p S) (β : φ → WittVector p S) (Z : φ → Pt p ζ S),
      let c' := fun g => WittVector.map (algebraMap (PFC p) S) (c g)
      (derivationAux_2 c' x 𝒜.D).coeff 0 ≠ 0 → evalDerivation c' x Θ 𝒜.W = 0 →
      (∀ f i, derivationAux_2 c' x 𝒜.D * Z f i = evalDerivation c' x Θ (𝒜.z f i)) →
      (∀ f, derivationAux_2 c' x 𝒜.D * β f = evalDerivation c' x Θ (𝒜.β f)) →
      ∃ q : Fin m → S, (∀ i f, q i = mvPolyIteratedPreimage (β f) (R i f) (Z f)) ∧
        ev (PFC p) _ (fun l => x (.inl l)) (grpOver p (fun _ : σ => n) _ h) =
          ∑ i, ev (PFC p) _ (fun l => x (.inl l)) (A i) * q i)
    (hpullImpl : InjectiveSubmodDepCond p (PFC p) n)
    {R' : Fin m → φ → MatCoeffCarrier (PFC p) n (Option ζ)} {A' : Fin m → MatCoeffCarrier (PFC p) n (Option σ)}
    (hR' : ∀ i f, ∀ (S : Type) [Field S] [Algebra (PFC p) S] (x : Pt p (Option ζ) S) (y : Pt p ζ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
      ev (PFC p) _ x (R' i f) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev (PFC p) _ y (R i f))
    (hA' : ∀ i, ∀ (S : Type) [Field S] [Algebra (PFC p) S] (x : Pt p (Option σ) S) (y : Pt p σ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
      ev (PFC p) _ x (A' i) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev (PFC p) _ y (A i))
    (S : Type) [Field S] [IsAlgClosed S] [Algebra (PFC p) S]
    (x : Pt p (LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ) S)
    (h0 : (mvPolyWittVector p _ (x ∘ Sum.inl) (specialize c' den)).coeff 0 ≠ 0)
    (hrel : ∀ l, mvPolyWittVector p _ (x ∘ Sum.inl) (specialize c' den) * x (.inr l) =
      mvPolyWittVector p _ (x ∘ Sum.inl) (specialize c' (num l))) :
    (∀ i, ev (PFC p) _ x (inlInr_32 p _ n (R' i) -
      grpOverInr p _ n (.inl (.inr (.inr 0))) * cexpInr p _ n (R' i)) = 0) ∧
    ev (PFC p) _ x (aevalEqInl p _ n (β := InrInlCarrier ζ φ) (specialize c' den) *
        grpOver p _ _ (rename (fun s => Sum.inl (LeadInlCarrier.isOfFinOrderEqValEq s)) (aevalEq_19 e h)) -
      ∑ i, pull p _ n Sum.inl (aevalEqCof p _ n c' cof (A' i)) * inlInr_32 p _ n (R' i)) =
        0 := by
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite ν
  have := Fintype.ofFinite ζ
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (PFC p) S).injective p
  simp only [derivationEq_4] at h0 hrel
  set cS : Option γ → WittVector p S := fun g => WittVector.map (algebraMap (PFC p) S) (c' g)
    with hcSImpl
  set cc : γ → WittVector p S := fun g => WittVector.map (algebraMap (PFC p) S) (c g) with hcc
  have hden : IsUnit (derivationAux_2 cS (x ∘ Sum.inl) den) := WittVector.isUnit_of_coeff_zero_ne_zero _ h0
  obtain ⟨-, hN⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).1 hden
  obtain ⟨hExistsLeftInv, hSubringEq_4⟩ := hN.exists_left_inv
  have hInlEq_9 : hExistsLeftInv * x (.inl (.inl none)) = 1 := hSubringEq_4
  set t : σ ⊕ ν → WittVector p S := fun l => hExistsLeftInv * x (.inl (.inl (some l))) with adicAbvAddLeMax_2
  have hMaxEqLeMaxLeft : ∀ g, cS (some g) = cS none * cc g := fun g => by simp only [cS, cc, hc g, map_mul]
  have ht' : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l := fun l => by
    simp only [t]; linear_combination -(x (.inl (.inl (some l)))) * hInlEq_9
  have ht : ∀ l, (x ∘ Sum.inl) (.inl (some l)) = (x ∘ Sum.inl) (.inl none) * t l := ht'
  set Θ : WittVector p S := -derivationAux_2 cc t (𝒜.W.coeff 0) with wittVectorDerivation
  have hΘ : evalDerivation cc t Θ 𝒜.W = 0 := by
    rw [evalDerivation, 𝒜.monic.eq_X_add_C hW]
    simp [wittVectorDerivation]
  obtain ⟨hunit, hidAux, hEval6⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).2 cc t Θ hMaxEqLeMaxLeft ht hΘ
  obtain ⟨-, -, hD, hB, hnuImpl, -, -⟩ := hunit.1 hden
  obtain ⟨hz, hE1⟩ := (hEval6 hden (x ∘ Sum.inr)).1 hrel
  simp only [Function.comp_apply] at hz hE1 hidAux hnuImpl
  obtain ⟨hMvPolySpecialises, hHahnSeriesEq_2⟩ := hD.exists_left_inv
  obtain ⟨q, hq, hEvalDerivation⟩ := hvalAux S t Θ (fun f => hMvPolySpecialises * evalDerivation cc t Θ (𝒜.β f))
    (fun f j => hMvPolySpecialises * evalDerivation cc t Θ (𝒜.z f j)) (coeffNeZero hD) hΘ
    (fun f j => mulEqY hHahnSeriesEq_2 _) (fun f => mulEqY hHahnSeriesEq_2 _)
  have hQ : ∀ i f, q i = wittVector_19 p n S (hMvPolySpecialises * evalDerivation cc t Θ (𝒜.β f)) *
      ev (PFC p) _ (fun j => hMvPolySpecialises * evalDerivation cc t Θ (𝒜.z f j)) (R i f) := fun i f => by
    rw [hq i f, mvPolyIteratedPreimage, wittVectorEqCoeff_2]
  have complexAux_13 : ∀ f b j, x (.inr (some (f, b, j))) =
      x (.inl (LeadInlCarrier.polynomialMvPoly_5 f b)) * (hMvPolySpecialises * evalDerivation cc t Θ (𝒜.z f j)) := fun f b j => by
    linear_combination hMvPolySpecialises * hz f b j - x (.inr (some (f, b, j))) * hHahnSeriesEq_2
  have hValueEqZero_16 : ∀ i f b, ev (PFC p) _ x (pull p _ n (inlInr_26 b f) (R' i f)) =
      wittVector_19 p n S (x (.inl (LeadInlCarrier.polynomialMvPoly_5 f b))) ^ (n * k) *
        ev (PFC p) _ (fun j => hMvPolySpecialises * evalDerivation cc t Θ (𝒜.z f j)) (R i f) := fun i f b => by
    rw [(hpullImpl _ (injectiveInlInr b f)).2.2.1 S x]
    exact hR' i f S (x ∘ inlInr_26 b f) _ (coeffNeZero (hnuImpl f b)) (fun j => complexAux_13 f b j)
  have hd : wittVector_19 p n S hMvPolySpecialises * wittVector_19 p n S (derivationAux_2 cc t 𝒜.D) = 1 := by
    rw [← map_mul, hHahnSeriesEq_2, map_one]
  have hcoordEach : ∀ i f b, ev (PFC p) _ x (pull p _ n (inlInr_26 b f) (R' i f)) *
      wittVector_19 p n S (evalDerivation cc t Θ (𝒜.β f)) =
        wittVector_19 p n S (x (.inl (LeadInlCarrier.polynomialMvPoly_5 f b))) ^ (n * k) *
          wittVector_19 p n S (derivationAux_2 cc t 𝒜.D) * q i :=
      fun i f b => by
    rw [hValueEqZero_16, hQ i f, map_mul]
    linear_combination -(wittVector_19 p n S (x (.inl (LeadInlCarrier.polynomialMvPoly_5 f b))) ^ (n * k) *
      wittVector_19 p n S (evalDerivation cc t Θ (𝒜.β f)) *
      ev (PFC p) _ (fun j => hMvPolySpecialises * evalDerivation cc t Θ (𝒜.z f j)) (R i f)) * hd
  have hL : ∀ i (j : Fin 4) b, (∑ f, wittVector_19 p n S (x (.inl (.inr (.inl (f, j))))) *
      ev (PFC p) _ x (pull p _ n (inlInr_26 b f) (R' i f))) *
        ∏ f, wittVector_19 p n S (evalDerivation cc t Θ (𝒜.β f)) =
      wittVector_19 p n S (inrInl_2 (n * k) (x ∘ Sum.inl) (derivationAux_2 cc t 𝒜.D)
          (fun f => evalDerivation cc t Θ (𝒜.β f)) j b) * q i := fun i j b => by
    simp only [inrInl_2, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul,
      Function.comp_apply]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
    linear_combination (wittVector_19 p n S (x (.inl (.inr (.inl (f, j))))) *
      ∏ f' ∈ Finset.univ.erase f, wittVector_19 p n S (evalDerivation cc t Θ (𝒜.β f'))) * hcoordEach i f b
  have hprodA : ∏ f, wittVector_19 p n S (evalDerivation cc t Θ (𝒜.β f)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (wittVector_19 p n S)).ne_zero
  have hPowBoundEqZero := congrArg (wittVector_19 p n S) hE1
  have hidImpl_2 := congrArg (wittVector_19 p n S) hidAux
  simp only [map_mul, map_add, map_pow, map_prod] at hPowBoundEqZero hidImpl_2
  have hEquivPerm : ∀ i (j : Fin 4) b, ev (PFC p) _ x (cexpAux_3 p _ n (ι := σ ⊕ ν) j b (R' i)) =
      ∑ f, wittVector_19 p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (PFC p) _ x (pull p _ n (inlInr_26 b f) (R' i f)) := fun i j b => by
    simp only [cexpAux_3, map_sum, map_mul, coeffEq_9 hn]
  refine ⟨fun i => ?_, ?_⟩
  · rw [map_sub, map_mul, inlInr_32, cexpInr, map_mul, map_add, map_mul, hEquivPerm, hEquivPerm,
      coeffEq_9 hn, coeffEq_9 hn, coeffEq_9 hn]
    refine (mul_left_inj' hprodA).1 ?_
    rw [zero_mul]
    linear_combination wittVector_19 p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
      wittVector_19 p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
      wittVector_19 p n S (x (.inl (.inr (.inr 0)))) * wittVector_19 p n S (x (.inr none)) * hL i 2 true +
      q i * hPowBoundEqZero
  ·
    have hSubfieldEq_3 : ev (PFC p) _ x (aevalEqInl p _ n (β := InrInlCarrier ζ φ) (specialize c' den)) =
        wittVector_19 p n S (derivationAux_2 cS (x ∘ Sum.inl) den) := by
      rw [aevalEqInl, map_pow, aevalEqEqCoeff_2 hn Sum.inl, derivationEq_4]
      rfl
    have tendsto16 := grpOverEqAeval (K := PFC p) hn (fun l => t (.inl l)) h
    have hSubfieldGt : ev (PFC p) (fun _ : LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ => n) x
        (grpOver p _ _ (rename (fun s => Sum.inl (LeadInlCarrier.isOfFinOrderEqValEq s)) (aevalEq_19 e h))) =
        wittVector_19 p n S (x (.inl (.inl none))) ^ e * ∑ i, ev (PFC p) _ (fun l => t (.inl l)) (A i) *
          q i := by
      rw [grpOverEqAeval hn, aeval_rename,
        aevalEq_38 he _ (fun l => wittVector_19 p n S (t (.inl l))) (fun l => by
        change wittVector_19 p n S (x (.inl (.inl (some (.inl l))))) =
          wittVector_19 p n S (x (.inl (.inl none))) * wittVector_19 p n S (t (.inl l))
        rw [ht', map_mul])]
      rw [← tendsto16, hEvalDerivation]
      rfl
    have hAv : ∀ i, ev (PFC p) _ x (pull p _ n Sum.inl (aevalEqCof p _ n c' cof (A' i))) =
        wittVector_19 p n S (derivationAux_2 cS (x ∘ Sum.inl) cof) *
          (wittVector_19 p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (PFC p) _ (fun l => t (.inl l)) (A i)) := fun i => by
      rw [(hpullImpl _ Sum.inl_injective).2.2.1, aevalEqCof, map_mul, map_pow,
        aevalEqEqCoeff_2 hn (fun a => a), (hpullImpl _ injectiveAux_22).2.2.1,
        derivationEq_4,
        hA' i S ((x ∘ Sum.inl) ∘ LeadInlCarrier.isOfFinOrderEqValEq) (fun l => t (.inl l)) (coeffNeZero hN)
          (fun l => ht' (.inl l))]
      rfl
    rw [map_sub, map_mul, hSubfieldEq_3, hSubfieldGt, map_sum]
    simp only [map_mul, hAv, inlInr_32, coeffEq_9 hn, hEquivPerm]
    refine (mul_left_inj' hprodA).1 ?_
    rw [zero_mul]
    have hs : (∑ i, wittVector_19 p n S (derivationAux_2 cS (x ∘ Sum.inl) cof) *
          (wittVector_19 p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (PFC p) _ (fun l => t (.inl l)) (A i)) * (wittVector_19 p n S (x (.inl (.inr (.inr 1)))) *
          ∑ f, wittVector_19 p n S (x (.inl (.inr (.inl (f, 2))))) *
            ev (PFC p) _ x (pull p _ n (inlInr_26 true f) (R' i f)))) *
          ∏ f, wittVector_19 p n S (evalDerivation cc t Θ (𝒜.β f)) =
        wittVector_19 p n S (derivationAux_2 cS (x ∘ Sum.inl) cof) * wittVector_19 p n S (x (.inl (.inl none))) ^ (n * k) *
          wittVector_19 p n S (x (.inl (.inr (.inr 1)))) * wittVector_19 p n S (inrInl_2 (n * k) (x ∘ Sum.inl)
            (derivationAux_2 cc t 𝒜.D) (fun f => evalDerivation cc t Θ (𝒜.β f)) 2 true) *
          ∑ i, ev (PFC p) _ (fun l => t (.inl l)) (A i) * q i := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (wittVector_19 p n S (derivationAux_2 cS (x ∘ Sum.inl) cof) *
        wittVector_19 p n S (x (.inl (.inl none))) ^ (n * k) * ev (PFC p) _ (fun l => t (.inl l)) (A i) *
        wittVector_19 p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
    linear_combination (∑ i, ev (PFC p) _ (fun l => t (.inl l)) (A i) * q i) * hidImpl_2 - hs
/-- 由线性关系推出DenCofCond_2。 -/
theorem HeightResidueShortCoversData.denCof : IntermediateFieldSubmodMatrixData DenCofCond_2 := by
  intro a G G' hG γ σ ν ζ φ _ _ _ _ _ 𝒜 n k e g den cof num hn hW hP hg _ _ hValuedStrictBound _
    p _ c' c hc kHk τ s s' hs hτ k'' hk''
  obtain ⟨m, A, R, h, h0, he, supportCoeff_37, hvalAux⟩ := kHk
  have hk : ((n * k + 2 + g : ℕ) : ℝ) ≤ k'' := by
    exact_mod_cast (addBound_256 hG (by omega) (by omega)).trans hk''
  have hpullImpl : InjectiveSubmodDepCond p (PFC p) n := Arithmetic.submoduleMatrix.ConstSaturation.primeCharP_2 p (PFC p) n
  have hclear : AvoidsCenters p (PFC p) n := Arithmetic.submoduleMatrix.ConstSaturation.clear p (PFC p) n
  choose R' hR' using fun i f => hclear (ζ := ζ) k (R i f) hn ((supportCoeff_37 i).2 f)
  choose A' hA' using fun i => hclear (ζ := σ) k (A i) hn (supportCoeff_37 i).1
  have key := subfieldEq_8 hn hW hP hc he hvalAux hpullImpl
    (fun i f => (hR' i f).2.2) (fun i => (hA' i).2.2)
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have inlInr : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hPullMembership_2 : ∀ i f b, pull p _ n (inlInr_26 (ι := σ ⊕ ν) b f) (R' i f) ∈
      smDep p (fun _ => n) (PFC p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (hpullImpl _ (injectiveInlInr b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact SuppWt.qDep (hR' i f).1)
  have hInrMembership : ∀ i j b, cexpAux_3 p (PFC p) n (ι := σ ⊕ ν) j b (R' i) ∈
      smDep p (fun _ => n) (PFC p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => mulDep (submodDepMembership_2 hn _) (hPullMembership_2 i f b)
  have hPullMembership : ∀ i f, pull p _ n (inlInr_26 (ι := σ ⊕ ν) true f) (R' i f) ∈
      smDep p (fun _ => n) (PFC p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (hpullImpl _ (injectiveInlInr true f)).1 τ _ _ (pMemSubmodDep (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  refine ⟨m, fun i => inlInr_32 p _ n (R' i), fun i => cexpInr p _ n (R' i),
    fun i => aevalEqCof p _ n c' cof (A' i), aevalEq_19 e h, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩,
    aevalEqNeZero_2 he h0, aevalEqIsHomog he,
    evalCondDen fun S _ _ _ x h0 hrel => (key S x h0 hrel).2⟩
  ·
    refine qMemDep (mulDep (submodDepMembership hn τ _) (Submodule.sum_mem _ fun f _ =>
      mulDep (qMemDep (submodDepMembership hn τ _) (hτ f).2.1) (hPullMembership i f))) (le_of_eq ?_)
    ring
  · exact qMemDep (mulDep (submodDepMembership_2 hn _) (hInrMembership i 2 true)) (by linarith)
  · exact add_mem (qMemDep (hInrMembership i 3 false) (by linarith))
      (qMemDep (mulDep (submodDepMembership_2 hn _) (hInrMembership i 2 true)) (by linarith))
  · refine qMemDep (mulDep (aevalEqMemTotalDegree hn _)
      ((hpullImpl _ injectiveAux_22).1 1 _ _ (by
        rw [Pi.one_comp]; exact SuppWt.qDep (hA' i).1))) ?_
    have : ((specialize c' cof).totalDegree : ℝ) ≤ g := by
      exact_mod_cast (totalDegreeBound_8 c' cof).trans hValuedStrictBound.1
    linarith
  · exact evalCondDen fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i
end Arithmetic.V.SubIffFam
end
end
end

/- P.M61965 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open Polynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MatFld Arithmetic.V.UniformlyEncardCond
section norm
variable {σ : Type}
/-- 以求和定义supportCoeff_2。 -/
private def coeffAbsoluteSum (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs
/-- 逐步推得和式的上界。 -/
private theorem supportCoeffBound_13 (P Q : MvPolynomial σ ℤ) :
    coeffAbsoluteSum (P + Q) ≤ coeffAbsoluteSum P + coeffAbsoluteSum Q := by
  classical
  have hP : coeffAbsoluteSum P = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      simp [MvPolynomial.notMem_support_iff.mp ha]
  have hQ : coeffAbsoluteSum Q = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      simp [MvPolynomial.notMem_support_iff.mp ha]
  calc coeffAbsoluteSum (P + Q) = ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_subset MvPolynomial.support_add fun a _ ha => by
          rw [MvPolynomial.notMem_support_iff.mp ha, Int.natAbs_zero]
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
    _ = coeffAbsoluteSum P + coeffAbsoluteSum Q := by rw [Finset.sum_add_distrib, hP, hQ]
/-- 用归纳法证明和式的上界。 -/
private theorem coeffAbsoluteSumOfSum {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffAbsoluteSum (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffAbsoluteSum (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffAbsoluteSum]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportCoeffBound_13 _ _).trans (Nat.add_le_add_left ih _)
/-- 分情形证明supportCoeff_2恒等式。 -/
private theorem coeffAbsoluteSumMonomial (d : σ →₀ ℕ) (r : ℤ) :
    coeffAbsoluteSum (MvPolynomial.monomial d r) = r.natAbs := by
  classical
  by_cases h : r = 0 <;> simp [coeffAbsoluteSum, MvPolynomial.support_monomial, h]
/-- 改写后证明supportCoeff_2恒等式。 -/
private theorem supportCoeffEqNatAbs_2 (r : ℤ) :
    coeffAbsoluteSum (MvPolynomial.C r : MvPolynomial σ ℤ) = r.natAbs := by
  rw [MvPolynomial.C_apply, coeffAbsoluteSumMonomial]
/-- 改写后证明supportCoeff_2为一。 -/
private theorem supportCoeffEqOne_3 : coeffAbsoluteSum (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← MvPolynomial.C_1, supportCoeffEqNatAbs_2]
  rfl
/-- 改写后证明supportCoeff_2恒等式。 -/
private theorem supportCoeffEqN (n : ℕ) : coeffAbsoluteSum (n : MvPolynomial σ ℤ) = n := by
  rw [← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ), supportCoeffEqNatAbs_2, Int.natAbs_natCast]
/-- 化简后证明supportCoeff_2恒等式。 -/
private theorem supportCoeffEq_2 (P : MvPolynomial σ ℤ) : coeffAbsoluteSum (-P) = coeffAbsoluteSum P := by
  simp [coeffAbsoluteSum, MvPolynomial.support_neg]
/-- 改写后证明乘积的上界。 -/
private theorem supportCoeffBound_14 (P Q : MvPolynomial σ ℤ) :
    coeffAbsoluteSum (P * Q) ≤ coeffAbsoluteSum P * coeffAbsoluteSum Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      MvPolynomial.monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp_rw [MvPolynomial.monomial_mul_monomial]
  rw [h]
  refine (coeffAbsoluteSumOfSum _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => coeffAbsoluteSumOfSum _ _).trans_eq ?_
  simp only [coeffAbsoluteSumMonomial, Int.natAbs_mul]
  rw [coeffAbsoluteSum, coeffAbsoluteSum, Finset.sum_mul_sum]
/-- 用归纳法证明乘积的上界。 -/
private theorem supportCoeffLeCard {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffAbsoluteSum (∏ i ∈ s, f i) ≤ ∏ i ∈ s, coeffAbsoluteSum (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, supportCoeffEqOne_3]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (supportCoeffBound_14 _ _).trans (Nat.mul_le_mul_left _ ih)
end norm
section esymmAux_2
variable (N : ℕ)
/-- 按条件分段定义mvPolyAux_230。 -/
private def mvPolyAux_230 (j : ℕ) : MvPolynomial (Fin N) ℤ :=
  if h : j < N then MvPolynomial.X ⟨j, h⟩ else if j = N then 1 else 0
/-- 按条件分段定义mvPolyAux_332。 -/
private def mvPolyAux_332 (j : ℕ) : MvPolynomial (Fin N) ℤ := if j ≤ N then mvPolyAux_230 N (N - j) else 0
/-- 定义mvPolyAux_353的取值规则。 -/
private def mvPolyAux_353 : ℕ → MvPolynomial (Fin N) ℤ
  | 0 => N
  | m + 1 => -((m + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * mvPolyAux_332 N (m + 1) -
      ∑ i ∈ Finset.range m, mvPolyAux_332 N (i + 1) * mvPolyAux_353 (m - i)
/-- 以求和定义mvPolyAux_344。 -/
private def mvPolyAux_344 (E : ℕ) : MvPolynomial (Fin N) ℤ :=
  ∑ f : Fin E → Fin (N + 1),
    (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * mvPolyAux_230 N (f t + 1)) *
      mvPolyAux_353 N (∑ t, ((f t : ℕ) + 1))
end esymmAux_2
section evaluation
open Arithmetic.V.UniformlyEncardCond
variable {S : Type} [CommRing S] {N : ℕ} (ε : Fin N → S)
/-- 改写后证明乘积恒等式。 -/
private theorem coeffEqUniv {k : ℕ} (hk : k ≤ N) :
    (∏ i, (X - C (ε i))).coeff k =
      (-1) ^ (N - k) * (Finset.univ.val.map ε).esymm (N - k) := by
  have h : ∏ i, (X - C (ε i)) = ((Finset.univ.val.map ε).map fun t => X - C t).prod := by
    rw [Multiset.map_map]
    rfl
  rw [h, Multiset.prod_X_sub_C_coeff _ (by simpa using hk)]
  simp
/-- 化简后证明乘积的上界。 -/
private theorem natDegreeLeN_5 : (∏ i, (X - C (ε i))).natDegree ≤ N :=
  (natDegree_prod_le _ _).trans <|
    (Finset.sum_le_sum fun i _ => natDegree_X_sub_C_le (ε i)).trans (by simp)
/-- 由整数约束推出乘积恒等式。 -/
private theorem mvPolyEqCoeff_8 (j : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (mvPolyAux_230 N j) =
      (∏ i, (X - C (ε i))).coeff j := by
  unfold mvPolyAux_230
  split_ifs with h h'
  · simp
  · subst h'
    rw [coeffEqUniv ε le_rfl]
    simp
  · rw [map_zero, coeff_eq_zero_of_natDegree_lt
      ((natDegreeLeN_5 ε).trans_lt (by omega))]
/-- 改写后证明Finset.univ.val.map为零。 -/
private theorem univEqZero_3 {j : ℕ} (hj : N < j) : (Finset.univ.val.map ε).esymm j = 0 := by
  rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by simpa using hj)]
  simp
/-- 由整数约束推出乘积恒等式。 -/
private theorem mvPolyEqUniv (j : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (mvPolyAux_332 N j) =
      (-1) ^ j * (Finset.univ.val.map ε).esymm j := by
  unfold mvPolyAux_332
  split_ifs with h
  · rw [mvPolyEqCoeff_8, coeffEqUniv ε (Nat.sub_le N j), Nat.sub_sub_self h]
  · rw [map_zero, univEqZero_3 ε (by omega), mul_zero]
/-- 改写后证明属于antidiagonal。 -/
private theorem hasAntidiagonalEqRange {M : Type} [AddCommMonoid M] (m : ℕ) (F : ℕ × ℕ → M) :
    ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (m + 1) with a.1 ∈ Set.Ioo 0 (m + 1), F a =
      ∑ i ∈ Finset.range m, F (i + 1, m - i) := by
  rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ']
  simp only [Set.mem_Ioo, lt_self_iff_false, false_and, and_false, ite_false, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [Finset.mem_range.mp hi]
/-- 整理多项式得和式恒等式。 -/
private theorem polynomialEq_7 (m : ℕ) :
    ∑ i, ε i ^ (m + 1) =
      -((m + 1 : ℕ) : S) * ((-1) ^ (m + 1) * (Finset.univ.val.map ε).esymm (m + 1)) -
        ∑ i ∈ Finset.range m,
          (-1) ^ (i + 1) * (Finset.univ.val.map ε).esymm (i + 1) * ∑ l, ε l ^ (m - i) := by
  have h := congrArg (MvPolynomial.aeval ε)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) ℤ (m + 1) m.succ_pos)
  rw [hasAntidiagonalEqRange] at h
  simp only [MvPolynomial.psum, map_sub, map_mul, map_sum, map_pow, map_neg, map_one, map_natCast,
    MvPolynomial.aeval_X, MvPolynomial.aeval_esymm_eq_multiset_esymm] at h
  rw [h]
  ring
/-- 用归纳法证明乘积恒等式。 -/
private theorem mvPolyEqSum_7 (k : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (mvPolyAux_353 N k) =
      ∑ i, ε i ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [mvPolyAux_353]
    | succ m =>
      rw [mvPolyAux_353, polynomialEq_7 ε m]
      simp only [map_sub, map_mul, map_neg, map_natCast, map_sum, mvPolyEqUniv]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ih (m - i) (by omega)]
/-- 由整数约束推出expBd恒等式。 -/
private theorem finsuppEqInl (j : Fin N) :
    expBd ε j = ∑ n : Fin (N + 1), (((n : ℕ) + 1 : ℕ) : S) *
      (∏ i, (X - C (ε i))).coeff ((n : ℕ) + 1) * ε j ^ ((n : ℕ) + 1) := by
  have hd : (derivative (∏ i, (X - C (ε i)))).natDegree < N + 1 :=
    (natDegree_derivative_le _).trans_lt (by have := natDegreeLeN_5 ε; omega)
  rw [expBd, eval_eq_sum_range' hd, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [coeff_derivative]
  push_cast
  ring
/-- 改写后证明MvPolyAevalCond_6。 -/
private theorem mvPolyAux_312 (E : ℕ) : MvPolyAevalCond_6 E (mvPolyAux_344 N E) := by
  intro S _ ε
  simp only [mvPolyAux_344, map_sum, map_mul, map_prod, map_natCast, mvPolyEqCoeff_8,
    mvPolyEqSum_7, finsuppEqInl, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Fin.prod_const E, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
end evaluation
section normLeEval
variable (N : ℕ)
/-- 改写后证明MvPolynomial为零。 -/
private theorem mvPolyEqZero_9 (n : ℕ) : (n : MvPolynomial (Fin N) ℤ).totalDegree = 0 := by
  rw [← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin N) ℤ), MvPolynomial.totalDegree_C]
/-- 化简后证明mvPolyAux_230至多为一。 -/
private theorem mvPolyLeOne_9 (j : ℕ) : (mvPolyAux_230 N j).totalDegree ≤ 1 := by
  unfold mvPolyAux_230
  split_ifs
  · exact (MvPolynomial.totalDegree_X _).le
  · simp
  · simp
/-- 改写后证明supportCoeff_2至多为一。 -/
private theorem supportCoeffLeOne_4 (j : ℕ) : coeffAbsoluteSum (mvPolyAux_230 N j) ≤ 1 := by
  unfold mvPolyAux_230
  split_ifs
  · rw [MvPolynomial.X, coeffAbsoluteSumMonomial]
    rfl
  · rw [supportCoeffEqOne_3]
  · simp [coeffAbsoluteSum]
/-- 化简后证明mvPolyAux_332至多为一。 -/
private theorem mvPolyLeOne_7 (j : ℕ) : (mvPolyAux_332 N j).totalDegree ≤ 1 := by
  unfold mvPolyAux_332
  split_ifs
  · exact mvPolyLeOne_9 N _
  · simp
/-- 化简后证明supportCoeff_2至多为一。 -/
private theorem supportCoeffLeOne_3 (j : ℕ) : coeffAbsoluteSum (mvPolyAux_332 N j) ≤ 1 := by
  unfold mvPolyAux_332
  split_ifs
  · exact supportCoeffLeOne_4 N _
  · simp [coeffAbsoluteSum]
/-- 用归纳法证明mvPolyAux_353的上界。 -/
private theorem mvPolyLeK (k : ℕ) : (mvPolyAux_353 N k).totalDegree ≤ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [mvPolyAux_353, mvPolyEqZero_9]
    | succ m =>
      rw [mvPolyAux_353]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_neg, mvPolyEqZero_9]
        have := mvPolyLeOne_7 N (m + 1)
        omega
      · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 := mvPolyLeOne_7 N (i + 1)
        have h2 := ih (m - i) (by omega)
        omega
/-- 用归纳法证明supportCoeff_2的上界。 -/
private theorem supportCoeffLeFactorial (k : ℕ) :
    coeffAbsoluteSum (mvPolyAux_353 N k) ≤ (N + 1) * (k + 1).factorial := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [mvPolyAux_353, supportCoeffEqN]
    | succ m =>
      have hsum : coeffAbsoluteSum (∑ i ∈ Finset.range m, mvPolyAux_332 N (i + 1) * mvPolyAux_353 N (m - i)) ≤
          m * ((N + 1) * (m + 1).factorial) := by
        refine (coeffAbsoluteSumOfSum _ _).trans ((Finset.sum_le_card_nsmul _ _
          ((N + 1) * (m + 1).factorial) fun i hi => ?_).trans (by simp))
        refine (supportCoeffBound_14 _ _).trans ?_
        calc coeffAbsoluteSum (mvPolyAux_332 N (i + 1)) * coeffAbsoluteSum (mvPolyAux_353 N (m - i))
            ≤ 1 * ((N + 1) * (m - i + 1).factorial) :=
              Nat.mul_le_mul (supportCoeffLeOne_3 N _) (ih _ (by omega))
          _ ≤ (N + 1) * (m + 1).factorial := by
              rw [one_mul]
              exact Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))
      have hOneBd24 :
          coeffAbsoluteSum (-((m + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * mvPolyAux_332 N (m + 1)) ≤ m + 1 := by
        refine (supportCoeffBound_14 _ _).trans ?_
        rw [supportCoeffEq_2, supportCoeffEqN]
        simpa using Nat.mul_le_mul_left (m + 1) (supportCoeffLeOne_3 N (m + 1))
      rw [mvPolyAux_353, sub_eq_add_neg]
      refine (supportCoeffBound_13 _ _).trans ?_
      rw [supportCoeffEq_2, Nat.factorial_succ (m + 1)]
      have hf := Nat.self_le_factorial (m + 1)
      generalize (m + 1).factorial = F at hf hsum ⊢
      nlinarith
/-- 由多项式不等式推出乘积的上界。 -/
private theorem mvPolyLeSupportCoeff {E : ℕ} (f : Fin E → Fin (N + 1)) :
    (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * mvPolyAux_230 N (f t + 1)).totalDegree ≤ E ∧
      coeffAbsoluteSum (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * mvPolyAux_230 N (f t + 1)) ≤
        (N + 1) ^ E ∧ ∑ t, ((f t : ℕ) + 1) ≤ E * (N + 1) := by
  refine ⟨(MvPolynomial.totalDegree_finsetProd _ _).trans ?_,
    (supportCoeffLeCard _ _).trans ?_, (Finset.sum_le_card_nsmul _ _ (N + 1) fun t _ => ?_).trans ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ 1 fun t _ => ?_).trans (by simp)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [mvPolyEqZero_9, zero_add]
    exact mvPolyLeOne_9 N _
  · refine (Finset.prod_le_pow_card _ _ (N + 1) fun t _ => ?_).trans (by simp)
    refine (supportCoeffBound_14 _ _).trans ?_
    rw [supportCoeffEqN]
    have := (f t).isLt
    have := supportCoeffLeOne_4 N ((f t : ℕ) + 1)
    nlinarith
  · exact Nat.succ_le_of_lt (f t).isLt
  · simp
/-- 由整数约束推出mvPolyAux_344的上界。 -/
private theorem mvPolyLeAdd_2 (E : ℕ) :
    (mvPolyAux_344 N E).totalDegree ≤ E + E * (N + 1) := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun f _ => ?_)
  obtain ⟨h1, -, h3⟩ := mvPolyLeSupportCoeff N f
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have := mvPolyLeK N (∑ t, ((f t : ℕ) + 1))
  omega
/-- 化简后证明supportCoeff_2的上界。 -/
private theorem supportCoeffLeFactorial_2 (E : ℕ) :
    coeffAbsoluteSum (mvPolyAux_344 N E) ≤
      (N + 1) ^ E * ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) := by
  refine (coeffAbsoluteSumOfSum _ _).trans ((Finset.sum_le_card_nsmul _ _
    ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) fun f _ => ?_).trans (by simp))
  obtain ⟨-, h2, h3⟩ := mvPolyLeSupportCoeff N f
  refine (supportCoeffBound_14 _ _).trans (Nat.mul_le_mul h2 ?_)
  exact (supportCoeffLeFactorial N _).trans
    (Nat.mul_le_mul_left _ (Nat.factorial_le (Nat.succ_le_succ h3)))
/-- 由多项式不等式推出乘积的上界。 -/
private theorem addLeFactorial_2 (N E : ℕ) :
    E + E * (N + 1) ≤ (N + E + 2) ^ 5 ∧
      (N + 1) ^ E * ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) ≤
        2 ^ (N + E + 2) ^ 5 := by
  have hN : N + 1 ≤ N + E + 2 := by omega
  have hE : E + 1 ≤ N + E + 2 := by omega
  have hA : (N + 1) * E ≤ (N + E + 2) * (N + E + 2) := Nat.mul_le_mul hN (by omega)
  have hK : E * (N + 1) + 1 ≤ (N + E + 2) * (N + E + 2) := by nlinarith
  have hKInclusion : (E * (N + 1) + 1) * (E * (N + 1) + 1) ≤
      (N + E + 2) * (N + E + 2) * ((N + E + 2) * (N + E + 2)) := Nat.mul_le_mul hK hK
  generalize hc : N + E + 2 = c at hN hE hA hK hKInclusion ⊢
  have hc2Aux : 2 ≤ c := by omega
  have memComplSingletonIff_2 : 2 * 2 ≤ c * c := Nat.mul_le_mul hc2Aux hc2Aux
  have hcc : 2 * c ≤ c * c := Nat.mul_le_mul_right c hc2Aux
  have hLogEq_13 : 4 * (c * c) ≤ c * c * (c * c) := Nat.mul_le_mul_right (c * c) memComplSingletonIff_2
  have h4 : 2 * (c * c) + c ≤ c * c * (c * c) := by linarith
  have h5 : c * c * (c * c) * 2 ≤ c ^ 5 := by
    have : c ^ 5 = c * c * (c * c) * c := by ring
    rw [this]
    exact Nat.mul_le_mul_left _ hc2Aux
  refine ⟨by nlinarith, ?_⟩
  have h2 : ∀ n : ℕ, n ≤ 2 ^ n := fun n => Nat.lt_two_pow_self.le
  calc _ ≤ (2 ^ (N + 1)) ^ E * ((2 ^ (N + 1)) ^ E *
        (2 ^ (N + 1) * (2 ^ (E * (N + 1) + 1)) ^ (E * (N + 1) + 1))) := by
        gcongr
        · exact h2 _
        · exact h2 _
        · exact h2 _
        · exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (h2 _) _)
    _ = 2 ^ ((N + 1) * E + ((N + 1) * E +
        ((N + 1) + (E * (N + 1) + 1) * (E * (N + 1) + 1)))) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ c ^ 5 := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
/-- 由整数约束推出幂的上界。 -/
private theorem powBoundAux_488 (a b : ℕ) : (b + 2) ^ 5 ≤ arithmeticAux a b := by
  unfold arithmeticAux
  calc (b + 2) ^ 5 ≤ (a + b + 2) ^ 5 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      ((by norm_num : 5 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
/-- 由整数约束推出G'的上界。 -/
private theorem hmonoLeTransLe {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') (b : ℕ) : G b ≤ G' b := by
  obtain ⟨⟨hmono, hcastAux⟩, h9Aux⟩ := h
  have hle : ∀ x, x ≤ G x := fun x => by
    refine le_trans ?_ (hcastAux x)
    unfold arithmeticAux
    exact (by omega : x ≤ a + x + 2).trans (Nat.le_self_pow (by positivity) _)
  have hiterImpl := hmono.monotone_iterate_of_le_map (hle b)
  calc G b = G^[1] b := rfl
    _ ≤ G^[9] b := hiterImpl (by norm_num : 1 ≤ 9)
    _ ≤ G' b := h9Aux b
end normLeEval
/-- 由G'推出该结论。 -/
theorem HeightResidueShortCoversData.powBoundHnorm : IntermediateFieldSubmodMatrixData MvPolyBddDegreeCond_5 := by
  intro a G G' hS N E
  have hG : (N + E + 2) ^ 5 ≤ G' (N + E) :=
    (powBoundAux_488 a (N + E)).trans ((hS.1.2 (N + E)).trans (hmonoLeTransLe hS (N + E)))
  obtain ⟨hdegAux, hnorm⟩ := addLeFactorial_2 N E
  refine ⟨mvPolyAux_344 N E, ⟨?_, ?_⟩, mvPolyAux_312 E⟩
  · exact (mvPolyLeAdd_2 N E).trans (hdegAux.trans hG)
  · exact (supportCoeffLeFactorial_2 N E).trans
      (hnorm.trans (Nat.pow_le_pow_right (by norm_num) hG))
end Arithmetic.V.SubIffFam
end
end
end

/- P.M30564 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.WittTaylorExpansion
open Arithmetic.V.SubIffFam.WittVectorCond_3
open Arithmetic.submoduleMatrix.Core (BinGauss)
open APF.ResGeo (PFC)
section Main
/-- 由IsAdmissible推出IsAdmissible。 -/
private theorem isAdmissibleAux_4 {g g' : ℕ} (hg : g ≤ g') {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ}
    {𝓜 : BinGauss γ s Φ Unit} {I : Ideal (MvPolynomial γ ℤ)} (h : IsAdmissible g 𝓜 I) : IsAdmissible g' 𝓜 I := by
  unfold IsAdmissible CardBddDegreeCond NatDegreeBddDegreeCond BddDegA at *
  obtain ⟨h1, h2, hb1, hb2, ⟨coeffAux_53, realAux_35⟩, hBernoulliEqBernoulli'EqZeroOfOdd, hVAddEqB⟩ := h
  have hp : 2 ^ g ≤ 2 ^ g' := Nat.pow_le_pow_right two_pos hg
  exact ⟨h1, h2, hb1.trans hg, ⟨hb2.1.trans hg, hb2.2.trans hp⟩,
    ⟨coeffAux_53.trans hg, fun k => ⟨(realAux_35 k).1.trans hg, (realAux_35 k).2.trans hp⟩⟩,
    fun f => ⟨(hBernoulliEqBernoulli'EqZeroOfOdd f).1.trans hg, fun k => ⟨((hBernoulliEqBernoulli'EqZeroOfOdd f).2 k).1.trans hg, ((hBernoulliEqBernoulli'EqZeroOfOdd f).2 k).2.trans hp⟩⟩,
    fun β => ⟨(hVAddEqB β).1.trans hg, (hVAddEqB β).2.trans hp⟩⟩
/-- 由整数约束推出幂的上界。 -/
private theorem powBoundAux_231 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (x : ℕ) :
    (x + 2) ^ 4 ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  unfold arithmeticAux
  have h4 : 4 ≤ (a + 10) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ a + 10) 2)
  calc (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h4
/-- 由多项式不等式推出乘积的上界。 -/
private theorem mulLeAdd_27 {a : ℕ} {G G' : ℕ → ℕ} (hstepA : MatIsSymmCases a G G') {g d E : ℕ}
    (torsionPoints : d ≤ g) (hE : E ≤ G (2 * g)) :
    d * G (2 * g) ≤ G' g ∧ E * g + d * G (2 * g) + d * (E * g + g) ≤ G' g := by
  have hG := hstepA.1
  have hPowLeX_3 : ∀ x, x ≤ (x + 2) ^ 4 := fun x =>
    le_trans (Nat.le_add_right x 2) (Nat.le_self_pow (by norm_num) _)
  have hle : ∀ x, x ≤ G x := fun x => (hPowLeX_3 x).trans (powBoundAux_231 hG x)
  have h2g : 2 * g ≤ G g := by
    refine le_trans ?_ (powBoundAux_231 hG g)
    calc 2 * g ≤ (g + 2) * (g + 2) := by nlinarith
      _ = (g + 2) ^ 2 := by ring
      _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hby : G (2 * g) ≤ G (G g) := hG.1 h2g
  have hgy : g ≤ G (G g) := (hle g).trans (hle _)
  have hF : G (G (G g)) ≤ G' g := by
    have hmono : Monotone fun k => G^[k] g := monotone_nat_of_le_succ fun k => by
      simp only [Function.iterate_succ_apply']
      exact hle _
    have h3 : G^[3] g = G (G (G g)) := rfl
    rw [← h3]
    exact (hmono (by norm_num : 3 ≤ 9)).trans (hstepA.2 g)
  generalize G (G g) = y at hby hgy hF
  generalize G (2 * g) = b at hby hE ⊢
  have hy4Aux : y * y + y * y + y * (y * y + y) ≤ (y + 2) ^ 4 := by
    have : (y + 2) ^ 4 = y * y * y * y + 8 * (y * y * y) + 24 * (y * y) + 32 * y + 16 := by ring
    rw [this]
    nlinarith [Nat.zero_le (y * y * y * y)]
  have polynomialEval_19 := powBoundAux_231 hG y
  have h1 : E * g ≤ y * y := Nat.mul_le_mul (hE.trans hby) hgy
  have h2 : d * b ≤ y * y := Nat.mul_le_mul (torsionPoints.trans hgy) hby
  have h3 : d * (E * g + g) ≤ y * (y * y + y) :=
    Nat.mul_le_mul (torsionPoints.trans hgy) (Nat.add_le_add h1 hgy)
  constructor <;> omega
/-- 分情形证明WittVectorCond_3。 -/
theorem hstepIsAdmissible : WittVectorCond_3 := by
  intro a G G' hstepA hJC γ Φ _ _ s 𝓜 I n g hV hn hna p _ c hc P hP hgen
  classical
  have hV2 : IsAdmissible (2 * g) 𝓜 I := isAdmissibleAux_4 (by omega) hV
  obtain ⟨hM, hAdjoinRoot_9, hB⟩ := hV
  unfold CardBddDegreeCond NatDegreeBddDegreeCond BddDegA at hB
  obtain ⟨E, hE, hJA⟩ := hJC γ Φ s 𝓜 I n (2 * g) hV2 hn hna
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1 : 0 < m + 1 := Nat.succ_pos m
  set d := 𝓜.W.natDegree with hd
  have torsionPoints : d ≤ g := hB.2.2.1.1
  have hdl : 𝓜.dl.totalDegree ≤ g := hB.2.1.1
  obtain ⟨hMulEqEqSqrt, hPb⟩ := mulLeAdd_27 hstepA torsionPoints hE
  set b := G (2 * g) with hb
  set w : ℝ := (p : ℝ) / (p : ℝ) ^ (m + 1) with hw
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 1 := by
    rw [hw, div_le_one (by positivity)]
    calc (p : ℝ) = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℝ) ^ (m + 1) := pow_le_pow_right₀ hp1 (by omega)
  have hX : ∀ {ι : Type} (i : ι),
      (X (WittVectorCond_3.elimInr_2 hm1 i) : psIdl (PFC p) fun _ : ι => m + 1) ∈ smDep p _ _ 1 w :=
    fun i => by
      rw [hw, ← elimInrEqPow (p := p) hm1 i]
      exact depMembership_6 _
  obtain ⟨a₁, a₂, b₁, e₁, hK⟩ := hAdjoinRoot_9
  set subfieldAux_132 : psIdl (PFC p) (fun _ : Φ => m + 1) :=
    X (WittVectorCond_3.elimInr_2 hm1 a₁) - X (WittVectorCond_3.elimInr_2 hm1 a₂) with hLeMulOfOneLeLeftEq
  have hDifferentiableAtEqDifferentiable : subfieldAux_132 ∈ smDep p _ _ 1 w := Submodule.sub_mem _ (hX a₁) (hX a₂)
  have hQ : ∀ i : Fin d,
      P * subfieldAux_132 ^ (i : ℕ) ∈ smDep p (fun _ : Φ => m + 1) (PFC p) 1 ((2 * g : ℕ) : ℝ) := fun i => by
    refine qMemDep_3 ?_ (mulDep hP (powDep hDifferentiableAtEqDifferentiable i))
    have hi : ((i : ℕ) : ℝ) ≤ g := by exact_mod_cast (i.2.le.trans torsionPoints)
    have : ((i : ℕ) : ℝ) * w ≤ g := (mul_le_of_le_one_right (by positivity) hw1).trans hi
    push_cast
    linarith
  choose M hMdImpl hMatrixDistinct using fun i : Fin d => hJA p c hc (P * subfieldAux_132 ^ (i : ℕ)) (hQ i)
  simp only [Nat.add_sub_cancel] at hMatrixDistinct
  obtain ⟨subalgebraAux_6, hMulEqOne_2⟩ : ∃ subalgebraAux_6 : Matrix (Fin d) (Fin d) (psIdl (PFC p) fun _ : Fin s => m + 1),
      ∀ i j, M i j = subalgebraAux_6 i j :=
    ⟨Matrix.of M, fun _ _ => rfl⟩
  simp only [hMulEqOne_2] at hMdImpl hMatrixDistinct
  let pull : (psIdl (PFC p) fun _ : Fin s => m + 1) →ₐ[PFC p] psIdl (PFC p) fun _ : Φ => m + 1 :=
    aeval fun u => X (elimInr_26 (𝓜.fr 𝓜.root) u)
  have hnAux : ∀ (S : Type) [CommRing S] [Algebra (PFC p) S] (T : Pt p (Fin s) S)
      (Θ : WittVector p S) (v : Pt p Φ S), IsPointWittVectorCond 𝓜 p c T Θ v →
      (∀ Q, ev (PFC p) _ v (pull Q) = ev (PFC p) _ T Q) ∧ ev (PFC p) _ v subfieldAux_132 = Θ.coeff 0 := by
    intro S _ _ T Θ v hptAux
    have hsatAux : AevalCond_2 I fun g => WittVector.map (algebraMap (PFC p) S) (c g) :=
      mapZeroAevalDefGt (WittVector.map (algebraMap (PFC p) S)) hc
    have hH := hM (WittVector p S) _ T Θ v hsatAux hptAux.1 hptAux.2.1 hptAux.2.2
    have hK' := hK (WittVector p S) _ T Θ v hsatAux hptAux.1 hptAux.2.1 hptAux.2.2
    refine ⟨fun Q => ?_, ?_⟩
    · have h : (ev (PFC p) (fun _ : Φ => m + 1) v).comp pull = ev (PFC p) _ T :=
        MvPolynomial.algHom_ext fun u => by
          simp only [AlgHom.comp_apply, pull, aeval_X]
          rw [depEqCoeff, depEqCoeff]
          exact congrArg (fun z => WittVector.coeff z u.1.2) (hH.2.2.1 u.1.1)
      exact DFunLike.congr_fun h Q
    · rw [hLeMulOfOneLeLeftEq, map_sub, depEqCoeff, depEqCoeff, ← hK'.1, ← WittVector.constantCoeff_apply, map_sub]
      rfl
  set δ := depthAux_2 p (m + 1) hm1 c 𝓜.dl with hδ
  have hSubfieldWittVector : ∀ (S : Type) [CommRing S] [Algebra (PFC p) S] (T : Pt p (Fin s) S) (Θ : WittVector p S)
      (v : Pt p Φ S), IsPointWittVectorCond 𝓜 p c T Θ v → IsUnit (ev (PFC p) _ T δ) := fun S _ _ T Θ v hptAux => by
    rw [hδ, subfieldEqDerivation]
    exact hptAux.1.map (WittVector.constantCoeff (p := p) (R := S))
  by_cases hValueNonneg : δ = 0
  · refine ⟨1, qMemDep_3 (by positivity) depMembership_2, 0, Submodule.zero_mem _, one_ne_zero, ?_⟩
    intro S _ _ T Θ v hptAux
    have hu := hSubfieldWittVector S T Θ v hptAux
    rw [hValueNonneg, map_zero] at hu
    have : Subsingleton S := subsingleton_of_zero_eq_one (isUnit_zero_iff.1 hu)
    exact Subsingleton.elim _ _
  set χ := subalgebraAux_6.charpoly with hχ
  have hHasFDerivAtEqDifferentiableAt : ∀ k, χ.coeff k ∈ smDep p _ _ 1 ((d : ℝ) * b) :=
    charpolyMemDep subalgebraAux_6 (Nat.cast_nonneg _) fun i j => hMdImpl i j
  have hMulEqLeMulOfOneLeRight : δ ∈ smDep p _ _ 1 ((g : ℝ) * w) := by
    have hEvalEq_3 : δ = eval₂ (Int.castRingHom _)
        (Sum.elim (fun g => C ((c g).coeff 0)) fun i => X (WittVectorCond_3.elimInr_2 hm1 i)) 𝓜.dl := rfl
    have h := evalMemDep (p := p) 𝓜.dl
      (Sum.elim (fun g => C ((c g).coeff 0)) fun i => X (WittVectorCond_3.elimInr_2 hm1 i)) hw0 fun i => by
        cases i with
        | inl g => exact qMemDep_3 hw0 (depMembership_5 _)
        | inr i => exact hX i
    rw [hEvalEq_3]
    exact qMemDep_3 (mul_le_mul_of_nonneg_right (by exact_mod_cast hdl) hw0) h
  have hpd : ∀ {x : ℝ} {Q : psIdl (PFC p) fun _ : Fin s => m + 1}, Q ∈ smDep p _ _ 1 x →
      pull Q ∈ smDep p (fun _ : Φ => m + 1) (PFC p) 1 x := fun hQ =>
    aevalMemDep _ (fun u => by rw [← elimInrEq_2 (𝓜.fr 𝓜.root) u]; exact depMembership_6 _) hQ
  set Dt := pull δ ^ (E * p ^ m) with hDt
  have hSubmodDepEqBy_6 : Dt ∈ smDep p _ _ 1 ((E : ℝ) * g) := by
    refine qMemDep_3 (le_of_eq ?_) (powDep (hpd hMulEqLeMulOfOneLeRight) (E * p ^ m))
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    rw [hw]
    field_simp
    push_cast
    ring
  set P' := -(Dt * ∑ k ∈ Finset.range d, pull (χ.coeff (k + 1)) * (Dt * P) ^ k) with hP'
  have hCoeffEqInvMulCancel : P' ∈ smDep p _ _ 1 ((E : ℝ) * g + ((d : ℝ) * b + d * (E * g + g))) := by
    refine Submodule.neg_mem _ (mulDep hSubmodDepEqBy_6 (Submodule.sum_mem _ fun k hk => ?_))
    have hk : (k : ℝ) ≤ d := by exact_mod_cast (Finset.mem_range.1 hk).le
    refine qMemDep_3 ?_ (mulDep (hpd (hHasFDerivAtEqDifferentiableAt (k + 1))) (powDep (mulDep hSubmodDepEqBy_6 hP) k))
    have : (0 : ℝ) ≤ E * g + g := by positivity
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hk this)
  refine ⟨χ.coeff 0, qMemDep_3 (by exact_mod_cast hMulEqEqSqrt) (hHasFDerivAtEqDifferentiableAt 0), P',
    qMemDep_3 (by exact_mod_cast (le_of_eq_of_le (by ring) hPb)) hCoeffEqInvMulCancel, ?_, ?_⟩
  · have hdetAux : subalgebraAux_6.det ≠ 0 := by
      obtain ⟨ComapEqSubmodCond_2, wittVectorAdjoinRoot, valuationIff_5, hValIff_10, hTuImpl, hMulLeU⟩ := isPointEqAdjoinRoot 𝓜 hm1 c hM hc
      have : IsDomain (Localization.Away δ) :=
        IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hValueNonneg)
      have hpu := hnAux _ ComapEqSubmodCond_2 wittVectorAdjoinRoot valuationIff_5 hValIff_10
      have mulLeAdd : ∀ i : Fin d, ((derivationAux_2 (fun g => WittVector.map
          (algebraMap (PFC p) (AdjoinRoot (polynomialLocalization 𝓜 hm1 c))) (c g)) ComapEqSubmodCond_2 𝓜.dl).coeff 0 ^
            (E * p ^ m) *
            ev (PFC p) _ valuationIff_5 P) * AdjoinRoot.root _ ^ (i : ℕ) =
          ∑ j : Fin d, algebraMap (Localization.Away δ) _ (algebraMap _ _ (subalgebraAux_6 i j)) *
            AdjoinRoot.root _ ^ (j : ℕ) := fun i => by
        have h := hMatrixDistinct i _ ComapEqSubmodCond_2 wittVectorAdjoinRoot valuationIff_5 hValIff_10
        rw [map_mul, map_pow, hpu.2, hMulLeU] at h
        simp only [hTuImpl] at h
        rw [mul_assoc]
        exact h
      generalize hyuAux : ((derivationAux_2 (fun g => WittVector.map
          (algebraMap (PFC p) (AdjoinRoot (polynomialLocalization 𝓜 hm1 c))) (c g)) ComapEqSubmodCond_2 𝓜.dl).coeff 0 ^
            (E * p ^ m) *
            ev (PFC p) _ valuationIff_5 P) = hLogBound_4 at mulLeAdd
      have hmonAux := monicAux_4 𝓜 hm1 c
      have hdim : (AdjoinRoot.powerBasis' hmonAux).dim = d := by
        rw [AdjoinRoot.powerBasis'_dim, polynomialLocalization, (𝓜.monic.1.map _).natDegree_map,
          𝓜.monic.1.natDegree_map]
      let bs := (AdjoinRoot.powerBasis' hmonAux).basis.reindex (finCongr hdim)
      have hbs : ∀ k : Fin d, bs k = AdjoinRoot.root _ ^ (k : ℕ) := fun k => by
        simp [bs, Module.Basis.reindex_apply, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
      have hmat : Algebra.leftMulMatrix bs hLogBound_4 =
          (subalgebraAux_6.map (algebraMap _ (Localization.Away δ))).transpose := by
        ext k j
        rw [Algebra.leftMulMatrix_eq_repr_mul, hbs j, mulLeAdd j]
        have : ∑ l : Fin d, algebraMap (Localization.Away δ) (AdjoinRoot (polynomialLocalization 𝓜 hm1 c))
              (algebraMap _ _ (subalgebraAux_6 j l)) * AdjoinRoot.root _ ^ (l : ℕ) =
            ∑ l, (algebraMap _ (Localization.Away δ) (subalgebraAux_6 j l)) • bs l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hbs l, Algebra.smul_def]
        rw [this, Module.Basis.repr_sum_self]
        rfl
      have hnorm :
          Algebra.norm (Localization.Away δ) hLogBound_4 = algebraMap _ (Localization.Away δ) subalgebraAux_6.det := by
        rw [Algebra.norm_eq_matrix_det bs, hmat, Matrix.det_transpose, RingHom.map_det]
        rfl
      have hNeA := normNeZero 𝓜 hm1 c hValueNonneg ComapEqSubmodCond_2 hTuImpl hLogBound_4 fun Ω _ _ ψ hinj => by
        have hmapAux := isPointGt_2 𝓜 (WittVector.map (ψ : _ →+* Ω)) hValIff_10
        have hc' : (fun g => WittVector.map (ψ : _ →+* Ω)
            (WittVector.map (algebraMap (PFC p) (AdjoinRoot (polynomialLocalization 𝓜 hm1 c))) (c g))) =
            fun g => WittVector.map (algebraMap (PFC p) Ω) (c g) := by
          funext g
          ext j
          simp only [WittVector.map_coeff, RingHom.coe_coe, AlgHom.commutes]
        rw [hc'] at hmapAux
        have hP0 := hgen Ω _ _ _ hmapAux hinj
        have h1 : ψ (ev (PFC p) _ ComapEqSubmodCond_2 δ) =
            ev (PFC p) _ (fun i => WittVector.map (ψ : _ →+* Ω) (ComapEqSubmodCond_2 i)) δ :=
          sfE ψ ComapEqSubmodCond_2 δ
        rw [hδ, subfieldEqDerivation, subfieldEqDerivation] at h1
        rw [← hyuAux, map_mul, map_pow, h1, sfE]
        have hu := hmapAux.1.map (WittVector.constantCoeff (p := p) (R := Ω))
        exact mul_ne_zero (pow_ne_zero _ hu.ne_zero) hP0
      intro h0
      apply hNeA
      rw [hnorm, h0, map_zero]
    intro h0
    apply hdetAux
    rw [Matrix.det_eq_sign_charpoly_coeff, ← hχ, h0, mul_zero]
  · intro S _ _ T Θ v hptAux
    obtain ⟨hpullImpl, algebraMapAux_168⟩ := hnAux S T Θ v hptAux
    have hPeriodPairEq_4 : ev (PFC p) _ v Dt =
        (derivationAux_2 (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) T 𝓜.dl).coeff 0 ^
          (E * p ^ m) := by
      rw [hDt, map_pow, hpullImpl, hδ, subfieldEqDerivation]
    have mulLeAdd : ∀ i : Fin d, ∑ j, ev (PFC p) _ T (subalgebraAux_6 i j) * Θ.coeff 0 ^ (j : ℕ) =
        ((derivationAux_2 (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) T 𝓜.dl).coeff 0 ^
          (E * p ^ m) *
          ev (PFC p) _ v P) * Θ.coeff 0 ^ (i : ℕ) := fun i => by
      rw [← hMatrixDistinct i S T Θ v hptAux, map_mul, map_pow, algebraMapAux_168]
      ring
    generalize (derivationAux_2 (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) T 𝓜.dl).coeff 0 ^
        (E * p ^ m) = D
      at mulLeAdd hPeriodPairEq_4
    rcases Nat.eq_zero_or_pos d with hd0Aux | hDPos
    · have hW1Impl : 𝓜.W = 1 := (Polynomial.Monic.natDegree_eq_zero 𝓜.monic.1).1 hd0Aux
      have h1 := congrArg (fun z : WittVector p S => z.coeff 0) hptAux.2.1
      simp only [hW1Impl, evalDerivation, Polynomial.eval₂_one, WittVector.one_coeff_zero,
        WittVector.zero_coeff] at h1
      have : Subsingleton S := subsingleton_of_zero_eq_one h1.symm
      exact Subsingleton.elim _ _
    set w' : Fin d → S := fun j => Θ.coeff 0 ^ (j : ℕ) with hw'
    have periodPair : (subalgebraAux_6.map (ev (PFC p) (fun _ : Fin s => m + 1) T).toRingHom).mulVec w' =
        (D * ev (PFC p) _ v P) • w' := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hw']
      exact mulLeAdd i
    have hCLeH_2 := polynomialEqEval_6 _ w' _ periodPair
      (subalgebraAux_6.map (ev (PFC p) (fun _ : Fin s => m + 1) T).toRingHom).charpoly
    rw [Matrix.aeval_self_charpoly, Matrix.zero_mulVec, Matrix.charpoly_map] at hCLeH_2
    have h0 := congrFun hCLeH_2 ⟨0, hDPos⟩
    have hlt : (χ.map (ev (PFC p) (fun _ : Fin s => m + 1) T).toRingHom).natDegree < d + 1 :=
      lt_of_le_of_lt Polynomial.natDegree_map_le
        (by rw [hχ, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega)
    rw [← hχ] at h0
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, hw', pow_zero, mul_one] at h0
    rw [Polynomial.eval_eq_sum_range' hlt, Finset.sum_range_succ'] at h0
    simp only [Polynomial.coeff_map, pow_zero, mul_one, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at h0
    have hs : ∑ k ∈ Finset.range d,
        ev (PFC p) _ T (χ.coeff (k + 1)) * (D * ev (PFC p) _ v P) ^ (k + 1) =
        (D * ev (PFC p) _ v P) *
          ∑ k ∈ Finset.range d, ev (PFC p) _ T (χ.coeff (k + 1)) * (D * ev (PFC p) _ v P) ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hP']
    simp only [map_neg, map_mul, map_sum, map_pow, hpullImpl, hPeriodPairEq_4]
    linear_combination (-1 : S) * h0 - hs
end Main
end Arithmetic.V.SubIffFam
end
end
end

/- P.M08174 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
section
namespace Arithmetic.V.SubIffFam
open Arithmetic.V.UniformlyEncardCond
/-- 用归纳法证明natDegreeMvPoly的上界。 -/
private theorem powBoundAux_357 (N c n : ℕ) : natDegreeMvPoly N c n ≤ 2 * c * (N + 2) ^ n := by
  induction n with
  | zero => simp only [natDegreeMvPoly, pow_zero]; omega
  | succ n ih =>
    rw [natDegreeMvPoly, pow_succ]
    nlinarith [Nat.mul_le_mul_left (N + 1) ih,
      Nat.le_mul_of_pos_right (2 * c) (show 0 < (N + 2) ^ n by positivity)]
/-- 由多项式不等式推出幂的上界。 -/
private theorem powBoundAux_234 {a N c n : ℕ} (hn : n ≤ a) :
    2 * c * (N + 2) ^ n ≤ arithmeticAux a (N + c) := by
  set B := a + (N + c) + 2 with hB
  have h1 : 1 ≤ B := by omega
  have h2 : 2 * c ≤ B ^ 2 := by nlinarith
  have h3 : (N + 2) ^ n ≤ B ^ a :=
    (Nat.pow_le_pow_left (by omega) n).trans (Nat.pow_le_pow_right h1 hn)
  have h4 : 2 + a ≤ (a + 10) ^ 2 := by nlinarith
  calc 2 * c * (N + 2) ^ n ≤ B ^ 2 * B ^ a := Nat.mul_le_mul h2 h3
    _ = B ^ (2 + a) := (pow_add B 2 a).symm
    _ ≤ B ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right h1 h4
    _ = arithmeticAux a (N + c) := rfl
/-- 由整数约束推出arithmeticAux的上界。 -/
private theorem hmonoLeSelfPowLe {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') (b : ℕ) :
    arithmeticAux a b ≤ G' b := by
  obtain ⟨⟨hmono, hcastAux⟩, hitAux⟩ := h
  have hidAux : id ≤ G := fun x =>
    ((show x ≤ a + x + 2 by omega).trans (Nat.le_self_pow (by positivity) _)).trans (hcastAux x)
  have h8Aux : b ≤ G^[8] b := Function.id_le_iterate_of_id_le hidAux 8 b
  calc arithmeticAux a b ≤ G b := hcastAux b
    _ ≤ G (G^[8] b) := hmono h8Aux
    _ = G^[9] b := (Function.iterate_succ_apply' G 8 b).symm
    _ ≤ G' b := hitAux b
/-- 由G'推出ArithCond_26。 -/
theorem powBoundArith : ArithCond_26 := by
  intro a G G' h N c n hn
  exact ⟨natDegreeMvPoly N c n, (powBoundAux_357 N c n).trans ((powBoundAux_234 hn).trans
    (hmonoLeSelfPowLe h _)), Arithmetic.submoduleMatrix.Loc.Sized.huSubsingletonOrNontrivial monotoneWittVector N c n⟩
end Arithmetic.V.SubIffFam
end
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial NumberField
open Arithmetic.modularCard (varLocalHeight)
open Arithmetic.V.DegreeOneTransfer (specialize)
open Arithmetic.V.EffectiveForm (BddDegA)
open Arithmetic.V.EffectiveForm.MatFld (MvPolyBddDegreeCond_2)
section Monomial
variable {γ α : Type}
/-- 化简后证明幂恒等式。 -/
private lemma eliminateMonomialPower {R : Type} [CommRing R] (c : γ → R) (i : γ ⊕ α) (e : ℕ)
    (p : MvPolynomial (γ ⊕ α) ℤ) :
    specialize c (X i ^ e * p) = Sum.elim (fun j => C (c j)) X i ^ e * specialize c p := by
  simp [specialize]
/-- 由map_sum推出和式恒等式。 -/
private lemma sumEq_136 {R ι : Type} [CommRing R] (c : γ → R) (s : Finset ι)
    (p : ι → MvPolynomial (γ ⊕ α) ℤ) : specialize c (∑ i ∈ s, p i) = ∑ i ∈ s, specialize c (p i) :=
  map_sum _ _ _
/-- 用归纳法证明specialize的上界。 -/
private lemma monomialDegreeAfterSubstitution {R : Type} [CommRing R] (c : γ → R)
    (s : γ ⊕ α →₀ ℕ) (k : ℤ) : (specialize c (monomial s k)).totalDegree ≤ s.degree := by
  induction s using Finsupp.induction with
  | zero =>
    rw [monomial_zero', specialize, aeval_C, MvPolynomial.algebraMap_apply, totalDegree_C]
    exact Nat.zero_le _
  | single_add i e s _ _ ih =>
    rw [monomial_single_add, eliminateMonomialPower, map_add, Finsupp.degree_single]
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ih)
    rcases i with j | l
    · rw [Sum.elim_inl, ← map_pow, totalDegree_C]
      exact Nat.zero_le _
    · rw [Sum.elim_inr, X_pow_eq_monomial]
      exact (totalDegree_monomial_le _ _).trans (by simp)
variable {F : Type} [Field F] [NumberField F]
/-- 用归纳法证明共轭绝对值的上界。 -/
private lemma houseLeDegree_2 (c : γ → 𝓞 F) {H : ℝ} (hH : 1 ≤ H)
    (hc : ∀ j, house (c j : F) ≤ H) (s : γ ⊕ α →₀ ℕ) (k : ℤ) (a : α →₀ ℕ) :
    house ((specialize c (monomial s k)).coeff a : F) ≤ |(k : ℝ)| * H ^ s.degree := by
  classical
  induction s using Finsupp.induction generalizing a with
  | zero =>
    rw [monomial_zero', specialize, aeval_C, MvPolynomial.algebraMap_apply, coeff_C]
    split_ifs
    · simp
    · simp [house]
  | single_add i e s _ _ ih =>
    rw [monomial_single_add, eliminateMonomialPower, map_add, Finsupp.degree_single, pow_add]
    have hk : 0 ≤ |(k : ℝ)| * H ^ s.degree := by positivity
    rcases i with j | l
    · rw [Sum.elim_inl, ← map_pow, coeff_C_mul]
      push_cast
      calc _ ≤ house (c j : F) ^ e * house ((specialize c (monomial s k)).coeff a : F) :=
            (house_mul_le _ _).trans
              (mul_le_mul_of_nonneg_right (house_pow _ _).le (house_nonneg _))
        _ ≤ H ^ e * (|(k : ℝ)| * H ^ s.degree) :=
            mul_le_mul (pow_le_pow_left₀ (house_nonneg _) (hc j) e) (ih a) (house_nonneg _)
              (by positivity)
        _ = _ := by ring
    · rw [Sum.elim_inr, X_pow_eq_monomial, coeff_monomial_mul']
      have hHe : 1 ≤ H ^ e := one_le_pow₀ hH
      split_ifs
      · rw [one_mul]
        nlinarith [ih (a - Finsupp.single l e)]
      · simpa [house] using by positivity
/-- 用归纳法证明共轭绝对值的上界。 -/
private lemma houseLeDegree (c : γ → 𝓞 F) (x : α → 𝓞 F) {H : ℝ}
    (hvAux : ∀ i, house ((Sum.elim c x i : 𝓞 F) : F) ≤ H) (s : γ ⊕ α →₀ ℕ) (k : ℤ) :
    house (Arithmetic.V.derivationAux_2 c x (monomial s k) : F) ≤ |(k : ℝ)| * H ^ s.degree := by
  induction s using Finsupp.induction with
  | zero => simp [Arithmetic.V.derivationAux_2]
  | single_add i e s _ _ ih =>
    have hX : Arithmetic.V.derivationAux_2 c x (X i) = Sum.elim c x i := by simp [Arithmetic.V.derivationAux_2]
    rw [monomial_single_add, map_mul, map_pow, hX, map_add, Finsupp.degree_single, pow_add]
    push_cast
    calc _ ≤ house ((Sum.elim c x i : 𝓞 F) : F) ^ e *
          house (Arithmetic.V.derivationAux_2 c x (monomial s k) : F) :=
          (house_mul_le _ _).trans (mul_le_mul_of_nonneg_right (house_pow _ _).le (house_nonneg _))
      _ ≤ H ^ e * (|(k : ℝ)| * H ^ s.degree) :=
          mul_le_mul (pow_le_pow_left₀ (house_nonneg _) (hvAux i) e) ih (house_nonneg _)
            (pow_nonneg ((house_nonneg _).trans (hvAux i)) e)
      _ = _ := by ring
end Monomial
/-- 借助单调性证明属于f.support。 -/
private lemma supportLePow {σ : Type} {f : MvPolynomial σ ℤ} {g : ℕ} (hf : BddDegA g f)
    {H : ℝ} (hH : 1 ≤ H) (t : (σ →₀ ℕ) → ℝ)
    (ht : ∀ s ∈ f.support, t s ≤ |(f.coeff s : ℝ)| * H ^ s.degree) :
    ∑ s ∈ f.support, t s ≤ 2 ^ g * H ^ g := by
  calc ∑ s ∈ f.support, t s ≤ ∑ s ∈ f.support, |(f.coeff s : ℝ)| * H ^ g :=
        Finset.sum_le_sum fun s hs => (ht s hs).trans <| mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hH ((le_totalDegree hs).trans hf.1)) (abs_nonneg _)
    _ = ((∑ s ∈ f.support, (f.coeff s).natAbs : ℕ) : ℝ) * H ^ g := by
        rw [← Finset.sum_mul]
        push_cast
        simp [Nat.cast_natAbs]
    _ ≤ 2 ^ g * H ^ g := by
        gcongr
        exact_mod_cast hf.2
variable {F : Type} [Field F] [NumberField F]
/-- 逐步推得共轭绝对值的上界。 -/
private lemma houseLeExp_3 {y : 𝓞 F} {L : ℝ} (h : varLocalHeight y ≤ L) :
    house (y : F) ≤ Real.exp L := by
  have hpos : 0 < max 1 (house (y : F)) := lt_max_of_lt_left one_pos
  calc house (y : F) ≤ max 1 (house (y : F)) := le_max_right _ _
    _ = Real.exp (varLocalHeight y) := (Real.exp_log hpos).symm
    _ ≤ Real.exp L := Real.exp_le_exp.mpr h
/-- 用归纳法证明乘积的上界。 -/
private lemma mulBoundAux_117 {a : ℕ} {G G' : ℕ → ℕ} (hGG' : MatIsSymmCases a G G') (g : ℕ) :
    2 * g ≤ G' g := by
  have hcastAux : ∀ b, (b + 2) ^ 2 ≤ G b := fun b =>
    (Nat.pow_le_pow_left (by omega) 2).trans ((Nat.pow_le_pow_right (by omega)
      (by nlinarith [Nat.zero_le a] : 2 ≤ (a + 10) ^ 2)).trans (hGG'.1.2 b))
  have hlt : ∀ b, b ≤ G b := fun b => (by nlinarith : b ≤ (b + 2) ^ 2).trans (hcastAux b)
  have hidAux : ∀ n b, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact fun b => le_rfl
    | succ n ih =>
      intro b
      rw [Function.iterate_succ_apply']
      exact (ih b).trans (hlt _)
  calc 2 * g ≤ (g + 2) ^ 2 := by nlinarith
    _ ≤ G g := hcastAux g
    _ ≤ G (G^[8] g) := hGG'.1.1 (hidAux 8 g)
    _ = G^[9] g := (Function.iterate_succ_apply' G 8 g).symm
    _ ≤ G' g := hGG'.2 g
/-- 由多项式不等式推出varLocalHeight的上界。 -/
private lemma logBound_21 {a : ℕ} {G G' : ℕ → ℕ} (hGG' : MatIsSymmCases a G G') {g : ℕ} {L : ℝ}
    (hL : 1 ≤ L)
    {y : 𝓞 F} (h : house (y : F) ≤ 2 ^ g * Real.exp L ^ g) : varLocalHeight y ≤ G' g * L := by
  have hB : 1 ≤ (2 : ℝ) ^ g * Real.exp L ^ g :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
      (one_le_pow₀ (Real.one_le_exp (by linarith)))
  have diffExp : Real.log ((2 : ℝ) ^ g * Real.exp L ^ g) = g * Real.log 2 + g * L := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp]
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) two_pos
    linarith
  have hG : (2 * g : ℝ) ≤ G' g := by exact_mod_cast mulBoundAux_117 hGG' g
  calc varLocalHeight y ≤ Real.log ((2 : ℝ) ^ g * Real.exp L ^ g) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB h)
    _ = g * Real.log 2 + g * L := diffExp
    _ ≤ 2 * g * L := by nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    _ ≤ G' g * L := mul_le_mul_of_nonneg_right hG (by linarith)
/-- 由线性关系推出该结论。 -/
theorem HeightResidueShortCoversData.hGGAsSum : IntermediateFieldSubmodMatrixData MvPolyBddDegreeCond_2 := by
  classical
  intro a G G' hGG' γ α f g hf
  refine ⟨fun R _ c => ?_, fun F _ _ c L hL hc => ?_⟩
  · rw [f.as_sum, sumEq_136]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
    exact (monomialDegreeAfterSubstitution c s _).trans ((le_totalDegree hs).trans hf.1)
  have hH : 1 ≤ Real.exp L := Real.one_le_exp (by linarith)
  refine ⟨fun a => logBound_21 hGG' hL ?_, fun x hx => logBound_21 hGG' hL ?_⟩
  · rw [f.as_sum, sumEq_136, coeff_sum]
    push_cast
    exact (house_sum_le_sum_house _ _).trans (supportLePow hf hH _ fun s _ =>
      houseLeDegree_2 c hH (fun j => houseLeExp_3 (hc j)) s _ a)
  · rw [f.as_sum, map_sum]
    push_cast
    have hvAux : ∀ i, house ((Sum.elim c x i : 𝓞 F) : F) ≤ Real.exp L := fun i =>
      houseLeExp_3 (by cases i <;> simp [hc, hx])
    exact (house_sum_le_sum_house _ _).trans (supportLePow hf hH _ fun s _ =>
      houseLeDegree c x hvAux s _)
end Arithmetic.V.SubIffFam
end
end
section
namespace Arithmetic.V.SubIffFam
/-- 用归纳法证明乘积的上界。 -/
private lemma mulLePow_11 (n : ℕ) : 2 * (n + 7) ≤ 2 ^ (n + 6) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n + 1 + 6 = n + 6 + 1 by omega, pow_succ]
    have : 1 ≤ 2 ^ (n + 6) := Nat.one_le_two_pow
    omega
/-- 由整数约束推出乘积的上界。 -/
private lemma mulLePow_38 {c E : ℕ} (hc : 2 ≤ c) (hE : 7 ≤ E) : 2 * c * E ≤ c ^ E := by
  obtain ⟨n, rfl⟩ : ∃ n, E = n + 7 := ⟨E - 7, by omega⟩
  have h1 : 2 ^ (n + 6) ≤ c ^ (n + 6) := Nat.pow_le_pow_left hc _
  have h2 := mulLePow_11 n
  calc 2 * c * (n + 7) = c * (2 * (n + 7)) := by ring
    _ ≤ c * c ^ (n + 6) := Nat.mul_le_mul_left _ (h2.trans h1)
    _ = c ^ (n + 7) := by ring
/-- 由整数约束推出幂的上界。 -/
private lemma sizeBound_6 {y c m E : ℕ} (hy : 2 ≤ y) (hc : 2 ≤ c) (hm : m ≤ c) (hE : 7 ≤ E) :
    (y ^ m * c) ^ E ≤ y ^ c ^ E := by
  have hy1 : 1 ≤ y := by omega
  have hcyAux : c ≤ y ^ c := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hy c)
  calc (y ^ m * c) ^ E = y ^ (m * E) * c ^ E := by rw [mul_pow, pow_mul]
    _ ≤ y ^ (c * E) * (y ^ c) ^ E :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hy1 (Nat.mul_le_mul_right _ hm))
          (Nat.pow_le_pow_left hcyAux E)
    _ = y ^ (2 * c * E) := by rw [← pow_mul, ← pow_add]; ring_nf
    _ ≤ y ^ c ^ E := Nat.pow_le_pow_right hy1 (mulLePow_38 hc hE)
/-- 由整数约束推出Monotone。 -/
private lemma monotoneAux_19 (a : ℕ) : Monotone (arithmeticAux a) := fun _ _ h =>
  Nat.pow_le_pow_left (by omega) _
/-- 由整数约束推出幂的上界。 -/
private lemma powBoundAux_438 (a : ℕ) : 7 ≤ (a + 10) ^ 2 :=
  (by norm_num : 7 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)
/-- 由整数约束推出幂至少为一。 -/
private lemma oneLePow_13 (a i b : ℕ) : 1 ≤ (arithmeticAux a)^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact Nat.one_le_pow _ _ (by omega)
/-- 由多项式不等式推出和式的上界。 -/
private lemma addLePow_45 (a b Q : ℕ) : arithmeticAux a (b + Q) ≤ (Q + 2) ^ arithmeticAux a b := by
  unfold arithmeticAux
  have hle : a + (b + Q) + 2 ≤ (Q + 2) ^ 1 * (a + b + 2) := by rw [pow_one]; nlinarith
  exact (Nat.pow_le_pow_left hle _).trans
    (sizeBound_6 (by omega) (by omega) (by omega) (powBoundAux_438 a))
/-- 由多项式不等式推出arithmeticAux的上界。 -/
private lemma powBoundAux_372 (a : ℕ) {x y M : ℕ} (hy : 2 ≤ y) (hM : 1 ≤ M) (hx : x ≤ y ^ M) :
    arithmeticAux a x ≤ y ^ arithmeticAux a M := by
  have toExt19 : 2 ≤ y ^ M := hy.trans (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ y) hM)
  have hle : a + y ^ M + 2 ≤ y ^ M * (a + M + 2) := by nlinarith
  calc arithmeticAux a x ≤ arithmeticAux a (y ^ M) := monotoneAux_19 a hx
    _ = (a + y ^ M + 2) ^ (a + 10) ^ 2 := rfl
    _ ≤ (y ^ M * (a + M + 2)) ^ (a + 10) ^ 2 := Nat.pow_le_pow_left hle _
    _ ≤ y ^ arithmeticAux a M := sizeBound_6 hy (by omega) (by omega) (powBoundAux_438 a)
/-- 用归纳法证明ArithCond_16。 -/
theorem succIterateSuccApply : ArithCond_16 := by
  intro a i b Q
  induction i with
  | zero => simpa using addLePow_45 a b Q
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (arithmeticAux a) (i + 1) b]
    exact powBoundAux_372 a (by omega) (oneLePow_13 a i b) ih
end Arithmetic.V.SubIffFam
end
end

/- P.M31405 -/
/- 估计本原元与范数形式所需的参数。 -/
section
open MvPolynomial
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF.PPM.WCP Arithmetic.V.WittTaylorExpansion.ToAlgHomApplyCoeToAlgHomTheory Arithmetic.V.WittTaylorExpansion.Affine
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier pull)
open Arithmetic.submoduleMatrix.ConstSaturation (elimInr_11)
open Arithmetic.WittVan (fac5)
/-- 由多项式不等式推出乘积的上界。 -/
private theorem mulLePow_39 (x y : ℕ) : 4 * (x * y) ≤ (x + y) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((x : ℤ) - y)]
/-- 由多项式不等式推出乘积的上界。 -/
private theorem factorialBound_18 {a s m k : ℕ} (h : s + (m + 1) ≤ a) :
    fac5 (s + 1) m ((m + 1) * k + 1) + 2 * (s + 1) * (m + 1) ≤ arithmeticAux a k := by
  obtain ⟨A, hA⟩ : ∃ A, A = a + k + 2 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (s + 1) * m := ⟨_, rfl⟩
  have hA2 : 2 ≤ A := by omega
  have hr : s + 1 ≤ a := by omega
  have hm : m + 1 ≤ a := by omega
  have hsq : a * a + 2 ≤ A ^ 2 := by
    have : a * a + 2 ≤ (a + k + 2) ^ 2 := by nlinarith
    rwa [← hA] at this
  have hak : a * k + 2 ≤ A ^ 2 := by
    have : a * k + 2 ≤ (a + k + 2) ^ 2 := by nlinarith
    rwa [← hA] at this
  have h1 : (s + 1) * (m + 1) + 2 ≤ A ^ 2 :=
    (Nat.add_le_add_right (Nat.mul_le_mul hr hm) 2).trans hsq
  have hmkImpl : (m + 1) * k ≤ a * k := Nat.mul_le_mul_right k hm
  have h2 : (m + 1) * k + 1 ≤ A ^ 2 := by omega
  have h4 : (m + 1) * k + 1 + 1 ≤ A ^ 2 := by omega
  have htA : t ≤ A ^ 2 := by
    have : t ≤ a * a := ht ▸ Nat.mul_le_mul hr (by omega)
    omega
  have h3 : t.factorial ≤ (A ^ 2) ^ t := (Nat.factorial_le_pow t).trans (Nat.pow_le_pow_left htA t)
  have h5 : ((m + 1) * k + 1 + 1) ^ t ≤ (A ^ 2) ^ t := Nat.pow_le_pow_left h4 t
  have hprodA : fac5 (s + 1) m ((m + 1) * k + 1) ≤ A ^ (4 + 4 * t) := by
    unfold fac5
    rw [← ht]
    calc ((s + 1) * (m + 1) + 2) * ((m + 1) * k + 1) * t.factorial * ((m + 1) * k + 1 + 1) ^ t
        ≤ A ^ 2 * A ^ 2 * (A ^ 2) ^ t * (A ^ 2) ^ t :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h5
      _ = A ^ (4 + 4 * t) := by ring
  have haddAux : 2 * (s + 1) * (m + 1) ≤ A ^ (4 + 4 * t) := by
    have h6Aux : A ^ 4 ≤ A ^ (4 + 4 * t) := Nat.pow_le_pow_right (by omega) (by omega)
    have h7 : 2 * A ^ 2 ≤ A ^ 2 * A ^ 2 := Nat.mul_le_mul_right _ (by omega)
    have h8Aux : 2 * (s + 1) * (m + 1) ≤ 2 * A ^ 2 := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 2 (by omega)
    calc 2 * (s + 1) * (m + 1) ≤ A ^ 2 * A ^ 2 := h8Aux.trans h7
      _ = A ^ 4 := by ring
      _ ≤ A ^ (4 + 4 * t) := h6Aux
  have hexpAux : 5 + 4 * t ≤ (a + 10) ^ 2 := by
    have h9Aux := mulLePow_39 (s + 1) m
    have h10Aux : (s + 1 + m) ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h11Aux : a ^ 2 + 5 ≤ (a + 10) ^ 2 := by nlinarith
    rw [ht]
    omega
  calc fac5 (s + 1) m ((m + 1) * k + 1) + 2 * (s + 1) * (m + 1)
      ≤ 2 * A ^ (4 + 4 * t) := by omega
    _ ≤ A * A ^ (4 + 4 * t) := Nat.mul_le_mul_right _ hA2
    _ = A ^ (5 + 4 * t) := by ring
    _ ≤ A ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) hexpAux
    _ = arithmeticAux a k := by rw [hA]; rfl
/-- 由整数约束推出幂的上界。 -/
private theorem powBoundAux_435 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) : G b ≤ G^[9] b := by
  have hidAux : id ≤ G := fun x => by
    have h1 : a + x + 2 ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
    have h2 : arithmeticAux a x ≤ G x := hG.2 x
    unfold arithmeticAux at h2
    change x ≤ G x
    omega
  rw [Function.iterate_succ_apply]
  exact Function.id_le_iterate_of_id_le hidAux 8 (G b)
/-- 改写后证明属于smDep2。 -/
private theorem renameMemSubmodDep_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {σ ι : Type}
    {e : σ → ι} (he : Function.Injective e) {γ : ℝ} {A : MatCoeffCarrier K n σ} (hA : A ∈ smDep2 p _ K 1 γ) :
    rename (elimInr_11 n e) A ∈ smDep2 p _ K 1 γ := by
  refine depIffSupp2.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := Arithmetic.submoduleMatrix.ConstSaturation.bEqFinsupp he hb
  rw [Arithmetic.submoduleMatrix.ConstSaturation.finsuppEq_23, Pi.one_comp]
  exact depIffSupp2.1 hA a ha
/-- 改写后证明属于idealDep。 -/
private theorem pullMemIdealDep {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {σ ι : Type}
    {e : σ → ι} (he : Function.Injective e) {c : ℝ} {A R : MatCoeffCarrier K n σ} (hR : R ∈ idealDep p c A) :
    pull p K n e R ∈ idealDep p c (pull p K n e A) := by
  have hle : idealDep p c A ≤ (idealDep p c (pull p K n e A)).comap (pull p K n e).toRingHom := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨I, hI, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Arithmetic.submoduleMatrix.ConstSaturation.pullEqFinsupp p K he]
    refine Ideal.subset_span ⟨_, ?_, rfl⟩
    rw [Arithmetic.submoduleMatrix.ConstSaturation.finsuppEq_23, Pi.one_comp]
    exact hI
  exact hle hR
/-- 分情形证明TaylorExpansionCond。 -/
theorem clearElim : TaylorExpansionCond := by
  intro clear elim a G G' hstepA s n k hsn hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set κ := fac5 (s + 1) m ((m + 1) * k + 1) with hLog6
  refine ⟨κ + 2 * (s + 1) * (m + 1),
    (factorialBound_18 hsn).trans
      ((hstepA.1.2 k).trans ((powBoundAux_435 hstepA.1 k).trans (hstepA.2 k))),
    fun p _ hp K _ _ _ Q hAevalGtElim realAux_53 => ?_⟩
  classical
  obtain ⟨Qs, hClear, hclAux⟩ := clear p K (Fin s) (m + 1) k Q hn realAux_53
  have algebraMapAux_167 : ev K _ (elimAevalEq p K s (m + 1)) Qs = Q := by
    have h1 := hclAux (MatCoeffCarrier K (m + 1) (Fin s)) 1 (aevalId p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, depEqQ] at h1
    exact h1
  have hQsNeMapZero : Qs ≠ 0 := fun h => hAevalGtElim (by rw [← algebraMapAux_167, h, map_zero])
  have he : Function.Injective (finSuccEquiv s).symm := (finSuccEquiv s).symm.injective
  have heAux : Function.Injective (finSuccEquiv s) := (finSuccEquiv s).injective
  have hback :
      pull p K (m + 1) (finSuccEquiv s) (pull p K (m + 1) (finSuccEquiv s).symm Qs) = Qs := by
    rw [Arithmetic.submoduleMatrix.ConstSaturation.pullEqRename, Arithmetic.submoduleMatrix.ConstSaturation.pullEqRename, rename_rename]
    convert rename_id_apply Qs
    funext v
    exact Subtype.ext (Prod.ext (by simp [elimInr_11]) rfl)
  have hPolyEq_5 : pull p K (m + 1) (finSuccEquiv s).symm Qs ≠ 0 := fun h0 =>
    hQsNeMapZero (by rw [← hback, h0, map_zero])
  have hPullEqBy_2 : pull p K (m + 1) (finSuccEquiv s).symm Qs ∈ smDep2 p _ K 1 (((m + 1) * k : ℕ) : ℝ) := by
    rw [Arithmetic.submoduleMatrix.ConstSaturation.pullEqRename]
    exact renameMemSubmodDep_2 he hClear
  obtain ⟨h', δ, hAlgebraMapDistinct_2, hTwistEq, hMulBound_30, hElim_4⟩ := elim p K (s + 1) m ((m + 1) * k + 1)
    (pull p K (m + 1) (finSuccEquiv s).symm Qs) (((m + 1) * k : ℕ) : ℝ) (by omega)
    (lt_of_le_of_lt (Nat.le_add_right _ _) hp) hPolyEq_5 hPullEqBy_2 (by push_cast; linarith)
  set h := rename (finSuccEquiv s) h' with isLocalAux
  have listHeightLog : h ≠ 0 := fun h0 =>
    hAlgebraMapDistinct_2 ((rename_injective _ heAux).eq_iff.1 (h0.trans (map_zero _).symm))
  have hhom : h.IsHomogeneous δ := hTwistEq.rename_isHomogeneous
  have valuationSubringAux_116 : grpOver p (fun _ : Option (Fin s) => m + 1) K h ∈
      idealDep p (((2 * ((s + 1) * m) + 1 + (s + 1) : ℕ) : ℝ)) Qs := by
    have h1 := pullMemIdealDep (p := p) (K := K) (n := m + 1) heAux hElim_4
    rw [hback, Arithmetic.submoduleMatrix.ConstSaturation.pullEqGrpOver] at h1
    convert h1 using 2
    push_cast
    ring
  have hspanA := rMemSm hClear (grpDep (fun _ => hn) hhom) valuationSubringAux_116
  obtain ⟨subgroupAux_8, hG⟩ : ∃ subgroupAux_8 : Set (MatCoeffCarrier K (m + 1) (Fin s)), subgroupAux_8 = {x | ∃ J : ProjH fun _ : Fin s => m + 1,
      idlEqP p 1 J ≤ ((2 * (s + 1) * (m + 1) : ℕ) : ℝ) ∧
      ∃ A ∈ smDep p (fun _ : Fin s => m + 1) K 1 ((κ + 2 * (s + 1) * (m + 1) : ℕ) : ℝ),
        x = A * D p K J Q} :=
    ⟨_, rfl⟩
  set c := 2 * ((s + 1) * m) + 1 + (s + 1) with hc
  have hc0 : c ≤ 2 * (s + 1) * (m + 1) := by rw [hc]; nlinarith
  have key : ∀ I : ProjH fun _ : Option (Fin s) => m + 1, idlEqP p 1 I ≤ ((c : ℕ) : ℝ) →
      ∀ A ∈ smDep p (fun _ : Option (Fin s) => m + 1) K 1 (δ : ℝ),
      ev K _ (elimAevalEq p K s (m + 1)) (D p K I Qs * A) ∈ Submodule.span K subgroupAux_8 := by
    intro I hI A hA
    have hw := finsuppLePow (p := p) hn hI
    obtain ⟨t, cf, hexpAux, hcf⟩ := finsuppBound_4 (k := k) (N := c * p ^ (m + 1 - 1) + 1)
      (Nat.succ_pos _) hclAux I (by push_cast at hw ⊢; linarith)
    rw [map_mul, hexpAux, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases hcJ : cf J = 0
    · rw [hcJ, zero_mul, zero_mul]
      exact zero_mem _
    obtain ⟨hJI, hcF⟩ := hcf J hcJ
    have hA' : A ∈ smDep p _ K 1 (κ : ℝ) :=
      depIffSupp.2 fun a ha => (depIffSupp.1 hA a ha).trans (by exact_mod_cast hMulBound_30)
    have h1 : cf J ∈ smDep p _ K 1 ((c : ℕ) : ℝ) := fMemSubmodDep hn hcF (hJI.trans hw)
    have h2 := mulDep h1 (submodDepMembership_5 hn hA')
    refine Submodule.subset_span ?_
    rw [hG]
    refine ⟨J, (cBound_3 hn (hJI.trans hw)).trans (by exact_mod_cast hc0),
      cf J * ev K _ (elimAevalEq p K s (m + 1)) A,
      depIffSupp.2 fun a ha => (depIffSupp.1 h2 a ha).trans ?_, by ring⟩
    have : c + κ ≤ κ + 2 * (s + 1) * (m + 1) := by omega
    exact_mod_cast this
  have hσ : ev K _ (elimAevalEq p K s (m + 1)) (grpOver p (fun _ : Option (Fin s) => m + 1) K h) ∈
      Submodule.span K subgroupAux_8 := by
    refine (Submodule.span_le
      (p := (Submodule.span K subgroupAux_8).comap (ev K _ (elimAevalEq p K s (m + 1))).toLinearMap)).2 ?_ hspanA
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  rw [grpOverEq_9 hn] at hσ
  subst hG
  obtain ⟨r, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  have hg : ∀ i, ∃ J : ProjH fun _ : Fin s => m + 1, idlEqP p 1 J ≤ ((2 * (s + 1) * (m + 1) : ℕ) : ℝ) ∧
      ∃ A ∈ smDep p (fun _ : Fin s => m + 1) K 1 ((κ + 2 * (s + 1) * (m + 1) : ℕ) : ℝ),
        (g i : MatCoeffCarrier K (m + 1) (Fin s)) = A * D p K J Q := fun i => (g i).2
  choose J hJA A hA hgA using hg
  refine ⟨r, J, fun i => f i • A i, pNeTotalDegree K s h, aevalNeZero_7 hhom listHeightLog,
    (totalDegreeBound_7 hhom).trans (hMulBound_30.trans (Nat.le_add_right _ _)), ?_,
    fun i => ⟨hJA i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgA i]
  exact (smul_mul_assoc _ _ _).symm
end Arithmetic.V.SubIffFam
end
end

/- P.M25169 -/
/- 通过整系数模型和范数界控制分母。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps
open NumberField Module Arithmetic.modularCard Arithmetic.AdditivePointCond_2 Arithmetic.AdditivePointCond_2.PlaceSubmodCond
open scoped nonZeroDivisors
namespace ArithAllDegreesFormCond_61
variable {F : Type} {ζ : Type} [Fintype ζ]
/-- 取intCoeff为∏ i, max (f (z i)) 1。 -/
def intCoeff (f : F → ℝ) (z : ζ → F) : ℝ := ∏ i, max (f (z i)) 1
omit [Fintype ζ] in
/-- 由prod_induction推出乘积至少为一。 -/
theorem oneLeMax_3 (s : Finset ζ) (f : F → ℝ) (z : ζ → F) : 1 ≤ ∏ i ∈ s, max (f (z i)) 1 := by
  exact Finset.prod_induction _ (fun x : ℝ => 1 ≤ x)
      (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb)
    le_rfl fun _ _ => le_max_right _ _
/-- 由oneLeMax_3推出intCoeff至少为一。 -/
theorem oneBound_179 (f : F → ℝ) (z : ζ → F) : 1 ≤ intCoeff f z := oneLeMax_3 _ f z
/-- 由trans_le推出intCoeff为正。 -/
theorem valuePos_132 (f : F → ℝ) (z : ζ → F) : 0 < intCoeff f z := one_pos.trans_le (oneBound_179 f z)
/-- 逐步推得intCoeff的上界。 -/
theorem mulProdEraseMemUnivLe (f : F → ℝ) (z : ζ → F) (i : ζ) : f (z i) ≤ intCoeff f z := by
  classical
  rw [intCoeff, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  calc f (z i) ≤ max (f (z i)) 1 := le_max_left _ _
    _ ≤ max (f (z i)) 1 * ∏ j ∈ Finset.univ.erase i, max (f (z j)) 1 :=
      le_mul_of_one_le_right (zero_le_one.trans (le_max_right _ _)) (oneLeMax_3 _ f z)
/-- 由prod_eq_one推出intCoeff为一。 -/
theorem oneEq_188 {f : F → ℝ} {z : ζ → F} (h : ∀ i, f (z i) ≤ 1) : intCoeff f z = 1 :=
  Finset.prod_eq_one fun i _ => max_eq_right (h i)
/-- 由Real.log_prod推出对数恒等式。 -/
theorem logEq_124 (f : F → ℝ) (z : ζ → F) : Real.log (intCoeff f z) = ∑ i,
    Real.log (max (f (z i)) 1) :=
  Real.log_prod fun _ _ => (one_pos.trans_le (le_max_right _ _)).ne'
/-- 改写后证明y.posLog恒等式。 -/
theorem posLogEqLog_3 {y : ℝ} (hy : 0 ≤ y) : y.posLog = Real.log (max y 1) := by
  rcases le_or_gt y 1 with h | h
  · rw [max_eq_right h, Real.log_one, Real.posLog_apply, max_eq_left (Real.log_nonpos hy h)]
  · rw [max_eq_left h.le, Real.posLog_apply, max_eq_right (Real.log_nonneg h.le)]
variable [Field F] [NumberField F]
/-- 以求和定义stageMultiplicity。 -/
def stageMultiplicity (z : ζ → F) (v : FinitePlace F) : ℕ :=
  ∑ i, (-FractionalIdeal.count F v.maximalIdeal (FractionalIdeal.spanSingleton (𝓞 F)⁰ (z i))).toNat
/-- 改写后证明幂恒等式。 -/
theorem toNatEqMax_2 {N : ℝ} (hN : 1 < N) (k : ℤ) : N ^ k.toNat = max (N ^ k) 1 := by
  rcases le_or_gt 0 k with hk | hk
  · rw [← zpow_natCast, Int.toNat_of_nonneg hk, max_eq_left (one_le_zpow₀ hN.le hk)]
  · rw [Int.toNat_of_nonpos hk.le, pow_zero, max_eq_right (zpow_lt_one_of_neg₀ hN hk).le]
/-- 分情形证明幂恒等式。 -/
theorem powEq_335 (z : ζ → F) (v : FinitePlace F) :
    idealAbsNorm_6 v ^ stageMultiplicity z v = intCoeff v z := by
  rw [stageMultiplicity, ← Finset.prod_pow_eq_pow_sum, intCoeff]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hz : z i = 0
  · simp [hz, FractionalIdeal.spanSingleton_zero, FractionalIdeal.count_zero]
  · rw [toNatEqMax_2 (NumFieldFinitePlaceCond_18.oneStrictBound_16 v), ← NumFieldFinitePlaceCond_18.idealEq_11 v hz]
/-- 用反证法证明stageMultiplicity为零。 -/
theorem valueEqZero_600 {z : ζ → F} {v : FinitePlace F} (h : intCoeff v z = 1) :
    stageMultiplicity z v = 0 := by
  by_contra hNeA
  have := one_lt_pow₀ (NumFieldFinitePlaceCond_18.oneStrictBound_16 v) hNeA
  rw [powEq_335, h] at this
  exact lt_irrefl _ this
/-- 用反证法证明所需的T存在。 -/
theorem valuationDistinct_4 (z : ζ → F) : ∃ T : Finset (FinitePlace F), ∀ v ∉ T, ∀ i, v (z i) ≤ 1 := by
  have hfin : ∀ i, {v : FinitePlace F | 1 < v (z i)}.Finite := by
    intro i
    by_cases hz : z i = 0
    · refine Set.finite_empty.subset fun v hvAux => ?_
      simp only [Set.mem_ofPred_eq, hz, map_zero] at hvAux
      linarith
    · exact (FinitePlace.hasFiniteMulSupport hz).subset fun v hvAux => ne_of_gt hvAux
  refine ⟨(Set.finite_iUnion hfin).toFinset, fun v hvAux i => ?_⟩
  by_contra h
  exact hvAux ((Set.finite_iUnion hfin).mem_toFinset.2 (Set.mem_iUnion.2 ⟨i, lt_of_not_ge h⟩))
/-- 用反证法证明所需的y存在。 -/
theorem normEqLog {x : F} (h : ∀ v : FinitePlace F, v x ≤ 1) : ∃ y : 𝓞 F, (y : F) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, by simp⟩
  have hmem : x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [NumFieldFinitePlaceCond_18.heightOneSpectrumIff one_ne_zero hx]
    intro v
    rw [FractionalIdeal.count_one]
    have hvAux := h (FinitePlace.mk v)
    rw [NumFieldFinitePlaceCond_18.idealEq_11 _ hx, FinitePlace.maximalIdeal_mk] at hvAux
    by_contra hlt
    have := one_lt_zpow₀ (NumFieldFinitePlaceCond_18.oneStrictBound_16 (FinitePlace.mk v))
        (neg_pos.2 (not_le.1 hlt))
    linarith
  obtain ⟨y, hy⟩ := (FractionalIdeal.mem_one_iff _).1 hmem
  exact ⟨y, hy⟩
/-- 改写后证明共轭绝对值的上界。 -/
theorem normLeHeight {x : F} {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _
/-- 改写后证明varLocalHeight的上界。 -/
theorem logBound_127 {x : 𝓞 F} {ν : ℝ} (hν : 0 ≤ ν) (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp ν) :
    varLocalHeight x ≤ ν := by
  rw [varLocalHeight, ← Real.log_exp ν]
  exact Real.log_le_log (lt_max_of_lt_left one_pos)
      (max_le (Real.one_le_exp hν) (normLeHeight (Real.exp_pos ν).le h))
/-- 改写后证明所需的n存在。 -/
theorem existsNumFieldValEq {I : FractionalIdeal (𝓞 F)⁰ F} {z : ζ → F}
    (hI : ∀ a ∈ I, ∀ v : FinitePlace F, v a * intCoeff v z ≤ 1) {u : F} (hu : u ∈ I)
    (hu0 : u ≠ 0) {ν : ℝ}
    (hν : 0 ≤ ν) (hw : ∀ w : InfinitePlace F, w u * intCoeff w z ≤ Real.exp ν) :
    ∃ (n : 𝓞 F) (m : ζ → 𝓞 F), n ≠ 0 ∧ (n : F) = u ∧ varLocalHeight n ≤ ν ∧ ∀ i, (m i : F) = n * z i ∧
        varLocalHeight (m i) ≤ ν := by
  have hfin : ∀ v : FinitePlace F, v u ≤ 1 := fun v =>
    (le_mul_of_one_le_right (by positivity) (oneBound_179 v z)).trans (hI u hu v)
  obtain ⟨n, hn⟩ := normEqLog hfin
  have hfin' : ∀ i, ∀ v : FinitePlace F, v (u * z i) ≤ 1 := fun i v => by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left (mulProdEraseMemUnivLe v z i) (by positivity)).trans (hI u hu v)
  choose m hm using fun i => normEqLog (hfin' i)
  refine ⟨n, m, ?_, hn, logBound_127 hν fun w => ?_, fun i => ⟨by rw [hm, hn], logBound_127 hν fun w => ?_⟩⟩
  · rintro rfl
    exact hu0 (by simp [← hn])
  · rw [hn]
    exact (le_mul_of_one_le_right (by positivity) (oneBound_179 w z)).trans (hw w)
  · rw [hm, map_mul]
    exact (mul_le_mul_of_nonneg_left (mulProdEraseMemUnivLe w z i) (by positivity)).trans (hw w)
/-- 改写后证明所需的u存在。 -/
theorem uNeIdeal (hB : NumFieldFractionalIdealCond) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (L : InfinitePlace F → ℝ)
    (h : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≤
        Real.exp (∑ w, (w.mult : ℝ) * L w)) :
    ∃ u ∈ (I : FractionalIdeal (𝓞 F)⁰ F), ∀ w : InfinitePlace F,
      finrankExp F * Real.exp (L w) ≤ w u ∧ w u ≤ 3 * finrankExp F * Real.exp (L w) := by
  refine hB F I (fun w => Real.exp (L w)) (Units.ne_zero I) (fun w => Real.exp_pos _) ?_
  rw [Real.exp_sum] at h
  simpa only [← Real.exp_nat_mul] using h
/-- 由线性关系推出两项非零。 -/
theorem uNeZero_2 {u : F} {N : InfinitePlace F → ℝ} (hN : ∀ w, 0 < N w)
    (h : ∀ w : InfinitePlace F, N w ≤ w u) :
    u ≠ 0 := by
  rintro rfl
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have := h w
  rw [map_zero] at this
  linarith [hN w]
/-- 整理多项式得对数恒等式。 -/
theorem infinitePlaceEqFinrank_9 (z : ζ → F) (c : ℝ) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * (c - Real.log (intCoeff w z)) =
      finrank ℚ F * c - ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (intCoeff w z) := by
  have hmult : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  rw [← hmult, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun w _ => by ring
omit [NumberField F] in
/-- 清分母后证明乘积的上界。 -/
theorem mulLeExp_8 {z : ζ → F} {w : InfinitePlace F} {x c ν M : ℝ} (hM : 0 < M)
    (hx : x ≤ M * Real.exp (c - Real.log (intCoeff w z))) (hc : c ≤ ν - Real.log M) : x * intCoeff w z ≤
        Real.exp ν := by
  have he := valuePos_132 w z
  calc x * intCoeff w z ≤ M * Real.exp (c - Real.log (intCoeff w z)) * intCoeff w z :=
        mul_le_mul_of_nonneg_right hx he.le
    _ = Real.exp (Real.log M + c) := by
        rw [Real.exp_sub, Real.exp_log he, Real.exp_add, Real.exp_log hM]
        field_simp
    _ ≤ Real.exp ν := Real.exp_le_exp.2 (by linarith)
/-- 改写后证明logRootDiscr非负。 -/
theorem valueNonneg_11 : 0 ≤ logRootDiscr F := by
  rw [logRootDiscr]
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  have := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast this
/-- 由多项式不等式推出对数的上界。 -/
theorem logBound_241 : Real.log 6 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith
/-- 改写后证明维数为正。 -/
theorem valuePos_38 : 0 < finrankExp F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [finrankExp]
  positivity
/-- 由多项式不等式推出对数的上界。 -/
theorem logLeMul_13 : Real.log (3 * finrankExp F) ≤ 2 * cfAux_2 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hl := Real.log_nonneg hd
  have hr := valueNonneg_11 (F := F)
  have hd0Aux : (finrank ℚ F : ℝ) ≠ 0 := by linarith
  have : Real.log (3 * finrankExp F) = Real.log 6 + 2 * Real.log
      (finrank ℚ F) + logRootDiscr F := by
    rw [finrankExp, show (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscr F)) =
      6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscr F) by ring,
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_mul (by norm_num) (pow_ne_zero 2 hd0Aux),
      Real.log_pow, Real.log_exp]
    push_cast
    ring
  rw [this, cfAux_2]
  nlinarith [logBound_241, mul_nonneg hl hr]
end ArithAllDegreesFormCond_61
open ArithAllDegreesFormCond_61 in
/-- 用反证法证明该结论。 -/
theorem valuationDistinctOneEq : ArithAllDegreesFormCond_61 := by
  intro hB F _ _ ζ _ z ν hν
  classical
  obtain ⟨T, hT⟩ := valuationDistinct_4 z
  have hexc : ∀ v ∉ T, intCoeff (⇑v) z = 1 := fun v hvAux => oneEq_188 (hT v hvAux)
  have hsupp : (Function.support fun v : FinitePlace F => (stageMultiplicity z v : ℤ)).Finite := by
    refine T.finite_toSet.subset fun v hvAux => ?_
    by_contra h
    exact hvAux (by simp [valueEqZero_600 (hexc v h)])
  obtain ⟨I, hIdealIff, hKindHsupp⟩ := hcountFractionalIdeal F (fun v => (stageMultiplicity z v : ℤ)) hsupp
  have hmem : ∀ a ∈ (I : FractionalIdeal (𝓞 F)⁰ F), ∀ v : FinitePlace F, v a * intCoeff v z ≤ 1 := by
    intro a ha v
    have h : v a ≤ idealAbsNorm_6 v ^ (-(stageMultiplicity z v : ℤ)) := (hIdealIff a).1 ha v
    rw [zpow_neg, zpow_natCast, powEq_335] at h
    calc v a * intCoeff v z ≤ (intCoeff v z)⁻¹ * intCoeff v z :=
          mul_le_mul_of_nonneg_right h (valuePos_132 _ _).le
      _ = 1 := inv_mul_cancel₀ (valuePos_132 _ _).ne'
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) :
      ℝ) := ⟨_, rfl⟩
  have hA0Aux : 0 < A := by rw [hA, hKindHsupp]; exact Real.exp_pos _
  have hLogLeAdd_3 : Real.log A = ∑ v ∈ T, Real.log (intCoeff v z) := by
    rw [hA, hKindHsupp, Real.log_exp, finsum_eq_sum_of_support_subset _ (s := T) ?_]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Int.cast_natCast, ← Real.log_pow, powEq_335]
    · intro v hvAux
      by_contra h
      exact hvAux (by simp [valueEqZero_600 (hexc v h)])
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (intCoeff w z) :=
      ⟨_, rfl⟩
  have carrier15 : ∑ i, Height.logHeight₁ (z i) = P + Real.log A := by
    rw [hLogLeAdd_3, hP]
    have hfin : ∀ i, ∑ᶠ v : FinitePlace F, (v (z i)).posLog = ∑ v ∈ T,
        Real.log (max (v (z i)) 1) := by
      intro i
      rw [finsum_eq_sum_of_support_subset _ (s := T) ?_]
      · exact Finset.sum_congr rfl fun v _ => posLogEqLog_3 (by positivity)
      · intro v hvAux
        by_contra h
        exact hvAux (by
          show (v (z i)).posLog = 0
          rw [posLogEqLog_3 (by positivity), max_eq_right (hT v h i), Real.log_one])
    have hinf : ∀ i, ∑ w : InfinitePlace F, (w.mult : ℝ) * (w (z i)).posLog =
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (z i)) 1) := fun i =>
      Finset.sum_congr rfl fun w _ => by rw [posLogEqLog_3 (by positivity)]
    simp only [logHeight₁_eq, hinf, hfin, Finset.sum_add_distrib, logEq_124, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_comm
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ0 : 0 < finrankExp F := valuePos_38
  have h3μ : 0 < 3 * finrankExp F := by positivity
  have hcov := logLeMul_13 (F := F)
  have absoluteValueAux_13 : P + Real.log A ≤ finrank ℚ F * (ν - Real.log (3 * finrankExp F)) := by
    rw [← carrier15]
    have hsum : ∑ i, AbcStatement.ht (z i) = (∑ i, Height.logHeight₁ (z i)) / finrank ℚ F := by
      simp only [AbcStatement.ht, Finset.sum_div]
    rw [hsum] at hν
    have h2 : (∑ i, Height.logHeight₁ (z i)) / finrank ℚ F ≤ ν - Real.log (3 * finrankExp F) := by
      linarith
    rwa [div_le_iff₀ hd, mul_comm] at h2
  have real32 : 0 ≤ ν := by
    have hfe : 0 ≤ cfAux_2 F := by
      have hl := Real.log_nonneg (show (1 : ℝ) ≤
          finrank ℚ F by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F))
      rw [cfAux_2]
      linarith [valueNonneg_11 (F := F)]
    have hRkE : 0 ≤ ∑ i, AbcStatement.ht (z i) :=
      Finset.sum_nonneg fun i _ => div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    linarith
  obtain ⟨c₀, hc₀⟩ : ∃ c : ℝ, c = (Real.log A + P) / finrank ℚ F := ⟨_, rfl⟩
  have hLogEqDivLeIff_2 : c₀ ≤ ν - Real.log (3 * finrankExp F) := by rw [hc₀, div_le_iff₀ hd]; linarith
  have hInfinitePlaceEqLog : ∑ w : InfinitePlace F, (w.mult : ℝ) * (c₀ - Real.log (intCoeff w z)) = Real.log A := by
    rw [infinitePlaceEqFinrank_9, ← hP, hc₀, mul_div_cancel₀ _ hd.ne', add_sub_cancel_right]
  obtain ⟨u₀, hLogAux_12, minimalPeriodA⟩ := uNeIdeal hB I (fun w => c₀ - Real.log (intCoeff w z))
    (by rw [← hA, hInfinitePlaceEqLog, Real.exp_log hA0Aux])
  have hMulPosDistinct_2 : u₀ ≠ 0 := uNeZero_2 (fun w => mul_pos hμ0 (Real.exp_pos _)) fun w => (minimalPeriodA w).1
  obtain ⟨n₀, m₀, hFractionalIdeal_6, hn₀, hl₀, hm₀⟩ := existsNumFieldValEq hmem hLogAux_12 hMulPosDistinct_2 real32 fun w =>
    mulLeExp_8 h3μ (minimalPeriodA w).2 hLogEqDivLeIff_2
  obtain ⟨u₁, hLogFinrankExp, hu₁⟩ := uNeIdeal hB I
      (fun w => ν - Real.log (3 * finrankExp F) - Real.log (intCoeff w z))
    (by
      rw [← hA, infinitePlaceEqFinrank_9, ← hP, ← Real.exp_log hA0Aux]
      exact Real.exp_le_exp.2 (by linarith))
  have hMulPosDistinct : u₁ ≠ 0 := uNeZero_2 (fun w => mul_pos hμ0 (Real.exp_pos _)) fun w => (hu₁ w).1
  obtain ⟨n₁, m₁, hAddVal, hn₁, hl₁, hm₁⟩ := existsNumFieldValEq hmem hLogFinrankExp hMulPosDistinct real32 fun w =>
    mulLeExp_8 h3μ (hu₁ w).2 le_rfl
  refine ⟨fun s => bif s then n₁ else n₀, fun s => bif s then m₁ else m₀, ?_, ?_, ?_⟩
  · intro s
    cases s
    · exact ⟨hFractionalIdeal_6, hl₀, hm₀⟩
    · exact ⟨hAddVal, hl₁, hm₁⟩
  · intro v hvAux
    show ν - 2 ≤ Real.log (v (n₁ : F))
    rw [hn₁]
    have h := (hu₁ v).1
    rw [oneEq_188 hvAux, Real.log_one, sub_zero] at h
    have hpos : 0 < finrankExp F * Real.exp (ν - Real.log (3 * finrankExp F)) :=
        mul_pos hμ0 (Real.exp_pos _)
    have diffExp := Real.log_le_log hpos h
    rw [Real.log_mul hμ0.ne' (Real.exp_pos _).ne', Real.log_exp,
        Real.log_mul (by norm_num) hμ0.ne'] at diffExp
    have h3 : Real.log 3 ≤ 2 := (Real.log_le_log (by norm_num) (by norm_num : (3 : ℝ) ≤ 6)).trans
        logBound_241
    linarith
  · intro S hS
    show ∑ v ∈ S, -Real.log (v (n₀ : F)) ≤ _
    rw [hn₀]
    have hpos : ∀ v : FinitePlace F, 0 < v u₀ := fun v => FinitePlace.pos_iff.mpr hMulPosDistinct_2
    obtain ⟨U, hU⟩ : ∃ U : Finset (FinitePlace F), U =
        T ∪ S ∪ (FinitePlace.hasFiniteMulSupport hMulPosDistinct_2).toFinset :=
      ⟨_, rfl⟩
    have hSU : S ⊆ U := by rw [hU]; intro v hvAux; simp [hvAux]
    have hTU : T ⊆ U := by rw [hU]; intro v hvAux; simp [hvAux]
    have hprodA : ∑ v ∈ U, Real.log (v u₀) = -∑ w : InfinitePlace F,
        (w.mult : ℝ) * Real.log (w u₀) := by
      have h := prod_abs_eq_one hMulPosDistinct_2
      rw [finprod_eq_prod_of_mulSupport_subset _ (s := U) fun v hvAux => by
        rw [hU]; exact Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 hvAux)] at h
      have hl := congrArg Real.log h
      rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ =>
          pow_ne_zero _ (InfinitePlace.pos_iff.mpr hMulPosDistinct_2).ne')
              (Finset.prod_ne_zero_iff.2 fun v _ => (hpos v).ne'),
        Real.log_prod fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hMulPosDistinct_2).ne',
        Real.log_prod fun v _ => (hpos v).ne'] at hl
      simp only [Real.log_pow] at hl
      linarith
    have hexcU : ∑ v ∈ U, Real.log (intCoeff v z) = Real.log A := by
      rw [hLogLeAdd_3]
      refine (Finset.sum_subset hTU fun v _ hvAux => ?_).symm
      rw [hexc v hvAux, Real.log_one]
    have hinf : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w u₀) ≤
        finrank ℚ F * Real.log (3 * finrankExp F) + Real.log A := by
      calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w u₀)
          ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) *
              ((Real.log (3 * finrankExp F) + c₀) - Real.log (intCoeff w z)) := by
            refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have h := (minimalPeriodA w).2
            have := Real.log_le_log (InfinitePlace.pos_iff.mpr hMulPosDistinct_2) h
            rw [Real.log_mul h3μ.ne' (Real.exp_pos _).ne', Real.log_exp] at this
            linarith
        _ = finrank ℚ F * Real.log (3 * finrankExp F) + Real.log A := by
            rw [infinitePlaceEqFinrank_9, ← hP, hc₀, mul_add, mul_div_cancel₀ _ hd.ne']
            ring
    calc ∑ v ∈ S, -Real.log (v u₀) = ∑ v ∈ S, -Real.log (v u₀ * intCoeff v z) := by
          refine Finset.sum_congr rfl fun v hvAux => ?_
          rw [oneEq_188 (hS v hvAux), mul_one]
      _ ≤ ∑ v ∈ U, -Real.log (v u₀ * intCoeff v z) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hSU fun v _ _ => ?_
          exact neg_nonneg.2 (Real.log_nonpos (mul_pos (hpos v) (valuePos_132 _ _)).le
              (hmem u₀ hLogAux_12 v))
      _ = -∑ v ∈ U, Real.log (v u₀) - ∑ v ∈ U, Real.log (intCoeff v z) := by
          rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Real.log_mul (hpos v).ne' (valuePos_132 _ _).ne']
          ring
      _ ≤ finrank ℚ F * (2 * cfAux_2 F) := by
          rw [hprodA, hexcU, neg_neg]
          nlinarith [mul_le_mul_of_nonneg_left hcov hd.le]
end Arithmetic.AllDegreesForm.UniformVojtaSteps
end
end
