import Conjectures.Goldbach.AlreadSumProduct.UltrafilterFrames2
import Conjectures.Goldbach.AlreadSumProduct.TaylorHenselLifting2
import Conjectures.Goldbach.AlreadSumProduct.GrowthFunctionSizes2
import Conjectures.Goldbach.AlreadSumProduct.GrowthFunctionSizes3
import Conjectures.Goldbach.AlreadSumProduct.GrowthFunctionSizes4
import Conjectures.Goldbach.AlreadRationalInjection.VanishingInputs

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

/-! 用增长函数约束多项式的次数和系数。统一估计方程解与生成元的高度。在正特征下利用权与次数逐步消元。 -/

/- P.M81841 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.V.DegreeOneTransfer Arithmetic.V.EffectiveForm.MatFld
open Arithmetic.V.DegreeOneTransfer.MemMulMemMulInductionOnTheory
open Arithmetic.submoduleMatrix.ConstSaturation in
/-- 由 denNum 推出 BallEtaleSizedIteratesData。 -/ private theorem denNumHjDep : BallEtaleSizedIteratesData :=
  denNum (primeCharP_10 arithmeticSubmodMatrix_11 castPosOut_2 systemAux hjDep
    denNum_5 arithmeticSubmodMatrix_12 denNum_6 denNum_3 denNum_4 denNum_7)
    primeCharP_9 primeCharP_8 primeCharP_2 clear
/-- 证明条件 SubmodDenCond。 -/ private theorem denNum_12 (hGGIndepHspanHsize : BallEtaleSizedIteratesData) {n : ℕ} (N : ℕ) (hn : 0 < n) (k κ a b : ℕ)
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
  have honeA : ∀ l : α ⊕ β, 0 ≤ (1 : α ⊕ β → ℝ) l ∧ (1 : α ⊕ β → ℝ) l ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hD : D ∈ smDep p (fun _ : α ⊕ β => n) K 1 N := denSubmodDep hn hden
  have hH : H ∈ smDep p (fun _ : α ⊕ β => n) K 1 κ := by
    have h1 := grpDep (p := p) (K := K) (dep := fun _ : α ⊕ β => n) (fun _ => hn) (hhom.rename_isHomogeneous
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
  let 𝒳 : Submodule K (MatCoeffCarrier K n (α ⊕ β)) := Submodule.span K (Set.range fun f : Fin a → Fin m => T (∏ j, P (f j)))
  have hgen : ∀ f : Fin a → Fin m, T (∏ j, P (f j)) ∈ 𝒳 := fun f => Submodule.subset_span ⟨f, rfl⟩
  have hRelEq_5 : ∀ c : ℕ, maxIdealId p K n ((1 : ℕ) : ℝ) c (rel p K n den num) = sm15 p K n c (rel p K n den num) :=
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
      have hvan := evalCondDen_2 (den := den) (num := num) (fun j => P (f j)) (fun j => R (f j)) sm41
        fun j => (hPR (f j)).2.2.2.2
      have hdegAux : ∏ j, P (f j) - sm41 ^ a * ∏ j, R (f j) ∈ smDep p (fun _ : α ⊕ β => n) K 1 b := by
        refine sub_mem (qMemDep (prodMemSubmodDep _ fun j => (hPR (f j)).2.1) ?_)
          (qMemDep (mulDep (powDep hSubmodEqInl a) (prodMemSubmodDep _ fun j => (hPR (f j)).2.2.1)) ?_)
        · exact_mod_cast hab k (by omega)
        · have := hab (1 + k) (by omega)
          have h' : ((a * (1 + k) : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast this
          push_cast at h' ⊢
          linarith [h']
      have hT := hCoeffNormDen b _ hb1 hdegAux hvan
      rw [hRelEq_5] at hT
      have sumCond_5 : T (∏ j, P (f j) - sm41 ^ a * ∏ j, R (f j)) = T (∏ j, P (f j)) - sm41 ^ a * T (∏ j, R (f j)) := by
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
          D ^ (n * (b - 1) + n + a) * (x - sm41 ^ a * B₁) + D ^ (n * (b - 1) + n + a) * (y - sm41 ^ a * B₂) := by ring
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
      Submodule.sum_mem _ fun i _ => mulDep ((hdiscAux_3 Sum.inl Sum.inl_injective).1 1 _ _ (hPR i).2.2.2.1) (hPR i).2.1
    have hdegAux : (D * H) ^ a - Y ^ a ∈ smDep p (fun _ : α ⊕ β => n) K 1 b := by
      refine sub_mem (qMemDep (powDep (mulDep hD hH) a) ?_) (qMemDep (powDep hSgEqSm a) ?_)
      · exact_mod_cast hab (N + κ) (by omega)
      · exact_mod_cast hab (k + k) (by omega)
    have hT := hCoeffNormDen b _ hb1 hdegAux hvan
    rw [hRelEq_5] at hT
    have realAux_52 : (D * H) ^ a = pull p K n Sum.inl
        (((mvPolyWittVector p K (aevalId p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1) * grpOver p _ K (rename e h)) ^ a) := by
      rw [map_pow, map_mul, (hdiscAux_3 Sum.inl Sum.inl_injective).2.2.2.1, rename_rename, ← denPull]
      rfl
    have hPowEq_47 : T ((D * H) ^ a) = (D * H) ^ a * D ^ (n * 1) := by
      conv_lhs => rw [← mul_one ((D * H) ^ a), realAux_52, hCoeffNormDen_2, cofNorm, ← realAux_52]
    have hTY : T (Y ^ a) = ∑ f : Fin a → Fin m, pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j)) := by
      rw [hLamEq, map_sum]
      exact Finset.sum_congr rfl fun f _ => hCoeffNormDen_2 _ _
    have heq : D ^ (n * (b - 1) + n + a) * H ^ a =
        D ^ (n * (b - 1)) * T ((D * H) ^ a - Y ^ a) +
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * pull p K n Sum.inl (∏ j, A (f j))) := by
      rw [map_sub, hPowEq_47, hTY, mul_sub, Finset.mul_sum]
      have : ∑ f : Fin a → Fin m, D ^ (n * (b - 1)) * (pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j))) =
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * pull p K n Sum.inl (∏ j, A (f j))) :=
        Finset.sum_congr rfl fun f _ => by ring
      rw [this]
      ring
    rw [heq]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => ?_)
    · refine (mul_le_mul' le_sup_right le_rfl :
        sm15 p K n k' (rel p K n den num) * smDep p _ K 1 k' ≤ (𝒳 ⊔ sm15 p K n k' (rel p K n den num)) * _) ?_
      refine submodBound_11 _ (by rw [hk']; omega) ?_ hT
      have h1 : b + n * N * b ≤ k' := by rw [hk']; omega
      exact_mod_cast h1
    · refine Submodule.mul_mem_mul (le_sup_left (a := 𝒳) (hgen f)) ?_
      refine qMemDep (mulDep (powDep hD _) (hXMemSubmodDep _ (prodMemSubmodDep _ fun j => (hPR (f j)).2.2.2.1))) ?_
      have h1 : n * (b - 1) * N ≤ n * N * b := by
        rw [show n * (b - 1) * N = n * N * (b - 1) by ring]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : n * (b - 1) * N + a * k ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h3
      push_cast at h2 ⊢
      linarith
/-- 证明 (A + x + 2) ^ 9 ≤ G' x。 -/ private theorem powBoundAux_404 {A : ℕ} {G G' : ℕ → ℕ} (hG : MatIsSymmCases A G G') (x : ℕ) :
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
/-- 以 S ^ 9 作为左端的上界。 -/ private theorem powBoundAux_476 {S : ℕ} (hS : 2 ≤ S) :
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
/-- 证明在放宽增长界后成立的估计。 -/ theorem HeightResidueShortCoversData.leTransPowBound : IntermediateFieldSubmodMatrixData PrimeCharPCond_23 := by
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

/- P.M95024 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open NumberField Module Arithmetic.V.DegreeOneTransfer Arithmetic.V.DegreeOneTransfer.NumFieldHeightOneSpectrum_3 Arithmetic.V.EffectiveForm.MatFld
open Arithmetic.modularCard (varLocalHeight logDiscr)
open Fintype (card)
/-- 选取 y 使 (m : 𝓞 F) ∣ x - y。 -/ private theorem subLePrimitiveElementConstant (d : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (x : 𝓞 F) (m : ℤ) (hm : m ≠ 0) :
    ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
      varLocalHeight y ≤ intHt m + (2 * (d : ℝ) * (primitiveElementConstant d : ℝ) + d) * logDiscr F := by
  have bGt := finrankFinrankPos
  obtain ⟨θ, f, Δ, co, hT⟩ := arithmeticAux_88 F d hd
  have hD : 1 ≤ logDiscr F := oneBound_5 bGt
  have hK : varLocalHeight θ ≤ (primitiveElementConstant d : ℝ) * logDiscr F := hT.hθ
  have hΔ : intHt Δ ≤ (primitiveElementConstant d : ℝ) * logDiscr F := hT.hPrimitiveElementConstantBound
  have hMulNeMulNeZero_2 : Δ * m ≠ 0 := mul_ne_zero hT.ne hm
  set q : Fin d → ℤ := fun a => co x a / (Δ * m) with hq
  set y : 𝓞 F := x - (m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ) with hy
  refine ⟨y, ⟨∑ a : Fin d, q a • θ ^ (a : ℕ), by rw [hy]; ring⟩, ?_⟩
  have key : y * (Δ : 𝓞 F) = ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) := by
    have e1 : ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) =
        ∑ a : Fin d, co x a • θ ^ (a : ℕ) -
          ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← sub_smul, Int.emod_def]
    have e2 : ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) =
        (Δ : 𝓞 F) * ((m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [e1, ← hT.coord x, e2, hy]
    ring
  have hValueNonneg_26 : (Δ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hT.ne
  have h1 := finrankBound_26 bGt y hValueNonneg_26
  rw [hd, arithmeticEqLog bGt] at h1
  have htermA : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      varLocalHeight ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ intHt Δ + intHt m + d * varLocalHeight θ := by
    intro a _
    have r1 := addBound_42 bGt (co x a % (Δ * m)) (θ ^ (a : ℕ))
    have r2 : intHt (co x a % (Δ * m)) ≤ intHt (Δ * m) := by
      apply unfoldLogLeLogLe
      have hn := Int.emod_nonneg (co x a) hMulNeMulNeZero_2
      have hl := Int.emod_lt (co x a) hMulNeMulNeZero_2
      have : |co x a % (Δ * m)| ≤ |Δ * m| := by
        rw [abs_of_nonneg hn, ← Int.natCast_natAbs]; exact hl.le
      exact_mod_cast this
    have addBound := arithmeticBound Δ m
    have zMod_4 := powLeMul bGt θ a
    have hbdaryEq : (a : ℝ) * varLocalHeight θ ≤ d * varLocalHeight θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (valueNonneg_7 bGt θ)
    linarith
  have hB : 0 ≤ intHt Δ + intHt m + d * varLocalHeight θ := by
    have := valNonneg15 Δ; have := valNonneg15 m
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (valueNonneg_7 bGt θ)
    linarith
  have h2 := sumLeLog bGt Finset.univ _ hB htermA
  rw [← key, Finset.card_univ, Fintype.card_fin] at h2
  have hd1Aux : ((d : ℝ) - 1) * intHt Δ ≤ d * intHt Δ := by nlinarith [valNonneg15 Δ]
  have hFinrankLeFactorial : (d : ℝ) * intHt Δ ≤ d * ((primitiveElementConstant d : ℝ) * logDiscr F) :=
    mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg d)
  have hFinrankEq_4 : (d : ℝ) * varLocalHeight θ ≤ d * ((primitiveElementConstant d : ℝ) * logDiscr F) :=
    mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg d)
  have hDBound : (d : ℝ) ≤ d * logDiscr F := le_mul_of_one_le_right (Nat.cast_nonneg d) hD
  nlinarith
/-- 以 81 * ((d : ℝ) + 1) ^ 4 作为左端的上界。 -/ private theorem primitiveElementConstantLePow (d : ℕ) :
    2 * (d : ℝ) * (primitiveElementConstant d : ℝ) + d ≤ 81 * ((d : ℝ) + 1) ^ 4 := by
  simp only [primitiveElementConstant]
  push_cast
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith [pow_nonneg hd 2, pow_nonneg hd 3, pow_nonneg hd 4]
/-- 选取 y 使 (m : 𝓞 F) ∣ x - y。 -/ private theorem subLeLogDiscr (d : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (x : 𝓞 F) (m : ℤ) (hm : m ≠ 0) :
    ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ varLocalHeight y ≤ intHt m + 81 * ((d : ℝ) + 1) ^ 4 * logDiscr F := by
  obtain ⟨y, hy, hle⟩ := subLePrimitiveElementConstant d F hd x m hm
  refine ⟨y, hy, hle.trans ?_⟩
  have hD : 0 ≤ logDiscr F := zero_le_one.trans (oneBound_5 finrankFinrankPos)
  gcongr
  exact primitiveElementConstantLePow d
/-- 估计 1000 * (81 * (g + 1) ^ 4) ^ 5 的上界。 -/ private theorem powBoundAux_159 (g : ℕ) : 1000 * (81 * (g + 1) ^ 4) ^ 5 ≤ (g + 2) ^ 62 := by
  have h1 : 1000 * 81 ^ 5 ≤ 2 ^ 42 := by norm_num
  have h2 : 2 ^ 42 ≤ (g + 2) ^ 42 := Nat.pow_le_pow_left (by omega) 42
  have h3 : (g + 1) ^ 20 ≤ (g + 2) ^ 20 := Nat.pow_le_pow_left (by omega) 20
  calc 1000 * (81 * (g + 1) ^ 4) ^ 5 = (1000 * 81 ^ 5) * (g + 1) ^ 20 := by ring
    _ ≤ (g + 2) ^ 42 * (g + 2) ^ 20 := Nat.mul_le_mul (h1.trans h2) h3
    _ = (g + 2) ^ 62 := by ring
/-- 证明 (b + 2) ^ 62 ≤ G' b。 -/ private theorem powBoundAux_96 {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') (b : ℕ) :
    (b + 2) ^ 62 ≤ G' b := by
  obtain ⟨⟨-, hcastAux⟩, hitAux⟩ := h
  have hidAux : id ≤ G := fun x =>
    calc x ≤ a + x + 2 := by omega
      _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
      _ ≤ G x := hcastAux x
  have hexpAux : 62 ≤ (a + 10) ^ 2 :=
    (by norm_num : 62 ≤ 8 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)
  calc (b + 2) ^ 62 ≤ (a + b + 2) ^ 62 := Nat.pow_le_pow_left (by omega) 62
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) hexpAux
    _ ≤ G b := hcastAux b
    _ ≤ G^[8] (G b) := Function.id_le_iterate_of_id_le hidAux 8 (G b)
    _ = G^[9] b := (Function.iterate_succ_apply G 8 b).symm
    _ ≤ G' b := hitAux b
/-- 证明在放宽增长界后成立的估计。 -/ theorem HeightResidueShortCoversData.hstepPowBound : IntermediateFieldSubmodMatrixData CardNumFieldCond := by
  intro a G G' hstepA ζ φ _ _ d A g C hg hExpSymNonneg
  have hN : 1000 * (81 * (g + 1) ^ 4) ^ 5 ≤ G' g :=
    (powBoundAux_159 g).trans (powBoundAux_96 hstepA g)
  refine ⟨1000 * (81 * (g + 1) ^ 4) ^ 5, hN, ?_⟩
  have hMulBound_24 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hMulEqMulNonneg : (g : ℝ) ≤ 81 * ((g : ℝ) + 1) ^ 4 := by
    nlinarith [pow_nonneg hMulBound_24 2, pow_nonneg hMulBound_24 3, pow_nonneg hMulBound_24 4]
  have hle : ∀ x : ℕ, x ≤ g → (x : ℝ) ≤ 81 * ((g : ℝ) + 1) ^ 4 := fun x hx =>
    (Nat.cast_le.mpr hx).trans hMulEqMulNonneg
  refine mulDistinct_2 finrankFinrankPos (finrankCastPos finrankFinrankPos arithmeticAux_57)
    (mvPolyAux_128 finrankFinrankPos) d A _ C (81 * ((d : ℝ) + 1) ^ 4) (81 * ((g : ℝ) + 1) ^ 4)
    (subLeLogDiscr d) ?_ (hle d (by omega)) (hle _ (by omega)) (hle _ (by omega))
    (hle A (by omega)) (hExpSymNonneg.trans hMulEqMulNonneg) ?_ ?_
  · have : (1 : ℝ) ≤ ((g : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith)
    linarith
  · have torsionPoints : (d : ℝ) ≤ g := by exact_mod_cast (by omega : d ≤ g)
    rw [abs_of_nonneg (by positivity)]
    gcongr
  · push_cast
    exact le_refl _
end Arithmetic.V.SubIffFam
end
end

/- P.M12849 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open NumberField Module Arithmetic.V.DegreeOneTransfer Arithmetic.V.DegreeOneTransfer.NumFieldHeightOneSpectrum_3 Arithmetic.V.EffectiveForm.MatFld
open Arithmetic.modularCard (varLocalHeight logDiscr)
/-- 证明 x ≤ G x。 -/ private theorem bBound_9 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (x : ℕ) : x ≤ G x := by
  have h1 : x ≤ a + x + 2 := by omega
  have h2 : a + x + 2 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
    Nat.le_self_pow (by positivity) _
  exact h1.trans (h2.trans (hG.2 x))
/-- 归纳得 x ≤ G^[j] x。 -/ private theorem xLePow_11 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (j x : ℕ) :
    x ≤ G^[j] x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (bBound_9 hG _)
/-- 证明 81 * (n + 1) ^ 4 ≤ G' n。 -/ private theorem powBoundAux_315 {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') (n : ℕ) :
    81 * (n + 1) ^ 4 ≤ G' n := by
  have hG := h.1
  have h1 : 3 * (n + 1) ≤ (n + 2) ^ 2 := by nlinarith
  have h2 : (n + 2) ^ 8 ≤ (a + n + 2) ^ (a + 10) ^ 2 :=
    (Nat.pow_le_pow_left (by omega) 8).trans
      (Nat.pow_le_pow_right (by omega)
        ((by norm_num : 8 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)))
  have h3 : G n ≤ G^[9] n := by
    rw [Function.iterate_succ_apply]
    exact xLePow_11 hG 8 _
  calc 81 * (n + 1) ^ 4 = (3 * (n + 1)) ^ 4 := by ring
    _ ≤ ((n + 2) ^ 2) ^ 4 := Nat.pow_le_pow_left h1 4
    _ = (n + 2) ^ 8 := by ring
    _ ≤ G' n := h2.trans ((hG.2 n).trans (h3.trans (h.2 n)))
/-- 选取 y 使 (m : 𝓞 F) ∣ x - y。 -/ private theorem existsCongruentSmallHeight (d : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (x : 𝓞 F) (m : ℤ) (hm : m ≠ 0) :
    ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
      varLocalHeight y ≤ intHt m + (2 * (d : ℝ) * (primitiveElementConstant d : ℝ) + d) * logDiscr F := by
  have bGt := finrankFinrankPos
  obtain ⟨θ, f, Δ, co, hT⟩ := arithmeticAux_88 F d hd
  have hD : 1 ≤ logDiscr F := oneBound_5 bGt
  have hK : varLocalHeight θ ≤ (primitiveElementConstant d : ℝ) * logDiscr F := hT.hθ
  have hΔ : intHt Δ ≤ (primitiveElementConstant d : ℝ) * logDiscr F := hT.hPrimitiveElementConstantBound
  have hMulNeMulNeZero_2 : Δ * m ≠ 0 := mul_ne_zero hT.ne hm
  set q : Fin d → ℤ := fun a => co x a / (Δ * m) with hq
  set y : 𝓞 F := x - (m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ) with hy
  refine ⟨y, ⟨∑ a : Fin d, q a • θ ^ (a : ℕ), by rw [hy]; ring⟩, ?_⟩
  have key : y * (Δ : 𝓞 F) = ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) := by
    have e1 : ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) =
        ∑ a : Fin d, co x a • θ ^ (a : ℕ) -
          ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← sub_smul, Int.emod_def]
    have e2 : ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) =
        (Δ : 𝓞 F) * ((m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [e1, ← hT.coord x, e2, hy]
    ring
  have hValueNonneg_26 : (Δ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hT.ne
  have h1 := finrankBound_26 bGt y hValueNonneg_26
  rw [hd, arithmeticEqLog bGt] at h1
  have htermA : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      varLocalHeight ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ intHt Δ + intHt m + d * varLocalHeight θ := by
    intro a _
    have r1 := addBound_42 bGt (co x a % (Δ * m)) (θ ^ (a : ℕ))
    have r2 : intHt (co x a % (Δ * m)) ≤ intHt (Δ * m) := by
      apply unfoldLogLeLogLe
      have hn := Int.emod_nonneg (co x a) hMulNeMulNeZero_2
      have hl := Int.emod_lt (co x a) hMulNeMulNeZero_2
      have : |co x a % (Δ * m)| ≤ |Δ * m| := by
        rw [abs_of_nonneg hn, ← Int.natCast_natAbs]; exact hl.le
      exact_mod_cast this
    have addBound := arithmeticBound Δ m
    have zMod_4 := powLeMul bGt θ a
    have hbdaryEq : (a : ℝ) * varLocalHeight θ ≤ d * varLocalHeight θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (valueNonneg_7 bGt θ)
    linarith
  have hB : 0 ≤ intHt Δ + intHt m + d * varLocalHeight θ := by
    have := valNonneg15 Δ; have := valNonneg15 m
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (valueNonneg_7 bGt θ)
    linarith
  have h2 := sumLeLog bGt Finset.univ _ hB htermA
  rw [← key, Finset.card_univ, Fintype.card_fin] at h2
  have hd1Aux : ((d : ℝ) - 1) * intHt Δ ≤ d * intHt Δ := by nlinarith [valNonneg15 Δ]
  have hFinrankLeFactorial : (d : ℝ) * intHt Δ ≤ d * ((primitiveElementConstant d : ℝ) * logDiscr F) :=
    mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg d)
  have hFinrankEq_4 : (d : ℝ) * varLocalHeight θ ≤ d * ((primitiveElementConstant d : ℝ) * logDiscr F) :=
    mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg d)
  have hDBound : (d : ℝ) ≤ d * logDiscr F := le_mul_of_one_le_right (Nat.cast_nonneg d) hD
  nlinarith
/-- 以 81 * ((d : ℝ) + 1) ^ 4 作为左端的上界。 -/ private theorem primitiveElementConstantQuarticBound (d : ℕ) :
    2 * (d : ℝ) * (primitiveElementConstant d : ℝ) + d ≤ 81 * ((d : ℝ) + 1) ^ 4 := by
  simp only [primitiveElementConstant]
  push_cast
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith [pow_nonneg hd 2, pow_nonneg hd 3, pow_nonneg hd 4]
/-- 证明在放宽增长界后成立的估计。 -/ theorem HeightResidueShortCoversData.zeroLeOneOneBound : IntermediateFieldSubmodMatrixData NumFieldFinrankCond_36 := by
  intro a G G' h F _ _ x m hm
  obtain ⟨y, hy, hle⟩ := existsCongruentSmallHeight _ F rfl x m hm
  refine ⟨y, hy, hle.trans ?_⟩
  have hD : 0 ≤ logDiscr F := zero_le_one.trans (oneBound_5 finrankFinrankPos)
  have h1 := primitiveElementConstantQuarticBound (finrank ℚ F)
  have h2 : (81 * ((finrank ℚ F : ℝ) + 1) ^ 4) ≤ G' (finrank ℚ F) := by
    exact_mod_cast powBoundAux_315 h (finrank ℚ F)
  gcongr
  exact h1.trans h2
end Arithmetic.V.SubIffFam
end
end

/- P.M19670 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP NumberField Module AbcStatement
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MatFld Arithmetic.V.UniformlyEncardCond
open Fintype (card)
/-- 证明 (b + 2) ^ 2 ≤ G b。 -/ private lemma powBoundAux_177 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) : (b + 2) ^ 2 ≤ G b := by
  calc (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      ((by norm_num : 2 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
    _ ≤ G b := hG.2 b
/-- 证明 P 满足规模界 g'。 -/ private lemma boundedDegree {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : BddDegA g P)
    (hg : g ≤ g') : BddDegA g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩
/-- 证明外层次数与各系数的规模界。 -/ private lemma boundedDegree_7 {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)} {g g' : ℕ}
    (h : NatDegreeBddDegreeCond g q) (hg : g ≤ g') : NatDegreeBddDegreeCond g' q :=
  ⟨h.1.trans hg, fun k => boundedDegree (h.2 k) hg⟩
/-- 证明条件 BddDegreeCond_2 g' 𝒜。 -/ private lemma boundedDegree_12 {γ ι ζ φ : Type} {𝒜 : UniformlyEncardCond γ ι ζ φ} {g g' : ℕ} (h : BddDegreeCond_2 g 𝒜)
    (hg : g ≤ g') : BddDegreeCond_2 g' 𝒜 :=
  ⟨boundedDegree h.1 hg, boundedDegree_7 h.2.1 hg, fun f i => boundedDegree_7 (h.2.2.1 f i) hg,
    fun f => boundedDegree_7 (h.2.2.2 f) hg⟩
/-- 以 G^[9] g 作为左端的上界。 -/ private lemma powLeLog {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (g : ℕ) :
    G (G (2 * g + G (g + G (3 * g))) + G (3 * g) + (g + 2) ^ 2) ≤ G^[9] g := by
  have sq := powBoundAux_177 hG
  have mono := hG.1
  have up : ∀ x, x ≤ G x := fun x => by nlinarith [sq x]
  have two : ∀ x, 2 * x ≤ G x := fun x => by nlinarith [sq x]
  have three : ∀ x, 3 * x ≤ G x := fun x => by nlinarith [sq x]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  have y1A : g ≤ G g := up g
  have y2 : G g ≤ G (G g) := up _
  have hRLeY : G (G g) ≤ G (G (G g)) := up _
  have h1 : G (3 * g) ≤ G (G g) := mono (three g)
  have h2 : g + G (3 * g) ≤ G (G (G g)) := (two _).trans' (by omega)
  have h3 : G (g + G (3 * g)) ≤ G (G (G (G g))) := mono h2
  have maxAux : G (G (G g)) ≤ G (G (G (G g))) := up _
  have h4 : 2 * g + G (g + G (3 * g)) ≤ G (G (G (G (G g)))) := (three _).trans' (by omega)
  have h5 : G (2 * g + G (g + G (3 * g))) ≤ G (G (G (G (G (G g))))) := mono h4
  have ofRealInv : G (G (G (G g))) ≤ G (G (G (G (G g)))) := up _
  have hAddEqCastAdd : G (G (G (G (G g)))) ≤ G (G (G (G (G (G g))))) := up _
  have h6Aux : G (2 * g + G (g + G (3 * g))) + G (3 * g) + (g + 2) ^ 2 ≤
      G (G (G (G (G (G (G g)))))) := (three _).trans' (by have := sq g; omega)
  exact (mono h6Aux).trans (up _)
/-- 证明条件 ExplicitInequalitiesEffectiveForm_4。 -/ theorem liftHstep : ExplicitInequalitiesEffectiveForm_4 := by
  intro lift a G G' hstepA hsum hbase hdesc hprodA γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d g Q δ C r _ hn
    hna etaleLam himp hKLeG hsize hδ hC hr
  rcases isEmpty_or_nonempty φ with hφ | hφ
  · have hQ : (1 : ℝ) ≤ Q + 2 := by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]
    refine ⟨1, by simpa using one_le_pow₀ hQ, ?_⟩
    intro F _ _ _ J c t ϑ a' b'
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    exact (IsEmpty.false (a' w)).elim
  have hN : 𝒜.W.natDegree ≤ g := hsize.2.1.1
  have hM : ∀ f, (𝒜.β f).natDegree ≤ g ∧ ∀ i, (𝒜.z f i).natDegree ≤ g :=
    fun f => ⟨(hsize.2.2.2 f).1, fun i => (hsize.2.2.1 f i).1⟩
  obtain ⟨E, k', naturalAux_42, hE, hk, desc⟩ := hdesc 𝒜.W.natDegree g n k (by omega) hn
  have hb₁ : E + k' ≤ G (3 * g) := naturalAux_42.trans (hstepA.1.1 (by omega))
  obtain ⟨τ, hInjectiveEqRingHom, hτ⟩ := hsum 𝒜.W.natDegree E
  obtain ⟨ℬ, hℬs, hℬ⟩ := hbase γ σ ν ζ φ 𝒜 g (2 * g + G (g + G (3 * g))) τ (by omega)
    (boundedDegree_12 hsize (by omega)) (boundedDegree hInjectiveEqRingHom (by
      have := hstepA.1.1 (show 𝒜.W.natDegree + E ≤ g + G (3 * g) by omega); omega))
  have et' : ℬ.CharZeroMvPolyCond_2 I := fun S _ c x Θ _ _ _ => by simp [hℬ.trivial, evalDerivation]
  have imp' : ∀ (p : ℕ) [Fact p.Prime], k' < p → ∀ c, AevalCond_2 I c → SubfieldMvPolyCond ℬ p n k' e c :=
    fun p _ hp c hc =>
      desc γ σ ν ζ φ 𝒜 I τ ℬ rfl hM etaleLam hτ hℬ p c e hc (himp p (hk.trans_lt hp) c hc)
  set g₂ := G (2 * g + G (g + G (3 * g))) + G (3 * g) + (g + 2) ^ 2 with hg₂
  have hcard : k' + e + card γ + card (Option ν) + card (Base 𝒜.W.natDegree g ζ) + card φ ≤ g₂ := by
    simp only [Base, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_unit]
    nlinarith
  have hg : g ≤ g₂ := by nlinarith
  have hδ₀ : 0 < δ := by
    by_contra h
    replace h := not_lt.mp h
    nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  obtain ⟨ρ, hρ, hDenEq_3⟩ := hprodA γ σ (Option ν) (Base 𝒜.W.natDegree g ζ) φ ℬ I n k' e d g₂ Q δ C r
    (by simp [hℬ.trivial]) hn hna et' imp' hcard (boundedDegree_12 hℬs (by omega))
    (hδ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hg) hδ₀.le))
    (hC.trans (by exact_mod_cast hg)) hr
  refine ⟨ρ, ?_, lift γ σ ν ζ φ 𝒜 I g E τ ℬ d e δ C r ρ hE etaleLam hτ hℬ hDenEq_3⟩
  have hOneBound_25 : 0 < ρ := by
    by_contra h
    replace h := not_lt.mp h
    nlinarith [pow_pos (by positivity : (0 : ℝ) < Q + 2) (G g₂)]
  have hG : G g₂ ≤ G' g := (powLeLog hstepA.1 g).trans (hstepA.2 g)
  calc (1 : ℝ) ≤ (Q + 2) ^ G g₂ * ρ := hρ
    _ ≤ (Q + 2) ^ G' g * ρ :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]) hG) hOneBound_25.le
end Arithmetic.V.SubIffFam
end
end

/- P.M74131 -/
section
noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.mvMat
open AbcStatement NumberField Height Polynomial Module
/-- 证明 ht (f x) = ht x。 -/ private theorem toAlgebraFinrankEq {F₀ F : Type} [Field F₀] [NumberField F₀] [Field F] [NumberField F] (f : F₀ →+* F)
    (x : F₀) : ht (f x) = ht x := by
  let := f.toAlgebra
  have hmul : finrank ℚ F₀ * finrank F₀ F = finrank ℚ F := Module.finrank_mul_finrank ℚ F₀ F
  have h := Arithmetic.SuperellipticCurves.Frame.Ultralimits.ArithFrameCond.heightEqFinrank_3
    (Arithmetic.SuperellipticCurves.Frame.Ultralimits.algebraMapInjective Arithmetic.SuperellipticCurves.Frame.Ultralimits.mulSumSimpRw_2
      Arithmetic.SuperellipticCurves.Frame.Ultralimits.finitePlaceCoeApply) F₀ F x
  have h0 : (0 : ℝ) < finrank F₀ F := by exact_mod_cast Module.finrank_pos
  have h1 : (0 : ℝ) < finrank ℚ F₀ := by exact_mod_cast Module.finrank_pos
  unfold ht
  change logHeight₁ (algebraMap F₀ F x) / _ = _
  rw [h, ← hmul]
  push_cast
  field_simp
/-- 证明 ht r = ht x。 -/ private theorem isIntegralIsIntegralEq_2 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    (x : F) {r : L} (hr : aeval r (minpoly ℚ x) = 0) : ht r = ht x := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hmem : r ∈ (minpoly ℚ x).aroots L := mem_aroots.mpr ⟨minpoly.ne_zero hx, hr⟩
  set φ := (IntermediateField.algHomAdjoinIntegralEquiv ℚ hx).symm ⟨r, hmem⟩
  have hφ : φ (IntermediateField.AdjoinSimple.gen ℚ x) = r :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hx ⟨r, hmem⟩
  have h1 := toAlgebraFinrankEq φ.toRingHom (IntermediateField.AdjoinSimple.gen ℚ x)
  have h2 := toAlgebraFinrankEq (IntermediateField.adjoin ℚ ({x} : Set F)).val.toRingHom (IntermediateField.AdjoinSimple.gen ℚ x)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hφ] at h1
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, IntermediateField.coe_val,
    IntermediateField.AdjoinSimple.coe_gen] at h2
  rw [h1, h2]
/-- 证明条件 NumFieldMinpolyCond。 -/ theorem isIntegralIsIntegral : NumFieldMinpolyCond := by
  intro F _ _ x k
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  set p := minpoly ℚ x with hp
  obtain ⟨L, _, _, hA, e, -, hmapAux⟩ :=
    Arithmetic.SuperellipticCurves.Frame.Ultralimits.splittingFieldCharZero ℚ p (minpoly.monic hx) (Algebra.IsSeparable.isSeparable ℚ x)
  obtain rfl : hA = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have oneLeExpExp : ∀ j, ht (e j) = ht x := fun j => by
    refine isIntegralIsIntegralEq_2 x ?_
    rw [aeval_def, eval₂_eq_eval_map, ← hp, hmapAux, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have hcoeff : algebraMap ℚ L (p.coeff k) = (∏ j, (X - C (e j))).coeff k := by
    rw [← hmapAux, coeff_map]
  have hL : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hL' : (finrank ℚ L : ℝ) ≠ 0 := hL.ne'
  have diffExp : ∀ y : L, logHeight₁ y = finrank ℚ L * ht y := fun y => by
    unfold ht; field_simp
  have hbound := Arithmetic.SuperellipticCurves.Frame.Ultralimits.coeffHeight L e k
  rw [← hcoeff, diffExp] at hbound
  simp only [diffExp, oneLeExpExp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hbound
  have hRkE : ht (p.coeff k) ≤ p.natDegree * (ht x + Real.log 2) := by
    rw [← toAlgebraFinrankEq (algebraMap ℚ L)]
    have hmul : (finrank ℚ L : ℝ) * ht (algebraMap ℚ L (p.coeff k)) ≤
        finrank ℚ L * (p.natDegree * (ht x + Real.log 2)) :=
      hbound.trans_eq (by ring)
    exact le_of_mul_le_mul_left hmul hL
  have hd : (p.natDegree : ℝ) ≤ finrank ℚ F := by exact_mod_cast minpoly.natDegree_le x
  have hx0 : 0 ≤ ht x := div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
    linarith
  calc ht (p.coeff k) ≤ p.natDegree * (ht x + Real.log 2) := hRkE
    _ ≤ finrank ℚ F * (ht x + 1) := by
      gcongr
end Arithmetic.V.EffectiveLogDerivatives.mvMat
end
end

/- P.M54382 -/
section
namespace Arithmetic.V.SubIffFam
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MatFld
/-- 规定在放宽增长界后成立的估计。 -/ def CardCondArithCond : Prop := RationalAbc.UnifBudget IntegerPrimeVanishingCriterion (AbcPoly.towerSz AbcPoly.ar7) → BlockSizeCardCond blockSize →
  IntermediateFieldSubmodMatrixData CardCond_18
/-- 规定条件 PrimeCharPCond_28 a G'。 -/ def TaylorExpansionCond : Prop := WittTaylorExpansion.PrimeCharPCond_8 → WittVan.MvPIsHom → ∀ a G G', MatIsSymmCases a G G' → PrimeCharPCond_28 a G'
/-- 取值为 (arithmeticAux a)^[9 ^ i]。 -/ def exLogCard (a i : ℕ) : ℕ → ℕ := (arithmeticAux a)^[9 ^ i]
variable {a i j : ℕ}
/-- 证明条件 MatIsSymmCases a (exLogCard a i) G。 -/ theorem stepEqTop_2 (bGt : MonotoneCondCond) {G : ℕ → ℕ} (h : ∀ b, exLogCard a (i + 1) b ≤ G b) : MatIsSymmCases a (exLogCard a i) G :=
  ((bGt a).2.2 _ (bGt a).1).2.2.2 i G h
/-- 证明条件 MatIsSymmCases。 -/ theorem bGtPowLePowRight (bGt : MonotoneCondCond) (h : i < j := by norm_num) : MatIsSymmCases a (exLogCard a i) (exLogCard a j) :=
  stepEqTop_2 bGt fun b => ((bGt a).2.2 _ (bGt a).1).1 _ _ b b (Nat.pow_le_pow_right (by norm_num) h) le_rfl
/-- 汇集 bGt、rankLePow 等数据。 -/ structure MaxFieldWideLeafData : Prop where
  bGt : MonotoneCondCond
  rankLePow : ArithCond_16
  cardMembership : HeightResidueShortCoversData
  maxAux_9 : CardCondArithCond
  wide : ExplicitInequalitiesEffectiveForm_2
  filter2 : ExplicitInequalitiesEffectiveForm_3
  trueGt : EffectiveFormExplicitInequalities
  mvPolyDistinct : ExplicitInequalitiesEffectiveForm
  root : ArithCond_26
  trace : ArithCond_31
  descendsImpl : ArithCond_29
  cover : ExplicitInequalitiesEffectiveForm_4
  arithmeticEffectiveForm_2 : TaylorExpansionCond
  coordinates : WittVectorCond
  vanishing : ModelPrimeCond_2
  components : ModelIsAdmissibleCond
  one : WittVectorCond_5
  norm : WittVectorCond_3
  taylor : WittVectorCond_4
  family : WittVectorCond_6
  leafAux_4 : IntermediateFieldSubmodMatrixData ModelPrimeCond
  formula : WittVectorCond_2
/-- 证明条件 ChainValid。 -/ theorem bGtLtSuccSelf (s : MaxFieldWideLeafData)
    (maxAux_9 : RationalAbc.UnifBudget IntegerPrimeVanishingCriterion (AbcPoly.towerSz AbcPoly.ar7)) (pass : BlockSizeCardCond blockSize)
    (clear : WittTaylorExpansion.PrimeCharPCond_8) (elim : WittVan.MvPIsHom) (lifts : IdealMvPolyCond_9) (sizes : FinitePlaceCoreTheory.NumFieldInfinitePlaceCond_4) (a : ℕ) :
    ChainValid (exLogCard a 7) (ModelIsAdmissibleCond_2 a) := by
  have up : ∀ i j, i < j → MatIsSymmCases a (exLogCard a i) (exLogCard a j) := fun _ _ h => bGtPowLePowRight s.bGt h
  have leaf : ∀ {P}, IntermediateFieldSubmodMatrixData P → ∀ j, P (exLogCard a (j + 1)) := fun h j => h a _ _ (up 0 _ j.succ_pos)
  have matEqPlace : ∀ b Q, exLogCard a 2 (b + Q) ≤ (Q + 2) ^ exLogCard a 2 b := fun b Q => by
    have := s.rankLePow a (9 ^ 2 - 1) b Q
    rwa [Nat.sub_add_cancel (by norm_num)] at this
  have wi := s.wide a _ _ (up 1 2 (by norm_num)) (leaf (s.maxAux_9 maxAux_9 pass) 0)
  have st := s.filter2 a _ _ (up 2 3 (by norm_num)) matEqPlace wi (leaf s.cardMembership.algebra 1) (leaf s.cardMembership.short 1)
    (leaf s.cardMembership.special 1)
  have mesAux2 := s.trueGt a _ _ (up 3 4 (by norm_num)) (leaf s.cardMembership.numBoundAux 2) (leaf s.cardMembership.special 2) st
  have aevalMemSubmodule := s.mvPolyDistinct a _ _ (up 4 5 (by norm_num)) mesAux2 (leaf s.cardMembership.merge 3) (leaf s.cardMembership.matrixCard 3)
    (leaf s.cardMembership.input 3) (leaf s.cardMembership.special 3) (leaf s.cardMembership.height 3)
  have toPAct := s.root a _ _ (up 0 1 (by norm_num))
  have de := s.descendsImpl a _ _ (up 2 5 (by norm_num)) (s.trace a _ _ (up 1 2 (by norm_num)) toPAct)
  have pr := s.cover lifts a _ _ (up 5 6 (by norm_num)) (leaf s.cardMembership.weights 4) (leaf s.cardMembership.base 4) de aevalMemSubmodule
  have fa := s.family (s.one s.components s.vanishing) a _ _ (up 3 6 (by norm_num))
    (s.coordinates a _ _ (up 1 3 (by norm_num)) toPAct)
    (s.norm a _ _ (up 2 3 (by norm_num)) (s.coordinates a _ _ (up 1 2 (by norm_num)) toPAct))
    (s.taylor clear a _ _ (up 1 3 (by norm_num)) (leaf s.cardMembership.wittVector_9 0))
    (s.arithmeticEffectiveForm_2 clear elim a _ _ (up 0 3 (by norm_num)))
  exact fun _ h => s.formula sizes a _ _ (stepEqTop_2 s.bGt h) fa (leaf s.leafAux_4 5) pr
/-- 证明 PrimeCharPCond_9 ∧ PrimeCharPCond_7。 -/ theorem wittVectorLinear (initial : PrimeShiftCond) (linear : PrimeCharPCond_4) (polyAux_3 : FromBlocksDetCondition)
    (wittVector_9 : ArithCond_51) (gateAux : ArithCond_28) (evalEq_25 : ValCondFilterCond) (order : ArithCond_59)
    (chartA : ArithCond_61) (tensor : ArithCond_52) : PrimeCharPCond_9 ∧ PrimeCharPCond_7 :=
  ⟨gateAux (wittVector_9 linear),
    tensor (evalEq_25 linear initial) (order linear initial (wittVector_9 linear)) polyAux_3 (chartA linear initial)⟩
end Arithmetic.V.SubIffFam
end

/- P.M02075 -/
section
namespace Arithmetic.V.SubIffFam
section ContainsSpecialLinearTopCondition
variable {X x z a b : ℕ}
/-- 证明 x * z ≤ X ^ (a + b)。 -/ private theorem mulLePow_30 (h : x ≤ X ^ a) (h' : z ≤ X ^ b) : x * z ≤ X ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add X a b).symm
/-- 证明 x ^ k ≤ X ^ (a * k)。 -/ private theorem powBoundAux_154 (h : x ≤ X ^ a) (k : ℕ) : x ^ k ≤ X ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul X a k).symm
/-- 证明 x ≤ X ^ b。 -/ private theorem xLePow_15 (hX : 2 ≤ X) (h : x ≤ X ^ a) (hab : a ≤ b) : x ≤ X ^ b :=
  h.trans (Nat.pow_le_pow_right (by omega) hab)
/-- 证明 x + z ≤ X ^ (a + 1)。 -/ private theorem addLePow_65 (hX : 2 ≤ X) (h : x ≤ X ^ a) (h' : z ≤ X ^ b) (hab : b ≤ a) :
    x + z ≤ X ^ (a + 1) := by
  have h₁ := xLePow_15 hX h' hab
  have h₂ : 2 * X ^ a ≤ X ^ (a + 1) := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ hX
  omega
/-- 证明 x + 1 ≤ X ^ (a + 1)。 -/ private theorem addLePow_73 (hX : 2 ≤ X) (h : x ≤ X ^ a) : x + 1 ≤ X ^ (a + 1) :=
  addLePow_65 hX h (b := 0) (by simp) (Nat.zero_le a)
/-- 证明 x ≤ X ^ a。 -/ private theorem xLePow_9 (hX : 2 ≤ X) (h : x ≤ 2 ^ a) : x ≤ X ^ a :=
  h.trans (Nat.pow_le_pow_left hX a)
end ContainsSpecialLinearTopCondition
/-- 证明 blockSize k ≤ (k + 2) ^ 23。 -/ private theorem blockSizeLePow_3 (k : ℕ) : blockSize k ≤ (k + 2) ^ 23 := by
  have hX : 2 ≤ k + 2 := by omega
  have h₁ : k + 1 ≤ (k + 2) ^ 1 := by simp
  have h₂ : k + 2 ≤ (k + 2) ^ 1 := by simp
  have hR : kappa1 k k ≤ (k + 2) ^ 14 := by
    unfold kappa1
    exact xLePow_15 hX (mulLePow_30 (mulLePow_30
      (xLePow_9 hX (show 128 ≤ 2 ^ 7 by norm_num)) (powBoundAux_154 h₂ 2))
      (powBoundAux_154 h₂ 5))
      (by norm_num)
  have hN : normFormConstant k ≤ (k + 2) ^ 9 := by
    unfold normFormConstant
    exact xLePow_15 hX (mulLePow_30 (xLePow_9 hX (show 16 ≤ 2 ^ 4 by norm_num))
      (powBoundAux_154 h₂ 5)) (by norm_num)
  have hT : primitiveElementConstant k ≤ (k + 2) ^ 7 := by
    unfold primitiveElementConstant
    exact xLePow_15 hX (mulLePow_30 (xLePow_9 hX (show 16 ≤ 2 ^ 4 by norm_num))
      (powBoundAux_154 h₁ 3)) (by norm_num)
  have hS : kappa1 k k + normFormConstant k + primitiveElementConstant k ≤ (k + 2) ^ 16 :=
    addLePow_65 hX (addLePow_65 hX hR hN (by norm_num)) hT (by norm_num)
  unfold blockSize
  exact xLePow_15 hX (mulLePow_30 (mulLePow_30
    (xLePow_9 hX (show 32 ≤ 2 ^ 5 by norm_num)) (powBoundAux_154 h₁ 2)) hS) (by norm_num)
/-- 证明 AbcPoly.sqrtLog b ^ 2 ≤ 85 * v。 -/ private theorem powLeMul_38 {b v : ℕ} (hvAux : 2 ≤ v) (hb : b ≤ 30 * v ^ 5) :
    AbcPoly.sqrtLog b ^ 2 ≤ 85 * v := by
  have h₁ : v ^ 5 ≤ 2 ^ (v * 5) :=
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 5).trans_eq (pow_mul 2 v 5).symm
  have h₂ : 6 * b ≤ 2 ^ (8 + v * 5) := by
    rw [pow_add]
    have : 6 * b ≤ 256 * v ^ 5 := by omega
    exact this.trans (Nat.mul_le_mul_left _ h₁)
  have := AbcPoly.powLeAdd6 h₂
  omega
/-- 估计 AbcPoly.logLog c n E 的上界。 -/ private theorem powBoundAux_936 {X v c n E : ℕ} (hvAux : 2 ≤ v) (hvX : v ≤ X)
    (hc : c ≤ 30 * v ^ 4) (hn : n ≤ v) (hE : E ≤ X ^ (3136 * v)) :
    AbcPoly.logLog c n E ≤ X ^ (400000 * v ^ 8) := by
  have hX : 2 ≤ X := hvAux.trans hvX
  have hcnAux : c * n ≤ 30 * v ^ 5 :=
    (Nat.mul_le_mul hc hn).trans_eq (by ring)
  have hd := powLeMul_38 hvAux hcnAux
  have hl : Nat.log 2 n + 2 ≤ 2 * v := by have := Nat.log_le_self 2 n; omega
  have e₁ : c * (Nat.log 2 n + 2) * n ^ 2 * AbcPoly.sqrtLog (c * n) ^ 2 ≤ 5100 * v ^ 8 :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hc hl) (Nat.pow_le_pow_left hn 2)) hd).trans_eq
      (by ring)
  have hvX' : v ≤ X ^ 1 := by simpa using hvX
  have hNLeX : n ≤ X ^ 1 := by simpa using hn.trans hvX
  have h₁ : 4 * 2 ^ (c * (Nat.log 2 n + 2) * n ^ 2 * AbcPoly.sqrtLog (c * n) ^ 2) ≤
      X ^ (2 + 5100 * v ^ 8) :=
    mulLePow_30 (xLePow_9 hX (show 4 ≤ 2 ^ 2 by norm_num))
      (xLePow_9 hX (Nat.pow_le_pow_right two_pos e₁))
  have hd' : AbcPoly.sqrtLog (c * n) ^ 2 ≤ X ^ (7 + 1) :=
    hd.trans (mulLePow_30 (xLePow_9 hX (show 85 ≤ 2 ^ 7 by norm_num)) hvX')
  have hPowEqInvMulCancel_2 : v ^ 5 ≤ X ^ (1 * 5) := powBoundAux_154 hvX' 5
  have hFormEq : c * n ≤ X ^ (5 + 1 * 5) :=
    hcnAux.trans (mulLePow_30 (xLePow_9 hX (show 30 ≤ 2 ^ 5 by norm_num)) hPowEqInvMulCancel_2)
  have h₂ : 128 * n ^ 3 * AbcPoly.sqrtLog (c * n) ^ 2 * (c * n) ^ 4 * E ^ 4 ≤
      X ^ (12600 * v) :=
    xLePow_15 hX (mulLePow_30 (mulLePow_30 (mulLePow_30 (mulLePow_30
      (xLePow_9 hX (show 128 ≤ 2 ^ 7 by norm_num)) (powBoundAux_154 hNLeX 3)) hd')
      (powBoundAux_154 hFormEq 4)) (powBoundAux_154 hE 4)) (by omega)
  have e₂ : 12600 * v * (c * n) ≤ 378000 * v ^ 6 :=
    (Nat.mul_le_mul_left _ hcnAux).trans_eq (by ring)
  have h₃ := xLePow_15 hX (powBoundAux_154 h₂ (c * n)) e₂
  have hPowEqPowLePowRight_116 : v ^ 6 ≤ v ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hPowEqOneLePow_6 : 1 ≤ v ^ 8 := Nat.one_le_pow _ _ (by omega)
  unfold AbcPoly.logLog
  exact xLePow_15 hX (mulLePow_30 h₁ h₃) (by omega)
/-- 估计 AbcPoly.ar7 n m 的上界。 -/ private theorem powBoundAux_845 {X v n m : ℕ} (hvAux : 2 ≤ v) (hvX : v ≤ X) (hn : n ≤ v)
    (hm : m ≤ X ^ (1000000 * v ^ 8)) :
    AbcPoly.ar7 n m ≤ X ^ (816200000000000 * v ^ 9) := by
  have hX : 2 ≤ X := hvAux.trans hvX
  have hPowEqPowLePowRight_77 : v ^ 2 ≤ v ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hPowEqOneLePow_6 : 1 ≤ v ^ 8 := Nat.one_le_pow _ _ (by omega)
  have hn2 : n ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left hn 2
  have h₁ : (100 * m ^ 3) ^ 200 * 3 ^ (100 * n ^ 2) ≤ X ^ (700000000 * v ^ 8) :=
    xLePow_15 hX (mulLePow_30 (powBoundAux_154 (mulLePow_30
      (xLePow_9 hX (show 100 ≤ 2 ^ 7 by norm_num)) (powBoundAux_154 hm 3)) 200)
      (powBoundAux_154 (xLePow_9 hX (show 3 ≤ 2 ^ 2 by norm_num)) _)) (by omega)
  have ho : E.WidthExpThry.max5 n * 530 ≤ 1166000 * v := by
    unfold E.WidthExpThry.max5 ExpBd.max18
    omega
  have e : 700000000 * v ^ 8 * (E.WidthExpThry.max5 n * 530) ≤ 816200000000000 * v ^ 9 :=
    (Nat.mul_le_mul_left _ ho).trans_eq (by ring)
  unfold AbcPoly.ar7
  exact xLePow_15 hX (powBoundAux_154 h₁ _) e
/-- 以 (k + 2) ^ (y + 2) ^ 100 作为左端的上界。 -/ private theorem blockSizeLePow_2 {y s n k : ℕ} (hs : s ≤ y) (hn : n ≤ y) (hyk : y ≤ k) :
    (AbcPoly.towerSz AbcPoly.ar7 (y ^ 2 + 1) s n (blockSize k) + 1) * blockSize k ≤
      (k + 2) ^ (y + 2) ^ 100 := by
  set X := k + 2 with hAlgEqEval
  set v := y + 2 with hvdef
  have hX : 2 ≤ X := by omega
  have hvAux : 2 ≤ v := by omega
  have hvX : v ≤ X := by omega
  have hK := blockSizeLePow_3 k
  rw [← hAlgEqEval] at hK
  have hValEqOne_2 : v ≤ v ^ 6 := Nat.le_self_pow (by norm_num) v
  have hPowEqPowLePowRight_91 : v ^ 6 ≤ v ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hPowEqPowLePowRight_116 : v ^ 6 ≤ v ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hPowEqOneLePow_6 : 1 ≤ v ^ 8 := Nat.one_le_pow _ _ (by omega)
  have hPowEqPowLePowRight_89 : v ^ 8 ≤ v ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hPowEqOneLePow_12 : 1 ≤ v ^ 9 := Nat.one_le_pow _ _ (by omega)
  have hA : (4 * s + 2) * (y ^ 2 + 1) ≤ 6 * v ^ 3 :=
    (Nat.mul_le_mul (show 4 * s + 2 ≤ 6 * v by omega)
      (show y ^ 2 + 1 ≤ v ^ 2 by nlinarith)).trans_eq
      (by ring)
  have hc : (2 * s + 3) * ((4 * s + 2) * (y ^ 2 + 1)) ≤ 30 * v ^ 4 :=
    (Nat.mul_le_mul (show 2 * s + 3 ≤ 5 * v by omega) hA).trans_eq (by ring)
  have hk₁ : 1000 * blockSize k ^ 8 ≤ X ^ (10 + 23 * 8) :=
    mulLePow_30 (xLePow_9 hX (show 1000 ≤ 2 ^ 10 by norm_num)) (powBoundAux_154 hK 8)
  have hY : 2 * (1000 * blockSize k ^ 8) + 2 ≤ X ^ 196 :=
    xLePow_15 hX (addLePow_65 hX (mulLePow_30 (show 2 ≤ X ^ 1 by simpa using hX) hk₁)
      (show 2 ≤ X ^ 1 by simpa using hX) (by norm_num)) (by norm_num)
  set k₁ := 1000 * blockSize k ^ 8 with blockSizeAux_14
  set a₁ := (4 * s + 2) * (y ^ 2 + 1) with passAux_2
  have eT : 196 * ((4 * s + 14) * ((2 * s + 3) * a₁ * n) + 10 * (s + 2)) ≤ 109760 * v ^ 6 := by
    have : (4 * s + 14) * ((2 * s + 3) * a₁ * n) ≤ 540 * v ^ 6 :=
      (Nat.mul_le_mul (show 4 * s + 14 ≤ 18 * v by omega) (Nat.mul_le_mul (Nat.mul_le_mul
        (show 2 * s + 3 ≤ 5 * v by omega) hA) (show n ≤ v by omega))).trans_eq (by ring)
    omega
  have hT : RationalAbc.towerSz2 a₁ s n k₁ ≤ X ^ (109760 * v ^ 6) := by
    unfold RationalAbc.towerSz2
    exact xLePow_15 hX (powBoundAux_154 hY _) eT
  have hE : AbcPoly.ar27 s k₁ ≤ X ^ (3136 * v) := by
    unfold AbcPoly.ar27
    exact xLePow_15 hX (powBoundAux_154 hY _) (by omega)
  have hD := powBoundAux_936 (n := n) hvAux hvX hc (by omega) hE
  have hm : (RationalAbc.towerSz2 a₁ s n k₁ + 1) *
      AbcPoly.logLog ((2 * s + 3) * a₁) n (AbcPoly.ar27 s k₁) ^ 2 ≤
      X ^ (1000000 * v ^ 8) :=
    xLePow_15 hX (mulLePow_30 (addLePow_73 hX hT) (powBoundAux_154 hD 2)) (by omega)
  have hL := powBoundAux_845 (n := n) hvAux hvX (by omega) hm
  have hloc : AbcPoly.towerSz3 (AbcPoly.constConst2 AbcPoly.ar7) a₁ s n k₁ ≤
      X ^ (817000000000000 * v ^ 9) := by
    unfold AbcPoly.towerSz3 AbcPoly.constConst2
    exact xLePow_15 hX (mulLePow_30 (addLePow_73 hX hL) hT) (by omega)
  have hB : AbcPoly.towerSz AbcPoly.ar7 (y ^ 2 + 1) s n (blockSize k) ≤
      X ^ (1636000000000000 * v ^ 9) := by
    change (10 ^ 4 * blockSize k ^ 8 *
      (AbcPoly.towerSz3 (AbcPoly.constConst2 AbcPoly.ar7) a₁ s n k₁ + 1)) ^ 2 ≤ _
    exact xLePow_15 hX (powBoundAux_154 (mulLePow_30 (mulLePow_30
      (xLePow_9 hX (show 10 ^ 4 ≤ 2 ^ 14 by norm_num)) (powBoundAux_154 hK 8))
      (addLePow_73 hX hloc)) 2) (by omega)
  have hfin : 2 ^ 51 * v ^ 9 ≤ v ^ 100 :=
    calc 2 ^ 51 * v ^ 9 ≤ v ^ 91 * v ^ 9 := Nat.mul_le_mul_right _
          ((Nat.pow_le_pow_left hvAux 51).trans (Nat.pow_le_pow_right (by omega) (by norm_num)))
      _ = v ^ 100 := by ring
  norm_num at hfin
  exact xLePow_15 hX (mulLePow_30 (addLePow_73 hX hB) hK) (by omega)
/-- 证明 b ≤ G b。 -/ private theorem growthDominatesIdentity {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) : b ≤ G b := by
  have h : b ≤ arithmeticAux a b := by
    unfold arithmeticAux
    exact (show b ≤ a + b + 2 by omega).trans (Nat.le_self_pow (by positivity) _)
  exact h.trans (hG.2 b)
/-- 估计 b 的上界。 -/ private theorem bLePow_5 {G : ℕ → ℕ} (h : ∀ b, b ≤ G b) : ∀ m b, b ≤ G^[m] b
  | 0, _ => le_rfl
  | m + 1, b => by
    rw [Function.iterate_succ_apply']
    exact (bLePow_5 h m b).trans (h _)
/-- 证明 (y + 2) ^ 100 ≤ G' y。 -/ private theorem symmetricGrowthHundredPowerLowerBound {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') (y : ℕ) :
    (y + 2) ^ 100 ≤ G' y := by
  have h₁ : (y + 2) ^ 100 ≤ arithmeticAux a y := by
    unfold arithmeticAux
    exact (Nat.pow_le_pow_left (show y + 2 ≤ a + y + 2 by omega) 100).trans
      (Nat.pow_le_pow_right (by omega)
        (le_trans (by norm_num) (Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2)))
  have h₂ : G y ≤ G^[9] y := by
    rw [Function.iterate_succ_apply]
    exact bLePow_5 (growthDominatesIdentity h.1) 8 _
  exact h₁.trans ((h.1.2 y).trans (h₂.trans (h.2 y)))
/-- 证明 y ^ 2 + 1 ≤ blockSize k。 -/ private theorem powLeBlockSize_2 {y k : ℕ} (hyk : y ≤ k) : y ^ 2 + 1 ≤ blockSize k := by
  have hS : 1 ≤ kappa1 k k + normFormConstant k + primitiveElementConstant k := by
    have : 0 < primitiveElementConstant k := by unfold primitiveElementConstant; positivity
    omega
  have h : (k + 1) ^ 2 ≤ blockSize k := by
    unfold blockSize
    calc (k + 1) ^ 2 = 1 * (k + 1) ^ 2 * 1 := by ring
      _ ≤ 32 * (k + 1) ^ 2 * (kappa1 k k + normFormConstant k + primitiveElementConstant k) := by gcongr; omega
  exact le_trans (by nlinarith) h
/-- 证明条件 CardCondArithCond。 -/ theorem unfoldPass : CardCondArithCond := by
  unfold CardCondArithCond IntermediateFieldSubmodMatrixData CardCond_18
  intro iteratedPreimageIsPullback pass a G G' step d ι κ _ _ n s y k hy hyk hn
  have hι : Fintype.card ι ≤ y := by omega
  have hκ : Fintype.card κ ≤ y := by omega
  have hd : d ≤ y := by omega
  have hny : n ≤ y := by omega
  have hs : s ≤ y := by omega
  have hKBound : k ≤ blockSize k := (Nat.le_self_pow (by norm_num) k).trans (powLeBlockSize k)
  have hA := powLeBlockSize_2 hyk
  have hprodA : ∀ {α : Type} [Fintype α], Fintype.card α ≤ y →
      Fintype.card (α × Fin d) ≤ y ^ 2 + 1 := fun {α} _ h => by
    rw [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul h hd]
  have hC := iteratedPreimageIsPullback (ι × Fin d) (κ × Fin d) Unit n s (y ^ 2 + 1) (blockSize k) (hprodA hι) (hprodA hκ)
    (by rw [Fintype.card_unit]; omega) (by omega) hA hn (hny.trans (hyk.trans hKBound))
    (hs.trans (hyk.trans hKBound))
  have hO := pass.2 d ι κ n s k _ _ (hι.trans hyk) (hκ.trans hyk) (hd.trans hyk) hn (hny.trans hyk)
    (hs.trans hyk) hC
  have hB := (blockSizeLePow_2 hs hny hyk).trans
    (Nat.pow_le_pow_right (by omega) (symmetricGrowthHundredPowerLowerBound step y))
  exact Roth.Subspace.hJHQ hO
    ((Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ (blockSizePos k)).trans hB)) hB
end Arithmetic.V.SubIffFam
end

/- P.M73299 -/
section
open MvPolynomial
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF.PPM.WCP Arithmetic.V.WittTaylorExpansion.ToAlgHomApplyCoeToAlgHomTheory Arithmetic.V.WittTaylorExpansion.Affine
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier pull)
open Arithmetic.submoduleMatrix.ConstSaturation (elimInr_11)
open Arithmetic.WittVan (fac5)
/-- 证明 4 * (x * y) ≤ (x + y) ^ 2。 -/ private theorem mulLePow_39 (x y : ℕ) : 4 * (x * y) ≤ (x + y) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((x : ℤ) - y)]
/-- 以 arithmeticAux a k 作为左端的上界。 -/ private theorem factorialBound_18 {a s m k : ℕ} (h : s + (m + 1) ≤ a) :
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
/-- 证明 G b ≤ G^[9] b。 -/ private theorem powBoundAux_435 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) : G b ≤ G^[9] b := by
  have hidAux : id ≤ G := fun x => by
    have h1 : a + x + 2 ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
    have h2 : arithmeticAux a x ≤ G x := hG.2 x
    unfold arithmeticAux at h2
    change x ≤ G x
    omega
  rw [Function.iterate_succ_apply]
  exact Function.id_le_iterate_of_id_le hidAux 8 (G b)
/-- 证明左端属于 smDep2 p _ K 1 γ。 -/ private theorem renameMemSubmodDep_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {σ ι : Type}
    {e : σ → ι} (he : Function.Injective e) {γ : ℝ} {A : MatCoeffCarrier K n σ} (hA : A ∈ smDep2 p _ K 1 γ) :
    rename (elimInr_11 n e) A ∈ smDep2 p _ K 1 γ := by
  refine depIffSupp2.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := Arithmetic.submoduleMatrix.ConstSaturation.bEqFinsupp he hb
  rw [Arithmetic.submoduleMatrix.ConstSaturation.finsuppEq_23, Pi.one_comp]
  exact depIffSupp2.1 hA a ha
/-- 证明左端属于 idealDep p c (pull p K n e A)。 -/ private theorem pullMemIdealDep {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {σ ι : Type}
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
/-- 证明条件 TaylorExpansionCond。 -/ theorem clearElim : TaylorExpansionCond := by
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

/- P.M93554 -/
section
namespace Arithmetic.V.SubIffFam
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MatFld
/-- 逐项验证 HeightResidueShortCoversData 所需的条件。 -/ theorem hstepAevalHstepHsize : HeightResidueShortCoversData :=
  ⟨HeightResidueShortCoversData.hstepAeval, HeightResidueShortCoversData.hGGAsSum, HeightResidueShortCoversData.zeroLeOneOneBound,
    HeightResidueShortCoversData.submodMatrixPowBound, HeightResidueShortCoversData.hkArithAddBound, HeightResidueShortCoversData.leTransPowBound,
    HeightResidueShortCoversData.hstepPowBound, HeightResidueShortCoversData.hstepHsize, HeightResidueShortCoversData.powBoundHnorm,
    HeightResidueShortCoversData.baseAux_3, HeightResidueShortCoversData.addBoundNatDegree, HeightResidueShortCoversData.denCof⟩
/-- 证明条件 IdealMvPolyCond_23。 -/ theorem trueGt_3 (a : ℕ) : IdealMvPolyCond_23 a (exLogCard a 6) fun _ => True := by
  have up : ∀ i j, i < j → MatIsSymmCases a (exLogCard a i) (exLogCard a j) := fun _ _ h => bGtPowLePowRight monotoneLeRfl h
  have leaf : ∀ {P}, IntermediateFieldSubmodMatrixData P → ∀ j, P (exLogCard a (j + 1)) := fun h j => h a _ _ (up 0 _ j.succ_pos)
  have matEqPlace : ∀ b Q, exLogCard a 2 (b + Q) ≤ (Q + 2) ^ exLogCard a 2 b := fun b Q => by
    have := succIterateSuccApply a (9 ^ 2 - 1) b Q
    rwa [Nat.sub_add_cancel (by norm_num)] at this
  have s := hstepAevalHstepHsize
  have wi := hcalcCard_3 a _ _ (up 1 2 (by norm_num))
    (leaf (unfoldPass AbcPoly.cardCondArith_2 blockSizeAux) 0)
  have st := hstepWide a _ _ (up 2 3 (by norm_num)) matEqPlace wi (leaf s.algebra 1) (leaf s.short 1)
    (leaf s.special 1)
  have mesAux2 := hstepNumBound a _ _ (up 3 4 (by norm_num)) (leaf s.numBoundAux 2) (leaf s.special 2) st
  have aevalMemSubmodule := trueGtMerge a _ _ (up 4 5 (by norm_num)) mesAux2 (leaf s.merge 3) (leaf s.matrixCard 3)
    (leaf s.input 3) (leaf s.special 3) (leaf s.height 3)
  have toPAct := powBoundArith a _ _ (up 0 1 (by norm_num))
  have de := hstepLogBound a _ _ (up 2 5 (by norm_num))
    (addBoundSuccPos a _ _ (up 1 2 (by norm_num)) toPAct)
  exact liftHstep etaleLamElim a _ _ (up 5 6 (by norm_num)) (leaf s.weights 4) (leaf s.base 4) de aevalMemSubmodule
/-- 证明条件 PrimeCharPCond_28 a (exLogCard a 3)。 -/ theorem clearElimClear (clear : WittTaylorExpansion.PrimeCharPCond_8) (elim : WittVan.MvPIsHom) (a : ℕ) :
    PrimeCharPCond_28 a (exLogCard a 3) :=
  clearElim clear elim a _ _ (bGtPowLePowRight (i := 0) monotoneLeRfl)
end Arithmetic.V.SubIffFam
end

/- P.M61112 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial NumberField AbcStatement Arithmetic.V.EffectiveForm Arithmetic.V.WittTaylorExpansion Arithmetic.V.MvPolyPolyRootClsData
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst CharZeroPointCond)
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Fintype (card)
variable (a : ℕ) (G : ℕ → ℕ)
/-- 要求存在满足所列约束的 y。 -/ def MvPolyCardCond_10 : Prop := ∀ (g : ℕ) (κ π μ ι : Type) [Field κ] [Fintype ι] (p : π → κ) (A : μ → ι → MvPolynomial π ℤ),
  card ι ≤ g → (∀ m l, BddDegA g (A m l)) → (∃ y : ι → κ, y ≠ 0 ∧ ∀ m, ∑ l, aeval p (A m l) * y l = 0) →
    ∃ y : ι → MvPolynomial π ℤ, (∀ l, BddDegA (G g) (y l)) ∧ (∃ l, aeval p (y l) ≠ 0) ∧
      ∀ m, ∑ l, aeval p (A m l) * aeval p (y l) = 0
/-- 要求存在 P 使 BddDegA (G g) P。 -/ def CharZeroMvPolyCond_4 : Prop := ∀ (g : ℕ) (κ K π ι : Type) [Field κ] [Field K] [CharZero K] [Algebra κ K] [Fintype ι]
  (p : π → κ) (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ) (x : ι → K),
  card ι ≤ 2 * a → (∀ i, BddDegA g (ρ i)) → BddDegA g h → AevalPderivCond T (fun i => subst p (ρ i)) x →
    ∃ P : MvPolynomial (π ⊕ Option T) ℤ, BddDegA (G g) P ∧ subst p P ≠ 0 ∧
      aeval (fun o : Option T => o.elim (aeval x (subst p h)) fun t => x t) (subst p P) = 0
/-- 规定 ht (W.coeff α) ≤ G g * (1 + h)。 -/ def NumFieldMvPolyCond_21 : Prop := ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι] (P W : MvPolynomial ι F) (h : ℝ),
  card ι ≤ 2 * a + 1 → P ≠ 0 → P.totalDegree ≤ g → (∀ α, ht (P.coeff α) ≤ h) → W ∣ P → (∃ α, W.coeff α = 1) →
    ∀ α, ht (W.coeff α) ≤ G g * (1 + h)
/-- 规定 c' ∘ j = c 等条件。 -/ def CardCond_44 {γ γ' F : Type} [Fintype γ'] [Field F] [NumberField F] (c : γ → F) (c' : γ' → F) (j : γ → γ') (e : ℕ)
    (h : ℝ) : Prop := c' ∘ j = c ∧ card γ' ≤ e ∧ ∀ k, ht (c' k) ≤ h
/-- 要求存在 γ' 等，使所列约束同时成立。 -/ def IsHomogGenCond_2 : Prop := ∀ (g s : ℕ) (F K γ ι : Type) [Field F] [NumberField F] [Field K] [Algebra F K] [Fintype γ]
  [Fintype ι] (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K), card ι ≤ a → card γ ≤ g →
  (∀ i, BddDegA g (ρ i)) → AevalPderivCond (Finset.univ.map e) (fun i => subst c (ρ i)) x → AlgebraicIndependent F (x ∘ e) →
    ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → F) (j : γ → γ') (θ : MvPolynomial (γ' ⊕ ι) ℤ)
      (W B : Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ)),
      CardCond_44 c c' j (G g) (G g * (1 + ∑ k, ht (c k))) ∧ BddDegA (G g) θ ∧ NatDegreeBddDegreeCond (G g) W ∧ NatDegreeBddDegreeCond (G g) B ∧
      (∀ l, NatDegreeBddDegreeCond (G g) (A l)) ∧ W.Monic ∧
      let c'' := algebraMap F K ∘ c'
      let ϑ := derivationAux_2 c'' x θ
      evalDerivation c'' (x ∘ e) ϑ W = 0 ∧ DegreeEvalDerivationCond c'' (x ∘ e) ϑ W ∧ evalDerivation c'' (x ∘ e) ϑ B ≠ 0 ∧
        ∀ l, evalDerivation c'' (x ∘ e) ϑ B * x l = evalDerivation c'' (x ∘ e) ϑ (A l)
/-- 要求存在 q 使 BddDegA (G g) q。 -/ def PolyMvPolyCond_3 : Prop := ∀ (g : ℕ) (K γ ι : Type) [Field K] (c : γ → K) (t : ι → K) (ϑ : K)
  (W b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), W.Monic → NatDegreeBddDegreeCond g W → NatDegreeBddDegreeCond g b → evalDerivation c t ϑ W = 0 →
  DegreeEvalDerivationCond c t ϑ W → evalDerivation c t ϑ b ≠ 0 → ∃ (q : MvPolynomial (γ ⊕ ι) ℤ) (b' : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
    BddDegA (G g) q ∧ NatDegreeBddDegreeCond (G g) b' ∧ derivationAux_2 c t q ≠ 0 ∧ derivationAux_2 c t q = evalDerivation c t ϑ b' * evalDerivation c t ϑ b
/-- 规定所列各项多项式取值条件。 -/ def NumFieldMvPolyCond_7 : Prop := ∀ (g s : ℕ) (F γ ι Ψ : Type) [Field F] [NumberField F] [Fintype γ] [Fintype ι] [Fintype Ψ]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  0 < s → card ι ≤ a → card γ + card Ψ ≤ g → (∀ i, BddDegA g (ρ i)) →
  AevalPderivCond (Finset.univ.map e) (fun i => subst c (ρ i)) x → (∀ l, x l ≠ 0) →
  (∀ f, BddDegA g (num f) ∧ BddDegA g (den f) ∧ derivationAux_2 c x (num f) ≠ 0 ∧ derivationAux_2 c x (den f) ≠ 0) →
    MvPolyAevalCond_2 (G g) (G g * (1 + ∑ k, ht (c k))) (x ∘ e) ∨
    ∃ (γ' Φ : Type) (_ : Fintype γ') (_ : Fintype Φ) (𝓜 : BinGauss γ' s Φ Unit) (c' : γ' → F) (j : γ → γ') (ϑ : F)
      (v : Φ → F) (co : ι → Φ) (sym : Ψ → Φ), CardCond_44 c c' j (G g) (G g * (1 + ∑ k, ht (c k))) ∧
      IsAdmissible (G g) 𝓜 (evalEqZero_4 c') ∧ IsPointAux 𝓜 c' (x ∘ e) ϑ v ∧ v ∘ co = x ∧
      (∀ f, ht (v f) ≤ G g * (1 + ∑ k, ht (c k) + ∑ l, ht (x l))) ∧
      ∀ (S : Type) [CommRing S] (c'' : γ' → S) (T : Fin s → S) (Θ : S) (v' : Φ → S), AevalCond_2 (evalEqZero_4 c') c'' →
        IsPointAux 𝓜 c'' T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (derivationAux_2 (c'' ∘ j) (v' ∘ co) (den f)) ∧
            v' (sym f) * derivationAux_2 (c'' ∘ j) (v' ∘ co) (den f) = derivationAux_2 (c'' ∘ j) (v' ∘ co) (num f)) ∧
          ∀ h, BddDegA g h → derivationAux_2 c x h = 0 → derivationAux_2 (c'' ∘ j) (v' ∘ co) h = 0
/-- 规定条件 CharZeroMvPolyCond_4 a G'。 -/ def LangCond_4 : Prop := ∀ a G G', MatIsSymmCases a G G' → MvPolyCardCond_10 G → CharZeroMvPolyCond_4 a G'
/-- 规定条件 NumFieldMvPolyCond_21 a G'。 -/ def LangCond_5 : Prop := ∀ a G G', MatIsSymmCases a G G' → Lang.NumFieldPolyCond G → NumFieldQuotOfSizeCond G → NumFieldMvPolyCond_21 a G'
/-- 规定条件 IsHomogGenCond_2 a G'。 -/ def ArithCond_10 : Prop := ∀ a G G', MatIsSymmCases a G G' → NumFieldQuotOfSizeCond G → CharZeroMvPolyCond_4 a G → NumFieldMvPolyCond_21 a G → IsHomogGenCond_2 a G'
/-- 规定条件 NumFieldMvPolyCond_7 a G'。 -/ def ArithCond_21 : Prop := CharZeroPointCond → CharZeroIntermediateFieldCond_8 → MvPolyPolyCond → ∀ a G G', MatIsSymmCases a G G' → NumFieldQuotOfSizeCond G →
  CharZeroMvPolyCond_4 a G → IsHomogGenCond_2 a G → PolyMvPolyCond_3 G → NumFieldMvPolyCond_7 a G'
end Arithmetic.V.SubIffFam
end
end

/- P.M93015 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial AbcStatement Arithmetic.V.EffectiveForm Arithmetic.One
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open Arithmetic.V.RationalAbc (elimPadicNorm)
open Fintype (card)
/-- 汇集 γ、c 等数据。 -/ structure IsAlgClosedCharZeroCond_2 (σ : Type) (r : ℕ) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  c : γ → ℚ
  s : ℕ
  e : Fin s ↪ σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ
  ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ
/-- 取结构投影的类型，供下列实例使用。 -/ private abbrev projectionType93015 {T : Sort*} (_ : T) := T
/-- 用结构投影提供类型类实例。 -/ instance fieldProjection93015Aux1Part0 : projectionType93015 @IsAlgClosedCharZeroCond_2.fintype := @IsAlgClosedCharZeroCond_2.fintype
namespace IsAlgClosedCharZeroCond_2
variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : IsAlgClosedCharZeroCond_2 σ r)
/-- 规定 card 𝓛.γ ≤ g 等条件。 -/ def CardAbs (g : ℕ) : Prop := card 𝓛.γ ≤ g ∧ (∀ i, BddDegA g (𝓛.R i)) ∧ ∀ i, BddDegA g (𝓛.ρ i)
/-- 取值为 1 + ∑ k, ht (𝓛.c k)。 -/ def height : ℝ := 1 + ∑ k, ht (𝓛.c k)
/-- 规定左端为 0。 -/ def DerivationPderivCond (x v : σ ⊕ Fin r → ℚ) : Prop := ∀ i, ∑ l, derivationAux_2 𝓛.c x (pderiv (.inr l) (𝓛.ρ i)) * v l = 0
/-- 汇集 ne_zero、zero 等数据。 -/ structure RelativeAt (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) : Prop where
  ne_zero : ∀ l, x l ≠ 0
  zero : ∀ i, derivationAux_2 𝓛.c x (𝓛.ρ i) = 0
  hAevalNeZero : aeval x (matrixDependent fun i => subst 𝓛.c (𝓛.ρ i)) ≠ 0
  etale : AevalPderivCond (Finset.univ.map 𝓛.e) (fun i => subst 𝓛.c (𝓛.R i)) (x ∘ .inl)
  dual : ∀ i j, V i (.inl j) = if i = j then 1 else 0
  tangent : ∀ i, 𝓛.DerivationPderivCond x (V i)
  existsSubmodSpan : ∀ i j, A i (.inl (𝓛.e j)) = if i = j then 1 else 0
  cAux : ∀ k, 𝓛.DerivationPderivCond x (A k) ∧
    ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, derivationAux_2 𝓛.c (x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * A k (.inl l) = 0
/-- 规定所列各项导子条件。 -/ def SubEqCases {r' : ℕ} (x : σ ⊕ Fin r → ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)
    (Λ : ℝ) : Prop :=
  (∀ b, 𝓛.DerivationPderivCond x (ν b)) ∧ (∀ z : σ → ℚ, ∃ y y', ∀ i, z i = (Matrix.vecMul y A + Matrix.vecMul y' ν) (.inl i)) ∧
    ∃ m₀ m₁ : ℕ, 0 < m₀ ∧ 0 < m₁ ∧ Real.log (m₀ * m₁) ≤ Λ ∧ ∀ w, ∃ B : Fin 𝓛.s → σ ⊕ Fin r,
      (A.submatrix id B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (B j) = 0) →
        ∀ l, elimPadicNorm w (m₀ * ((ν b + Matrix.vecMul y A) l / x l)) ≤ w.elim (m₀ * m₁ : ℝ) fun _ => 1
/-- 要求存在 γ' 等，使所列约束同时成立。 -/ def MatrixCardCond_2 (x : σ ⊕ Fin r → ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (g : ℕ) (Λ : ℝ) : Prop :=
  ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → ℚ) (r' : ℕ) (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ), card γ' ≤ g ∧
    (∀ k, ht (c' k) ≤ Λ) ∧ r' ≤ card σ ∧ (∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l)) ∧ 𝓛.SubEqCases x A ν Λ
end IsAlgClosedCharZeroCond_2
variable (a : ℕ) (G : ℕ → ℕ)
/-- 规定 MvPolyAevalCond_2 的适用条件。 -/ def NumFieldCardCond : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : IsAlgClosedCharZeroCond_2 σ r) (K k δ l y g Q : ℕ)
  (x : σ ⊕ Fin r → ℚ) V A (J Λ : ℝ), 0 < r → 0 < 𝓛.s → 0 < k → card σ + r ≤ K →
  (∀ i, (subst 𝓛.c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → 𝓛.CardAbs g → 𝓛.RelativeAt x V A → 𝓛.MatrixCardCond_2 x A g Λ →
  (Q + 2) ^ G g * (𝓛.height + Λ) ≤ J → ∑ l, Height.logHeight₁ (x l) ≤ K * J → FinitePlaceInfinitePlaceCond x V (J / k) →
    MvPolyAevalCond_2 (G g) (J / (Q + 1)) fun i => x (.inl (𝓛.e i))
/-- 规定所列情形至少成立一种。 -/ def NumFieldCardCond_3 (Y : ℕ → ℕ) : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : IsAlgClosedCharZeroCond_2 σ r) (g : ℕ)
  (x : σ ⊕ Fin r → ℚ) V A, (card σ + r + 1) ^ (card σ + 1) ≤ a → (∀ i, ∃ f, 𝓛.ρ i = rename .inr f) → 𝓛.CardAbs g →
  𝓛.RelativeAt x V A → Exceptional (Y g) (x ∘ .inl) ∨ (MvPolyAevalCond_2 (G g) (Y g * 𝓛.height) fun i => x (.inl (𝓛.e i))) ∨
    𝓛.MatrixCardCond_2 x A (G g) (Y g * 𝓛.height)
end Arithmetic.V.SubIffFam
end
end

/- P.M47477 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra
open MvPolynomial NumberField AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.V.WittTaylorExpansion Arithmetic.V.MvPolyPolyRootClsData
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst CharZeroPointCond)
open Arithmetic.V.EffectiveLogDerivatives (SubmonoidEtaleCoordinatesIsOpenData)
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Fintype (card)
/-- 要求存在 K 等，使所列约束同时成立。 -/ def NumFieldMvPolyCond_25 : Prop := CharZeroPointCond → ∀ (F γ ι : Type) (s : ℕ) [Field F] [NumberField F] [Fintype ι]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  AevalPderivCond (Finset.univ.map e) (fun i => subst c (ρ i)) x →
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (x' : ι → K) (z : PtA K F), SubmonoidEtaleCoordinatesIsOpenData z ∧
      (∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) ∧ (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) ∧
      AevalPderivCond (Finset.univ.map e) (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' ∧ AlgebraicIndependent F (x' ∘ e)
/-- 规定 MvPolyAevalCond_2 的适用条件。 -/ def NumFieldMvPolyCond_13 : Prop := ∀ (g s : ℕ) (F γ : Type) [Field F] [NumberField F] [Fintype γ] (c : γ → F)
  (q : MvPolynomial (γ ⊕ Fin s) ℤ) (t : Fin s → F), BddDegA g q → subst c q ≠ 0 → aeval t (subst c q) = 0 →
    MvPolyAevalCond_2 g ((g + 1) * (1 + ∑ k, ht (c k))) t
/-- 要求存在 Φ 等，使所列约束同时成立。 -/ def CharZeroMvPolyCond_30 (G : ℕ → ℕ) : Prop := ∀ (g s : ℕ) (F K γ ι Ψ : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  [Fintype γ] [Fintype ι] [Fintype Ψ] (c : γ → F) (e : Fin s ↪ ι) (x : ι → K) (θ : MvPolynomial (γ ⊕ ι) ℤ)
  (W B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ), 0 < s → card γ + card ι + card Ψ ≤ g → BddDegA g θ → NatDegreeBddDegreeCond g W →
  NatDegreeBddDegreeCond g B → (∀ l, NatDegreeBddDegreeCond g (A l)) → W.Monic → AlgebraicIndependent F (x ∘ e) → (∀ l, x l ≠ 0) →
  (∀ f, BddDegA g (num f) ∧ BddDegA g (den f) ∧ derivationAux_2 (algebraMap F K ∘ c) x (num f) ≠ 0 ∧
    derivationAux_2 (algebraMap F K ∘ c) x (den f) ≠ 0) →
  evalDerivation (algebraMap F K ∘ c) (x ∘ e) (derivationAux_2 (algebraMap F K ∘ c) x θ) W = 0 →
  DegreeEvalDerivationCond (algebraMap F K ∘ c) (x ∘ e) (derivationAux_2 (algebraMap F K ∘ c) x θ) W →
  evalDerivation (algebraMap F K ∘ c) (x ∘ e) (derivationAux_2 (algebraMap F K ∘ c) x θ) B ≠ 0 →
  (∀ l, evalDerivation (algebraMap F K ∘ c) (x ∘ e) (derivationAux_2 (algebraMap F K ∘ c) x θ) B * x l =
    evalDerivation (algebraMap F K ∘ c) (x ∘ e) (derivationAux_2 (algebraMap F K ∘ c) x θ) (A l)) →
    ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : BinGauss γ s Φ Unit) (v : Φ → K) (co : ι → Φ) (sym : Ψ → Φ),
      IsAdmissible (G^[4] g) 𝓜 (evalEqZero_4 c) ∧ 𝓜.W = W ∧
      IsPointAux 𝓜 (algebraMap F K ∘ c) (x ∘ e) (derivationAux_2 (algebraMap F K ∘ c) x θ) v ∧ v ∘ co = x ∧
      ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S), AevalCond_2 (evalEqZero_4 c) c'' →
        IsPointAux 𝓜 c'' T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (derivationAux_2 c'' (v' ∘ co) (den f)) ∧
            v' (sym f) * derivationAux_2 c'' (v' ∘ co) (den f) = derivationAux_2 c'' (v' ∘ co) (num f)) ∧
          ∀ h, derivationAux_2 (algebraMap F K ∘ c) x h = 0 → derivationAux_2 c'' (v' ∘ co) h = 0
/-- 规定条件 CharZeroMvPolyCond_30 G。 -/ def MonotoneCondCond_2 : Prop := CharZeroIntermediateFieldCond_8 → MvPolyPolyCond → ∀ a G, MonotoneCond a G → PolyMvPolyCond_3 G → CharZeroMvPolyCond_30 G
end Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra
end
end

/- P.M39284 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open Fintype (card)
/-- 用有限和定义 baseChangeToAffine。 -/ def baseChangeToAffine {ι K : Type} [CommRing K] [Fintype ι] {s : ℕ} (x : ι → K) (t : Fin s → K) :
    ι ⊕ Option (Fin s) → MvPolynomial ι K :=
  Sum.elim X fun o => o.elim (∑ l, C (x l) * X l) fun i => C (t i)
/-- 用有限和定义 elimAux_17。 -/ def elimAux_17 {ι K : Type} [CommRing K] [Fintype ι] {s : ℕ} (μ : ι → ℕ) (x : ι → K) (t : Fin s → K) :
    ι ⊕ Option (Fin s) → K :=
  Sum.elim (fun l => (μ l : K)) fun o => o.elim (∑ l, (μ l : K) * x l) t
variable (a : ℕ) (G : ℕ → ℕ)
/-- 要求存在 P 使 BddDegA (G g) P。 -/ def CharZeroMvPolyCond_21 : Prop := ∀ (g s : ℕ) (F K γ ι : Type) [Field F] [CharZero F] [Field K] [Algebra F K] [Fintype γ]
  [Fintype ι] (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K), card ι ≤ a →
  (∀ i, BddDegA g (ρ i)) → AevalPderivCond (Finset.univ.map e) (fun i => subst c (ρ i)) x →
    ∃ P : MvPolynomial (γ ⊕ (ι ⊕ Option (Fin s))) ℤ, BddDegA (G g) P ∧ subst c P ≠ 0 ∧
      aeval (baseChangeToAffine x (x ∘ e)) (subst c P) = 0
/-- 要求存在 V 等，使所列约束同时成立。 -/ def CharZeroMvPolyCond_10 : Prop := ∀ (s : ℕ) (F K ι : Type) [Field F] [CharZero F] [Field K] [Algebra F K] [Fintype ι]
  (W : MvPolynomial (ι ⊕ Option (Fin s)) F) (x : ι → K) (t : Fin s → K), W ≠ 0 → AlgebraicIndependent F t →
  aeval (baseChangeToAffine x t) W = 0 → ∃ (V : MvPolynomial (ι ⊕ Option (Fin s)) F) (μ : ι → ℕ), V ∣ W ∧
    (∃ α, V.coeff α = 1) ∧ (∀ l, μ l ≤ W.totalDegree) ∧ aeval (elimAux_17 μ x t) V = 0 ∧
    aeval (elimAux_17 μ x t) (pderiv (.inr none) V) ≠ 0 ∧
    ∀ l, x l * aeval (elimAux_17 μ x t) (pderiv (.inr none) V) = -aeval (elimAux_17 μ x t) (pderiv (.inl l) V)
/-- 要求存在 V 使 V ∣ W。 -/ def NumFieldPolyCond_3 : Prop := ∀ (s : ℕ) (F K : Type) [Field F] [Field K] [Algebra F K]
  (W : MvPolynomial (Option (Fin s)) F) (ϑ : K) (t : Fin s → K), W ≠ 0 → AlgebraicIndependent F t →
  aeval (fun o : Option (Fin s) => o.elim ϑ t) W = 0 → ∃ V : MvPolynomial (Option (Fin s)) F, V ∣ W ∧
    (∃ α, V.coeff α = 1) ∧ aeval (fun o : Option (Fin s) => o.elim ϑ t) V = 0 ∧ 0 < V.degreeOf none ∧
    ∀ b : Polynomial (MvPolynomial (Fin s) F), b.natDegree < V.degreeOf none →
      b.eval₂ (aeval t).toRingHom ϑ = 0 → b = 0
/-- 规定条件 CharZeroMvPolyCond_21 a G^[2]。 -/ def MonotoneCondCond_3 : Prop := ∀ a G, MonotoneCond a G → CharZeroMvPolyCond_4 a G → CharZeroMvPolyCond_21 a G^[2]
end Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra
end
end

/- P.M75725 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm.MvPolyBddDegreeCond
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
/-- 用代入值定义 mvPolyAux_211。 -/ def mvPolyAux_211 {τ σ F : Type} [CommRing F] (w : τ → F) : MvPolynomial (τ ⊕ σ) ℤ →ₐ[ℤ] MvPolynomial σ F :=
  aeval (Sum.elim (fun k => C (w k)) X)
/-- 由定义得 subst w R = mvPolyAux_211 w R。 -/ theorem mvPolyEq_64 {τ σ F : Type} [CommRing F] (w : τ → F) (R : MvPolynomial (τ ⊕ σ) ℤ) :
    subst w R = mvPolyAux_211 w R := rfl
/-- 用有限和定义 specIdentity。 -/ def specIdentity {τ σ F : Type} [CommRing F] (Q : MvPolynomial σ F) (p : Q.support → τ) : MvPolynomial (τ ⊕ σ) ℤ :=
  ∑ α : Q.support, X (Sum.inl (p α)) * monomial (Finsupp.mapDomain Sum.inr (α : σ →₀ ℕ)) 1
/-- 给出 aeval φ (specIdentity Q p) 的等价表达式。 -/ theorem aevalEq_236 {τ σ F S : Type} [CommRing F] [CommRing S] [Algebra F S] (Q : MvPolynomial σ F)
    (p : Q.support → τ) (φ : τ ⊕ σ → S) (hφ : ∀ α, φ (Sum.inl (p α)) = algebraMap F S (Q.coeff α)) :
    aeval φ (specIdentity Q p) = aeval (φ ∘ Sum.inr) Q := by
  classical
  conv_rhs => rw [Q.as_sum]
  rw [specIdentity, map_sum, map_sum, ← Finset.sum_coe_sort Q.support]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_mul, aeval_X, hφ, aeval_monomial, aeval_monomial,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp
/-- 证明 mvPolyAux_211 w (specIdentity Q p) = Q。 -/ theorem mvPolyEqQ {τ σ F : Type} [CommRing F] (Q : MvPolynomial σ F) (p : Q.support → τ) (w : τ → F)
    (hw : ∀ α, w (p α) = Q.coeff α) : mvPolyAux_211 w (specIdentity Q p) = Q := by
  have h := aevalEq_236 (S := MvPolynomial σ F) Q p (Sum.elim (fun k => C (w k)) X)
    (fun α => by simp [hw, MvPolynomial.algebraMap_eq])
  simp only [Function.comp_def, Sum.elim_inr, aeval_X_left_apply] at h
  rw [mvPolyAux_211]
  convert h using 3 <;> exact Subsingleton.elim _ _
/-- 证明总次数与系数绝对值之和的界。 -/ theorem specEqBound {τ σ F : Type} [CommRing F] (Q : MvPolynomial σ F) (p : Q.support → τ) :
    BddDegA (Q.totalDegree + 1 + Q.support.card) (specIdentity Q p) := by
  classical
  have hm : ∀ α : Q.support, BddDegA Q.totalDegree
      (monomial (Finsupp.mapDomain Sum.inr (α : σ →₀ ℕ)) (1 : ℤ) : MvPolynomial (τ ⊕ σ) ℤ) := by
    intro α
    refine ⟨?_, ?_⟩
    · rw [totalDegree_monomial _ one_ne_zero,
        Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
      exact le_totalDegree α.2
    · change supportCoeff _ ≤ _
      rw [supportCoeffLeNatAbs]
      simpa using Nat.one_le_two_pow
  have h := boundedDegreeMembership_2 (σ := τ ⊕ σ) (g := 1 + Q.totalDegree) Finset.univ
    (fun α : Q.support => X (Sum.inl (p α)) * monomial (Finsupp.mapDomain Sum.inr (α : σ →₀ ℕ)) (1 : ℤ))
    (fun α _ => boundedDegree_3 (boundedDegreeMvPoly _) (hm α))
  simpa [specIdentity, Finset.card_univ, Fintype.card_coe, add_comm] using h
/-- 给出 (mvPolyAux_211 w R).coeff β 的等价表达式。 -/ theorem mvPolyEqAeval_9 {π σ F : Type} [CommRing F] (w : π → F) (R : MvPolynomial (π ⊕ σ) ℤ) (β : σ →₀ ℕ) :
    (mvPolyAux_211 w R).coeff β = aeval w ((sumAlgEquiv ℤ σ π (rename Sum.swap R)).coeff β) := by
  have h : (mvPolyAux_211 w : MvPolynomial (π ⊕ σ) ℤ →ₐ[ℤ] MvPolynomial σ F).toRingHom =
      (map (aeval w).toRingHom).comp ((sumAlgEquiv ℤ σ π).toRingHom.comp (rename Sum.swap).toRingHom) := by
    refine ringHom_ext (fun r => by simp) (fun i => ?_)
    rcases i with k | i <;> simp [mvPolyAux_211, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  have := congrArg (fun f => (f R).coeff β) h
  simpa [coeff_map] using this
/-- 给出 pderiv i' (aeval f P) 的等价表达式。 -/ theorem pderivEqPoly {σ σ' R A : Type} [CommRing R] [CommRing A] [Algebra R A] [DecidableEq σ]
    (f : σ → MvPolynomial σ' A) (i : σ) (i' : σ') (hf : ∀ j, pderiv i' (f j) = if j = i then 1 else 0)
    (P : MvPolynomial σ R) : pderiv i' (aeval f P) = aeval f (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [MvPolynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, hf, Derivation.leibniz, pderiv_X]
    simp only [smul_eq_mul, map_add, map_mul, aeval_X, Pi.single_apply]
    split_ifs <;> simp [mul_comm]
/-- 证明 (aeval f P).totalDegree ≤ P.totalDegree。 -/ theorem polynomialLeNatDegree {σ σ' R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (f : σ → MvPolynomial σ' A) (hf : ∀ j, (f j).totalDegree ≤ 1) (P : MvPolynomial σ R) :
    (aeval f P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (hf i))).trans ?_)
  simpa [Finsupp.sum] using le_totalDegree hα
/-- 估计 Q.support.card 的上界。 -/ theorem supportLeTotalDegree_2 {σ F : Type} [Fintype σ] [CommRing F] (Q : MvPolynomial σ F) :
    Q.support.card ≤ (Q.totalDegree + 1) ^ Fintype.card σ := by
  classical
  have h : Fintype.card Q.support ≤ Fintype.card (σ → Fin (Q.totalDegree + 1)) :=
    Fintype.card_le_of_injective (fun α i => ⟨(α : σ →₀ ℕ) i,
      Nat.lt_succ_of_le ((monomial_le_degreeOf i α.2).trans (degreeOf_le_totalDegree Q i))⟩)
      (fun α β h => Subtype.ext (Finsupp.ext fun i => by simpa using congrFun h i))
  simpa [Fintype.card_fun, Fintype.card_fin] using h
/-- 用多元多项式定义 aevalEq_20。 -/ def aevalEq_20 {τ : Type} {s : ℕ} (R : MvPolynomial (τ ⊕ Option (Fin s)) ℤ) : Polynomial (MvPolynomial (τ ⊕ Fin s) ℤ) :=
  optionEquivLeft ℤ (τ ⊕ Fin s) (rename (Sum.elim (fun k => some (Sum.inl k)) (Option.map Sum.inr)) R)
/-- 证明外层次数与各系数的规模界。 -/ theorem aevalEq_99 {τ : Type} {s g : ℕ} {R : MvPolynomial (τ ⊕ Option (Fin s)) ℤ} (hR : BddDegA g R) :
    NatDegreeBddDegreeCond g (aevalEq_20 R) :=
  optionEquivLeftAux (boundedDegreeRename hR _)
/-- 证明含多项式取值的等式。 -/ theorem aevalEqEqOptionEquivLeft {τ F : Type} [CommRing F] {s : ℕ} (w : τ → F) (R : MvPolynomial (τ ⊕ Option (Fin s)) ℤ) :
    (aevalEq_20 R).map (mvPolyAux_211 w : MvPolynomial (τ ⊕ Fin s) ℤ →ₐ[ℤ] MvPolynomial (Fin s) F).toRingHom =
      optionEquivLeft F (Fin s) (mvPolyAux_211 w R) := by
  have h : (Polynomial.mapRingHom (mvPolyAux_211 w : MvPolynomial (τ ⊕ Fin s) ℤ →ₐ[ℤ] MvPolynomial (Fin s) F).toRingHom).comp
      ((optionEquivLeft ℤ (τ ⊕ Fin s)).toRingHom.comp (rename (Sum.elim (fun k => some (Sum.inl k))
        (Option.map Sum.inr))).toRingHom) =
      (optionEquivLeft F (Fin s)).toRingHom.comp (mvPolyAux_211 w).toRingHom := by
    refine ringHom_ext (fun r => by simp) (fun i => ?_)
    rcases i with k | (_ | i) <;> simp [mvPolyAux_211, optionEquivLeft_X_none, optionEquivLeft_X_some, optionEquivLeft_C]
  exact RingHom.congr_fun h R
end Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory
namespace Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm.MvPolyBddDegreeCond Arithmetic.V.MvPolyPolyRootClsData
/-- 给出 derivationAux_2 的计算公式。 -/ theorem algebraMapEqAeval_4 {γ' F K : Type} [Field F] [Field K] [Algebra F K] {s : ℕ} (c' : γ' → F) (t : Fin s → K) :
    derivationAux_2 (algebraMap F K ∘ c') t = (aeval t).toRingHom.comp
      (mvPolyAux_211 c' : MvPolynomial (γ' ⊕ Fin s) ℤ →ₐ[ℤ] MvPolynomial (Fin s) F).toRingHom :=
  ringHom_ext (fun r => by simp [derivationAux_2]) (fun i => by rcases i with k | i <;> simp [derivationAux_2, mvPolyAux_211])
/-- 证明含多项式取值的等式。 -/ theorem optionEquivLeftEqAeval_4 {F K : Type} [Field F] [Field K] [Algebra F K] {s : ℕ} (t : Fin s → K) (y : K)
    (Q : MvPolynomial (Option (Fin s)) F) :
    (optionEquivLeft F (Fin s) Q).eval₂ (aeval t).toRingHom y = aeval (fun o : Option (Fin s) => o.elim y t) Q := by
  have h : (Polynomial.eval₂RingHom (aeval t).toRingHom y).comp (optionEquivLeft F (Fin s)).toRingHom =
      (aeval (fun o : Option (Fin s) => o.elim y t)).toRingHom :=
    ringHom_ext (fun r => by simp [optionEquivLeft_C])
      (fun i => by rcases i with _ | i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some])
  exact RingHom.congr_fun h Q
/-- 用有限和定义 evalIff。 -/ def evalIff {R : Type} [CommRing R] (ℓ : R) (D : ℕ) (q : Polynomial R) : Polynomial R :=
  ∑ k ∈ Finset.range (D + 1), Polynomial.C (q.coeff k * ℓ ^ (D - k)) * Polynomial.X ^ k
/-- 证明关于系数的条件。 -/ theorem aevalEqHomogComponent {R : Type} [CommRing R] (ℓ : R) (D : ℕ) (q : Polynomial R) (k : ℕ) :
    (evalIff ℓ D q).coeff k = if k ≤ D then q.coeff k * ℓ ^ (D - k) else 0 := by
  rw [evalIff, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]
/-- 证明 (evalIff ℓ D q).natDegree ≤ D。 -/ theorem evalIffLeD {R : Type} [CommRing R] (ℓ : R) (D : ℕ) (q : Polynomial R) :
    (evalIff ℓ D q).natDegree ≤ D :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ hk =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
/-- 证明含积的等式。 -/ theorem evalIffEqRange {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (ℓ : R) (D : ℕ) (q : Polynomial R)
    (y : S) : (evalIff ℓ D q).eval₂ f (f ℓ * y) = f ℓ ^ D * ∑ k ∈ Finset.range (D + 1), f (q.coeff k) * y ^ k := by
  rw [evalIff, Polynomial.eval₂_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, map_pow, mul_pow,
    ← pow_sub_mul_pow (f ℓ) hk]
  ring
/-- 证明外层次数与各系数的规模界。 -/ theorem evalIff_15 {σ : Type} {m D : ℕ} {ℓ : MvPolynomial σ ℤ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : NatDegreeBddDegreeCond m q) (hℓ : BddDegA m ℓ) : NatDegreeBddDegreeCond (D + m + D * m) (evalIff ℓ D q) := by
  refine ⟨(evalIffLeD ℓ D q).trans (by omega), fun k => ?_⟩
  rw [aevalEqHomogComponent]
  split_ifs with hk
  · refine boundedDegree ?_ (boundedDegree_3 (hq.2 k) (boundedDegree_4 hℓ (D - k)))
    have := Nat.mul_le_mul_right m (Nat.sub_le D k)
    linarith
  · exact boundedDegreeMvPoly_3 _
/-- 证明外层次数与各系数的规模界。 -/ theorem polynomialAux_20 {σ : Type} {m d : ℕ} {p : Polynomial (MvPolynomial σ ℤ)} (hp : NatDegreeBddDegreeCond m p)
    (hd : d ≤ m) : NatDegreeBddDegreeCond (m + 1) (Polynomial.X ^ d + p) := by
  refine ⟨(Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by have := hp.1; omega)), fun k => ?_⟩
  · rw [Polynomial.natDegree_X_pow]; omega
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
  refine boundedDegree_6 ?_ (hp.2 k)
  split_ifs
  · simpa using boundedDegreeMvPoly_4 (σ := σ) (g := m) (m := 1) (by simpa using Nat.one_le_two_pow)
  · exact boundedDegreeMvPoly_3 m
/-- 证明条件 DegreeEvalDerivationCond。 -/ theorem algebraMapDerivation {γ' F K : Type} [Field F] [Field K] [Algebra F K] {s : ℕ} (c' : γ' → F) (t : Fin s → K)
    (germAux_16 : K) (ℓ : MvPolynomial (γ' ⊕ Fin s) ℤ) (d : ℕ) (W : Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ))
    (hW : W.degree = d) (hℓ : mvPolyAux_211 c' ℓ ≠ 0)
    (hminAux : ∀ b : Polynomial (MvPolynomial (Fin s) F), b.natDegree < d →
      b.eval₂ (aeval t).toRingHom germAux_16 = 0 → b = 0) :
    DegreeEvalDerivationCond (algebraMap F K ∘ c') t (derivationAux_2 (algebraMap F K ∘ c') t ℓ * germAux_16) W := by
  intro a ha hav k
  by_cases h0 : a = 0
  · simp [h0]
  have he := algebraMapEqAeval_4 c' t
  have sumBound : a.natDegree < d := (Polynomial.natDegree_lt_iff_degree_lt h0).mpr (hW ▸ ha)
  have hb : ((a.map (mvPolyAux_211 c').toRingHom).comp (Polynomial.C (mvPolyAux_211 c' ℓ) * Polynomial.X)).natDegree < d := by
    refine lt_of_le_of_lt (Polynomial.natDegree_comp_le) ?_
    have h1 : (Polynomial.C (mvPolyAux_211 c' ℓ) * Polynomial.X).natDegree ≤ 1 := (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    have h2 : (a.map (mvPolyAux_211 c').toRingHom).natDegree ≤ a.natDegree := Polynomial.natDegree_map_le
    calc (a.map (mvPolyAux_211 c').toRingHom).natDegree * (Polynomial.C (mvPolyAux_211 c' ℓ) * Polynomial.X).natDegree
        ≤ a.natDegree * 1 := Nat.mul_le_mul h2 h1
      _ < d := by simpa using sumBound
  have htRank : ((a.map (mvPolyAux_211 c').toRingHom).comp (Polynomial.C (mvPolyAux_211 c' ℓ) * Polynomial.X)).eval₂
      (aeval t).toRingHom germAux_16 = 0 := by
    rw [Polynomial.eval₂_comp, Polynomial.eval₂_map]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
    have h1 : (aeval t).toRingHom (mvPolyAux_211 c' ℓ) = derivationAux_2 (algebraMap F K ∘ c') t ℓ := by rw [he]; rfl
    rw [h1, ← he]
    exact hav
  rcases Polynomial.comp_eq_zero_iff.mp (hminAux _ hb htRank) with h | ⟨_, h⟩
  · have h1 := congrArg (fun q => q.coeff k) h
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at h1
    rw [he]
    change (aeval t) ((mvPolyAux_211 c').toRingHom (a.coeff k)) = 0
    rw [h1, map_zero]
  · have h1 := congrArg (fun q => q.coeff 1) h
    simp at h1
    exact absurd h1 hℓ
end Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory
namespace Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm.MvPolyBddDegreeCond
/-- 给出 pderiv i (mvPolyAux_211 w R) 的等价表达式。 -/ theorem pderivEqMvPoly {τ σ F : Type} [CommRing F] [DecidableEq σ] (w : τ → F) (i : σ)
    (R : MvPolynomial (τ ⊕ σ) ℤ) : pderiv i (mvPolyAux_211 w R) = mvPolyAux_211 w (pderiv (Sum.inr i) R) := by
  classical
  refine pderivEqPoly _ (Sum.inr i) i (fun j => ?_) R
  rcases j with k | j
  · simp
  · simp [pderiv_X, Pi.single_apply]
/-- 用代入值定义 mvPolyAux_198。 -/ def mvPolyAux_198 {τ ι : Type} {s : ℕ} (μ : ι → ℕ) :
    MvPolynomial (τ ⊕ (ι ⊕ Option (Fin s))) ℤ →ₐ[ℤ] MvPolynomial (τ ⊕ Option (Fin s)) ℤ :=
  aeval (Sum.elim (fun k => X (Sum.inl k)) (Sum.elim (fun l => C (μ l : ℤ)) (fun o => X (Sum.inr o))))
/-- 用代入值定义 mvPolyAux_228。 -/ def mvPolyAux_228 {ι F : Type} [CommRing F] {s : ℕ} (μ : ι → ℕ) :
    MvPolynomial (ι ⊕ Option (Fin s)) F →ₐ[F] MvPolynomial (Option (Fin s)) F :=
  aeval (Sum.elim (fun l => C (μ l : F)) X)
/-- 给出 mvPolyAux_211 w (mvPolyAux_198 μ R) 的等价表达式。 -/ theorem mvPolyEq_60 {τ ι F : Type} [CommRing F] {s : ℕ} (w : τ → F) (μ : ι → ℕ)
    (R : MvPolynomial (τ ⊕ (ι ⊕ Option (Fin s))) ℤ) :
    mvPolyAux_211 w (mvPolyAux_198 μ R) = mvPolyAux_228 μ (mvPolyAux_211 w R) := by
  induction R using MvPolynomial.induction_on with
  | C r => simp [mvPolyAux_211, mvPolyAux_198, mvPolyAux_228]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    congr 1
    rcases i with k | l | o <;> simp [mvPolyAux_211, mvPolyAux_198, mvPolyAux_228]
/-- 估计 (mvPolyAux_228 μ R).totalDegree 的上界。 -/ theorem mvPolyLeTotalDegree_3 {ι F : Type} [Field F] {s : ℕ} (μ : ι → ℕ) (R : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    (mvPolyAux_228 μ R).totalDegree ≤ R.totalDegree :=
  polynomialLeNatDegree _ (fun j => by
    rcases j with l | o
    · exact (totalDegree_C _).le.trans zero_le_one
    · exact (totalDegree_X o).le) R
/-- 给出 pderiv none (mvPolyAux_228 μ R) 的等价表达式。 -/ theorem pderivEqMvPoly_2 {ι F : Type} [CommRing F] {s : ℕ} (μ : ι → ℕ) (R : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    pderiv none (mvPolyAux_228 μ R) = mvPolyAux_228 μ (pderiv (Sum.inr none) R) := by
  classical
  refine pderivEqPoly _ (Sum.inr none) none (fun j => ?_) R
  rcases j with l | o
  · simp
  · simp [pderiv_X, Pi.single_apply]
/-- 证明 V.totalDegree ≤ W.totalDegree。 -/ theorem totalDegreeBound_5 {σ F : Type} [Field F] {V W : MvPolynomial σ F} (hW : W ≠ 0) (h : V ∣ W) :
    V.totalDegree ≤ W.totalDegree := by
  obtain ⟨q, rfl⟩ := h
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hW) (right_ne_zero_of_mul hW)]
  omega
/-- 证明外层次数与各系数的规模界。 -/ theorem boundedDegree_7 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : NatDegreeBddDegreeCond g q)
    (hg : g ≤ g') : NatDegreeBddDegreeCond g' q :=
  ⟨h.1.trans hg, fun k => boundedDegree hg (h.2 k)⟩
/-- 证明 (1 : MvPolynomial σ ℤ) 满足规模界 g。 -/ theorem boundedDegreeMvPoly_2 {σ : Type} (g : ℕ) : BddDegA g (1 : MvPolynomial σ ℤ) := by
  simpa using boundedDegreeMvPoly_4 (σ := σ) (g := g) (m := 1) (by simpa using Nat.one_le_two_pow)
end Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra.CompEqZeroIffSumAlgEquivXInlTheory
end
end

/- P.M05967 -/
section
namespace Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra
open Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam
/-- 规定在放宽增长界后成立的估计。 -/ def ArithVariantsCond_15 : Prop := IntermediateFieldSubmodMatrixData NumFieldQuotOfSizeCond
/-- 规定在放宽增长界后成立的估计。 -/ def LangCond_8 : Prop := IntermediateFieldSubmodMatrixData Lang.NumFieldPolyCond
/-- 规定在放宽增长界后成立的估计。 -/ def ArithVariantsCond_6 : Prop := IntermediateFieldSubmodMatrixData MvPolyCardCond_10
/-- 规定在放宽增长界后成立的估计。 -/ def ArithVariantsCond_14 : Prop := IntermediateFieldSubmodMatrixData PolyMvPolyCond_3
end Arithmetic.Variants.TowerComparisons.UniformEffectiveAlgebra
end

end
