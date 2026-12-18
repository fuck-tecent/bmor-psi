import Conjectures.Goldbach.AlreadFieldsFixed.WittUnitsAndDerivatives

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 把理想延拓到代数闭包，并由辅助多项式的高度界构造有限覆盖。 -/

/- P.M51369 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.WittTaylorExpansion
  Arithmetic.V.SubIffFam.WittVectorCond
open Arithmetic.submoduleMatrix.Core (BinGauss)
open APF.ResGeo (PFC)
/-- 改写后证明属于smDep。 -/
private theorem derivationMemSubmodDep {p : ℕ} [Fact p.Prime] {γ : Type} {s n : ℕ} (hn : 0 < n)
    (c₀ : γ → PFC p)
    (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    derivationAux_2 (fun g => (C (c₀ g) : psIdl (PFC p) fun _ : Fin s => n)) (fun l => X ⟨(l, 0), hn⟩) f ∈
      smDep p _ (PFC p) 1 (f.totalDegree * ((p : ℝ) / p ^ n)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
  refine evalMemTotalDegree
    (fun e : ℕ => {Q | Q ∈ smDep p (fun _ : Fin s => n) (PFC p) 1 (e * ((p : ℝ) / p ^ n))})
    (fun a b hab Q hQ => depIffSupp.2 fun d hd => (depIffSupp.1 hQ d hd).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hq)) (fun m => ?_)
    (fun e Q Q' hQ hQ' =>
      Submodule.add_mem (smDep p (fun _ : Fin s => n) (PFC p) 1 (e * ((p : ℝ) / p ^ n))) hQ hQ')
    (fun e e' Q Q' hQ hQ' => ?_) _ (fun i => ?_) f
  · change (m : psIdl (PFC p) fun _ : Fin s => n) ∈ smDep p _ (PFC p) 1 (((0 : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
    rw [Nat.cast_zero, zero_mul, ← map_intCast (C : PFC p →+* psIdl (PFC p) fun _ : Fin s => n) m]
    exact depMembership_5 _ le_rfl
  · have h := mulDep hQ hQ'
    change Q * Q' ∈ smDep p _ (PFC p) 1 (((e + e' : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
    rwa [Nat.cast_add, add_mul]
  · cases i with
    | inl g => exact depMembership_5 _ (by positivity)
    | inr l =>
      change (X ⟨(l, 0), hn⟩ : psIdl (PFC p) fun _ : Fin s => n) ∈ smDep p _ (PFC p) 1
          (((1 : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
      have h := UniformlyEncardCond.depMembership_6 p (PFC p) n (η := Fin s) ⟨(l, 0), hn⟩
      simpa [natBd] using h
/-- 由整数约束推出幂的上界。 -/
private theorem powBoundAux_120 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) : (b + 1) ^ 5 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold arithmeticAux
  calc (b + 1) ^ 5 ≤ (a + b + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) ((by norm_num : 5 ≤ 10 ^ 2).trans
          (Nat.pow_le_pow_left (by omega) 2))
/-- 用归纳法证明幂的上界。 -/
private theorem bLePow {G : ℕ → ℕ} (hG : ∀ b, b ≤ G b) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hG _)
/-- 由整数约束推出乘积的上界。 -/
private theorem addBound_234 {a : ℕ} {G G' : ℕ → ℕ} (hS : MatIsSymmCases a G G') (g c₁ c₂ : ℕ)
    (h₁ : c₁ ≤ G (g + (2 * g + 1))) (h₂ : c₂ ≤ G (1 + g)) :
    (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ G' g := by
  have hf := powBoundAux_120 hS.1
  have hmono := hS.1.1
  have hidAux : ∀ b, b ≤ G b := by
    intro b
    have dep131 : (b + 1) ^ 1 ≤ (b + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos b) (by norm_num)
    have := hf b
    rw [pow_one] at dep131
    omega
  set X := G (g + (2 * g + 1)) with hX
  have hSmSF2 : g ≤ X := le_trans (by omega) (hidAux (g + (2 * g + 1)))
  have hZModEqLinearCombination : c₂ ≤ X := h₂.trans (hmono (by omega))
  have aevalEqEvalEval : (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ (X + 1) ^ 5 := by
    have e : (X + 1) ^ 3 = (X + (X + X * X)) * X + (X * X + 3 * X + 1) := by ring
    calc (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g))
        ≤ (X + 1) * ((X + 1) * ((X + (X + X * X)) * X)) := by gcongr
      _ ≤ (X + 1) * ((X + 1) * (X + 1) ^ 3) := by rw [e]; gcongr; exact Nat.le_add_right _ _
      _ = (X + 1) ^ 5 := by ring
  have h3 : g + (2 * g + 1) ≤ G g := by
    have memComplSingletonIff_5 : (g + 1) ^ 2 ≤ (g + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num)
    have : g + (2 * g + 1) ≤ (g + 1) ^ 2 := by
      have e : (g + 1) ^ 2 = g * g + 2 * g + 1 := by ring
      have := Nat.le_mul_self g
      omega
    exact this.trans (memComplSingletonIff_5.trans (hf g))
  calc (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ G X := aevalEqEvalEval.trans (hf X)
    _ ≤ G (G (G g)) := hmono (hmono h3)
    _ = G^[3] g := rfl
    _ ≤ G^[6] (G^[3] g) := bLePow hidAux 6 _
    _ = G^[9] g := (Function.iterate_add_apply G 6 3 g).symm
    _ ≤ G' g := hS.2 g
/-- 分情形证明WittVectorCond。 -/
theorem cardUnit : WittVectorCond := by
  intro a G G' hS hR γ Φ _ _ s 𝓜 I n g hV hn hna
  obtain ⟨hM, hAnalyticAtLeMax, hB⟩ := hV
  have hg1 : 1 ≤ g := by
    have := hB.1
    simp only [Fintype.card_unit] at this
    omega
  have hHTy_2 := hB.2.1
  have hBMemW := hB.2.2.1
  have hHTy := hB.2.2.2.1
  obtain ⟨c₁, hc₁, hR₁⟩ := hR g (2 * g + 1) n hna
  obtain ⟨c₂, hc₂, hR₂⟩ := hR 1 g n hna
  have hbound := addBound_234 hS g c₁ c₂ hc₁ hc₂
  refine ⟨(c₂ + (g + g * c₁)) * g, le_trans ?_ hbound, fun p _ c hc P hP => ?_⟩
  · exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos g)).trans
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos g)))
  classical
  obtain ⟨a₀, subringAux_504, b₀, e₀, hAnalyticAtUniv⟩ := hAnalyticAtLeMax
  by_cases hU : Nontrivial (AdjoinRootCarrier 𝓜 c)
  swap
  · refine ⟨0, fun _ => Submodule.zero_mem _, fun S _ _ T Θ v hptAux => ?_⟩
    rcases subsingleton_or_nontrivial S with hS' | hS'
    · exact Subsingleton.elim _ _
    obtain ⟨φ, -, -⟩ := hwEqZero 𝓜 c hptAux
    exact absurd φ.domain_nontrivial hU
  obtain ⟨wittVector_122, elimInr_9, hFrame4, hElimInr⟩ := wittVectorEqAdjoinRoot 𝓜 c hM hc
  set hEvalEq_19 := wittVector_32 𝓜 c with hTU
  set cUA := wittVector_31 𝓜 c with hcU
  set realA3 := AdjoinRoot.root (polynomialLocalization 𝓜 c) with hθ₀
  set D := derivationAux_2 cUA hEvalEq_19 𝓜.dl with den12
  have hD : IsUnit D := hElimInr.1
  have hD0 : IsUnit (D.coeff 0) := by
    simpa [WittVector.constantCoeff_apply] using hD.map
        (WittVector.constantCoeff (p := p) (R := AdjoinRootCarrier 𝓜 c))
  set u : AdjoinRootCarrier 𝓜 c := ↑hD0.unit⁻¹ with hudef
  have hCoeffEqMulValInv : D.coeff 0 * u = 1 := hD0.mul_val_inv
  set x : Option (Fin s) → WittVector p (AdjoinRootCarrier 𝓜 c) :=
      fun o => o.elim (WittVector.teichmuller p realA3) hEvalEq_19 with hx
  set y : Option (Option (Fin s)) → WittVector p (AdjoinRootCarrier 𝓜 c) :=
      fun o => o.elim (WittVector.teichmuller p u) x with hy
  obtain ⟨-, -, -, -, hint, hWittVector_18, hHmono_16, hsub⟩ := UniformlyEncardCond.monotoneWittVector p (PFC p) n _ (AdjoinRootCarrier 𝓜 c) y
  have hTy' : ∀ l, UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y 1 (hEvalEq_19 l) := fun l =>
    UniformlyEncardCond.oneMulDepMembership p (PFC p) n y (some (some l))
  have hSubfieldEq_18 : UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y 1 (WittVector.teichmuller p realA3) :=
    UniformlyEncardCond.oneMulDepMembership p (PFC p) n y (some none)
  have hSubfieldEq_14 : UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y 1 (WittVector.teichmuller p u) :=
    UniformlyEncardCond.oneMulDepMembership p (PFC p) n y none
  have hAevalEqAlgebraMap_6 : UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y ((1 : ℕ) : ℝ) (WittVector.teichmuller p realA3) := by
    rw [Nat.cast_one]; exact hSubfieldEq_18
  have huy : UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y ((1 : ℕ) : ℝ) (WittVector.teichmuller p u) := by
    rw [Nat.cast_one]; exact hSubfieldEq_14
  have hcyAux : ∀ i, UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y 1 (cUA i) := fun i => by
    have h := wittVectorAlgebraMap (n := n) y (c i) 1
    rw [Nat.cast_one] at h
    exact h
  have hEvalGtInl : ∀ l, UniformlyEncardCond.OfEquivEquivCond p (PFC p) n x 1 (hEvalEq_19 l) := fun l =>
    UniformlyEncardCond.oneMulDepMembership p (PFC p) n x (some l)
  have hcx : ∀ i, UniformlyEncardCond.OfEquivEquivCond p (PFC p) n x 1 (cUA i) := fun i => by
    have h := wittVectorAlgebraMap (n := n) x (c i) 1
    rw [Nat.cast_one] at h
    exact h
  have hSubfieldEq_6 : ∀ m : ℤ, UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y g (m : WittVector p (AdjoinRootCarrier 𝓜 c)) := fun m =>
    gcongrAux (c := 0) (by simpa using hint m) (Nat.zero_le g)
  set addCasesSym := 𝓜.W.map (derivationAux_2 cUA hEvalEq_19) with maximalIdealVal_2
  have hNatDegreeEq : addCasesSym.natDegree ≤ g := Polynomial.natDegree_map_le.trans hBMemW.1
  have hSubfieldEq_16 : ∀ k, UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y ((2 * g + 1 : ℕ) : ℝ) (addCasesSym.coeff k) := fun k => by
    rw [maximalIdealVal_2, Polynomial.coeff_map]
    exact gcongrAux (derivationAux_19 y cUA hEvalEq_19 hcyAux hTy' _ (hBMemW.2 k).1) (by omega)
  have hEvalEqPoly_2 : addCasesSym.eval wittVector_122 = 0 := by rw [maximalIdealVal_2, Polynomial.eval_map]; exact hElimInr.2.1
  have hsatAux : AevalCond_2 I cUA := mvPolyAeval_2 (WittVector.map (algebraMap (PFC p) (AdjoinRootCarrier 𝓜 c))) hc
  obtain ⟨-, -, hMatrixMembership⟩ := hAnalyticAtUniv (WittVector p (AdjoinRootCarrier 𝓜 c)) cUA hEvalEq_19 wittVector_122 elimInr_9 hsatAux hElimInr.1 hElimInr.2.1 hElimInr.2.2
  have hElimInrEq : (elimInr_9 e₀).coeff 0 * ((Polynomial.derivative addCasesSym).eval wittVector_122).coeff 0 = 1 := by
    rw [maximalIdealVal_2, Polynomial.derivative_map, Polynomial.eval_map, ← WittVector.mul_coeff_zero]
    change (elimInr_9 e₀ * evalDerivation cUA hEvalEq_19 wittVector_122 (Polynomial.derivative 𝓜.W)).coeff 0 = 1
    rw [hMatrixMembership, WittVector.one_coeff_zero]
  have hlev : ∀ a' : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ),
      (evalDerivation cUA hEvalEq_19 wittVector_122 a').coeff 0 = (evalDerivation cUA hEvalEq_19
          (WittVector.teichmuller p realA3) a').coeff 0 := by
    intro a'
    have e1 := elimEq WittVector.constantCoeff cUA hEvalEq_19 wittVector_122 a'
    have e2 := elimEq WittVector.constantCoeff cUA hEvalEq_19 (WittVector.teichmuller p realA3) a'
    simp only [WittVector.constantCoeff_apply] at e1 e2
    rw [e1, e2, hFrame4, WittVector.teichmuller_coeff_zero]
  have hElimInrEq_2 : (elimInr_9 e₀).coeff 0 =
      u * (evalDerivation cUA hEvalEq_19 (WittVector.teichmuller p realA3) (𝓜.el e₀)).coeff 0 := by
    rw [← hlev, ← hElimInr.2.2 e₀, WittVector.mul_coeff_zero, ← mul_assoc, mul_comm u, hCoeffEqMulValInv, one_mul]
  have hWittVectorEq_3 : UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y ((2 * g + 1 : ℕ) : ℝ)
      (WittVector.teichmuller p ((elimInr_9 e₀).coeff 0)) := by
    rw [hElimInrEq_2, map_mul]
    have hz := wittVectorTeichmuller_2 (castOnePowZero y cUA hEvalEq_19 hcyAux hTy' (𝓜.el e₀) (hHTy e₀) hAevalEqAlgebraMap_6)
    exact gcongrAux (hHmono_16 _ _ _ _ huy hz) (by omega)
  have hSubfieldEq_9 : UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y c₁ wittVector_122 :=
    hR₁ p (PFC p) _ (AdjoinRootCarrier 𝓜 c) y addCasesSym wittVector_122 ((elimInr_9 e₀).coeff 0) hNatDegreeEq hSubfieldEq_16 hEvalEqPoly_2 hElimInrEq
      (by rw [hFrame4]; exact gcongrAux hAevalEqAlgebraMap_6 (by omega)) hWittVectorEq_3
  set hMvPolySpecialises : WittVector p (AdjoinRootCarrier 𝓜 c) := ↑hD.unit⁻¹ with hHahnSeriesEq_2
  have hDD : D * hMvPolySpecialises = 1 := hD.mul_val_inv
  have hCoeffEq_29 : hMvPolySpecialises.coeff 0 = u := by
    apply hD0.mul_left_cancel
    rw [hCoeffEqMulValInv, ← WittVector.mul_coeff_zero, hDD, WittVector.one_coeff_zero]
  set q : Polynomial (WittVector p (AdjoinRootCarrier 𝓜 c)) := Polynomial.C D * Polynomial.X - 1 with hq
  have hPolyIntegral : q.natDegree ≤ 1 := by rw [hq]; compute_degree
  have hCoeffEqMvPoly : ∀ k, UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y g (q.coeff k) := by
    intro k
    have hDy : UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y g D := derivationAux_19 y cUA hEvalEq_19 hcyAux hTy' _ hHTy_2.1
    rw [hq, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_one, sub_eq_add_neg]
    have hA' : UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y g (if k = 1 then D else 0) := by
      split_ifs
      · exact hDy
      · simpa using hSubfieldEq_6 0
    have hB' : UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y g (if k = 0 then 1 else 0) := by
      split_ifs
      · simpa using hSubfieldEq_6 1
      · simpa using hSubfieldEq_6 0
    exact (hWittVector_18 g _ _ hA' (hWittVector_18 g _ _ hB' hB').2).1
  have hEvalEqMvPoly : q.eval hMvPolySpecialises = 0 := by simp [hq, hDD]
  have hPolyEq_21 : u * ((Polynomial.derivative q).eval hMvPolySpecialises).coeff 0 = 1 := by
    simp [hq, mul_comm u, hCoeffEqMulValInv]
  have hSubfieldEq_15 : UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y c₂ hMvPolySpecialises :=
    hR₂ p (PFC p) _ (AdjoinRootCarrier 𝓜 c) y q hMvPolySpecialises u hPolyIntegral hCoeffEqMvPoly hEvalEqMvPoly hPolyEq_21
      (by rw [hCoeffEq_29]; exact gcongrAux huy hg1) (gcongrAux huy hg1)
  have hvy : ∀ f, UniformlyEncardCond.OfEquivEquivCond p (PFC p) n y (c₂ + (g + g * c₁) : ℕ) (elimInr_9 f) := by
    intro f
    have e : elimInr_9 f = hMvPolySpecialises * evalDerivation cUA hEvalEq_19 wittVector_122 (𝓜.el f) := by
      rw [← hElimInr.2.2 f, ← mul_assoc, mul_comm hMvPolySpecialises, hDD, one_mul]
    rw [e]
    exact hHmono_16 _ _ _ _ hSubfieldEq_15 (castOnePowZero y cUA hEvalEq_19 hcyAux hTy' (𝓜.el f) (hHTy f) hSubfieldEq_9)
  have hAlgNumbersDivisibility : ev (PFC p) _ elimInr_9 P ∈ UniformlyEncardCond.submodAux_17 p (PFC p) n y (((c₂ + (g + g * c₁)) * g : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact hsub Φ elimInr_9 _ g hvy ⟨P, hP, rfl⟩
  have hDx : UniformlyEncardCond.OfEquivEquivCond p (PFC p) n x g (WittVector.teichmuller p (D.coeff 0)) :=
    wittVectorTeichmuller_2 (derivationAux_19 x cUA hEvalEq_19 hcx hEvalGtInl _ hHTy_2.1)
  have hclAux := UniformlyEncardCond.submodMemMap p (PFC p) n (Option (Fin s)) (AdjoinRootCarrier 𝓜 c) x (D.coeff 0) u g
    ((c₂ + (g + g * c₁)) * g) hn hCoeffEqMulValInv hDx _ hAlgNumbersDivisibility
  set ω : Fin 𝓜.W.natDegree → psIdl (PFC p) (fun _ : Fin s => n) := fun k =>
    derivationAux_2 (fun g => (C ((c g).coeff 0) : psIdl (PFC p) fun _ : Fin s => n))
      (fun l => (X ⟨(l, 0), hn⟩ : psIdl (PFC p) fun _ : Fin s => n)) (𝓜.W.coeff k) with hω
  have hSubmodDepEqBy_8 : ∀ k, ω k ∈ smDep p _ (PFC p) 1 (g * ((p : ℝ) / p ^ n)) := by
    intro k
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have hq' : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
    refine depIffSupp.2 fun d hd => (depIffSupp.1 (derivationMemSubmodDep hn _ _) d hd).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hBMemW.2 k).1) hq'
  have hSubfieldGtCoeff : ∀ k : ℕ, ev (PFC p) _ hEvalEq_19 (derivationAux_2
      (fun g => (C ((c g).coeff 0) : psIdl (PFC p) fun _ : Fin s => n))
      (fun l => (X ⟨(l, 0), hn⟩ : psIdl (PFC p) fun _ : Fin s => n)) (𝓜.W.coeff k)) =
        derivationAux_2 (adjoinRootAlgebraMap 𝓜 c ∘ coeffAux_3 c) (adjoinRootAlgebraMap 𝓜 c ∘ arithmeticAux_56 p s) (𝓜.W.coeff k) := by
    intro k
    rw [← AlgHom.coe_toRingHom, wittVectorEqDerivation]
    have e1 : ((ev (PFC p) (fun _ : Fin s => n) hEvalEq_19 : psIdl (PFC p) (fun _ : Fin s => n) →+* AdjoinRootCarrier 𝓜 c) ∘
        fun g => (C ((c g).coeff 0) : psIdl (PFC p) fun _ : Fin s => n)) = adjoinRootAlgebraMap 𝓜 c ∘ coeffAux_3 c := by
      funext i; simp [coeffAux_3, algebraMapEq_60]
    have e2 : ((ev (PFC p) (fun _ : Fin s => n) hEvalEq_19 : psIdl (PFC p) (fun _ : Fin s => n) →+* AdjoinRootCarrier 𝓜 c) ∘
        fun l => (X ⟨(l, 0), hn⟩ : psIdl (PFC p) fun _ : Fin s => n)) = adjoinRootAlgebraMap 𝓜 c ∘ arithmeticAux_56 p s := by
      funext l
      simp [ev, hEvalEq_19, wittVector_32, arithmeticAux_56]
      exact MvPolynomial.aeval_X _ _
    rw [e1, e2]
  have hθ : realA3 ^ 𝓜.W.natDegree = -∑ k : Fin 𝓜.W.natDegree, ev (PFC p) _ hEvalEq_19 (ω k) * realA3 ^ (k : ℕ) := by
    have h0 := evalDerivationEqZero 𝓜 c
    rw [evalDerivation, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, 𝓜.monic.1.coeff_natDegree,
      map_one, one_mul] at h0
    simp only [hω, hSubfieldGtCoeff]
    rw [← Finset.sum_range (fun k => derivationAux_2 (adjoinRootAlgebraMap 𝓜 c ∘ coeffAux_3 c) (adjoinRootAlgebraMap 𝓜 c ∘ arithmeticAux_56 p s)
      (𝓜.W.coeff k) * realA3 ^ k)]
    linear_combination h0
  obtain ⟨A, hA, hMvP6⟩ := zMemIsReduced ω hSubmodDepEqBy_8 hθ hclAux
  refine ⟨A, fun j => depIffSupp.2 fun d hd => (depIffSupp.1 (hA j) d hd).trans ?_,
      fun S _ _ T Θ v hptAux => ?_⟩
  · have h := hbound
    have h' : ((g : ℝ) + 1) * (((g + 1) * ((c₂ + (g + g * c₁)) * g) : ℕ) : ℝ) ≤ (G' g : ℝ) := by
      exact_mod_cast h
    exact h'
  rcases subsingleton_or_nontrivial S with hS' | hS'
  · exact Subsingleton.elim _ _
  have : CharP S p := charPAux (algebraMap (PFC p) S)
  obtain ⟨φ, hφ, hAevalEq_50⟩ := hwEqZero 𝓜 c hptAux
  set cS : γ → WittVector p S := fun g => WittVector.map (algebraMap (PFC p) S) (c g) with hcSImpl
  have hf : ∀ k, φ (algebraMap (PFC p) (AdjoinRootCarrier 𝓜 c) k) = algebraMap (PFC p) S k := fun k => by
    rw [← algebraMapEq_60, hφ, eval₂_C]
  have hP' : WittVector.map φ ∘ cUA = cS := by
    funext g; ext j; simp [cUA, wittVector_31, cS, WittVector.map_coeff, hf]
  have hC : WittVector.map φ ∘ hEvalEq_19 = T := by
    funext i; ext j; simp [hEvalEq_19, wittVector_32, WittVector.map_coeff, hφ]
  have hS2 := isPoint 𝓜 (WittVector.map φ) hElimInr
  rw [hP', hC] at hS2
  have hΘ : WittVector.map φ wittVector_122 = Θ := by
    refine bEqA (𝓜.W.map (derivationAux_2 cS T)) ?_ ?_ ?_ ?_
    · rw [Polynomial.eval_map]; exact hptAux.2.1
    · rw [Polynomial.eval_map]; exact hS2.2.1
    · rw [WittVector.map_coeff, hFrame4, hAevalEq_50]
    · rw [Polynomial.derivative_map, Polynomial.eval_map]
      have hLeTransEq_17 : AevalCond_2 I cS := mvPolyAeval_2 (WittVector.map (algebraMap (PFC p) S)) hc
      exact ((hM (WittVector p S) cS T Θ v hLeTransEq_17 hptAux.1 hptAux.2.1 hptAux.2.2).1).map
        WittVector.constantCoeff
  have hvAux : (fun f => WittVector.map φ (elimInr_9 f)) = v := by
    funext f
    apply hptAux.1.mul_left_cancel
    rw [hptAux.2.2 f]
    have := hS2.2.2 f
    rw [hΘ] at this
    exact this
  have hD' : φ (D.coeff 0) = (derivationAux_2 cS T 𝓜.dl).coeff 0 := by
    rw [← WittVector.map_coeff, den12, wittVectorEqDerivation, hP', hC]
  have key := congrArg φ hMvP6
  simp only [map_mul, map_pow, map_sum] at key
  rw [hD', hAevalEq_50, ← aevalEq_11 φ hf elimInr_9 P, hvAux] at key
  simp only [← aevalEq_11 φ hf hEvalEq_19, show (fun l => WittVector.map φ (hEvalEq_19 l)) = T from hC] at key
  exact key
end Arithmetic.V.SubIffFam
end
end
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP MvPolynomial Arithmetic.V.WittTaylorExpansion Arithmetic.V.SubIffFam.IsUnitIffExistsInvProdToListTheory
open Arithmetic.submoduleMatrix.Core (BinGauss rowAux)
open APF.ResGeo (PFC)
section IsUnitIffExistsInvProdToListTheory
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ Unit)
  (c : γ → WittVector p (PFC p)) (n : ℕ) (hn : 0 < n)
/-- 由irreduciblePoly推出Fact。 -/
private theorem irreduciblePoly_2 (i : Fin (polynomialMvPoly_26 (polynomialMvPoly_12 𝓜 c)).length) :
    Fact (Irreducible (polynomialAux_17 (PFC p) s n (polynomialMvPoly_12 𝓜 c) hn i)) :=
  ⟨irreduciblePoly (PFC p) s n (monicAux_6 𝓜 c) hn i⟩
/-- 由AdjoinRoot构造AdjoinRootPolyCarrier。 -/
private abbrev AdjoinRootPolyCarrier (i : Fin (polynomialMvPoly_26 (polynomialMvPoly_12 𝓜 c)).length) : Type :=
  AdjoinRoot (polynomialAux_17 (PFC p) s n (polynomialMvPoly_12 𝓜 c) hn i)
/-- 由Algebra.ofId构造subfieldAux_82。 -/
private def subfieldAux_82 (i : Fin (polynomialMvPoly_26 (polynomialMvPoly_12 𝓜 c)).length) :
    ArithCarrier_8 (PFC p) s n →ₐ[PFC p] AdjoinRootPolyCarrier 𝓜 c n hn i :=
  ((Algebra.ofId (FractionRingCarrier (PFC p) s n) (AdjoinRootPolyCarrier 𝓜 c n hn i)).restrictScalars (PFC p)).comp
    (IsScalarTower.toAlgHom (PFC p) (ArithCarrier_8 (PFC p) s n) (FractionRingCarrier (PFC p) s n))
/-- 按条件分段定义wittVectorSubfield_7。 -/
private def wittVectorSubfield_7 (i : Fin (polynomialMvPoly_26 (polynomialMvPoly_12 𝓜 c)).length) :
    Pt p (Fin s) (AdjoinRootPolyCarrier 𝓜 c n hn i) :=
  fun l => WittVector.mk p fun j => if h : j < n then subfieldAux_82 𝓜 c n hn i (X ⟨(l, j), h⟩) else 0
/-- 化简后证明ev恒等式。 -/
private theorem subfieldEq_15 (i : Fin (polynomialMvPoly_26 (polynomialMvPoly_12 𝓜 c)).length) :
    ev (PFC p) (fun _ : Fin s => n) (wittVectorSubfield_7 𝓜 c n hn i) = subfieldAux_82 𝓜 c n hn i :=
  MvPolynomial.algHom_ext fun w => by
    simp [ev, wittVectorSubfield_7, w.2]
    rfl
/-- 由hn推出Function.Injective。 -/
private theorem injectiveSubfield_2 (i : Fin (polynomialMvPoly_26 (polynomialMvPoly_12 𝓜 c)).length) :
    Function.Injective (subfieldAux_82 𝓜 c n hn i) := by
  have := irreduciblePoly_2 𝓜 c n hn i
  intro x y h
  apply IsFractionRing.injective (ArithCarrier_8 (PFC p) s n) (FractionRingCarrier (PFC p) s n)
  exact (algebraMap (FractionRingCarrier (PFC p) s n) (AdjoinRootPolyCarrier 𝓜 c n hn i)).injective h
/-- 化简后证明levelMapImpl恒等式。 -/
private theorem levelMapEqSubfield (i : Fin (polynomialMvPoly_26 (polynomialMvPoly_12 𝓜 c)).length) :
    levelMapImpl (wittVectorSubfield_7 𝓜 c n hn i) = (subfieldAux_82 𝓜 c n hn i).comp (depthAux_2 (PFC p) s n hn) :=
  MvPolynomial.algHom_ext fun l => by
    simp [levelMapImpl, wittVectorSubfield_7, hn, depthAux_2, IsUnitIffExistsInvProdToListTheory.elimInr_2]
/-- 用外延性验证求值为零。 -/
private theorem levelMapEqZero (i : Fin (polynomialMvPoly_26 (polynomialMvPoly_12 𝓜 c)).length) :
    ((polynomialMvPoly_32 (polynomialMvPoly_12 𝓜 c) i).map
      (levelMapImpl (wittVectorSubfield_7 𝓜 c n hn i) :
        MvPolynomial (Fin s) (PFC p) →+* AdjoinRootPolyCarrier 𝓜 c n hn i)).eval
        (AdjoinRoot.root _) = 0 := by
  have e : (levelMapImpl (wittVectorSubfield_7 𝓜 c n hn i) :
      MvPolynomial (Fin s) (PFC p) →+* AdjoinRootPolyCarrier 𝓜 c n hn i) =
      (AdjoinRoot.of _).comp (mvPolyAux_219 (PFC p) s n hn) := by
    rw [levelMapEqSubfield]
    exact RingHom.ext fun x => rfl
  rw [e, ← Polynomial.map_map, Polynomial.eval_map]
  exact AdjoinRoot.eval₂_root _
end IsUnitIffExistsInvProdToListTheory
/-- 分情形证明该结论。 -/
theorem algebraicClosureIdealMap : ModelIsAdmissibleCond := by
  intro γ Φ _ _ s 𝓜 I n g hV hn p _ c hc
  obtain ⟨hM, hC, hB⟩ := hV
  obtain ⟨a, a', _, _, hCe⟩ := hC
  by_cases hd : mvPolySubfield_2 𝓜 c = 0
  · refine ⟨0, fun _ => PFC p, fun _ => inferInstance, fun _ => inferInstance, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun Ω' _ _ T' carrierA v' h _ => ?_⟩
    exfalso
    have h0 : (derivationAux_2 (wittVector_42 c Ω') T' 𝓜.dl).coeff 0 = 0 := by
      rw [derivationEqEval]
      change levelMapImpl T' (mvPolySubfield_2 𝓜 c) = 0
      rw [hd, map_zero]
    have h1 := h.1.map WittVector.constantCoeff
    rw [WittVector.constantCoeff_apply] at h1
    exact not_isUnit_zero (h0 ▸ h1)
  set q := polynomialMvPoly_12 𝓜 c with circleMapAux_6
  have hq : q.Monic := monicAux_6 𝓜 c
  have inst : ∀ i, Fact (Irreducible (polynomialAux_17 (PFC p) s n q hn i)) := irreduciblePoly_2 𝓜 c n hn
  have hex : ∀ i, ∃ (Θ : WittVector p (AdjoinRootPolyCarrier 𝓜 c n hn i))
      (v : Pt p Φ (AdjoinRootPolyCarrier 𝓜 c n hn i)), Θ.coeff 0 = AdjoinRoot.root _ ∧
        IsPointWittVectorCond 𝓜 p c (wittVectorSubfield_7 𝓜 c n hn i) Θ v := fun i =>
    coeffEq_26 𝓜 hM hc _ _
      (by
        rw [levelMapEqSubfield, AlgHom.comp_apply]
        intro h0
        have h1 : depthAux_2 (PFC p) s n hn (mvPolySubfield_2 𝓜 c) = 0 :=
          injectiveSubfield_2 𝓜 c n hn i (by rw [h0, map_zero])
        exact hd (injectiveDepth (PFC p) s n hn (by rw [h1, map_zero])))
      (by
        rw [show (polynomialMvPoly_12 𝓜 c).map (levelMapImpl (wittVectorSubfield_7 𝓜 c n hn i) :
            MvPolynomial (Fin s) (PFC p) →+* AdjoinRootPolyCarrier 𝓜 c n hn i) =
              (polynomialMvPoly_32 q i * polynomialMvPoly_7 q i).map (levelMapImpl (wittVectorSubfield_7 𝓜 c n hn i) :
                MvPolynomial (Fin s) (PFC p) →+* AdjoinRootPolyCarrier 𝓜 c n hn i) by rw [mulEqQ hq i],
          Polynomial.map_mul, Polynomial.eval_mul, levelMapEqZero, zero_mul])
  choose Θ v hFrame4 hptAux using hex
  let G : Option (Fin s) → MvPolynomial Φ (PFC p) :=
    fun o => o.elim (X a - X a') fun l => X (𝓜.fr 𝓜.root l)
  have hG : ∀ o, (G o).totalDegree ≤ 1 := by
    intro o
    cases o with
    | none => exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
    | some l => simp [G, totalDegree_X]
  have hAevalCondEq_2 : ∀ i, AevalCond_2 I (wittVector_42 c (AdjoinRootPolyCarrier 𝓜 c n hn i)) := fun i =>
    mvPolyAeval_2 (WittVector.map (algebraMap (PFC p) (AdjoinRootPolyCarrier 𝓜 c n hn i))) hc
  have hvalAux : ∀ i j, aeval (fun f => (v j f).coeff 0)
      (bind₁ G ((optionEquivLeft (PFC p) (Fin s)).symm (polynomialMvPoly_7 q i))) =
        ((polynomialMvPoly_7 q i).map (levelMapImpl (wittVectorSubfield_7 𝓜 c n hn j) :
          MvPolynomial (Fin s) (PFC p) →+* _)).eval ((Θ j).coeff 0) := by
    intro i j
    obtain ⟨-, -, hfr, -, -⟩ := hM _ _ _ _ _ (hAevalCondEq_2 j) (hptAux j).1 (hptAux j).2.1 (hptAux j).2.2
    have arithmeticSubmodMatrix_87 := (hCe _ _ _ _ _ (hAevalCondEq_2 j) (hptAux j).1 (hptAux j).2.1 (hptAux j).2.2).1
    rw [aeval_bind₁]
    have hy : (fun o => aeval (fun f => (v j f).coeff 0) (G o)) =
        fun o => o.elim ((Θ j).coeff 0) fun l => (wittVectorSubfield_7 𝓜 c n hn j l).coeff 0 := by
      funext o
      cases o with
      | none =>
        have := congrArg WittVector.constantCoeff arithmeticSubmodMatrix_87
        rw [map_sub] at this
        simpa [G] using this
      | some l => simp [G, hfr l]
    rw [hy, aevalEq_87]
    rfl
  refine ⟨(polynomialMvPoly_26 q).length, AdjoinRootPolyCarrier 𝓜 c n hn, fun i => inferInstance,
    fun i => inferInstance, wittVectorSubfield_7 𝓜 c n hn, Θ, v,
    fun i => bind₁ G ((optionEquivLeft (PFC p) (Fin s)).symm (polynomialMvPoly_7 q i)),
    fun i => ⟨hptAux i, ?_, ?_, fun j => ?_⟩, ?_⟩
  · rw [subfieldEq_15]; exact injectiveSubfield_2 𝓜 c n hn i
  · refine (polynomialLeNatDegree G hG _).trans ?_
    have hsym := optionEquivLeftLeAdd q g (Polynomial.natDegree_map_le.trans hB.2.2.1.1)
      (fun k => by
        rw [circleMapAux_6, polynomialMvPoly_12, Polynomial.coeff_map]
        exact (mvPolyLeTotalDegree_2 _ _).trans (hB.2.2.1.2 k).1)
    have hne1 : (optionEquivLeft (PFC p) (Fin s)).symm (polynomialMvPoly_32 q i) ≠ 0 := fun h =>
      (monicAux_5 hq i).ne_zero
        ((optionEquivLeft (PFC p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    have hne2 : (optionEquivLeft (PFC p) (Fin s)).symm (polynomialMvPoly_7 q i) ≠ 0 := fun h =>
      (Polynomial.monic_prod_of_monic _ _ fun k _ => monicAux_5 hq k).ne_zero
        ((optionEquivLeft (PFC p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    rw [← mulEqQ hq i, map_mul, totalDegree_mul_of_isDomain hne1 hne2] at hsym
    omega
  · rw [hvalAux]
    by_cases hij : i = j
    · subst hij
      simp only [iff_true]
      intro h0
      have hu := ((hM _ _ _ _ _ (hAevalCondEq_2 i) (hptAux i).1 (hptAux i).2.1 (hptAux i).2.2).1).map
        WittVector.constantCoeff
      rw [WittVector.constantCoeff_apply, wittVectorEqLevelMap, ← Polynomial.derivative_map,
        ← Polynomial.derivative_map] at hu
      change IsUnit (Polynomial.eval _ (Polynomial.derivative (q.map _))) at hu
      rw [← mulEqQ hq i, Polynomial.map_mul, Polynomial.derivative_mul, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_mul, h0, hFrame4 i, levelMapEqZero] at hu
      simp at hu
    · simp only [hij, iff_false, not_not]
      rw [polynomialMvPoly_7, Polynomial.map_prod, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) ?_
      rw [hFrame4 j]
      exact levelMapEqZero 𝓜 c n hn j
  · intro Ω' _ _ T' carrierA v' h hinj
    have hAevalCondEq : AevalCond_2 I (wittVector_42 c Ω') :=
      mvPolyAeval_2 (WittVector.map (algebraMap (PFC p) Ω')) hc
    obtain ⟨matrixCarrier_5, v'', h'', hVH, hv''⟩ := pderivEqAeval 𝓜 hM hc hn h
    let μ : FractionRingCarrier (PFC p) s n →ₐ[PFC p] Ω' := IsFractionRing.liftAlgHom hinj
    have hμ : ∀ x, μ (algebraMap (ArithCarrier_8 (PFC p) s n) (FractionRingCarrier (PFC p) s n) x) =
        ev (PFC p) (fun _ : Fin s => n) T' x := fun x => by
      simp [μ]
    have hβ : (ev (PFC p) (fun _ : Fin s => n) T').comp (depthAux_2 (PFC p) s n hn) = levelMapImpl T' :=
      MvPolynomial.algHom_ext fun l => by
        rw [AlgHom.comp_apply, depthAux_2, rename_X, levelMapImpl, aeval_X, ev]
        exact aeval_X _ _
    have hPolyGtMap : (q.map (levelMapImpl T' : MvPolynomial (Fin s) (PFC p) →+* Ω')).eval (carrierA.coeff 0) =
        0 := by
      have := congrArg (fun x : WittVector p Ω' => x.coeff 0) h.2.1
      simp only [WittVector.zero_coeff] at this
      rw [← this]
      exact (wittVectorEqLevelMap c T' carrierA 𝓜.W).symm
    rw [← prodEqQ hq, Polynomial.map_prod, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at hPolyGtMap
    obtain ⟨i, -, hi⟩ := hPolyGtMap
    have hcomp : (μ : FractionRingCarrier (PFC p) s n →+* Ω').comp (mvPolyAux_219 (PFC p) s n hn) =
        (levelMapImpl T' : MvPolynomial (Fin s) (PFC p) →+* Ω') := by
      rw [← hβ]
      exact RingHom.ext fun x => hμ _
    have oneLeExpExp : Polynomial.eval₂ (μ : FractionRingCarrier (PFC p) s n →+* Ω') (carrierA.coeff 0)
        (polynomialAux_17 (PFC p) s n q hn i) = 0 := by
      rw [polynomialAux_17, Polynomial.eval₂_map, hcomp, ← Polynomial.eval_map]
      exact hi
    let χ := AdjoinRoot.liftAlgHom (polynomialAux_17 (PFC p) s n q hn i) μ (carrierA.coeff 0) oneLeExpExp
    have hSubfieldEq_17 : ∀ x, χ (subfieldAux_82 𝓜 c n hn i x) = ev (PFC p) (fun _ : Fin s => n) T' x := fun x => by
      rw [← hμ]
      exact AdjoinRoot.lift_of oneLeExpExp
    have hAdjoinRootEqCoeff : χ (AdjoinRoot.root _) = carrierA.coeff 0 := AdjoinRoot.lift_root oneLeExpExp
    refine ⟨i, χ, fun f j hj => ?_⟩
    have hP : WittVector.map (χ : AdjoinRootPolyCarrier 𝓜 c n hn i →+* Ω') ∘
        wittVector_42 c (AdjoinRootPolyCarrier 𝓜 c n hn i) = wittVector_42 c Ω' := by
      funext g'
      ext k
      simp [WittVector.map_coeff]
    have hT : WittVector.map (χ : AdjoinRootPolyCarrier 𝓜 c n hn i →+* Ω') ∘ wittVectorSubfield_7 𝓜 c n hn i =
        wittVectorCoeff_2 n T' := by
      funext l
      ext k
      simp only [Function.comp_apply, WittVector.map_coeff, wittVectorSubfield_7, wittVectorCoeff_2]
      by_cases hk : k < n
      · simp only [hk, dite_true, ite_true, WittVector.coeff_mk]
        rw [RingHom.coe_coe, hSubfieldEq_17, ev]
        exact aeval_X _ _
      · simp [hk]
    have hpushImpl := isPoint 𝓜 (WittVector.map (χ : AdjoinRootPolyCarrier 𝓜 c n hn i →+* Ω')) (hptAux i)
    rw [hP, hT] at hpushImpl
    have : CharP Ω' p := charP_of_injective_ringHom (algebraMap (PFC p) Ω').injective p
    have hWittVectorEq_11 : WittVector.map (χ : AdjoinRootPolyCarrier 𝓜 c n hn i →+* Ω') (Θ i) = matrixCarrier_5 := by
      refine bEqA (𝓜.W.map (derivationAux_2 (wittVector_42 c Ω') (wittVectorCoeff_2 n T'))) ?_ ?_ ?_ ?_
      · rw [Polynomial.eval_map]; exact h''.2.1
      · rw [Polynomial.eval_map]; exact hpushImpl.2.1
      · rw [WittVector.map_coeff, hFrame4 i, hVH]
        exact hAdjoinRootEqCoeff.symm
      · rw [Polynomial.derivative_map, Polynomial.eval_map]
        exact ((hM _ _ _ _ _ hAevalCondEq h''.1 h''.2.1 h''.2.2).1).map WittVector.constantCoeff
    have hveq : WittVector.map (χ : AdjoinRootPolyCarrier 𝓜 c n hn i →+* Ω') (v i f) = v'' f := by
      apply h''.1.mul_left_cancel
      rw [h''.2.2 f, ← hWittVectorEq_11]
      exact hpushImpl.2.2 f
    rw [← hv'' f j hj, ← hveq, WittVector.map_coeff]
    rfl
end Arithmetic.V.SubIffFam
end
end
end

/- P.M77613 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP MvPolynomial
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
open APF.ResGeo (PFC)
section General
variable {γ ι S S' : Type} [CommRing S] [CommRing S']
/-- 化简后证明φ.comp恒等式。 -/
private theorem derivationEq_2 (φ : S →+* S') (c : γ → S) (x : ι → S) :
    φ.comp (derivationAux_2 c x) = derivationAux_2 (φ ∘ c) (φ ∘ x) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [derivationAux_2]
  · intro i; cases i <;> simp [derivationAux_2]
/-- 改写后证明derivationAux_2恒等式。 -/
private theorem wittVectorEqDerivation (φ : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (derivationAux_2 c x f) = derivationAux_2 (φ ∘ c) (φ ∘ x) f := by
  rw [← derivationEq_2]; rfl
/-- 化简后证明evalDerivation恒等式。 -/
private theorem elimEq (φ : S →+* S') (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (evalDerivation c x Θ a) = evalDerivation (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  simp only [evalDerivation, Polynomial.hom_eval₂, derivationEq_2]
/-- 改写后证明AevalCond_2。 -/
private theorem mvPolyAeval_2 {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (φ : S →+* S')
    (h : AevalCond_2 I c) : AevalCond_2 I (φ ∘ c) := by
  intro g hg
  have e : aeval (φ ∘ c) g = φ.toIntAlgHom (aeval c g) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  rw [e, h g hg, map_zero]
/-- 改写后证明IsPointAux。 -/
private theorem isPoint {Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) (φ : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : WittTaylorExpansion.IsPointAux 𝓜 c T Θ v) :
    WittTaylorExpansion.IsPointAux 𝓜 (φ ∘ c) (φ ∘ T) (φ Θ) (φ ∘ v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← wittVectorEqDerivation]; exact h1.map φ, by rw [← elimEq, h2, map_zero], fun f => ?_⟩
  simp only [Function.comp_apply]
  rw [← wittVectorEqDerivation, ← elimEq, ← map_mul, h3 f]
end General
section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
/-- 用归纳法证明幂恒等式。 -/
private theorem wittVectorEq_11 (j : ℕ) (z u : WittVector p R) :
    WittVector.verschiebung^[j] z * u =
      WittVector.verschiebung^[j] (z * WittVector.frobenius^[j] u) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, ← WittVector.verschiebung_mul_frobenius,
      ← Function.iterate_succ_apply' WittVector.frobenius]
    exact (Function.iterate_succ_apply _ _ _).symm
/-- 用归纳法证明系数恒等式。 -/
private theorem wittVectorEqCoeff_6 [CharP R p] (u : WittVector p R) (j : ℕ) :
    (WittVector.frobenius^[j] u).coeff 0 = u.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]
/-- 用归纳法证明两项为零。 -/
private theorem eEqZero [CharP R p] {e u : WittVector p R} (he : e * u = 0)
    (hu : IsUnit (u.coeff 0)) : e = 0 := by
  have key : ∀ j, ∀ i < j, e.coeff i = 0 := by
    intro j
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih i hi
      · have h1 : (e * u).coeff i = e.coeff i * u.coeff 0 ^ p ^ i := by
          rw [WittVector.eq_iterate_verschiebung ih, wittVectorEq_11]
          have h2 :=
            WittVector.iterate_verschiebung_coeff (e.shift i * WittVector.frobenius^[i] u) i 0
          rw [zero_add] at h2
          rw [h2, WittVector.mul_coeff_zero, wittVectorEqCoeff_6, WittVector.shift_coeff,
            (add_zero), ← WittVector.eq_iterate_verschiebung ih]
        rw [he, WittVector.zero_coeff] at h1
        exact ((hu.pow _).mul_left_eq_zero).mp h1.symm
  ext i
  rw [WittVector.zero_coeff]
  exact key (i + 1) i (Nat.lt_succ_self i)
/-- 改写后证明两项恒等式。 -/
private theorem bEqA [CharP R p] (g : Polynomial (WittVector p R)) {a b : WittVector p R}
    (ha : g.eval a = 0) (hb : g.eval b = 0) (h0 : a.coeff 0 = b.coeff 0)
    (hu : IsUnit (((Polynomial.derivative g).eval a).coeff 0)) : b = a := by
  obtain ⟨r, hr⟩ := Polynomial.binomExpansion g a (b - a)
  rw [add_sub_cancel, hb, ha] at hr
  have hz : (b - a).coeff 0 = 0 := by
    have := map_sub (WittVector.constantCoeff (p := p) (R := R)) b a
    simp only [WittVector.constantCoeff_apply] at this
    rw [this, h0, sub_self]
  have hm : (b - a) * ((Polynomial.derivative g).eval a + r * (b - a)) = 0 := by
    linear_combination -hr
  refine sub_eq_zero.mp (eEqZero hm ?_)
  rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, hz, mul_zero, add_zero]
  exact hu
/-- 由定义得IsUnit。 -/
private theorem isUnitAux_8 [CharP R p] {x : WittVector p R}
    (h : IsUnit (x.coeff 0)) : IsUnit x :=
  ⟨WittVector.mkUnit (a := h.unit) (A := x) rfl, rfl⟩
/-- 由f.injective推出CharP。 -/
private theorem charPAux {A : Type} [CommRing A] [Nontrivial A] (f : PFC p →+* A) :
    CharP A p :=
  charP_of_injective_ringHom f.injective p
end Witt
section UniformEffectiveAlgebra
variable {C : Type} [CommRing C] (g : Polynomial C)
/-- 由AdjoinRoot.lift构造adjoinRootAlgebraMap_2。 -/
private def adjoinRootAlgebraMap_2 : AdjoinRoot g →+* AdjoinRoot (g.map (algebraMap C (FractionRing C))) :=
  AdjoinRoot.lift ((AdjoinRoot.of _).comp (algebraMap C (FractionRing C))) (AdjoinRoot.root _) (by
    rw [← Polynomial.eval₂_map, AdjoinRoot.eval₂_root])
/-- 由lift_of推出AdjoinRoot.of恒等式。 -/
private theorem adjoinRootEq_2 (a : C) :
    adjoinRootAlgebraMap_2 g (AdjoinRoot.of g a) = AdjoinRoot.of _ (algebraMap C (FractionRing C) a) :=
  AdjoinRoot.lift_of _
/-- 改写后证明Function.Injective。 -/
private theorem injectiveAux_89 (hg : g.Monic) : Function.Injective (adjoinRootAlgebraMap_2 g) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨a, rfl⟩ := AdjoinRoot.mk_surjective z
  have e : adjoinRootAlgebraMap_2 g (AdjoinRoot.mk g a) =
      AdjoinRoot.mk _ (a.map (algebraMap C (FractionRing C))) := by
    rw [adjoinRootAlgebraMap_2, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map, ← AdjoinRoot.aeval_eq,
      Polynomial.aeval_def, AdjoinRoot.algebraMap_eq]
  rw [e, AdjoinRoot.mk_eq_zero] at hz
  have hm : (Polynomial.modByMonic a g).map (algebraMap C (FractionRing C)) = 0 := by
    rw [Polynomial.map_modByMonic (algebraMap C (FractionRing C)) hg]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd (hg.map _)).mpr hz
  have hm' : Polynomial.modByMonic a g = 0 :=
    Polynomial.map_injective _ (IsFractionRing.injective C (FractionRing C))
      (by rw [hm, Polynomial.map_zero])
  exact AdjoinRoot.mk_eq_zero.mpr ((Polynomial.modByMonic_eq_zero_iff_dvd hg).mp hm')
/-- 改写后证明IsReduced。 -/
private theorem isReducedAdjoinRoot {K : Type} [Field K] {h : Polynomial K} (hs : h.Separable) :
    IsReduced (AdjoinRoot h) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨m, hm⟩ := hx
  obtain ⟨b, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [← map_pow, AdjoinRoot.mk_eq_zero] at hm
  rw [AdjoinRoot.mk_eq_zero]
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [pow_zero] at hm
    exact hm.trans (one_dvd b)
  · exact (hs.squarefree.dvd_pow_iff_dvd hm0.ne').mp hm
end UniformEffectiveAlgebra
section Universal
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} (η : Type) [Fintype η] {s : ℕ}
  (𝓜 : BinGauss γ s Φ B) (c : γ → WittVector p (PFC p))
/-- 由MvPolynomial构造MvPolySubfieldCarrier。 -/
private abbrev MvPolySubfieldCarrier (p s : ℕ) [Fact p.Prime] (η : Type) : Type :=
  MvPolynomial ((Fin s ⊕ η) × ℕ) (PFC p)
/-- 逐点定义coeffAux_3。 -/
private def coeffAux_3 : γ → MvPolySubfieldCarrier p s η := fun g => C ((c g).coeff 0)
/-- 逐点定义arithmeticAux_56。 -/
private def arithmeticAux_56 (p s : ℕ) [Fact p.Prime] : Fin s → MvPolySubfieldCarrier p s η :=
  fun i => X (Sum.inl i, 0)
/-- 以乘积定义mvPolySubfield_2。 -/
private def mvPolySubfield_2 : MvPolySubfieldCarrier p s η :=
  derivationAux_2 (coeffAux_3 η (s := s) c) (arithmeticAux_56 η p s) 𝓜.dl * ∏ j : η, X (Sum.inr j, 0)
/-- 由Localization.Away构造该量。 -/
private abbrev LocalizationAwayCarrier_2 : Type := Localization.Away (mvPolySubfield_2 η 𝓜 c)
/-- 由W.map构造polynomialLocalization。 -/
private def polynomialLocalization : Polynomial (LocalizationAwayCarrier_2 η 𝓜 c) :=
  𝓜.W.map ((algebraMap (MvPolySubfieldCarrier p s η) (LocalizationAwayCarrier_2 η 𝓜 c)).comp
    (derivationAux_2 (coeffAux_3 η c) (arithmeticAux_56 η p s)))
/-- 由AdjoinRoot构造AdjoinRootCarrier。 -/
private abbrev AdjoinRootCarrier : Type := AdjoinRoot (polynomialLocalization η 𝓜 c)
/-- 由AdjoinRoot.of构造adjoinRootAlgebraMap。 -/
private def adjoinRootAlgebraMap : MvPolySubfieldCarrier p s η →+* AdjoinRootCarrier η 𝓜 c :=
  (AdjoinRoot.of (polynomialLocalization η 𝓜 c)).comp (algebraMap (MvPolySubfieldCarrier p s η) (LocalizationAwayCarrier_2 η 𝓜 c))
/-- 逐点定义wittVector_31。 -/
private def wittVector_31 : γ → WittVector p (AdjoinRootCarrier η 𝓜 c) :=
  fun g => WittVector.map ((adjoinRootAlgebraMap η 𝓜 c).comp C) (c g)
/-- 逐点定义wittVector_32。 -/
private def wittVector_32 : Fin s → WittVector p (AdjoinRootCarrier η 𝓜 c) :=
  fun i => WittVector.mk p fun j => adjoinRootAlgebraMap η 𝓜 c (X (Sum.inl i, j))
/-- 改写后证明eval₂恒等式。 -/
private theorem evalEqEvalDerivation {S : Type} [CommRing S] (μ : LocalizationAwayCarrier_2 η 𝓜 c →+* S) (x : S) :
    (polynomialLocalization η 𝓜 c).eval₂ μ x =
      evalDerivation ((μ.comp (algebraMap (MvPolySubfieldCarrier p s η) (LocalizationAwayCarrier_2 η 𝓜 c))) ∘ coeffAux_3 η c)
        ((μ.comp (algebraMap (MvPolySubfieldCarrier p s η) (LocalizationAwayCarrier_2 η 𝓜 c))) ∘ arithmeticAux_56 η p s) x 𝓜.W := by
  unfold polynomialLocalization evalDerivation
  rw [Polynomial.eval₂_map, ← RingHom.comp_assoc, derivationEq_2]
/-- 改写后证明系数为零。 -/
private theorem evalDerivationEqZero :
    evalDerivation (adjoinRootAlgebraMap η 𝓜 c ∘ coeffAux_3 η c) (adjoinRootAlgebraMap η 𝓜 c ∘ arithmeticAux_56 η p s)
      (AdjoinRoot.root (polynomialLocalization η 𝓜 c)) 𝓜.W = 0 := by
  have := evalEqEvalDerivation η 𝓜 c (AdjoinRoot.of (polynomialLocalization η 𝓜 c))
    (AdjoinRoot.root (polynomialLocalization η 𝓜 c))
  rw [AdjoinRoot.eval₂_root] at this
  exact this.symm
/-- 由map推出IsUnit。 -/
private theorem isUnitAux_12 : IsUnit (adjoinRootAlgebraMap η 𝓜 c (mvPolySubfield_2 η 𝓜 c)) :=
  (IsLocalization.Away.algebraMap_isUnit (mvPolySubfield_2 η 𝓜 c)).map (AdjoinRoot.of _)
/-- 改写后证明IsUnit。 -/
private theorem isUnitDerivation :
    IsUnit (adjoinRootAlgebraMap η 𝓜 c (derivationAux_2 (coeffAux_3 η (s := s) c) (arithmeticAux_56 η p s) 𝓜.dl)) := by
  have h : IsUnit (adjoinRootAlgebraMap η 𝓜 c (derivationAux_2 (coeffAux_3 η (s := s) c) (arithmeticAux_56 η p s) 𝓜.dl *
      ∏ j : η, X (Sum.inr j, 0))) := isUnitAux_12 η 𝓜 c
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_left h
/-- 改写后证明IsUnit。 -/
private theorem isUnitInr (j : η) : IsUnit (adjoinRootAlgebraMap η 𝓜 c (X (Sum.inr j, 0))) := by
  have h : IsUnit (adjoinRootAlgebraMap η 𝓜 c (derivationAux_2 (coeffAux_3 η (s := s) c) (arithmeticAux_56 η p s) 𝓜.dl *
      ∏ j : η, X (Sum.inr j, 0))) := isUnitAux_12 η 𝓜 c
  rw [map_mul, map_prod] at h
  exact IsUnit.prod_univ_iff.mp (isUnit_of_mul_isUnit_right h) j
/-- 由mvPolyAeval_2推出AevalCond_2。 -/
private theorem aevalCondCoeff {I : Ideal (MvPolynomial γ ℤ)} (hc : AevalCond_2 I c) :
    AevalCond_2 I (adjoinRootAlgebraMap η 𝓜 c ∘ coeffAux_3 η (s := s) c) :=
  mvPolyAeval_2 ((adjoinRootAlgebraMap η 𝓜 c).comp (C.comp WittVector.constantCoeff)) hc
/-- 改写后证明IsUnit。 -/
private theorem isUnitEvalDerivation {I : Ideal (MvPolynomial γ ℤ)} (hM : AevalCondIsUnitCond 𝓜 I)
    (hc : AevalCond_2 I c) :
    IsUnit (evalDerivation (adjoinRootAlgebraMap η 𝓜 c ∘ coeffAux_3 η c) (adjoinRootAlgebraMap η 𝓜 c ∘ arithmeticAux_56 η p s)
      (AdjoinRoot.root (polynomialLocalization η 𝓜 c)) (Polynomial.derivative 𝓜.W)) := by
  have hd :
      IsUnit (derivationAux_2 (adjoinRootAlgebraMap η 𝓜 c ∘ coeffAux_3 η c) (adjoinRootAlgebraMap η 𝓜 c ∘ arithmeticAux_56 η p s) 𝓜.dl) := by
    rw [← wittVectorEqDerivation]; exact isUnitDerivation η 𝓜 c
  exact (hM _ _ _ _ (fun f => ↑hd.unit⁻¹ * evalDerivation (adjoinRootAlgebraMap η 𝓜 c ∘ coeffAux_3 η c)
    (adjoinRootAlgebraMap η 𝓜 c ∘ arithmeticAux_56 η p s) (AdjoinRoot.root _) (𝓜.el f)) (aevalCondCoeff η 𝓜 c hc) hd
    (evalDerivationEqZero η 𝓜 c) (fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])).1
/-- 改写后证明Separable。 -/
private theorem separableAux_5 {I : Ideal (MvPolynomial γ ℤ)} (hM : AevalCondIsUnitCond 𝓜 I)
    (hc : AevalCond_2 I c) : (polynomialLocalization η 𝓜 c).Separable := by
  have h := isUnitEvalDerivation η 𝓜 c hM hc
  have e : evalDerivation (adjoinRootAlgebraMap η 𝓜 c ∘ coeffAux_3 η c) (adjoinRootAlgebraMap η 𝓜 c ∘ arithmeticAux_56 η p s)
      (AdjoinRoot.root (polynomialLocalization η 𝓜 c)) (Polynomial.derivative 𝓜.W) =
        AdjoinRoot.mk _ (Polynomial.derivative (polynomialLocalization η 𝓜 c)) := by
    have hd : Polynomial.derivative (polynomialLocalization η 𝓜 c) = (Polynomial.derivative 𝓜.W).map
        ((algebraMap (MvPolySubfieldCarrier p s η) (LocalizationAwayCarrier_2 η 𝓜 c)).comp
          (derivationAux_2 (coeffAux_3 η c) (arithmeticAux_56 η p s))) :=
      Polynomial.derivative_map _ _
    rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, AdjoinRoot.algebraMap_eq, hd,
      Polynomial.eval₂_map, ← RingHom.comp_assoc, derivationEq_2]
    rfl
  rw [e] at h
  obtain ⟨u, hu⟩ := h
  obtain ⟨b, hb⟩ := AdjoinRoot.mk_surjective (↑u⁻¹ : AdjoinRoot (polynomialLocalization η 𝓜 c))
  have h1 : AdjoinRoot.mk (polynomialLocalization η 𝓜 c) (Polynomial.derivative (polynomialLocalization η 𝓜 c) * b) =
      AdjoinRoot.mk _ 1 := by
    rw [map_mul, hb, ← hu, Units.mul_inv, map_one]
  obtain ⟨q, hq⟩ := AdjoinRoot.mk_eq_mk.mp h1
  exact ⟨-q, b, by linear_combination hq⟩
/-- 逐点验证constantCoeff恒等式。 -/
private theorem wittVectorEqCoeff_10 :
    WittVector.constantCoeff ∘ wittVector_31 η 𝓜 c = adjoinRootAlgebraMap η 𝓜 c ∘ coeffAux_3 η c := by
  funext g; simp [wittVector_31, coeffAux_3, WittVector.map_coeff]
/-- 逐点验证constantCoeff恒等式。 -/
private theorem wittVectorEq_21 :
    WittVector.constantCoeff ∘ wittVector_32 η 𝓜 c = adjoinRootAlgebraMap η 𝓜 c ∘ arithmeticAux_56 η p s := by
  funext i; simp [wittVector_32, arithmeticAux_56]
/-- 由整数约束推出所需的Θ存在。 -/
private theorem wittVectorEqAdjoinRoot {I : Ideal (MvPolynomial γ ℤ)} (hM : AevalCondIsUnitCond 𝓜 I)
    (hc : AevalCond_2 I c) [Nontrivial (AdjoinRootCarrier η 𝓜 c)] :
    ∃ (Θ : WittVector p (AdjoinRootCarrier η 𝓜 c)) (v : Φ → WittVector p (AdjoinRootCarrier η 𝓜 c)),
      Θ.coeff 0 = AdjoinRoot.root (polynomialLocalization η 𝓜 c) ∧
      WittTaylorExpansion.IsPointAux 𝓜 (wittVector_31 η 𝓜 c) (wittVector_32 η 𝓜 c) Θ v := by
  have : CharP (AdjoinRootCarrier η 𝓜 c) p := charPAux ((adjoinRootAlgebraMap η 𝓜 c).comp C)
  have oneLeExpExp : ∀ (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (θ : WittVector p (AdjoinRootCarrier η 𝓜 c)),
      (evalDerivation (wittVector_31 η 𝓜 c) (wittVector_32 η 𝓜 c) θ a).coeff 0 =
        evalDerivation (adjoinRootAlgebraMap η 𝓜 c ∘ coeffAux_3 η c) (adjoinRootAlgebraMap η 𝓜 c ∘ arithmeticAux_56 η p s) (θ.coeff 0) a := by
    intro a θ
    have := elimEq WittVector.constantCoeff (wittVector_31 η 𝓜 c) (wittVector_32 η 𝓜 c) θ a
    rw [wittVectorEqCoeff_10, wittVectorEq_21] at this
    exact this
  have hat : ∀ f : MvPolynomial (γ ⊕ Fin s) ℤ,
      (derivationAux_2 (wittVector_31 η 𝓜 c) (wittVector_32 η 𝓜 c) f).coeff 0 =
        derivationAux_2 (adjoinRootAlgebraMap η 𝓜 c ∘ coeffAux_3 η c) (adjoinRootAlgebraMap η 𝓜 c ∘ arithmeticAux_56 η p s) f := by
    intro f
    have := wittVectorEqDerivation WittVector.constantCoeff (wittVector_31 η 𝓜 c) (wittVector_32 η 𝓜 c) f
    rw [wittVectorEqCoeff_10, wittVectorEq_21] at this
    exact this
  obtain ⟨Θ, hΘ, hFrame4⟩ := WittTaylorExpansion.PolyMonicCond_2.natDegreeAux p (AdjoinRootCarrier η 𝓜 c) 1
    (𝓜.W.map (derivationAux_2 (wittVector_31 η 𝓜 c) (wittVector_32 η 𝓜 c)))
    (WittVector.teichmuller p (AdjoinRoot.root (polynomialLocalization η 𝓜 c))) one_pos
    (by
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      have h := oneLeExpExp 𝓜.W (WittVector.teichmuller p (AdjoinRoot.root (polynomialLocalization η 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero, evalDerivationEqZero] at h
      exact h)
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      have h := oneLeExpExp (Polynomial.derivative 𝓜.W)
        (WittVector.teichmuller p (AdjoinRoot.root (polynomialLocalization η 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero] at h
      exact (congrArg IsUnit h).mpr (isUnitEvalDerivation η 𝓜 c hM hc))
  have hdl : IsUnit (derivationAux_2 (wittVector_31 η 𝓜 c) (wittVector_32 η 𝓜 c) 𝓜.dl) := by
    apply isUnitAux_8
    rw [hat, ← wittVectorEqDerivation]
    exact isUnitDerivation η 𝓜 c
  refine ⟨Θ, fun f => ↑hdl.unit⁻¹ * evalDerivation (wittVector_31 η 𝓜 c) (wittVector_32 η 𝓜 c) Θ (𝓜.el f),
    (hFrame4 0 one_pos).trans (WittVector.teichmuller_coeff_zero _ _), hdl, ?_, fun f => ?_⟩
  · rw [Polynomial.eval_map] at hΘ; exact hΘ
  · rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
/-- 改写后证明所需的u存在。 -/
private theorem wittVectorEqInr [Nontrivial (AdjoinRootCarrier η 𝓜 c)] :
    ∃ u : η → (WittVector p (AdjoinRootCarrier η 𝓜 c))ˣ,
      ∀ j k, (u j : WittVector p (AdjoinRootCarrier η 𝓜 c)).coeff k = adjoinRootAlgebraMap η 𝓜 c (X (Sum.inr j, k)) := by
  have : CharP (AdjoinRootCarrier η 𝓜 c) p := charPAux ((adjoinRootAlgebraMap η 𝓜 c).comp C)
  refine ⟨fun j => (isUnitAux_8
    (x := WittVector.mk p fun k => adjoinRootAlgebraMap η 𝓜 c (X (Sum.inr j, k)))
    (by rw [WittVector.coeff_mk]; exact isUnitInr η 𝓜 c j)).unit, fun j k => ?_⟩
  rw [IsUnit.unit_spec, WittVector.coeff_mk]
end Universal
section Point
variable {p : ℕ} [Fact p.Prime] {Φ η : Type}
/-- 改写后证明ev恒等式。 -/
private theorem depEqEval {ι S S' : Type} [CommRing S] [CommRing S'] [Algebra (PFC p) S'] {dep : ι → ℕ}
    (f : PFC p →+* S) (φ : S →+* S') (hf : algebraMap (PFC p) S' = φ.comp f) (z : Pt p ι S)
    (Q : psIdl (PFC p) dep) :
    ev (PFC p) dep (fun l => WittVector.map φ (z l)) Q =
      φ (eval₂ f (fun w => (z w.1.1).coeff w.1.2) Q) := by
  rw [MvPolynomial.eval₂_comp_left, ← hf]
  simp [ev, MvPolynomial.aeval_def, WittVector.map_coeff, Function.comp_def]
/-- 逐点验证WittVector.map恒等式。 -/
private theorem wittVectorEqElim {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A')
    (v : Pt p Φ A) (u : η → (WittVector p A)ˣ) :
    (fun l => WittVector.map φ (Sum.elim v (Sum.elim (fun j => (u j : WittVector p A))
      fun j => ((u j)⁻¹ : (WittVector p A)ˣ)) l)) =
    Sum.elim (fun f => WittVector.map φ (v f))
      (Sum.elim (fun j => (Units.map (WittVector.map φ).toMonoidHom (u j) : WittVector p A'))
        fun j => ((Units.map (WittVector.map φ).toMonoidHom (u j))⁻¹ : (WittVector p A')ˣ)) := by
  funext l
  rcases l with f | j | j <;> simp
end Point
section FilterH
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} (η : Type) [Fintype η] {s : ℕ}
  (𝓜 : BinGauss γ s Φ Unit) (c : γ → WittVector p (PFC p))
/-- 用反证法证明所需的F存在。 -/
private theorem injectiveNeZero_4 {I : Ideal (MvPolynomial γ ℤ)} (hM : AevalCondIsUnitCond 𝓜 I)
    (hc : AevalCond_2 I c) {z : AdjoinRootCarrier η 𝓜 c} (hz : z ≠ 0) :
    ∃ (F : Type) (_ : Field F) (ψ : AdjoinRootCarrier η 𝓜 c →+* F),
      Function.Injective (ψ.comp (adjoinRootAlgebraMap η 𝓜 c)) ∧ ψ z ≠ 0 := by
  have hd : mvPolySubfield_2 η 𝓜 c ≠ 0 := by
    intro h
    have hsub : Subsingleton (LocalizationAwayCarrier_2 η 𝓜 c) :=
      IsLocalization.subsingleton (M := Submonoid.powers (mvPolySubfield_2 η 𝓜 c)) ⟨1, by simp [h]⟩
    apply hz
    have h10Aux : (1 : AdjoinRootCarrier η 𝓜 c) = 0 := by
      rw [← map_one (AdjoinRoot.of (polynomialLocalization η 𝓜 c)),
        ← map_zero (AdjoinRoot.of (polynomialLocalization η 𝓜 c)), Subsingleton.elim (1 : LocalizationAwayCarrier_2 η 𝓜 c) 0]
    rw [← mul_one z, h10Aux, mul_zero]
  have : IsDomain (LocalizationAwayCarrier_2 η 𝓜 c) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  have hρ := injectiveAux_89 (polynomialLocalization η 𝓜 c) (𝓜.monic.1.map _)
  have hred := isReducedAdjoinRoot
    (h := (polynomialLocalization η 𝓜 c).map (algebraMap _ (FractionRing (LocalizationAwayCarrier_2 η 𝓜 c))))
    (separableAux_5 η 𝓜 c hM hc).map
  have hz' : adjoinRootAlgebraMap_2 (polynomialLocalization η 𝓜 c) z ≠ 0 := fun h =>
    hz (hρ (h.trans (map_zero _).symm))
  obtain ⟨Q, hQ, hzQ⟩ : ∃ Q : Ideal (AdjoinRoot ((polynomialLocalization η 𝓜 c).map
      (algebraMap _ (FractionRing (LocalizationAwayCarrier_2 η 𝓜 c))))), Q.IsPrime ∧
        adjoinRootAlgebraMap_2 (polynomialLocalization η 𝓜 c) z ∉ Q := by
    by_contra h
    push Not at h
    have hn : adjoinRootAlgebraMap_2 (polynomialLocalization η 𝓜 c) z ∈ nilradical _ := by
      rw [nilradical_eq_sInf, Ideal.mem_sInf]
      exact fun Q hQ => h Q hQ
    exact hz' (hred.eq_zero _ (mem_nilradical.mp hn))
  let L := AdjoinRoot ((polynomialLocalization η 𝓜 c).map (algebraMap _ (FractionRing (LocalizationAwayCarrier_2 η 𝓜 c))))
  let κ : L →+* FractionRing (L ⧸ Q) :=
    (algebraMap (L ⧸ Q) (FractionRing (L ⧸ Q))).comp (Ideal.Quotient.mk Q)
  refine ⟨FractionRing (L ⧸ Q), inferInstance, κ.comp (adjoinRootAlgebraMap_2 (polynomialLocalization η 𝓜 c)), ?_, ?_⟩
  · have e : ∀ a, (κ.comp (adjoinRootAlgebraMap_2 (polynomialLocalization η 𝓜 c))).comp (adjoinRootAlgebraMap η 𝓜 c) a =
        (κ.comp (AdjoinRoot.of _)) (algebraMap (LocalizationAwayCarrier_2 η 𝓜 c) (FractionRing (LocalizationAwayCarrier_2 η 𝓜 c))
          (algebraMap (MvPolySubfieldCarrier p s η) (LocalizationAwayCarrier_2 η 𝓜 c) a)) := fun a => by
      simp only [adjoinRootAlgebraMap, RingHom.comp_apply]
      exact congrArg κ (adjoinRootEq_2 _ _)
    intro a b h
    rw [e, e] at h
    exact IsLocalization.injective (M := Submonoid.powers (mvPolySubfield_2 η 𝓜 c)) (LocalizationAwayCarrier_2 η 𝓜 c)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
      (IsFractionRing.injective (LocalizationAwayCarrier_2 η 𝓜 c) (FractionRing (LocalizationAwayCarrier_2 η 𝓜 c))
        ((κ.comp (AdjoinRoot.of _)).injective h))
  · intro h
    apply hzQ
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact IsFractionRing.injective (L ⧸ Q) (FractionRing (L ⧸ Q)) (h.trans (map_zero _).symm)
/-- 逐点验证系数为零。 -/
private theorem evalEqZero_68 {n : ℕ} (P : MatCoeffCarrier (PFC p) n (Φ ⊕ η ⊕ η))
    (hgen : ∀ (Ω : Type) [Field Ω] [Algebra (PFC p) Ω] T Θ (v : Pt p Φ Ω)
      (u : η → (WittVector p Ω)ˣ), IsPointWittVectorCond 𝓜 p c T Θ v →
      Function.Injective (ev (PFC p) (fun _ : Fin s => n) T) →
      ev (PFC p) _ (Sum.elim v (Sum.elim (fun j => u j)
        fun j => ((u j)⁻¹ : (WittVector p Ω)ˣ))) P = 0)
    {wittVector_122 : WittVector p (AdjoinRootCarrier η 𝓜 c)} {elimInr_9 : Φ → WittVector p (AdjoinRootCarrier η 𝓜 c)}
    (hU : WittTaylorExpansion.IsPointAux 𝓜 (wittVector_31 η 𝓜 c) (wittVector_32 η 𝓜 c) wittVector_122 elimInr_9)
    (spanUniv_9 : η → (WittVector p (AdjoinRootCarrier η 𝓜 c))ˣ) {F : Type} [Field F] (ψ : AdjoinRootCarrier η 𝓜 c →+* F)
    (hψ : Function.Injective (ψ.comp (adjoinRootAlgebraMap η 𝓜 c))) :
    ψ (eval₂ ((adjoinRootAlgebraMap η 𝓜 c).comp C) (fun w => (Sum.elim elimInr_9 (Sum.elim
      (fun j => (spanUniv_9 j : WittVector p _)) fun j => ((spanUniv_9 j)⁻¹ : (WittVector p (AdjoinRootCarrier η 𝓜 c))ˣ))
        w.1.1).coeff w.1.2) P) = 0 := by
  let _ : Algebra (PFC p) F := (ψ.comp ((adjoinRootAlgebraMap η 𝓜 c).comp C)).toAlgebra
  let emb : inrE (fun _ : Fin s => n) → (Fin s ⊕ η) × ℕ := fun w => (Sum.inl w.1.1, w.1.2)
  have hembAux : Function.Injective emb := by
    intro a b h
    simp only [emb, Prod.mk.injEq, Sum.inl.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  have htRank : ∀ Q' : MatCoeffCarrier (PFC p) n (Fin s),
      ev (PFC p) (fun _ : Fin s => n) (fun i => WittVector.map ψ (wittVector_32 η 𝓜 c i)) Q' =
        ψ (adjoinRootAlgebraMap η 𝓜 c (rename emb Q')) := by
    intro Q'
    rw [depEqEval ((adjoinRootAlgebraMap η 𝓜 c).comp C) ψ rfl]
    congr 1
    calc eval₂ ((adjoinRootAlgebraMap η 𝓜 c).comp C) (fun w => (wittVector_32 η 𝓜 c w.1.1).coeff w.1.2) Q'
        = eval₂ ((adjoinRootAlgebraMap η 𝓜 c).comp C) ((adjoinRootAlgebraMap η 𝓜 c ∘ X) ∘ emb) Q' := rfl
      _ = eval₂ ((adjoinRootAlgebraMap η 𝓜 c).comp C) (adjoinRootAlgebraMap η 𝓜 c ∘ X) (rename emb Q') :=
        (eval₂_rename _ _ _ _).symm
      _ = adjoinRootAlgebraMap η 𝓜 c (eval₂ C X (rename emb Q')) := (eval₂_comp_left _ _ _ _).symm
      _ = adjoinRootAlgebraMap η 𝓜 c (rename emb Q') := by rw [eval₂_eta]
  have hinj : Function.Injective
      (ev (PFC p) (fun _ : Fin s => n) (fun i => WittVector.map ψ (wittVector_32 η 𝓜 c i))) := by
    intro a b h
    rw [htRank, htRank] at h
    exact rename_injective emb hembAux (hψ h)
  have hptAux := isPoint 𝓜 (WittVector.map ψ) hU
  have e1 : WittVector.map ψ ∘ wittVector_31 η 𝓜 c =
      fun g => WittVector.map (algebraMap (PFC p) F) (c g) := by
    funext g; ext j; simp [wittVector_31, WittVector.map_coeff, RingHom.algebraMap_toAlgebra]
  rw [e1] at hptAux
  have h0 := hgen F (fun i => WittVector.map ψ (wittVector_32 η 𝓜 c i)) (WittVector.map ψ wittVector_122)
    (fun f => WittVector.map ψ (elimInr_9 f))
    (fun j => Units.map (WittVector.map ψ).toMonoidHom (spanUniv_9 j)) hptAux hinj
  rw [← wittVectorEqElim, depEqEval ((adjoinRootAlgebraMap η 𝓜 c).comp C) ψ rfl] at h0
  exact h0
end FilterH
/-- 用反证法证明ModelPrimeCond_2。 -/
theorem subsingletonOrNontrivial : ModelPrimeCond_2 := by
  intro γ Φ η _ s 𝓜 I hM p _ n c P hc _ hgen S _ _ T Θ v u hptAux
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact Subsingleton.elim _ _
  have : CharP S p := charPAux (algebraMap (PFC p) S)
  set cS : γ → WittVector p S := fun g => WittVector.map (algebraMap (PFC p) S) (c g)
  have hpt' : WittTaylorExpansion.IsPointAux 𝓜 cS T Θ v := hptAux
  let β₀ : MvPolySubfieldCarrier p s η →+* S := eval₂Hom (algebraMap (PFC p) S) fun ijA =>
    (Sum.elim T (fun j => (u j : WittVector p S)) ijA.1).coeff ijA.2
  have integerAux_18 : β₀ ∘ coeffAux_3 η (s := s) c = WittVector.constantCoeff ∘ cS := by
    funext g; simp [β₀, coeffAux_3, cS, WittVector.map_coeff]
  have hCStrictBound : β₀ ∘ arithmeticAux_56 η p s = WittVector.constantCoeff ∘ T := by
    funext i; simp [β₀, arithmeticAux_56]
  have hSqrtBound_3 : IsUnit (β₀ (mvPolySubfield_2 η 𝓜 c)) := by
    change IsUnit (β₀ (derivationAux_2 (coeffAux_3 η (s := s) c) (arithmeticAux_56 η p s) 𝓜.dl *
      ∏ j : η, X (Sum.inr j, 0)))
    rw [map_mul, wittVectorEqDerivation, integerAux_18, hCStrictBound, ← wittVectorEqDerivation, map_prod]
    refine (hpt'.1.map _).mul (IsUnit.prod_univ_iff.mpr fun j => ?_)
    have := (u j).isUnit.map (WittVector.constantCoeff (p := p) (R := S))
    simpa [β₀] using this
  let μ : LocalizationAwayCarrier_2 η 𝓜 c →+* S := IsLocalization.Away.lift (mvPolySubfield_2 η 𝓜 c) hSqrtBound_3
  have hμ : μ.comp (algebraMap (MvPolySubfieldCarrier p s η) (LocalizationAwayCarrier_2 η 𝓜 c)) = β₀ :=
    IsLocalization.Away.lift_comp _ hSqrtBound_3
  have oneLeExpExp : (polynomialLocalization η 𝓜 c).eval₂ μ (Θ.coeff 0) = 0 := by
    rw [evalEqEvalDerivation, hμ, integerAux_18, hCStrictBound]
    have := elimEq WittVector.constantCoeff cS T Θ 𝓜.W
    rw [hpt'.2.1, map_zero] at this
    exact this.symm
  let φ : AdjoinRootCarrier η 𝓜 c →+* S := AdjoinRoot.lift μ (Θ.coeff 0) oneLeExpExp
  have hφ : ∀ a, φ (adjoinRootAlgebraMap η 𝓜 c a) = β₀ a := fun a => by
    simp only [φ, adjoinRootAlgebraMap, RingHom.comp_apply, AdjoinRoot.lift_of]
    exact RingHom.congr_fun hμ a
  have : Nontrivial (AdjoinRootCarrier η 𝓜 c) := φ.domain_nontrivial
  obtain ⟨wittVector_122, elimInr_9, hFrame4, hU⟩ := wittVectorEqAdjoinRoot η 𝓜 c hM hc
  obtain ⟨spanUniv_9, hUBound_3⟩ := wittVectorEqInr η 𝓜 c
  have hP : WittVector.map φ ∘ wittVector_31 η 𝓜 c = cS := by
    funext g; ext j; simp [wittVector_31, cS, WittVector.map_coeff, hφ, β₀]
  have hC : WittVector.map φ ∘ wittVector_32 η 𝓜 c = T := by
    funext i; ext j; simp [wittVector_32, WittVector.map_coeff, hφ, β₀]
  have hS' := isPoint 𝓜 (WittVector.map φ) hU
  rw [hP, hC] at hS'
  have hΘ : WittVector.map φ wittVector_122 = Θ := by
    refine bEqA (𝓜.W.map (derivationAux_2 cS T)) ?_ ?_ ?_ ?_
    · rw [Polynomial.eval_map]; exact hpt'.2.1
    · rw [Polynomial.eval_map]; exact hS'.2.1
    · simp only [WittVector.map_coeff, hFrame4, φ, AdjoinRoot.lift_root]
    · rw [Polynomial.derivative_map, Polynomial.eval_map]
      have hcSImpl : AevalCond_2 I cS := mvPolyAeval_2 (WittVector.map (algebraMap (PFC p) S)) hc
      exact ((hM (WittVector p S) cS T Θ v hcSImpl hpt'.1 hpt'.2.1 hpt'.2.2).1).map
        WittVector.constantCoeff
  have hvAux : (fun f => WittVector.map φ (elimInr_9 f)) = v := by
    funext f
    apply hpt'.1.mul_left_cancel
    rw [hpt'.2.2 f]
    have := hS'.2.2 f
    rw [hΘ] at this
    exact this
  have hu : ∀ j, Units.map (WittVector.map φ).toMonoidHom (spanUniv_9 j) = u j := fun j => by
    ext k
    simp [WittVector.map_coeff, hUBound_3, hφ, β₀]
  have hf : algebraMap (PFC p) S = φ.comp ((adjoinRootAlgebraMap η 𝓜 c).comp C) := by
    ext k; simp [hφ, β₀]
  have e : (Sum.elim v (Sum.elim (fun j => (u j : WittVector p S))
      fun j => ((u j)⁻¹ : (WittVector p S)ˣ)) : Pt p (Φ ⊕ η ⊕ η) S) =
      fun l => WittVector.map φ (Sum.elim elimInr_9 (Sum.elim (fun j => (spanUniv_9 j : WittVector p _))
        fun j => ((spanUniv_9 j)⁻¹ : (WittVector p (AdjoinRootCarrier η 𝓜 c))ˣ)) l) := by
    rw [wittVectorEqElim, hvAux]
    simp only [hu]
  rw [e, depEqEval ((adjoinRootAlgebraMap η 𝓜 c).comp C) φ hf _ P]
  refine (congrArg φ ?_).trans (map_zero φ)
  by_contra hz
  obtain ⟨F, _, ψ, hψ, hDivNeZeroDistinct_2⟩ := injectiveNeZero_4 η 𝓜 c hM hc hz
  exact hDivNeZeroDistinct_2 (evalEqZero_68 η 𝓜 c P hgen hU spanUniv_9 ψ hψ)
end Arithmetic.V.SubIffFam
end
end
end

/- P.M91049 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MatFld Arithmetic.V.DegreeOneTransfer Arithmetic.V.DegreeOneTransfer.AlgNumbersPlaceCond_4
open Fintype (card)
section SystemLeadCond
variable {γ ι φ : Type}
/-- 以求和定义supportCoeff_2。 -/
private def supportCoeff_2 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs
/-- 改写后证明supportCoeff_2恒等式。 -/
private theorem supportCoeffEqCoeff {σ : Type} {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : supportCoeff_2 P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]
/-- 改写后证明和式的上界。 -/
private theorem supportCoeffBound_6 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    supportCoeff_2 (P + Q) ≤ supportCoeff_2 P + supportCoeff_2 Q := by
  classical
  rw [supportCoeffEqCoeff (support_add (p := P) (q := Q)),
    supportCoeffEqCoeff (Finset.subset_union_left (s₂ := Q.support)),
    supportCoeffEqCoeff (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)
/-- 改写后证明supportCoeff_2恒等式。 -/
private theorem supportCoeffLeNatAbs_2 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    supportCoeff_2 (monomial m c) = c.natAbs := by
  classical
  unfold supportCoeff_2
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]
/-- 改写后证明和式的上界。 -/
private theorem supportCoeffBound_4 {σ κ : Type} (s : Finset κ) (f : κ → MvPolynomial σ ℤ) :
    supportCoeff_2 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, supportCoeff_2 (f j) := by
  classical
  refine Finset.induction_on s (by simp [supportCoeff_2]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (supportCoeffBound_6 _ _).trans (Nat.add_le_add_left ih _)
/-- 逐点定义elimInl_3。 -/
private def elimInl_3 : γ ⊕ ι → Option γ ⊕ LeadInlCarrier ι φ :=
  Sum.elim (fun g => .inl (some g)) fun l => .inr (.inl (some l))
/-- 逐点定义sumElimAux_2。 -/
private def sumElimAux_2 (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => e) (fun _ => 0) v
/-- 逐点定义sumElimAux。 -/
private def sumElimAux (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => 0) (fun _ => e) v
/-- 改写后证明和式恒等式。 -/
private theorem sumElimEqSum (s : γ ⊕ ι →₀ ℕ) :
    sumElimAux_2 s + sumElimAux s = s.sum fun _ e => e := by
  unfold sumElimAux_2 sumElimAux
  rw [← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases v <;> simp
/-- 由s.mapDomain构造mapDomainElimInl。 -/
private def mapDomainElimInl (K : ℕ) (s : γ ⊕ ι →₀ ℕ) : Option γ ⊕ LeadInlCarrier ι φ →₀ ℕ :=
  s.mapDomain elimInl_3 + Finsupp.single (.inl none) (K - sumElimAux_2 s) +
    Finsupp.single (.inr (.inl none)) (K - sumElimAux s)
/-- 以求和定义evalNe2。 -/
private def evalNe2 (φ : Type) (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ :=
  ∑ s ∈ P.support, monomial (mapDomainElimInl K s) (P.coeff s)
/-- 化简后证明derivationAux_2恒等式。 -/
private theorem derivationEqProd {κ μ R : Type} [CommRing R] (c : κ → R) (x : μ → R)
    (m : κ ⊕ μ →₀ ℕ) (a : ℤ) :
    derivationAux_2 c x (monomial m a) = a * m.prod fun v e => Sum.elim c x v ^ e := by
  simp [derivationAux_2, eval₂_monomial]
/-- 改写后证明幂恒等式。 -/
private theorem prodEqSumElim {R : Type} [CommRing R] (N M : R) (s : γ ⊕ ι →₀ ℕ) :
    (s.prod fun v e => Sum.elim (fun _ => N) (fun _ => M) v ^ e) =
      N ^ sumElimAux_2 s * M ^ sumElimAux s := by
  unfold sumElimAux_2 sumElimAux Finsupp.sum Finsupp.prod
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases v <;> simp
/-- 由整数约束推出derivationAux_2恒等式。 -/
private theorem derivationEqInl (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hK : P.totalDegree ≤ K)
    {R : Type} [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R) (c : γ → R) (t : ι → R)
    (hc : ∀ g, c' (some g) = c' none * c g) (hx : ∀ l, x (.inl (some l)) = x (.inl none) * t l) :
    derivationAux_2 c' x (evalNe2 φ K P) = (c' none * x (.inl none)) ^ K * derivationAux_2 c t P := by
  have hvAux : ∀ v, Sum.elim c' x (elimInl_3 (φ := φ) v) =
      Sum.elim (fun _ => c' none) (fun _ => x (.inl none)) v * Sum.elim c t v := by
    rintro (g | l) <;> simp [elimInl_3, hc, hx]
  have hmonAux : ∀ s ∈ P.support, derivationAux_2 c' x (monomial (mapDomainElimInl K s) (P.coeff s)) =
      (c' none * x (.inl none)) ^ K * derivationAux_2 c t (monomial s (P.coeff s)) := by
    intro s hs
    have hd := (le_totalDegree hs).trans hK
    have hlr := sumElimEqSum s
    have e1 : c' none ^ sumElimAux_2 s * c' none ^ (K - sumElimAux_2 s) = c' none ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have e2 :
        x (.inl none) ^ sumElimAux s * x (.inl none) ^ (K - sumElimAux s) = x (.inl none) ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [derivationEqProd, derivationEqProd, mapDomainElimInl,
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
      Finsupp.prod_mapDomain_index (by simp) (fun _ _ _ => pow_add _ _ _)]
    simp only [hvAux, mul_pow, Finsupp.prod_mul, prodEqSumElim, Sum.elim_inl, Sum.elim_inr]
    rw [← e1, ← e2]
    ring
  simp only [evalNe2, map_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl hmonAux
/-- 由整数约束推出BddDegA。 -/
private theorem boundedDegreeEvalDistinct (K : ℕ) {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : BddDegA K P) :
    BddDegA (2 * K) (evalNe2 φ K P) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_), ?_⟩
  · refine (totalDegree_monomial_le _ _).trans ?_
    have hd := (le_totalDegree hs).trans hP.1
    have hlr := sumElimEqSum s
    rw [mapDomainElimInl, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    change (s.sum fun _ e => e) + _ + _ ≤ _
    simp only [id_eq]
    omega
  · have h : supportCoeff_2 (evalNe2 φ K P) ≤ supportCoeff_2 P :=
      (supportCoeffBound_4 _ _).trans_eq (by simp only [supportCoeffLeNatAbs_2]; rfl)
    exact h.trans (hP.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
end SystemLeadCond
section Laws
variable {σ κ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
/-- 由boundedDegree_2推出BddDegA。 -/
private theorem boundedDegree_47 (h : g ≤ g') (hP : BddDegA g P) : BddDegA g' P :=
  (boundedDegree_2 σ σ g g' P 0).1 h hP
/-- 由boundedDegree_2推出BddDegA。 -/
private theorem boundedDegreeMvPoly_33 (i : σ) : BddDegA 1 (X i : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ 0 0 0 0).2.2.1 i
/-- 由boundedDegree_2推出BddDegA。 -/
private theorem sizeEq_2 (hP : BddDegA g P) : BddDegA g (-P) :=
  (boundedDegree_2 σ σ g 0 P 0).2.2.2.2.1 hP
/-- 由boundedDegree_2推出BddDegA。 -/
private theorem sizeLeMax (hP : BddDegA g P) (hQ : BddDegA g Q) : BddDegA (g + 1) (P + Q) :=
  (boundedDegree_2 σ σ g 0 P Q).2.2.2.2.2.1 hP hQ
/-- 由boundedDegree_2推出BddDegA。 -/
private theorem sizeEq (hP : BddDegA g P) (hQ : BddDegA g' Q) : BddDegA (g + g') (P * Q) :=
  (boundedDegree_2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ
/-- 由boundedDegree_2推出BddDegA。 -/
private theorem sizeBound_7 (hP : BddDegA g P) (k : ℕ) : BddDegA (k * g) (P ^ k) :=
  (boundedDegree_2 σ σ g 0 P 0).2.2.2.2.2.2.2.1 hP k
/-- 由boundedDegree_2推出BddDegA。 -/
private theorem sizeBound_5 (s : Finset κ) (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, BddDegA g (f i)) :
    BddDegA (g + s.card) (∑ i ∈ s, f i) :=
  ((boundedDegree_2 σ κ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1
/-- 由boundedDegree_2推出BddDegA。 -/
private theorem sizeBound_9 (s : Finset κ) (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, BddDegA g (f i)) :
    BddDegA (s.card * g) (∏ i ∈ s, f i) :=
  ((boundedDegree_2 σ κ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).2
/-- 由多项式不等式推出BddDegA。 -/
private theorem boundedDegreeEval {q : Polynomial (MvPolynomial σ ℤ)} {r : MvPolynomial σ ℤ}
    (hq : NatDegreeBddDegreeCond g q) (hr : BddDegA g r) : BddDegA ((g + 1) ^ 2) (q.eval r) := by
  rw [Polynomial.eval_eq_sum_range]
  have htermA : ∀ i ∈ Finset.range (q.natDegree + 1), BddDegA (g + g * g) (q.coeff i * r ^ i) :=
    fun i hi => boundedDegree_47 (Nat.add_le_add_left (Nat.mul_le_mul_right g
      (by have := Finset.mem_range.mp hi; have := hq.1; omega)) g)
      (sizeEq (hq.2 i) (sizeBound_7 hr i))
  refine boundedDegree_47 ?_ (sizeBound_5 _ _ htermA)
  rw [Finset.card_range]
  have := hq.1
  nlinarith
end Laws
section CoordinateSystem
variable {γ ι ζ φ : Type} [Fintype φ]
/-- 以求和定义mvPolyAux_238。 -/
private def mvPolyAux_238 (K A : ℕ) (mkSingle : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    (mvPolyAux_1023 optionAux_2 : φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ) : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ :=
  (MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inl none) * MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (.inl none))) ^ (K + 1) *
    (MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (.inl none)) ^ A * mkSingle * (∏ f, mvPolyAux_1023 f) *
      (∏ f, (MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (LeadInlCarrier.polynomialMvPoly_5 f true)) * MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (LeadInlCarrier.polynomialMvPoly_5 f false)))) *
      MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (.inr (.inr 0))) * MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (.inr (.inr 1))) *
      ∑ f, MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (.inr (.inl (f, 2)))) * MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (LeadInlCarrier.polynomialMvPoly_5 f true)) ^ A * optionAux_2 f)
/-- 以乘积定义mvPolyAux_397。 -/
private def mvPolyAux_397 (K e : ℕ) (mkSingle polynomialMvPoly_6 : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    (mvPolyAux_1023 : φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ) : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ :=
  MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inl none) * MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (.inl none)) * polynomialMvPoly_6 * mkSingle * (∏ f, mvPolyAux_1023 f) *
    (∏ f, (MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (LeadInlCarrier.polynomialMvPoly_5 f true)) * MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (LeadInlCarrier.polynomialMvPoly_5 f false)))) *
    MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (.inr (.inr 0))) * (MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inl none) * MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (.inl none))) ^ K * MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (.inl none)) ^ e
/-- 以求和定义mvPolyAux_189。 -/
private def mvPolyAux_189 (K A : ℕ) (mkSingle : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    (mvPolyAux_1023 optionAux_2 : φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    (subringZMod : φ × ζ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ) :
    InrInlCarrier ζ φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ :=
  fun l => Option.elim l
    ((MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inl none) * MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (.inl none))) ^ (K + 1) *
      (MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (.inl none)) ^ A * mkSingle * (∏ f, mvPolyAux_1023 f) *
        (∏ f, (MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (LeadInlCarrier.polynomialMvPoly_5 f true)) * MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (LeadInlCarrier.polynomialMvPoly_5 f false)))) *
        MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (.inr (.inr 1)))) *
      (MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (.inr (.inr 1))) *
          ∑ f, MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (.inr (.inl (f, 2)))) * MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (LeadInlCarrier.polynomialMvPoly_5 f true)) ^ A * optionAux_2 f -
        MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (.inr (.inr 0))) *
          ∑ f, MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (.inr (.inl (f, 3)))) * MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (LeadInlCarrier.polynomialMvPoly_5 f false)) ^ A * optionAux_2 f))
    fun inlInr_146 => (MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inl none) * MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (.inl none))) ^ (K + 1) *
      (MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (.inl none)) ^ A * (∏ f, mvPolyAux_1023 f) *
        (∏ f, (MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (LeadInlCarrier.polynomialMvPoly_5 f true)) * MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (LeadInlCarrier.polynomialMvPoly_5 f false)))) *
        MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (.inr (.inr 0))) * MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (.inr (.inr 1))) *
        ∑ f, MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (.inr (.inl (f, 2)))) * MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (LeadInlCarrier.polynomialMvPoly_5 f true)) ^ A * optionAux_2 f) *
      (MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (LeadInlCarrier.polynomialMvPoly_5 inlInr_146.1 inlInr_146.2.1)) * subringZMod (inlInr_146.1, inlInr_146.2.2))
open Classical in
/-- 整理多项式得XEqGetCond。 -/
private theorem mvPolyMkSingle (𝒜 : UniformlyEncardCond γ ι ζ φ) (hW : 𝒜.W.natDegree = 1) (K A e : ℕ)
    (mkSingle polynomialMvPoly_6 : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    (mvPolyAux_1023 optionAux_2 : φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    (subringZMod : φ × ζ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    (hD : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        derivationAux_2 c' x mkSingle = (c' none * x (.inl none)) ^ K * derivationAux_2 c t 𝒜.D)
    (hP : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        derivationAux_2 c' x polynomialMvPoly_6 =
          (c' none * x (.inl none)) ^ K * derivationAux_2 c t (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hB : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, derivationAux_2 c' x (mvPolyAux_1023 f) =
          (c' none * x (.inl none)) ^ K * derivationAux_2 c t ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hZImpl : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ singleMembership : φ × ζ, derivationAux_2 c' x (subringZMod singleMembership) =
          (c' none * x (.inl none)) ^ K * derivationAux_2 c t ((𝒜.z singleMembership.1 singleMembership.2).eval (-𝒜.W.coeff 0)))
    (hE : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, derivationAux_2 c' x (optionAux_2 f) = (c' none * x (.inl none)) ^ K *
          derivationAux_2 c t (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))) :
    XEqGetCond 𝒜 A e (mvPolyAux_238 K A mkSingle mvPolyAux_1023 optionAux_2) (mvPolyAux_397 K e mkSingle polynomialMvPoly_6 mvPolyAux_1023) (mvPolyAux_189 K A mkSingle mvPolyAux_1023 optionAux_2 subringZMod) := by
  intro R _ c' x
  refine ⟨fun hu => ?_, fun c t Θ hc hx hΘ => ?_⟩
  · simp only [mvPolyAux_238, map_mul, map_pow, derivationEqElim, Sum.elim_inl, Sum.elim_inr] at hu
    have h := (IsUnit.mul_iff.mp hu).1
    rw [isUnit_pow_succ_iff, IsUnit.mul_iff] at h
    exact h
  · have oneLeExpExp := derivationEq_10 𝒜 hW c t Θ hΘ
    have hBallMembership_2 : ∀ j s, derivationAux_2 c' x
          (∑ f, MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (.inr (.inl (f, j)))) * MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (LeadInlCarrier.polynomialMvPoly_5 f s)) ^ A * optionAux_2 f) =
        (c' none * x (.inl none)) ^ K *
          inrInl_2 A x (derivationAux_2 c t 𝒜.D)
            (fun f => derivationAux_2 c t ((𝒜.β f).eval (-𝒜.W.coeff 0))) j s := by
      intro j s
      simp only [map_sum, map_mul, map_pow, derivationEqElim, Sum.elim_inr, hE R c' x c t hc hx, map_prod,
        inrInl_2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    simp only [mvPolyAux_238, mvPolyAux_397, oneLeExpExp, map_mul, map_pow, map_prod, derivationEqElim, Sum.elim_inl,
      Sum.elim_inr,
      hD R c' x c t hc hx, hP R c' x c t hc hx, hB R c' x c t hc hx, hBallMembership_2]
    have hN := fun (h₁ : IsUnit (c' none)) (h₂ : IsUnit (x (.inl none))) => (h₁.mul h₂).pow K
    refine ⟨?_, by ring, ?_⟩
    · rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2,
          h2.pow A, true_and] at h3
        obtain ⟨⟨⟨⟨⟨hD', hB'⟩, hn'⟩, hU'⟩, hM'⟩, hW'⟩ := h3
        refine ⟨h1, h2, hD', hB', fun f s => ?_, fun j => ?_, hW'⟩
        · cases s
          exacts [(hn' f).2, (hn' f).1]
        · fin_cases j
          exacts [hU', hM']
      · rintro ⟨h1, h2, hD', hB', hn', hU', hW'⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2,
          h2.pow A, true_and]
        exact ⟨⟨⟨⟨⟨hD', hB'⟩, fun f => ⟨hn' f true, hn' f false⟩⟩, hU' 0⟩, hU' 1⟩, hW'⟩
    · intro hu w
      have h := hu
      rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
        true_and] at h3
      obtain ⟨⟨⟨⟨⟨hD', -⟩, -⟩, hU'⟩, -⟩, hW'⟩ := h3
      constructor
      · intro h
        refine ⟨fun f s i => ?_, ?_⟩
        · have h' := h (some (f, s, i))
          dsimp only [mvPolyAux_189, Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, derivationEqElim, Sum.elim_inl, Sum.elim_inr,
            hB R c' x c t hc hx,
            hZImpl R c' x c t hc hx, hBallMembership_2] at h'
          exact (mulIff_6 hu hD' (by ring)).mp h'
        · have h' := h none
          dsimp only [mvPolyAux_189, Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, map_sub, derivationEqElim, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, hBallMembership_2] at h'
          exact (mulIffAdd hu (hU'.mul hW') (by ring)).mp h'
      · rintro ⟨hs, hn⟩ l
        rcases l with _ | ⟨f, s, i⟩
        · dsimp only [mvPolyAux_189, Option.elim]
          simp only [map_mul, map_pow, map_prod, map_sub, derivationEqElim, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, hBallMembership_2]
          exact (mulIffAdd hu (hU'.mul hW') (by ring)).mpr hn
        · dsimp only [mvPolyAux_189, Option.elim]
          simp only [map_mul, map_pow, map_prod, derivationEqElim, Sum.elim_inl, Sum.elim_inr,
            hB R c' x c t hc hx,
            hZImpl R c' x c t hc hx, hBallMembership_2]
          exact (mulIff_6 hu hD' (by ring)).mpr (hs f s i)
end CoordinateSystem
section Bounds
variable {γ ι ζ φ : Type} [Fintype φ]
/-- 由多项式不等式推出BddDegA等条件同时成立。 -/
private theorem boundedDegreeMvPoly_37 {g H K A e : ℕ} (hφ : card φ ≤ g) (hA : A ≤ g) (he : e ≤ g) (hK : K ≤ H)
    {mkSingle polynomialMvPoly_6 : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ}
    {mvPolyAux_1023 optionAux_2 : φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ}
    {subringZMod : φ × ζ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ} (hD : BddDegA H mkSingle) (hP : BddDegA H polynomialMvPoly_6)
    (hB : ∀ f, BddDegA H (mvPolyAux_1023 f)) (hE : ∀ f, BddDegA H (optionAux_2 f)) (hZImpl : ∀ singleMembership, BddDegA H (subringZMod singleMembership)) :
    BddDegA (4 * (g + 2) * (H + 2)) (mvPolyAux_238 K A mkSingle mvPolyAux_1023 optionAux_2) ∧
      BddDegA (4 * (g + 2) * (H + 2)) (mvPolyAux_397 K e mkSingle polynomialMvPoly_6 mvPolyAux_1023) ∧
      ∀ l, BddDegA (4 * (g + 2) * (H + 2)) (mvPolyAux_189 K A mkSingle mvPolyAux_1023 optionAux_2 subringZMod l) := by
  have hCLeH : card φ * H ≤ g * H := Nat.mul_le_mul_right H hφ
  have ec2 : ∀ u v : Option γ ⊕ LeadInlCarrier ι φ, BddDegA (1 + 1) (X u * X v : MvPolynomial _ ℤ) :=
    fun u v => sizeEq (boundedDegreeMvPoly_33 u) (boundedDegreeMvPoly_33 v)
  have hBddDegreeEqBy_2 : BddDegA (card φ * H) (∏ f, mvPolyAux_1023 f) := by
    simpa using sizeBound_9 Finset.univ mvPolyAux_1023 fun f _ => hB f
  have hBddDegreeCard : BddDegA (card φ * (1 + 1))
      (∏ f, (MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (LeadInlCarrier.polynomialMvPoly_5 f true)) * MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (LeadInlCarrier.polynomialMvPoly_5 f false)) :
        MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)) := by
    simpa using sizeBound_9 Finset.univ _ fun f _ => ec2 _ _
  have hclosedAux : ∀ (j : Fin 4) (s : Bool), BddDegA (1 + A * 1 + H + card φ)
      (∑ f, MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (.inr (.inl (f, j)))) * MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (LeadInlCarrier.polynomialMvPoly_5 f s)) ^ A * optionAux_2 f :
        MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ) := by
    intro j s
    simpa using sizeBound_5 Finset.univ _ fun f _ =>
      sizeEq (sizeEq (boundedDegreeMvPoly_33 _) (sizeBound_7 (boundedDegreeMvPoly_33 _) A)) (hE f)
  have dualCond_6 : BddDegA (A * 1 + H + card φ * H + card φ * (1 + 1) + 1 + 1)
      (MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (.inl none)) ^ A * mkSingle * (∏ f, mvPolyAux_1023 f) *
        (∏ f, (MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (LeadInlCarrier.polynomialMvPoly_5 f true)) * MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (LeadInlCarrier.polynomialMvPoly_5 f false)))) *
        MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (.inr (.inr 0))) * MvPolynomial.X (σ := Option γ ⊕ LeadInlCarrier ι φ) (R := ℤ) (.inr (.inr (.inr 1)))) :=
    sizeEq (sizeEq (sizeEq (sizeEq (sizeEq (sizeBound_7 (boundedDegreeMvPoly_33 _) A) hD) hBddDegreeEqBy_2) hBddDegreeCard)
      (boundedDegreeMvPoly_33 _)) (boundedDegreeMvPoly_33 _)
  refine ⟨boundedDegree_47 ?_ (sizeEq (sizeBound_7 (ec2 _ _) (K + 1)) (sizeEq dualCond_6 (hclosedAux 2 true))),
    boundedDegree_47 ?_ (sizeEq (sizeEq (sizeEq (sizeEq (sizeEq (sizeEq (sizeEq
      (ec2 _ _) hP) hD) hBddDegreeEqBy_2) hBddDegreeCard) (boundedDegreeMvPoly_33 _)) (sizeBound_7 (ec2 _ _) K))
      (sizeBound_7 (boundedDegreeMvPoly_33 _) e)),
    ?_⟩
  · nlinarith
  · nlinarith
  rintro (_ | ⟨f, s, i⟩)
  · have hsub := sizeLeMax (boundedDegree_47 (le_max_left _ (1 + (1 + A * 1 + H + card φ)))
      (sizeEq (boundedDegreeMvPoly_33 (.inr (.inr (.inr 1)))) (hclosedAux 2 true)))
      (boundedDegree_47 (le_max_right (1 + (1 + A * 1 + H + card φ)) _)
        (sizeEq_2 (sizeEq (boundedDegreeMvPoly_33 (.inr (.inr (.inr 0)))) (hclosedAux 3 false))))
    rw [← sub_eq_add_neg, max_self] at hsub
    have hComputableEq := sizeEq (sizeEq (sizeEq (sizeEq
      (sizeBound_7 (boundedDegreeMvPoly_33 (.inr (.inl none))) A) hD) hBddDegreeEqBy_2) hBddDegreeCard) (boundedDegreeMvPoly_33 (.inr (.inr (.inr 1))))
    refine boundedDegree_47 ?_ (sizeEq (sizeEq (sizeBound_7 (ec2 _ _) (K + 1)) hComputableEq) hsub)
    nlinarith
  · have hComputableEq := sizeEq (sizeEq (sizeEq (sizeEq
      (sizeBound_7 (boundedDegreeMvPoly_33 (.inr (.inl none))) A) hBddDegreeEqBy_2) hBddDegreeCard)
      (boundedDegreeMvPoly_33 (.inr (.inr (.inr 0))))) (boundedDegreeMvPoly_33 (.inr (.inr (.inr 1))))
    refine boundedDegree_47 ?_ (sizeEq (sizeEq (sizeBound_7 (ec2 _ _) (K + 1))
      (sizeEq hComputableEq (hclosedAux 2 true))) (sizeEq (boundedDegreeMvPoly_33 _) (hZImpl _)))
    nlinarith
/-- 用归纳法证明arithmeticAux的上界。 -/
private theorem hmonoLeSelfPowLe {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') (b : ℕ) :
    arithmeticAux a b ≤ G' b := by
  obtain ⟨⟨hmono, hcastAux⟩, hG'⟩ := h
  have hself : ∀ y, y ≤ G y := fun y =>
    (Nat.lt_of_lt_of_le (by omega : y < a + y + 2)
      (Nat.le_self_pow (by positivity) (a + y + 2))).le.trans (hcastAux y)
  have hidAux : ∀ n y, y ≤ G^[n] y := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih => intro y; rw [Function.iterate_succ_apply']; exact (ih y).trans (hself _)
  calc arithmeticAux a b ≤ G b := hcastAux b
    _ ≤ G (G^[8] b) := hmono (hidAux 8 b)
    _ = G^[9] b := (Function.iterate_succ_apply' G 8 b).symm
    _ ≤ G' b := hG' b
/-- 由多项式不等式推出幂的上界。 -/
private theorem powBoundAux_482 (a g : ℕ) : 4 * (g + 2) * (2 * (g + 1) ^ 3 + 2) ≤ arithmeticAux a g := by
  have h1 : (g + 1) ^ 3 ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 8 ≤ (g + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h3 : 16 ≤ (g + 2) ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  calc 4 * (g + 2) * (2 * (g + 1) ^ 3 + 2) ≤ 16 * (g + 2) ^ 4 := by nlinarith
    _ ≤ (g + 2) ^ 4 * (g + 2) ^ 4 := Nat.mul_le_mul_right _ h3
    _ = (g + 2) ^ 8 := by ring
    _ ≤ (a + g + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
        (le_trans (by norm_num : 8 ≤ 10 ^ 2) (Nat.pow_le_pow_left (by omega) 2))
end Bounds
open Classical in
/-- 由整数约束推出所需的den存在。 -/
private theorem exDenCof {γ ι ζ φ : Type} [Fintype φ] (𝒜 : UniformlyEncardCond γ ι ζ φ)
    (hW : 𝒜.W.natDegree = 1) (K A e g : ℕ) (hφ : card φ ≤ g) (hA : A ≤ g) (he : e ≤ g)
    (algMap152 : BddDegA K 𝒜.D) (hPK : BddDegA K (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hBK : ∀ f, BddDegA K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (boundedDegree_145 : ∀ singleMembership : φ × ζ, BddDegA K ((𝒜.z singleMembership.1 singleMembership.2).eval (-𝒜.W.coeff 0)))
    (hBddUniv : ∀ f, BddDegA K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))) :
    ∃ den cof num, BddDegA (4 * (g + 2) * (2 * K + 2)) den ∧
      BddDegA (4 * (g + 2) * (2 * K + 2)) cof ∧
      (∀ l, BddDegA (4 * (g + 2) * (2 * K + 2)) (num l)) ∧ XEqGetCond 𝒜 A e den cof num := by
  have hb := boundedDegreeMvPoly_37 (ζ := ζ) (H := 2 * K) (K := K) hφ hA he (by omega)
    (boundedDegreeEvalDistinct (φ := φ) K algMap152) (boundedDegreeEvalDistinct (φ := φ) K hPK)
    (fun f => boundedDegreeEvalDistinct (φ := φ) K (hBK f)) (fun f => boundedDegreeEvalDistinct (φ := φ) K (hBddUniv f))
    (fun singleMembership => boundedDegreeEvalDistinct (φ := φ) K (boundedDegree_145 singleMembership))
  refine ⟨_, _, _, hb.1, hb.2.1, hb.2.2, mvPolyMkSingle 𝒜 hW K A e (evalNe2 φ K 𝒜.D)
    (evalNe2 φ K (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (fun f => evalNe2 φ K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (fun f => evalNe2 φ K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)))
    (fun singleMembership => evalNe2 φ K ((𝒜.z singleMembership.1 singleMembership.2).eval (-𝒜.W.coeff 0))) ?_ ?_ ?_ ?_ ?_⟩
  · exact fun R _ c' x c t hc hx => derivationEqInl K _ algMap152.1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx => derivationEqInl K _ hPK.1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx f => derivationEqInl K _ (hBK f).1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx singleMembership => derivationEqInl K _ (boundedDegree_145 singleMembership).1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx f => derivationEqInl K _ (hBddUniv f).1 c' x c t hc hx
/-- 由多项式不等式推出NatDegreeCardCond。 -/
theorem HeightResidueShortCoversData.hstepHsize : IntermediateFieldSubmodMatrixData NatDegreeCardCond := by
  intro a G G' hstepA γ ι ζ φ _ _ 𝒜 A e g hW hsize hcov
  classical
  obtain ⟨hCastSuccEq, hTotalDegreeLeG, hMulEq_13, hHC⟩ := hcov
  have hφ : card φ ≤ g := by omega
  have hr : BddDegA g (-𝒜.W.coeff 0) := sizeEq_2 (hTotalDegreeLeG.2 0)
  have hβ : ∀ f, BddDegA ((g + 1) ^ 2) ((𝒜.β f).eval (-𝒜.W.coeff 0)) :=
    fun f => boundedDegreeEval (hHC f) hr
  have hgb : g ≤ (g + 1) ^ 2 := by nlinarith
  have hValueEqZero_18 : (g + 1) ^ 2 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hPK : BddDegA ((g + 1) ^ 3) (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)) := by
    refine boundedDegree_47 ?_ (sizeBound_9 Finset.univ _ fun f _ => hβ f)
    rw [Finset.card_univ]
    calc card φ * (g + 1) ^ 2 ≤ (g + 1) * (g + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = (g + 1) ^ 3 := by ring
  have hBddUniv : ∀ f, BddDegA ((g + 1) ^ 3)
      (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)) := by
    intro f
    refine boundedDegree_47 ?_ (sizeEq hCastSuccEq (sizeBound_9 _ _ fun f' _ => hβ f'))
    have hc : (Finset.univ.erase f).card ≤ g := (Finset.card_le_univ _).trans hφ
    calc g + (Finset.univ.erase f).card * (g + 1) ^ 2 ≤ (g + 1) ^ 2 + g * (g + 1) ^ 2 :=
          Nat.add_le_add hgb (Nat.mul_le_mul_right _ hc)
      _ = (g + 1) ^ 3 := by ring
  obtain ⟨den, cof, num, h1, h2, h3, hp⟩ :=
    exDenCof 𝒜 hW ((g + 1) ^ 3) A e g hφ (by omega) (by omega)
    (boundedDegree_47 (hgb.trans hValueEqZero_18) hCastSuccEq) hPK (fun f => boundedDegree_47 hValueEqZero_18 (hβ f))
    (fun singleMembership => boundedDegree_47 hValueEqZero_18 (boundedDegreeEval (hMulEq_13 singleMembership.1 singleMembership.2) hr)) hBddUniv
  have hT := (powBoundAux_482 a g).trans (hmonoLeSelfPowLe hstepA g)
  exact ⟨den, cof, num, boundedDegree_47 hT h1, boundedDegree_47 hT h2,
    fun l => boundedDegree_47 hT (h3 l), hp⟩
end Arithmetic.V.SubIffFam
end
end
end

/- P.M68748 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP MvPolynomial NumberField Module AbcStatement Arithmetic.V.EffectiveForm
  Arithmetic.V.EffectiveForm.MatFld Arithmetic.V.WittTaylorExpansion
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
open APF.ResGeo (PFC)
/-- 改写后证明属于smDep。 -/
private theorem depMembership_8 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [CommRing K] (ω : ι → ℝ) : (1 : psIdl K dep) ∈ smDep p dep K ω 0 := by
  classical
  rw [depIffSupp]
  intro a ha
  rw [show (1 : psIdl K dep) = monomial 0 1 from rfl] at ha
  have h0 : a = 0 := Finset.mem_singleton.1 (support_monomial_subset ha)
  rw [h0, idlEqP, map_zero]
/-- 由depIffSupp.2推出属于smDep。 -/
private theorem depBound {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    {ω : ι → ℝ} {x y : ℝ} {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K ω x) (h : x ≤ y) :
    Q ∈ smDep p dep K ω y :=
  depIffSupp.2 fun b hb => (depIffSupp.1 hQ b hb).trans h
/-- 改写后证明属于smDep。 -/
private theorem depMembership_6 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    [Nontrivial K] (v : inrE dep) :
    (X v : psIdl K dep) ∈ smDep p dep K 1 (natBd p v) := by
  classical
  rw [depIffSupp]
  intro a ha
  rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
  subst ha
  simp [idlEqP, Finsupp.weight_apply, Finsupp.sum_single_index]
/-- 用归纳法证明属于smDep。 -/
private theorem prodMemDep_3 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [CommRing K] {α : Type} (s : Finset α) (f : α → psIdl K dep) (g : α → ℝ) (e : α → ℕ)
    (hf : ∀ w ∈ s, f w ∈ smDep p dep K 1 (g w)) :
    ∏ w ∈ s, f w ^ e w ∈ smDep p dep K 1 (∑ w ∈ s, (e w : ℝ) * g w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using depMembership_8 (p := p) (dep := dep) (K := K) 1
  | insert w s hw ih =>
    rw [Finset.prod_insert hw, Finset.sum_insert hw]
    exact mulDep (powDep (hf w (Finset.mem_insert_self _ _)) _)
      (ih fun w' hw' => hf w' (Finset.mem_insert_of_mem hw'))
/-- 改写后证明属于smDep。 -/
private theorem bindMembership {p : ℕ} [Fact p.Prime] {ι κ : Type} {dep : ι → ℕ} {natural37 : κ → ℕ}
    {K : Type} [CommRing K] (φ : inrE dep → psIdl K natural37) (hφ : ∀ w, φ w ∈ smDep p natural37 K 1 (natBd p w))
    {γ : ℝ} {R : psIdl K dep} (hR : R ∈ smDep p dep K 1 γ) : bind₁ φ R ∈ smDep p natural37 K 1 γ := by
  classical
  rw [R.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [bind₁_monomial, ← smul_eq_C_mul]
  refine Submodule.smul_mem _ _ (depBound (prodMemDep_3 _ _ _ _ fun w _ => hφ w) ?_)
  refine le_of_eq_of_le ?_ (depIffSupp.1 hR a ha)
  simp [idlEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
/-- 由change推出ev恒等式。 -/
private theorem powerSeriesEqAeval {p : ℕ} {ι : Type} {dep : ι → ℕ} {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (z : Pt p ι S) (c : K) : ev K dep z (C c) = algebraMap K S c := by
  change aeval _ (C c) = _
  exact aeval_C _ _
/-- 由整数约束推出幂为一。 -/
private theorem powEqOne_12 {p n : ℕ} [Fact p.Prime] (hn : 0 < n) :
    ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.cast_pow, zero_add, pow_one]
  rw [← mul_div_assoc, div_eq_one_iff_eq (pow_ne_zero _ hp)]
  ring
/-- 改写后证明和式的上界。 -/
private theorem sumLeD {Φ K : Type} [Fintype Φ] [CommRing K] {G : MvPolynomial Φ K}
    {d : ℕ} (hG : G.totalDegree ≤ d) {α : Φ →₀ ℕ} (hα : α ∈ G.support) : ∑ l, α l ≤ d := by
  have h := le_totalDegree hα
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  exact h.trans hG
/-- 取coordA为⟨(i, j), h⟩。 -/
private def coordA {ι : Type} {n : ℕ} (i : ι) (j : ℕ) (h : j < n) : inrE fun _ : ι => n := ⟨(i, j), h⟩
section PrimeCharPCond_18
variable {p n : ℕ} [Fact p.Prime] (hn : 0 < n)
/-- 改写后证明属于smDep。 -/
private theorem coordMemPow {ι K : Type} [CommRing K] [Nontrivial K] (i : ι) :
    (X (coordA i 0 hn) : psIdl K fun _ : ι => n) ∈
      smDep p (fun _ : ι => n) K 1 ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) := by
  have e : natBd p (coordA i 0 hn) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n := by simp only [natBd, coordA]
  rw [← e]
  exact depMembership_6 _
omit [Fact p.Prime] in
/-- 改写后证明ev恒等式。 -/
private theorem coordEqCoeff {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    (z : Pt p ι S) (i : ι) :
    ev K (fun _ : ι => n) z (X (coordA i 0 hn)) = (z i).coeff 0 := by
  rw [depEqCoeff]
  rfl
/-- 以求和定义depthAux_2。 -/
private def depthAux_2 {κ : Type} [Fintype κ] {K : Type} [CommRing K] (G : MvPolynomial κ K) :
    psIdl K fun _ : κ => n :=
  ∑ α ∈ G.support, C (G.coeff α) * ∏ l, X (coordA l 0 hn) ^ α l
omit [Fact p.Prime] in
/-- 改写后证明ev恒等式。 -/
private theorem subfieldEqDerivation {κ : Type} [Fintype κ] {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (G : MvPolynomial κ K) (z : Pt p κ S) :
    ev K _ z (depthAux_2 hn G) = aeval (fun l => (z l).coeff 0) G := by
  rw [aeval_def, eval₂_eq']
  simp only [depthAux_2, map_sum, map_mul, map_prod, map_pow, powerSeriesEqAeval, coordEqCoeff]
/-- 改写后证明属于smDep。 -/
private theorem depthMembership {κ : Type} [Fintype κ] {K : Type} [CommRing K] [Nontrivial K]
    (G : MvPolynomial κ K) (d : ℕ) (hG : G.totalDegree ≤ d) :
    depthAux_2 hn G ^ p ^ (n - 1) ∈ smDep p (fun _ : κ => n) K 1 d := by
  have h1 : depthAux_2 hn G ∈
      smDep p (fun _ : κ => n) K 1 (d * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) := by
    refine Submodule.sum_mem _ fun α hα => ?_
    rw [C_mul']
    refine Submodule.smul_mem _ _ (depBound (prodMemDep_3 Finset.univ
      (fun l => X (coordA l 0 hn)) (fun _ => (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) (fun l => α l)
      fun l _ => coordMemPow hn l) ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast sumLeD hG hα) (by positivity)
  refine depBound (powDep h1 (p ^ (n - 1))) (le_of_eq ?_)
  rw [mul_comm (d : ℝ), ← mul_assoc, powEqOne_12 hn, one_mul]
/-- 以求和定义polynomialMvPoly_35。 -/
private def polynomialMvPoly_35 {Φ ζ : Type} [Fintype Φ] {K : Type} [CommRing K] (d : ℕ)
    (G : MvPolynomial Φ K) :
    psIdl K fun _ : ζ ⊕ Option Φ => n :=
  ∑ α ∈ G.support, C (G.coeff α) * (∏ l, X (coordA (.inr (some l)) 0 hn) ^ α l) *
    X (coordA (.inr none) 0 hn) ^ (d - ∑ l, α l)
omit [Fact p.Prime] in
/-- 化简后证明ev恒等式。 -/
private theorem supportAlgebraMap {Φ ζ : Type} [Fintype Φ] {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (d : ℕ) (G : MvPolynomial Φ K) (z : Pt p (ζ ⊕ Option Φ) S) :
    ev K _ z (polynomialMvPoly_35 (ζ := ζ) hn d G) = ∑ α ∈ G.support, algebraMap K S (G.coeff α) *
      (∏ l, (z (.inr (some l))).coeff 0 ^ α l) * (z (.inr none)).coeff 0 ^ (d - ∑ l, α l) := by
  simp only [polynomialMvPoly_35, map_sum, map_mul, map_prod, map_pow, powerSeriesEqAeval, coordEqCoeff]
/-- 整理多项式得属于smDep。 -/
private theorem submodSumMem {Φ ζ : Type} [Fintype Φ] {K : Type} [CommRing K]
    [Nontrivial K] (d : ℕ) (G : MvPolynomial Φ K) (hG : G.totalDegree ≤ d) :
    polynomialMvPoly_35 (ζ := ζ) hn d G ^ p ^ (n - 1) ∈ smDep p (fun _ : ζ ⊕ Option Φ => n) K 1 d := by
  have h1 : polynomialMvPoly_35 (ζ := ζ) hn d G ∈
      smDep p (fun _ : ζ ⊕ Option Φ => n) K 1 (d * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) := by
    refine Submodule.sum_mem _ fun α hα => ?_
    have hs := sumLeD hG hα
    have hP := prodMemDep_3 (p := p) Finset.univ
      (fun l => (X (coordA (ι := ζ ⊕ Option Φ) (.inr (some l)) 0 hn) :
        psIdl K fun _ : ζ ⊕ Option Φ => n))
      (fun _ => (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) (fun l => α l)
      fun l _ => coordMemPow (p := p) hn _
    have hX := powDep (coordMemPow (p := p) (K := K) (ι := ζ ⊕ Option Φ) hn (.inr none))
      (d - ∑ l, α l)
    have hdimLe_2 := mulDep hP hX
    rw [mul_assoc, C_mul']
    refine Submodule.smul_mem _ _ (depBound hdimLe_2 (le_of_eq ?_))
    have e : ((d - ∑ l, α l : ℕ) : ℝ) = d - ∑ l, (α l : ℝ) := by
      rw [Nat.cast_sub hs]
      push_cast
      ring
    rw [e, ← Finset.sum_mul]
    ring
  refine depBound (powDep h1 (p ^ (n - 1))) (le_of_eq ?_)
  rw [mul_comm (d : ℝ), ← mul_assoc, powEqOne_12 hn, one_mul]
end PrimeCharPCond_18
/-- 整理多项式得属于G.support。 -/
private theorem supportEqAeval {Φ K S : Type} [Fintype Φ] [CommRing K] [CommRing S] [Algebra K S]
    (G : MvPolynomial Φ K) (d : ℕ) (hG : G.totalDegree ≤ d) (x : Φ → S) (a t : S)
    (hat : a * t = 1) :
    a ^ d * ∑ α ∈ G.support,
      algebraMap K S (G.coeff α) * (∏ l, (x l * t) ^ α l) * t ^ (d - ∑ l, α l) = aeval x G := by
  rw [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hs := sumLeD hG hα
  have ht : t ^ (∑ l, α l) * t ^ (d - ∑ l, α l) = t ^ d := by rw [← pow_add, Nat.add_sub_cancel' hs]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  calc _ = algebraMap K S (G.coeff α) * (∏ l, x l ^ α l) *
        (t ^ (∑ l, α l) * t ^ (d - ∑ l, α l)) * a ^ d := by ring
    _ = _ := by rw [ht, mul_assoc _ (t ^ d), ← mul_pow, mul_comm t a, hat, one_pow, mul_one]
/-- 逐点定义bindElimInr。 -/
private def bindElimInr {ζ Φ : Type} {n : ℕ} (K : Type) [CommRing K] (R : psIdl K fun _ : ζ => n) :
    psIdl K fun _ : ζ ⊕ Option Φ => n :=
  bind₁ (fun w : inrE (fun _ : ζ => n) => X (coordA (.inl w.1.1) w.1.2 w.2)) R
/-- 逐点验证ev恒等式。 -/
private theorem inlAeval_2 {ζ Φ : Type} {p n : ℕ} {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (z : Pt p (ζ ⊕ Option Φ) S) (R : psIdl K fun _ : ζ => n) :
    ev K _ z (bindElimInr (Φ := Φ) K R) = ev K _ (fun i => z (.inl i)) R := by
  change aeval _ (bind₁ _ R) = aeval _ R
  rw [aeval_bind₁]
  congr 2
  funext w
  exact aeval_X _ _
/-- 改写后证明属于smDep。 -/
private theorem bindMembershipCoord {ζ Φ : Type} {p n : ℕ} [Fact p.Prime] {K : Type} [CommRing K]
    [Nontrivial K] {γ : ℝ} {R : psIdl K fun _ : ζ => n} (hR : R ∈ smDep p _ K 1 γ) :
    bindElimInr (Φ := Φ) K R ∈ smDep p (fun _ : ζ ⊕ Option Φ => n) K 1 γ := by
  refine bindMembership _ (fun w => ?_) hR
  have e : natBd p (coordA (ι := ζ ⊕ Option Φ) (n := n) (.inl w.1.1) w.1.2 w.2) = natBd p w := by
    simp only [natBd, coordA]
  rw [← e]
  exact depMembership_6 _
section diffAux_2
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : WittVectorData Φ η ψ ζ)
/-- 以乘积定义emptyAux_2。 -/
private def emptyAux_2 {R : Type} [CommRing R] (y : Φ ⊕ η ⊕ η → R) (e : η → ℤ) : R :=
  ∏ j, y (.inr (.inl j)) ^ (e j).toNat * y (.inr (.inr j)) ^ (-e j).toNat
/-- 由inl构造inlEmpty。 -/
private def inlEmpty {R : Type} [CommRing R] (y : Φ ⊕ η ⊕ η → R) (μ : Φ × (η → ℤ)) : R :=
  y (.inl μ.1) * emptyAux_2 y μ.2
/-- 用幂运算定义inlEmptyInl。 -/
private def inlEmptyInl {R : Type} [CommRing R] (b D : ℕ) (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) : R :=
  inlEmpty y (𝒞.β f.1) ^ b * y (.inl f.2) ^ D
/-- 逐点定义elimInlEmpty。 -/
private def elimInlEmpty {R : Type} [CommRing R] (inv : Φ → Φ) (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) :
    ζ ⊕ Option Φ → R :=
  Sum.elim (fun i => (𝒞.z f.1 i).elim 0 (inlEmpty y)) fun o =>
    o.elim 1 (fun l => y (.inl l)) * y (.inl (inv f.2))
/-- 化简后证明emptyAux_2恒等式。 -/
private theorem emptyEq_8 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (y : Φ ⊕ η ⊕ η → R) (e : η → ℤ) : φ (emptyAux_2 y e) = emptyAux_2 (fun l => φ (y l)) e := by
  simp only [emptyAux_2, map_prod, map_mul, map_pow]
/-- 化简后证明inlEmpty恒等式。 -/
private theorem inlEmptyEq {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (y : Φ ⊕ η ⊕ η → R) (μ : Φ × (η → ℤ)) : φ (inlEmpty y μ) = inlEmpty (fun l => φ (y l)) μ := by
  simp only [inlEmpty, map_mul, emptyEq_8]
/-- 化简后证明inlEmptyInl恒等式。 -/
private theorem mapMulMapPowGt {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (b D : ℕ)
    (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) :
    φ (inlEmptyInl 𝒞 b D y f) = inlEmptyInl 𝒞 b D (fun l => φ (y l)) f := by
  simp only [inlEmptyInl, map_mul, map_pow, inlEmptyEq]
/-- 化简后证明elimInlEmpty恒等式。 -/
private theorem arithmeticGt_9 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (inv : Φ → Φ)
    (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) (i : ζ ⊕ Option Φ) :
    φ (elimInlEmpty 𝒞 inv y f i) = elimInlEmpty 𝒞 inv (fun l => φ (y l)) f i := by
  rcases i with i | (_ | l)
  · cases h : 𝒞.z f.1 i <;> simp [elimInlEmpty, h, inlEmptyEq]
  · simp [elimInlEmpty]
  · simp [elimInlEmpty]
/-- 改写后证明emptyAux_2恒等式。 -/
private theorem emptyEqProd {W : Type} [CommRing W] (v : Φ → W) (u : η → Wˣ) (e : η → ℤ) :
    emptyAux_2 (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) e =
      ((∏ j, u j ^ e j : Wˣ) : W) := by
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Sum.elim_inr, Sum.elim_inl]
  conv_rhs => rw [← Int.toNat_sub_toNat_neg (e j)]
  rw [zpow_sub, zpow_natCast, zpow_natCast, ← inv_pow, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val]
/-- 化简后证明inlEmptyInl恒等式。 -/
private theorem elimEqMvPoly {W : Type} [CommRing W] (b D : ℕ) (v : Φ → W) (u : η → Wˣ)
    (f : ψ × Φ) :
    inlEmptyInl 𝒞 b D (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) f =
      𝒞.mvPolyAux_81 b D v u f := by
  simp only [inlEmptyInl, inlEmpty, emptyEqProd, Sum.elim_inl, WittVectorData.mvPolyAux_81, WittVectorData.mvP4,
    wittVector_13]
/-- 逐点验证elimInlEmpty恒等式。 -/
private theorem elimEq_38 {W : Type} [CommRing W] (inv : Φ → Φ) (v : Φ → W) (u : η → Wˣ)
    (f : ψ × Φ) :
    elimInlEmpty 𝒞 inv (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) f =
      𝒞.elimEvalEq inv v u f := by
  have hm : inlEmpty (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) =
      wittVector_13 v u :=
    funext fun μ => by simp only [inlEmpty, emptyEqProd, Sum.elim_inl, wittVector_13]
  funext i
  rcases i with i | o
  · simp only [elimInlEmpty, WittVectorData.elimEvalEq, WittVectorData.evalE2, Sum.elim_inl, hm]
  · simp only [elimInlEmpty, WittVectorData.elimEvalEq, Sum.elim_inr, Sum.elim_inl]
end diffAux_2
/-- 改写后证明AevalCond_2。 -/
private theorem wittVectorGt {γ A B : Type} [CommRing A] [CommRing B]
    {I : Ideal (MvPolynomial γ ℤ)} (φ : A →+* B) {c : γ → A} (hc : AevalCond_2 I c) :
    AevalCond_2 I fun g => φ (c g) := by
  intro g hg
  have e := comp_aeval_apply (f := c) φ.toIntAlgHom g
  rw [hc g hg, map_zero] at e
  exact e.symm
/-- 改写后证明系数为一。 -/
private theorem coeffEqOne_7 {γ Φ : Type} {s : ℕ} {𝓜 : BinGauss γ s Φ Unit}
    {I : Ideal (MvPolynomial γ ℤ)} (hM : AevalCondIsUnitCond 𝓜 I) {p : ℕ} [Fact p.Prime]
    {c : γ → WittVector p (PFC p)} (hc : AevalCond_2 I c) {S : Type} [CommRing S] [Algebra (PFC p) S]
    {T : Pt p (Fin s) S} {Θ : WittVector p S} {v : Pt p Φ S} (h : IsPointWittVectorCond 𝓜 p c T Θ v) (l : Φ) :
    (v l).coeff 0 * (v (𝓜.inv l)).coeff 0 = 1 := by
  have e := (hM (WittVector p S) _ T Θ v
    (wittVectorGt (WittVector.map (algebraMap (PFC p) S)) hc) h.1 h.2.1 h.2.2).2.1 l
  rw [← WittVector.mul_coeff_zero, e, WittVector.one_coeff_zero]
/-- 化简后证明系数恒等式。 -/
private theorem coeffEq_106 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
    (x y : WittVector p S) (b D : ℕ) : (x ^ b * y ^ D).coeff 0 = x.coeff 0 ^ b * y.coeff 0 ^ D := by
  simp only [← WittVector.constantCoeff_apply, map_mul, map_pow]
/-- 化简后证明系数恒等式。 -/
private theorem coeffEq_84 {p n : ℕ} [Fact p.Prime] (hn : 0 < n) {S : Type}
    [CommRing S] {x y : WittVector p S} (h : WittVector.truncate n x = WittVector.truncate n y) :
    x.coeff 0 = y.coeff 0 := by
  have := congrArg (fun t => TruncatedWittVector.coeff ⟨0, hn⟩ t) h
  simpa [WittVector.coeff_truncate] using this
/-- 用反证法证明WittVectorCond_5。 -/
theorem hCompSubring : WittVectorCond_5 := by
  intro hComp hGNotMemIdeal γ Φ η ψ ζ _ _ _ s 𝓜 I 𝒞 n g k b hV hn p _ c hc hBallMem3
  classical
  obtain ⟨m, hSubringHComp, hF, hA, srAux7, carrier19, vr, Γ, hrep, hcov⟩ := hComp γ Φ s 𝓜 I n g hV hn p c hc
  have hM : AevalCondIsUnitCond 𝓜 I := hV.1
  have hq0Aux : p ^ (n - 1) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  unfold InjectiveAlgeCond at hBallMem3
  choose Q hQ using fun i => hBallMem3 (hSubringHComp i) (srAux7 i) (carrier19 i) (vr i) (hrep i).1 (hrep i).2.1
  choose R hR using fun i f => (hQ i).2.2 f
  let P : MatCoeffCarrier (PFC p) n Φ := ∑ j, depthAux_2 hn (Γ j) ^ p ^ (n - 1) * Q j ^ b
  let subalgebraEnd_3 : ψ × Φ → psIdl (PFC p) fun _ : ζ ⊕ Option Φ => n := fun f =>
    ∑ j, polynomialMvPoly_35 (ζ := ζ) hn (2 * g) (Γ j) ^ p ^ (n - 1) *
      bindElimInr (Φ := Φ) (PFC p) (R j f.1) ^ b
  have hPdeg : P ∈ smDep p (fun _ : Φ => n) (PFC p) 1 ((b * k + 2 * g : ℕ) : ℝ) :=
    Submodule.sum_mem _ fun j _ => depBound (mulDep
      (depthMembership hn (Γ j) (2 * g) (hrep j).2.2.1) (powDep (hQ j).1 b))
      (le_of_eq (by push_cast; ring))
  have hDegLeMul : ∀ f, subalgebraEnd_3 f ∈
      smDep p (fun _ : ζ ⊕ Option Φ => n) (PFC p) 1 ((b * k + 2 * g : ℕ) : ℝ) := fun f =>
    Submodule.sum_mem _ fun j _ => depBound (mulDep
      (submodSumMem hn (2 * g) (Γ j) (hrep j).2.2.1)
      (powDep (bindMembershipCoord (hR j f.1).1) b)) (le_of_eq (by push_cast; ring))
  have hPolyEq_11 : ∀ {S : Type} [CommRing S] [Algebra (PFC p) S] (v : Pt p Φ S), ev (PFC p) _ v P =
      ∑ j, aeval (fun l => (v l).coeff 0) (Γ j) ^ p ^ (n - 1) * ev (PFC p) _ v (Q j) ^ b := by
    intro S _ _ v
    simp only [P, map_sum, map_mul, map_pow, subfieldEqDerivation]
  have hSubfieldEq_13 : ∀ i, ev (PFC p) _ (vr i) P =
      aeval (fun l => (vr i l).coeff 0) (Γ i) ^ p ^ (n - 1) * ev (PFC p) _ (vr i) (Q i) ^ b := by
    intro i
    rw [hPolyEq_11, Finset.sum_eq_single i]
    · intro j _ hj
      have h0 : aeval (fun l => (vr i l).coeff 0) (Γ j) = 0 := by
        by_contra h
        exact hj (((hrep j).2.2.2 i).1 h)
      rw [h0, zero_pow hq0Aux, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hSubfieldDistinct : ∀ i, ev (PFC p) _ (vr i) P ≠ 0 := fun i => by
    rw [hSubfieldEq_13]
    exact mul_ne_zero (pow_ne_zero _ (((hrep i).2.2.2 i).2 rfl)) (pow_ne_zero _ (hQ i).2.1)
  have htrAux : ∀ (Ω' : Type) [Field Ω'] [Algebra (PFC p) Ω'] (v' : Pt p Φ Ω') (i : Fin m)
      (χ : hSubringHComp i →ₐ[PFC p] Ω'), (∀ f, ∀ j < n, χ ((vr i f).coeff j) = (v' f).coeff j) →
      ∀ l, WittVector.truncate n (WittVector.map (χ : hSubringHComp i →+* Ω') (vr i l)) =
        WittVector.truncate n (v' l) := by
    intro Ω' _ _ v' i χ hχ l
    refine TruncatedWittVector.ext fun j => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
    exact hχ l j j.2
  have hPNeBot : InjectiveCond_3 𝓜 p n c P := by
    intro Ω' _ _ T' carrierA v' hW hinj
    obtain ⟨i, χ, hχ⟩ := hcov Ω' T' carrierA v' hW hinj
    have hz : ev (PFC p) (fun _ : Φ => n) (Pt.map (χ : hSubringHComp i →+* Ω') (vr i)) = ev (PFC p) _ v' :=
      evalId5L fun l => htrAux Ω' v' i χ hχ l
    rw [← hz, ← sfE]
    exact (map_ne_zero_iff χ (RingHom.injective (χ : hSubringHComp i →+* Ω'))).2 (hSubfieldDistinct i)
  let U := aevalId p (fun _ : Φ ⊕ η ⊕ η => n) (PFC p)
  let Diff : ψ × Φ → MatCoeffCarrier (PFC p) n (Φ ⊕ η ⊕ η) := fun f =>
    ev (PFC p) (fun _ : Φ => n) (fun l => U (.inl l)) P -
      (inlEmptyInl 𝒞 b (2 * g) U f).coeff 0 ^ p ^ (n - 1) * ev (PFC p) _ (elimInlEmpty 𝒞 𝓜.inv U f) (subalgebraEnd_3 f)
  have dvdTrans_3 : ∀ f {S : Type} [CommRing S] [Algebra (PFC p) S] (x : Pt p (Φ ⊕ η ⊕ η) S),
      ev (PFC p) _ x (Diff f) = ev (PFC p) _ (fun l => x (.inl l)) P -
        (inlEmptyInl 𝒞 b (2 * g) x f).coeff 0 ^ p ^ (n - 1) *
          ev (PFC p) _ (elimInlEmpty 𝒞 𝓜.inv x f) (subalgebraEnd_3 f) := by
    intro f S _ _ x
    set φ := ev (PFC p) (fun _ : Φ ⊕ η ⊕ η => n) x with hφ
    have hU : ∀ l, WittVector.truncate n
        (WittVector.map (φ : MatCoeffCarrier (PFC p) n (Φ ⊕ η ⊕ η) →+* S) (U l)) = WittVector.truncate n (x l) :=
      fun l => wittVecE2 (dep := fun _ : Φ ⊕ η ⊕ η => n) (K := PFC p) x l
    have h1 : φ (ev (PFC p) (fun _ : Φ => n) (fun l => U (.inl l)) P) =
        ev (PFC p) _ (fun l => x (.inl l)) P := by
      rw [sfE]
      exact DFunLike.congr_fun (evalId5L fun l => hU (.inl l)) P
    have h2 : φ ((inlEmptyInl 𝒞 b (2 * g) U f).coeff 0) = (inlEmptyInl 𝒞 b (2 * g) x f).coeff 0 := by
      have e1 := WittVector.map_coeff (φ : MatCoeffCarrier (PFC p) n (Φ ⊕ η ⊕ η) →+* S)
        (inlEmptyInl 𝒞 b (2 * g) U f) 0
      rw [RingHom.coe_coe] at e1
      rw [← e1, mapMulMapPowGt]
      refine coeffEq_84 hn ?_
      rw [mapMulMapPowGt 𝒞 (WittVector.truncate n), mapMulMapPowGt 𝒞 (WittVector.truncate n)]
      simp only [hU]
    have h3 : φ (ev (PFC p) _ (elimInlEmpty 𝒞 𝓜.inv U f) (subalgebraEnd_3 f)) =
        ev (PFC p) _ (elimInlEmpty 𝒞 𝓜.inv x f) (subalgebraEnd_3 f) := by
      rw [sfE]
      refine DFunLike.congr_fun (evalId5L fun i => ?_) (subalgebraEnd_3 f)
      change WittVector.truncate n (WittVector.map _ (elimInlEmpty 𝒞 𝓜.inv U f i)) = _
      rw [arithmeticGt_9, arithmeticGt_9 𝒞 (WittVector.truncate n),
        arithmeticGt_9 𝒞 (WittVector.truncate n)]
      simp only [hU]
    simp only [Diff, map_sub, map_mul, map_pow, h1, h2, h3]
  refine ⟨P, hPdeg, hPNeBot, fun f => ⟨subalgebraEnd_3 f, hDegLeMul f, ?_⟩⟩
  intro S _ _ T Θ v u hW
  have hgen : ∀ (Ω' : Type) [Field Ω'] [Algebra (PFC p) Ω'] T' carrierA (v' : Pt p Φ Ω')
      (u' : η → (WittVector p Ω')ˣ), IsPointWittVectorCond 𝓜 p c T' carrierA v' →
      Function.Injective (ev (PFC p) (fun _ : Fin s => n) T') → ev (PFC p) _ (Sum.elim v'
        (Sum.elim (fun j => u' j) fun j => ((u' j)⁻¹ : (WittVector p Ω')ˣ))) (Diff f) = 0 := by
    intro Ω' _ _ T' carrierA v' u' hW' hinj
    obtain ⟨i, χ, hχ⟩ := hcov Ω' T' carrierA v' hW' hinj
    let _ : Algebra (hSubringHComp i) Ω' := (χ : hSubringHComp i →+* Ω').toAlgebra
    have : IsScalarTower (PFC p) (hSubringHComp i) Ω' :=
      IsScalarTower.of_algebraMap_eq fun a => (χ.commutes a).symm
    have hx : ev (PFC p) (fun _ : Φ ⊕ η ⊕ η => n) (Sum.elim v'
        (Sum.elim (fun j => (u' j : WittVector p Ω')) fun j => ((u' j)⁻¹ : (WittVector p Ω')ˣ))) =
        ev (PFC p) _ (Sum.elim (Pt.map (algebraMap (hSubringHComp i) Ω') (vr i)) (Sum.elim
          (fun j => (u' j : WittVector p Ω')) fun j => ((u' j)⁻¹ : (WittVector p Ω')ˣ))) := by
      refine evalId5L fun l => ?_
      rcases l with l | l
      · exact (htrAux Ω' v' i χ hχ l).symm
      · rfl
    rw [hx, dvdTrans_3, sub_eq_zero, elimEqMvPoly, elimEq_38]
    simp only [Sum.elim_inl]
    have hAlgebraMapEq_98 : ∀ l, (Pt.map (algebraMap (hSubringHComp i) Ω') (vr i) l).coeff 0 =
        algebraMap (hSubringHComp i) Ω' ((vr i l).coeff 0) := fun l => WittVector.map_coeff _ _ _
    have hinv : (Pt.map (algebraMap (hSubringHComp i) Ω') (vr i) f.2).coeff 0 *
        (Pt.map (algebraMap (hSubringHComp i) Ω') (vr i) (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [hAlgebraMapEq_98, hAlgebraMapEq_98, ← map_mul, coeffEqOne_7 hM hc (hrep i).1, map_one]
    have hΓ : ∀ j, aeval (fun l => (Pt.map (algebraMap (hSubringHComp i) Ω') (vr i) l).coeff 0) (Γ j) =
        algebraMap (hSubringHComp i) Ω' (aeval (fun l => (vr i l).coeff 0) (Γ j)) := fun j => by
      simp only [hAlgebraMapEq_98]
      exact aeval_algebraMap_apply Ω' (fun l => (vr i l).coeff 0) (Γ j)
    rw [hPolyEq_11, WittVectorData.mvPolyAux_81, coeffEq_106]
    simp only [subalgebraEnd_3, map_sum, map_mul, map_pow, supportAlgebraMap, inlAeval_2, Finset.mul_sum,
      WittVectorData.elimEvalEq, Sum.elim_inr, Sum.elim_inl, Option.elim, WittVector.mul_coeff_zero, one_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show ∀ (a y H R : Ω'), (a ^ b * y ^ (2 * g)) ^ p ^ (n - 1) * (H ^ p ^ (n - 1) * R ^ b) =
        (y ^ (2 * g) * H) ^ p ^ (n - 1) * (a ^ p ^ (n - 1) * R) ^ b from fun a y H R => by ring,
      supportEqAeval (Γ j) (2 * g) (hrep j).2.2.1 _ _ _ hinv]
    by_cases hj : j = i
    · subst hj
      have e : ev (PFC p) _ (Pt.map (algebraMap (hSubringHComp j) Ω') (vr j)) (Q j) =
          algebraMap (hSubringHComp j) Ω' (ev (PFC p) _ (vr j) (Q j)) :=
        (sfE (IsScalarTower.toAlgHom (PFC p) (hSubringHComp j) Ω') (vr j) (Q j)).symm
      rw [e, (hR j f.1).2 Ω' u', mvPolyIteratedPreimage]
    · have h0 : aeval (fun l => (vr i l).coeff 0) (Γ j) = 0 := by
        by_contra h
        exact hj (((hrep j).2.2.2 i).1 h)
      rw [hΓ j, h0, map_zero, zero_pow hq0Aux, zero_mul, zero_mul]
  have hz := hGNotMemIdeal γ Φ η s 𝓜 I hM p n c (Diff f) hc hn hgen S T Θ v u hW
  rw [dvdTrans_3, sub_eq_zero, elimEqMvPoly, elimEq_38] at hz
  simp only [Sum.elim_inl] at hz
  rw [mvPolyIteratedPreimage]
  exact hz
end Arithmetic.V.SubIffFam
end
end
end
