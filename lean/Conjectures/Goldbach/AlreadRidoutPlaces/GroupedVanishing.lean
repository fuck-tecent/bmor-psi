import Mathlib
import Conjectures.Goldbach.AlreadRidoutPlaces.DerivativeElimination
import Conjectures.Goldbach.AlreadRidoutPlaces.RidoutParameters

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本文移植自 project-03，已修改。详见入口的署名及许可说明。
-/

/-! 描述来自子域的元素及其分组多项式的消失。 -/

/- P.M45959 → P.AbcPolynomialMethod.DerivativeIdealElimination.SubfieldMemSubmodule
   直接导入 P.M04309、P.M39652、P.M08473。-/
section
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 两因子的子空间包含关系可传递到它们的乘积。 原名 w439130.v447140.w364179。-/
private theorem submoduleProductMono {ι : Type} {K : Type} [Field K] {dep : ι → ℕ} {M N M' N' : Submodule K (psIdl K dep)}
    (hM : M ≤ M') (hN : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun m hm x hx => Submodule.mul_mem_mul (hM hm) (hN hx)
/-- 扩大变量集的嵌入保持第二变量提升幂与另一式的乘积。 原名 w439130.v447140.w792763。-/
theorem embedSecondPower {p : ℕ} [Fact p.Prime] {n R : ℕ} (hn : 1 ≤ n) (K : ℕ)
    (B : psIdl (ResGeo.PFC p) (commonDepth n)) :
    liftCarrierVariables p n R (grpOver p (commonDepth n) (ResGeo.PFC p) (X 1) ^ K * B) =
      grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 1) : MvPolynomial (ValueVariables R) ℤ)) ^ K *
        liftCarrierVariables p n R B := by
  have hn0Impl : 0 < n := hn
  have hu : liftCarrierVariables p n R (grpOver p (commonDepth n) (ResGeo.PFC p) (X 1)) =
      grpOver p (fun _ : ValueVariables R => n) (ResGeo.PFC p) (X (Sum.inl 1)) := by
    rw [grpOver, grpOver, aeval_X, aeval_X, FinsuppWt.aevalIdEqZero (p := p) (dep := commonDepth n) ⟨((1 : Fin 2), 0), hn0Impl⟩,
      FinsuppWt.aevalIdEqZero (p := p) (dep := fun _ : ValueVariables R => n) ⟨((Sum.inl 1 : ValueVariables R), 0), hn0Impl⟩]
    simp only [map_pow, liftCarrierVariables]
    exact congrArg (· ^ p ^ (n - 1)) (rename_X _ _)
  rw [map_mul, map_pow, hu, map_X]
/-- 为乘入第二变量幂的导数选取代表，使差属于受限关系空间。 原名 w439130.v447140.w065444。-/
theorem derivativeRepresentative (hS : homogeneousImageCondition) (hY : specializedImageCondition) (hE : derivativeImageCondition) (h6Impl : CombineLinearFactors) (h5 : DifferentiateOrder)
    {p : ℕ} [Fact p.Prime] {n d k R K g e t₀ ν : ℕ} {lam s M γ₁ : ℝ} {F : MvPolynomial (Fin 2) ℤ}
    {α β : Fin d → WittVector p (ResGeo.PFC p)} {Q : psIdl (ResGeo.PFC p) (commonDepth n)} {τ : ValueVariables R → ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hF : F.IsHomogeneous d)
    (depInProof_134 : ∀ j < n, (wittBinary p n F).coeff j = (∏ i, wittLinear p n (α i) (β i)).coeff j)
    (hprim : ∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0)
    (hind : ∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0)
    (hQ : Q ∈ smDep2 p (commonDepth n) (ResGeo.PFC p) 1 e)
    (hQMemSubfield : ∀ i, Q ∈ orderIdeal p (ResGeo.PFC p) (commonDepth n) n (wittLinear p n (α i) (β i)) ν)
    (hK : (d - 1) * (n + 2) * (t₀ + 1) ≤ K) (hk : K + e ≤ k) (aevalCoeff_5 : R * (K + e) ≤ k) (ht₀ : 3 ≤ t₀) (hlam : 0 ≤ lam) (hs : 0 ≤ s)
    (hM : 0 ≤ M) (hMdImpl : M ≤ d * (1 + s)) (hτ : ∀ l, 0 ≤ τ l) (inlInProof_57 : τ (Sum.inl 0) ≤ (1 + s) * lam)
    (hτ1 : τ (Sum.inl 1) ≤ (1 + s) * lam) (hτ2 : τ (Sum.inl 2) ≤ M * lam)
    (I : ProjH (commonDepth n)) (hI : (t₀ : ℝ) + idlEqP p 1 I ≤ ν) :
    ∃ P ∈ null p (ResGeo.PFC p) n k (specializeCarrier p n R F) τ
        (firstAndRest (lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - M))) γ₁)
        (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (groupGenerators R j f)) ^
          generatorPowers R (n - 1) K g t₀ j f) 1,
      liftCarrierVariables p n R (grpOver p (commonDepth n) (ResGeo.PFC p) (X 1) ^ K * D p (ResGeo.PFC p) I Q) - P ∈
        sm15 p (ResGeo.PFC p) n (K + e) (specializeCarrier p n R F) *
          smDep p (fun _ : ValueVariables R => n) (ResGeo.PFC p) 1 (K + e) := by
  have h0 : ∀ l, 1 ≤ commonDepth n l := fun _ => hn
  have hDegreeOfIdentity : 0 ≤ idlEqP p 1 I := degNonneg (fun _ => zero_le_one) I
  have hk' : (K : ℝ) + e ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hDl : ∀ i, D p (ResGeo.PFC p) I Q ∈
      orderIdeal p (ResGeo.PFC p) (commonDepth n) n (wittLinear p n (α i) (β i)) (t₀ : ℝ) := by
    intro i
    have := h5 p n (α i) (β i) Q ν ((ν : ℝ) - t₀) I (hQMemSubfield i) (by linarith)
    rwa [sub_sub_cancel] at this
  have hDe : D p (ResGeo.PFC p) I Q ∈ smDep2 p (commonDepth n) (ResGeo.PFC p) 1 ((e : ℝ) - idlEqP p 1 I) :=
    depMem10 I hQ
  have hA : grpOver p (commonDepth n) (ResGeo.PFC p) (X 1) ^ K * D p (ResGeo.PFC p) I Q ∈
      orderIdeal p (ResGeo.PFC p) (commonDepth n) n (wittBinary p n F) (t₀ : ℝ) := by
    rw [orderFromTruncation depInProof_134]
    have hMulLeOne_2 := h6Impl p n d t₀ α β (D p (ResGeo.PFC p) I Q) ((e : ℝ) - idlEqP p 1 I) hn hd hprim hind hDe hDl
    rw [← Nat.sub_add_cancel hK, pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ hMulLeOne_2
  have hIsIntegralIdentity : grpOver p (commonDepth n) (ResGeo.PFC p) (X 1) ^ K ∈ smDep2 p (commonDepth n) (ResGeo.PFC p) 1 (K : ℝ) := by
    rw [← map_pow]
    exact grpDep h0 (isHomogeneous_X_pow _ _)
  have hMatrixNonneg := mulDep3 hIsIntegralIdentity hDe
  obtain ⟨P, hP, hR⟩ := hS p n d (K + e) t₀ R F _ _ lam s M τ hn hd hF hMatrixNonneg (by push_cast; linarith) hA hlam hs hM
    hMdImpl hτ inlInProof_57 hτ1 hτ2
  rw [Nat.cast_add] at hP hR
  obtain ⟨hP', hSubringGtMvPolynomial⟩ := Submodule.mem_inf.1 hP
  obtain ⟨hP1, hSubmoduleMemInf⟩ := Submodule.mem_inf.1 hP'
  refine ⟨P, ?_, hR⟩
  have coneInProof_46 : P ∈ smDep p (fun _ : ValueVariables R => n) (ResGeo.PFC p) 1 (k : ℝ) :=
    depIffSupp.2 fun a ha => (depIffSupp.1 hP1 a ha).trans hk'
  have hEle : (K : ℝ) + ((e : ℝ) - idlEqP p 1 I) ≤ (K : ℝ) + e := by linarith
  have hPMemSubmoduleDep : P ∈ smDep p (fun _ : ValueVariables R => n) (ResGeo.PFC p) τ
      (lam * ((1 + s) * ((K : ℝ) + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - M))) :=
    depIffSupp.2 fun a ha => (depIffSupp.1 hSubmoduleMemInf a ha).trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (mul_le_mul_of_nonneg_left hEle (by linarith)) _) hlam)
  have realInProof_64 : liftCarrierVariables p n R (grpOver p (commonDepth n) (ResGeo.PFC p) (X 1) ^ K * D p (ResGeo.PFC p) I Q) - P ∈
      sm15 p (ResGeo.PFC p) n k (specializeCarrier p n R F) * smDep p (fun _ : ValueVariables R => n) (ResGeo.PFC p) 1 k :=
    submoduleProductMono (relationSpaceMono _ hk) (fun x hx => depIffSupp.2 fun a ha => (depIffSupp.1 hx a ha).trans hk') hR
  have hB : liftCarrierVariables p n R (D p (ResGeo.PFC p) I Q) ∈
      smDep p (fun _ : ValueVariables R => n) (ResGeo.PFC p) 1 ((k - K : ℕ) : ℝ) := by
    have hle : (e : ℝ) - idlEqP p 1 I ≤ ((k - K : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      linarith
    exact SigDep.renameSmDep (φ := originalIndex R) (fun _ => rfl)
      (depIffSupp.2 fun a ha => (depIffSupp2.1 hDe a ha).le.trans hle)
  have minimalPeriodInProof : P ∈ (Submodule.span (ResGeo.PFC p)
      {grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 3) : MvPolynomial (ValueVariables R) ℤ)) ^ K} ⊔
        sm15 p (ResGeo.PFC p) n k (specializeCarrier p n R F)) * smDep p (fun _ : ValueVariables R => n) (ResGeo.PFC p) 1 k := by
    have h1 := hY p n k R K F _ hn (by omega) hB
    rw [← embedSecondPower hn] at h1
    have h2 := sub_mem h1 (submoduleProductMono le_sup_right le_rfl realInProof_64)
    rwa [sub_sub_cancel] at h2
  have hg : ((t₀ - 2 : ℕ) : ℝ) + 1 = (t₀ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have boundedDegree_141 : P ∈ smDep p (fun _ : ValueVariables R => n) (ResGeo.PFC p) 1 ((K : ℝ) + e) ⊓
      smDep3 p (fun _ : ValueVariables R => n) (ResGeo.PFC p) (thirdVariableWeight R) (((t₀ - 2 : ℕ) : ℝ) + 1) := by
    rw [hg]
    exact Submodule.mem_inf.2 ⟨hP1, hSubringGtMvPolynomial⟩
  have naturalInProof_42 : ∀ e' : Fin R, ((e' : ℕ) + 1 : ℝ) * ((K : ℝ) + e) ≤ k := fun e' => by
    have h1 : ((e' : ℕ) + 1) * (K + e) ≤ k := (Nat.mul_le_mul_right _ e'.isLt).trans aevalCoeff_5
    exact_mod_cast h1
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨coneInProof_46, hPMemSubmoduleDep⟩,
    (Submodule.mem_iInf _).2 (Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun e' => ?_⟩)⟩)
  · exact submoduleProductMono le_sup_left le_rfl minimalPeriodInProof
  · have hU : grpOver p (fun _ : ValueVariables R => n) (ResGeo.PFC p)
        (MvPolynomial.map (Int.castRingHom _) (groupGenerators R 0 (Sum.inl 1))) ^
          generatorPowers R (n - 1) K g t₀ 0 (Sum.inl 1) = 1 := pow_zero _
    have h1 := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self
      (1 : psIdl (ResGeo.PFC p) fun _ : ValueVariables R => n)) coneInProof_46
    rw [one_mul] at h1
    simp only [hU]
    exact submoduleProductMono (le_sup_left.trans le_sup_left) le_rfl h1
  · exact submoduleProductMono le_sup_left le_rfl (hE p n k R F (t₀ - 2) e' _ P hn (naturalInProof_42 e') boundedDegree_141)
end Arithmetic.Roth
end
end

/- P.M69462 → P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOverMemNull2
   直接导入 P.M04309、P.M39652、P.M58801、P.M08473。-/
section
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 分别扩大两个子空间得到乘积空间的包含关系。 原名 w439130.v447140.w364179。-/
private theorem weightedProductMono {ι : Type} {K : Type} [Field K] {dep : ι → ℕ} {M N M' N' : Submodule K (psIdl K dep)}
    (hM : M ≤ M') (hN : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun m hm x hx => Submodule.mul_mem_mul (hM hm) (hN hx)
set_option maxHeartbeats 900000 in
/-- 用二元幂恒等式证明提升式属于第二阶段消失空间。 原名 w439130.v447140.w791656。-/
theorem liftedFormInNull (hB : BinaryPowerIdentity) {p : ℕ} [Fact p.Prime] {n k R K e H δ t₀ : ℕ}
    {c lam s γ₀ : ℝ} {F : MvPolynomial (Fin 2) ℤ} {Q : psIdl (ResGeo.PFC p) (commonDepth n)}
    {f : MvPolynomial (Fin 2) (ResGeo.PFC p)} {τ : ValueVariables R → ℝ} (hn : 1 ≤ n) (rEqZero : f ≠ 0)
    (hf : f.IsHomogeneous δ) (hδ : δ + K ≤ H) (hk : 5 * H + e ≤ k) (hQ : Q ∈ smDep2 p (commonDepth n) (ResGeo.PFC p) 1 e)
    (valuationSubringInProof_116 : grpOver p (commonDepth n) (ResGeo.PFC p) f ∈ idealDep p c Q)
    (h0 : ∀ I : ProjH (commonDepth n), idlEqP p 1 I ≤ c →
      ∃ P ∈ null p (ResGeo.PFC p) n k (specializeCarrier p n R F) τ (firstAndRest γ₀ (lam * (4 * H * (1 + s))))
          (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (groupGenerators R j f)) ^
            generatorPowers R (n - 1) K (3 * H) t₀ j f) 1,
        liftCarrierVariables p n R (grpOver p (commonDepth n) (ResGeo.PFC p) (X 1) ^ K * D p (ResGeo.PFC p) I Q) - P ∈
          sm15 p (ResGeo.PFC p) n (K + e) (specializeCarrier p n R F) *
            smDep p (fun _ : ValueVariables R => n) (ResGeo.PFC p) 1 (K + e))
    (inlInProof_57 : τ (Sum.inl 0) ≤ (1 + s) * lam) (hτ1 : τ (Sum.inl 1) ≤ (1 + s) * lam) :
    grpOver p (fun _ : ValueVariables R => n) (ResGeo.PFC p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) ∈
      null p (ResGeo.PFC p) n k (specializeCarrier p n R F) τ (firstAndRest γ₀ (lam * (4 * H * (1 + s))))
        (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (groupGenerators R j f)) ^
          generatorPowers R (n - 1) K (3 * H) t₀ j f) 2 := by
  have hValueEqZero_15 : (5 * H + e : ℝ) ≤ k := by exact_mod_cast hk
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hn0Impl : 0 < n := hn
  have hGrpOverMembership_2 : ∀ l : ValueVariables R, grpOver p (fun _ : ValueVariables R => n) (ResGeo.PFC p) (X l) =
      X (⟨(l, 0), hn0Impl⟩ : inrE fun _ : ValueVariables R => n) ^ p ^ (n - 1) := fun l => by
    rw [grpOver, aeval_X, FinsuppWt.aevalIdEqZero (p := p) (dep := fun _ : ValueVariables R => n) ⟨(l, 0), hn0Impl⟩]
    rfl
  have hEqImpl : ∀ ω : ValueVariables R → ℝ,
      grpOver p (fun _ : ValueVariables R => n) (ResGeo.PFC p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) ∈
        smDep2 p (fun _ : ValueVariables R => n) (ResGeo.PFC p) ω (((2 * H : ℕ) : ℝ) * (ω (Sum.inl 0) + ω (Sum.inl 1))) :=
    fun ω => by
      rw [map_mul]
      exact powDep2 (mulDep3 (liftedVariableWeight ω (l := Sum.inl 0) hn) (liftedVariableWeight ω (l := Sum.inl 1) hn)) _
  have hembImpl : ∀ g : MvPolynomial (Fin 2) (ResGeo.PFC p), liftCarrierVariables p n R (grpOver p (commonDepth n) (ResGeo.PFC p) g) =
      grpOver p (fun _ : ValueVariables R => n) (ResGeo.PFC p) (rename (originalIndex R) g) := fun g => by
    have h : (liftCarrierVariables p n R).comp (grpOver p (commonDepth n) (ResGeo.PFC p)) =
        (grpOver p (fun _ : ValueVariables R => n) (ResGeo.PFC p)).comp (rename (originalIndex R)) := by
      refine algHom_ext fun i => ?_
      rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, hGrpOverMembership_2,
        grpOver, aeval_X, FinsuppWt.aevalIdEqZero (p := p) (dep := commonDepth n) ⟨(i, 0), hn0Impl⟩, map_pow, liftCarrierVariables]
      exact congrArg (· ^ p ^ (n - 1)) (rename_X _ _)
    exact DFunLike.congr_fun h g
  have hPMemSubmoduleDep_3 : ∀ {γ : ℝ} {P : psIdl (ResGeo.PFC p) (commonDepth n)}, P ∈ smDep p (commonDepth n) (ResGeo.PFC p) 1 γ →
      liftCarrierVariables p n R P ∈ smDep p (fun _ : ValueVariables R => n) (ResGeo.PFC p) 1 γ := fun hP =>
    SigDep.renameSmDep (φ := originalIndex R) (fun _ => rfl) hP
  have hmono : ∀ {γ γ' : ℝ} {P : psIdl (ResGeo.PFC p) fun _ : ValueVariables R => n}, γ ≤ γ' →
      P ∈ smDep p (fun _ : ValueVariables R => n) (ResGeo.PFC p) 1 γ →
      P ∈ smDep p (fun _ : ValueVariables R => n) (ResGeo.PFC p) 1 γ' := fun h hP =>
    depIffSupp.2 fun a ha => (depIffSupp.1 hP a ha).trans h
  have core : ∀ a : MvPolynomial (Fin 2) (ResGeo.PFC p), a.totalDegree ≤ 4 * H →
      liftCarrierVariables p n R (grpOver p (commonDepth n) (ResGeo.PFC p) (a * (X 1 ^ (H - δ) * f))) ∈
        (sm15 p (ResGeo.PFC p) n k (specializeCarrier p n R F) ⊔
          null p (ResGeo.PFC p) n k (specializeCarrier p n R F) τ (firstAndRest γ₀ (lam * (4 * H * (1 + s))))
            (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (groupGenerators R j f)) ^
              generatorPowers R (n - 1) K (3 * H) t₀ j f) 1) *
          smDep p (fun _ : ValueVariables R => n) (ResGeo.PFC p) 1 k := by
    intro a ha
    have hfe : grpOver p (commonDepth n) (ResGeo.PFC p) f ∈ smDep2 p (commonDepth n) (ResGeo.PFC p) 1 δ :=
      grpDep (fun _ => hn) hf
    have hspanImpl := rMemSm hQ hfe valuationSubringInProof_116
    set c₀ := grpOver p (commonDepth n) (ResGeo.PFC p) (X 1 ^ (H - δ) * a) with hc₀
    have heq : grpOver p (commonDepth n) (ResGeo.PFC p) (a * (X 1 ^ (H - δ) * f)) =
        c₀ * grpOver p (commonDepth n) (ResGeo.PFC p) f := by
      rw [hc₀, ← map_mul, ← mul_assoc a, mul_comm a]
    rw [heq]
    generalize grpOver p (commonDepth n) (ResGeo.PFC p) f = B at hspanImpl ⊢
    induction hspanImpl using Submodule.span_induction with
    | zero => rw [mul_zero, map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mul_add c₀, map_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [mul_smul_comm, map_smul]; exact Submodule.smul_mem _ r hx
    | mem x hx =>
      obtain ⟨I, hI, A, hA, rfl⟩ := hx
      obtain ⟨P, hP, hR⟩ := h0 I hI
      set C := liftCarrierVariables p n R (grpOver p (commonDepth n) (ResGeo.PFC p) (X 1 ^ (H - δ - K) * a) * A) with hC
      have hpowImpl : (X 1 : MvPolynomial (Fin 2) (ResGeo.PFC p)) ^ (H - δ) = X 1 ^ K * X 1 ^ (H - δ - K) := by
        rw [← pow_add, Nat.add_sub_of_le (show K ≤ H - δ by omega)]
      have hsplit : liftCarrierVariables p n R (c₀ * (D p (ResGeo.PFC p) I Q * A)) =
          liftCarrierVariables p n R (grpOver p (commonDepth n) (ResGeo.PFC p) (X 1) ^ K * D p (ResGeo.PFC p) I Q) * C := by
        rw [hC, ← map_mul (liftCarrierVariables p n R), hc₀, hpowImpl]
        apply congrArg (liftCarrierVariables p n R)
        simp only [map_mul, map_pow]
        ac_rfl
      have connectedComponentInInProof_2 : C ∈ smDep p (fun _ : ValueVariables R => n) (ResGeo.PFC p) 1 ((5 * H - K : ℕ) : ℝ) := by
        refine hPMemSubmoduleDep_3 (depIffSupp.2 fun b hb => (depIffSupp.1 (mulDep (liftByDegree (fun _ => hn)
          (m := H - δ - K + 4 * H) ?_) hA) b hb).trans ?_)
        · exact (totalDegree_mul _ _).trans (add_le_add (totalDegree_X_pow _ _).le ha)
        · rw [← Nat.cast_add]
          exact Nat.cast_le.2 (by omega)
      rw [hsplit, ← sub_add_cancel (liftCarrierVariables p n R (grpOver p (commonDepth n) (ResGeo.PFC p) (X 1) ^ K *
        D p (ResGeo.PFC p) I Q)) P, add_mul]
      refine Submodule.add_mem _ ?_ ?_
      · have h1 := multiplyByBounded hR connectedComponentInInProof_2
        have h2 : sm15 p (ResGeo.PFC p) n (K + e) (specializeCarrier p n R F) *
            smDep p (fun _ : ValueVariables R => n) (ResGeo.PFC p) 1 ((K : ℝ) + e + ((5 * H - K : ℕ) : ℝ)) ≤
            sm15 p (ResGeo.PFC p) n k (specializeCarrier p n R F) *
              smDep p (fun _ : ValueVariables R => n) (ResGeo.PFC p) 1 k :=
          weightedProductMono (relationSpaceMono _ (by omega)) fun x hx => hmono (by
            have : K + e + (5 * H - K) ≤ k := by omega
            exact_mod_cast this) hx
        exact weightedProductMono le_sup_left le_rfl (h2 h1)
      · refine Submodule.mul_mem_mul (Submodule.mem_sup_right hP) (hmono ?_ connectedComponentInInProof_2)
        have : 5 * H - K ≤ k := by omega
        exact_mod_cast this
  obtain ⟨⟨a, b, ha, hb, hab⟩, ⟨a', b', ha', hb', hab'⟩⟩ := hB (ResGeo.PFC p) f δ H rEqZero hf (by omega)
  have place : ∀ (w : Fin 2) (a b : MvPolynomial (Fin 2) (ResGeo.PFC p)), a.totalDegree ≤ 4 * H →
      b.totalDegree ≤ 4 * H → (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * f) + b * X w ^ (3 * H) →
      grpOver p (fun _ : ValueVariables R => n) (ResGeo.PFC p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) ∈
        (Submodule.span (ResGeo.PFC p)
            {grpOver p (fun _ : ValueVariables R => n) (ResGeo.PFC p) (X (originalIndex R w)) ^ (3 * H)} ⊔
          sm15 p (ResGeo.PFC p) n k (specializeCarrier p n R F) ⊔
          null p (ResGeo.PFC p) n k (specializeCarrier p n R F) τ (firstAndRest γ₀ (lam * (4 * H * (1 + s))))
            (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (groupGenerators R j f)) ^
              generatorPowers R (n - 1) K (3 * H) t₀ j f) 1) *
          smDep p (fun _ : ValueVariables R => n) (ResGeo.PFC p) 1 k := by
    intro w a b ha hb hw
    have hE : grpOver p (fun _ : ValueVariables R => n) (ResGeo.PFC p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) =
        liftCarrierVariables p n R (grpOver p (commonDepth n) (ResGeo.PFC p) (a * (X 1 ^ (H - δ) * f))) +
          grpOver p (fun _ : ValueVariables R => n) (ResGeo.PFC p) (X (originalIndex R w)) ^ (3 * H) *
            liftCarrierVariables p n R (grpOver p (commonDepth n) (ResGeo.PFC p) b) := by
      have e1 : grpOver p (fun _ : ValueVariables R => n) (ResGeo.PFC p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) =
          liftCarrierVariables p n R (grpOver p (commonDepth n) (ResGeo.PFC p) ((X 0 * X 1) ^ (2 * H))) := by
        rw [hembImpl]
        simp only [map_pow, map_mul, rename_X]
        rfl
      have e2 : liftCarrierVariables p n R (grpOver p (commonDepth n) (ResGeo.PFC p) (X w ^ (3 * H))) =
          grpOver p (fun _ : ValueVariables R => n) (ResGeo.PFC p) (X (originalIndex R w)) ^ (3 * H) := by
        rw [hembImpl]
        simp only [map_pow, rename_X]
      rw [e1, hw, map_add, map_add, map_mul (grpOver p (commonDepth n) (ResGeo.PFC p)) b, map_mul (liftCarrierVariables p n R), e2]
      ring
    rw [hE]
    refine Submodule.add_mem _ (weightedProductMono (sup_le_sup_right le_sup_right _) le_rfl (core a ha)) ?_
    refine Submodule.mul_mem_mul
      (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (hmono ?_ (hPMemSubmoduleDep_3 (liftByDegree (fun _ => hn) hb)))
    have : 4 * H ≤ k := by omega
    exact_mod_cast this
  have hBoundedDegreeIdentity : grpOver p (fun _ : ValueVariables R => n) (ResGeo.PFC p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H) ∈
      smDep p (fun _ : ValueVariables R => n) (ResGeo.PFC p) 1 k :=
    depIffSupp.2 fun a ha => (depIffSupp2.1 (hEqImpl 1) a ha).le.trans (by
      simp only [Pi.one_apply]
      push_cast
      nlinarith)
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hBoundedDegreeIdentity, ?_⟩, ?_⟩)
  · refine depIffSupp.2 fun a ha => (depIffSupp2.1 (hEqImpl τ) a ha).le.trans ?_
    show ((2 * H : ℕ) : ℝ) * (τ (Sum.inl 0) + τ (Sum.inl 1)) ≤ lam * (4 * H * (1 + s))
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add inlInProof_57 hτ1) (by positivity : (0 : ℝ) ≤ 2 * H)]
  · refine (Submodule.mem_iInf _).2 (Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun e' => ?_⟩)
    · have h := place 0 a' b' ha' hb' hab'
      have hU : grpOver p (fun _ : ValueVariables R => n) (ResGeo.PFC p)
          (MvPolynomial.map (Int.castRingHom _) (groupGenerators R 1 (Sum.inl 0))) ^
            generatorPowers R (n - 1) K (3 * H) t₀ 1 (Sum.inl 0) =
          grpOver p (fun _ : ValueVariables R => n) (ResGeo.PFC p) (X (originalIndex R 0)) ^ (3 * H) := by
        show grpOver p (fun _ : ValueVariables R => n) (ResGeo.PFC p)
          (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 0))) ^ (3 * H) = _
        rw [map_X]
        rfl
      rw [← hU] at h
      exact h
    · have h := place 1 a b ha hb hab
      have hU : grpOver p (fun _ : ValueVariables R => n) (ResGeo.PFC p)
          (MvPolynomial.map (Int.castRingHom _) (groupGenerators R 1 (Sum.inl 1))) ^
            generatorPowers R (n - 1) K (3 * H) t₀ 1 (Sum.inl 1) =
          grpOver p (fun _ : ValueVariables R => n) (ResGeo.PFC p) (X (originalIndex R 1)) ^ (3 * H) := by
        show grpOver p (fun _ : ValueVariables R => n) (ResGeo.PFC p)
          (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 1))) ^ (3 * H) = _
        rw [map_X]
        rfl
      rw [← hU] at h
      exact h
    · have hU : grpOver p (fun _ : ValueVariables R => n) (ResGeo.PFC p)
          (MvPolynomial.map (Int.castRingHom _) (groupGenerators R 1 (Sum.inr e'))) ^
            generatorPowers R (n - 1) K (3 * H) t₀ 1 (Sum.inr e') = 1 := pow_zero _
      have h1 := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self
        (1 : psIdl (ResGeo.PFC p) fun _ : ValueVariables R => n)) hBoundedDegreeIdentity
      rw [one_mul] at h1
      simp only [hU]
      exact weightedProductMono (le_sup_left.trans le_sup_left) le_rfl h1
end Arithmetic.Roth
end
end

/- P.M85739 → P.AbcPolynomialMethod.DerivativeIdealElimination.Unfold
   直接导入 P.M45959、P.M69462、P.M10984。-/
section
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 合并好素数、线性因子分解和消失理想估计，推出局部高度判据。 原名 w439130.v447140.w202315。-/
theorem assembleHeightCriterion : auxiliaryFromWitt := by
  unfold auxiliaryFromWitt
  intro hBad splittingFieldInProof h6Impl ofSymmApply naturalInProof_54 hprimInProof_4 _ hRootInProof_3 hY hE hNV n d k r K h e t₀ ν hd ht₀ _ hA aevalCoeff_5 boundsInProof
  obtain ⟨hn, hν, hIntermediateFieldNonneg, hh, hMulEqMulLeMul, hk3⟩ := hA
  intro F hF ha
  obtain ⟨D, hD0, hHprim, hAdjoinMembership⟩ := hBad d F (by omega) hF ha
  refine ⟨D, hD0, ?_, ?_⟩
  · refine hHprim.trans (mul_le_mul_of_nonneg_right ?_ (by linarith [logFormBound F]))
    exact_mod_cast hk3
  intro x y hx hy hxy hF0 p hp hkp hpD lam s M τ hlam hs hM hMdImpl hτ inlInProof_57 hτ1 hτ2
  have hDvdMulOfDvdRightIdentity : ¬ (p : ℤ) ∣ D := fun h' => hpD (dvd_mul_of_dvd_right h' _)
  have hpxy : ¬ (p : ℤ) ∣ x * y := fun h' => hpD (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h' _) _)
  obtain ⟨ha0, hsq⟩ := hAdjoinMembership p hDvdMulOfDvdRightIdentity
  obtain ⟨α, β, depInProof_134, hprim, hind⟩ := splittingFieldInProof p n d F (by omega) hF.1 ha0 hsq
  obtain ⟨Q, hAevalGtElim, hQ, hQMemSubfield⟩ := boundsInProof p α β hprim
  have hS : ∑ l : Fin 2, (commonDepth n l - 1) ≤ 2 * (n - 1) := by simp [commonDepth, Fin.sum_univ_two]
  obtain ⟨f, δ, rEqZero, hfh, hδ, hSubfieldArithmeticRoth⟩ := naturalInProof_54 (2 * (n - 1)) e p (by omega) (ResGeo.PFC p) (Fin 2) (commonDepth n) Q e
    (fun _ => hn) hS hAevalGtElim hQ le_rfl
  refine ⟨grpOver p _ _ (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * h), ?_, hNV p n r h F x y hn hpxy⟩
  refine liftedFormInNull hprimInProof_4 hn rEqZero hfh (by omega) hMulEqMulLeMul hQ hSubfieldArithmeticRoth (fun I hI => ?_) inlInProof_57 hτ1
  refine derivativeRepresentative hRootInProof_3 hY hE h6Impl ofSymmApply hn (by omega) hF.1 depInProof_134 hprim hind hQ hQMemSubfield hIntermediateFieldNonneg (by omega) aevalCoeff_5
    ht₀ hlam hs hM hMdImpl hτ inlInProof_57 hτ1 hτ2 I ?_
  have h4 : ((t₀ + 2 * (2 * (n - 1)) : ℕ) : ℝ) ≤ ν := by exact_mod_cast (by omega : t₀ + 2 * (2 * (n - 1)) ≤ ν)
  push_cast at h4 hI ⊢
  linarith
end Arithmetic.Roth
end
end
