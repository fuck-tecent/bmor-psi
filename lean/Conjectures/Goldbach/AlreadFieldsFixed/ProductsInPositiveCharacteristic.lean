import Conjectures.Goldbach.AlreadFieldsFixed.ResidueCoverSizes
import Conjectures.Goldbach.AlreadFieldsFixed.IdealExtensionAndCovers
import Conjectures.Goldbach.AlreadFieldsFixed.CoverDegreeEstimates
import Conjectures.Goldbach.AlreadFieldsFixed.EffectiveLifting
import Conjectures.Goldbach.AlreadFieldsFixed.LogarithmicErrorTerms
import Conjectures.Goldbach.AlreadFieldsFixed.SubfieldTransfer

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 把正特征下的乘积展开归约为系数条件，并逐层保持次数约束。 -/

/- P.M30497 -/
/- 在正特征下逐步消去多项式变量。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree.RelativeFormEffectiveFormCond
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.AllDegreesForm
open Arithmetic.V.UniformlyEncardCond (submodAux_17)
open APF.ResGeo (PFC)
namespace PrimeCharPCond_35
open Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory Arithmetic.submoduleMatrix.IntegerPointTransfer
variable {p : ℕ} [Fact p.Prime]
/-- 由整数约束推出属于smDep。 -/
theorem totalDegreeMembership {ι : Type} {n : ℕ} (hn : 0 < n) (F : MvPolynomial ι (PFC p)) :
    grpOver p (fun _ : ι => n) (PFC p) F ∈ smDep p _ (PFC p) 1 F.totalDegree := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using grpOverMemSubmodDep_2 (p := p) (K := PFC p) m F 1 1 zero_le_one
      (fun _ _ => le_rfl)
/-- 由整数约束推出系数恒等式。 -/
theorem coeffEqSub {α : Type} {n : ℕ} (hn : 0 < n) (P : MvPolynomial α (WittVectorSubfieldCarrier p)) :
    (mvPolyWittVector p (PFC p) (aevalId p (fun _ : α => n) (PFC p)) P).coeff 0 ^ p ^ (n - 1) =
      grpOver p (fun _ : α => n) (PFC p) (map (wittVector_25 (PFC p) (n - 1)) P) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := wittVectorEqGrpOver (p := p) (K := PFC p) m (id : α → α) P
  rw [rename_id, wittVectorEqCoeff_3] at h
  rw [Nat.add_sub_cancel]
  exact h
/-- 由整数约束推出属于sm15。 -/
theorem inrMemEval {α β κ : Type} {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    (den : MvPolynomial α (WittVectorSubfieldCarrier p))
    (num : β → MvPolynomial α (WittVectorSubfieldCarrier p)) (ρ : κ → MvPolynomial α (WittVectorSubfieldCarrier p)) :
    grpOver p (fun _ : (α ⊕ β) ⊕ Bool => n) (PFC p) (X (.inr true)) -
            (1 + grpOver p (fun _ : (α ⊕ β) ⊕ Bool => n) (PFC p) (X (.inr false)) *
              grpOver p (fun _ : (α ⊕ β) ⊕ Bool => n) (PFC p)
                (rename (Sum.inl ∘ Sum.inl) (map (wittVector_25 (PFC p) (n - 1)) den))) ∈
      sm15 p (PFC p) n k (fun i => eval₂ (WittVector.map C)
          (aevalId p (fun _ : (α ⊕ β) ⊕ Bool => n) (PFC p))
        (mvPolyAux_88 den num ρ i)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := grpOverMemEval (p := p) (K := PFC p) m k hk (mvPolyAux_88 den num ρ) (fun _ => id) none
  simp only [mvPolyAux_88, rename_id, map_sub, map_add, map_one, map_mul, map_X, map_rename] at h
  rw [Nat.add_sub_cancel]
  exact h
/-- 改写后证明幂恒等式。 -/
theorem split {R : Type} [CommRing R] (B S C U w D : R) (E g : ℕ) (h1 : (1 - U) * S = 1 - U ^ g)
    (h2 : 1 - (1 - U ^ g) ^ E = U ^ g * C) :
    B = D ^ E * B * (S ^ E * w ^ E) + ((1 - U) ^ E - (w * D) ^ E) * (S ^ E * B) + U ^ g *
        (C * B) := by
  have hMemFilterEq_3 : (1 - U) ^ E * S ^ E = (1 - U ^ g) ^ E := by rw [← mul_pow, h1]
  linear_combination (-B) * hMemFilterEq_3 + B * h2
end PrimeCharPCond_35
namespace Data
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data p α β κ)
open Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory Arithmetic.submoduleMatrix.IntegerPointTransfer PrimeCharPCond_35 in
/-- 由多项式不等式推出属于D.dAt。 -/
theorem bMemDataAt {j E K : ℕ} (hj : j % 3 ≠ 1) (hE : E ≤ D.c) (hK : K ≤ 2 * D.c ^ 2)
    {B : MatCoeffCarrier (PFC p) D.n ((α ⊕ β) ⊕ Bool)} (hB : B ∈ smDep p _ (PFC p) 1 D.c)
    (hBMemSubmodDep : B ∈ smDep p _ (PFC p) D.τ D.c)
    (h : D.mvPolyElimInr D.subfieldAux_12 ^ E * B ∈ (D.dAt j ⊔ D.submodSubfield_9) * smDep p _ (PFC p) 1 K) :
    B ∈ D.dAt (j + 1) := by
  classical
  have hc4Impl := D.lenOneLePowLe
  have hTotalLePow := D.powBoundAux_287
  have hNBound_5 : D.N + 1 ≤ D.c := by
    have h0 := D.addBound_59
    have h1 : D.N + 1 ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.matrixEqLen + D.n * D.N + D.N +
        1 := by omega
    exact h1.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos D.t)).trans h0)
  have hn := D.nStrictBound
  have hk1Aux : 1 ≤ D.k' := by nlinarith
  have hRenameId : (4 : ℝ) ≤ D.c := by exact_mod_cast hc4Impl
  have hPowEq_116 : 4 * (D.c : ℝ) ^ 2 ≤ D.k' := by exact_mod_cast hTotalLePow
  have hAlgMapMem : (E : ℝ) ≤ D.c := by exact_mod_cast hE
  have hMulDistinct_2 : (K : ℝ) ≤ 2 * (D.c : ℝ) ^ 2 := by exact_mod_cast hK
  have real33 : (D.N : ℝ) + 1 ≤ D.c := by exact_mod_cast hNBound_5
  have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have inlInr : (0 : ℝ) ≤ D.N := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  set IsUltrametricDistFderivEq := grpOver p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (PFC p) (X (.inr true)) with hUbImpl
  set differentiableOnE := grpOver p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (PFC p) (X (.inr false)) with hab
  set g := D.c + 1 with hg
  set S := ∑ i ∈ Finset.range g, IsUltrametricDistFderivEq ^ i with hS
  set C := ∑ i ∈ Finset.range E, (1 - IsUltrametricDistFderivEq ^ g) ^ i with hC
  have hDb : D.mvPolyElimInr D.subfieldAux_12 = grpOver p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (PFC p)
      (rename (Sum.inl ∘ Sum.inl) (map (wittVector_25 (PFC p) (D.n - 1)) D.den)) := by
    rw [mvPolyElimInr, subfieldAux_12, coeffEqSub hn]
    exact (D.primeCharP_2 _ (Sum.inl_injective.comp Sum.inl_injective)).2.2.2.1 _
  have hrel : IsUltrametricDistFderivEq - (1 + differentiableOnE * D.mvPolyElimInr D.subfieldAux_12) ∈ D.submodSubfield_9 := by
    rw [hDb]
    exact inrMemEval hn hk1Aux D.den D.num D.ρ
  have hX1 : ∀ l, grpOver p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (PFC p) (X l) ∈ smDep p _ (PFC p) 1 1 :=
      fun l => by
    simpa using totalDegreeMembership (p := p) hn (X l : MvPolynomial ((α ⊕ β) ⊕ Bool) (PFC p))
  have hDN : D.mvPolyElimInr D.subfieldAux_12 ∈ smDep p _ (PFC p) 1 D.N := by
    rw [hDb]
    refine depBound_5 ?_ (totalDegreeMembership hn _)
    exact_mod_cast (totalDegree_rename_le _ _).trans ((mvPolyLeTotalDegree _ D.den).trans D.hDenLeN)
  have hUg : IsUltrametricDistFderivEq ^ g ∈ smDep p _ (PFC p) 1 g := by
    simpa using powDep (hX1 (.inr true)) g
  have hAddEq_10 : S ∈ smDep p _ (PFC p) 1 g := by
    refine Submodule.sum_mem _ fun i hi => depBound_5 ?_ (powDep (hX1 (.inr true)) i)
    have : (i : ℝ) ≤ g := by exact_mod_cast (Finset.mem_range.1 hi).le
    linarith
  have hExpSymNonneg : C ∈ smDep p _ (PFC p) 1 (E * g) := by
    have hY : 1 - IsUltrametricDistFderivEq ^ g ∈ smDep p _ (PFC p) 1 g := sub_mem (depMembership_2 (by positivity)) hUg
    refine Submodule.sum_mem _ fun i hi => depBound_5 ?_ (powDep hY i)
    have : (i : ℝ) ≤ E := by exact_mod_cast (Finset.mem_range.1 hi).le
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h1U : 1 - IsUltrametricDistFderivEq ∈ smDep p _ (PFC p) 1 D.c :=
    sub_mem (depMembership_2 (by positivity)) (depBound_5 (by linarith) (hX1 _))
  have hDerivativeEqPos : -differentiableOnE * D.mvPolyElimInr D.subfieldAux_12 ∈ smDep p _ (PFC p) 1 D.c :=
    depBound_5 (by linarith) (mulDep (neg_mem (hX1 (.inr false))) hDN)
  have hMulBound_24 : ((g : ℕ) : ℝ) = D.c + 1 := by rw [hg]; push_cast; ring
  have e1 : (1 - IsUltrametricDistFderivEq) * S = 1 - IsUltrametricDistFderivEq ^ g := by
    have := geom_sum_mul IsUltrametricDistFderivEq g
    linear_combination (-1 : MatCoeffCarrier (PFC p) D.n ((α ⊕ β) ⊕ Bool)) * this
  have e2 : 1 - (1 - IsUltrametricDistFderivEq ^ g) ^ E = IsUltrametricDistFderivEq ^ g * C := by
    have := geom_sum_mul (1 - IsUltrametricDistFderivEq ^ g) E
    rw [← hC] at this
    linear_combination this
  have hplAux : D.surjIffVal j = .inr true := by simp [surjIffVal, hj]
  have hex : D.eeA j = D.c + 1 := by simp [eeA, hj]
  have hbdAux : D.bound j = D.c := by simp [bound, hj]
  unfold dAt submodSubfield_6
  refine Arithmetic.submoduleMatrix.IntegerPointTransfer.xMemArith (depBound_5 ?_ hB) (by rw [hbdAux]; exact hBMemSubmodDep) fun _ => ?_
  · have : (D.c : ℝ) ≤ 4 * (D.c : ℝ) ^ 2 := by nlinarith
    linarith
  show B ∈ (Submodule.span (PFC p) {grpOver p _ (PFC p) (X (D.surjIffVal j)) ^ D.eeA j} ⊔ D.submodSubfield_9 ⊔
      D.dAt j) *
    smDep p _ (PFC p) 1 D.k'
  rw [hplAux, hex, split B S C IsUltrametricDistFderivEq (-differentiableOnE) (D.mvPolyElimInr D.subfieldAux_12) E g e1 e2]
  refine add_mem (add_mem ?_ ?_) ?_
  ·
    have h3 := mulMemDep_2 h (mulDep (powDep hAddEq_10 E) (powDep (neg_mem (hX1 (.inr false))) E))
    refine xMemDep (sup_le le_sup_right (le_sup_right.trans le_sup_left)) ?_ h3
    rw [hMulBound_24]
    nlinarith
  ·
    have hxy : (1 - IsUltrametricDistFderivEq) - -differentiableOnE * D.mvPolyElimInr D.subfieldAux_12 ∈ D.submodSubfield_9 := by
      have := neg_mem hrel
      convert this using 1
      ring
    have h3 := mulMemDep_2 (powMemDep_3 (by positivity) h1U hDerivativeEqPos hxy E)
        (mulDep (powDep hAddEq_10 E) hB)
    refine xMemDep (le_sup_right.trans le_sup_left) ?_ h3
    rw [hMulBound_24]
    nlinarith
  ·
    have hCB := mulDep hExpSymNonneg hB
    refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self _))) (depBound_5 ?_ hCB)
    rw [hMulBound_24]
    nlinarith
end Data
end Arithmetic.FixedDegree.RelativeFormEffectiveFormCond
end
noncomputable section
namespace Arithmetic.FixedDegree.RelativeFormEffectiveFormCond
open APF APF.PPM.WCP Arithmetic.submoduleMatrix.RationalPointAux
section Helpers
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}
/-- 化简后证明属于smDep。 -/
theorem depMembership_8 : (1 : MatCoeffCarrier K n ι) ∈ smDep p (fun _ : ι => n) K 1 0 := by
  simpa using powDep (p := p) (zero_mem (smDep p (fun _ : ι => n) K 1 0)) 0
/-- 逐点定义fractionRing_3。 -/
def fractionRing_3 (d : MatCoeffCarrier K n ι) (hd : d ≠ 0) (lam : ℝ) : WVD.MulSubgroups (FractionRing (MatCoeffCarrier K n ι)) where
  F x :=
    { carrier := {y | ∃ B ∈ smDep p (fun _ : ι => n) K 1 (lam * x),
        algebraMap _ (FractionRing (MatCoeffCarrier K n ι)) d ^ x * y = algebraMap _ _ B}
      zero_mem' := ⟨0, zero_mem _, by simp⟩
    , add_mem' := by
        rintro a b ⟨B, hB, h⟩ ⟨B', hB', h'⟩
        exact ⟨B + B', add_mem hB hB', by rw [mul_add, h, h', map_add]⟩
      neg_mem' := by
        rintro a ⟨B, hB, h⟩
        exact ⟨-B, neg_mem hB, by rw [mul_neg, h, map_neg]⟩ }
  one := ⟨1, by simpa using depMembership_8 (p := p) (K := K) (n := n) (ι := ι), by simp⟩
  mul := by
    rintro x x' a b ⟨B, hB, h⟩ ⟨B', hB', h'⟩
    have hd' : algebraMap _ (FractionRing (MatCoeffCarrier K n ι)) d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hd
    refine ⟨B * B', ?_, ?_⟩
    · have := mulDep hB hB'
      rw [show lam * ((x + x' : ℤ) : ℝ) = lam * x + lam * x' by push_cast; ring]
      exact this
    · rw [zpow_add₀ hd', map_mul, ← h, ← h']
      ring
/-- 由整数约束推出Monotone。 -/
theorem monotoneFractionRing (d : MatCoeffCarrier K n ι) (hd : d ≠ 0) {lam : ℝ}
    (hdl : d ∈ smDep p (fun _ : ι => n) K 1 lam) : Monotone (fractionRing_3 (p := p) d hd lam).F := by
  intro x x' hxx' y ⟨B, hB, h⟩
  have hd' : algebraMap _ (FractionRing (MatCoeffCarrier K n ι)) d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hd
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, x' = x + k := ⟨(x' - x).toNat, by omega⟩
  refine ⟨d ^ k * B, ?_, ?_⟩
  · have := mulDep (powDep hdl k) hB
    rw [show lam * ((x + k : ℤ) : ℝ) = k * lam + lam * x by push_cast; ring]
    exact this
  · rw [zpow_add₀ hd', zpow_natCast, map_mul, map_pow, ← h]
    ring
end Helpers
/-- 由多项式不等式推出WittVectorCoeffCond。 -/
theorem charPFractionRing (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    WittVectorCoeffCond p K n := by
  intro ι c Dv hn hD0 hDv E hE j hj
  have : CharP (FractionRing (MatCoeffCarrier K n ι)) p :=
    charP_of_injective_algebraMap (algebraMap K (FractionRing (MatCoeffCarrier K n ι))).injective p
  set d : FractionRing (MatCoeffCarrier K n ι) := algebraMap _ _ (Dv.coeff 0) with hSubEqD
  have hd : d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hD0
  set lam : ℝ := c * p / p ^ n with lamAux_115
  have hcoefA : ∀ i < n, Dv.coeff i ∈ smDep p (fun _ : ι => n) K 1 (lam * p ^ i) := fun i hi => by
    have := hDv i hi
    rw [show c * (p : ℝ) ^ (i + 1) / p ^ n = lam * p ^ i by rw [lamAux_115, pow_succ]; ring] at this
    exact this
  have hc0 : Dv.coeff 0 ∈ smDep p (fun _ : ι => n) K 1 lam := by simpa using hcoefA 0 hn
  have hm := monotoneFractionRing (p := p) (Dv.coeff 0) hD0 hc0
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set X : WittVector p (FractionRing (MatCoeffCarrier K (m + 1) ι)) :=
    WittVector.teichmuller p d⁻¹ * WittVector.map (algebraMap _ _) Dv with logAux_180
  have hXc : ∀ i, X.coeff i = d⁻¹ ^ p ^ i * algebraMap _ _ (Dv.coeff i) := fun i => by
    rw [logAux_180, WVD.wittEqCoeff, WittVector.map_coeff]
  have hClBallMem : X.coeff 0 = 1 := by rw [hXc, pow_zero, pow_one, ← hSubEqD, inv_mul_cancel₀ hd]
  have hXR : WVD.Coeff3 (fractionRing_3 (p := p) (Dv.coeff 0) hD0 lam) 0 m X := by
    intro i hi
    rcases i with _ | k
    · refine ⟨1, by simpa using depMembership_8 (p := p) (K := K) (n := m + 1) (ι := ι), ?_⟩
      rw [hClBallMem]; simp
    · refine ⟨Dv.coeff 0 ^ (k * p ^ (k + 1)) * Dv.coeff (k + 1), ?_, ?_⟩
      · have := mulDep (powDep hc0 (k * p ^ (k + 1))) (hcoefA (k + 1) (by omega))
        rw [show lam * (((0 : ℤ) + ((k + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1) : ℤ) =
          ((k * p ^ (k + 1) : ℕ) : ℝ) * lam + lam * (p : ℝ) ^ (k + 1) by push_cast; ring]
        exact this
      · rw [show ((0 : ℤ) + ((k + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1) =
          ((k * p ^ (k + 1) + p ^ (k + 1) : ℕ) : ℤ) by push_cast; ring, zpow_natCast, hXc,
          ← hSubEqD, map_mul, map_pow, ← hSubEqD, pow_add]
        rw [show d ^ (k * p ^ (k + 1)) * d ^ p ^ (k + 1) * (d⁻¹ ^ p ^ (k + 1) *
            algebraMap _ _ (Dv.coeff (k + 1))) = d ^ (k * p ^ (k + 1)) * (d * d⁻¹) ^ p ^ (k + 1) *
            algebraMap _ _ (Dv.coeff (k + 1)) by ring, mul_inv_cancel₀ hd, one_pow, mul_one]
  have hY := (WVD.Coeff3.pow hm hXR (p ^ m - 1)).toI hm
  have hEX : E * X = WittVector.teichmuller p d⁻¹ := by
    rw [logAux_180, mul_comm E, mul_assoc, hE, mul_one]
  have htrAux : WittVector.truncate (m + 1) E =
      WittVector.truncate (m + 1) (WittVector.teichmuller p d⁻¹ * X ^ (p ^ m - 1)) := by
    have h1 := WVD.wittEqOne (m := m) hClBallMem
    have hp : p ^ m - 1 + 1 = p ^ m :=
      Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
    calc WittVector.truncate (m + 1) E
        = WittVector.truncate (m + 1) E * WittVector.truncate (m + 1) (X ^ p ^ m) := by
          rw [h1, mul_one]
      _ = WittVector.truncate (m + 1) (E * X ^ p ^ m) := by rw [map_mul]
      _ = _ := by
        have hUnderEq : X ^ p ^ m = X * X ^ (p ^ m - 1) := by rw [← pow_succ', hp]
        rw [hUnderEq, ← mul_assoc, hEX]
  have hDenEqOne : E.coeff j = d⁻¹ ^ p ^ j * (X ^ (p ^ m - 1)).coeff j := by
    have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) htrAux
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WVD.wittEqCoeff] at this
    exact this
  obtain ⟨B, hB, hBeq⟩ := hY j (by omega)
  refine ⟨B, ?_, ?_⟩
  · refine depIffSupp.2 fun a ha => (depIffSupp.1 hB a ha).trans ?_
    rw [lamAux_115]
    push_cast
    have hpj : (0 : ℝ) ≤ c * (p : ℝ) ^ (j + 1) / p ^ (m + 1) := by positivity
    have : c * (p : ℝ) / p ^ (m + 1) * (((0 : ℝ) + m) * (p : ℝ) ^ j) =
        m * (c * (p : ℝ) ^ (j + 1) / p ^ (m + 1)) := by rw [pow_succ (p : ℝ) j]; ring
    rw [this, show ((m : ℝ) + 1) * c * (p : ℝ) ^ (j + 1) / p ^ (m + 1) =
      ((m : ℝ) + 1) * (c * (p : ℝ) ^ (j + 1) / p ^ (m + 1)) by ring]
    nlinarith
  · rw [hDenEqOne, ← hBeq, map_pow, ← hSubEqD,
      show ((0 : ℤ) + (m : ℤ)) * (p : ℤ) ^ j = ((m * p ^ j : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast,
      show (m + 1) * p ^ j = m * p ^ j + p ^ j by ring, pow_add]
    rw [show d ^ (m * p ^ j) * d ^ p ^ j * (d⁻¹ ^ p ^ j * (X ^ (p ^ m - 1)).coeff j) =
      d ^ (m * p ^ j) * (d * d⁻¹) ^ p ^ j * (X ^ (p ^ m - 1)).coeff j by ring, mul_inv_cancel₀ hd,
      one_pow, mul_one]
end Arithmetic.FixedDegree.RelativeFormEffectiveFormCond
end
end

/- P.M01148 -/
/- 在正特征下逐步消去多项式变量。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree.RelativeFormEffectiveFormCond
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.AllDegreesForm
open Arithmetic.V.UniformlyEncardCond (submodAux_17)
open APF.ResGeo (PFC)
namespace Data
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data p α β κ)
/-- 逐点定义wittVectorSubfield_9。 -/
private def wittVectorSubfield_9 : WittVector p (MatCoeffCarrier (PFC p) D.n α) :=
  mvPolyWittVector p (PFC p) (aevalId p (fun _ : α => D.n) (PFC p)) D.den
/-- 由depIffSupp.2推出属于smDep。 -/
private theorem qMemDep2 {Q : MatCoeffCarrier (PFC p) D.n α} {γ γ' : ℝ}
    (h : Q ∈ smDep p (fun _ : α => D.n) (PFC p) 1 γ)
    (hle : γ ≤ γ') : Q ∈ smDep p (fun _ : α => D.n) (PFC p) 1 γ' :=
  depIffSupp.2 fun a ha => (depIffSupp.1 h a ha).trans hle
/-- 改写后证明幂恒等式。 -/
private theorem powEq_224 : (p : ℝ) ^ D.n = (p : ℝ) ^ (D.n - 1) * p := by
  rw [← pow_succ, Nat.sub_add_cancel D.nStrictBound]
/-- 改写后证明幂恒等式。 -/
private theorem powEq_239 (j : ℕ) : (p : ℝ) ^ (j + 1) / (p : ℝ) ^ D.n =
    (p : ℝ) ^ j / (p : ℝ) ^ (D.n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [D.powEq_224, pow_succ, mul_div_mul_right _ _ hp]
/-- 整理多项式得属于smDep。 -/
private theorem coeffMemSubmodDep_13 {j : ℕ} (hj : j < D.n) :
    D.wittVectorSubfield_9.coeff j ∈ smDep p (fun _ : α => D.n) (PFC p) 1
        (D.N * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ D.n) := by
  have hu : (0 : ℝ) ≤ 1 * p / (p : ℝ) ^ D.n := by positivity
  have hm := Arithmetic.submoduleMatrix.ConstSaturation.monotoneAux_22 p (PFC p) D.n (ι := α) 1 hu
  have hK := Arithmetic.submoduleMatrix.ConstSaturation.algebraMapMembership_13 p (PFC p) D.n (ι := α) 1
      (1 * p / (p : ℝ) ^ D.n)
  have huni : ∀ a : α, WVD.AnalyticAtH (Arithmetic.submoduleMatrix.ConstSaturation.submodDepToAddSubgroup p (PFC p) D.n 1
      (1 * p / (p : ℝ) ^ D.n)) 1 j
      (aevalId p (fun _ : α => D.n) (PFC p) a) :=
    fun a => Arithmetic.submoduleMatrix.ConstSaturation.aevalEqGt_2 p (PFC p) D.n (fun _ => le_rfl) a hj
  have hD := Arithmetic.submoduleMatrix.ConstSaturation.evalWittVector_7 p (PFC p) hm hK zero_le_one huni D.hDenLeN
  have h : D.wittVectorSubfield_9.coeff j ∈
      smDep p _ (PFC p) 1 ((((D.N : ℤ) * 1 * (p : ℤ) ^ j : ℤ) : ℝ) * (1 * p / (p : ℝ) ^ D.n)) :=
              hD j le_rfl
  refine D.qMemDep2 h (le_of_eq ?_)
  push_cast
  ring
/-- 改写后证明属于smDep。 -/
private theorem coeffMemSubmodDep_12 :
    D.wittVectorSubfield_9.coeff 0 ∈ smDep p (fun _ : α => D.n) (PFC p) 1 (D.N / (p : ℝ) ^ (D.n - 1)) := by
  refine D.qMemDep2 (D.coeffMemSubmodDep_13 D.nStrictBound) (le_of_eq ?_)
  rw [mul_div_assoc, D.powEq_239 0, pow_zero, mul_one_div]
/-- 改写后证明mvPolyWittVector恒等式。 -/
private theorem subfieldEqWittVector_4 :
    mvPolyWittVector p (PFC p) D.denAux_2 D.den = WittVector.map (algebraMap _ D.Field) D.wittVectorSubfield_9 := by
  have hmapAux : (WittVector.map (algebraMap (MatCoeffCarrier (PFC p) D.n α) D.Field)).comp
      (mvPolyWittVector p (PFC p) (aevalId p (fun _ : α => D.n) (PFC p))) = mvPolyWittVector p (PFC p) D.denAux_2 := by
    rw [mvPolyWittVector, comp_eval₂Hom, mvPolyWittVector]
    congr 1
  rw [← hmapAux]
  rfl
/-- 改写后证明系数非零。 -/
private theorem coeffNeZero_15 : D.wittVectorSubfield_9.coeff 0 ≠ 0 := by
  intro h
  apply D.subfieldNeZero
  have hptAux : (D.val4 ∘ Sum.inl : α → WittVector p D.Field) = D.denAux_2 := rfl
  rw [hptAux, D.subfieldEqWittVector_4, WittVector.map_coeff, h, map_zero]
/-- 改写后证明所需的B存在。 -/
private theorem algebraMapEq_225 {j : ℕ} (hj : j < D.n) :
    ∃ B ∈ smDep p (fun _ : α => D.n) (PFC p) 1 (D.n * D.N * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ D.n),
      algebraMap _ D.Field (D.wittVectorSubfield_9.coeff 0 ^ (D.n * p ^ j)) * D.wittVector_50.coeff j =
          algebraMap _ D.Field B := by
  have hE : WittVector.map (algebraMap _ D.Field) D.wittVectorSubfield_9 * D.wittVector_50 = 1 := by
    rw [← D.subfieldEqWittVector_4]
    exact D.subfieldEqOne
  exact charPFractionRing p (PFC p) D.n D.N D.wittVectorSubfield_9 D.nStrictBound D.coeffNeZero_15
      (fun j hj => D.coeffMemSubmodDep_13 hj)
    D.wittVector_50 hE j hj
/-- 逐点定义poly2。 -/
private def poly2 (e : ℕ) : Submodule (PFC p) D.Field :=
  { carrier := {y | ∃ Q ∈ smDep p (fun _ : α => D.n) (PFC p) 1
        ((((D.n * D.N + 1) * e : ℕ) : ℝ) / (p : ℝ) ^ (D.n - 1)),
      algebraMap _ D.Field Q = algebraMap _ D.Field (D.wittVectorSubfield_9.coeff 0) ^ (D.n * e) * y}
    zero_mem' := ⟨0, Submodule.zero_mem _, by simp⟩
  , add_mem' := by
      rintro y z ⟨Q, hQ, hy⟩ ⟨Q', hQ', hz⟩
      exact ⟨Q + Q', Submodule.add_mem _ hQ hQ', by rw [map_add, hy, hz, mul_add]⟩
    smul_mem' := by
      rintro c y ⟨Q, hQ, hy⟩
      refine ⟨c • Q, Submodule.smul_mem _ c hQ, ?_⟩
      simp only [Algebra.smul_def]
      rw [map_mul, hy, ← IsScalarTower.algebraMap_apply]
      ring }
/-- 由定义得属于D.poly2。 -/
private theorem polynomialIffSubmodDep {e : ℕ} {y : D.Field} : y ∈ D.poly2 e ↔
    ∃ Q ∈ smDep p (fun _ : α => D.n) (PFC p) 1 ((((D.n * D.N + 1) * e : ℕ) : ℝ) / (p : ℝ) ^ (D.n - 1)),
      algebraMap _ D.Field Q = algebraMap _ D.Field (D.wittVectorSubfield_9.coeff 0) ^ (D.n * e) * y := Iff.rfl
/-- 整理多项式得D.poly2的上界。 -/
private theorem polynomialBound_40 {e e' : ℕ} (h : e ≤ e') : D.poly2 e ≤ D.poly2 e' := by
  intro y hy
  obtain ⟨Q, hQ, complexAux_11⟩ := D.polynomialIffSubmodDep.1 hy
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  refine D.polynomialIffSubmodDep.2 ⟨Q * D.wittVectorSubfield_9.coeff 0 ^ (D.n * k),
    D.qMemDep2 (mulDep hQ (powDep D.coeffMemSubmodDep_12 _)) ?_, ?_⟩
  · have e1 : ((((D.n * D.N + 1) * e : ℕ) : ℝ)) / (p : ℝ) ^ (D.n - 1) + ((D.n * k : ℕ) : ℝ) *
        (D.N / (p : ℝ) ^ (D.n - 1)) =
        (((D.n * D.N + 1) * e + D.n * k * D.N : ℕ) : ℝ) / (p : ℝ) ^ (D.n - 1) := by
      push_cast
      ring
    rw [e1]
    refine div_le_div_of_nonneg_right ?_ hs.le
    exact_mod_cast (Nat.le_add_right _ k).trans (le_of_eq (by ring))
  · rw [map_mul, map_pow, complexAux_11, show D.n * (e + k) = D.n * e + D.n * k by ring, pow_add]
    ring
/-- 整理多项式得属于D.poly2。 -/
private theorem mulMemPoly {e e' : ℕ} {y z : D.Field} (hy : y ∈ D.poly2 e) (hz : z ∈ D.poly2 e') :
    y * z ∈ D.poly2 (e + e') := by
  obtain ⟨Q, hQ, complexAux_11⟩ := D.polynomialIffSubmodDep.1 hy
  obtain ⟨Q', hQ', hQz⟩ := D.polynomialIffSubmodDep.1 hz
  refine D.polynomialIffSubmodDep.2 ⟨Q * Q', D.qMemDep2 (mulDep hQ hQ') (le_of_eq ?_), ?_⟩
  · push_cast
    ring
  · rw [map_mul, complexAux_11, hQz, mul_add, pow_add]
    ring
/-- 改写后证明属于D.poly2。 -/
private theorem polynomialMembership_2 : (1 : D.Field) ∈ D.poly2 0 := by
  have h := Arithmetic.submoduleMatrix.ConstSaturation.depMemSubmodDep_3 p (PFC p) (dep := fun _ : α => D.n) 1 (1 : PFC p)
  rw [C_1] at h
  exact D.polynomialIffSubmodDep.2 ⟨1, D.qMemDep2 h (le_of_eq (by simp)), by simp⟩
/-- 用归纳法证明属于D.poly2。 -/
private theorem powMemPoly {e : ℕ} {y : D.Field} (hy : y ∈ D.poly2 e) (k : ℕ) :
    y ^ k ∈ D.poly2 (k * e) := by
  induction k with
  | zero => simpa using D.polynomialMembership_2
  | succ k ih =>
    rw [pow_succ, add_mul, one_mul]
    exact D.mulMemPoly ih hy
/-- 清分母后证明属于D.poly2。 -/
private theorem denMemPoly (a : α) {j : ℕ} (hj : j < D.n) :
    (D.denAux_2 a).coeff j ∈ D.poly2 (p ^ j) := by
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  have hX : (aevalId p (fun _ : α => D.n) (PFC p) a).coeff j ∈
      smDep p (fun _ : α => D.n) (PFC p) 1 ((((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) *
              (1 * p / (p : ℝ) ^ D.n)) :=
    Arithmetic.submoduleMatrix.ConstSaturation.aevalEqGt_2 p (PFC p) D.n (τ := 1) (t₀ := 1)
        (fun _ => le_rfl) a hj j le_rfl
  refine D.polynomialIffSubmodDep.2 ⟨(aevalId p (fun _ : α => D.n) (PFC p) a).coeff j * D.wittVectorSubfield_9.coeff 0 ^ (D.n * p ^ j),
    D.qMemDep2 (mulDep hX (powDep D.coeffMemSubmodDep_12 _)) (le_of_eq ?_), ?_⟩
  · have e1 : (((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (1 * p / (p : ℝ) ^ D.n) =
        (p : ℝ) ^ j / (p : ℝ) ^ (D.n - 1) := by
      rw [← D.powEq_239 j]
      push_cast
      ring
    rw [e1]
    field_simp
    push_cast
    ring
  · rw [map_mul, map_pow, mul_comm]
    rfl
/-- 由多项式不等式推出属于D.poly2。 -/
private theorem wittVectorMemPoly {j : ℕ} (hj : j < D.n) : D.wittVector_50.coeff j ∈ D.poly2 (p ^ j) := by
  obtain ⟨B, hB, hBEImpl⟩ := D.algebraMapEq_225 hj
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  refine D.polynomialIffSubmodDep.2 ⟨B, D.qMemDep2 hB ?_, by rw [← hBEImpl, map_pow]⟩
  rw [mul_div_assoc, D.powEq_239 j, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hs.le
  push_cast
  nlinarith [pow_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) j]
/-- 由hj推出属于D.poly2。 -/
private theorem elimMemPoly (v : inrE fun _ : Option α => D.n) :
    ((fun o : Option α => o.elim D.wittVector_50 D.denAux_2) v.1.1).coeff v.1.2 ∈ D.poly2
        (p ^ v.1.2) := by
  obtain ⟨⟨o, j⟩, hj⟩ := v
  cases o with
  | none => exact D.wittVectorMemPoly hj
  | some a => exact D.denMemPoly a hj
/-- 改写后证明属于D.poly2。 -/
private theorem subfieldMemPoly (m : ProjH fun _ : Option α => D.n) :
    ev (PFC p) _ (fun o : Option α => o.elim D.wittVector_50 D.denAux_2) (monomial m (1 : PFC p)) ∈
      D.poly2 (Finsupp.weight (fun v : inrE (fun _ : Option α => D.n) => p ^ v.1.2) m) := by
  refine Finsupp.induction_linear m ?_ ?_ ?_
  · rw [monomial_zero', C_1, map_one, map_zero]
    exact D.polynomialMembership_2
  · intro f g hf hg
    rw [← mul_one (1 : PFC p), ← monomial_mul_monomial, map_mul, map_add]
    exact D.mulMemPoly hf hg
  · intro v k
    rw [← X_pow_eq_monomial, map_pow, Finsupp.weight_single, smul_eq_mul]
    have h : ev (PFC p) _ (fun o : Option α => o.elim D.wittVector_50 D.denAux_2) (X v) =
        ((fun o : Option α => o.elim D.wittVector_50 D.denAux_2) v.1.1).coeff v.1.2 := by
      rw [ev, aeval_X]
    rw [h]
    exact D.powMemPoly (D.elimMemPoly v) k
/-- 整理多项式得idlEqP恒等式。 -/
private theorem finsuppEq_12 (m : ProjH fun _ : Option α => D.n) :
    idlEqP p 1 m = (Finsupp.weight (fun v : inrE (fun _ : Option α => D.n) => p ^ v.1.2) m : ℕ) /
            (p : ℝ) ^ (D.n - 1) := by
  refine Finsupp.induction_linear m ?_ ?_ ?_
  · simp [idlEqP]
  · intro f g hf hg
    rw [idlEqP, map_add, ← idlEqP, ← idlEqP, hf, hg, map_add, Nat.cast_add, add_div]
  · intro v k
    rw [idlEqP, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, Pi.one_apply,
        one_mul, natBd,
      Nat.cast_mul, Nat.cast_pow, D.powEq_239 v.1.2]
    ring
/-- 清分母后证明所需的Q存在。 -/
theorem mvPolyEq_29 {b : ℕ} {y : D.Field} (hy : y ∈ D.isUnitGtElim b) :
    ∃ Q ∈ smDep p (fun _ : α => D.n) (PFC p) 1 ((D.n * D.N + 1) * b : ℕ),
      algebraMap _ D.Field Q = algebraMap _ D.Field D.subfieldAux_12 ^ (D.n * b) * y := by
  obtain ⟨F, hF, hMvPolyEqZero_3⟩ := Submodule.mem_map.1 hy
  rw [AlgHom.toLinearMap_apply] at hMvPolyEqZero_3
  subst hMvPolyEqZero_3
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  have hmem : ev (PFC p) _ (fun o : Option α => o.elim D.wittVector_50 D.denAux_2) F ∈ D.poly2
      (b * p ^ (D.n - 1)) := by
    rw [F.as_sum, map_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    rw [show monomial m (F.coeff m) = F.coeff m • monomial m
        (1 : PFC p) by rw [smul_monomial, smul_eq_mul, mul_one],
      map_smul]
    refine Submodule.smul_mem _ _ (D.polynomialBound_40 ?_ (D.subfieldMemPoly m))
    have h1 := depIffSupp.1 hF m hm
    rw [D.finsuppEq_12 m, div_le_iff₀ hs] at h1
    exact_mod_cast h1
  obtain ⟨Q, hQ, complexAux_11⟩ := D.polynomialIffSubmodDep.1 hmem
  refine ⟨Q, D.qMemDep2 hQ (le_of_eq ?_), ?_⟩
  · push_cast
    field_simp
  · rw [complexAux_11, show D.subfieldAux_12 = D.wittVectorSubfield_9.coeff 0 ^ p ^ (D.n - 1) from rfl, map_pow, ← pow_mul]
    congr 2
    ring
end Data
end Arithmetic.FixedDegree.RelativeFormEffectiveFormCond
end
noncomputable section
namespace Arithmetic.FixedDegree.RelativeFormEffectiveFormCond
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.AllDegreesForm
open Arithmetic.V.UniformlyEncardCond (submodAux_17)
open APF.ResGeo (PFC)
namespace Data
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data p α β κ)
/-- 逐点定义rangeEqTop。 -/
private abbrev rangeEqTop : Option α → WittVector p D.Field := fun o => o.elim D.wittVector_50 D.denAux_2
/-- 由定义得D.isUnitGtElim恒等式。 -/
private theorem idealEq_10 (b : ℝ) : D.isUnitGtElim b = submodAux_17 p (PFC p) D.n (rangeEqTop D) b := rfl
/-- 由PFC推出D.isUnitGtElim的上界。 -/
theorem iSupMonoLe {a b : ℝ} (h : a ≤ b) : D.isUnitGtElim a ≤ D.isUnitGtElim b :=
  (D.monotoneWittVector p (PFC p) D.n (Option α) D.Field (rangeEqTop D)).1 h
/-- 由PFC推出属于D.isUnitGtElim。 -/
theorem mvPolyMemIdeal : (1 : D.Field) ∈ D.isUnitGtElim 0 :=
  (D.monotoneWittVector p (PFC p) D.n (Option α) D.Field (rangeEqTop D)).2.1
/-- 由2推出乘积的上界。 -/
theorem idealBound_5 (a b : ℝ) : D.isUnitGtElim a * D.isUnitGtElim b ≤ D.isUnitGtElim (a + b) :=
  Submodule.mul_le.2 fun y hy z hz => (D.monotoneWittVector p (PFC p) D.n (Option α) D.Field (rangeEqTop D)).2.2.1 a
      b y z hy hz
section OfEquivEquivCond
open Arithmetic.V.UniformlyEncardCond (OfEquivEquivCond)
variable {η S : Type} [CommRing S] [Algebra (PFC p) S] {x : η → WittVector p S}
/-- 借助单调性证明OfEquivEquivCond。 -/
private theorem subfieldAux_88 {c c' : ℝ} {a : WittVector p S} (h : OfEquivEquivCond p (PFC p) D.n x c a)
    (hc : c ≤ c') :
    OfEquivEquivCond p (PFC p) D.n x c' a := fun j hj =>
  (D.monotoneWittVector p (PFC p) D.n η S x).1 (by gcongr) (h j hj)
/-- 改写后证明OfEquivEquivCond。 -/
private theorem wittVectorAlgebraMap_2 (w : WittVector p (PFC p)) :
    OfEquivEquivCond p (PFC p) D.n x 0 (WittVector.map (algebraMap (PFC p) S) w) := fun j _ => by
  rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one, zero_mul, zero_div]
  exact Submodule.smul_mem _ _ (D.monotoneWittVector p (PFC p) D.n η S x).2.1
/-- 用归纳法证明OfEquivEquivCond。 -/
private theorem cardMembership_2 {σ : Type} (y : σ → WittVector p S)
    (hy : ∀ a, OfEquivEquivCond p (PFC p) D.n x 1 (y a))
    (m : σ → ℕ) (s : Finset σ) : OfEquivEquivCond p (PFC p) D.n x (∑ i ∈ s, m i : ℕ) (∏ i ∈ s, y i ^ m i) := by
  classical
  have L := D.monotoneWittVector p (PFC p) D.n η S x
  induction s using Finset.induction_on with
  | empty => simpa using L.2.2.2.2.1 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    refine L.2.2.2.2.2.2.1 _ _ _ _ ?_ ih
    clear ih
    induction m i with
    | zero => simpa using L.2.2.2.2.1 1
    | succ e he =>
      rw [pow_succ]
      exact L.2.2.2.2.2.2.1 e 1 _ _ he (by exact_mod_cast hy i)
/-- 改写后证明OfEquivEquivCond。 -/
private theorem subfieldAux_58 {σ : Type} [Fintype σ] (y : σ → WittVector p S)
    (hy : ∀ a, OfEquivEquivCond p (PFC p) D.n x 1 (y a)) {M : ℕ} (P : MvPolynomial σ (WittVectorSubfieldCarrier p))
    (hP : P.totalDegree ≤ M) :
    OfEquivEquivCond p (PFC p) D.n x M (mvPolyWittVector p (PFC p) y P) := by
  have L := D.monotoneWittVector p (PFC p) D.n η S x
  rw [mvPolyWittVector, coe_eval₂Hom, eval₂_eq']
  refine Finset.sum_induction _ (OfEquivEquivCond p (PFC p) D.n x M)
      (fun a b ha hb => (L.2.2.2.2.2.1 M a b ha hb).1)
    (subfieldAux_88 D (by simpa using L.2.2.2.2.1 0) (Nat.cast_nonneg M)) fun d hd => ?_
  have hdegAux : (∑ i, d i : ℕ) ≤ M := by
    have := le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact this.trans hP
  have := L.2.2.2.2.2.2.1 0 _ _ _ (by exact_mod_cast wittVectorAlgebraMap_2 D (P.coeff d))
      (cardMembership_2 D y hy d Finset.univ)
  exact subfieldAux_88 D this (by exact_mod_cast (zero_add _).le.trans hdegAux)
end OfEquivEquivCond
open Arithmetic.V.UniformlyEncardCond (OfEquivEquivCond) in
/-- 改写后证明属于D.isUnitGtElim。 -/
theorem addMembership_6 {b : ℕ} {A : MatCoeffCarrier (PFC p) D.n (α ⊕ β)} (hA : A ∈ smDep p _ (PFC p) 1 b) :
    D.subfieldAux_22 A ∈ D.isUnitGtElim ((D.N + 1) * b : ℕ) := by
  have L := D.monotoneWittVector p (PFC p) D.n (Option α) D.Field (rangeEqTop D)
  have transcendentalAlgebraMap_9 : ∀ a, OfEquivEquivCond p (PFC p) D.n (rangeEqTop D) 1 (D.denAux_2 a) := fun a => L.2.2.2.1 (some a)
  have hptAux : ∀ l, OfEquivEquivCond p (PFC p) D.n (rangeEqTop D) (D.N + 1 : ℕ) (D.val4 l) := by
    rintro (a | l)
    · exact subfieldAux_88 D (transcendentalAlgebraMap_9 a) (by exact_mod_cast Nat.le_add_left 1 D.N)
    · have h := L.2.2.2.2.2.2.1 1 D.N _ _ (by exact_mod_cast L.2.2.2.1 none)
        (subfieldAux_58 D D.denAux_2 transcendentalAlgebraMap_9 (D.num l) (D.num_le l))
      rw [add_comm] at h
      exact h
  have h := L.2.2.2.2.2.2.2 (α ⊕ β) D.val4 (D.N + 1) b hptAux (Submodule.mem_map_of_mem hA)
  rw [idealEq_10, Nat.cast_mul]
  exact h
open Arithmetic.V.UniformlyEncardCond (OfEquivEquivCond) in
/-- 改写后证明D.evalEqZero_4的上界。 -/
theorem mulBoundAux_45 : D.evalEqZero_4 ≤ D.isUnitGtElim (D.N * D.k : ℕ) := by
  have L := D.monotoneWittVector p (PFC p) D.n (Option α) D.Field (rangeEqTop D)
  have hr : ∀ i, OfEquivEquivCond p (PFC p) D.n (rangeEqTop D) D.N (mvPolyWittVector p (PFC p) D.denAux_2 (D.ρ i)) :=
      fun i =>
    subfieldAux_58 D D.denAux_2 (fun a => L.2.2.2.1 (some a)) (D.ρ i) (D.hTotalDegreeLeN i)
  refine (Submodule.map_mono inf_le_right).trans ?_
  rw [idealEq_10]
  push_cast
  exact L.2.2.2.2.2.2.2 κ _ D.N D.k hr
/-- 改写后证明ev恒等式。 -/
private theorem sfE {ι S S' : Type} [CommRing S] [Algebra (PFC p) S] [CommRing S']
    [Algebra (PFC p) S']
    (f : S →ₐ[PFC p] S') (z : Pt p ι S) (Q : MatCoeffCarrier (PFC p) D.n ι) :
    f (ev (PFC p) _ z Q) = ev (PFC p) _ (fun l => WittVector.map f.toRingHom (z l)) Q := by
  unfold ev
  rw [← AlgHom.comp_apply, comp_aeval]
  simp [WittVector.map_coeff]
/-- 用外延性验证WittVector.map恒等式。 -/
private theorem wittVectorEqSubfield {σ S S' : Type} [CommRing S] [Algebra (PFC p) S] [CommRing S']
    [Algebra (PFC p) S']
    (f : S →ₐ[PFC p] S') (z : σ → WittVector p S) (P : MvPolynomial σ (WittVectorSubfieldCarrier p)) :
    WittVector.map f.toRingHom (mvPolyWittVector p (PFC p) z P) =
      mvPolyWittVector p (PFC p) (fun a => WittVector.map f.toRingHom (z a)) P := by
  unfold mvPolyWittVector
  rw [← RingHom.comp_apply, comp_eval₂Hom]
  congr 2
  refine RingHom.ext fun w => WittVector.ext fun j => ?_
  simp [WittVector.map_coeff]
open Arithmetic.V.UniformlyEncardCond (OfEquivEquivCond) in
/-- 逐点验证所需的Z存在。 -/
theorem monicEqZero {y : D.Field} (hy : y ∈ D.evalEqZero_4) (hk : D.k ≤ D.k') :
    ∃ Z : MatCoeffCarrier (PFC p) D.n α, Z ∈ smDep p _ (PFC p) 1 (D.N * D.k : ℕ) ∧ algebraMap _ D.Field Z = y ∧
      D.mvPolyElimInr Z ∈ D.submodSubfield_9 := by
  obtain ⟨G, hG, rfl⟩ := hy
  set r : Pt p κ (MatCoeffCarrier (PFC p) D.n α) := fun i => mvPolyWittVector p (PFC p) (aevalId p _ (PFC p)) (D.ρ i) with hr
  refine ⟨ev (PFC p) _ r G, ?_, ?_, ?_⟩
  · have L := D.monotoneWittVector p (PFC p) D.n α (MatCoeffCarrier (PFC p) D.n α) (aevalId p _ (PFC p))
    have hinAux : ∀ i, OfEquivEquivCond p (PFC p) D.n (aevalId p _ (PFC p)) D.N (r i) := fun i =>
      subfieldAux_58 D _ (fun a => L.2.2.2.1 a) (D.ρ i) (D.hTotalDegreeLeN i)
    obtain ⟨Z, hZImpl, he⟩ := L.2.2.2.2.2.2.2 κ r D.N D.k hinAux (Submodule.mem_map_of_mem hG.2)
    have heAux : ev (PFC p) _ r G = Z := by simpa [depEqQ] using he.symm
    rw [heAux, Nat.cast_mul]
    exact hZImpl
  · have h := sfE D (IsScalarTower.toAlgHom (PFC p) (MatCoeffCarrier (PFC p) D.n α) D.Field) r G
    rw [IsScalarTower.coe_toAlgHom'] at h
    rw [h]
    show ev (PFC p) _ _ G = ev (PFC p) _ (fun i => mvPolyWittVector p (PFC p) D.denAux_2 (D.ρ i)) G
    congr 2
    funext i
    exact wittVectorEqSubfield _ _ (D.ρ i)
  · have hinj : Function.Injective fun a : α => (Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool) :=
        fun a b h => by
      simpa using h
    have hinjImpl : Function.Injective fun i : κ => (some (Sum.inr i) : Option (β ⊕ κ)) :=
        fun a b h => by
      simpa using h
    have hEqAux : ∀ i, Arithmetic.submoduleMatrix.Core.rowAux D.n (WittVector.map
        (pull p (PFC p) D.n fun a : α => (Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool)).toRingHom
        (r i)) (D.valueEqZero_46 (some (.inr i))) := fun i j _ => by
      congr 1
      simp only [hr, valueEqZero_46, mvPolyAux_88, mvPolyWittVector, coe_eval₂Hom, eval₂_rename,
          MvPolynomial.algebraMap_eq]
      exact Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory.wittVectorEqEval D.n _ id (D.ρ i)
    have h := (D.primeCharP_2 _ hinj).2.2.2.2 _ r D.valueEqZero_46 D.k hinjImpl hEqAux
    exact Arithmetic.submoduleMatrix.IntegerPointTransfer.unfoldSubmodLe hk _
        (h (Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hG)))
end Data
end Arithmetic.FixedDegree.RelativeFormEffectiveFormCond
end
end

/- P.M11819 -/
/- 在正特征下逐步消去多项式变量。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree.RelativeFormEffectiveFormCond
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.AllDegreesForm
open Arithmetic.V.UniformlyEncardCond (submodAux_17)
open APF.ResGeo (PFC)
namespace CardPrimeCond_3
open Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory
variable {p : ℕ} [Fact p.Prime]
/-- 由整数约束推出属于smDep。 -/
theorem depMembership_4 {ι : Type} {n : ℕ} (hn : 0 < n) (l : ι) :
    grpOver p (fun _ : ι => n) (PFC p) (X l) ∈ smDep p _ (PFC p) 1 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using grpOverMemSubmodDep_2 (p := p) (K := PFC p) m
      (X l : MvPolynomial ι (PFC p)) 1 1 zero_le_one
    fun _ _ => le_rfl
/-- 由整数约束推出属于smDep。 -/
theorem denMembership {α : Type} {n N : ℕ} (hn : 0 < n) (den : MvPolynomial α (WittVectorSubfieldCarrier p))
    (hN : den.totalDegree ≤ N) :
    (mvPolyWittVector p (PFC p) (aevalId p (fun _ : α => n) (PFC p)) den).coeff 0 ^ p ^ (n - 1) ∈
      smDep p (fun _ : α => n) (PFC p) 1 N := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := wittVectorEqGrpOver (p := p) (K := PFC p) m (id : α → α) den
  rw [rename_id, wittVectorEqCoeff_3] at h
  rw [Nat.add_sub_cancel, mvPolyWittVector, MvPolynomial.algebraMap_eq, coe_eval₂Hom]
  simp only [id_eq, AlgHom.id_apply] at h
  rw [h]
  refine Arithmetic.V.DegreeOneTransfer.MemMulMemMulInductionOnTheory.qMemDep
      (grpOverMemSubmodDep_2 (p := p) (K := PFC p) m
    (map (wittVector_25 (PFC p) m) den) 1 1 zero_le_one fun _ _ => le_rfl) ?_
  rw [one_mul]
  exact_mod_cast (mvPolyLeTotalDegree _ den).trans hN
/-- 整理多项式得属于smDep。 -/
theorem aMemMul {ι : Type} {n : ℕ} {ω : ι → ℝ} {t₀ c : ℝ} {A : MatCoeffCarrier (PFC p) n ι} (h₀ : 0 ≤ t₀)
    (hω : ∀ l, ω l ≤ t₀) (h : A ∈ smDep p _ (PFC p) 1 c) : A ∈ smDep p _ (PFC p) ω (t₀ * c) := by
  refine depIffSupp.2 fun a ha => (suppLeSumLe hω a).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (depIffSupp.1 h a ha) h₀)
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring
end CardPrimeCond_3
namespace Data
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data p α β κ)
open Arithmetic.submoduleMatrix.IntegerPointTransfer (xMemDep xMemDep_2 depMembership_2)
open Arithmetic.V.DegreeOneTransfer.MemMulMemMulInductionOnTheory (qMemDep prodMemSubmodDep)
/-- 验证属于D.isUnitGtElim。 -/
private theorem prodMemMul_2 {w : ℝ} : ∀ {L : ℕ} (x : Fin L → MatCoeffCarrier (PFC p) D.n (α ⊕ β)),
    (∀ i, D.subfieldAux_22 (x i) ∈ D.isUnitGtElim w) → D.subfieldAux_22 (∏ i, x i) ∈ D.isUnitGtElim (L * w)
  | 0, _, _ => by simpa using D.mvPolyMemIdeal
  | L + 1, x, hx => by
    rw [Fin.prod_univ_succ, map_mul]
    refine D.iSupMonoLe (le_of_eq (by push_cast; ring))
        (D.idealBound_5 _ _ (Submodule.mul_mem_mul (hx 0)
      (prodMemMul_2 (fun i => x i.succ) fun i => hx i.succ)))
/-- 改写后证明属于D.isUnitGtElim。 -/
private theorem mulMemAdd_14 {M : Submodule (PFC p) D.Field} {a b : ℝ} {x y : D.Field}
    (hx : x ∈ M * D.isUnitGtElim a)
    (hy : y ∈ D.isUnitGtElim b) : x * y ∈ M * D.isUnitGtElim (a + b) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at h
  exact (mul_le_mul' le_rfl (D.idealBound_5 a b) : _ ≤ _) h
/-- 改写后证明属于D.isUnitGtElim。 -/
private theorem mulMemPow_2 {M : Submodule (PFC p) D.Field} {m : ℕ} {a b : ℝ}
    {x y : D.Field}
    (hx : x ∈ M * D.isUnitGtElim a) (hy : y ∈ M ^ m * D.isUnitGtElim b) : x * y ∈ M ^ (m + 1) * D.isUnitGtElim (a + b) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_mul_mul_comm, ← pow_succ'] at h
  exact (mul_le_mul' le_rfl (D.idealBound_5 a b) : _ ≤ _) h
/-- 验证幂的上界。 -/
private theorem powLeMul_34 {M : Submodule (PFC p) D.Field} {c : ℝ} (h : M ≤ D.isUnitGtElim c) :
    ∀ m : ℕ, M ^ m ≤ D.isUnitGtElim (m * c)
  | 0 => by simpa using Submodule.one_le.2 D.mvPolyMemIdeal
  | m + 1 => by
    rw [pow_succ]
    exact (mul_le_mul' (powLeMul_34 h m) h).trans ((D.idealBound_5 _ _).trans
      (D.iSupMonoLe (le_of_eq (by push_cast; ring))))
/-- 用归纳法证明所需的W存在。 -/
private theorem supportEqFinsupp (M : Submodule (PFC p) D.Field) {k w : ℝ} (u : MatCoeffCarrier (PFC p) D.n (α ⊕ β))
    (hu : u ∈ smDep p _ (PFC p) 1 1) : ∀ (L : ℕ) (r v : Fin L → MatCoeffCarrier (PFC p) D.n (α ⊕ β)),
    (∀ i, r i ∈ smDep p _ (PFC p) 1 k) → (∀ i, v i ∈ smDep p _ (PFC p) 1 (k + 1)) →
    (∀ i, D.subfieldAux_22 (u * r i + v i) ∈ D.isUnitGtElim w) → (∀ i, D.subfieldAux_22 (u * r i) ∈ D.isUnitGtElim w) →
    (∀ i, D.subfieldAux_22 (v i) ∈ M * D.isUnitGtElim w) → ∀ e m : ℕ, e + m = L →
    ∃ W ∈ smDep p _ (PFC p) 1 (L * (k + 1) - e),
      D.subfieldAux_22 (∏ i, (u * r i + v i) - u ^ e * W) ∈ M ^ m * D.isUnitGtElim (L * w) := by
  intro L
  induction L with
  | zero =>
    intro r v _ _ _ _ _ e m h
    obtain ⟨rfl, rfl⟩ : e = 0 ∧ m = 0 := by omega
    exact ⟨1, depMembership_2 (by simp), by simp⟩
  | succ L ih =>
    intro r v hr hvAux hx valueNeZero_14 hExpEq_5 e m h
    have hx' : ∀ i, u * r i + v i ∈ smDep p _ (PFC p) 1 (k + 1) := fun i =>
      (add_mem) (qMemDep (mulDep hu (hr i)) (by linarith)) (hvAux i)
    rcases e with _ | e
    · refine ⟨∏ i, (u * r i + v i), ?_, by simp⟩
      have := prodMemSubmodDep (fun i => u * r i + v i) hx'
      simpa using this
    rcases m with _ | m
    · refine ⟨0, zero_mem _, ?_⟩
      rw [mul_zero, sub_zero, pow_zero, one_mul]
      exact D.prodMemMul_2 _ hx
    obtain ⟨W₁, hW₁, h₁⟩ := ih (fun i => r i.succ) (fun i => v i.succ) (fun i => hr _)
        (fun i => hvAux _)
      (fun i => hx _) (fun i => valueNeZero_14 _) (fun i => hExpEq_5 _) e (m + 1) (by omega)
    obtain ⟨W₂, hW₂, h₂⟩ := ih (fun i => r i.succ) (fun i => v i.succ) (fun i => hr _)
        (fun i => hvAux _)
      (fun i => hx _) (fun i => valueNeZero_14 _) (fun i => hExpEq_5 _) (e + 1) m (by omega)
    refine ⟨r 0 * W₁ + v 0 * W₂, add_mem ?_ ?_, ?_⟩
    · exact qMemDep (mulDep (hr 0) hW₁) (by push_cast; linarith)
    · exact qMemDep (mulDep (hvAux 0) hW₂) (by push_cast; linarith)
    have e1 : ∏ i, (u * r i + v i) - u ^ (e + 1) * (r 0 * W₁ + v 0 * W₂) =
        (∏ i : Fin L, (u * r i.succ + v i.succ) - u ^ e * W₁) * (u * r 0) +
          v 0 * (∏ i : Fin L, (u * r i.succ + v i.succ) - u ^ (e + 1) * W₂) := by
      rw [Fin.prod_univ_succ]
      ring
    rw [e1, map_add]
    refine add_mem ?_ ?_
    · rw [map_mul D.subfieldAux_22 _ (u * r 0)]
      exact (mul_le_mul' le_rfl (D.iSupMonoLe (le_of_eq (by push_cast; ring))) : _ ≤ _)
        (D.mulMemAdd_14 h₁ (valueNeZero_14 0))
    · rw [map_mul D.subfieldAux_22 (v 0)]
      exact (mul_le_mul' le_rfl (D.iSupMonoLe (le_of_eq (by push_cast; ring))) : _ ≤ _)
        (D.mulMemPow_2 (hExpEq_5 0) h₂)
/-- 由多项式不等式推出幂至少为一。 -/
private theorem addLtCard {n N T c constZeroA : ℕ} (hT : 1 ≤ T) (hB0 : constZeroA ≤ T)
    (hc : 4 * (n + 1) * (n * N + 1) * T + n * N + N + 1 ≤ c) :
    1 ≤ (n * N + 1) * T ∧ 2 * ((n * N + 1) * T) ≤ c ∧ n * constZeroA * N ≤ (n * N + 1) * T ∧
      n * T - n * constZeroA + (n * constZeroA + n * (2 * ((n * N + 1) * T) - 1)) ≤ c ∧
      2 * ((n * N + 1) * T) + n * N * (2 * ((n * N + 1) * T)) + (n * T - n * constZeroA) * N ≤ 2 * c ^ 2 ∧
      c ^ 2 + n * (2 * ((n * N + 1) * T)) * N ≤ 2 * c ^ 2 := by
  obtain ⟨s, hs⟩ : ∃ s, s = n * N + 1 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = s * T := ⟨_, rfl⟩
  rw [← hs, mul_assoc (4 * (n + 1)), ← hX] at hc
  rw [← hs, ← hX]
  have hs1 : 1 ≤ s := by omega
  have isometryAux_8 : T ≤ X := by rw [hX]; exact Nat.le_mul_of_pos_left _ hs1
  have hSumSupp : s ≤ X := by rw [hX]; exact Nat.le_mul_of_pos_right _ hT
  have h4 : 4 * (n + 1) * X = 4 * (n * X) + 4 * X := by ring
  have hnB : n * constZeroA ≤ n * T := Nat.mul_le_mul_left _ hB0
  have hLogBd39 : n * T ≤ n * X := Nat.mul_le_mul_left _ isometryAux_8
  have hnN : n * N < s := by omega
  have hNX : n * N * X ≤ s * X := Nat.mul_le_mul_right _ hnN.le
  have h3 : n * constZeroA * N ≤ X := by
    calc n * constZeroA * N ≤ n * T * N := Nat.mul_le_mul_right _ hnB
      _ = n * N * T := by ring
      _ ≤ s * T := Nat.mul_le_mul_right _ hnN.le
      _ = X := hX.symm
  have hn2 : n * (2 * X - 1) ≤ 2 * (n * X) := by
    rw [Nat.mul_sub, mul_one]
    have : n * (2 * X) = 2 * (n * X) := by ring
    omega
  have hcc : 16 * (s * X) ≤ c * c := by
    have := Nat.mul_le_mul (show 4 * X ≤ c by omega) (show 4 * s ≤ c by omega)
    nlinarith
  have hMulEqLeMulOfPosLeft_3 : X ≤ s * X := Nat.le_mul_of_pos_left _ hs1
  have hadmAux : (n * T - n * constZeroA) * N ≤ X := by
    calc (n * T - n * constZeroA) * N ≤ n * T * N := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ = n * N * T := by ring
      _ ≤ s * T := Nat.mul_le_mul_right _ hnN.le
      _ = X := hX.symm
  have e1 : n * N * (2 * X) = 2 * (n * N * X) := by ring
  have e2 : n * (2 * X) * N = 2 * (n * N * X) := by ring
  rw [sq]
  refine ⟨by rw [hX]; exact Nat.mul_le_mul hs1 hT, by omega, h3, by omega, by omega, by omega⟩
/-- 由多项式不等式推出属于D.dAt。 -/
private theorem dataAtMembership (𝒞 : ℕ → Submodule (PFC p) D.Field)
    (h𝒞 : D.LenSubfieldCond 𝒞) {a : ℕ}
    (ha : a < D.len) (lenAux_12 : D.ContainsSpecialLinearNumField 𝒞 a) {d : ℕ} (hd : d ≤ D.matrixEqLen)
    {A : MatCoeffCarrier (PFC p) D.n (α ⊕ β)}
    (hA : A ∈ smDep p _ (PFC p) 1 d)
    (hy : D.subfieldAux_22 A ∈ (𝒞 a ⊔ D.evalEqZero_4) ^ ((D.H + 2) ^ a) * D.isUnitGtElim (D.polynomialMvPoly_7 a)) :
    D.subfieldAux_34 (D.T A) ∈ D.dAt (3 * a + 1) := by
  have hn := D.nStrictBound
  have hpullImpl := D.primeCharP_2 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective
  obtain ⟨constZeroA, hB0⟩ : ∃ constZeroA, constZeroA = (D.H + 2) ^ a * ((D.N + 1) * D.k) + D.polynomialMvPoly_7 a := ⟨_, rfl⟩
  have hConstantZeroEq_2 : constZeroA ≤ D.matrixEqLen := by rw [hB0]; have := D.powBoundAux_149 ha.le; omega
  have htop : 1 ≤ D.matrixEqLen := by
    have : 0 < D.matrixEqLen := by unfold matrixEqLen matrixEq_59; positivity
    omega
  have hc := D.addBound_59
  have hq : 4 * (D.n + 1) * (D.n * D.N + 1) * D.matrixEqLen + D.n * D.N + D.N + 1 ≤ D.c :=
    le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < D.t + 1)) hc
  obtain ⟨hb1, hbc, heN, hEcAux, hK1, hK2⟩ := addLtCard htop hConstantZeroEq_2 hq
  obtain ⟨b, hb⟩ : ∃ b, b = (D.n * D.N + 1) * D.matrixEqLen := ⟨_, rfl⟩
  rw [← hb] at hb1 hbc heN hEcAux hK1 hK2
  have hLeTransEq_55 : D.c ≤ D.k' := le_trans (Nat.le_self_pow (by norm_num) _) D.hPowBound_30
  have hEqAux_35 : D.matrixEqLen ≤ b := by rw [hb]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hByEq_172 : 𝒞 a ≤ D.isUnitGtElim D.k := by
    rcases a with _ | a
    · rw [h𝒞.1]; exact bot_le
    · exact (h𝒞.2.1 a (by omega)).1
  have hkN : (D.k : ℝ) ≤ ((D.N + 1) * D.k : ℕ) := by
    exact_mod_cast Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have integerAux_15 : ((D.N * D.k : ℕ) : ℝ) ≤ ((D.N + 1) * D.k : ℕ) := by
    exact_mod_cast Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hAddEq_49 : 𝒞 a ⊔ D.evalEqZero_4 ≤ D.isUnitGtElim ((D.N + 1) * D.k : ℕ) :=
    sup_le (hByEq_172.trans (D.iSupMonoLe hkN)) (D.mulBoundAux_45.trans (D.iSupMonoLe integerAux_15))
  have hyBAux : D.subfieldAux_22 A ∈ D.isUnitGtElim constZeroA := by
    have := (mul_le_mul' (D.powLeMul_34 hAddEq_49 _) le_rfl : _ ≤ _) hy
    exact D.iSupMonoLe (le_of_eq (by rw [hB0]; push_cast; ring)) (D.idealBound_5 _ _ this)
  obtain ⟨LatticeSubmoduleCondition, hAevalGtElim, hOneComp⟩ := D.mvPolyEq_29 hyBAux
  have hConstantZeroEqMulLeMulLeft : D.n * constZeroA ≤ D.mvPolyAux_80 := Nat.mul_le_mul_left _ hConstantZeroEq_2
  have htrAux := D.transfer (b := b) (e := D.n * constZeroA) hb1 (hbc.trans (by nlinarith [hLeTransEq_55])) heN
    (qMemDep hA (by exact_mod_cast hd.trans hEqAux_35))
    (qMemDep hAevalGtElim (by rw [hb]; exact_mod_cast Nat.mul_le_mul_left _ hConstantZeroEq_2)) hOneComp.symm
  have hQ := lenAux_12 _ hy (LatticeSubmoduleCondition * D.subfieldAux_12 ^ (D.mvPolyAux_80 - D.n * constZeroA)) (by
    rw [map_mul, hOneComp, map_pow]
    conv_rhs => rw [← Nat.add_sub_cancel' hConstantZeroEqMulLeMulLeft, pow_add]
    ring)
  have hDifferentiableOnStrictBound : D.mvPolyElimInr D.subfieldAux_12 ∈ smDep p _ (PFC p) 1 D.N :=
    (D.primeCharP_2 _ (Sum.inl_injective.comp Sum.inl_injective)).1 1 D.N _
      (by rw [Pi.one_comp]; exact CardPrimeCond_3.denMembership hn D.den D.hDenLeN)
  have hE : D.mvPolyElimInr D.subfieldAux_12 ^ ((D.mvPolyAux_80 - D.n * constZeroA) + (D.n * constZeroA + D.n * (2 * b - 1))) *
      D.subfieldAux_34 (D.T A) ∈ (D.dAt (3 * a) ⊔ D.submodSubfield_9) * smDep p _ (PFC p) 1
          ((2 * D.c ^ 2 : ℕ) : ℝ) := by
    have e2 : D.mvPolyElimInr D.subfieldAux_12 ^ ((D.mvPolyAux_80 - D.n * constZeroA) + (D.n * constZeroA + D.n * (2 * b - 1))) *
        D.subfieldAux_34 (D.T A) = (D.mvPolyElimInr D.subfieldAux_12 ^ (D.n * constZeroA + D.n * (2 * b - 1)) * D.subfieldAux_34
            (D.T A) -
          D.mvPolyElimInr D.subfieldAux_12 ^ (D.n * (2 * b)) * D.mvPolyElimInr LatticeSubmoduleCondition) * D.mvPolyElimInr
              D.subfieldAux_12 ^ (D.mvPolyAux_80 - D.n * constZeroA) +
        D.mvPolyElimInr (LatticeSubmoduleCondition * D.subfieldAux_12 ^ (D.mvPolyAux_80 - D.n * constZeroA)) * D.mvPolyElimInr
            D.subfieldAux_12 ^ (D.n * (2 * b)) := by
      rw [map_mul, map_pow]
      ring
    rw [e2]
    refine add_mem (xMemDep le_sup_right ?_
      (Arithmetic.V.DegreeOneTransfer.MemMulMemMulInductionOnTheory.mulMemDep_2 htrAux (powDep hDifferentiableOnStrictBound _)))
      (xMemDep le_rfl ?_ (Arithmetic.V.DegreeOneTransfer.MemMulMemMulInductionOnTheory.mulMemDep_2 hQ
          (powDep hDifferentiableOnStrictBound _)))
    · rw [mvPolyAux_80]; exact_mod_cast hK1
    · exact_mod_cast hK2
  have hdc : d + (D.n * D.N + D.N + 1) ≤ D.c := by
    have : D.matrixEqLen ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.matrixEqLen :=
        Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hBc : D.subfieldAux_34 (D.T A) ∈ smDep p _ (PFC p) 1 D.c := by
    have h1 := D.natDegreeLeAdd 1 1 _ A zero_le_one (fun _ => by simp) hA
    refine qMemDep (hpullImpl.1 1 _ _ (by rw [Pi.one_comp]; exact h1)) ?_
    rw [one_mul]; exact_mod_cast hdc
  have hBMemSubmodDep : D.subfieldAux_34 (D.T A) ∈ smDep p _ (PFC p) D.τ D.c := by
    have h0 := CardPrimeCond_3.aMemMul (ω := D.τ ∘ Sum.inl) (Nat.cast_nonneg D.t)
        (fun l => (D.hValueNonneg_11 _).2) hA
    have h1 := D.natDegreeLeAdd (D.τ ∘ Sum.inl) D.t _ A (Nat.cast_nonneg _) (fun l => D.hValueNonneg_11 _) h0
    refine qMemDep (hpullImpl.1 D.τ _ _ h1) ?_
    have h2 : D.t * (d + (D.n * D.N + D.N + 1)) ≤ D.c := by
      have : D.t * (d + (D.n * D.N + D.N + 1)) ≤
          (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.matrixEqLen + D.n * D.N + D.N + 1) := by
        have : D.matrixEqLen ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.matrixEqLen :=
            Nat.le_mul_of_pos_left _ (by positivity)
        exact Nat.mul_le_mul (Nat.le_succ _) (by omega)
      omega
    have h3 : ((D.t * (d + (D.n * D.N + D.N + 1)) : ℕ) : ℝ) ≤ D.c := by exact_mod_cast h2
    push_cast at h3 ⊢
    linarith
  exact D.bMemDataAt (j := 3 * a) (by omega)
      (by rw [mvPolyAux_80]; exact hEcAux) le_rfl hBc hBMemSubmodDep hE
/-- 由多项式不等式推出属于D.dAt。 -/
theorem prodMemDataAt (𝒞 : ℕ → Submodule (PFC p) D.Field) (h𝒞 : D.LenSubfieldCond 𝒞) {a : ℕ}
    (ha : a < D.len)
    (lenAux_12 : D.ContainsSpecialLinearNumField 𝒞 a) (P R : Fin ((D.H + 1) * (D.H + 2) ^ a) → MatCoeffCarrier (PFC p) D.n (α ⊕ β))
    (hP : ∀ i, P i ∈ smDep p _ (PFC p) (D.τ ∘ .inl) (D.γ a) ∧ P i ∈ smDep p _ (PFC p) 1 D.k ∧
      R i ∈ smDep p _ (PFC p) 1 D.k ∧
      D.subfieldAux_22 (P i - aevalEqInl_2 p (PFC p) D.n (D.u a) * R i) ∈ (𝒞 a ⊔ D.evalEqZero_4) * D.isUnitGtElim D.k) :
    D.subfieldAux_34 (D.T (∏ i, P i)) ∈ D.dAt (3 * a + 2) := by
  have hn := D.nStrictBound
  have h31 : (3 * a + 1) % 3 = 1 := by omega
  have h3a : (3 * a + 1) / 3 = a := by omega
  have hpullImpl := D.primeCharP_2 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective
  obtain ⟨L, hL⟩ : ∃ L, L = (D.H + 1) * (D.H + 2) ^ a := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = D.H * (D.H + 2) ^ a := ⟨_, rfl⟩
  have hw : D.k + 1 ≤ D.matrixEq_59 ∧ (D.N + 1) * D.k ≤ D.matrixEq_59 ∧ (D.N + 1) * (D.k + 1) ≤ D.matrixEq_59 := by
    unfold matrixEq_59
    exact ⟨by nlinarith, Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _),
        Nat.mul_le_mul_right _ (Nat.le_succ _)⟩
  have primeFactorsAux_7 : L * D.matrixEq_59 ≤ D.polynomialMvPoly_7 a := by
    have h1 := D.matrixEqBound ha
    have h2 : (D.H + 2) ^ a ≤ (D.H + 2) ^ (a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : L * D.matrixEq_59 ≤ D.matrixEq_59 * ((D.H + 1) * (D.H + 2) ^ (a + 1)) := by
      rw [hL, mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
    omega
  have hValuedStrictBound := D.powBoundAux_149 ha.le
  have hAddEqBy_32 : L * (D.k + 1) ≤ D.matrixEqLen := by
    have := Nat.mul_le_mul_left L hw.1
    omega
  have hq : D.matrixEqLen + (D.n * D.N + D.N + 1) ≤ D.c := by
    have h1 := D.addBound_59
    have : D.matrixEqLen ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.matrixEqLen :=
        Nat.le_mul_of_pos_left _ (by positivity)
    have := Nat.le_mul_of_pos_left (4 * (D.n + 1) *
        (D.n * D.N + 1) * D.matrixEqLen + D.n * D.N + D.N + 1)
      (by omega : 0 < D.t + 1)
    omega
  have hLeTransEq_55 : D.c ≤ D.k' := le_trans (Nat.le_self_pow (by norm_num) _) D.hPowBound_30
  obtain ⟨ub, hubAux⟩ : ∃ ub, ub = aevalEqInl_2 p (PFC p) D.n (β := β) (D.u a) := ⟨_, rfl⟩
  simp only [← hubAux] at hP
  have hSubmodDepEqBy_4 : ub ∈ smDep p _ (PFC p) 1 1 := by
    rw [hubAux, Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory.grpOverInl]
    exact CardPrimeCond_3.depMembership_4 hn _
  have hPowEq_220 : ∀ (j : ℕ) W, D.T (ub ^ j * W) = ub ^ j * D.T W := by
    intro j W
    rw [hubAux, Arithmetic.V.DegreeOneTransfer.MemMulMemMulInductionOnTheory.pullInl, ← map_pow, D.topLeMapMatrix]
  have hSubfieldEqGrpOver : D.subfieldAux_34 ub = grpOver p _ (PFC p) (X (D.surjIffVal (3 * a + 1))) := by
    have hplAux : D.surjIffVal (3 * a + 1) = .inl (.inl (D.u a)) := by
      simp only [surjIffVal, h31, h3a, ↓reduceIte]
    rw [hplAux, hubAux, Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory.grpOverInl, subfieldAux_34, hpullImpl.2.2.2.1, rename_X]
  have complexAux_8 : D.isUnitGtElim D.k ≤ D.isUnitGtElim D.matrixEq_59 :=
      D.iSupMonoLe (by exact_mod_cast (Nat.le_succ _).trans hw.1)
  have hgen : ∀ {c : ℕ} {A : MatCoeffCarrier (PFC p) D.n (α ⊕ β)}, A ∈ smDep p _ (PFC p) 1 c → (D.N + 1) * c ≤
      D.matrixEq_59 →
      D.subfieldAux_22 A ∈ D.isUnitGtElim D.matrixEq_59 := fun hA algebraMapAux_149 =>
    D.iSupMonoLe (by exact_mod_cast algebraMapAux_149) (D.addMembership_6 hA)
  have valueNeZero_14 : ∀ i, ub * R i ∈ smDep p _ (PFC p) 1 ((D.k + 1 : ℕ) : ℝ) := fun i =>
    qMemDep (mulDep hSubmodDepEqBy_4 (hP i).2.2.1) (by push_cast; linarith)
  obtain ⟨W, hW, hdiff⟩ := D.supportEqFinsupp (𝒞 a ⊔ D.evalEqZero_4) (k := D.k) (w := D.matrixEq_59) ub hSubmodDepEqBy_4 _ R
    (fun i => P i - ub * R i) (fun i => (hP i).2.2.1)
    (fun i => sub_mem (qMemDep (hP i).2.1 (by linarith))
        (qMemDep (valueNeZero_14 i) (by push_cast; linarith)))
    (fun i => by rw [show ub * R i + (P i - ub * R i) = P i by ring]; exact hgen (hP i).2.1 hw.2.1)
    (fun i => hgen (valueNeZero_14 i) hw.2.2) (fun i => (mul_le_mul' le_rfl complexAux_8 : _ ≤ _) (hP i).2.2.2) e
        ((D.H + 2) ^ a)
    (by rw [he]; ring)
  rw [Finset.prod_congr rfl fun i _ => show ub * R i + (P i - ub * R i) = P i by ring] at hdiff
  obtain ⟨A, hA⟩ : ∃ A, A = ∏ i, P i - ub ^ e * W := ⟨_, rfl⟩
  rw [← hA] at hdiff
  have hsplit : ∏ i, P i = ub ^ e * W + A := by rw [hA]; ring
  have indepAux_39 : ((L : ℕ) : ℝ) * D.k ≤ ((L * (D.k + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hAevalEqMulLeMulRight : A ∈ smDep p _ (PFC p) 1 ((L * (D.k + 1) : ℕ) : ℝ) := by
    rw [hA]
    refine sub_mem (qMemDep (prodMemSubmodDep _ fun i => (hP i).2.1)
        (by rw [← hL]; exact indepAux_39))
      (qMemDep (mulDep (powDep hSubmodDepEqBy_4 e) hW) ?_)
    rw [← hL]; push_cast; linarith
  have hB := D.dataAtMembership 𝒞 h𝒞 ha lenAux_12 hAddEqBy_32 hAevalEqMulLeMulRight
    ((mul_le_mul' le_rfl (D.iSupMonoLe (by rw [← hL]; exact_mod_cast primeFactorsAux_7)) : _ ≤ _) hdiff)
  have hXMemBound : ∀ x, x ∈ smDep p _ (PFC p) 1 D.k' → x ∈ smDep p _ (PFC p) D.τ (D.bound (3 * a + 1)) →
      x ∈ (Submodule.span (PFC p) {grpOver p _ (PFC p) (X (D.surjIffVal (3 * a + 1))) ^ D.eeA (3 * a + 1)} ⊔
          D.submodSubfield_9 ⊔
        D.dAt (3 * a + 1)) * smDep p _ (PFC p) 1 D.k' → x ∈ D.dAt (3 * a + 2) := by
    intro x h1 h2 h3
    unfold dAt submodSubfield_6
    exact Arithmetic.submoduleMatrix.IntegerPointTransfer.xMemArith h1 h2 fun _ => h3
  have hdegAux : ∀ {d : ℝ} {F : MatCoeffCarrier (PFC p) D.n (α ⊕ β)}, F ∈ smDep p _ (PFC p) 1 d → d ≤ D.matrixEqLen →
      D.subfieldAux_34 (D.T F) ∈ smDep p _ (PFC p) 1 D.k' := by
    intro d F hF hd
    have h1 := D.natDegreeLeAdd 1 1 _ F zero_le_one (fun _ => by simp) hF
    refine qMemDep (hpullImpl.1 1 _ _ (by rw [Pi.one_comp]; exact h1)) ?_
    have : ((D.matrixEqLen + (D.n * D.N + D.N + 1) : ℕ) : ℝ) ≤ D.k' := by exact_mod_cast hq.trans hLeTransEq_55
    push_cast at this ⊢
    linarith
  refine hXMemBound _ (hdegAux (prodMemSubmodDep _ fun i => (hP i).2.1) ?_) ?_ ?_
  · have : ((L * D.k : ℕ) : ℝ) ≤ D.matrixEqLen := by
      exact_mod_cast (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans hAddEqBy_32
    rw [← hL]; push_cast at this ⊢; linarith
  · have h1 := D.natDegreeLeAdd (D.τ ∘ Sum.inl) D.t _ _ (Nat.cast_nonneg _) (fun l => D.hValueNonneg_11 _)
      (prodMemSubmodDep _ fun i => (hP i).1)
    refine qMemDep (hpullImpl.1 D.τ _ _ h1) (le_of_eq ?_)
    simp only [bound, h31, h3a, ↓reduceIte]
    push_cast
    ring
  · rw [hsplit, map_add, hPowEq_220, map_add, map_mul, map_pow, hSubfieldEqGrpOver,
      show D.eeA (3 * a + 1) = e by simp only [eeA, h31, h3a, ↓reduceIte, he]]
    refine add_mem (Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self _))) (hdegAux hW ?_)) (xMemDep_2 (Nat.cast_nonneg _)
        (Submodule.mem_sup_right hB))
    have : ((L * (D.k + 1) : ℕ) : ℝ) ≤ D.matrixEqLen := by exact_mod_cast hAddEqBy_32
    rw [← hL]; push_cast at this ⊢; linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
end Data
end Arithmetic.FixedDegree.RelativeFormEffectiveFormCond
end
noncomputable section
namespace Arithmetic.FixedDegree.RelativeFormEffectiveFormCond
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.AllDegreesForm
open Arithmetic.V.UniformlyEncardCond (submodAux_17)
open APF.ResGeo (PFC)
namespace Data
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data p α β κ)
/-- 由整数约束推出所需的Q存在。 -/
private theorem algebraMapEq_228 {r w : D.Field} (hr : r ∈ D.evalEqZero_4)
    (hw : w ∈ D.isUnitGtElim D.matrixEqLen) :
    ∃ Q : MatCoeffCarrier (PFC p) D.n α,
      algebraMap _ D.Field Q = algebraMap _ D.Field D.subfieldAux_12 ^ D.mvPolyAux_80 * (r * w) ∧
      D.mvPolyElimInr Q ∈ (D.dAt 0 ⊔ D.submodSubfield_9) * smDep p _ (PFC p) 1 (D.c ^ 2 : ℕ) := by
  have h4 : (D.n * D.N + 1) * D.matrixEqLen ≤ D.c := by
    have e1 : (D.n * D.N + 1) * D.matrixEqLen ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.matrixEqLen := by
      calc (D.n * D.N + 1) * D.matrixEqLen = 1 * ((D.n * D.N + 1) * D.matrixEqLen) := (one_mul _).symm
        _ ≤ 4 * (D.n + 1) * ((D.n * D.N + 1) * D.matrixEqLen) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    have e2 : 4 * (D.n + 1) * (D.n * D.N + 1) * D.matrixEqLen ≤
        (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.matrixEqLen + D.n * D.N + D.N + 1) :=
      calc _ ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.matrixEqLen + D.n * D.N + D.N + 1 := by omega
        _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
    exact e1.trans (e2.trans D.addBound_59)
  have hkkImpl : D.k ≤ D.k' := by
    have h1 : D.k ≤ D.matrixEqLen := by
      have hw : D.k ≤ D.matrixEq_59 := by
        unfold matrixEq_59
        calc D.k ≤ D.k + 1 := Nat.le_succ _
          _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : 1 ≤ (D.H + 2) ^ (2 * D.len) := Nat.one_le_pow _ _ (by omega)
      unfold matrixEqLen
      calc D.k ≤ D.matrixEq_59 := hw
        _ ≤ 2 * D.matrixEq_59 := by omega
        _ ≤ 2 * D.matrixEq_59 * (D.H + 2) ^ (2 * D.len) := Nat.le_mul_of_pos_right _ h2
    have h2 : D.matrixEqLen ≤ (D.n * D.N + 1) * D.matrixEqLen := Nat.le_mul_of_pos_left _ (by omega)
    have h3 : D.c ≤ D.c ^ 3 := Nat.le_self_pow (by norm_num) _
    exact h1.trans (h2.trans (h4.trans (h3.trans D.hPowBound_30)))
  obtain ⟨Z, -, hInrEqElim, hZImpl⟩ := D.monicEqZero hr hkkImpl
  obtain ⟨O, hO, hProdEqBy_2⟩ := D.mvPolyEq_29 hw
  refine ⟨Z * O, ?_, ?_⟩
  · rw [map_mul, hInrEqElim, hProdEqBy_2, mvPolyAux_80]; ring
  rw [map_mul]
  refine Submodule.mul_mem_mul (Submodule.mem_sup_right hZImpl) ?_
  have hO' : D.mvPolyElimInr O ∈ smDep p _ (PFC p) 1 ((D.n * D.N + 1) * D.matrixEqLen : ℕ) :=
    ((D.primeCharP_2 (fun a : α => ((Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool)))
      (Sum.inl_injective.comp Sum.inl_injective)).1 1 _ O hO)
  refine Arithmetic.V.DegreeOneTransfer.MemMulMemMulInductionOnTheory.qMemDep hO' ?_
  have h5 : D.c ≤ D.c ^ 2 := Nat.le_self_pow (by norm_num) _
  exact_mod_cast h4.trans h5
/-- 改写后证明该结论。 -/
theorem powZeroPowOne (𝒞 : ℕ → Submodule (PFC p) D.Field) (h𝒞 : D.LenSubfieldCond 𝒞) : D.ContainsSpecialLinearNumField 𝒞 0 := by
  intro y hy Q hQ
  rw [pow_zero, pow_one, h𝒞.1, bot_sup_eq] at hy
  have hle : D.isUnitGtElim (D.polynomialMvPoly_7 0) ≤ D.isUnitGtElim D.matrixEqLen :=
    D.iSupMonoLe (by
      exact_mod_cast Nat.le_of_add_right_le (D.powBoundAux_149 (Nat.zero_le _)))
  obtain ⟨Q', hQ', hmem⟩ : ∃ Q' : MatCoeffCarrier (PFC p) D.n α,
      algebraMap _ D.Field Q' = algebraMap _ D.Field D.subfieldAux_12 ^ D.mvPolyAux_80 * y ∧
      D.mvPolyElimInr Q' ∈ (D.dAt 0 ⊔ D.submodSubfield_9) * smDep p _ (PFC p) 1 (D.c ^ 2 : ℕ) := by
    refine Submodule.mul_induction_on hy (fun r hr w hw => D.algebraMapEq_228 hr (hle hw)) ?_
    rintro x z ⟨tgtAux, hx, hQx⟩ ⟨subringAux_60, hz, hQz⟩
    exact ⟨tgtAux + subringAux_60, by rw [map_add, hx, hz, mul_add], by rw [map_add]; exact add_mem hQx hQz⟩
  have : Q = Q' := IsFractionRing.injective (MatCoeffCarrier (PFC p) D.n α) D.Field (hQ.trans hQ'.symm)
  subst this
  simpa using hmem
end Data
end Arithmetic.FixedDegree.RelativeFormEffectiveFormCond
end
end

/- P.M32066 -/
/- 在正特征下逐步消去多项式变量。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree.RelativeFormEffectiveFormCond
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.AllDegreesForm
open Arithmetic.V.UniformlyEncardCond (submodAux_17)
open APF.ResGeo (PFC)
namespace Data
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data p α β κ)
/-- 逐点验证系数恒等式。 -/
private theorem subfieldEqEval_3 {ι : Type} (n : ℕ) (z : ι → WittVectorSubfieldCarrier p)
    (F : MvPolynomial ι (WittVectorSubfieldCarrier p)) {j : ℕ}
    (hj : j < n) :
    ev (PFC p) (fun _ : ι => n) z ((eval₂ (WittVector.map C)
        (aevalId p (fun _ : ι => n) (PFC p)) F).coeff j) =
      (eval z F).coeff j := by
  set e : MatCoeffCarrier (PFC p) n ι →+* PFC p := (ev (PFC p) (fun _ : ι => n) z :
      MatCoeffCarrier (PFC p) n ι →+* PFC p) with he
  have h1 : (WittVector.truncate n).comp ((WittVector.map e).comp (WittVector.map C)) =
      (WittVector.truncate n).comp (RingHom.id (WittVectorSubfieldCarrier p)) := by
    ext w i
    simp [WittVector.coeff_truncate, WittVector.map_coeff, e]
  have h2 : (WittVector.truncate n) ∘ (WittVector.map e ∘ aevalId p (fun _ : ι => n) (PFC p)) =
      (WittVector.truncate n) ∘ z := by
    funext l
    ext i
    simp only [Function.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff, aevalId,
        WittVector.coeff_mk, i.2, ↓reduceDIte, e]
    exact aeval_X _ _
  have h3 : WittVector.truncate n (WittVector.map e
      (eval₂ (WittVector.map C) (aevalId p (fun _ : ι => n) (PFC p)) F)) =
      WittVector.truncate n (eval z F) := by
    rw [eval₂_comp_left, eval₂_comp_left, h1, h2]
    exact (eval₂_comp_left (WittVector.truncate n) (RingHom.id _) z F).symm
  have h4 := congrArg (fun w => TruncatedWittVector.coeff (⟨j, hj⟩ : Fin n) w) h3
  simpa [WittVector.coeff_truncate, WittVector.map_coeff, e] using h4
/-- 用反证法证明ev为零。 -/
private theorem subfieldEqZero (x : (α ⊕ β) ⊕ Bool → WittVectorSubfieldCarrier p)
    (hx : ∀ i, eval x (mvPolyAux_88 D.den D.num D.ρ i) = 0)
    {G : MatCoeffCarrier (PFC p) D.n ((α ⊕ β) ⊕ Bool)} (hG : G ∈ D.submodSubfield_9) :
        ev (PFC p) (fun _ => D.n) x G = 0 := by
  obtain ⟨m, hm, rfl⟩ := Submodule.mem_map.1 hG
  have hcomp : (ev (PFC p) (fun _ : (α ⊕ β) ⊕ Bool => D.n) x).comp
      (ev (PFC p) (fun _ : Option (β ⊕ κ) => D.n) D.valueEqZero_46) = aeval fun _ => (0 : PFC p) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, aeval_X]
    change ev (PFC p) (fun _ : (α ⊕ β) ⊕ Bool => D.n) x (aeval _ (X v)) = 0
    rw [aeval_X, Data.valueEqZero_46, subfieldEqEval_3 _ _ _ v.2, hx, WittVector.zero_coeff]
  have h0 : m.coeff 0 = 0 := by
    by_contra h
    have := ((mem_restrictSupport_iff (PFC p)).1 hm.1) (mem_support_iff.2 h)
    simp [idlEqP] at this
    norm_num at this
  change ((ev (PFC p) (fun _ : (α ⊕ β) ⊕ Bool => D.n) x).comp
    (ev (PFC p) (fun _ : Option (β ⊕ κ) => D.n) D.valueEqZero_46)) m = 0
  rw [hcomp, aeval_zero', constantCoeff_eq, h0, map_zero]
/-- 用归纳法证明幂的上界。 -/
private theorem powLeUnitBound (b : ℝ) (m : ℕ) : D.isUnitGtElim b ^ m ≤ D.isUnitGtElim (m * b) := by
  induction m with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact Submodule.one_le.2 D.mvPolyMemIdeal
  | succ m ih =>
    rw [pow_succ]
    exact (mul_le_mul' ih le_rfl).trans ((D.idealBound_5 _ _).trans
        (D.iSupMonoLe (by push_cast; linarith)))
/-- 改写后证明ev恒等式。 -/
private theorem subfieldEqEval_2 (x : (α ⊕ β) ⊕ Bool → WittVectorSubfieldCarrier p) :
    ev (PFC p) (fun _ => D.n) x (D.mvPolyElimInr D.subfieldAux_12) =
      (eval (fun l => x (.inl (.inl l))) D.den).coeff 0 ^ p ^ (D.n - 1) := by
  have hinj : Function.Injective fun a : α => ((Sum.inl (Sum.inl a)) : (α ⊕ β) ⊕ Bool) :=
    fun a b h => Sum.inl_injective (Sum.inl_injective h)
  rw [Data.mvPolyElimInr, (D.primeCharP_2 _ hinj).2.2.1 (PFC p) x, Data.subfieldAux_12, map_pow, mvPolyWittVector,
      coe_eval₂Hom,
    MvPolynomial.algebraMap_eq]
  exact congrArg (· ^ p ^ (D.n - 1)) (subfieldEqEval_3 D.n _ D.den D.nStrictBound)
/-- 改写后证明系数为零。 -/
theorem evalEqZero_46 (𝒞 : ℕ → Submodule (PFC p) D.Field) (h𝒞 : D.LenSubfieldCond 𝒞)
    (lenAux_12 : D.ContainsSpecialLinearNumField 𝒞 D.len)
    (x : (α ⊕ β) ⊕ Bool → WittVectorSubfieldCarrier p) (hx : ∀ i, eval x (mvPolyAux_88 D.den D.num D.ρ i) = 0)
    (hkill : SubmodSubfieldSubfieldCond p D.n (3 * D.len) D.k' x
        (mvPolyAux_88 D.den D.num D.ρ) D.surjIffVal D.eeA D.τ D.bound) :
    (eval (fun l => x (.inl (.inl l))) D.den).coeff 0 = 0 := by
  obtain ⟨-, -, h1⟩ := h𝒞
  have hpowA := Submodule.pow_mem_pow _ h1 ((D.H + 2) ^ D.len)
  rw [one_pow, mul_pow] at hpowA
  have honeA : (1 : D.Field) ∈ (𝒞 D.len ⊔ D.evalEqZero_4) ^ ((D.H + 2) ^ D.len) * D.isUnitGtElim
      (D.polynomialMvPoly_7 D.len) :=
    mul_le_mul' le_rfl ((D.powLeUnitBound _ _).trans
        (D.iSupMonoLe (by exact_mod_cast D.lenBound))) hpowA
  have hQ := lenAux_12 1 honeA (D.subfieldAux_12 ^ D.mvPolyAux_80) (by rw [map_pow, mul_one])
  have htRank : ev (PFC p) (fun _ => D.n) x (D.mvPolyElimInr (D.subfieldAux_12 ^ D.mvPolyAux_80)) = 0 := by
    refine Submodule.mul_induction_on (C := fun y => ev (PFC p) (fun _ => D.n) x y = 0) hQ
      (fun a ha b _ => ?_) (fun a b ha hb => ?_)
    · have ha0 : ev (PFC p) (fun _ => D.n) x a = 0 := by
        obtain ⟨s, hs, r, hr, rfl⟩ := Submodule.mem_sup.1 ha
        rw [map_add, hkill s hs, D.subfieldEqZero x hx hr, add_zero]
      rw [map_mul, ha0, zero_mul]
    · rw [map_add, ha, hb, add_zero]
  rw [map_pow, map_pow, D.subfieldEqEval_2] at htRank
  exact eq_zero_of_pow_eq_zero (eq_zero_of_pow_eq_zero htRank)
end Data
end Arithmetic.FixedDegree.RelativeFormEffectiveFormCond
end
end

/- P.M34219 -/
/- 在正特征下逐步消去多项式变量。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree.RelativeFormEffectiveFormCond
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.AllDegreesForm
open Arithmetic.V.UniformlyEncardCond (submodAux_17)
open APF.ResGeo (PFC)
/-- 由整数约束推出乘积的上界。 -/
private theorem addLePow_23 {n N t T c bAImpl : ℕ} (hT : 2 ≤ T) (hMem_21 : bAImpl ≤ T)
    (hc : (t + 1) * (4 * (n + 1) * (n * N + 1) * T + n * N + N + 1) ≤ c) :
    2 * ((n * N + 1) * bAImpl + 1) ≤ c ∧ n * bAImpl * N ≤ (n * N + 1) * bAImpl + 1 ∧
    2 * ((n * N + 1) * bAImpl + 1) + n * N * (2 * ((n * N + 1) * bAImpl + 1)) + (n * N + 1) * T ≤
        2 * c ^ 2 ∧
    (n * N + 1) * T + (n * bAImpl + n * (2 * ((n * N + 1) * bAImpl + 1) - 1)) * N ≤ 2 * c ^ 2 ∧
    n * (2 * ((n * N + 1) * bAImpl + 1)) + n * bAImpl ≤ c ∧ (n * N + 1) * T ≤ c ∧
        (n * N + 1) * T * t ≤ c := by
  have e1 : n * bAImpl * N = n * N * bAImpl := by ring
  have e2 : (n * bAImpl + n * (2 * ((n * N + 1) * bAImpl + 1) - 1)) * N ≤
      n * N * (bAImpl + 2 * ((n * N + 1) * bAImpl + 1)) := by
    generalize 2 * ((n * N + 1) * bAImpl + 1) = x
    have h1 : n * (x - 1) ≤ n * x := Nat.mul_le_mul_left n (Nat.sub_le x 1)
    calc (n * bAImpl + n * (x - 1)) * N ≤ (n * bAImpl + n * x) * N := Nat.mul_le_mul_right _ (by omega)
      _ = n * N * (bAImpl + x) := by ring
  have e3A : 4 * (n + 1) * (n * N + 1) * T =
      n * (4 * ((n * N + 1) * T)) + 4 * ((n * N + 1) * T) := by ring
  rw [e1]
  rw [e3A] at hc
  refine (fun h => ?_) e2
  clear e2
  generalize n * N = u at hc h ⊢
  have hB : u * bAImpl + bAImpl = (u + 1) * bAImpl := by ring
  have hb : (u + 1) * bAImpl ≤ (u + 1) * T := Nat.mul_le_mul_left _ hMem_21
  have hX : T ≤ (u + 1) * T := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hu : u + 1 ≤ (u + 1) * T := Nat.le_mul_of_pos_right _ (by omega)
  have hX2 : 2 * (u + 1) ≤ (u + 1) * T := by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hT
  have hcY : n * (4 * ((u + 1) * T)) + 4 * ((u + 1) * T) + u + N + 1 ≤ c :=
    le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hc
  have hc1 : u + 1 ≤ c := by omega
  have hc2Aux : 2 * ((u + 1) * bAImpl + 1) + T ≤ c := by omega
  have hcc : c * c ≤ 2 * c ^ 2 := by rw [sq]; omega
  refine ⟨by omega, by omega, ?_, ?_, ?_, by omega, ?_⟩
  · have : 2 * ((u + 1) * bAImpl + 1) + u * (2 * ((u + 1) * bAImpl + 1)) + (u + 1) * T =
        (u + 1) * (2 * ((u + 1) * bAImpl + 1) + T) := by ring
    rw [this]
    exact (Nat.mul_le_mul hc1 hc2Aux).trans hcc
  · have h3 : bAImpl + 2 * ((u + 1) * bAImpl + 1) ≤ c := by omega
    have h4 := Nat.mul_le_mul_left u h3
    have h5 : u * c + c = (u + 1) * c := by ring
    have h6Aux := Nat.mul_le_mul_right c hc1
    omega
  · have h3 : 2 * ((u + 1) * bAImpl + 1) + bAImpl ≤ 4 * ((u + 1) * T) := by omega
    have h4 := Nat.mul_le_mul_left n h3
    have h5 : n * (2 * ((u + 1) * bAImpl + 1)) + n * bAImpl = n * (2 * ((u + 1) * bAImpl + 1) + bAImpl) := by ring
    omega
  · have h3 : (u + 1) * T * t ≤ (t + 1) *
        (n * (4 * ((u + 1) * T)) + 4 * ((u + 1) * T) + u + N + 1) := by
      rw [mul_comm]; exact Nat.mul_le_mul (Nat.le_succ _) (by omega)
    omega
namespace Data
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data p α β κ)
open Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory Arithmetic.submoduleMatrix.IntegerPointTransfer
/-- 组合各分量定义algebE。 -/
private def algebE (j : ℕ) : Submodule (PFC p) D.Field :=
  { carrier := {y | ∃ Q : MatCoeffCarrier (PFC p) D.n α, algebraMap _ D.Field Q =
        algebraMap _ D.Field D.subfieldAux_12 ^ D.mvPolyAux_80 * y ∧
      D.mvPolyElimInr Q ∈ (D.dAt j ⊔ D.submodSubfield_9) * smDep p _ (PFC p) 1 (D.c ^ 2 : ℕ)}
  , add_mem' := by
      rintro y y' ⟨Q, hQ, hl⟩ ⟨Q', hQ', hl'⟩
      exact ⟨Q + Q', by rw [map_add, hQ, hQ', mul_add], by rw [map_add]; exact add_mem hl hl'⟩
    zero_mem' := ⟨0, by simp, by simp⟩
    smul_mem' := by
      rintro r y ⟨Q, hQ, hl⟩
      refine ⟨r • Q, ?_, by rw [map_smul]; exact Submodule.smul_mem _ r hl⟩
      simp only [Algebra.smul_def, map_mul, hQ, ← IsScalarTower.algebraMap_apply]
      ring }
/-- 化简后证明D.dAt的上界。 -/
private theorem dataAtBound_4 (j : ℕ) : D.dAt j ≤ D.dAt (j + 1) := by
  simp only [dAt, submodSubfield_6, Arithmetic.null]
  exact le_sup_left
/-- 整理多项式得乘积的上界。 -/
private theorem dataAtBound_3 (a : ℕ) : D.dAt (3 * a) ≤ D.dAt (3 * (a + 1)) := by
  rw [show 3 * (a + 1) = 3 * a + 1 + 1 + 1 by ring]
  exact (D.dataAtBound_4 _).trans ((D.dataAtBound_4 _).trans (D.dataAtBound_4 _))
/-- 用归纳法证明幂的上界。 -/
private theorem idealBound_10 {b : ℝ} (m : ℕ) : D.isUnitGtElim b ^ m ≤ D.isUnitGtElim (m * b) := by
  induction m with
  | zero => simpa using Submodule.one_le.2 D.mvPolyMemIdeal
  | succ m ih =>
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ((D.idealBound_5 _ _).trans (D.iSupMonoLe ?_))
    push_cast
    linarith
/-- 由多项式不等式推出并的上界。 -/
private theorem addBound_391 (𝒞 : ℕ → Submodule (PFC p) D.Field) (h𝒞 : D.LenSubfieldCond 𝒞) {a : ℕ}
    (ha : a ≤ D.len) :
    𝒞 a ⊔ D.evalEqZero_4 ≤ D.isUnitGtElim ((D.N + 1) * D.k : ℕ) := by
  refine sup_le ?_ (D.mulBoundAux_45.trans (D.iSupMonoLe (Nat.cast_le.2 (by nlinarith))))
  cases a with
  | zero => rw [h𝒞.1]; exact bot_le
  | succ a => exact (h𝒞.2.1 a (by omega)).1.trans (D.iSupMonoLe (Nat.cast_le.2 (by nlinarith)))
/-- 由多项式不等式推出乘积的上界。 -/
private theorem addLeMatrixEq : (D.N + 1) * D.k + D.k ≤ D.matrixEq_59 := by
  unfold matrixEq_59
  nlinarith
/-- 由mul_le_mul'推出并的上界。 -/
private theorem mulLeMatrixEq (𝒞 : ℕ → Submodule (PFC p) D.Field) (h𝒞 : D.LenSubfieldCond 𝒞) {a : ℕ}
    (ha : a ≤ D.len) : (𝒞 a ⊔ D.evalEqZero_4) * D.isUnitGtElim D.k ≤ D.isUnitGtElim D.matrixEq_59 :=
  (mul_le_mul' (D.addBound_391 𝒞 h𝒞 ha) le_rfl).trans ((D.idealBound_5 _ _).trans
    (D.iSupMonoLe (by exact_mod_cast D.addLeMatrixEq)))
/-- 由D.mvPolyEq_29推出所需的Q存在。 -/
private theorem lamEqCoprime {y : D.Field} (hy : y ∈ D.isUnitGtElim D.matrixEqLen) :
    ∃ Q ∈ smDep p (fun _ : α => D.n) (PFC p) 1 ((D.n * D.N + 1) * D.matrixEqLen : ℕ),
      algebraMap _ D.Field Q = algebraMap _ D.Field D.subfieldAux_12 ^ D.mvPolyAux_80 * y :=
  D.mvPolyEq_29 hy
/-- 整理多项式得所需的P存在。 -/
private theorem mvPolyEqValue (𝒞 : ℕ → Submodule (PFC p) D.Field) (h𝒞 : D.LenSubfieldCond 𝒞) {a : ℕ}
    (ha : a < D.len)
    {q : D.Field} (hq : q ∈ 𝒞 (a + 1) ⊔ D.evalEqZero_4) :
    ∃ (P R : MatCoeffCarrier (PFC p) D.n (α ⊕ β)) (o v : D.Field),
      (P ∈ smDep p _ (PFC p) (D.τ ∘ .inl) (D.γ a) ∧ P ∈ smDep p _ (PFC p) 1 D.k ∧
          R ∈ smDep p _ (PFC p) 1 D.k ∧
        D.subfieldAux_22 (P - aevalEqInl_2 p (PFC p) D.n (D.u a) * R) ∈ (𝒞 a ⊔ D.evalEqZero_4) * D.isUnitGtElim D.k) ∧
      o ∈ D.isUnitGtElim D.k ∧ v ∈ (𝒞 a ⊔ D.evalEqZero_4) * D.isUnitGtElim D.k ∧ q = D.subfieldAux_22 P * o + v := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hq
  obtain ⟨P, R, h1, h2, h3, h4, h5⟩ := (h𝒞.2.1 a ha).2 y hy
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 h4
  obtain ⟨o, ho, rfl⟩ := Submodule.mem_span_singleton_mul.1 hy₁
  refine ⟨P, R, o, y₂ + z, ⟨h1, h2, h3, h5⟩, ho, add_mem hy₂ ?_, by ring⟩
  simpa using Submodule.mul_mem_mul (Submodule.mem_sup_right hz)
    (D.iSupMonoLe (Nat.cast_nonneg D.k) D.mvPolyMemIdeal)
/-- 改写后证明D.subfieldAux_34恒等式。 -/
private theorem pullEq_13 (F : MatCoeffCarrier (PFC p) D.n α) : D.subfieldAux_34 (pull p (PFC p) D.n .inl F) =
    D.mvPolyElimInr F := by
  have h1 : pull p (PFC p) D.n (Sum.inl : α → α ⊕ β) F =
      ev (PFC p) _ (fun s => aevalId p (fun _ : α ⊕ β => D.n) (PFC p) (Sum.inl s)) F := rfl
  rw [subfieldAux_34, mvPolyElimInr, h1, Arithmetic.submoduleMatrix.ConstSaturation.pullEqWittVector]
  simp only [Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory.wittVectorEqAevalEq_3]
  rfl
/-- 改写后证明属于smDep。 -/
private theorem subfieldMemSubmodDep_20 : D.mvPolyElimInr D.subfieldAux_12 ∈ smDep p _ (PFC p) 1 D.N := by
  have : CharP (PFC p) p := inferInstance
  rw [← D.pullEq_13, D.pullEqSubfield]
  exact (D.primeCharP_2 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective).1 1 _ _
    (by rw [Pi.one_comp]; exact Arithmetic.V.DegreeOneTransfer.MemMulMemMulInductionOnTheory.denSubmodDep
          (β := β) D.nStrictBound D.hDenLeN)
/-- 由D.primeCharP_2推出属于smDep。 -/
private theorem submodDepMembership_14 {ω : (α ⊕ β) ⊕ Bool → ℝ} {b : ℝ} {Q : MatCoeffCarrier (PFC p) D.n α}
    (hQ : Q ∈ smDep p _ (PFC p) (ω ∘ fun a : α => ((Sum.inl (Sum.inl a)) : (α ⊕ β) ⊕ Bool)) b) :
    D.mvPolyElimInr Q ∈ smDep p _ (PFC p) ω b :=
  (D.primeCharP_2 (fun a : α => ((Sum.inl (Sum.inl a)) : (α ⊕ β) ⊕ Bool))
    (Sum.inl_injective.comp Sum.inl_injective)).1 ω b Q hQ
/-- 整理多项式得属于smDep。 -/
private theorem aMemMul {ι : Type} {ω : ι → ℝ} {t b : ℝ} (ht : 0 ≤ t) (hω : ∀ l, ω l ≤ t)
    {Q : MatCoeffCarrier (PFC p) D.n ι} (h : Q ∈ smDep p _ (PFC p) 1 b) : Q ∈ smDep p _ (PFC p) ω (b * t) := by
  refine depIffSupp.2 fun m hm => (suppLeSumLe (ω' := fun _ => t) hω m).trans ?_
  have e : idlEqP p (fun _ : ι => t) m = idlEqP p 1 m * t := by
    simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Pi.one_apply, one_mul,
        nsmul_eq_mul]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (depIffSupp.1 h m hm) ht
/-- 用归纳法证明属于smDep。 -/
private theorem prodMemDep {ι : Type} (s : Finset ι) (f : ι → MatCoeffCarrier (PFC p) D.n (α ⊕ β)) {b : ℝ}
    (h : ∀ i ∈ s, f i ∈ smDep p _ (PFC p) 1 b) : ∏ i ∈ s, f i ∈ smDep p _ (PFC p) 1 (s.card * b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using depMembership_2 (p := p) (K := PFC p) (ω := 1)
               (dep := fun _ : α ⊕ β => D.n) le_rfl
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    refine Arithmetic.V.DegreeOneTransfer.MemMulMemMulInductionOnTheory.qMemDep
      (mulDep (h i (Finset.mem_insert_self i s))
          (ih fun j hj => h j (Finset.mem_insert_of_mem hj))) (le_of_eq ?_)
    push_cast
    ring
/-- 用归纳法证明Submodule至多为一。 -/
private theorem submodLeOne (m : ℕ) : (m : Submodule (PFC p) D.Field) ≤ 1 := by
  induction m with
  | zero => rw [Nat.cast_zero, Submodule.zero_eq_bot]; exact bot_le
  | succ m ih => rw [Nat.cast_succ, Submodule.add_eq_sup]; exact sup_le ih le_rfl
/-- 由mul_le_mul'推出乘积的上界。 -/
private theorem mulLeAdd_32 {A B : Submodule (PFC p) D.Field} {x y : ℝ} (hA : A ≤ D.isUnitGtElim x)
    (hB : B ≤ D.isUnitGtElim y) :
    A * B ≤ D.isUnitGtElim (x + y) :=
  (mul_le_mul' hA hB).trans (D.idealBound_5 x y)
/-- 要求所需的R存在。 -/
private def IntLog (𝒞 : ℕ → Submodule (PFC p) D.Field) (a : ℕ) (P : MatCoeffCarrier (PFC p) D.n (α ⊕ β)) : Prop :=
  ∃ R : MatCoeffCarrier (PFC p) D.n (α ⊕ β), P ∈ smDep p _ (PFC p) (D.τ ∘ .inl) (D.γ a) ∧ P ∈ smDep p _ (PFC p) 1 D.k ∧
    R ∈ smDep p _ (PFC p) 1 D.k ∧ D.subfieldAux_22 (P - aevalEqInl_2 p (PFC p) D.n (D.u a) * R) ∈
        (𝒞 a ⊔ D.evalEqZero_4) * D.isUnitGtElim D.k
/-- 由Submodule.span构造submodSubfield_36。 -/
private def submodSubfield_36 (𝒞 : ℕ → Submodule (PFC p) D.Field) (a : ℕ) : Submodule (PFC p) D.Field :=
  Submodule.span (PFC p) (D.subfieldAux_22 '' {P | D.IntLog 𝒞 a P})
/-- 以乘积定义submodSubfield_45。 -/
private def submodSubfield_45 (𝒞 : ℕ → Submodule (PFC p) D.Field) (a j : ℕ) : Submodule (PFC p) D.Field :=
  Submodule.span (PFC p)
    {y | ∃ P : Fin j → MatCoeffCarrier (PFC p) D.n (α ⊕ β), (∀ i, D.IntLog 𝒞 a (P i)) ∧ y =
        D.subfieldAux_22 (∏ i, P i)}
/-- 由定义得D.submodSubfield_36的上界。 -/
private theorem submodSubfieldLeAdd (𝒞 : ℕ → Submodule (PFC p) D.Field) (a : ℕ) :
    D.submodSubfield_36 𝒞 a ≤ D.isUnitGtElim ((D.N + 1) * D.k : ℕ) :=
  Submodule.span_le.2 (by rintro _ ⟨P, ⟨R, -, hP, -, -⟩, rfl⟩; exact D.addMembership_6 hP)
/-- 用归纳法证明幂的上界。 -/
private theorem submodSubfieldBound_8 (𝒞 : ℕ → Submodule (PFC p) D.Field) (a j : ℕ) :
    D.submodSubfield_36 𝒞 a ^ j ≤ D.submodSubfield_45 𝒞 a j := by
  induction j with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    exact Submodule.subset_span ⟨Fin.elim0, fun i => i.elim0, by simp⟩
  | succ j ih =>
    rw [pow_succ']
    refine (mul_le_mul' le_rfl ih).trans ?_
    rw [submodSubfield_36, submodSubfield_45, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨P₀, hP₀, rfl⟩, _, ⟨P, hP, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨Fin.cons P₀ P, fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hP₀
      · simpa using hP i
    · rw [Fin.prod_univ_succ, map_mul]
      simp
/-- 由线性关系推出并的上界。 -/
private theorem powBoundAux_774 (𝒞 : ℕ → Submodule (PFC p) D.Field) (h𝒞 : D.LenSubfieldCond 𝒞) {a : ℕ}
    (ha : a ≤ D.len) :
    (𝒞 a ⊔ D.evalEqZero_4) ^ ((D.H + 2) ^ a) * D.isUnitGtElim (D.polynomialMvPoly_7 a) ≤ D.isUnitGtElim D.matrixEqLen := by
  refine (D.mulLeAdd_32 ((pow_le_pow_left' (D.addBound_391 𝒞 h𝒞 ha) _).trans (D.idealBound_10 _))
    le_rfl).trans (D.iSupMonoLe ?_)
  have h := D.powBoundAux_149 ha
  have h' : (((D.H + 2) ^ a * ((D.N + 1) * D.k) + D.polynomialMvPoly_7 a : ℕ) : ℝ) ≤ D.matrixEqLen := by
    exact_mod_cast (by omega : (D.H + 2) ^ a * ((D.N + 1) * D.k) + D.polynomialMvPoly_7 a ≤ D.matrixEqLen)
  push_cast at h' ⊢
  linarith
/-- 由hy推出并的上界。 -/
private theorem powLeAlgebEq (𝒞 : ℕ → Submodule (PFC p) D.Field) (h𝒞 : D.LenSubfieldCond 𝒞) {a : ℕ}
    (ha : a ≤ D.len)
    (lenAux_12 : D.ContainsSpecialLinearNumField 𝒞 a) :
    (𝒞 a ⊔ D.evalEqZero_4) ^ ((D.H + 2) ^ a) * D.isUnitGtElim (D.polynomialMvPoly_7 a) ≤ D.algebE (3 * a) := by
  intro y hy
  obtain ⟨Q, -, hQ⟩ := D.lamEqCoprime (D.powBoundAux_774 𝒞 h𝒞 ha hy)
  exact ⟨Q, hQ, lenAux_12 y hy Q hQ⟩
/-- 由hQ推出D.algebE的上界。 -/
private theorem valuationCond_6 {i j : ℕ} (h : D.dAt i ≤ D.dAt j) : D.algebE i ≤ D.algebE j := by
  rintro y ⟨Q, hQ, hl⟩
  exact ⟨Q, hQ, mul_le_mul' (sup_le_sup_right h _) le_rfl hl⟩
/-- 由整数约束推出属于D.algebE。 -/
private theorem subfieldMemAlgebEq (𝒞 : ℕ → Submodule (PFC p) D.Field) (h𝒞 : D.LenSubfieldCond 𝒞) {a : ℕ}
    (ha : a < D.len)
    (lenAux_12 : D.ContainsSpecialLinearNumField 𝒞 a) (P : Fin ((D.H + 1) * (D.H + 2) ^ a) → MatCoeffCarrier (PFC p) D.n (α ⊕ β))
    (hP : ∀ i, D.IntLog 𝒞 a (P i)) {z : D.Field} {elimAux_5 : ℕ} (hz : z ∈ D.isUnitGtElim elimAux_5)
    (hb : (D.N + 1) * ((D.H + 1) * (D.H + 2) ^ a * D.k) + elimAux_5 ≤ D.matrixEqLen) :
    D.subfieldAux_22 (∏ i, P i) * z ∈ D.algebE (3 * (a + 1)) := by
  choose R hR using hP
  have gam_3 : ∏ i, P i ∈ smDep p _ (PFC p) 1 (((D.H + 1) * (D.H + 2) ^ a * D.k : ℕ) : ℝ) := by
    have := D.prodMemDep Finset.univ P fun i _ => (hR i).2.1
    simpa [Finset.card_univ, Fintype.card_fin] using this
  have hgA := D.addMembership_6 gam_3
  have hy : D.subfieldAux_22 (∏ i, P i) * z ∈ D.isUnitGtElim D.matrixEqLen :=
    D.iSupMonoLe (by exact_mod_cast hb) (D.idealBound_5 _ _ (Submodule.mul_mem_mul hgA hz))
  have hz' : z ∈ D.isUnitGtElim D.matrixEqLen := D.iSupMonoLe
      (by exact_mod_cast (show elimAux_5 ≤ D.matrixEqLen by omega)) hz
  obtain ⟨Q, hNatDegreeLeN_2, hQ⟩ := D.lamEqCoprime hy
  obtain ⟨O, hHz, hO⟩ := D.lamEqCoprime hz'
  obtain ⟨FixMemMvPolySymplecticGroup, hAddEqSup_2, hOneLeMul_3⟩ := D.mvPolyEq_29 hgA
  refine ⟨Q, hQ, ?_⟩
  have hT2Impl : 2 ≤ D.matrixEqLen := by
    have hh : 1 ≤ (D.H + 2) ^ (2 * D.len) := Nat.one_le_pow _ _ (by omega)
    have hw : 1 ≤ D.matrixEq_59 := Nat.mul_pos (by omega) (by omega)
    unfold matrixEqLen
    calc 2 = 2 * 1 * 1 := by norm_num
      _ ≤ 2 * D.matrixEq_59 * (D.H + 2) ^ (2 * D.len) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hw) hh
  obtain ⟨hn1, hn2, hn3, hLeTrans, hPowEqLeTrans_12, hPowEqLeSelfPow_6, hPowEqPowPos_6⟩ := addLePow_23 (t := D.t) hT2Impl
    (show (D.N + 1) * ((D.H + 1) * (D.H + 2) ^ a * D.k) ≤ D.matrixEqLen by omega) D.addBound_59
  set bAImpl := (D.N + 1) * ((D.H + 1) * (D.H + 2) ^ a * D.k) with hMem_21
  set b := (D.n * D.N + 1) * bAImpl + 1 with hb'
  have hrel : FixMemMvPolySymplecticGroup * O = D.subfieldAux_12 ^ (D.n * bAImpl) * Q := by
    apply IsFractionRing.injective (MatCoeffCarrier (PFC p) D.n α) D.Field
    rw [map_mul, map_mul, map_pow, hOneLeMul_3, hO, hQ, show D.mvPolyAux_80 = D.n * D.matrixEqLen from rfl]
    ring
  have hst : D.subfieldAux_34 (D.T (∏ i, P i)) ∈ D.dAt (3 * a + 2) :=
    D.prodMemDataAt 𝒞 h𝒞 ha lenAux_12 P R hR
  have hbkAux : 2 * b ≤ D.k' :=
    hn1.trans ((Nat.le_self_pow (by norm_num) _ : D.c ≤ D.c ^ 3).trans D.hPowBound_30)
  have hAb : ∏ i, P i ∈ smDep p _ (PFC p) 1 (b : ℝ) := by
    have h1 : (D.H + 1) * (D.H + 2) ^ a * D.k ≤ bAImpl := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have h2 : bAImpl ≤ (D.n * D.N + 1) * bAImpl := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have h3 : (D.H + 1) * (D.H + 2) ^ a * D.k ≤ b := by omega
    exact Arithmetic.V.DegreeOneTransfer.MemMulMemMulInductionOnTheory.qMemDep gam_3 (by exact_mod_cast h3)
  have hSubmodDepEq_9 : FixMemMvPolySymplecticGroup ∈ smDep p _ (PFC p) 1 (b : ℝ) :=
    Arithmetic.V.DegreeOneTransfer.MemMulMemMulInductionOnTheory.qMemDep hAddEqSup_2
        (by exact_mod_cast (show (D.n * D.N + 1) * bAImpl ≤ b by omega))
  have htrAux := D.transfer (by omega) hbkAux hn2 hAb hSubmodDepEq_9 hOneLeMul_3.symm
  have hEvalEq_2 : D.mvPolyElimInr FixMemMvPolySymplecticGroup * D.mvPolyElimInr O = D.mvPolyElimInr D.subfieldAux_12 ^ (D.n * bAImpl) * D.mvPolyElimInr Q := by
    rw [← map_mul, hrel, map_mul, map_pow]
  have hidAux : D.mvPolyElimInr D.subfieldAux_12 ^ (D.n * (2 * b) + D.n * bAImpl) * D.mvPolyElimInr Q =
      D.subfieldAux_34 (D.T (∏ i, P i)) * (D.mvPolyElimInr O * D.mvPolyElimInr
          D.subfieldAux_12 ^ (D.n * bAImpl + D.n * (2 * b - 1))) -
        (D.mvPolyElimInr D.subfieldAux_12 ^ (D.n * bAImpl + D.n * (2 * b - 1)) * D.subfieldAux_34 (D.T (∏ i, P i)) -
          D.mvPolyElimInr D.subfieldAux_12 ^ (D.n * (2 * b)) * D.mvPolyElimInr FixMemMvPolySymplecticGroup) * D.mvPolyElimInr O := by
    linear_combination (-(D.mvPolyElimInr D.subfieldAux_12 ^ (D.n * (2 * b)))) * hEvalEq_2
  have hSubmodDepEq_10 : D.mvPolyElimInr O ∈ smDep p _ (PFC p) 1 (((D.n * D.N + 1) * D.matrixEqLen : ℕ) : ℝ) :=
    D.submodDepMembership_14 (by rw [Pi.one_comp]; exact hHz)
  have hmult := mulDep hSubmodDepEq_10 (powDep D.subfieldMemSubmodDep_20 (D.n * bAImpl + D.n * (2 * b - 1)))
  have hmem : D.mvPolyElimInr D.subfieldAux_12 ^ (D.n * (2 * b) + D.n * bAImpl) * D.mvPolyElimInr Q ∈
      (D.dAt (3 * a + 2) ⊔ D.submodSubfield_9) * smDep p _ (PFC p) 1 ((2 * D.c ^ 2 : ℕ) : ℝ) := by
    rw [hidAux]
    refine sub_mem ?_ ?_
    · refine xMemDep le_rfl ?_ (Submodule.mul_mem_mul (Submodule.mem_sup_left hst) hmult)
      exact_mod_cast hLeTrans
    · refine xMemDep le_sup_right ?_ (mulMemDep_2 htrAux hSubmodDepEq_10)
      exact_mod_cast hn3
  have hB : D.mvPolyElimInr Q ∈ smDep p _ (PFC p) 1 (D.c : ℝ) :=
    Arithmetic.V.DegreeOneTransfer.MemMulMemMulInductionOnTheory.qMemDep (D.submodDepMembership_14 (by rw [Pi.one_comp]; exact hNatDegreeLeN_2))
      (by exact_mod_cast hPowEqLeSelfPow_6)
  have hBMemSubmodDep : D.mvPolyElimInr Q ∈ smDep p _ (PFC p) D.τ (D.c : ℝ) :=
    Arithmetic.V.DegreeOneTransfer.MemMulMemMulInductionOnTheory.qMemDep (D.submodDepMembership_14
      (D.aMemMul (ω := D.τ ∘ fun a : α => ((Sum.inl (Sum.inl a)) : (α ⊕ β) ⊕ Bool))
          (t := D.t)
        (Nat.cast_nonneg _) (fun l => (D.hValueNonneg_11 _).2) hNatDegreeLeN_2)) (by exact_mod_cast hPowEqPowPos_6)
  have hcan := D.bMemDataAt (j := 3 * a + 2) (by omega) hPowEqLeTrans_12 le_rfl hB hBMemSubmodDep hmem
  rw [show 3 * (a + 1) = 3 * a + 2 + 1 by ring]
  have h1 : D.mvPolyElimInr Q * 1 ∈ (D.dAt (3 * a + 2 + 1) ⊔ D.submodSubfield_9) * smDep p _ (PFC p) 1
      ((D.c ^ 2 : ℕ) : ℝ) :=
    Submodule.mul_mem_mul (Submodule.mem_sup_left hcan) (depMembership_2 (by positivity))
  rwa [mul_one] at h1
/-- 由整数约束推出该结论。 -/
theorem algebEqHQ (𝒞 : ℕ → Submodule (PFC p) D.Field) (h𝒞 : D.LenSubfieldCond 𝒞) {a : ℕ} (ha : a < D.len)
    (lenAux_12 : D.ContainsSpecialLinearNumField 𝒞 a) : D.ContainsSpecialLinearNumField 𝒞 (a + 1) := by
  intro y hy Q hQ
  suffices hg : y ∈ D.algebE (3 * (a + 1)) by
    obtain ⟨Q', hQ', hl⟩ := hg
    have : Q = Q' := IsFractionRing.injective (MatCoeffCarrier (PFC p) D.n α) D.Field (hQ.trans hQ'.symm)
    subst this
    exact hl
  have hM : (D.H + 2) ^ (a + 1) = (D.H + 2) ^ a + (D.H + 1) * (D.H + 2) ^ a := by
    rw [pow_succ]; ring
  have hValuedStrictBound : ((D.H + 2) ^ a + (D.H + 1) * (D.H + 2) ^ a) * D.matrixEq_59 + D.polynomialMvPoly_7 (a + 1) ≤
      D.polynomialMvPoly_7 a := by
    have h := D.matrixEqBound ha
    have : ((D.H + 2) ^ a + (D.H + 1) * (D.H + 2) ^ a) * D.matrixEq_59 ≤
        D.matrixEq_59 * ((D.H + 1) * (D.H + 2) ^ (a + 1)) := by
      rw [← hM, mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    omega
  have hByEq_296 : D.polynomialMvPoly_7 a ≤ D.matrixEqLen := by
    have := D.powBoundAux_149 ha.le; omega
  have complexAux_8 : (D.N + 1) * D.k + D.k ≤ D.matrixEq_59 := D.addLeMatrixEq
  have hCardEqCardLeUniv : D.isUnitGtElim D.k ≤ D.isUnitGtElim D.k := le_rfl
  have hInrMvPoly : D.submodSubfield_36 𝒞 a * D.isUnitGtElim D.k ≤ D.isUnitGtElim D.matrixEq_59 :=
    (D.mulLeAdd_32 (D.submodSubfieldLeAdd 𝒞 a) hCardEqCardLeUniv).trans (D.iSupMonoLe (by exact_mod_cast complexAux_8))
  have hMulEqAevalEq : (𝒞 a ⊔ D.evalEqZero_4) * D.isUnitGtElim D.k ≤ D.isUnitGtElim D.matrixEq_59 := D.mulLeMatrixEq 𝒞 h𝒞 ha.le
  have hAevalEqPow : ∀ {Z : Submodule (PFC p) D.Field} {x : ℕ}, Z ≤ D.isUnitGtElim x → ∀ j : ℕ, Z ^ j ≤
      D.isUnitGtElim (j * x : ℕ) :=
    fun hZImpl j => (pow_le_pow_left' hZImpl j).trans ((D.idealBound_10 j).trans (by push_cast; exact le_rfl))
  have hsup : 𝒞 (a + 1) ⊔ D.evalEqZero_4 ≤
      D.submodSubfield_36 𝒞 a * D.isUnitGtElim D.k ⊔ (𝒞 a ⊔ D.evalEqZero_4) * D.isUnitGtElim D.k := by
    intro q hq
    obtain ⟨P, R, o, v, hPR, ho, hvAux, rfl⟩ := D.mvPolyEqValue 𝒞 h𝒞 ha hq
    exact Submodule.mem_sup.2 ⟨_, Submodule.mul_mem_mul
        (Submodule.subset_span ⟨P, ⟨R, hPR⟩, rfl⟩) ho, v, hvAux, rfl⟩
  refine ((mul_le_mul' (pow_le_pow_left' hsup _) le_rfl).trans ?_) hy
  rw [← Submodule.add_eq_sup, add_pow, Finset.sum_mul, hM]
  refine Finset.sum_induction _ (· ≤ D.algebE (3 * (a + 1)))
    (fun A B hA hB => by rw [Submodule.add_eq_sup]; exact sup_le hA hB)
    (by rw [Submodule.zero_eq_bot]; exact bot_le) fun j hj => ?_
  have hJLeM : j ≤ (D.H + 2) ^ a + (D.H + 1) * (D.H + 2) ^ a :=
      Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  refine (mul_le_mul' (mul_le_mul' le_rfl (D.submodLeOne _)) le_rfl).trans ?_
  rw [mul_one]
  generalize hL : (D.H + 1) * (D.H + 2) ^ a = L at hJLeM hValuedStrictBound ⊢
  generalize hm : (D.H + 2) ^ a = m at hJLeM hValuedStrictBound ⊢
  rcases le_or_gt j L with hjL | hjL
  ·
    obtain ⟨r, hr⟩ : ∃ r, m + L - j = m + r := ⟨L - j, by omega⟩
    have e : (D.submodSubfield_36 𝒞 a * D.isUnitGtElim D.k) ^ j *
        ((𝒞 a ⊔ D.evalEqZero_4) * D.isUnitGtElim D.k) ^ (m + L - j) *
        D.isUnitGtElim (D.polynomialMvPoly_7 (a + 1)) = (𝒞 a ⊔ D.evalEqZero_4) ^ m * (D.isUnitGtElim D.k ^ m *
          ((𝒞 a ⊔ D.evalEqZero_4) * D.isUnitGtElim D.k) ^ r * (D.submodSubfield_36 𝒞 a * D.isUnitGtElim D.k) ^ j *
            D.isUnitGtElim (D.polynomialMvPoly_7 (a + 1))) := by
      rw [hr, pow_add, mul_pow]; ring
    rw [e]
    refine (mul_le_mul' le_rfl ?_).trans
        ((show (𝒞 a ⊔ D.evalEqZero_4) ^ m * D.isUnitGtElim (D.polynomialMvPoly_7 a) ≤ D.algebE (3 * a) by
      rw [← hm]; exact D.powLeAlgebEq 𝒞 h𝒞 ha.le lenAux_12).trans
      (D.valuationCond_6 (D.dataAtBound_3 a)))
    refine (D.mulLeAdd_32 (D.mulLeAdd_32 (D.mulLeAdd_32 (hAevalEqPow hCardEqCardLeUniv m) (hAevalEqPow hMulEqAevalEq r)) (hAevalEqPow hInrMvPoly j))
        le_rfl).trans
      (D.iSupMonoLe ?_)
    have : m * D.k + r * D.matrixEq_59 + j * D.matrixEq_59 + D.polynomialMvPoly_7 (a + 1) ≤ D.polynomialMvPoly_7 a := by
      have h1 : m * D.k ≤ m * D.matrixEq_59 := Nat.mul_le_mul_left _ (by omega)
      have h2 : r * D.matrixEq_59 + j * D.matrixEq_59 = L * D.matrixEq_59 := by rw [← Nat.add_mul]; congr 1; omega
      have h3 : (m + L) * D.matrixEq_59 = m * D.matrixEq_59 + L * D.matrixEq_59 := Nat.add_mul _ _ _
      omega
    exact_mod_cast this
  ·
    obtain ⟨s, rfl⟩ : ∃ s, j = L + s := ⟨j - L, by omega⟩
    have e : (D.submodSubfield_36 𝒞 a * D.isUnitGtElim D.k) ^ (L + s) *
        ((𝒞 a ⊔ D.evalEqZero_4) * D.isUnitGtElim D.k) ^ (m + L - (L + s)) *
        D.isUnitGtElim (D.polynomialMvPoly_7 (a + 1)) = D.submodSubfield_36 𝒞 a ^ L * (D.isUnitGtElim D.k ^ L *
          (D.submodSubfield_36 𝒞 a * D.isUnitGtElim D.k) ^ s * ((𝒞 a ⊔ D.evalEqZero_4) * D.isUnitGtElim D.k) ^ (m - s) *
            D.isUnitGtElim (D.polynomialMvPoly_7 (a + 1))) := by
      rw [show m + L - (L + s) = m - s by omega, pow_add, mul_pow]; ring
    rw [e]
    have hAddEqSup : (D.N + 1) * ((D.H + 1) * (D.H + 2) ^ a * D.k) +
        (L * D.k + s * D.matrixEq_59 + (m - s) * D.matrixEq_59 + D.polynomialMvPoly_7 (a + 1)) ≤ D.matrixEqLen := by
      rw [hL]
      have h1 : (D.N + 1) * (L * D.k) + L * D.k ≤ L * D.matrixEq_59 := by
        have := Nat.mul_le_mul_left L complexAux_8
        have e1 : L * ((D.N + 1) * D.k + D.k) = (D.N + 1) * (L * D.k) + L * D.k := by ring
        omega
      have h2 : s * D.matrixEq_59 + (m - s) * D.matrixEq_59 = m * D.matrixEq_59 := by
        rw [← Nat.add_mul]; congr 1; omega
      have h3 : (m + L) * D.matrixEq_59 = m * D.matrixEq_59 + L * D.matrixEq_59 := Nat.add_mul _ _ _
      omega
    have hspanA : D.isUnitGtElim D.k ^ L * (D.submodSubfield_36 𝒞 a * D.isUnitGtElim D.k) ^ s *
        ((𝒞 a ⊔ D.evalEqZero_4) * D.isUnitGtElim D.k) ^ (m - s) * D.isUnitGtElim (D.polynomialMvPoly_7 (a + 1)) ≤
          D.isUnitGtElim (L * D.k + s * D.matrixEq_59 + (m - s) * D.matrixEq_59 + D.polynomialMvPoly_7 (a + 1) : ℕ) :=
      (D.mulLeAdd_32 (D.mulLeAdd_32 (D.mulLeAdd_32 (hAevalEqPow hCardEqCardLeUniv L) (hAevalEqPow hInrMvPoly s)) (hAevalEqPow hMulEqAevalEq (m - s)))
          le_rfl).trans
        (D.iSupMonoLe (by push_cast; exact le_rfl))
    refine (mul_le_mul' (D.submodSubfieldBound_8 𝒞 a L) hspanA).trans ?_
    refine Submodule.mul_le.2 fun x hx z hz => ?_
    refine Submodule.span_induction (p := fun x _ => x * z ∈ D.algebE (3 * (a + 1))) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨P, hP, rfl⟩
      subst hL
      exact D.subfieldMemAlgebEq 𝒞 h𝒞 ha lenAux_12 P hP hz hAddEqSup
    · rw [zero_mul]; exact (D.algebE (3 * (a + 1))).zero_mem
    · intro x y _ _ hx hy
      rw [add_mul]; exact add_mem hx hy
    · intro r x _ hx
      rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx
end Data
end Arithmetic.FixedDegree.RelativeFormEffectiveFormCond
end
end

/- P.M48061 -/
/- 在正特征下逐步消去多项式变量。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open APF APF.PPM.WCP Arithmetic.V
namespace VerschiebungIterateVerschiebungMulTheory
open UniformlyEncardCond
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
/-- 由gcongrAux推出OfEquivEquivCond。 -/
private theorem wittVector_27 (hL : PrimeCharPCond_2) (c : ℕ) (m : ℤ) :
    OfEquivEquivCond p K n x c (m : WittVector p S) :=
  gcongrAux hL ((hL p K n η S x).2.2.2.2.1 m) (Nat.cast_nonneg c)
/-- 由hL推出OfEquivEquivCond。 -/
private theorem arithmeticFixedDegree (hL : PrimeCharPCond_2) {c : ℕ} {a b : WittVector p S} (ha : OfEquivEquivCond p K n x c a)
    (hb : OfEquivEquivCond p K n x c b) : OfEquivEquivCond p K n x c (a + b) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a b ha hb).1
/-- 由hL推出OfEquivEquivCond。 -/
private theorem arithmeticFixedDegree_4 (hL : PrimeCharPCond_2) {c : ℕ} {a : WittVector p S} (ha : OfEquivEquivCond p K n x c a) :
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
  Finset.sum_induction f (OfEquivEquivCond p K n x c) (fun _ _ => arithmeticFixedDegree hL) (wittVector_12 _) h
/-- 用归纳法证明OfEquivEquivCond。 -/
private theorem wittVectorSucc (hL : PrimeCharPCond_2) {c : ℕ} {a : WittVector p S} (ha : OfEquivEquivCond p K n x c a)
    (m : ℕ) :
    OfEquivEquivCond p K n x (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using wittVector_27 hL (x := x) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact lenAux hL ih ha
end Laws
section Verschiebung
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
/-- 用外延性验证系数恒等式。 -/
private theorem wittVectorEqCoeff_4 (b z : WittVector p R) {n j : ℕ} (hj : j < n) :
    (b + WittVector.verschiebung^[n] z).coeff j = b.coeff j := by
  have h0 : WittVector.truncate n (WittVector.verschiebung^[n] z) = 0 := by
    ext i
    rw [WittVector.coeff_truncate, WittVector.iterate_verschiebung_coeff_eq_zero _ i.2,
      TruncatedWittVector.coeff_zero]
  have h := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩)
    (show WittVector.truncate n (b + WittVector.verschiebung^[n] z) = WittVector.truncate n b by
      rw [map_add, h0, add_zero])
  simpa only [WittVector.coeff_truncate] using h
/-- 用归纳法证明所需的z存在。 -/
private theorem powEqWittVector_4 [CharP R p] {d : WittVector p R} (hd : d.coeff 0 = 0)
    (m : ℕ) :
    ∃ z, d ^ m = WittVector.verschiebung^[m] z := by
  have he : d = WittVector.verschiebung^[1] (d.shift 1) :=
    WittVector.eq_iterate_verschiebung fun i hi => by rwa [Nat.lt_one_iff.1 hi]
  induction m with
  | zero => exact ⟨1, by simp⟩
  | succ m ih =>
    obtain ⟨z, hz⟩ := ih
    exact ⟨_, by rw [pow_succ, hz, he, WittVector.iterate_verschiebung_mul]⟩
end Verschiebung
end VerschiebungIterateVerschiebungMulTheory
open VerschiebungIterateVerschiebungMulTheory in
/-- 由整数约束推出OfEquivEquivCond。 -/
theorem subsingletonOrNontrivial_3 (hL : UniformlyEncardCond.PrimeCharPCond_2) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) {c c₀ : ℕ}
    {u a : WittVector p S}
    (hu : UniformlyEncardCond.OfEquivEquivCond p K n x c u) (ha : a.coeff 0 ∈ UniformlyEncardCond.submodAux_17 p K n x ((c₀ : ℝ) * p / p ^ n))
    (hua : u * a = 1) : UniformlyEncardCond.OfEquivEquivCond p K n x ((n * (c + c₀) : ℕ) : ℝ) a := by
  intro j hj
  rcases subsingleton_or_nontrivial S with hS | hS
  · rw [Subsingleton.elim (a.coeff j) 0]; exact Submodule.zero_mem _
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = WittVector.teichmuller p (a.coeff 0) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = 1 - u * τ := ⟨_, rfl⟩
  have hd0Aux : d.coeff 0 = 0 := by
    have h0 : d.coeff 0 = WittVector.constantCoeff d := rfl
    rw [h0, hd, map_sub, map_one, map_mul]
    change 1 - u.coeff 0 * τ.coeff 0 = 0
    rw [hτ, WittVector.teichmuller_coeff_zero, ← WittVector.mul_coeff_zero, hua,
        WittVector.one_coeff_zero,
      sub_self]
  have key : a = τ * ∑ i ∈ Finset.range (m + 1), d ^ i + a * d ^ (m + 1) := by
    have hud : u * τ = 1 - d := by rw [hd]; ring
    calc a = a * ((1 - d) * ∑ i ∈ Finset.range (m + 1), d ^ i) + a * d ^ (m + 1) := by
          rw [mul_neg_geom_sum]; ring
      _ = (u * a) * τ * ∑ i ∈ Finset.range (m + 1), d ^ i + a * d ^ (m + 1) := by rw [← hud]; ring
      _ = τ * ∑ i ∈ Finset.range (m + 1), d ^ i + a * d ^ (m + 1) := by rw [hua]; ring
  obtain ⟨z, hz⟩ := powEqWittVector_4 hd0Aux (m + 1)
  rw [key, hz, mul_comm a, WittVector.iterate_verschiebung_mul_left,
      wittVectorEqCoeff_4 _ _ hj]
  have tendstoAtTop_25 : UniformlyEncardCond.OfEquivEquivCond p K (m + 1) x (c₀ : ℕ) τ := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | hi0Aux
    · rw [hτ, WittVector.teichmuller_coeff_zero]; simpa using ha
    · rw [hτ, WittVector.teichmuller_coeff_pos _ _ _ hi0Aux]; exact Submodule.zero_mem _
  have hds : UniformlyEncardCond.OfEquivEquivCond p K (m + 1) x (c + c₀ : ℕ) d := by
    have h1 := wittVector_27 hL (K := K) (x := x) (n := m + 1) (c + c₀) 1
    rw [Int.cast_one] at h1
    rw [hd, sub_eq_add_neg]
    exact arithmeticFixedDegree hL h1 (arithmeticFixedDegree_4 hL (lenAux hL hu tendstoAtTop_25))
  have hsum : UniformlyEncardCond.OfEquivEquivCond p K (m + 1) x (m * (c + c₀) : ℕ) (∑ i ∈ Finset.range (m + 1), d ^ i) :=
    sumMembership_4 hL _ _ fun i hi => gcongrAux_2 hL (wittVectorSucc hL hds i)
      (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
  have hle : c₀ + m * (c + c₀) ≤ (m + 1) * (c + c₀) := by
    rw [Nat.succ_mul, Nat.add_comm c₀]; exact Nat.add_le_add_left (Nat.le_add_left _ _) _
  exact gcongrAux_2 hL (lenAux hL tendstoAtTop_25 hsum) hle j hj
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V
open Arithmetic.V.EffectiveForm (BddDegA)
/-- 改写后证明乘积的上界。 -/
private theorem supportLeSum_3 {σ τ F : Type} [Field F]
    (ψ : σ → MvPolynomial τ F) {k : ℕ}
    (hψ : ∀ i, (ψ i).totalDegree ≤ k) (s : σ →₀ ℕ) :
    (∏ i ∈ s.support, ψ i ^ s i).totalDegree ≤ (s.sum fun _ e => e) * k := by
  refine (totalDegree_finsetProd _ _).trans ?_
  rw [Finsupp.sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hψ i))
/-- 改写后证明所需的n存在。 -/
private theorem aDvdPow {A : Type} [CommRing A] [IsDomain A]
    {d a : A} (hd : d ≠ 0) (h : IsUnit (algebraMap A (Localization.Away d) a)) :
    ∃ n : ℕ, a ∣ d ^ n := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨⟨r, s⟩, hrs⟩ :=
    IsLocalization.surj (Submonoid.powers d) (↑u⁻¹ : Localization.Away d)
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp s.2
  refine ⟨n, r, IsLocalization.injective (Localization.Away d)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hd) ?_⟩
  simp only at hrs
  rw [hn, map_mul, ← hrs, ← hu, ← mul_assoc, Units.mul_inv, one_mul]
/-- 逐点验证eval₂恒等式。 -/
private theorem evalEqDerivation_6 {α β τ F T : Type} [Field F] [CommRing T]
    (p : MvPolynomial (α ⊕ β) ℤ) (ψ : α ⊕ β → MvPolynomial τ F) (k : MvPolynomial τ F →+* T) :
    k (eval₂ ((C : F →+* MvPolynomial τ F).comp (Int.castRingHom F)) ψ p) =
      derivationAux_2 (fun a => k (ψ (.inl a))) (fun b => k (ψ (.inr b))) p := by
  rw [eval₂_comp_left, derivationAux_2, coe_eval₂Hom]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i
    cases i <;> rfl
/-- 分情形证明所需的v存在。 -/
theorem derivationEqInl_2 {γ ι ω : Type} [Fintype ι] [Fintype ω] {g : ℕ}
    (den : MvPolynomial (Option γ ⊕ (Option ι ⊕ ω)) ℤ) (P : MvPolynomial (γ ⊕ ι) ℤ)
    (hden : BddDegA g den)
    (hP : BddDegA g P)
    (hx₀ : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : Option ι ⊕ ω → R),
      IsUnit (derivationAux_2 c' x den) → IsUnit (x (.inl none)))
    (hunit : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (c : γ → R) (x : Option ι ⊕ ω → R)
        (t : ι → R),
      (∀ a, c' (some a) = c' none * c a) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
      IsUnit (derivationAux_2 c' x den) → IsUnit (derivationAux_2 c t P))
    {F : Type} [Field F] (c' : Option γ → F) (c : γ → F) (hc : ∀ a, c' (some a) = c' none * c a) :
    ∃ (v w : MvPolynomial (Option ι ⊕ ω) F) (m : ℕ), v.totalDegree ≤ g ∧ w.totalDegree ≤
        (g + 2) ^ 3 ∧
      m ≤ (g + 2) ^ 3 ∧ ∀ (S : Type) [Field S] [Algebra F S] (x : Option ι ⊕ ω → S) (e : S),
        derivationAux_2 (fun o => algebraMap F S (c' o)) x den * e = 1 →
        x (.inl none) * (aeval x v * e) = 1 ∧
        derivationAux_2 (fun a => algebraMap F S (c a)) (fun l => x (.inl (some l)) * (aeval x v * e)) P *
          (aeval x w * e ^ m) = 1 := by
  classical
  set mvPolyAux_1062 : Option γ ⊕ (Option ι ⊕ ω) → MvPolynomial (Option ι ⊕ ω) F :=
    Sum.elim (fun o => C (c' o)) X with differentiableOnAux_13
  set d : MvPolynomial (Option ι ⊕ ω) F :=
    eval₂ ((C : F →+* MvPolynomial (Option ι ⊕ ω) F).comp (Int.castRingHom F)) mvPolyAux_1062 den with hSubEqD
  have hGetDEqAeval : ∀ (T : Type) [CommRing T] (k : MvPolynomial (Option ι ⊕ ω) F →+* T),
      k d = derivationAux_2 (fun o => k (C (c' o))) (fun i => k (X i)) den := fun T _ k =>
    evalEqDerivation_6 den mvPolyAux_1062 k
  have hdSImpl : ∀ (S : Type) [Field S] [Algebra F S] (x : Option ι ⊕ ω → S),
      aeval x d = derivationAux_2 (fun o => algebraMap F S (c' o)) x den := by
    intro S _ _ x
    rw [show aeval x d = (aeval x).toRingHom d from rfl, hGetDEqAeval]
    congr 1
    simp
  by_cases hd0Aux : d = 0
  · refine ⟨0, 0, 0, by simp, by simp, Nat.zero_le _, ?_⟩
    intro S _ _ x e h
    rw [← hdSImpl, hd0Aux, map_zero, zero_mul] at h
    exact absurd h zero_ne_one
  have hMinpolyEqNatDegree_2 : d.totalDegree ≤ g := by
    rw [hSubEqD, eval₂_eq]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [RingHom.comp_apply, totalDegree_C, zero_add]
    refine (supportLeSum_3 mvPolyAux_1062 (k := 1) ?_ s).trans ?_
    · rintro (o | i) <;> simp [mvPolyAux_1062, totalDegree_C, totalDegree_X]
    · rw [mul_one]
      exact (le_totalDegree hs).trans hden.1
  set R := Localization.Away d
  set k : MvPolynomial (Option ι ⊕ ω) F →+* R := algebraMap _ R with hk
  have factorialAux_2 : IsUnit (k d) := IsLocalization.Away.algebraMap_isUnit d
  obtain ⟨ε, hε⟩ : ∃ ε, k d * ε = 1 := factorialAux_2.exists_right_inv
  have hIsUnitEq_13 : IsUnit (k (X (.inl none))) :=
    hx₀ R (fun o => k (C (c' o))) (fun i => k (X i)) (by rw [← hGetDEqAeval]; exact factorialAux_2)
  obtain ⟨n0, hn0Aux⟩ := aDvdPow hd0Aux hIsUnitEq_13
  have h1 := aDvdTotalDegree hd0Aux hn0Aux
  rw [totalDegree_X, pow_one] at h1
  obtain ⟨v, hvAux⟩ := h1
  have hTotalDegreeEq_9 : v.totalDegree ≤ g :=
    (totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ hvAux.symm) hd0Aux).trans hMinpolyEqNatDegree_2
  set isAlgClosedLift_4 : γ ⊕ ι → MvPolynomial (Option ι ⊕ ω) F :=
    Sum.elim (fun a => C (c a) * d) (fun l => X (.inl (some l)) * v) with hBallMembership_8
  set b : MvPolynomial (Option ι ⊕ ω) F := ∑ s ∈ P.support,
      C ((P.coeff s : ℤ) : F) * (∏ i ∈ s.support, isAlgClosedLift_4 i ^ s i) *
        d ^ (P.totalDegree - s.sum fun _ e => e)
    with hcposAux_3
  have hMvPoly : ∀ (T : Type) [CommRing T] (k : MvPolynomial (Option ι ⊕ ω) F →+* T) (ε : T),
      k d * ε = 1 →
      k b = k d ^ P.totalDegree *
        derivationAux_2 (fun a => k (C (c a))) (fun l => k (X (.inl (some l)) * v) * ε) P := by
    intro T _ k ε hε
    have hψ : ∀ i, Sum.elim (fun a => k (C (c a))) (fun l => k (X (.inl (some l)) * v) * ε) i =
        k (isAlgClosedLift_4 i) * ε := by
      rintro (a | l)
      · simp only [hBallMembership_8, Sum.elim_inl, map_mul]
        rw [mul_assoc, hε, mul_one]
      · rfl
    rw [derivationAux_2, coe_eval₂Hom, eval₂_eq, Finset.mul_sum, hcposAux_3, map_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsdImpl : (s.sum fun _ e => e) ≤ P.totalDegree := le_totalDegree hs
    have key : k d ^ P.totalDegree * ε ^ (s.sum fun _ e => e) =
        k d ^ (P.totalDegree - s.sum fun _ e => e) := by
      conv_lhs => rw [← Nat.sub_add_cancel hsdImpl, pow_add, mul_assoc, ← mul_pow, hε, one_pow, mul_one]
    have hprodA : ∏ i ∈ s.support,
        Sum.elim (fun a => k (C (c a))) (fun l => k (X (.inl (some l)) * v) * ε) i ^ s i =
        (∏ i ∈ s.support, k (isAlgClosedLift_4 i) ^ s i) * ε ^ (s.sum fun _ e => e) := by
      simp only [hψ, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rfl
    rw [hprodA]
    simp only [map_mul, map_prod, map_pow, eq_intCast, map_intCast]
    rw [← key]
    simp only [Finsupp.sum]
    ring
  have hTotalDegreeEqBy_8 : ∀ i, (isAlgClosedLift_4 i).totalDegree ≤ g + 1 := by
    rintro (a | l)
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C]
      omega
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X]
      omega
  have hTotalDegreeEqBy_9 : b.totalDegree ≤ g * (g + 1) := by
    rw [hcposAux_3]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
    have hsdImpl : (s.sum fun _ e => e) ≤ P.totalDegree := le_totalDegree hs
    have hdP : P.totalDegree ≤ g := hP.1
    refine (totalDegree_mul _ _).trans ?_
    refine (add_le_add ((totalDegree_mul _ _).trans (add_le_add (totalDegree_C _).le
      (supportLeSum_3 isAlgClosedLift_4 hTotalDegreeEqBy_8 s))) ((totalDegree_pow _ _).trans
        (Nat.mul_le_mul_left _ hMinpolyEqNatDegree_2))).trans ?_
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hsdImpl
    rw [hr, Nat.add_sub_cancel_left]
    nlinarith
  have hAsIdealIff : IsUnit (derivationAux_2 (fun a => k (C (c a))) (fun l => k (X (.inl (some l)) * v) * ε) P) := by
    refine hunit R (fun o => k (C (c' o))) (fun a => k (C (c a))) (fun i => k (X i)) _ ?_ ?_ ?_
    · intro a
      rw [hc, map_mul, map_mul]
    · intro l
      have hd2Impl : k d = k (X (.inl none)) * k v := by
        rw [← map_mul, ← hvAux]
      have : k (X (.inl none)) * (k (X (.inl (some l)) * v) * ε) =
          k (X (.inl (some l))) * (k d * ε) := by
        rw [hd2Impl, map_mul]
        ring
      rw [this, hε, mul_one]
    · rw [← hGetDEqAeval]
      exact factorialAux_2
  have hbu : IsUnit (k b) := by
    rw [hMvPoly R k ε hε]
    exact (factorialAux_2.pow _).mul hAsIdealIff
  obtain ⟨N, hN⟩ := aDvdPow hd0Aux hbu
  obtain ⟨w₀, hw₀⟩ := aDvdTotalDegree hd0Aux hN
  have hTotalDegreeEq_10 : w₀.totalDegree ≤ b.totalDegree * g :=
    (totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ hw₀.symm) (pow_ne_zero _ hd0Aux)).trans
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hMinpolyEqNatDegree_2))
  have hdP : P.totalDegree ≤ g := hP.1
  refine ⟨v, w₀ * d ^ P.totalDegree, b.totalDegree, hTotalDegreeEq_9, ?_, ?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ((add_le_add hTotalDegreeEq_10 ((totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left _ hMinpolyEqNatDegree_2))).trans ?_)
    have h1 := Nat.mul_le_mul_right g hTotalDegreeEqBy_9
    have h2 := Nat.mul_le_mul_right g hdP
    nlinarith
  · nlinarith
  · intro S _ _ x e hde
    have hd' : aeval x d * e = 1 := by
      rw [hdSImpl]
      exact hde
    have hInlEqAeval : x (.inl none) * aeval x v = aeval x d := by
      rw [hvAux, map_mul, aeval_X]
    refine ⟨by rw [← mul_assoc, hInlEqAeval, hd'], ?_⟩
    have hb' := hMvPoly S (aeval x).toRingHom e hd'
    have hw : aeval x d ^ b.totalDegree = aeval x b * aeval x w₀ := by
      rw [← map_pow, hw₀, map_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, map_mul, aeval_X] at hb'
    rw [map_mul, map_pow]
    calc _ = aeval x b * aeval x w₀ * e ^ b.totalDegree := by
            rw [hb']
            simp only [mul_assoc]
            ring
      _ = 1 := by rw [← hw, ← mul_pow, hd', one_pow]
end Arithmetic.FixedDegree
end
end

/- P.M63413 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
namespace Arithmetic.RelativeForm
open Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm Arithmetic.Variants Arithmetic.Variants.PrAxioms Arithmetic.AllDegreesForm
  Arithmetic.AllDegreesForm.UniformVojtaSteps
/-- 汇集choice、model等数据。 -/
structure MatrixSectionsModelGateData : Prop where
  choice : ArithRelativeFormCond_5
  model : ArithRelativeFormCond
  gate : ArithRelativeFormCond_7
  smLeSum : ArithRelativeFormCond_3
/-- 汇集congruence、normLeEval等数据。 -/
structure PushNotHcardLogOpenImmersionData : Prop where
  congruence : ArithRelativeFormCond_13
  iooNeHasDerivAt : ArithRelativeFormCond_4
  normLeEval : ArithRelativeFormCond_10
  minor : ArithRelativeFormCond_9
  maximalEqLog : NumFieldBelowCond
  fibreAux : NumFieldFinitePlaceCond_5
  wittVectorRangeBound : NumFieldInfinitePlaceCond_8
  row : ArithRelativeFormCond_12
  mvP4 : ArithRelativeFormCond_11
  symbols : ArithRelativeFormCond_8
/-- 汇集tangent、next等数据。 -/
structure IntegerSimpleRootIffGateData : Prop where
  tangent : ArithRelativeFormCond_2
  constantCoeffEqAlgebraMap : MvPolyAevalCond_18
  next : LiftCardCondCond
  zero : LangCond_7
  relation : ArithRelativeFormCond_6
  matrixCard : NumFieldMatrixCond_6
  height : NumFieldFinrankCond_26
  mono : NumFieldMatrixCond_3
  step : AbcRelativeFixedDegreeCond_2
  algebraicIndependentGtIdeal : AbcRelativeFixedDegreeCond
  normLeEval : TowerFactorialCond
/-- 由up推出ChainValid。 -/
theorem clearTaylorExpansion (s : MaxFieldWideLeafData) (a : ℕ) :
    ChainValid (exLogCard a 7) (ModelIsAdmissibleCond_2 a) := by
  have up : ∀ i j, i < j → MatIsSymmCases a (exLogCard a i) (exLogCard a j) := fun _ _ h => bGtPowLePowRight arithmeticAux_17 h
  have clear := WittTaylorExpansion.aevalEq_54 arithmeticSubmodMatrix
  have root := powBoundArith a _ _ (up 0 1 (by norm_num))
  exact bGtLtSuccSelf s boundedDegreeCardEq valueNonnegUnfold (hgFinrankExp hnormUnits)
    (MemSingletonMulMulHeightFunProdEqTheory.hnElim hnormValuePos) ExplicitInequalities.etaleLamElim
        FinitePlaceCoreTheory.supportFinitePlace arithmeticAux_17
    succIterateSuccApply HeightResidueShortCoversData.hstepAeval HeightResidueShortCoversData.hGGAsSum
        HeightResidueShortCoversData.leTransPowBound
    HeightResidueShortCoversData.hstepHsize HeightResidueShortCoversData.denCof HeightResidueShortCoversData.powBoundHnorm
        HeightResidueShortCoversData.baseAux_3
    hstepCard
    (hstepLogBound a _ _ (up 2 5 (by norm_num))
        (addBoundSuccPos a _ _ (up 1 2 (by norm_num)) root))
    (hDPowBound (hCompSubring algebraicClosureIdealMap subsingletonOrNontrivial) a _ _
        (up 3 6 (by norm_num))
      (cardUnit a _ _ (up 1 3 (by norm_num)) root)
      (hstepIsAdmissible a _ _ (up 2 3 (by norm_num))
          (cardUnit a _ _ (up 1 2 (by norm_num)) root))
      (clearHstep clear a _ _ (up 1 3 (by norm_num))
        (HeightResidueShortCoversData.addBoundNatDegree a _ _ (up 0 1 (by norm_num))))
      (clearElim clear WittVan.elim a _ _ (up 0 3 (by norm_num))))
/-- 由s.gate推出NumFieldCardCond。 -/
theorem gateBGt (f : MaxFieldWideLeafData) (s : MatrixSectionsModelGateData) (a : ℕ) : NumFieldCardCond a (exLogCard a 8) :=
  s.gate valueNonnegUnfold arithmeticAux_17 (s.choice (elimLogPos hnormUnits)
      (finrankInfinitePlace hnormValuePos))
    (One.cardCardSum UniformlyEncardCond.monotoneWittVector One.sumEqEvalEq arithmeticSubmodMatrix_7 aevalCoeff
        evalEqAevalCoeff) a _ _
    (bGtPowLePowRight (i := 7) arithmeticAux_17)
    (s.model boundedDegree_2 arithmeticAux_17 a _ _ (bGtPowLePowRight (i := 4) arithmeticAux_17)
      (arithmeticAux_32 (UniformEffectiveAlgebra.bGtHeight arithmeticAux_17) a EffectiveLogDerivatives.TopologicalSpaceENNRealCond.hdownHliftIdealSpan
          MvPolyPolyRootClsData.unfoldMvPoly
        MvPolyPolyRootClsData.unfoldHunit _ fun _ => le_rfl))
    (clearTaylorExpansion f a _ fun _ => le_rfl)
open One PrAxioms.SymbolBound in
/-- 由powerSeries_10推出SymbolBound。 -/
theorem rootsAux_3 (s : PushNotHcardLogOpenImmersionData) : SymbolBound :=
  have split := powerSeries_10 hyPowerSeries matrixIsLowerTriangular
  have roots := boundMax powerSeriesCoeff_2 hunitOrder subNeZeroPos hasseDerivEval maxLeMaxLeRfl
      posMulNeZero rangeHGdef
    maxFactorial_4 hunitPowerSeries posPowerSeries matrixIsLowerTriangular split hcritDerivative
  have iooNeHasDerivAt := s.iooNeHasDerivAt factorialBoundFactorial split
  have normLeEval := s.normLeEval factorialBoundFactorial iooNeHasDerivAt roots.1 roots.2
      (s.congruence matrixIsLowerTriangular split hcritDerivative)
  s.symbols factorialBoundFactorial (s.mvP4 normLeEval (s.minor iooNeHasDerivAt) s.maximalEqLog s.wittVectorRangeBound
      (s.row normLeEval s.fibreAux))
/-- 由线性关系推出RelativeAt。 -/
theorem RelativeAt.mono {r n C E C' E' : ℕ} (h : RelativeAt r n C E) (hC : C ≤ C') (hE : E ≤ E') :
    RelativeAt r n C' E' := fun k F _ _ _ _ _ hr x h₀ h₁ => by
  have low := (SlopeReduction.logBound_18 E' k).2.2.2.1 C E hE
  have high := (SlopeReduction.logBound_18 E' k).2.1 C C' hC
  have := h k F hr x h₀ h₁
  unfold SlopeReduction.exLogCard logRootDiscr at low high
  linarith
/-- 由fibre推出RelativeAt等条件同时成立。 -/
theorem relativeAt (f : MaxFieldWideLeafData) (g : MatrixSectionsModelGateData) (y : PushNotHcardLogOpenImmersionData) (s : IntegerSimpleRootIffGateData) :
    (∀ r n, RelativeAt r n (arithmeticRelativeForm_2 r n) (arithmeticRelativeForm_3 r n)) ∧ RelativeAtTowerCond :=
  have fibre := UniformEffectiveAlgebra.bGtHeight arithmeticAux_17
  have main := s.algebraicIndependentGtIdeal valueNonnegUnfold (s.next PrimeCharPCond.evRange)
    (fun d => s.zero d _ _ (bGtPowLePowRight (i := 2) arithmeticAux_17) (bGtSuccPos fibre d fibre.root 1)
        (parametersBGt fibre d 0))
    s.height (s.step valueNonnegUnfold arithmeticAux_17 s.tangent
      (fun d => s.relation s.constantCoeffEqAlgebraMap d _ _ (bGtPowLePowRight (i := 2) arithmeticAux_17)
          (bGtSuccPos fibre d fibre.height 1)
        (parametersBGt fibre d 0))
      s.matrixCard s.height s.mono (rootsAux_3 y) (g.smLeSum valueNonnegUnfold arithmeticAux_17 (gateBGt f g)))
  ⟨main, fun r n => (main r n).mono (s.normLeEval arithmeticAux_17 r n).1 (s.normLeEval arithmeticAux_17 r n).2⟩
end Arithmetic.RelativeForm
end
