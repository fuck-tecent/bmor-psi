import Conjectures.Goldbach.AlreadSumProduct.CharacteristicPElimination2
import Conjectures.Goldbach.AlreadSumProduct.SharpInequalityAssembly
import Conjectures.Goldbach.AlreadSumProduct.PlacesAndVarieties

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

/-! 研究数域上的点及其各位的局部方程。从局部环的表示检验函数的正则性。把一次转移的条件化为整环上的关系。 -/

/- P.M29971 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.IntegerPointTransfer
open APF APF.PPM.WCP MvPolynomial
section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
/-- 估计 smDep p dep K ω γ 的上界。 -/ theorem depBound_5 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : smDep p dep K ω γ ≤ smDep p dep K ω γ' :=
  fun _ hQ => depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
/-- 证明 (1 : psIdl K dep) ∈ smDep p dep K ω γ。 -/ theorem depMembership_2 {ω : ι → ℝ} {γ : ℝ} (h : 0 ≤ γ) : (1 : psIdl K dep) ∈ smDep p dep K ω γ := by
  have h0 : (1 : psIdl K dep) ∈ smDep p dep K ω 0 := by
    simpa using powDep (p := p) (ω := ω) (γ := 0) (Q := (0 : psIdl K dep)) (zero_mem _) 0
  exact depBound_5 h h0
/-- 证明 x ∈ M' * N'。 -/ theorem xMemMul {M M' N N' : Submodule K (psIdl K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : psIdl K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  (mul_le_mul' hM hN : M * N ≤ M' * N') hx
/-- 以 smDep p dep K ω (γ + γ') 作为左端的上界。 -/ theorem depBound_8 {ω : ι → ℝ} (γ γ' : ℝ) :
    smDep p dep K ω γ * smDep p dep K ω γ' ≤ smDep p dep K ω (γ + γ') :=
  Submodule.mul_le.2 fun _ hQ _ hR => mulDep hQ hR
/-- 证明 x * y ∈ M * smDep p dep K ω (s + t)。 -/ theorem mulMemDep_2 {ω : ι → ℝ} {M : Submodule K (psIdl K dep)} {s t : ℝ} {x y : psIdl K dep}
    (hx : x ∈ M * smDep p dep K ω s) (hy : y ∈ smDep p dep K ω t) : x * y ∈ M * smDep p dep K ω (s + t) := by
  have := Submodule.mul_mem_mul hx hy
  rw [mul_assoc M] at this
  exact xMemMul le_rfl (depBound_8 s t) this
/-- 证明 x ∈ M' * smDep p dep K ω s'。 -/ theorem xMemDep {ω : ι → ℝ} {M M' : Submodule K (psIdl K dep)} {s s' : ℝ} {x : psIdl K dep}
    (hM : M ≤ M') (hs : s ≤ s') (hx : x ∈ M * smDep p dep K ω s) : x ∈ M' * smDep p dep K ω s' :=
  xMemMul hM (depBound_5 hs) hx
/-- 证明 x ∈ M * smDep p dep K ω s。 -/ theorem xMemDep_2 {ω : ι → ℝ} {M : Submodule K (psIdl K dep)} {s : ℝ} (hs : 0 ≤ s) {x : psIdl K dep}
    (hx : x ∈ M) : x ∈ M * smDep p dep K ω s := by
  have h := Submodule.mul_mem_mul hx (depMembership_2 (p := p) (dep := dep) (K := K) (ω := ω) hs)
  rwa [mul_one] at h
omit [Fact p.Prime] in
/-- 证明 x 属于右端集合。 -/ theorem xMemSubmod_2 {ω : ι → ℝ} (S S' : Submodule K (psIdl K dep)) {s : ℝ} {x : psIdl K dep}
    (hx : x ∈ smDep p dep K ω s) : x ∈ (Submodule.span K {(1 : psIdl K dep)} ⊔ S ⊔ S') * smDep p dep K ω s := by
  have h := Submodule.mul_mem_mul (Submodule.mem_sup_left (T := S') (Submodule.mem_sup_left (T := S)
    (Submodule.mem_span_singleton_self (R := K) (1 : psIdl K dep)))) hx
  rwa [one_mul] at h
/-- 证明 Y 属于右端集合。 -/ theorem yMemSubmod_3 {N M : Submodule K (psIdl K dep)} (hNM : N ≤ M) {v a g Y : psIdl K dep}
    {k q s b : ℝ} (hvAux : v - (1 + a * g) ∈ N * smDep p dep K 1 k) (ha : a ∈ smDep p dep K 1 1)
    (hY : Y ∈ smDep p dep K 1 q) (hMulMemDep : g * Y ∈ M * smDep p dep K 1 s) (hq : q ≤ b) (hs : s + 1 ≤ b)
    (hAddLeB : k + q ≤ b) : Y ∈ (Submodule.span K {v} ⊔ M) * smDep p dep K 1 b := by
  have e : Y = v * Y - (g * Y) * a - (v - (1 + a * g)) * Y := by ring
  rw [e]
  refine sub_mem (sub_mem ?_ ?_) ?_
  · exact xMemMul le_sup_left (depBound_5 hq)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) hY)
  · exact xMemDep le_sup_right hs (mulMemDep_2 hMulMemDep ha)
  · exact xMemDep (hNM.trans le_sup_right) hAddLeB (mulMemDep_2 hvAux hY)
end
section maximalEqLog
variable {φ R : Type} [One R] (v : R) (u : φ → R) (f : φ)
/-- 由定义得 maximalEqLog v u 0 none = v。 -/ theorem vEq_64 : maximalEqLog v u 0 none = v := rfl
/-- 由定义得 maximalEqLog v u 0 (some f) = 1。 -/ theorem oneEq_428 : maximalEqLog v u 0 (some f) = 1 := rfl
/-- 由定义得 maximalEqLog v u 1 none = 1。 -/ theorem oneEq_479 : maximalEqLog v u 1 none = 1 := rfl
/-- 由定义得 maximalEqLog v u 1 (some f) = u f。 -/ theorem arithmeticSubmodMatrixEq_2 : maximalEqLog v u 1 (some f) = u f := rfl
/-- 由定义得 maximalEqLog v u 2 none = v。 -/ theorem vEq_76 : maximalEqLog v u 2 none = v := rfl
/-- 由定义得 maximalEqLog v u 2 (some f) = 1。 -/ theorem oneEq_456 : maximalEqLog v u 2 (some f) = 1 := rfl
end maximalEqLog
/-- 证明 x ∈ null p K n k r τ γ U (j + 1)。 -/ theorem xMemArith {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
    {r : Pt p κ (psIdl K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → psIdl K fun _ : ι => n} {j : ℕ}
    {x : psIdl K fun _ : ι => n} (h1 : x ∈ smDep p _ K 1 k) (h2 : x ∈ smDep p _ K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ sm15 p K n k r ⊔ null p K n k r τ γ U j) * smDep p _ K 1 k) :
    x ∈ null p K n k r τ γ U (j + 1) := by
  rw [null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)
/-- 证明 sm15 p K n k r ≤ sm15 p K n k' r。 -/ theorem unfoldSubmodLe {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} {n k k' : ℕ} (hk : k ≤ k')
    (r : Pt p κ (psIdl K fun _ : ι => n)) : sm15 p K n k r ≤ sm15 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (depBound_5 (Nat.cast_le.2 hk)))
/-- 证明条件 PrimeSubmodCond_5。 -/ theorem hkCastNonneg : PrimeSubmodCond_5 := by
  intro p _ K _ ι κ φ n k k' r τ γ v a g h t w ℓ u 𝒳 hk _ hvAux ha hg ht hw _ hℓ hSubmodDepEq_3 hSubmodSubmodEq depAux_149 hX hgh depAux_162
  have hk' : (2 * k + 2 : ℝ) ≤ k' := by exact_mod_cast hk
  have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hN := unfoldSubmodLe (K := K) (ι := ι) (n := n) (show k ≤ k' by omega) r
  have hSubmodDepMembership_2 : ∀ f, ∀ X ∈ 𝒳, ∀ B ∈ smDep p _ K 1 k, X - u f * B ∈ smDep p _ K 1 k →
      X - u f * B ∈ smDep p _ K τ (γ 0) → g * (X - u f * B) ∈ sm15 p K n k r * smDep p _ K 1 k →
      X - u f * B ∈ null p K n k' r τ γ (maximalEqLog v u) 1 := by
    intro f X _ B _ hY hYMemSubmodDep hMulMemDep
    refine xMemArith (j := 0) (depBound_5 (by linarith) hY) hYMemSubmodDep ?_
    rintro (_ | f')
    · rw [vEq_64]
      have := yMemSubmod_3 (b := k') le_rfl hvAux ha hY hMulMemDep (by linarith) (by linarith) (by linarith)
      exact xMemDep (sup_le (le_sup_left.trans le_sup_left) (hN.trans (le_sup_right.trans le_sup_left)))
        le_rfl this
    · rw [oneEq_428]
      exact xMemSubmod_2 _ _ (depBound_5 (by linarith) hY)
  have hNullEqBy : 𝒳 ≤ null p K n k' r τ γ (maximalEqLog v u) 2 := by
    intro X depAux_160
    refine xMemArith (j := 1) (depBound_5 (by linarith) (hSubmodSubmodEq depAux_160)) (depAux_149 depAux_160) ?_
    rintro (_ | f)
    · rw [oneEq_479]
      exact xMemSubmod_2 _ _ (depBound_5 (by linarith) (hSubmodSubmodEq depAux_160))
    · obtain ⟨B, hB, hY, hYMemSubmodDep, hMulMemDep⟩ := hX f X depAux_160
      rw [arithmeticSubmodMatrixEq_2]
      have e : X = u f * B + (X - u f * B) := by ring
      rw [e]
      refine add_mem ?_ ?_
      · exact xMemMul (le_sup_left.trans le_sup_left) (depBound_5 (by linarith))
          (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self (u f)) hB)
      · exact xMemDep le_sup_right le_rfl
          (xMemDep_2 (by linarith) (hSubmodDepMembership_2 f X depAux_160 B hB hY hYMemSubmodDep hMulMemDep))
  refine xMemArith (j := 2) (depBound_5 (by linarith) hℓ) hSubmodDepEq_3 ?_
  rintro (_ | f)
  · rw [vEq_76]
    have hSubmodEqBy_6 : g * ℓ ∈ (𝒳 ⊔ sm15 p K n k r ⊔ Submodule.span K {v}) * smDep p _ K 1 (k + 1) := by
      have e : g * ℓ = (g * h) * t + v * (g * w) + (ℓ - (t * h + v * w)) * g := by ring
      rw [e]
      refine add_mem (add_mem ?_ ?_) ?_
      · exact xMemDep le_sup_left le_rfl (mulMemDep_2 hgh ht)
      · exact xMemMul le_sup_right le_rfl
          (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) (mulDep hg hw))
      · exact xMemDep ((le_sup_right).trans le_sup_left) (by linarith)
          (Submodule.mul_mem_mul depAux_162 hg)
    have := yMemSubmod_3 (b := k') (le_sup_right.trans le_sup_left) hvAux ha hℓ hSubmodEqBy_6
      (by linarith) (by linarith) (by linarith)
    refine xMemDep ?_ le_rfl this
    refine sup_le (le_sup_left.trans le_sup_left) (sup_le (sup_le ?_ ?_) (le_sup_left.trans le_sup_left))
    · exact hNullEqBy.trans le_sup_right
    · exact hN.trans (le_sup_right.trans le_sup_left)
  · rw [oneEq_456]
    exact xMemSubmod_2 _ _ (depBound_5 (by linarith) hℓ)
end Arithmetic.submoduleMatrix.IntegerPointTransfer
end
end

/- P.M51621 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V.EffectiveForm
open Fintype (card)
/-- 用多元多项式定义 dualNum3。 -/ def dualNum3 {σ ν : Type} (R : ν → MvPolynomial (Option σ) ℤ) (l : ν) : MvPolynomial (σ ⊕ ν) ℤ :=
  rename (fun o : Option σ => o.elim (.inr l) .inl) (R l)
/-- 规定所列情形至少成立一种。 -/ def MvPolyCardCond_34 (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (n β : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (R : ν → MvPolynomial (Option σ) ℤ),
    card σ ≤ n → card ν ≤ 2 ^ β → (∀ l, BddDegA (2 ^ β) (R l)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), Tangent (dualNum3 R) x v →
      Exceptional (e n β (finrank ℚ F)) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
        (∀ w, matrixDet_3 x v (a w) ≠ 0) → (∀ w, matrixDet_3 x v (b w) ≠ 0) →
        infinitePlaceMult (matrixDet_3 x v) (fun I s => x (I s)) a b ≤
          (1 / 2 ^ β : ℝ) * ∑ i, logHeight₁ (x (.inl i)) + err n β (finrank ℚ F) (Real.log |(discr F : ℝ)|)
/-- 规定 MvPolyCardCond_34 的适用条件。 -/ def ArithCond_599 (E : ℕ → ℕ → ℕ) : Prop :=
  MvPolyCardCond_34 (fun n β d => E (n + d) β) fun n β d L => L + E (n + d) β
/-- 用幂塔定义 towerAux。 -/ def towerAux (a β : ℕ) : ℕ := tower 4 (2 ^ (10 ^ 4 * (a + 1) ^ 3) * (β + 1))
/-- 规定条件 ArithCond_599 towerAux。 -/ def TowerCond_5 : Prop := ArithCond_599 towerAux
/-- 取值为 tower 5 (10 ^ 8 * (g + 1) ^ 3)。 -/ def towerAux_2 (g : ℕ) : ℕ := tower 5 (10 ^ 8 * (g + 1) ^ 3)
/-- 规定 MvPolyCardCond_7 的适用条件。 -/ def TowerCond : Prop := EffectiveLogDerivatives.MvPolyCardCond_7 towerAux_2 towerAux_2 ∧ EffectiveLogDerivatives.NumFieldFinrankCond_79 towerAux_2 towerAux_2
end Arithmetic.V.SharpForm
end
end

/- P.M62924 -/
section
namespace Arithmetic.IsComplete
open AlgebraicGeometry CategoryTheory Arithmetic.V.SchemeSetting
section Scheme
variable {X : Scheme.{0}} [IsIntegral X]
/-- 用结构映射定义 localRing。 -/ noncomputable def localRing (x : X) : Subring X.functionField := (algebraMap (X.presheaf.stalk x) X.functionField).range
/-- 证明两组条件等价。 -/ theorem localRingIffMvPoly {x : X} {f : X.functionField} : f ∈ localRing x ↔ RegAt x f := Iff.rfl
/-- 证明单射性。 -/ theorem injectiveAlgebraMap_3 (x : X) : Function.Injective (algebraMap (X.presheaf.stalk x) X.functionField) :=
  IsFractionRing.injective _ _
/-- 证明函数在给定点的正则性。 -/ theorem regAtGenericPoint (f : X.functionField) : RegAt (genericPoint X) f := by
  refine ⟨f, ?_⟩
  change (X.presheaf.stalkSpecializes _).hom f = f
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  rfl
/-- 证明 genericPoint X ∈ U。 -/ theorem genericPoint_mem {U : X.Opens} {x : X} (hx : x ∈ U) : genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).2 ⟨x, trivial, hx⟩
/-- 选取 U 使 x ∈ U。 -/ theorem genericPointMemRegAt {x : X} {f : X.functionField} (hf : RegAt x f) :
    ∃ U : X.Opens, x ∈ U ∧ ∀ y ∈ U, RegAt y f := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨U, hU, s, rfl⟩ := X.presheaf.exists_germ_eq a
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  exact ⟨U, hU, fun y hy => ⟨X.presheaf.germ U y hy s, (Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hy s).trans
    (Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hU s).symm⟩⟩
omit [IsIntegral X] in
/-- 证明 hU.fromSpec p ∈ U。 -/ theorem fromSpecMemU {U : X.Opens} (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(X, U)) : hU.fromSpec p ∈ U := by
  rw [← SetLike.mem_coe, ← hU.range_fromSpec]
  exact ⟨p, rfl⟩
/-- 证明两组条件等价。 -/ theorem regAtIffAsIdeal {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] (p : PrimeSpectrum Γ(X, U))
    (y : X.functionField) : RegAt (hU.fromSpec p) y ↔
      ∃ s ∉ p.asIdeal, X.germToFunctionField U s * y ∈ Set.range (X.germToFunctionField U) := by
  have hx : hU.fromSpec p ∈ U := fromSpecMemU hU p
  let _ : Algebra Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec p, hx⟩
  have : IsLocalization p.asIdeal.primeCompl (X.presheaf.stalk (hU.fromSpec p)) :=
    hU.isLocalization_stalk' p hx
  have hcomp : ∀ f : Γ(X, U), algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField
      (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) f) = X.germToFunctionField U f :=
    fun f ↦ Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hx f
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl z
    refine ⟨s, s.2, a, ?_⟩
    have h := congrArg (algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField)
      (IsLocalization.mk'_spec (X.presheaf.stalk (hU.fromSpec p)) a s)
    rw [map_mul, hcomp, hcomp] at h
    rw [mul_comm, h]
  · rintro ⟨s, hs, a, ha⟩
    let s' : p.asIdeal.primeCompl := ⟨s, hs⟩
    refine ⟨IsLocalization.mk' (X.presheaf.stalk (hU.fromSpec p)) a s', ?_⟩
    have h := congrArg (algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField)
      (IsLocalization.mk'_spec (X.presheaf.stalk (hU.fromSpec p)) a s')
    rw [map_mul, hcomp, hcomp] at h
    have hs0 : X.germToFunctionField U s ≠ 0 := by
      intro h0
      apply hs
      rw [(Scheme.germToFunctionField_injective X U).eq_iff' (map_zero _)] at h0
      rw [h0]
      exact p.asIdeal.zero_mem
    apply mul_right_cancel₀ hs0
    rw [h, ha, mul_comm]
/-- 证明两组条件等价。 -/ theorem rangeIffRegAt {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] (y : X.functionField) :
    y ∈ Set.range (X.germToFunctionField U) ↔ ∀ x ∈ U, RegAt x y := by
  constructor
  · rintro ⟨f, rfl⟩ x hx
    exact ⟨X.presheaf.germ U x hx f,
      Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hx f⟩
  · intro hy
    let I : Ideal Γ(X, U) :=
      { carrier := {a | X.germToFunctionField U a * y ∈ Set.range (X.germToFunctionField U)}
      , add_mem' := by
          rintro a c ⟨a', ha⟩ ⟨c', hc⟩
          exact ⟨a' + c', by simp only [map_add, ha, hc, add_mul]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := by
          rintro c a ⟨a', ha⟩
          exact ⟨c * a', by simp only [smul_eq_mul, map_mul, ha, mul_assoc]⟩ }
    have hI : I = ⊤ := by
      by_contra hNeA
      obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hNeA
      obtain ⟨s, hs, hsy⟩ := (regAtIffAsIdeal hU ⟨m, hm.isPrime⟩ y).1
        (hy _ (fromSpecMemU hU _))
      exact hs (hIm hsy)
    obtain ⟨c, hc⟩ : (1 : Γ(X, U)) ∈ I := hI ▸ Submodule.mem_top
    exact ⟨c, by simpa using hc⟩
end Scheme
namespace Variety
variable {k : Type} [Field k] {V : Variety k} {x : V.X} {f g : V.K}
/-- 证明函数在给定点的正则性。 -/ theorem regAtAlgebraMap (x : V.X) (c : k) : RegAt x (algebraMap k V.K c) := by
  have : Nonempty (⊤ : V.X.Opens) := ⟨⟨x, trivial⟩⟩
  rw [V.algebraMap_eq]
  exact ⟨V.X.presheaf.germ ⊤ x trivial (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ V.toBase.appTop).hom c),
    Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) (U := ⊤) trivial _⟩
/-- 归纳得函数在给定点的正则性。 -/ theorem regAt_8 {s : Set V.K} (hs : ∀ y ∈ s, RegAt x y) (hf : f ∈ Algebra.adjoin k s) :
    RegAt x f := by
  induction hf using Algebra.adjoin_induction with
  | mem y hy => exact hs y hy
  | algebraMap c => exact regAtAlgebraMap x c
  | add _ _ _ _ ha hb => exact (localRing x).add_mem ha hb
  | mul _ _ _ _ ha hb => exact (localRing x).mul_mem ha hb
/-- 给出 IsUnitAt x (algebraMap _ V.K a) 的充要条件。 -/ theorem algebraMapIffIsUnit {a : V.X.presheaf.stalk x} : IsUnitAt x (algebraMap _ V.K a) ↔ IsUnit a := by
  constructor
  · rintro ⟨h₀, -, b, hb⟩
    exact IsUnit.of_mul_eq_one b (injectiveAlgebraMap_3 x (by rw [map_mul, hb, mul_inv_cancel₀ h₀, map_one]))
  · rintro ⟨u, rfl⟩
    exact ⟨(u.isUnit.map _).ne_zero, ⟨_, rfl⟩, ↑u⁻¹, by simp⟩
/-- 证明条件 IsUnitAt x (f * g)。 -/ theorem IsUnitAt.mul (hf : IsUnitAt x f) (hg : IsUnitAt x g) : IsUnitAt x (f * g) :=
  ⟨mul_ne_zero hf.1 hg.1, (localRing x).mul_mem hf.2.1 hg.2.1, mul_inv f g ▸ (localRing x).mul_mem hf.2.2 hg.2.2⟩
/-- 证明条件 IsUnitAt x f⁻¹。 -/ theorem IsUnitAt.fderivE (hf : IsUnitAt x f) : IsUnitAt x f⁻¹ := ⟨inv_ne_zero hf.1, hf.2.2, (inv_inv f).symm ▸ hf.2.1⟩
/-- 证明 D.eqn x 非零。 -/ theorem Divisor.eqnNeZero (D : V.Divisor) (x : V.X) : D.eqn x ≠ 0 := by
  obtain ⟨U, hx, h⟩ := D.locally x
  exact fun h₀ => (h x hx).1 (by rw [h₀, zero_div])
namespace PtA
variable {F : Type} [Field F] [Algebra k F] (P : V.PtA F)
/-- 证明 P.valueAux (algebraMap _ V.K a) = P.eval a。 -/ theorem valueEqEval (a : V.X.presheaf.stalk P.pt) : P.valueAux (algebraMap _ V.K a) = P.eval a :=
  (injectiveAlgebraMap_3 P.pt).extend_apply _ _ a
/-- 给出 P.valueAux (algebraMap k V.K c) 的等价表达式。 -/ theorem schemeEq (c : k) : P.valueAux (algebraMap k V.K c) = algebraMap k F c := by
  obtain ⟨a, ha⟩ := regAtAlgebraMap P.pt c
  rw [← ha, valueEqEval, P.eval_const c a ha]
/-- 给出 P.valueAux (f + g) 的等价表达式。 -/ theorem valueEq_2 (hf : RegAt P.pt f) (hg : RegAt P.pt g) : P.valueAux (f + g) = P.valueAux f + P.valueAux g := by
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro hf hg
  rw [← map_add, valueEqEval, valueEqEval, valueEqEval, map_add]
/-- 给出 P.valueAux (f * g) 的等价表达式。 -/ theorem mulDistinct (hf : RegAt P.pt f) (hg : RegAt P.pt g) : P.valueAux (f * g) = P.valueAux f * P.valueAux g := by
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro hf hg
  rw [← map_mul, valueEqEval, valueEqEval, valueEqEval, map_mul]
/-- 分类得两组条件等价。 -/ theorem valueIff : P.valueAux f ≠ 0 ↔ IsUnitAt P.pt f := by
  by_cases hf : RegAt P.pt f
  · obtain ⟨a, rfl⟩ := hf
    have := P.isLocalHom
    rw [valueEqEval, algebraMapIffIsUnit, ← isUnit_iff_ne_zero, isUnit_map_iff]
  · exact ⟨fun h => absurd (Function.extend_apply' _ _ _ hf) h, fun h => absurd h.2.1 hf⟩
/-- 证明 P.valueAux f⁻¹ = (P.valueAux f)⁻¹。 -/ theorem valueEq_6 (hf : IsUnitAt P.pt f) : P.valueAux f⁻¹ = (P.valueAux f)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← P.mulDistinct hf.2.2 hf.2.1, inv_mul_cancel₀ hf.1, ← map_one (algebraMap k V.K), schemeEq, map_one]
end PtA
end Variety
/-- 归纳得 f ∈ O。 -/ theorem ArithCond_2.fMemO_2 {k K ι : Type} [Field k] [NumberField k] [Field K] [Algebra k K]
    {O : ValuationSubring K} {t : ι → K} (h : ArithCond_2 O t) {f : K} (hf : f ∈ Algebra.adjoin k (Set.range t)) :
    f ∈ O := by
  induction hf using Algebra.adjoin_induction with
  | mem y hy => obtain ⟨j, rfl⟩ := hy; exact h.2 j
  | algebraMap c =>
    let ρ : ℚ →+* O := ((algebraMap k K).comp (algebraMap ℚ k)).codRestrict O fun q => by simpa using h.1 q
    have hc : IsIntegral O (algebraMap k K c) :=
      (Algebra.IsIntegral.isIntegral (R := ℚ) c).map_of_comp_eq ρ (algebraMap k K) (RingHom.ext fun _ => rfl)
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hc
    exact hy ▸ y.2
  | add _ _ _ _ ha hb => exact O.add_mem _ _ ha hb
  | mul _ _ _ _ ha hb => exact O.mul_mem _ _ ha hb
end Arithmetic.IsComplete
end

/- P.M09976 -/
section
noncomputable section
namespace Arithmetic.IsComplete
open AlgebraicGeometry CategoryTheory KaehlerDifferential IsLocalRing Arithmetic.V.SchemeSetting
namespace ArithCond_202
/-- 化简左端为 ∑ q, φ ((P * Q) i q) • u q。 -/ private theorem sumEqMulVec {O K E : Type} [CommRing O] [Field K] [AddCommGroup E] [Module K E]
    (φ : O →+* K) {m l r : ℕ} (P : Matrix (Fin m) (Fin l) O) (Q : Matrix (Fin l) (Fin r) O)
    (u : Fin r → E) (i : Fin m) :
    ∑ j, φ (P i j) • ∑ q, φ (Q j q) • u q = ∑ q, φ ((P * Q) i q) • u q := by
  simp_rw [Finset.smul_sum, smul_smul, ← map_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← map_sum, Matrix.mul_apply]
/-- 化简左端为 u i。 -/ private theorem matrixEq_1189 {O K E : Type} [CommRing O] [Field K] [AddCommGroup E] [Module K E]
    (φ : O →+* K) {r : ℕ} (u : Fin r → E) (i : Fin r) :
    ∑ q, φ ((1 : Matrix (Fin r) (Fin r) O) i q) • u q = u i := by
  simp [Matrix.one_apply]
/-- 选取 I 使 IsUnit (M.submatrix I id).det。 -/ private theorem existsIsUnitSubmatrix {O : Type} [CommRing O] [IsLocalRing O] {n s : ℕ}
    (M : Matrix (Fin s) (Fin n) O) (N : Matrix (Fin n) (Fin s) O) (h : N * M = 1) :
    ∃ I : Fin n → Fin s, IsUnit (M.submatrix I id).det := by
  let f := residue O
  have h' : N.map f * M.map f = 1 := by
    rw [← Matrix.map_mul, h, Matrix.map_one f (map_zero f) (map_one f)]
  have hspanA : Submodule.span (ResidueField O) (Set.range (M.map f)) = ⊤ := by
    have hr := range_vecMulLinear (M.map f)
    rw [LinearMap.range_eq_top.mpr fun y => ⟨Matrix.vecMul y (N.map f), by
      simp [Matrix.vecMul_vecMul, h']⟩] at hr
    exact hr.symm
  obtain ⟨ι, a, ha, hspImpl, hli⟩ := exists_linearIndependent' (ResidueField O) (M.map f)
  have : Finite ι := Finite.of_injective a ha
  have : Fintype ι := Fintype.ofFinite ι
  let β := Module.Basis.mk hli (by rw [hspImpl, hspanA])
  have hcard : Fintype.card ι = n := by
    rw [← Module.finrank_eq_card_basis β, Module.finrank_fin_fun]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨a ∘ e.symm, ?_⟩
  have linearIndependentAux_54 : LinearIndependent (ResidueField O) fun l => (M.submatrix (a ∘ e.symm) id).map f l :=
    hli.comp e.symm e.symm.injective
  have hu : IsUnit ((M.submatrix (a ∘ e.symm) id).map f).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp linearIndependentAux_54)
  have hdetAux : f (M.submatrix (a ∘ e.symm) id).det = ((M.submatrix (a ∘ e.symm) id).map f).det :=
    f.map_det _
  rw [← hdetAux] at hu
  exact (residue_ne_zero_iff_isUnit _).mp hu.ne_zero
/-- 选取 I 等，使所列约束同时成立。 -/ private theorem derE {O K E : Type} [CommRing O] [IsLocalRing O] [Field K]
    [AddCommGroup E] [Module K E] (φ : O →+* K) (hφ : Function.Injective φ) {n s : ℕ}
    {v : Fin n → E} {w : Fin s → E} (hvAux : LinearIndependent K v) (M : Matrix (Fin s) (Fin n) O)
    (N : Matrix (Fin n) (Fin s) O) (hM : ∀ j, w j = ∑ i, φ (M j i) • v i)
    (hN : ∀ i, v i = ∑ j, φ (N i j) • w j) :
    ∃ (I : Fin n → Fin s) (B : Matrix (Fin n) (Fin n) O),
      LinearIndependent K (fun l => w (I l)) ∧ ∀ i, v i = ∑ l, φ (B i l) • w (I l) := by
  have hNM : N * M = 1 := by
    ext i q
    have hsum :
        ∑ p, (φ ((N * M) i p) - φ ((1 : Matrix (Fin n) (Fin n) O) i p)) • v p = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, matrixEq_1189, ← sumEqMulVec φ N M v i]
      simp_rw [← hM, ← hN, sub_self]
    exact hφ (sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hvAux _ hsum q))
  obtain ⟨I, hI⟩ := existsIsUnitSubmatrix M N hNM
  set A := M.submatrix I id with hA
  refine ⟨I, A⁻¹, ?_, fun i => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have hw : ∀ l, w (I l) = ∑ p, φ (A l p) • v p := fun l => hM (I l)
    simp_rw [hw, Finset.smul_sum, smul_smul] at hg
    rw [Finset.sum_comm] at hg
    simp_rw [← Finset.sum_smul] at hg
    have h0 := Fintype.linearIndependent_iff.mp hvAux _ hg
    have hvm : Matrix.vecMul g (A.map φ) = 0 := by
      ext p; simpa [Matrix.vecMul, dotProduct] using h0 p
    have hAB : A.map φ * (A⁻¹).map φ = 1 := by
      rw [← Matrix.map_mul, Matrix.mul_nonsing_inv A hI,
        Matrix.map_one φ (map_zero φ) (map_one φ)]
    intro l
    have := congrFun (congrArg (fun y => Matrix.vecMul y ((A⁻¹).map φ)) hvm) l
    simpa [Matrix.vecMul_vecMul, hAB] using this
  · have hw : ∀ l, w (I l) = ∑ p, φ (A l p) • v p := fun l => hM (I l)
    simp_rw [hw, sumEqMulVec φ A⁻¹ A v i, Matrix.nonsing_inv_mul A hI, matrixEq_1189]
/-- 选取满足所列约束的 g。 -/ private theorem adjoinEqSum {k K : Type} [Field k] [Field K] [Algebra k K] {s : ℕ}
    (t : Fin s → K) {f : K} (hf : f ∈ Algebra.adjoin k (Set.range t)) :
    ∃ g : Fin s → K, (∀ j, g j ∈ Algebra.adjoin k (Set.range t)) ∧
      D k K f = ∑ j, g j • D k K (t j) := by
  induction hf using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    refine ⟨Pi.single j 1, fun i => ?_, ?_⟩
    · rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [hij]
    · simp [Pi.single_apply]
  | algebraMap c =>
    exact ⟨0, fun _ => Subalgebra.zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨ga, hga, hDa⟩ := ha
    obtain ⟨gb, hgb, hDb⟩ := hb
    refine ⟨ga + gb, fun j => Subalgebra.add_mem _ (hga j) (hgb j), ?_⟩
    simp [hDa, hDb, add_smul, Finset.sum_add_distrib]
  | mul a b ha' hb' ha hb =>
    obtain ⟨ga, hga, hDa⟩ := ha
    obtain ⟨gb, hgb, hDb⟩ := hb
    refine ⟨fun j => a * gb j + b * ga j, fun j => Subalgebra.add_mem _
      (Subalgebra.mul_mem _ ha' (hgb j)) (Subalgebra.mul_mem _ hb' (hga j)), ?_⟩
    rw [Derivation.leibniz, hDa, hDb]
    simp [add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
/-- 给出 D k K (algebraMap A K g) 的等价表达式。 -/ private theorem algebraMapEq_639 {k A K : Type} [Field k] [CommRing A] [Field K]
    [Algebra k A] [Algebra k K] [Algebra A K] [IsScalarTower k A K] {n : ℕ}
    (β : Module.Basis (Fin n) A Ω[A⁄k]) (a : Fin n → A) (hβ : ∀ i, β i = D k A (a i)) (g : A) :
    D k K (algebraMap A K g) =
      ∑ i, algebraMap A K (β.repr (D k A g) i) • D k K (algebraMap A K (a i)) := by
  rw [← map_D k k A K]
  conv_lhs => rw [← β.sum_repr (D k A g)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smul, hβ, map_D, algebraMap_smul]
/-- 证明符合约束的对象存在。 -/ private theorem algebraMapEq_245 {k A O K : Type} [Field k] [CommRing A]
    [CommRing O] [Field K] [Algebra k A] [Algebra k K] [Algebra A K]
    [IsScalarTower k A K] [Algebra A O] [Algebra O K] [IsScalarTower A O K] [IsFractionRing A K]
    (p : Ideal A) [p.IsPrime] [IsLocalization.AtPrime O p] {n : ℕ}
    (β : Module.Basis (Fin n) A Ω[A⁄k]) (a : Fin n → A) (hβ : ∀ i, β i = D k A (a i)) :
    (∀ o : O, ∃ c : Fin n → O, D k K (algebraMap O K o) =
        ∑ i, algebraMap O K (c i) • D k K (algebraMap O K (algebraMap A O (a i)))) ∧
      LinearIndependent K fun i => D k K (algebraMap O K (algebraMap A O (a i))) := by
  simp_rw [← IsScalarTower.algebraMap_apply]
  refine ⟨fun o => ?_, ?_⟩
  · obtain ⟨⟨f, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl o
    have hs : algebraMap A K s ≠ 0 := by
      refine (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr fun h => s.2 ?_
      rw [h]; exact p.zero_mem
    set o := IsLocalization.mk' O f s with ho
    have heightOneSpectrum_6 : algebraMap O K o * algebraMap A K s = algebraMap A K f := by
      rw [IsScalarTower.algebraMap_apply A O K s, IsScalarTower.algebraMap_apply A O K f,
        ← map_mul, ho, IsLocalization.mk'_spec]
    refine ⟨fun i => (algebraMap A O (β.repr (D k A f) i) - o * algebraMap A O
      (β.repr (D k A s) i)) * IsLocalization.mk' O 1 s, ?_⟩
    have hinv : algebraMap O K (IsLocalization.mk' O (1 : A) s) = (algebraMap A K s)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [IsScalarTower.algebraMap_apply A O K s, ← map_mul, IsLocalization.mk'_spec, map_one,
        map_one]
    have hf := algebraMapEq_639 (K := K) β a hβ f
    have boundedDegree_140 := algebraMapEq_639 (K := K) β a hβ s
    rw [← heightOneSpectrum_6, Derivation.leibniz] at hf
    have key : algebraMap A K s • D k K (algebraMap O K o) =
        ∑ i, (algebraMap A K (β.repr (D k A f) i) - algebraMap O K o *
          algebraMap A K (β.repr (D k A s) i)) • D k K (algebraMap A K (a i)) := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, ← boundedDegree_140]
      rw [← hf]; abel
    have hc : ∀ i, algebraMap O K ((algebraMap A O (β.repr (D k A f) i) - o * algebraMap A O
        (β.repr (D k A s) i)) * IsLocalization.mk' O 1 s) = (algebraMap A K s)⁻¹ *
        (algebraMap A K (β.repr (D k A f) i) - algebraMap O K o *
          algebraMap A K (β.repr (D k A s) i)) := fun i => by
      rw [map_mul, hinv, map_sub, map_mul, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply, mul_comm]
    simp_rw [hc, mul_smul, ← Finset.smul_sum, ← key, smul_smul, inv_mul_cancel₀ hs, one_smul]
    rfl
  · have := (β.linearIndependent.of_isLocalizedModule K (nonZeroDivisors A) (map k k A K))
    convert this using 1
    ext i
    simp [hβ, map_D]
/-- 证明 U = ⊤。 -/ private theorem uEqTop_2 {k : Type} [Field k] {U : (Spec (CommRingCat.of k)).Opens}
    {y : Spec (CommRingCat.of k)} (hy : y ∈ U) : U = ⊤ := by
  refine top_unique fun z _ => ?_
  rwa [Subsingleton.elim z y]
/-- 选取满足所列约束的 b。 -/ private theorem presheafEqAlgebraMap_2 {k : Type} [Field k] (V : Variety k) (x : V.X) :
    ∃ b : Fin V.dim → V.X.presheaf.stalk x,
      (∀ a : V.X.presheaf.stalk x, ∃ c : Fin V.dim → V.X.presheaf.stalk x,
        D k V.K (algebraMap _ V.K a) =
          ∑ i, algebraMap _ V.K (c i) • D k V.K (algebraMap _ V.K (b i))) ∧
      LinearIndependent V.K fun i => D k V.K (algebraMap _ V.K (b i)) := by
  obtain ⟨U, -, W, hW, hx, e, hsmImpl⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := V.dim)
      (f := V.toBase) x
  obtain rfl := uEqTop_2 (e hx)
  let φ : k →+* Γ(V.X, W) :=
    (V.toBase.appLE ⊤ W e).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  have hφ : φ.IsStandardSmoothOfRelativeDimension V.dim :=
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := V.dim)).right _
      (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv hsmImpl
  let := φ.toAlgebra
  have hsmImpl_2 : Algebra.IsStandardSmoothOfRelativeDimension V.dim k Γ(V.X, W) := hφ
  have : Nonempty W := ⟨⟨x, hx⟩⟩
  have : IsScalarTower k Γ(V.X, W) V.K := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    rw [V.algebraMap_eq, RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra]
    simp only [φ, Scheme.Hom.appLE, Scheme.germToFunctionField]
    rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp]
    congr 1
    simp only [Scheme.Hom.appTop, Category.assoc, TopCat.Presheaf.germ_res]
    rfl
  have := functionField_isFractionRing_of_isAffineOpen V.X W hW
  let := TopCat.Presheaf.algebra_section_stalk V.X.presheaf (⟨x, hx⟩ : W)
  have := functionField_isScalarTower V.X W ⟨x, hx⟩
  have := hW.isLocalization_stalk ⟨x, hx⟩
  obtain ⟨ι, σ, _, _, P, hP⟩ := hsmImpl_2.out
  have hcard : Cardinal.mk ((Set.range P.map)ᶜ : Set ι) = Cardinal.mk (Fin V.dim) := by
    rw [Cardinal.mk_fin, P.basisKaehler.mk_eq_rank'', P.rank_kaehlerDifferential, hP]
  obtain ⟨eqv⟩ := Cardinal.eq.mp hcard
  have hβ : ∀ i, P.basisKaehler.reindex eqv i = D k _ (P.val (eqv.symm i)) := fun i => by simp
  obtain ⟨h₁, h₂⟩ := algebraMapEq_245 (O := V.X.presheaf.stalk x)
    (K := V.K) (hW.primeIdealOf ⟨x, hx⟩).asIdeal _ _ hβ
  exact ⟨fun i => algebraMap Γ(V.X, W) _ (P.val (eqv.symm i)), h₁, h₂⟩
end ArithCond_202
open ArithCond_202
/-- 证明条件 ArithCond_202。 -/ theorem adjoinRange_2 : ArithCond_202 := by
  intro modMonomAux k _ V U s t x ht hx
  obtain ⟨b, hb₁, hb₂⟩ := presheafEqAlgebraMap_2 V x
  have hreg : ∀ f ∈ Algebra.adjoin k (Set.range t), RegAt x f :=
    fun f hf => (ht f).2 hf x hx
  have hRegAtEqSubsetAdjoin : ∀ j, RegAt x (t j) := fun j => hreg _ (Algebra.subset_adjoin ⟨j, rfl⟩)
  choose τ hτ using hRegAtEqSubsetAdjoin
  choose M hM using fun j => hb₁ (τ j)
  have hN : ∀ i, ∃ c : Fin s → V.X.presheaf.stalk x,
      D k V.K (algebraMap _ V.K (b i)) = ∑ j, algebraMap _ V.K (c j) • D k V.K (t j) := by
    intro i
    set g := algebraMap (V.X.presheaf.stalk x) V.K (b i) with hg
    obtain ⟨α, β, hαβ, hβ, hb⟩ := modMonomAux k V U x g hx ⟨b i, rfl⟩
    obtain ⟨valuationCond_96, hAevalEqMinpoly, hValueEqZero_33⟩ := adjoinEqSum t ((ht α).1 fun y hy => (hαβ y hy).1)
    obtain ⟨hExBd, hHEq, hMulEq_35⟩ := adjoinEqSum t ((ht β).1 fun y hy => (hαβ y hy).2)
    have hc : ∀ j, RegAt x (β⁻¹ * (valuationCond_96 j - g * hExBd j)) := fun j =>
      (localRing x).mul_mem hβ.2.2 ((localRing x).sub_mem (hreg _ (hAevalEqMinpoly j))
        ((localRing x).mul_mem ⟨b i, rfl⟩ (hreg _ (hHEq j))))
    choose c hc using hc
    refine ⟨c, ?_⟩
    have hL : β • D k V.K g = D k V.K α - g • D k V.K β := by
      rw [← hb, Derivation.leibniz]; abel
    have hD : D k V.K g = β⁻¹ • (D k V.K α - g • D k V.K β) := by
      rw [← hL, smul_smul, inv_mul_cancel₀ hβ.1, one_smul]
    simp_rw [hD, hc, hValueEqZero_33, hMulEq_35, Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib, ← sub_smul,
      Finset.smul_sum, smul_smul]
  choose N hN using hN
  obtain ⟨I, B, hli, hB⟩ := derE (algebraMap (V.X.presheaf.stalk x) V.K)
    (injectiveAlgebraMap_3 x) hb₂ M N (fun j => by simpa only [hτ] using hM j) hN
  refine ⟨I, hli, fun f ⟨o, ho⟩ => ?_⟩
  obtain ⟨c, hc⟩ := hb₁ o
  refine ⟨fun l => algebraMap _ V.K (∑ i, c i * B i l), fun l => ⟨_, rfl⟩, ?_⟩
  rw [← ho, hc]
  simp_rw [hB, Finset.smul_sum, smul_smul, ← map_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← map_sum]
end Arithmetic.IsComplete
end
end

/- P.M72653 -/
section
namespace Arithmetic.IsComplete
namespace NumFieldIsClosedCond
open IsLocalRing KaehlerDifferential TensorProduct
/-- 化简左端为 maximalIdeal O。 -/ private theorem ringHomEqMaximalIdeal (O : Type) [CommRing O] [IsLocalRing O] :
    RingHom.ker (algebraMap O (ResidueField O)) = maximalIdeal O :=
  ker_residue
section stalkAux
variable {k O : Type} [Field k] [CommRing O] [IsLocalRing O] [Algebra k O]
  [Algebra.FormallySmooth k O] [Algebra.FormallyEtale k (ResidueField O)]
/-- 证明双射性。 -/ private theorem bijectiveKerCotangentToTensor :
    Function.Bijective (kerCotangentToTensor k O (ResidueField O)) := by
  have hs : Function.Surjective (algebraMap O (ResidueField O)) := residue_surjective
  refine ⟨?_, fun w => ?_⟩
  · obtain ⟨l, hl⟩ := (Algebra.FormallySmooth.iff_split_injection (R := k) hs).mp inferInstance
    exact Function.LeftInverse.injective (g := l) fun x => LinearMap.congr_fun hl x
  · exact ((exact_kerCotangentToTensor_mapBaseChange k O _ hs) w).mp (Subsingleton.elim _ _)
/-- 化简左端为 ⊤。 -/ private theorem submodEqTop_21 {c : ℕ} (y : Fin c → O)
    (hy : Ideal.span (Set.range y) = maximalIdeal O) :
    Submodule.span (ResidueField O)
      (Set.range fun i => (1 : ResidueField O) ⊗ₜ[O] KaehlerDifferential.D k O (y i)) = ⊤ := by
  have hT := bijectiveKerCotangentToTensor (k := k) (O := O)
  have hkerAux := ringHomEqMaximalIdeal O
  rw [eq_top_iff]
  rintro w -
  obtain ⟨t, rfl⟩ := hT.2 w
  obtain ⟨⟨a, ha⟩, rfl⟩ := Ideal.toCotangent_surjective _ t
  have ha' : a ∈ Ideal.span (Set.range y) := hy ▸ hkerAux ▸ ha
  obtain ⟨r, hr⟩ := (Ideal.mem_span_range_iff_exists_fun).mp ha'
  have hyk : ∀ i, y i ∈ RingHom.ker (algebraMap O (ResidueField O)) := fun i =>
    hkerAux ▸ hy ▸ Ideal.subset_span ⟨i, rfl⟩
  have : (⟨a, ha⟩ : RingHom.ker (algebraMap O (ResidueField O))) = ∑ i, r i • ⟨y i, hyk i⟩ := by
    ext
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, smul_eq_mul]
    exact hr.symm
  rw [this, map_sum, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul, map_smul]
  exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
variable [IsNoetherianRing O] [Module.Free O Ω[O⁄k]] [Module.Finite O Ω[O⁄k]]
/-- 选取满足所列约束的 y。 -/ private theorem idealEqMaximalIdeal_2 :
    ∃ y : Fin (Module.finrank O Ω[O⁄k]) → O, Ideal.span (Set.range y) = maximalIdeal O := by
  have hT := bijectiveKerCotangentToTensor (k := k) (O := O)
  let b := Module.finBasis (ResidueField O) (ResidueField O ⊗[O] Ω[O⁄k])
  choose z hz using fun j => hT.2 (b j)
  choose w hw using fun j => Ideal.toCotangent_surjective _ (z j)
  have hkerAux := ringHomEqMaximalIdeal O
  have hspanA : Ideal.span (Set.range fun j => (w j : O)) = maximalIdeal O := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact hkerAux ▸ (w j).2
    · refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal O)
        (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson _) ?_
      intro a ha
      have ha' : a ∈ RingHom.ker (algebraMap O (ResidueField O)) := hkerAux ▸ ha
      set x := kerCotangentToTensor k O (ResidueField O)
        ((RingHom.ker (algebraMap O (ResidueField O))).toCotangent ⟨a, ha'⟩)
      choose μ hμ using fun j => residue_surjective (R := O) (b.repr x j)
      have hx : x = ∑ j, μ j • b j := by
        conv_lhs => rw [← b.sum_repr x]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hμ j, ← algebraMap_smul (ResidueField O) (μ j) (b j)]
        rfl
      have heq : (RingHom.ker (algebraMap O (ResidueField O))).toCotangent ⟨a, ha'⟩ =
          (RingHom.ker (algebraMap O (ResidueField O))).toCotangent (∑ j, μ j • w j) := by
        apply hT.1
        change x = _
        rw [hx, map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, map_smul, hw j, hz j]
      rw [Ideal.toCotangent_eq] at heq
      have heq2 : a - (↑(∑ j, μ j • w j) : O) ∈ maximalIdeal O ^ 2 := by
        rw [← hkerAux]
        exact heq
      have hsum : (↑(∑ j, μ j • w j) : O) ∈ Ideal.span (Set.range fun j => (w j : O)) := by
        rw [Submodule.coe_sum]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
          (Ideal.subset_span ⟨j, rfl⟩)
      have : a = (↑(∑ j, μ j • w j) : O) + (a - ↑(∑ j, μ j • w j)) := by ring
      rw [this]
      refine Submodule.add_mem_sup hsum ?_
      simpa [sq, Ideal.smul_eq_mul] using heq2
  have hr : Module.finrank (ResidueField O) (ResidueField O ⊗[O] Ω[O⁄k]) =
      Module.finrank O Ω[O⁄k] := Module.finrank_baseChange
  refine ⟨fun i => (w (Fin.cast hr.symm i) : O), ?_⟩
  rw [← hspanA]
  congr 1
  exact (finCongr hr.symm).surjective.range_comp fun j => (w j : O)
omit [IsNoetherianRing O] in
/-- 选取满足所列约束的 e。 -/ private theorem kaehlerDifferentialEqAlgebraMap_2 {K : Type} [Field K] [Algebra O K] [Algebra k K]
    [IsScalarTower k O K] (y : Fin (Module.finrank O Ω[O⁄k]) → O)
    (hy : Ideal.span (Set.range y) = maximalIdeal O) (a : O) :
    ∃ e : Fin (Module.finrank O Ω[O⁄k]) → O,
      KaehlerDifferential.D k K (algebraMap O K a) =
        ∑ i, algebraMap O K (e i) • KaehlerDifferential.D k K (algebraMap O K (y i)) := by
  have hspImpl := submodEqTop_21 (k := k) y hy
  have hli := linearIndependent_of_top_le_span_of_card_eq_finrank hspImpl.ge
    (by rw [Fintype.card_fin, Module.finrank_baseChange])
  let b := Module.Basis.mk hli hspImpl.ge
  have htop : Submodule.span O (Set.range fun i => KaehlerDifferential.D k O (y i)) = ⊤ :=
    span_eq_top_of_tmul_eq_basis _ b fun i => by simp [b]
  have hmem : KaehlerDifferential.D k O a ∈
      Submodule.span O (Set.range fun i => KaehlerDifferential.D k O (y i)) := htop ▸ trivial
  obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun O).mp hmem
  refine ⟨e, ?_⟩
  have := congrArg (KaehlerDifferential.map k k O K) he
  simp only [map_sum, map_smul, KaehlerDifferential.map_D] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [algebraMap_smul]
end stalkAux
/-- 证明满射性。 -/ private theorem surjectiveGtResidue {A O : Type} [CommRing A] [CommRing O]
    [Algebra A O] (p : Ideal A) [p.IsMaximal] [IsLocalization.AtPrime O p] [IsLocalRing O] :
    Function.Surjective fun a : A => residue O (algebraMap A O a) := by
  intro ζ
  obtain ⟨b, rfl⟩ := residue_surjective ζ
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl b
  let := Ideal.Quotient.field p
  have hs : Ideal.Quotient.mk p s.1 ≠ 0 := fun h => s.2 (Ideal.Quotient.eq_zero_iff_mem.mp h)
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk p s.1)⁻¹
  have hst : s.1 * t - 1 ∈ p := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, ht, mul_inv_cancel₀ hs, map_one,
      sub_self]
  have hmem : algebraMap A O (s.1 * t - 1) ∈ maximalIdeal O :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff O p _).mpr hst
  have h1 : residue O (algebraMap A O s.1) * residue O (algebraMap A O t) = 1 := by
    have := (residue_eq_zero_iff _).mpr hmem
    rwa [map_sub, map_mul, map_one, map_sub, map_mul, map_one, sub_eq_zero] at this
  have h2 : IsLocalization.mk' O a s * algebraMap A O s.1 = algebraMap A O a :=
    IsLocalization.mk'_spec O a s
  refine ⟨a * t, ?_⟩
  dsimp only
  calc residue O (algebraMap A O (a * t))
      = residue O (algebraMap A O a) * residue O (algebraMap A O t) := by rw [map_mul, map_mul]
    _ = residue O (IsLocalization.mk' O a s) *
          (residue O (algebraMap A O s.1) * residue O (algebraMap A O t)) := by
        rw [← h2, map_mul]; ring
    _ = residue O (IsLocalization.mk' O a s) := by rw [h1, mul_one]
end NumFieldIsClosedCond
open AlgebraicGeometry CategoryTheory IsLocalRing NumFieldIsClosedCond in
/-- 证明条件 NumFieldIsClosedCond。 -/ theorem smoothOfRelativeDimensionExistsIs_2 : NumFieldIsClosedCond := by
  intro k _ _ V x hx
  obtain ⟨U, -, W, hW, hxW, e, hstdImpl⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := V.dim)
      (f := V.toBase) x
  have hU : U = ⊤ := by
    rw [eq_top_iff]
    intro p _
    rw [Subsingleton.elim p (V.toBase x)]
    exact e hxW
  subst hU
  let φ : k →+* Γ(V.X, W) :=
    (V.toBase.appLE ⊤ W e).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  let : Algebra k Γ(V.X, W) := φ.toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension V.dim k Γ(V.X, W) :=
    RingHom.isStandardSmoothOfRelativeDimension_respectsIso.2 _
      (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv hstdImpl
  let : Algebra Γ(V.X, W) (V.X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk V.X.presheaf (U := W) ⟨x, hxW⟩
  have : Algebra.IsStandardSmooth k Γ(V.X, W) :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth V.dim
  have : Algebra.FormallySmooth k Γ(V.X, W) := Algebra.Smooth.formallySmooth
  let p := (hW.primeIdealOf ⟨x, hxW⟩).asIdeal
  have : IsLocalization.AtPrime (V.X.presheaf.stalk x) p := hW.isLocalization_stalk ⟨x, hxW⟩
  have : p.IsMaximal := hW.primeIdealOf_isMaximal_of_isClosed ⟨x, hxW⟩ hx
  let : Algebra k (V.X.presheaf.stalk x) :=
    ((algebraMap Γ(V.X, W) (V.X.presheaf.stalk x)).comp (algebraMap k Γ(V.X, W))).toAlgebra
  have : IsScalarTower k Γ(V.X, W) (V.X.presheaf.stalk x) := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.FormallySmooth Γ(V.X, W) (V.X.presheaf.stalk x) :=
    Algebra.FormallySmooth.of_isLocalization p.primeCompl
  have : Algebra.FormallySmooth k (V.X.presheaf.stalk x) :=
    Algebra.FormallySmooth.comp k Γ(V.X, W) _
  have : IsNoetherianRing Γ(V.X, W) := Algebra.FiniteType.isNoetherianRing k _
  have : IsNoetherianRing (V.X.presheaf.stalk x) :=
    IsLocalization.isNoetherianRing p.primeCompl _ inferInstance
  have : Nontrivial Γ(V.X, W) := (algebraMap Γ(V.X, W) (V.X.presheaf.stalk x)).domain_nontrivial
  have hbc : IsBaseChange (V.X.presheaf.stalk x)
      (KaehlerDifferential.map k k Γ(V.X, W) (V.X.presheaf.stalk x)) :=
    IsLocalizedModule.isBaseChange p.primeCompl _ _
  have : Module.Free (V.X.presheaf.stalk x) Ω[V.X.presheaf.stalk x⁄k] :=
    Module.Free.of_equiv hbc.equiv
  have : Module.Finite (V.X.presheaf.stalk x) Ω[V.X.presheaf.stalk x⁄k] :=
    Module.Finite.equiv hbc.equiv
  have hrank : Module.finrank (V.X.presheaf.stalk x) Ω[V.X.presheaf.stalk x⁄k] = V.dim := by
    rw [← hbc.equiv.finrank_eq, Module.finrank_baseChange]
    exact Module.finrank_eq_of_rank_eq
      (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential V.dim)
  have : Module.Finite k (ResidueField (V.X.presheaf.stalk x)) := by
    let := Ideal.Quotient.field p
    have : Module.Finite k (Γ(V.X, W) ⧸ p) := finite_of_finite_type_of_isJacobsonRing k _
    let g : (Γ(V.X, W) ⧸ p) →ₐ[k] ResidueField (V.X.presheaf.stalk x) :=
      Ideal.Quotient.liftₐ p (IsScalarTower.toAlgHom k Γ(V.X, W) _) fun a ha =>
        (residue_eq_zero_iff _).mpr
          ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ p _).mpr ha)
    refine Module.Finite.of_surjective g.toLinearMap fun ζ => ?_
    obtain ⟨a, rfl⟩ := surjectiveGtResidue (O := V.X.presheaf.stalk x) p ζ
    exact ⟨Ideal.Quotient.mk p a, rfl⟩
  have : Algebra.FormallyEtale k (ResidueField (V.X.presheaf.stalk x)) :=
    Algebra.FormallyEtale.of_isSeparable k _
  have : IsScalarTower k (V.X.presheaf.stalk x) V.K := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    rw [V.algebraMap_eq]
    ext r
    change _ = (V.X.presheaf.stalkSpecializes _).hom ((V.X.presheaf.germ W x hxW).hom
      ((V.toBase.appLE ⊤ W e).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom r)))
    simp only [← CommRingCat.comp_apply, Category.assoc, TopCat.Presheaf.germ_stalkSpecializes,
      Scheme.Hom.appLE, TopCat.Presheaf.germ_res]
    rfl
  obtain ⟨y, hy⟩ := idealEqMaximalIdeal_2 (k := k) (O := V.X.presheaf.stalk x)
  refine ⟨fun l => y (Fin.cast hrank.symm l), ?_, fun f hf => ?_⟩
  · rw [← hy]
    congr 1
    exact (finCongr hrank.symm).surjective.range_comp y
  · obtain ⟨a, rfl⟩ := hf
    obtain ⟨c, hc⟩ := kaehlerDifferentialEqAlgebraMap_2 (k := k) (K := V.K) y hy a
    refine ⟨fun l => algebraMap _ V.K (c (Fin.cast hrank.symm l)), fun l => ⟨_, rfl⟩, ?_⟩
    rw [hc]
    exact Fintype.sum_equiv (finCongr hrank) _ _ fun i => rfl
end Arithmetic.IsComplete
end

/- P.M69506 -/
section
noncomputable section
namespace Arithmetic.IsComplete
open AlgebraicGeometry NumberField Module IsLocalRing Arithmetic.V.SchemeSetting Variety
namespace ArithCond_248
/-- 选取满足条件的导子 δ'。 -/ private theorem existsDerivation_8 {A K k : Type} [CommRing A] [Field K] [CommRing k]
    [Algebra k K] (ρ : A →+* K) (hρ : Function.Injective ρ) (δ : Derivation k K K)
    (hδ : ∀ a, ∃ b, ρ b = δ (ρ a)) : ∃ δ' : Derivation ℤ A A, ∀ a, ρ (δ' a) = δ (ρ a) := by
  choose f hf using hδ
  refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_, map_one_eq_zero' := ?_, leibniz' := ?_ },
    hf⟩
  · intro a b
    apply hρ
    simp only [hf, map_add]
  · intro m a
    apply hρ
    simp only [hf, map_zsmul, eq_intCast, Int.cast_id]
  · apply hρ
    simp [hf]
  · intro a b
    apply hρ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, hf, map_mul, smul_eq_mul, map_add,
      Derivation.leibniz]
/-- 给出 ρ (foldrAux_2 δ' L h) 的等价表达式。 -/ private theorem foldrEq_11 {S S' A K ι : Type} [CommRing S] [CommRing S'] [CommRing A]
    [CommRing K] [Algebra S A] [Algebra S' K] (ρ : A →+* K) (δ' : ι → Derivation S A A)
    (δ : ι → Derivation S' K K) (hδ : ∀ i a, ρ (δ' i a) = δ i (ρ a)) (L : List ι) (h : A) :
    ρ (foldrAux_2 δ' L h) = foldrAux_2 δ L (ρ h) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [foldrAux_2, List.foldr_cons] at ih ⊢
    rw [hδ, ih]
/-- 给出 ρ (arithmeticEqMvPoly δ' u) 的等价表达式。 -/ private theorem pderivEq_4 {S S' A K : Type} [CommRing S] [CommRing S'] [CommRing A] [CommRing K]
    [Algebra S A] [Algebra S' K] (ρ : A →+* K) {n : ℕ} (δ' : Fin n → Derivation S A A)
    (δ : Fin n → Derivation S' K K) (hδ : ∀ i a, ρ (δ' i a) = δ i (ρ a)) (u : Fin n → A) :
    ρ (arithmeticEqMvPoly δ' u) = arithmeticEqMvPoly δ fun i => ρ (u i) := by
  unfold arithmeticEqMvPoly
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [hδ]
/-- 反证得 1 ≤ O.valuation f。 -/ private theorem oneLeVal_12 {K : Type} [Field K] {O' O : ValuationSubring K}
    (hle : O' ≤ O) {f : K} (hf : 1 ≤ O'.valuation f) : 1 ≤ O.valuation f := by
  by_contra hlt
  push Not at hlt
  have hf' : f ∈ O'.nonunits :=
    ValuationSubring.nonunits_le_nonunits.2 hle ((ValuationSubring.mem_nonunits_iff _).2 hlt)
  exact not_le.2 ((ValuationSubring.mem_nonunits_iff _).1 hf') hf
/-- 证明 algebraMap k K c ∈ O。 -/ private theorem algebraMapMemSubring_3 {k K : Type} [Field k] [NumberField k] [Field K] [Algebra k K]
    (O : ValuationSubring K) (hO : ∀ q : ℚ, (q : K) ∈ O) (c : k) : algebraMap k K c ∈ O := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨p, hp, hpc⟩ := (Algebra.IsIntegral.isIntegral c : IsIntegral ℚ c)
  let φ : ℚ →+* O := (Rat.castHom K).codRestrict O fun q => hO q
  have hint : IsIntegral O (algebraMap k K c) := by
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    have h1 : (algebraMap O K).comp φ = (algebraMap k K).comp (algebraMap ℚ k) :=
      Subsingleton.elim _ _
    rw [h1, ← Polynomial.hom_eval₂, hpc, map_zero]
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := K)).1 hint
  rw [← hy]
  exact y.2
/-- 证明条件 HasNormalCrossings (e * h)。 -/ private theorem mapMulAssociatedUnitMulLeft {A : Type} [CommRing A] [IsLocalRing A] {e h : A}
    (he : IsUnit e) (hh : HasNormalCrossings h) : HasNormalCrossings (e * h) := by
  obtain ⟨R, _, _, _, _, hfl, hsmImpl, hm, r, z, hz, ha⟩ := hh
  refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, hfl, hsmImpl, hm, r, z, hz,
    ?_⟩
  rw [map_mul, map_mul]
  exact (associated_unit_mul_left _ _ ((he.map _).map _)).trans ha
end ArithCond_248
open ArithCond_248
/-- 证明条件 ArithCond_248。 -/ theorem unfoldIntermediateField_2 : ArithCond_248 := by
  unfold ArithCond_248 NumFieldAffineOpensCond_3
  intro iSupConstZero_2 existsOfLeOne hx'UAux hx'UAux_4 hRankEqDim hx'UAux_3 k _ _ V U s t mid6 D ω κ h O hU ht intermediateFieldAux_134 hκ hD hh hO
  have hValEq_9 : ∀ c : k, algebraMap k V.K c ∈ O := algebraMapMemSubring_3 O hO.1
  have hUO : ∀ f, (∀ x ∈ U.1, RegAt x f) → f ∈ O := by
    intro f hf
    have hf' := (ht f).1 hf
    clear hf
    induction hf' using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact hO.2 j
    | algebraMap r => exact hValEq_9 r
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  obtain ⟨x, hxU, hxcl, O', hMinimalPeriod_15, hdom⟩ := existsOfLeOne k V U O hU hUO
  obtain ⟨I, hli, hcoord⟩ := hx'UAux k V U s t x ht hxU
  obtain ⟨p, hColHspan, hStalk_3⟩ := hx'UAux_4 k V x hxcl
  obtain ⟨hx0, hSuccEq_3, hStalk_5⟩ := hD x hxcl
  set ρ := algebraMap (V.X.presheaf.stalk x) V.K with hMaxSqrtEqMax
  have hρ : Function.Injective ρ := IsFractionRing.injective (V.X.presheaf.stalk x) V.K
  have hfin : Module.finrank V.K Ω[V.K⁄k] = V.dim := Module.finrank_eq_of_rank_eq (hRankEqDim k V)
  have : FiniteDimensional V.K Ω[V.K⁄k] := FiniteDimensional.of_rank_eq_nat (hRankEqDim k V)
  have hspanA : Submodule.span V.K (Set.range fun l => KaehlerDifferential.D k V.K (t (I l))) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hfin])
  let b : Basis (Fin V.dim) V.K Ω[V.K⁄k] := Basis.mk hli hspanA.ge
  have hb : ∀ l, b l = KaehlerDifferential.D k V.K (t (I l)) := fun l => Basis.mk_apply _ _ _
  let d : Fin V.dim → Derivation k V.K V.K :=
    fun l => (b.coord l).compDer (KaehlerDifferential.D k V.K)
  have hd : ∀ l f, d l f = b.repr (KaehlerDifferential.D k V.K f) l := by
    intro l f
    simp [d, Basis.coord_apply]
  have hdt : ∀ i l, d l (t (I i)) = if i = l then 1 else 0 := by
    intro i l
    rw [hd, ← hb, b.repr_self, Finsupp.single_apply]
  have hdc : ∀ (c : Fin V.dim → V.K) f, KaehlerDifferential.D k V.K f =
      ∑ l, c l • KaehlerDifferential.D k V.K (t (I l)) → ∀ l, d l f = c l := by
    intro c f hf l
    rw [hd, hf]
    simp [← hb, Finsupp.single_apply]
  have hreg : ∀ l (a : V.X.presheaf.stalk x), ∃ a', ρ a' = d l (ρ a) := by
    intro l a
    obtain ⟨c, hc, hca⟩ := hcoord (ρ a) ⟨a, rfl⟩
    obtain ⟨a', ha'⟩ := (hc l : ∃ a', ρ a' = c l)
    exact ⟨a', by rw [ha', hdc c _ hca l]⟩
  choose d' hd' using fun l => existsDerivation_8 ρ hρ (d l) (hreg l)
  have hRegAtEqSubsetAdjoin : ∀ j, ∃ a, ρ a = t j := fun j => (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hxU
  choose y hy using fun i => hRegAtEqSubsetAdjoin (I i)
  have distAux_13 : ∀ i l, d' l (y i) = if i = l then 1 else 0 := by
    intro i l
    apply hρ
    rw [hd', hy, hdt]
    split_ifs <;> simp
  have hunit : IsUnit (arithmeticEqMvPoly d' p) := by
    choose e he hed using fun i => hStalk_3 (t (I i)) (hRegAtEqSubsetAdjoin (I i))
    choose e' heAux using fun i l => (he i l : ∃ a, ρ a = e i l)
    have mulLeAdd : ∀ i j, ∑ l, e i l * d j (ρ (p l)) = if i = j then 1 else 0 := by
      intro i j
      rw [← hdt i j]
      simp only [hd]
      rw [hed i]
      simp
    have coreAux_94 : ρ ((Matrix.of e').det * arithmeticEqMvPoly d' p) = 1 := by
      unfold arithmeticEqMvPoly
      rw [← Matrix.det_mul, RingHom.map_det, ← Matrix.det_one (R := V.K) (n := Fin V.dim)]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.of_apply,
        map_mul, hd']
      rw [Matrix.one_apply]
      simp only [← heAux] at mulLeAdd
      exact mulLeAdd i j
    have h1 := hρ (coreAux_94.trans (map_one ρ).symm)
    exact IsUnit.of_mul_eq_one_right _ h1
  obtain ⟨hNeA, ⟨e, he⟩, ⟨e', heAux⟩⟩ := hh x hxU
  obtain ⟨hAevalDistinct_3, hDivNeZeroIff⟩ := div_ne_zero_iff.1 hNeA
  have hIsUnitEqBy_25 : IsUnit e := by
    refine IsUnit.of_mul_eq_one e' (hρ ?_)
    rw [map_mul, he, heAux, mul_inv_cancel₀ hNeA, map_one]
  have relsAux : ρ (e * hx0) = h := by
    rw [map_mul, he, hSuccEq_3, div_mul_cancel₀ _ hDivNeZeroIff]
  obtain ⟨u, hu, hjacImpl, hvalAux⟩ := iSupConstZero_2 (V.X.presheaf.stalk x) V.K ρ O' V.dim d' y p (e * hx0)
    hdom distAux_13 hColHspan hunit (by rw [relsAux]; exact hAevalDistinct_3) (mapMulAssociatedUnitMulLeft hIsUnitEqBy_25 hStalk_5)
  have hPderivEqEq_2 : ρ (arithmeticEqMvPoly d' u) = arithmeticEqMvPoly d fun i => ρ (u i) := pderivEq_4 ρ d' d hd' u
  refine ⟨I, d, fun i => ρ (u i), hdt, ?_, ?_, ?_⟩
  ·
    obtain ⟨_, -, hStalk_4⟩ := hκ x hxU
    have hform : PresheafStalkCond_2 x (κ⁻¹ • ω) :=
      (intermediateFieldAux_134.2 x κ⁻¹).2 (by rw [inv_mul_eq_div, ← inv_div]; exact hStalk_4)
    obtain ⟨T, c, z, hc, hz, hDimEqEq⟩ := hform
    choose c' hc' using fun a => (hc a : ∃ a', ρ a' = c a)
    choose z' hz' using fun a i => (hz a i : ∃ a', ρ a' = z a i)
    have hgen : ∀ a : V.X.presheaf.stalk x, ∃ c : Fin V.dim → V.X.presheaf.stalk x,
        KaehlerDifferential.D k V.K (ρ a) =
          ∑ i, ρ (c i) • KaehlerDifferential.D k V.K (ρ (y i)) := by
      intro a
      obtain ⟨c, hc, hca⟩ := hcoord (ρ a) ⟨a, rfl⟩
      choose c' hc' using fun l => (hc l : ∃ a', ρ a' = c l)
      simp only [← hc'] at hca
      exact ⟨c', by simp only [hy]; exact hca⟩
    obtain ⟨s0, hs0⟩ := hx'UAux_3 k V.K (V.X.presheaf.stalk x) V.dim y hgen T c' z'
    refine ⟨ρ s0, hMinimalPeriod_15 (hdom.1 s0), ?_⟩
    rw [← hMaxSqrtEqMax] at hs0
    simp only [hy] at hs0
    rw [hDimEqEq]
    have hHzEq_3 : ∀ a, z a = fun i => ρ (z' a i) := fun a => funext fun i => (hz' a i).symm
    simp only [← hc', hHzEq_3, dim4, Function.comp_apply]
    exact hs0
  · intro i
    rcases hu i with ⟨l, hl⟩ | ⟨L, hL, hl⟩
    · exact Or.inl ⟨I l, by change ρ (u i) = _; rw [hl, hy]⟩
    · exact Or.inr ⟨L, hL, by change ρ (u i) = _; rw [hl, foldrEq_11 ρ d' d hd', relsAux]⟩
  · apply oneLeVal_12 hMinimalPeriod_15
    rw [hPderivEqEq_2] at hjacImpl hvalAux
    rw [relsAux] at hvalAux
    have hu0 : ∀ i, ρ (u i) ≠ 0 := by
      intro i h0
      apply hjacImpl
      unfold arithmeticEqMvPoly
      exact Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0]
    have hP : ∏ i, O'.valuation (ρ (u i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => by simpa using hu0 i
    rw [map_div₀, map_mul, map_prod]
    calc (1 : O'.ValueGroup) = (∏ i, O'.valuation (ρ (u i))) * (∏ i, O'.valuation (ρ (u i)))⁻¹ :=
          (mul_inv_cancel₀ hP).symm
      _ ≤ _ := by rw [div_eq_mul_inv]; gcongr
end Arithmetic.IsComplete
end
end

/- P.M68838 -/
section
noncomputable section
namespace Arithmetic.IsComplete
open AlgebraicGeometry IsLocalRing Topology
namespace AffineOpensValSubringCond_2
variable {K S : Type} [Field K] [CommRing S] [IsLocalRing S] (O : ValuationSubring K) (ψ : S →+* K)
omit [IsLocalRing S] in
/-- 证明 O.valuation (ψ s) = 1。 -/ private lemma valuationEqOne_186 (hψ : ∀ s, ψ s ∈ O) {s : S} (hs : IsUnit s) :
    O.valuation (ψ s) = 1 := by
  obtain ⟨u, rfl⟩ := hs
  have h1 : ψ u * ψ ↑u⁻¹ = 1 := by rw [← map_mul, u.mul_inv, map_one]
  have hu : IsUnit (⟨ψ u, hψ _⟩ : O) := IsUnit.of_mul_eq_one (⟨ψ ↑u⁻¹, hψ _⟩ : O) (Subtype.ext h1)
  exact (O.valuation_eq_one_iff _).mp hu
/-- 用赋值定义 subringAux_444。 -/ private def subringAux_444 (hψ : ∀ s, ψ s ∈ O) : Subring K :=
  { carrier := {y | ∃ s : S, ∃ c : K, O.valuation c < 1 ∧ y = ψ s + c}
    zero_mem' := ⟨0, 0, by simp, by simp⟩
    one_mem' := ⟨1, 0, by simp, by simp⟩
  , add_mem' := by
      rintro _ _ ⟨s, c, hc, rfl⟩ ⟨s', c', hc', rfl⟩
      refine ⟨s + s', c + c', (O.valuation.map_add c c').trans_lt (max_lt hc hc'), ?_⟩
      rw [map_add]; ring
    neg_mem' := by
      rintro _ ⟨s, c, hc, rfl⟩
      exact ⟨-s, -c, by rwa [Valuation.map_neg], by rw [map_neg]; ring⟩
    mul_mem' := by
      rintro _ _ ⟨s, c, hc, rfl⟩ ⟨s', c', hc', rfl⟩
      refine ⟨s * s', ψ s * c' + c * ψ s' + c * c', ?_, by rw [map_mul]; ring⟩
      have h1 : ∀ t : S, ∀ d : K, O.valuation d < 1 → O.valuation (ψ t * d) < 1 := fun t d hd ↦ by
        rw [map_mul]
        exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr (hψ t))).trans_lt hd
      refine (O.valuation.map_add _ _).trans_lt (max_lt ((O.valuation.map_add _ _).trans_lt
        (max_lt (h1 s c' hc') ?_)) ?_)
      · rw [mul_comm]; exact h1 s' c hc
      · rw [map_mul]
        exact (mul_le_of_le_one_left' hc.le).trans_lt hc' }
omit [IsLocalRing S] in
/-- 证明可逆性。 -/ private lemma isUnitSubring_2 (hψ : ∀ s, ψ s ∈ O) {s : S} (hs : IsUnit s) {c : K}
    (hc : O.valuation c < 1) (hy : ψ s + c ∈ subringAux_444 O ψ hψ) :
    IsUnit (⟨ψ s + c, hy⟩ : subringAux_444 O ψ hψ) := by
  obtain ⟨u, rfl⟩ := hs
  have hu : ψ u * ψ ↑u⁻¹ = 1 := by rw [← map_mul, u.mul_inv, map_one]
  set d := ψ ↑u⁻¹ * c with hd
  have hValPoly : O.valuation d < 1 := by
    rw [hd, map_mul, valuationEqOne_186 O ψ hψ (Units.isUnit _), one_mul]; exact hc
  have hv1 : O.valuation (1 + d) = 1 := O.valuation.map_one_add_of_lt hValPoly
  have hNeA : (1 + d) ≠ 0 := by
    intro h; rw [h, map_zero] at hv1; exact zero_ne_one hv1
  have hmem : ψ ↑u⁻¹ * (1 + d)⁻¹ ∈ subringAux_444 O ψ hψ := by
    refine ⟨↑u⁻¹, -(ψ ↑u⁻¹ * d * (1 + d)⁻¹), ?_, ?_⟩
    · rw [Valuation.map_neg, map_mul, map_mul, map_inv₀, hv1, inv_one, mul_one,
        valuationEqOne_186 O ψ hψ (Units.isUnit _), one_mul]
      exact hValPoly
    · field_simp
      ring
  refine IsUnit.of_mul_eq_one ⟨_, hmem⟩ (Subtype.ext ?_)
  change (ψ u + c) * (ψ ↑u⁻¹ * (1 + d)⁻¹) = 1
  have : ψ u + c = ψ u * (1 + d) := by rw [hd, mul_add, ← mul_assoc, hu]; ring
  rw [this, mul_mul_mul_comm, hu, one_mul, mul_inv_cancel₀ hNeA]
/-- 证明条件 IsLocalRing (subringAux_444 O ψ hψ)。 -/ private lemma isLocalRingSubring_2 (hψ : ∀ s, ψ s ∈ O) : IsLocalRing (subringAux_444 O ψ hψ) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun ⟨y, hy⟩ ↦ ?_
  obtain ⟨s, c, hc, rfl⟩ := hy
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self s with hs | hs
  · exact Or.inl (isUnitSubring_2 O ψ hψ hs hc _)
  · right
    have hc' : O.valuation (-c) < 1 := by rwa [Valuation.map_neg]
    have hmem : ψ (1 - s) + -c ∈ subringAux_444 O ψ hψ := ⟨1 - s, -c, hc', rfl⟩
    convert isUnitSubring_2 O ψ hψ hs hc' hmem using 1
    apply Subtype.ext
    change 1 - (ψ s + c) = ψ (1 - s) + -c
    rw [map_sub, map_one]; ring
/-- 选取 O' 使 Dominates O' ψ。 -/ private theorem existsDominates (hψ : ∀ s, ψ s ∈ O) : ∃ O' ≤ O, Dominates O' ψ := by
  have := isLocalRingSubring_2 O ψ hψ
  obtain ⟨B, hle, hloc⟩ := (LocalSubring.mk (subringAux_444 O ψ hψ)).exists_le_valuationSubring
  have hR : ∀ y ∈ subringAux_444 O ψ hψ, y ∈ O := by
    rintro _ ⟨s, c, hc, rfl⟩
    exact O.add_mem _ _ (hψ s) ((O.valuation_le_one_iff c).mp hc.le)
  have hunit : ∀ y (hy : y ∈ subringAux_444 O ψ hψ), y ∈ B.toLocalSubring.toSubring →
      IsUnit (⟨y, hle hy⟩ : B.toLocalSubring.toSubring) → ∃ r ∈ subringAux_444 O ψ hψ, y * r = 1 := by
    intro y hy _ hu
    have hu' : IsUnit (⟨y, hy⟩ : subringAux_444 O ψ hψ) :=
      (hloc.map_nonunit (a := ⟨y, hy⟩) hu)
    obtain ⟨r, hr⟩ := isUnit_iff_exists_inv.mp hu'
    exact ⟨r.1, r.2, congrArg Subtype.val hr⟩
  refine ⟨B, ?_, fun a ↦ hle ⟨a, 0, by simp, by simp⟩, fun a ha ↦ ?_⟩
  · intro x hx
    by_contra hxO
    have hinv := (O.mem_or_inv_mem x).resolve_left hxO
    have hx0 : x ≠ 0 := by rintro rfl; exact hxO O.zero_mem
    have hlt : O.valuation x⁻¹ < 1 := by
      refine lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr hinv) fun h ↦ hxO ?_
      rw [map_inv₀, inv_eq_one] at h
      exact (O.valuation_le_one_iff x).mp h.le
    have hy : x⁻¹ ∈ subringAux_444 O ψ hψ := ⟨0, x⁻¹, hlt, by simp⟩
    have hubAux : IsUnit (⟨x⁻¹, hle hy⟩ : B.toLocalSubring.toSubring) :=
      IsUnit.of_mul_eq_one ⟨x, hx⟩ (Subtype.ext (inv_mul_cancel₀ hx0))
    obtain ⟨r, hr, hxr⟩ := hunit _ hy (hle hy) hubAux
    have : r = x := by rw [← one_mul r, ← mul_inv_cancel₀ hx0, mul_assoc, hxr, mul_one]
    exact hxO (this ▸ hR r hr)
  · have hy : ψ a ∈ subringAux_444 O ψ hψ := ⟨a, 0, by simp, by simp⟩
    have hB : ψ a ∈ B := hle hy
    have := (B.valuation_lt_one_iff ⟨ψ a, hB⟩).mp
    refine this fun hu ↦ ?_
    obtain ⟨_, ⟨s, c, hc, rfl⟩, hr⟩ := hunit _ hy (hle hy) hu
    have h1 : IsUnit (1 - a * s) :=
      IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (Ideal.mul_mem_right _ _ ha)
    have h2 := valuationEqOne_186 O ψ hψ h1
    have h3 : ψ (1 - a * s) = ψ a * c := by
      rw [map_sub, map_one, map_mul, ← hr]; ring
    rw [h3, map_mul] at h2
    have : O.valuation (ψ a) * O.valuation c < 1 :=
      (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr (hψ a))).trans_lt hc
    exact this.ne h2
end AffineOpensValSubringCond_2
open AffineOpensValSubringCond_2 in
/-- 证明条件 AffineOpensValSubringCond_2。 -/ theorem isAffineOpenGermToFunctionField : AffineOpensValSubringCond_2 := by
  intro k _ V U O ⟨x₀, hx₀⟩ hO
  have hU : IsAffineOpen U.1 := U.2
  have : Nonempty U.1 := ⟨⟨x₀, hx₀⟩⟩
  set g := (V.X.germToFunctionField U.1).hom with finitePlaceLog_9
  have hg : ∀ a, g a ∈ O := fun a ↦ hO _ fun x hx ↦
    ⟨V.X.presheaf.germ U.1 x hx a, Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hx a⟩
  let P : PrimeSpectrum Γ(V.X, U.1) :=
    ⟨Ideal.comap (g.codRestrict O hg) (maximalIdeal O), Ideal.comap_isPrime _ _⟩
  have : JacobsonSpace V.X := LocallyOfFiniteType.jacobsonSpace V.toBase
  have hPU : hU.fromSpec P ∈ U.1 := by
    rw [← SetLike.mem_coe, ← hU.range_fromSpec]; exact ⟨P, rfl⟩
  have hlc : IsLocallyClosed (closure ({hU.fromSpec P} : Set V.X) ∩ (U.1 : Set V.X)) := by
    rw [Set.inter_comm]
    exact ⟨U.1, closure _, U.1.isOpen, isClosed_closure, rfl⟩
  obtain ⟨x, ⟨hclAux, hxU⟩, hx⟩ := nonempty_inter_closedPoints
    (Z := closure ({hU.fromSpec P} : Set V.X) ∩ (U.1 : Set V.X))
    ⟨hU.fromSpec P, subset_closure (Set.mem_singleton _), hPU⟩ hlc
  have hxUImpl := hxU
  rw [← hU.range_fromSpec] at hxUImpl
  obtain ⟨Q, rfl⟩ := hxUImpl
  have hPQ : P.asIdeal ≤ Q.asIdeal := (PrimeSpectrum.le_iff_specializes P Q).mpr
    (hU.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp
      (specializes_iff_mem_closure.mpr hclAux))
  refine ⟨hU.fromSpec Q, hxU, hx, existsDominates O _ fun z ↦ ?_⟩
  have := Q.isPrime
  let _ : Algebra Γ(V.X, U.1) (V.X.presheaf.stalk (hU.fromSpec Q)) :=
    TopCat.Presheaf.algebra_section_stalk V.X.presheaf ⟨hU.fromSpec Q, hxU⟩
  have : IsLocalization.AtPrime (V.X.presheaf.stalk (hU.fromSpec Q)) Q.asIdeal :=
    hU.isLocalization_stalk' Q hxU
  have hcomp : ∀ f : Γ(V.X, U.1), algebraMap (V.X.presheaf.stalk (hU.fromSpec Q)) V.K
      (algebraMap Γ(V.X, U.1) (V.X.presheaf.stalk (hU.fromSpec Q)) f) = g f :=
    fun f ↦ Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hxU f
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective Q.asIdeal.primeCompl z
  have hs : s.1 ∉ P.asIdeal := fun h ↦ s.2 (hPQ h)
  have hu : IsUnit (⟨g s, hg s⟩ : O) := by
    by_contra h
    exact hs (Ideal.mem_comap.mpr ((IsLocalRing.mem_maximalIdeal _).mpr h))
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hu
  have hw' : g s * w.1 = 1 := congrArg Subtype.val hw
  have key := congrArg (algebraMap (V.X.presheaf.stalk (hU.fromSpec Q)) V.K)
    (IsLocalization.mk'_spec (V.X.presheaf.stalk (hU.fromSpec Q)) a s)
  rw [map_mul, hcomp, hcomp] at key
  have hvalAux : algebraMap (V.X.presheaf.stalk (hU.fromSpec Q)) V.K
      (IsLocalization.mk' (V.X.presheaf.stalk (hU.fromSpec Q)) a s) = g a * w := by
    rw [← key, mul_assoc, hw', mul_one]
  rw [hvalAux]
  exact O.mul_mem _ _ (hg a) w.2
end Arithmetic.IsComplete
end
end

/- P.M73950 -/
section
namespace Arithmetic.IsComplete
open AlgebraicGeometry CategoryTheory Arithmetic.V.SchemeSetting
namespace ValSubringAlgebraMapCond_7
/-- 选取满足所列约束的 x。 -/ private theorem evalEqMvP (k : Type) [Field k] (Z : Scheme.{0})
    (g : Z ⟶ Spec (CommRingCat.of k)) [IsIntegral Z] [IsProper g]
    (O : ValuationSubring Z.functionField)
    (hO : ∀ a : k, ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ g.appTop ≫
      Z.presheaf.germ ⊤ (genericPoint Z) trivial).hom a ∈ O) :
    ∃ x : Z, ∀ (U : Z.Opens) (_ : x ∈ U), haveI : Nonempty U := ⟨⟨x, ‹_›⟩⟩
      ∀ b : Γ(Z, U), Z.germToFunctionField U b ∈ O := by
  let ι : k →+* O := (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ g.appTop ≫
      Z.presheaf.germ ⊤ (genericPoint Z) trivial).hom).codRestrict O.toSubring hO
  let i₂ : Spec (CommRingCat.of O) ⟶ Spec (CommRingCat.of k) := Spec.map (CommRingCat.ofHom ι)
  let i₁ : Spec (CommRingCat.of Z.functionField) ⟶ Z := Z.fromSpecStalk (genericPoint Z)
  have hsq : CommSq i₁ (Spec.map (CommRingCat.ofHom (algebraMap O Z.functionField))) g i₂ := by
    constructor
    apply ext_of_isAffine
    rw [← cancel_epi (Scheme.ΓSpecIso (CommRingCat.of k)).inv]
    simp only [i₁, i₂, Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop, ← Spec.map_comp]
    rw [← Scheme.ΓSpecIso_inv_naturality]
    simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  have hex : ValuativeCriterion.Existence g := by
    have h : UniversallyClosed g := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1
  let S : ValuativeCommSq g := ⟨O, Z.functionField, i₁, i₂, hsq⟩
  let lift := (hex S).exists_lift.some
  let l : Spec (CommRingCat.of O) ⟶ Z := lift.l
  have hl : Spec.map (CommRingCat.ofHom (algebraMap O Z.functionField)) ≫ l = i₁ := lift.fac_left
  refine ⟨l.base (IsLocalRing.closedPoint O), fun U hU => ?_⟩
  have htop : (⊤ : (Spec (CommRingCat.of O)).Opens) ≤ l ⁻¹ᵁ U := fun p _ =>
    ((IsLocalRing.specializes_closedPoint p).map l.base.hom.continuous).mem_open U.isOpen hU
  have hη : genericPoint Z ∈ U :=
    ((genericPoint_spec Z).mem_open_set_iff U.isOpen).mpr ⟨_, Set.mem_univ _, hU⟩
  have key : l.appLE U ⊤ htop ≫ (Spec.map (CommRingCat.ofHom (algebraMap O Z.functionField))).appTop
      = Z.presheaf.germ U (genericPoint Z) hη ≫
        (Scheme.ΓSpecIso (CommRingCat.of Z.functionField)).inv := by
    have hm : ∀ (m : Spec (CommRingCat.of Z.functionField) ⟶ Z) (hm : m = i₁) (e),
        m.appLE U ⊤ e = i₁.appLE U ⊤ (hm ▸ e) := by
      rintro m rfl e
      rfl
    have hle : (⊤ : (Spec (CommRingCat.of Z.functionField)).Opens) ≤
        Spec.map (CommRingCat.ofHom (algebraMap O Z.functionField)) ⁻¹ᵁ ⊤ := fun _ _ => trivial
    have hA : (Spec.map (CommRingCat.ofHom (algebraMap O Z.functionField))).appLE ⊤ ⊤ hle =
        (Spec.map (CommRingCat.ofHom (algebraMap O Z.functionField))).appTop := by
      change (Spec.map _).app ⊤ ≫ (Spec _).presheaf.map (𝟙 _) = _
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
    rw [← hA, Scheme.Hom.appLE_comp_appLE, hm _ hl]
    simp only [i₁, Scheme.Hom.appLE, Scheme.fromSpecStalk_app hη, Category.assoc]
    change _ ≫ _ ≫ (Spec _).presheaf.map (𝟙 _) = _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  have key₂ : l.appLE U ⊤ htop ≫ (Scheme.ΓSpecIso (CommRingCat.of O)).hom ≫
      CommRingCat.ofHom (algebraMap O Z.functionField) = Z.presheaf.germ U (genericPoint Z) hη := by
    have := key =≫ (Scheme.ΓSpecIso (CommRingCat.of Z.functionField)).hom
    simpa only [Category.assoc, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id,
      Category.comp_id] using this
  intro b
  have := congrArg (fun f => f.hom b) key₂
  simp only [CommRingCat.comp_apply, CommRingCat.hom_ofHom] at this
  rw [← this]
  exact SetLike.coe_mem _
end ValSubringAlgebraMapCond_7
open ValSubringAlgebraMapCond_7 in
/-- 证明条件 ValSubringAlgebraMapCond_7。 -/ theorem hOScheme : ValSubringAlgebraMapCond_7 := by
  intro k _ V O hO
  have hO' : ∀ a : k, ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ V.toBase.appTop ≫
      V.X.presheaf.germ ⊤ (genericPoint V.X) trivial).hom a ∈ O := fun a => by
    have := hO a
    rwa [V.algebraMap_eq] at this
  obtain ⟨x, hx⟩ := evalEqMvP k V.X V.toBase O hO'
  refine ⟨x, fun f ⟨a, ha⟩ => ?_⟩
  obtain ⟨U, hU, s, rfl⟩ := V.X.presheaf.exists_germ_eq a
  have : Nonempty U := ⟨⟨x, hU⟩⟩
  rw [← ha, Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hU s]
  exact hx U hU s
end Arithmetic.IsComplete
end

/- P.M87852 -/
section
noncomputable section
namespace Arithmetic.IsComplete
open AlgebraicGeometry Module IsLocalRing Arithmetic.V.SchemeSetting Variety
namespace ArithCond_233
/-- 证明 algebraMap k K c ∈ O。 -/ private theorem algebraMapMemSubring_3 {k K : Type} [Field k] [NumberField k] [Field K] [Algebra k K]
    (O : ValuationSubring K) (hO : ∀ q : ℚ, (q : K) ∈ O) (c : k) : algebraMap k K c ∈ O := by
  have hc : IsAlgebraic ℤ c :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ k).mpr (Algebra.IsIntegral.isIntegral c).isAlgebraic
  obtain ⟨y, hy, hyc⟩ := hc.exists_integral_multiple
  have hvAux : O.valuation.Integers O :=
    { hom_inj := Subtype.coe_injective
      map_le_one := O.valuation_le_one
      exists_of_le_one := fun {x} h => ⟨⟨x, (O.valuation_le_one_iff x).mp h⟩, rfl⟩ }
  have h1 : IsIntegral O (algebraMap k K (y • c)) :=
    (hyc.map (IsScalarTower.toAlgHom ℤ k K)).tower_top
  have h2 : algebraMap k K (y • c) ∈ O :=
    (O.valuation_le_one_iff _).mp (hvAux.isIntegral_iff_v_le_one.mp h1)
  have h3 : (((y : ℚ)⁻¹ : ℚ) : K) ∈ O := hO _
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hy' : (y : K) ≠ 0 := Int.cast_ne_zero.mpr hy
  have : algebraMap k K c = (((y : ℚ)⁻¹ : ℚ) : K) * algebraMap k K (y • c) := by
    rw [zsmul_eq_mul, map_mul, map_intCast, ← mul_assoc]
    push_cast
    rw [inv_mul_cancel₀ hy', one_mul]
  rw [this]
  exact mul_mem h3 h2
/-- 归纳得 f ∈ O。 -/ private theorem algebraMapMemO_2 {k K : Type} [Field k] [Field K] [Algebra k K] (O : ValuationSubring K)
    {s : ℕ} (t : Fin s → K) (hk : ∀ c : k, algebraMap k K c ∈ O) (ht : ∀ j, t j ∈ O) {f : K}
    (hf : f ∈ Algebra.adjoin k (Set.range t)) : f ∈ O := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact ht j
  | algebraMap c => exact hk c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy
end ArithCond_233
open ArithCond_233 in
/-- 证明条件 ArithCond_233。 -/ theorem regAt_5 : ArithCond_233 := by
  intro existsOfLeOne hx'UAux hx'UAux_3 k _ _ V U s t K ω κ O hU ht hK hκ hO
  obtain ⟨x, hxU, -, O', hDomRestrict, hdom⟩ := existsOfLeOne k V U O hU fun f hf =>
    algebraMapMemO_2 O t (algebraMapMemSubring_3 O hO.1) hO.2 ((ht f).mp hf)
  obtain ⟨I, -, hI⟩ := hx'UAux k V U s t x ht hxU
  have hRegAtEqSubsetAdjoin : ∀ j, RegAt x (t j) := fun j =>
    (ht (t j)).mpr (Algebra.subset_adjoin ⟨j, rfl⟩) x hxU
  choose y hy using fun l => hRegAtEqSubsetAdjoin (I l)
  have hform : PresheafStalkCond_2 x (κ⁻¹ • ω) := by
    rw [hK.2]
    have h := (hκ x hxU).2.2
    rwa [inv_div, div_eq_mul_inv, mul_comm] at h
  obtain ⟨T, c, z, hc, hz, hω⟩ := hform
  choose c' hc' using hc
  choose z' hz' using hz
  obtain ⟨σ, hσ⟩ := hx'UAux_3 k V.K (V.X.presheaf.stalk x) V.dim y (fun a => by
      obtain ⟨e, he, hD⟩ := hI (algebraMap _ V.K a) ⟨a, rfl⟩
      choose e' heAux using he
      exact ⟨e', by simp only [heAux, hy, hD]⟩) T c' z'
  refine ⟨I, algebraMap _ V.K σ, hDomRestrict (hdom.1 σ), ?_⟩
  rw [hω]
  simpa only [dim4, hc', hz', hy, Function.comp_def] using hσ
end Arithmetic.IsComplete
end
end

/- P.M59092 -/
section
noncomputable section
namespace Arithmetic.IsComplete
open AlgebraicGeometry CategoryTheory Arithmetic.V.SchemeSetting Variety
namespace AffineOpensCond
/-- 用ΓSpecIso 定义 constants。 -/ private def constants {k : Type} [Field k] (V : Variety k) (U : V.X.affineOpens) :
    k →+* Γ(V.X, U.1) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ V.toBase.appLE ⊤ U.1 le_top).hom
/-- 证明条件 (constants V U).FiniteType。 -/ private theorem constantsFiniteType {k : Type} [Field k] (V : Variety k) (U : V.X.affineOpens) :
    (constants V U).FiniteType := by
  have h : (V.toBase.appLE ⊤ U.1 le_top).hom.FiniteType :=
    HasRingHomProperty.appLE @LocallyOfFiniteType V.toBase inferInstance
      ⟨⊤, isAffineOpen_top _⟩ U le_top
  exact h.comp (RingHom.FiniteType.of_surjective _
    (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.symm.surjective)
/-- 化简左端为 algebraMap k V.K。 -/ private theorem germToFunctionFieldEqAlgebraMap {k : Type} [Field k] (V : Variety k)
    (U : V.X.affineOpens) [Nonempty U.1] :
    (V.X.germToFunctionField U.1).hom.comp (constants V U) = algebraMap k V.K := by
  rw [V.algebraMap_eq, constants, ← CommRingCat.hom_comp]
  congr 1
  simp only [Scheme.Hom.appLE, Category.assoc, Scheme.germToFunctionField,
    TopCat.Presheaf.germ_res]
  rfl
end AffineOpensCond
open AffineOpensCond in
/-- 证明条件 AffineOpensCond。 -/ theorem constantsToAlgebra : AffineOpensCond := by
  intro k _ V U ⟨x, hx⟩
  have : Nonempty U.1 := ⟨⟨x, hx⟩⟩
  let _ : Algebra k Γ(V.X, U.1) := (constants V U).toAlgebra
  have hft : Algebra.FiniteType k Γ(V.X, U.1) := constantsFiniteType V U
  obtain ⟨s, F, hF⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 hft
  let φ : Γ(V.X, U.1) →ₐ[k] V.K :=
    { (V.X.germToFunctionField U.1).hom with
      commutes' := fun c => congrArg (· c) (germToFunctionFieldEqAlgebraMap V U) }
  refine ⟨s, fun i => φ (F (MvPolynomial.X i)), fun f => ?_⟩
  rw [← rangeIffRegAt U.2, Algebra.adjoin_range_eq_range_aeval]
  have hFa : F = MvPolynomial.aeval fun i => F (MvPolynomial.X i) :=
    MvPolynomial.algHom_ext fun i => by simp
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨p, rfl⟩ := hF a
    refine ⟨p, ?_⟩
    change MvPolynomial.aeval (fun i => φ (F (MvPolynomial.X i))) p = φ (F p)
    rw [← MvPolynomial.comp_aeval_apply, ← hFa]
  · rintro ⟨p, rfl⟩
    refine ⟨F p, ?_⟩
    change φ (F p) = MvPolynomial.aeval (fun i => φ (F (MvPolynomial.X i))) p
    rw [← MvPolynomial.comp_aeval_apply, ← hFa]
end Arithmetic.IsComplete
end
end

/- P.M14478 -/
section
namespace Arithmetic.IsComplete
open AlgebraicGeometry CategoryTheory Module
namespace RankDimCond
/-- 证明 Module.rank K Ω[K⁄k] = n。 -/ private theorem rankEqN_2 {k A K : Type} [Field k] [CommRing A]
    [IsDomain A] [Field K] [Algebra k A] [Algebra A K] [Algebra k K] [IsScalarTower k A K]
    [IsFractionRing A K] (n : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension n k A] :
    Module.rank K Ω[K⁄k] = n := by
  have hbc : IsBaseChange K (KaehlerDifferential.map k k A K) :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors A) K _).mp inferInstance
  have := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n (R := k) (S := A)
  let b := Module.Free.chooseBasis A Ω[A⁄k]
  rw [← (hbc.basis b).mk_eq_rank'', b.mk_eq_rank'',
    Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential n]
end RankDimCond
open RankDimCond in
/-- 证明条件 RankDimCond。 -/ theorem smoothExistsIsStandardSmoothOf : RankDimCond := by
  intro k _ V
  obtain ⟨U, -, W, hW, hx, e, hf⟩ :=
    V.smooth.exists_isStandardSmoothOfRelativeDimension (genericPoint V.X)
  obtain rfl : U = ⊤ := by
    ext y
    simp only [TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
    rw [Subsingleton.elim y (V.toBase (genericPoint V.X))]
    exact e hx
  have : Nonempty W := ⟨⟨_, hx⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen V.X W hW
  let : Algebra k Γ(V.X, W) :=
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ V.toBase.appLE ⊤ W e).hom.toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension V.dim k Γ(V.X, W) :=
    RingHom.isStandardSmoothOfRelativeDimension_respectsIso.right _
      (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv hf
  have : IsScalarTower k Γ(V.X, W) V.K := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    rw [V.algebraMap_eq]
    change _ = ((_ ≫ V.toBase.appLE ⊤ W e) ≫ V.X.germToFunctionField W).hom
    congr 1
    rw [Scheme.Hom.appLE, Category.assoc, Category.assoc, TopCat.Presheaf.germ_res]
    rfl
  exact rankEqN_2 (A := Γ(V.X, W)) V.dim
end Arithmetic.IsComplete
end

/- P.M88600 -/
section
namespace Arithmetic.IsComplete
open AlgebraicGeometry CategoryTheory Arithmetic.V.SchemeSetting
namespace IsDomainIsFractionRingCond
/-- 证明可逆性。 -/ private theorem isUnitPresheaf_2 {X : Scheme.{0}} {U : X.Opens}
    (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(X, U)) {s : Γ(X, U)} (hs : s ∉ p.asIdeal) :
    IsUnit (X.presheaf.germ U (hU.fromSpec p) (fromSpecMemU hU p) s) := by
  have hx : hU.fromSpec p ∈ U := fromSpecMemU hU p
  let _ : Algebra Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec p, hx⟩
  have : IsLocalization p.asIdeal.primeCompl (X.presheaf.stalk (hU.fromSpec p)) :=
    hU.isLocalization_stalk' p hx
  exact IsLocalization.map_units (X.presheaf.stalk (hU.fromSpec p))
    (⟨s, hs⟩ : p.asIdeal.primeCompl)
end IsDomainIsFractionRingCond
open IsDomainIsFractionRingCond in
/-- 证明条件 IsDomainIsFractionRingCond。 -/ theorem rangeFromSpec : IsDomainIsFractionRingCond := by
  intro k _ V U x f hx hf
  have hU := U.2
  have : Nonempty U.1 := ⟨⟨x, hx⟩⟩
  obtain ⟨p, rfl⟩ : x ∈ Set.range hU.fromSpec := by rw [hU.range_fromSpec]; exact hx
  obtain ⟨s, hs, a, ha⟩ := (regAtIffAsIdeal hU p f).1 hf
  have hreg : ∀ c : Γ(V.X, U.1), ∀ y ∈ U.1, RegAt y (V.X.germToFunctionField U.1 c) :=
    fun c ↦ (rangeIffRegAt hU _).1 ⟨c, rfl⟩
  refine ⟨V.X.germToFunctionField U.1 a, V.X.germToFunctionField U.1 s,
    fun y hy ↦ ⟨hreg a y hy, hreg s y hy⟩, ?_, ha.symm⟩
  rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) (fromSpecMemU hU p) s,
    Variety.algebraMapIffIsUnit]
  exact isUnitPresheaf_2 hU p hs
end Arithmetic.IsComplete
end

/- P.M10608 -/
section
namespace Arithmetic.submoduleMatrix.IntegerPointTransfer
namespace TsumEqFinsumMemDivisorsTheory
/-- 证明集合的有限性。 -/ theorem primesDistinct {r : ℚ} (hr : r ≠ 0) :
    {q : Nat.Primes | padicValRat q r ≠ 0}.Finite := by
  have hNeA : r.num.natAbs * r.den ≠ 0 := mul_ne_zero (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hr)) r.den_nz
  have hfin : {n : ℕ | n ∣ r.num.natAbs * r.den}.Finite :=
    (Nat.divisors (r.num.natAbs * r.den)).finite_toSet.subset fun n hn => Nat.mem_divisors.2 ⟨hn, hNeA⟩
  refine (hfin.preimage Subtype.val_injective.injOn).subset fun q hq => ?_
  by_contra h
  apply hq
  simp only [Set.mem_preimage, Set.mem_setOf_eq] at h
  have h1 : ¬ ((q : ℕ) : ℤ) ∣ r.num := fun hd => h (dvd_mul_of_dvd_left (Int.natCast_dvd.1 hd) _)
  have h2 : ¬ (q : ℕ) ∣ r.den := fun hd => h (dvd_mul_of_dvd_right hd _)
  rw [padicValRat, padicValInt.eq_zero_of_not_dvd h1, padicValNat.eq_zero_of_not_dvd h2]
  simp
/-- 证明条件 HasSum。 -/ theorem hasSumGtPadicValRat {r : ℚ} (hr : r ≠ 0) :
    HasSum (fun q : Nat.Primes => (padicValRat q r : ℝ) * Real.log (q : ℕ)) (Real.log |(r : ℝ)|) := by
  have h := (APF.hasInt r.num).sub (APF.hasInt (r.den : ℤ))
  have hnum : (r.num : ℝ) ≠ 0 := Int.cast_ne_zero.2 (Rat.num_ne_zero.2 hr)
  have hden : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r.den_nz
  have diffExp : Real.log |(r : ℝ)| = Real.log |(r.num : ℝ)| - Real.log |((r.den : ℤ) : ℝ)| := by
    rw [Rat.cast_def, abs_div, Real.log_div (abs_ne_zero.2 hnum) (abs_ne_zero.2 hden)]
    push_cast
    rfl
  rw [diffExp]
  refine h.congr_fun fun q => ?_
  rw [padicValRat, padicValInt.of_nat, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  ring
end TsumEqFinsumMemDivisorsTheory
open TsumEqFinsumMemDivisorsTheory in
/-- 证明条件 ClsPrimesCond_3。 -/ theorem clsSupport : ClsPrimesCond_3 := by
  intro φ _ cls x y hx hy
  have hg : (Function.support fun q : Nat.Primes => (padicValRat q (x (cls q)) : ℝ) * Real.log (q : ℕ)).Finite := by
    refine (Set.finite_iUnion fun f => primesDistinct (hx f)).subset fun q hq => ?_
    refine Set.mem_iUnion.2 ⟨cls q, show padicValRat q (x (cls q)) ≠ 0 from fun h => hq ?_⟩
    simp [h]
  have hh : (Function.support fun q : Nat.Primes => (padicValRat q y : ℝ) * Real.log (q : ℕ)).Finite :=
    (primesDistinct hy).subset fun q hq h => hq (by simp [h])
  have hsplit : ∀ q : Nat.Primes, (padicValRat q (x (cls q) * y) : ℝ) * Real.log (q : ℕ) =
      (padicValRat q (x (cls q)) : ℝ) * Real.log (q : ℕ) + (padicValRat q y : ℝ) * Real.log (q : ℕ) := by
    intro q
    haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
    rw [padicValRat.mul (hx _) hy]
    push_cast
    ring
  have hy' := (hasSumGtPadicValRat hy).tsum_eq
  rw [tsum_eq_finsum hh] at hy'
  rw [finsum_congr hsplit, finsum_add_distrib hg hh, hy']
end Arithmetic.submoduleMatrix.IntegerPointTransfer
end

end
