import Conjectures.Goldbach.AlreadSlopeTwo.IntegralShears
import Conjectures.Goldbach.AlreadSlopeTwo.VanishingOrders6
import Conjectures.Goldbach.AlreadSlopeTwo.TeichmullerMatrices
import Conjectures.Goldbach.AlreadSlopeTwo.WittVectorReduction2
import Conjectures.Goldbach.AlreadSlopeTwo.WittVectorReduction3

/-
原证明由 Levent Alpöge、匿名合作者及 Claude 完成。Andrew V. Sutherland 整理可读版。
原始证明 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本移植版重新组织第二项目的依赖，适配 4.36.0 并增补中文说明。
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
许可全文 https://www.apache.org/licenses/LICENSE-2.0
署名声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
原件与可读版按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache 2.0 授权。
-/

/-! 在一般位置的维特点上比较格运算前后的秩，控制提升产生的核。 借助阿廷–哈塞指数的整性，在截断维特向量上处理加法与乘法的转换。 在维特坐标的幺幂变换下比较纤维内的距离、内积与相对指数。 -/

section -- P.M69035
open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo APF.PPM.WCP Arithmetic.AllDegreesForm
open APF.ResGeo (PFC ResGG)
/-- 记录与DepCardCond_3有关的约束。 -/ def ConstantFamilyComparisonConstant : Prop := DepConstantFamilyCond → DepCardCond_3 E.ConstantFamily.comparisonConstantDiagonal
/-- 要求满足 DepConstantFamilyCond。 -/ def ArithAllDegreesFormCond_82 : Prop := PrimeNeZeroCond_58 → DepConstantFamilyCond_2 → DepConstantFamilyCond
/-- 规定赋值所需满足的全称条件。 -/ def DepPrimeCond : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResGG p) (n : ℕ) (ζ : BotCases W n) (ξ : SubmodZModCarrier W n) (κ : ℝ) (l : ℝ≥0) (E : G.mat2 dep → MSS → ZMod (p ^ n)),
  ModuleRealization ζ ξ κ l → LocU (fun ω α => E α ω) → ∀ (σ : ℝ) (s : UFRep),
    (G.UFRep.M dep s (V := ι → WittVectorSubfieldCarrier p)).eval (subAux_29 ξ E (valuationDistinct_6 dep p) σ) =
      (G.UFRep.M dep s (V := ι → ZMod (p ^ n))).eval (G.prodGt2 ζ E σ) ∧
    (G.UFRep.psIdl dep s (V := ι → WittVectorSubfieldCarrier p)).eval (subAux_29 ξ E (valuationDistinct_6 dep p) σ) =
      (G.UFRep.psIdl dep s (V := ι → ZMod (p ^ n))).eval (G.prodGt2 ζ E σ) ∧ relDep_2 ξ E (valuationDistinct_6 dep p) σ s = G.relDep s ζ E σ ∧
    ∀ (ω : ι → ℝ≥0) (γ : ℝ), (G.UFRep.S dep s (V := ι → WittVectorSubfieldCarrier p) (.c ω γ)).eval (subAux_29 ξ E (valuationDistinct_6 dep p) σ) =
      (G.UFRep.S dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (G.prodGt2 ζ E σ)
/-- 规定赋值所需满足的全称条件。 -/ def DepPrimeCond_3 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResGG p) (n : ℕ) (ζ : BotCases W n) (ξ : SubmodZModCarrier W n) (κ : ℝ) (l : ℝ≥0) (E : G.mat2 dep → MSS → ZMod (p ^ n))
  (d : CardSubMemH ζ κ (fIff dep) E) (P : BindD) (s : UFRep) (σ : ℝ), ModuleRealization ζ ξ κ l → Nonempty (G.InrD dep) →
  P.A = s.A * σ → P.N = s.N * σ → P.Δ = s.ε * P.N → ∀ (z : ι → WittVectorSubfieldCarrier p) (T : Finset ι) (θ : ℝ),
    (G.UFRep.S dep s (.t z T θ)).eval (subAux_29 ξ E (valuationDistinct_6 dep p) σ) =
      d.midMem.M P ⊓ subAux_105 ξ E z T ((evalEqZero3 dep T).card * P.A - θ * P.N) ⊔ d.midMem.psIdl P
/-- 要求存在满足矩阵条件的 h。 -/ def DepPrimeCond_7 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime]
  (Ω : FMS.{0} (PFC p)) (κ : ℝ) (X : MatZeroLocus p Ω (fIff dep) κ) (P : BindD) (D : ℕ) (m : distLeAdd X P D), PrimeDepCond_14 →
  P.SrLam (fIff dep) κ → P.R + P.Δ + 3 ≤ p → ∃ (h : WittDualLift p (dep := dep) m.a.T D P.N) (χ : (ι → WittVectorSubfieldCarrier p) → psIdl (PFC p) dep),
    (∀ y, MvPolyConstantCoeffCond h.π (χ y) y) ∧ ∀ x y, LiesOver D x y → MatrixValueZModIntCastData D m.a.T h.ϱ (χ y) x
/-- 要求存在满足维特向量条件的 d。 -/ def DepPrimeCond_4 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResGG p) (n : ℕ) (ζ : BotCases W n) (ξ : SubmodZModCarrier W n) (κ : ℝ) (l : ℝ≥0) (E : G.mat2 dep → MSS → ZMod (p ^ n))
  (P : BindD) (s : Finset (ι → WittVectorSubfieldCarrier p)), PrimeSubfieldCond_20 → PrimeNeZeroCond_57 → p ≠ 2 → (∀ i, dep i ≤ n) →
  ModuleRealization ζ ξ κ l → LocU (fun ω α => E α ω) → P.SrLam (fIff dep) κ →
  ∃ (d : CardSubMemH ζ κ (fIff dep) E) (D : ℕ) (m : distLeAdd d.midMem P D), ∀ y ∈ s, ∀ x, LiesOver D x y → ∀ T : Finset ι,
    (evalEqZero3 dep T).Nonempty → ∀ d' (a : ℝ), a ≤ ∑ β ∈ evalEqZero3 dep T, (P.A + P.Δ - 3 - WittGeo.comapA p (fIff dep) D d' β) →
      (m.a.G.midFldGt {d'}).sub3 (idealSpan m.a.T x) ≤ m.lift (subAux_105 ξ E (fun i => (WittVector.frobenius)^[dep i - 1] (y i)) T a)
/-- 规定秩所需满足的全称条件。 -/ def DepPrimeCond_2 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResGG p) (n : ℕ) (ζ : BotCases W n) (ξ : SubmodZModCarrier W n) (κ : ℝ) (l : ℝ≥0) (E : G.mat2 dep → MSS → ZMod (p ^ n))
  (d : CardSubMemH ζ κ (fIff dep) E) (P : BindD), PrimeNeZeroCond_58 → ModuleRealization ζ ξ κ l → P.SrLam (fIff dep) κ →
  ∀ (z : ι → WittVectorSubfieldCarrier p) (T : Finset ι) (a : ℝ), (evalEqZero3 dep T).Nonempty →
    FMS.rank (d.midMem.M P ⊓ subAux_105 ξ E z T a ⊔ d.midMem.psIdl P) = FMS.rank (d.midMem.M P ⊓ d.midMem.Y 0 (eval3 (evalEqZero3 dep T)) 0 a ⊔ d.midMem.psIdl P)
/-- 要求满足 WittVectorSubfieldCarrier p, LiesOver D x y。 -/
def DepPrimeCond_6 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] (D : ℕ)
  (y : ι → WittVectorSubfieldCarrier p), ∃ x : inrE dep → WittVectorSubfieldCarrier p, LiesOver D x y
/-- 要求存在满足维特向量条件的 d。 -/ def DepPrimeCond_8 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResGG p) (n : ℕ) (ζ : BotCases W n) (ξ : SubmodZModCarrier W n) (κ : ℝ) (l : ℝ≥0) (E : G.mat2 dep → MSS → ZMod (p ^ n))
  (P : BindD) (ok : P.SrLam (fIff dep) κ) (hCutEqMin : P.R + P.Δ + 3 ≤ p) (s : Finset (ι → WittVectorSubfieldCarrier p)), p ≠ 2 →
  (∀ i, dep i ≤ n) → ModuleRealization ζ ξ κ l → LocU (fun ω α => E α ω) →
  ∃ (d : CardSubMemH ζ κ (fIff dep) E) (D : ℕ) (m : distLeAdd d.midMem P D) (h : WittDualLift p (dep := dep) m.a.T D P.N), ∀ y ∈ s,
    ∀ T : Finset ι, (evalEqZero3 dep T).Nonempty →
      SubLenAevalEqDepData (G.depAux_50 d ok hCutEqMin h) y T (subAux_105 ξ E (fun i => (WittVector.frobenius)^[dep i - 1] (y i)) T)
/-- 要求满足 DepPrimeCond_8。 -/
def ArithAllDegreesFormCond_81 : Prop := PrimeDepCond_14 → PrimeSubfieldCond_20 → PrimeNeZeroCond_58 → PrimeNeZeroCond_57 → DepPrimeCond_7 →
  DepPrimeCond_4 → DepPrimeCond_2 → DepPrimeCond_6 → DepPrimeCond_8
/-- 规定赋值所需满足的全称条件。 -/ def DepPrimeCond_5 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResGG p) (n : ℕ) (ζ : BotCases W n) (ξ : SubmodZModCarrier W n) (κ : ℝ) (l : ℝ≥0) (E : G.mat2 dep → MSS → ZMod (p ^ n))
  (d : CardSubMemH ζ κ (fIff dep) E) (P : BindD) (ok : P.SrLam (fIff dep) κ) (hCutEqMin : P.R + P.Δ + 3 ≤ p) (D : ℕ) (m : distLeAdd d.midMem P D)
  (h : WittDualLift p (dep := dep) m.a.T D P.N) (s : UFRep) (σ : ℝ) (k : ℕ) {V : Type} (y : V → ι → WittVectorSubfieldCarrier p) (a : IhCases ι V),
  DepPrimeCond → DepPrimeCond_3 → ModuleRealization ζ ξ κ l → (∀ i, 0 < dep i ∧ dep i ≤ n) → P.A = s.A * σ → P.N = s.N * σ → P.Δ = s.ε * P.N → a.SrLam k →
  (∀ v T θ, a = .t v T θ → (evalEqZero3 dep T).Nonempty → SubLenAevalEqDepData (G.depAux_50 d ok hCutEqMin h) (y v) T
      (subAux_105 ξ E (fun i => (WittVector.frobenius)^[dep i - 1] (y v i)) T)) → ExpAlgebraMapCond (G.depAux_50 d ok hCutEqMin h)
    ((G.UFRep.S dep s (G.ptA (fun v i => (WittVector.frobenius)^[dep i - 1] (y v i)) a)).eval
      (subAux_29 ξ E (valuationDistinct_6 dep p) σ)) (submodSubfield_13 p dep P.N y a)
/-- 要求满足 DepConstantFamilyCond_2。 -/
def ArithAllDegreesFormCond_80 : Prop := DepPrimeCond_8 → DepPrimeCond → DepPrimeCond_3 → DepPrimeCond_5 → DepDepCondCond_5 → DepConstantFamilyCond_2
end Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
end
end

section -- P.M79608
open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo Arithmetic.AllDegreesForm
open APF.ResGeo (ResGG)
/-- 用归纳法证明 x.eval f = x.eval g。 -/ private theorem evalEq_133 {α L : Type} [Lattice L] {f g : α → L} {x : sm6 α} (h : x.ForAllA fun a => f a = g a) :
    x.eval f = x.eval g := by
  induction x with
  | atom a => exact h
  | sup x y ih ih' => exact congrArg₂ (· ⊔ ·) (ih h.1) (ih' h.2)
  | inf x y ih ih' => exact congrArg₂ (· ⊓ ·) (ih h.1) (ih' h.2)
section UFRep
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
/-- 要求 x.y = 0 等条件。 -/ private def ArithAllDegreesFormCond_99 {V : Type} [Zero V] (x : G.DepTight dep V) : Prop := x.y = 0 ∧ x.s ≤ x.t
omit [Fintype ι] in
/-- 证明G.UFRep.dep7的等式。 -/
private theorem depAux_102 {V : Type} [Zero V] (s : UFRep) (β : G.InrD dep) : (G.UFRep.dep7 dep s (V := V) β).ForAllA ArithAllDegreesFormCond_99 :=
  ⟨⟨rfl, le_rfl⟩, ⟨rfl, fun _ => zero_le⟩⟩
/-- 证明G.UFRep.M的等式。 -/ private theorem depAux_64 {V : Type} [Zero V] (s : UFRep) : (G.UFRep.M dep s (V := V)).ForAllA ArithAllDegreesFormCond_99 := by
  unfold G.UFRep.M
  split
  · exact ⟨rfl, le_rfl⟩
  · refine (sm6.smIffAll _ _ _).2 ⟨depAux_102 s _, fun x hx => ?_⟩
    obtain ⟨β, -, rfl⟩ := List.mem_map.1 hx
    exact depAux_102 s β
/-- 证明G.UFRep.psIdl的等式。 -/ private theorem depAux_57 {V : Type} [Zero V] (s : UFRep) : (G.UFRep.psIdl dep s (V := V)).ForAllA ArithAllDegreesFormCond_99 := by
  refine ⟨depAux_64 s, (sm6.forAllD _ _ _).2 ⟨⟨rfl, fun _ => zero_le⟩, fun x hx => ?_⟩⟩
  obtain ⟨β, -, rfl⟩ := List.mem_map.1 hx
  exact ⟨rfl, le_rfl⟩
/-- 化简后得到G.UFRep.M的等式。 -/ private theorem depAux_113 {V V' : Type} [Zero V] [Zero V'] (s : UFRep) :
    (G.UFRep.M dep s (V := V)).map (G.DepTight.map fun _ => (0 : V')) = G.UFRep.M dep s (V := V') := by
  unfold G.UFRep.M
  rcases h : (Finset.univ : Finset (G.InrD dep)).toList with _ | ⟨β, l⟩
  · rfl
  · simp only [sm6.map, sm6.submodEq_52, List.map_map]
    rfl
/-- 改写后证明G.UFRep.psIdl的等式。 -/ private theorem depAux_112 {V V' : Type} [Zero V] [Zero V'] (s : UFRep) :
    (G.UFRep.psIdl dep s (V := V)).map (G.DepTight.map fun _ => (0 : V')) = G.UFRep.psIdl dep s (V := V') := by
  unfold G.UFRep.psIdl
  show sm6.accCard _ (sm6.inf _ _) = sm6.inf _ _
  rw [sm6.accCard]
  congr 1
  · exact depAux_113 s
  · rw [sm6.smId34, List.map_map]
    rfl
/-- 改写后证明G.UFRep.M的等式。 -/ private theorem depAux_130 {V V' L : Type} [Zero V] [Zero V'] [Lattice L] (s : UFRep) (f : G.DepTight dep V → L)
    (g : G.DepTight dep V' → L) (h : ∀ a b e, f ⟨0, a, b, e⟩ = g ⟨0, a, b, e⟩) : (G.UFRep.M dep s (V := V)).eval f = (G.UFRep.M dep s (V := V')).eval g := by
  rw [← depAux_113 (V := V) (V' := V') s, sm6.eval17]
  refine evalEq_133 (sm6.ForAllA.mono (fun x hx => ?_) (depAux_64 s))
  obtain ⟨y, a, b, e⟩ := x
  obtain ⟨rfl, -⟩ := hx
  exact h a b e
/-- 改写后证明G.UFRep.psIdl的等式。 -/ private theorem depAux_120 {V V' L : Type} [Zero V] [Zero V'] [Lattice L] (s : UFRep) (f : G.DepTight dep V → L)
    (g : G.DepTight dep V' → L) (h : ∀ a b e, f ⟨0, a, b, e⟩ = g ⟨0, a, b, e⟩) :
    (G.UFRep.psIdl dep s (V := V)).eval f = (G.UFRep.psIdl dep s (V := V')).eval g := by
  rw [← depAux_112 (V := V) (V' := V') s, sm6.eval17]
  refine evalEq_133 (sm6.ForAllA.mono (fun x hx => ?_) (depAux_57 s))
  obtain ⟨y, a, b, e⟩ := x
  obtain ⟨rfl, -⟩ := hx
  exact h a b e
end UFRep
section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime]
omit [Fintype ι] [DecidableEq ι] in
/-- 逐点验证 G.rkE dep (0 : ι → A) w = w。 -/ private theorem zEq_14 {A M : Type} [Semiring A] [AddCommMonoid M] [Module A M] (w : G.mat2 dep → M) :
    G.rkE dep (0 : ι → A) w = w := by
  funext ⟨β, b⟩
  cases b <;> simp [G.rkE]
omit [Fintype ι] in
/-- 分情况证明 Matrix.of (valuationDistinct_6 dep p) = 1。 -/ private theorem matrixEqOne_46 : Matrix.of (valuationDistinct_6 dep p) = 1 := by
  ext α l
  by_cases h : α = l
  · subst h
    simp [valuationDistinct_6]
  · simp [valuationDistinct_6, h, Ne.symm h]
/-- 分情况证明 K (Function.update v i (v i + c • v j)) 的线性无关性。 -/
private theorem linearIndependentUpdate {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    [DecidableEq ι] {v : ι → V} (hvAux : LinearIndependent K v) {i j : ι} (hij : i ≠ j) (c : K) : LinearIndependent K (Function.update v i (v i + c • v j)) := by
  rw [Fintype.linearIndependent_iff] at hvAux ⊢
  intro g hg
  have sum : ∀ u : ι → K, ∑ k, u k • Function.update v i (v i + c • v j) k = ∑ k, u k • v k + (u i * c) • v j := by
    intro u
    have : ∀ k, u k • Function.update v i (v i + c • v j) k = u k • v k + if k = i then (u i * c) • v j else 0 := by
      intro k
      by_cases hk : k = i
      · subst hk
        simp [smul_add, mul_smul]
      · simp [hk]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sum] at hg
  have hg' : ∑ k, ((g + Pi.single j (g i * c) : ι → K)) k • v k = 0 := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hg
  have hi := hvAux _ hg' i
  simp only [Pi.add_apply, Pi.single_apply, hij, ite_false, add_zero] at hi
  intro k
  have hk := hvAux _ hg' k
  by_cases hkj : k = j
  · subst hkj
    simpa [hi] using hk
  · simpa [Pi.single_apply, hkj] using hk
/-- 分情况证明 IsFrame (M.updateRow α (M α + χ • M γ))。 -/
private theorem updateRowAux {A σ : Type} [Fintype σ] [DecidableEq σ] {M : Matrix σ A (WittVectorSubfieldCarrier p)}
    (h : IsFrame M) {α γ : σ} (hNeA : α ≠ γ) (χ : WittVectorSubfieldCarrier p) : IsFrame (M.updateRow α (M α + χ • M γ)) := by
  unfold IsFrame at h ⊢
  have e : (fun a l => ((M.updateRow α (M α + χ • M γ)) a l).coeff 0) = Function.update (fun a l => (M a l).coeff 0) α
        ((fun l => (M α l).coeff 0) + χ.coeff 0 • fun l => (M γ l).coeff 0) := by
    funext a l
    by_cases ha : a = α
    · subst ha
      simp [Matrix.updateRow_apply, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
    · simp [Matrix.updateRow_apply, ha]
  rw [e]
  exact linearIndependentUpdate h hNeA _
/-- 分情况证明关于赋值的断言。 -/ private theorem matrixValDistinct_2 : IsFrame (Matrix.of (valuationDistinct_6 dep p)) := by
  unfold IsFrame
  have e : (fun α l => (Matrix.of (valuationDistinct_6 dep p) α l).coeff 0) = fun α => Pi.basisFun (ResGeo.PFC p) (G.mat2 dep) α := by
    funext α l
    by_cases h : l = α
    · subst h
      simp [valuationDistinct_6]
    · simp [valuationDistinct_6, h]
  rw [e]
  exact (Pi.basisFun _ _).linearIndependent
/-- 根据条件分段定义 zRange。 -/
private def zRange (z : ι → WittVectorSubfieldCarrier p) (S : Finset (G.InrD dep)) : G.mat2 dep → G.mat2 dep → WittVectorSubfieldCarrier p := fun α =>
  if α.2 = false ∧ α.1 ∈ S then valuationDistinct_6 dep p α + z (G.InrD.submatId α.1) • valuationDistinct_6 dep p (α.1, true)
  else valuationDistinct_6 dep p α
omit [Fintype ι] in
/-- 求出 zRange z (∅ : Finset (G.InrD dep)) 的等价表达式。 -/
private theorem depEqValDistinct (z : ι → WittVectorSubfieldCarrier p) : zRange z (∅ : Finset (G.InrD dep)) = valuationDistinct_6 dep p := by
  funext α
  simp [zRange]
/-- 求出 zRange z (Finset.univ : Finset (G.InrD dep)) 的等价表达式。 -/
private theorem univEqRk (z : ι → WittVectorSubfieldCarrier p) : zRange z (Finset.univ : Finset (G.InrD dep)) = G.rkE dep z (valuationDistinct_6 dep p) := by
  funext ⟨β, b⟩
  cases b <;> simp [zRange, G.rkE]
omit [Fintype ι] in
/-- 求出 Matrix.of (zRange z (insert β S)) 的等价表达式。 -/
private theorem matrixEq_1224 (z : ι → WittVectorSubfieldCarrier p) {S : Finset (G.InrD dep)} {β : G.InrD dep} (hβ : β ∉ S) :
    Matrix.of (zRange z (insert β S)) = (Matrix.of (zRange z S)).updateRow (β, false)
      (Matrix.of (zRange z S) (β, false) + ((p : WittVectorSubfieldCarrier p) ^ 0 * z (G.InrD.submatId β)) • Matrix.of (zRange z S) (β, true)) := by
  ext ⟨β', b⟩ l
  by_cases h : (β', b) = (β, false)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [zRange, hβ]
  · rw [Matrix.updateRow_ne h]
    cases b
    · have : β' ≠ β := fun e => h (by rw [e])
      simp [zRange, this]
    · simp [zRange]
variable [NeZero p] {W : ResGG p} {n : ℕ} {ζ : BotCases W n} {ξ : SubmodZModCarrier W n} {κ : ℝ}
/-- 用归纳法证明 IsFrame (Matrix.of (zRange z S)) 等条件。 -/
private theorem matrixEq_1009 (hξ : BaseSubmodZModBotData ζ ξ κ) {E : G.mat2 dep → MSS → ZMod (p ^ n)} (hE : LocU fun ω α => E α ω)
    (z : ι → WittVectorSubfieldCarrier p) {s t : G.InrD dep → ℝ≥0} (hst : s ≤ t) (S : Finset (G.InrD dep)) : IsFrame (Matrix.of (zRange z S)) ∧
      ξ E (Matrix.of (zRange z S)) (G.wt dep s t) = ξ E (Matrix.of (valuationDistinct_6 dep p)) (G.wt dep s t) := by
  induction S using Finset.induction_on with
  | empty => rw [depEqValDistinct]; exact ⟨matrixValDistinct_2, rfl⟩
  | insert β S hβ ih =>
    rw [matrixEq_1224 z hβ]
    have ne : ((β, false) : G.mat2 dep) ≠ (β, true) := by simp
    refine ⟨updateRowAux ih.1 ne _, ?_⟩
    rw [hξ.mvPDvdEval E _ _ _ _ 0 _ ne hE ih.1 fun m => ?_, ih.2]
    show ∑ j : Fin n, (if m + 0 ≤ (j : ℕ) then (if (j : ℕ) = G.InrD.matDep β then s β else 0) else 0) ≤
      ∑ j : Fin n, (if m ≤ (j : ℕ) then (if (j : ℕ) = G.InrD.matDep β then t β else 0) else 0)
    refine Finset.sum_le_sum fun j _ => ?_
    rw [add_zero]
    split_ifs
    exacts [hst β, le_rfl, le_rfl]
end Frame
section Values
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p}
  {n : ℕ} {ζ : BotCases W n} {ξ : SubmodZModCarrier W n} {κ : ℝ} {E : G.mat2 dep → MSS → ZMod (p ^ n)}
/-- 改写后证明左端表达式等于 G.prodGt2 ζ E σ ⟨0, a, b, e⟩。 -/
private theorem valuationDistinctEqProdGt_2 (hξ : BaseSubmodZModBotData ζ ξ κ) (hE : LocU fun ω α => E α ω) (σ : ℝ) (a b : G.InrD dep → ℝ≥0)
    (e : ℝ) : subAux_29 ξ E (valuationDistinct_6 dep p) σ ⟨0, a, b, e⟩ = G.prodGt2 ζ E σ ⟨0, a, b, e⟩ := by
  unfold subAux_29 G.prodGt2
  rw [zEq_14, zEq_14, matrixEqOne_46]
  beta_reduce
  rw [hξ.base E _ hE]
/-- 改写后证明赋值的等式。 -/
private theorem finrankEqEqValDistinct (hξ : BaseSubmodZModBotData ζ ξ κ) (hE : LocU fun ω α => E α ω) (σ : ℝ) (z : ι → WittVectorSubfieldCarrier p)
    {a b : G.InrD dep → ℝ≥0} (hab : a ≤ b) (e : ℝ) :
    subAux_29 ξ E (G.rkE dep z (valuationDistinct_6 dep p)) σ ⟨0, a, b, e⟩ = subAux_29 ξ E (valuationDistinct_6 dep p) σ ⟨0, a, b, e⟩ := by
  unfold subAux_29
  rw [zEq_14, zEq_14, ← univEqRk]
  beta_reduce
  rw [(matrixEq_1009 hξ hE z hab _).2]
end Values
/-- 逐点验证条件 DepPrimeCond_2。 -/ theorem depValEq : DepPrimeCond_2 := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E d P hF hC ok z T a hT
  have hξ := hC.matNeZero
  have hE := d.valE2
  have hB : Nonempty (G.InrD dep) := ⟨hT.choose⟩
  have hMulEqPow_15 : P.ε * P.Δ = P.ε ^ 2 * P.N := by rw [ok.variableChangeEq]; ring
  have hN : 0 < P.N := pos_of_mul_pos_right (by linarith [ok.facBd] : 0 < P.ε ^ 2 * P.N) (sq_nonneg _)
  have hε := ok.ε_pos
  have hLamMembership := ok.cartanMatrixPosDef
  have hq : 0 < P.ε * P.A / P.N := by positivity
  set c := √(P.ε * P.A / P.N) with hc
  have ofRealPosDef : 0 < c := Real.sqrt_pos.2 hq
  have hPowEqSqSqrt_6 : c ^ 2 = P.ε * P.A / P.N := Real.sq_sqrt hq.le
  let s : UFRep := ⟨c, P.ε, ofRealPosDef, hε⟩
  set σ := P.A / c with hσ
  have hDivPosDistinct : σ ≠ 0 := (div_pos hLamMembership ofRealPosDef).ne'
  have hA : P.A = s.A * σ := by
    show P.A = c * (P.A / c)
    field_simp
  have hNsImpl : P.N = s.N * σ := by
    show P.N = P.ε / c * (P.A / c)
    rw [div_mul_div_comm, ← sq, hPowEqSqSqrt_6]
    field_simp
  have hΔ : P.Δ = s.ε * P.N := ok.variableChangeEq
  let x : sm6 (G.DepTight dep (ι → WittVectorSubfieldCarrier p)) := G.UFRep.M dep s ⊓ .atom ⟨0, eval3 (evalEqZero3 dep T), 0, a / σ⟩ ⊔ G.UFRep.psIdl dep s
  have SubmodCompletionMeasureCond : (G.UFRep.M dep s (V := ι → WittVectorSubfieldCarrier p)).eval (subAux_29 ξ E (valuationDistinct_6 dep p) σ) = d.midMem.M P :=
    (depAux_130 s (subAux_29 ξ E (valuationDistinct_6 dep p) σ) (G.prodGt2 ζ E σ) (valuationDistinctEqProdGt_2 hξ hE σ)).trans (G.AtomsInter.dep25 d hB hA)
  have hEvalEq_4 : (G.UFRep.psIdl dep s (V := ι → WittVectorSubfieldCarrier p)).eval (subAux_29 ξ E (valuationDistinct_6 dep p) σ) = d.midMem.psIdl P :=
    (depAux_120 s (subAux_29 ξ E (valuationDistinct_6 dep p) σ) (G.prodGt2 ζ E σ) (valuationDistinctEqProdGt_2 hξ hE σ)).trans (G.AtomsInter.dep24 d hB hA hNsImpl hΔ)
  have EvalCond_2 : (G.UFRep.M dep s (V := ι → WittVectorSubfieldCarrier p)).eval (subAux_29 ξ E (G.rkE dep z (valuationDistinct_6 dep p)) σ) = d.midMem.M P := by
    rw [← SubmodCompletionMeasureCond]
    exact evalEq_133 (sm6.ForAllA.mono (fun ⟨y, a, b, e⟩ ⟨hy, hab⟩ => by subst hy; exact finrankEqEqValDistinct hξ hE σ z hab e)
      (depAux_64 s))
  have hEvalEq_37 : (G.UFRep.psIdl dep s (V := ι → WittVectorSubfieldCarrier p)).eval (subAux_29 ξ E (G.rkE dep z (valuationDistinct_6 dep p)) σ) = d.midMem.psIdl P := by
    rw [← hEvalEq_4]
    exact evalEq_133 (sm6.ForAllA.mono (fun ⟨y, a, b, e⟩ ⟨hy, hab⟩ => by subst hy; exact finrankEqEqValDistinct hξ hE σ z hab e)
      (depAux_57 s))
  have hFinrankEqEq : (subAux_29 ξ E (G.rkE dep z (valuationDistinct_6 dep p)) σ) ⟨0, eval3 (evalEqZero3 dep T), 0, a / σ⟩ = subAux_105 ξ E z T a := by
    simp only [subAux_29, subAux_105, zEq_14, div_mul_cancel₀ a hDivPosDistinct, mul_one]
  have hValDistinctEqAevalEq : (subAux_29 ξ E (valuationDistinct_6 dep p) σ) ⟨0, eval3 (evalEqZero3 dep T), 0, a / σ⟩ = d.midMem.Y 0 (eval3 (evalEqZero3 dep T)) 0 a := by
    rw [valuationDistinctEqProdGt_2 hξ hE σ, G.AtomsInter.mul166 d, div_mul_cancel₀ a hDivPosDistinct]
    congr 1
    funext β
    simp
  have frame : IsFrame (Matrix.of (G.rkE dep z (valuationDistinct_6 dep p))) := by
    rw [← univEqRk]
    exact (matrixEq_1009 hξ hE z (le_refl (0 : G.InrD dep → ℝ≥0)) _).1
  have := hF p W n ζ ξ κ σ l dep E (valuationDistinct_6 dep p) E (G.rkE dep z (valuationDistinct_6 dep p)) x hC hE matrixValDistinct_2 hE frame
  simp only [x, sm6.eval23, sm6.eval20, sm6.atomE, SubmodCompletionMeasureCond, hEvalEq_4, EvalCond_2, hEvalEq_37, hFinrankEqEq, hValDistinctEqAevalEq] at this
  rw [← FMS.subCardEq, ← FMS.subCardEq]
  exact this.symm
end Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
end
end

section -- P.M13408
open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo Arithmetic.AllDegreesForm
open APF.ResGeo (ResGG)
section Points
variable {ι V : Type} {p : ℕ} [Fact p.Prime]
open Classical in
/-- 用sm6定义 atomSup_2。 -/ private def atomSup_2 (y : V → ι → WittVectorSubfieldCarrier p) : sm6 (IhCases ι V) → Finset (ι → WittVectorSubfieldCarrier p)
  | .atom (.t v _ _) => {y v}
  | .atom (.c _ _) => ∅
  | .sup x x' => atomSup_2 y x ∪ atomSup_2 y x'
  | .inf x x' => atomSup_2 y x ∪ atomSup_2 y x'
/-- 证明 x.ForAllA fun a => q a 等条件。 -/
private theorem sMembership_53 (y : V → ι → WittVectorSubfieldCarrier p) {q : IhCases ι V → Prop} {s : Finset (ι → WittVectorSubfieldCarrier p)} :
    ∀ {x : sm6 (IhCases ι V)}, x.ForAllA q → atomSup_2 y x ⊆ s → x.ForAllA fun a => q a ∧ ∀ v T θ, a = .t v T θ → y v ∈ s
  | .atom (.t v T θ), hx, hs => ⟨hx, fun v' T' θ' e => by
      cases e
      exact hs (by simp [atomSup_2])⟩
  | .atom (.c _ _), hx, _ => ⟨hx, fun _ _ _ e => by cases e⟩
  | .sup _ _, hx, hs => ⟨sMembership_53 y hx.1 (fun _ h => hs (by simp [atomSup_2, h])),
      sMembership_53 y hx.2 (fun _ h => hs (by simp [atomSup_2, h]))⟩
  | .inf _ _, hx, hs => ⟨sMembership_53 y hx.1 (fun _ h => hs (by simp [atomSup_2, h])),
      sMembership_53 y hx.2 (fun _ h => hs (by simp [atomSup_2, h]))⟩
end Points
/-- 逐步推得条件 ArithAllDegreesFormCond_80。 -/ theorem hzeroDep : ArithAllDegreesFormCond_80 := by
  classical
  intro hzeroDep_2 hzeroA hvalAux hZModEq_6 hPowEqMatrix ι _ _ dep n k hNeA hDepPos_3 algebraMapAux_179 ε hε hSubMemPow comapAlgebraMap_12 hFinrankEqBy_2 A ρ v₀ σ₀ hA hvAux par
  have hne' : Nonempty (G.InrD dep) := ⟨⟨(hNeA.some, 0), (hDepPos_3 hNeA.some).1⟩⟩
  set b : ℝ := (Fintype.card (WCP.inrE dep) : ℝ)
  have hAddEq_148 : 100 * (b + 1) * ε ≤ 1 := comapAlgebraMap_12
  intro p _ _ W ζ ξ σ l E V y hC hU hσ hp
  obtain ⟨P, InrGtCond, EmptyCarrier, subringAux_36, hEmptyCarrierSubring, ok, intE⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := Arithmetic.E.ConstantFamily.addLePow_80 (ρ := ρ) (a := ε * (ε / A)) σ ((le_max_right _ _).trans hσ)
  have hMulEq_53 : P.Δ = ε * P.N := hEmptyCarrierSubring ▸ ok.variableChangeEq
  have hCutEqMin : P.R + P.Δ + 3 ≤ p := by
    rw [subringAux_36, hMulEq_53, EmptyCarrier, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  have hdn : ∀ i, dep i ≤ n := fun i => (hDepPos_3 i).2
  have base : ∀ (d : CardSubMemH ζ (σ ^ 2) (fIff dep) E) (D : ℕ) (m : distLeAdd d.midMem P D) (h : WittDualLift p (dep := dep) m.a.T D P.N),
      relDep_2 ξ E (valuationDistinct_6 dep p) σ ⟨A, ε, hA, hε⟩ = (G.depAux_50 d ok hCutEqMin h).X.analyticAtA (G.depAux_50 d ok hCutEqMin h).P := by
    intro d D m h
    rw [(hzeroA dep p W n ζ ξ (σ ^ 2) l E hC hU σ ⟨A, ε, hA, hε⟩).2.2.1]
    exact congrArg₂ RLat.rel (G.AtomsInter.dep25 d hne' InrGtCond) (G.AtomsInter.dep24 d hne' InrGtCond EmptyCarrier hMulEq_53)
  refine ⟨?_, fun x x' hx hx' hw => ?_⟩
  · obtain ⟨d, D, m, h, -⟩ := hzeroDep_2 dep p W n ζ ξ (σ ^ 2) l E P ok hCutEqMin ∅ hp2 hdn hC hU
    let S := G.depAux_50 d ok hCutEqMin h
    have opTgt := (abs_le.1 S.analyticAtLeCard).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [hEmptyCarrierSubring]; nlinarith
    have pos : 0 ≤ P.r * volume.real (coeffCond (WCP.inrE dep) P.N) := hvAux.le.trans intE
    rw [base d D m h]
    change -(10 * b * P.ε * (P.r * volume.real (coeffCond _ P.N))) ≤ S.X.analyticAtA S.P - P.r * volume.real (coeffCond _ P.N) at opTgt
    nlinarith
  · obtain ⟨d, D, m, h, algMap147⟩ := hzeroDep_2 dep p W n ζ ξ (σ ^ 2) l E P ok hCutEqMin (atomSup_2 y x ∪ atomSup_2 y x') hp2 hdn
      hC hU
    let S := G.depAux_50 d ok hCutEqMin h
    have pr : ∀ a : IhCases ι V, (a.SrLam k ∧ ∀ v T θ, a = .t v T θ → y v ∈ atomSup_2 y x ∪ atomSup_2 y x') →
        ExpAlgebraMapCond S ((G.UFRep.S dep ⟨A, ε, hA, hε⟩ (G.ptA (fun v i => (WittVector.frobenius)^[dep i - 1] (y v i)) a)).eval
          (subAux_29 ξ E (valuationDistinct_6 dep p) σ)) (submodSubfield_13 p dep P.N y a) := fun a ha =>
      hZModEq_6 dep p W n ζ ξ (σ ^ 2) l E d P ok hCutEqMin D m h ⟨A, ε, hA, hε⟩ σ k y a hzeroA hvalAux hC hDepPos_3 InrGtCond EmptyCarrier hMulEq_53 ha.1
        fun v T θ e hT => algMap147 _ (ha.2 v T θ e) T hT
    have key := hPowEqMatrix dep S ((le_of_eq hEmptyCarrierSubring).trans hSubMemPow) (IhCases ι V)
      (fun a => (G.UFRep.S dep ⟨A, ε, hA, hε⟩ (G.ptA (fun v i => (WittVector.frobenius)^[dep i - 1] (y v i)) a)).eval
        (subAux_29 ξ E (valuationDistinct_6 dep p) σ)) (submodSubfield_13 p dep P.N y) x x'
      ((sMembership_53 y hx Finset.subset_union_left).mono pr)
      ((sMembership_53 y hx' Finset.subset_union_right).mono pr)
    have hPosEq_4 : UFRep.N ⟨A, ε, hA, hε⟩ * σ = P.N := EmptyCarrier.symm
    simp only [subAux_57, evalSubmodSubfield, sm6.evalId8]
    rw [hPosEq_4, base d D m h]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.analyticAtPos.le)
    change Arithmetic.E.ConstantFamily.maxAux_15 (Arithmetic.E.ConstantFamily.sgEval dep) * _ * P.ε ≤ 1 / (k : ℝ)
    rw [hEmptyCarrierSubring]
    have hw' : ((saMvP2 x : ℝ) + saMvP2 x') ≤ k := by exact_mod_cast hw
    have hw0 : (0 : ℝ) ≤ (saMvP2 x : ℝ) + saMvP2 x' := by positivity
    rcases le_or_gt 0 (Arithmetic.E.ConstantFamily.maxAux_15 (Arithmetic.E.ConstantFamily.sgEval dep)) with hC0Aux | hC0Aux
    · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' hC0Aux) hε.le).trans hFinrankEqBy_2
    · have : Arithmetic.E.ConstantFamily.maxAux_15 (Arithmetic.E.ConstantFamily.sgEval dep) * ((saMvP2 x : ℝ) + saMvP2 x') * ε ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hC0Aux.le hw0) hε.le
      exact this.trans (by positivity)
end Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
end
end

section -- P.M36422
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
open APF APF.Ultralimits APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (ResGG)
namespace DepPrimeCond
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
/-- 以 G.DepTight.map fun _ => (0 : V) 定义此量。 -/ abbrev endDep (V : Type) [Zero V] : G.DepTight dep Unit → G.DepTight dep V := G.DepTight.map fun _ => (0 : V)
/-- 求出 (sm6.sm118 x l).map f 的等价表达式。 -/ theorem submodEq_71 {α β : Type} (f : α → β) (x : sm6 α) (l : List (sm6 α)) :
    (sm6.sm118 x l).map f = sm6.sm118 (x.map f) (l.map (sm6.map f)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (sm6.inf (y.map f)) ih
/-- 求出 (sm6.sm45 x l).map f 的等价表达式。 -/ theorem submodEq_66 {α β : Type} (f : α → β) (x : sm6 α) (l : List (sm6 α)) :
    (sm6.sm45 x l).map f = sm6.sm45 (x.map f) (l.map (sm6.map f)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (sm6.sup (y.map f)) ih
variable (dep) (s : UFRep) (V : Type) [Zero V]
/-- 改写后证明G.UFRep.M的等式。 -/ theorem depAux_66 : (G.UFRep.M dep s (V := Unit)).map (endDep V) = G.UFRep.M dep s (V := V) := by
  unfold G.UFRep.M
  split
  · rfl
  · rw [submodEq_71, List.map_map]
    rfl
/-- 改写后证明G.UFRep.psIdl的等式。 -/ theorem depAux_71 : (G.UFRep.psIdl dep s (V := Unit)).map (endDep V) = G.UFRep.psIdl dep s (V := V) := by
  show sm6.inf (sm6.map _ _) (sm6.map _ _) = _
  rw [depAux_66, submodEq_66, List.map_map]
  rfl
/-- 改写后证明G.UFRep.S的等式。 -/ theorem depAux_107 (ω : ι → ℝ≥0) (γ : ℝ) :
    (G.UFRep.S dep s (V := Unit) (.c ω γ)).map (endDep V) = G.UFRep.S dep s (V := V) (.c ω γ) := by
  show sm6.sup (sm6.inf (sm6.map _ _) _) (sm6.map _ _) = _
  rw [depAux_66, depAux_71]
  rfl
variable {dep} {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n : ℕ} {ζ : BotCases W n} {ξ : SubmodZModCarrier W n}
  {κ : ℝ} {l : ℝ≥0} {E : G.mat2 dep → MSS → ZMod (p ^ n)}
omit [Fintype ι] [DecidableEq ι] in
/-- 逐点验证 G.rkE dep (0 : ι → A) w = w。 -/ theorem zEq_14 {A M : Type} [Zero A] [AddZeroClass M] [SMulWithZero A M] (w : G.mat2 dep → M) :
    G.rkE dep (0 : ι → A) w = w := by
  funext ⟨β, b⟩
  cases b <;> simp [G.rkE]
omit [Fintype ι] [NeZero p] in
/-- 利用外延性证明 Matrix.of (valuationDistinct_6 dep p) = 1。 -/ theorem matrixEqOne_46 : Matrix.of (valuationDistinct_6 dep p) = 1 := by
  ext α γ
  simp [valuationDistinct_6, Matrix.one_apply, Pi.single_apply, eq_comm]
/-- 逐点验证赋值的等式。 -/ theorem valuationDistinctDep (hc : ModuleRealization ζ ξ κ l) (hE : LocU fun ω α => E α ω) (σ : ℝ) :
    subAux_29 ξ E (valuationDistinct_6 dep p) σ ∘ endDep (ι → WittVectorSubfieldCarrier p) = G.prodGt2 ζ E σ ∘ endDep (ι → ZMod (p ^ n)) := by
  funext x
  simp only [Function.comp_apply, subAux_29, G.prodGt2, G.DepTight.map]
  rw [zEq_14, zEq_14, matrixEqOne_46, hc.matNeZero.base E _ hE]
end DepPrimeCond
open DepPrimeCond in
/-- 改写后证明条件 DepPrimeCond。 -/ theorem depKey : DepPrimeCond := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E hc hE σ s
  have key := valuationDistinctDep hc hE σ
  have hM : (G.UFRep.M dep s (V := ι → WittVectorSubfieldCarrier p)).eval (subAux_29 ξ E (valuationDistinct_6 dep p) σ) =
      (G.UFRep.M dep s (V := ι → ZMod (p ^ n))).eval (G.prodGt2 ζ E σ) := by
    rw [← depAux_66 dep s (ι → WittVectorSubfieldCarrier p), ← depAux_66 dep s (ι → ZMod (p ^ n)), sm6.eval17, sm6.eval17, key]
  have hO : (G.UFRep.psIdl dep s (V := ι → WittVectorSubfieldCarrier p)).eval (subAux_29 ξ E (valuationDistinct_6 dep p) σ) =
      (G.UFRep.psIdl dep s (V := ι → ZMod (p ^ n))).eval (G.prodGt2 ζ E σ) := by
    rw [← depAux_71 dep s (ι → WittVectorSubfieldCarrier p), ← depAux_71 dep s (ι → ZMod (p ^ n)), sm6.eval17, sm6.eval17, key]
  refine ⟨hM, hO, ?_, fun ω γ => ?_⟩
  · simp only [relDep_2, G.relDep, hM, hO]
  · rw [← depAux_107 dep s (ι → WittVectorSubfieldCarrier p), ← depAux_107 dep s (ι → ZMod (p ^ n)), sm6.eval17, sm6.eval17, key]
end Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
end
end

section -- P.M41046
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo APF.PPM.WCP Arithmetic.AllDegreesForm
open APF.ResGeo (PFC ResGG)
section Zero
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n : ℕ}
omit [Fintype ι] [DecidableEq ι] in
/-- 逐点验证 G.rkE dep (0 : ι → A) E = E。 -/ private theorem eEq_32 {A M : Type} [Semiring A] [AddCommMonoid M] [Module A M] (E : G.mat2 dep → M) :
    G.rkE dep (0 : ι → A) E = E := by
  funext ⟨β, b⟩
  cases b <;> simp [G.rkE]
omit [Fintype ι] [NeZero p] in
/-- 分情况证明 Matrix.of (valuationDistinct_6 dep p) = 1。 -/ private theorem matrixEqOne_46Local41046 : Matrix.of (valuationDistinct_6 dep p) = 1 := by
  ext α γ
  simp only [Matrix.of_apply, valuationDistinct_6, Pi.single_apply, Matrix.one_apply]
  by_cases h : α = γ
  · simp [h]
  · simp [h, Ne.symm h]
variable {ζ : BotCases W n} {ξ : SubmodZModCarrier W n} {κ : ℝ} {E : G.mat2 dep → MSS → ZMod (p ^ n)}
  (hξ : BaseSubmodZModBotData ζ ξ κ) (hE : LocU fun ω α => E α ω) (σ : ℝ)
include hξ hE
/-- 化简后得到左端表达式等于 G.prodGt2 ζ E σ ⟨0, s, t, c⟩。 -/ private theorem valuationDistinctEqProdGt (s t : G.InrD dep → ℝ≥0) (c : ℝ) :
    subAux_29 ξ E (valuationDistinct_6 dep p) σ ⟨0, s, t, c⟩ = G.prodGt2 ζ E σ ⟨0, s, t, c⟩ := by
  simp only [subAux_29, G.prodGt2, eEq_32, matrixEqOne_46Local41046, hξ.base E _ hE]
/-- 改写后证明赋值的等式。 -/ private theorem depAux_98 (hB : Nonempty (G.InrD dep)) (s : UFRep) :
    (G.UFRep.M dep s (V := ι → WittVectorSubfieldCarrier p)).eval (subAux_29 ξ E (valuationDistinct_6 dep p) σ) =
      (G.UFRep.M dep s (V := ι → ZMod (p ^ n))).eval (G.prodGt2 ζ E σ) := by
  refine eq_of_forall_le_iff fun S => ?_
  rw [G.AtomsInter.sLeDep s _ hB S, G.AtomsInter.sLeDep s _ hB S]
  simp only [G.UFRep.dep7, G.UFRep.intE, sm6.eval20, sm6.atomE, valuationDistinctEqProdGt hξ hE]
/-- 改写后证明赋值的等式。 -/ private theorem depAux_115 (hB : Nonempty (G.InrD dep)) (s : UFRep) :
    (G.UFRep.psIdl dep s (V := ι → WittVectorSubfieldCarrier p)).eval (subAux_29 ξ E (valuationDistinct_6 dep p) σ) =
      (G.UFRep.psIdl dep s (V := ι → ZMod (p ^ n))).eval (G.prodGt2 ζ E σ) := by
  rw [G.UFRep.psIdl, G.UFRep.psIdl, sm6.eval20, sm6.eval20, depAux_98 hξ hE σ hB s]
  refine congrArg _ (eq_of_forall_ge_iff fun S => ?_)
  simp only [sm6.smIffEval, List.forall_mem_map, sm6.atomE, G.UFRep.evRange, G.UFRep.intE, valuationDistinctEqProdGt hξ hE]
end Zero
/-- 分情况证明条件 DepPrimeCond_3。 -/ theorem depWeight : DepPrimeCond_3 := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E d P s σ hC hB hA hN hΔ z T θ
  have weight : (fun β : G.InrD dep => if G.InrD.submatId β ∈ T then (1 : ℝ≥0) else 0) = eval3 (evalEqZero3 dep T) := by
    funext β
    by_cases h : β.1.1 ∈ T <;> simp [eval3, evalEqZero3, G.InrD.submatId, h]
  have scale : ((G.sgEval dep T : ℝ) * s.A - θ * s.N) * σ = ((evalEqZero3 dep T).card * P.A - θ * P.N) * 1 := by
    rw [G.AtomsInter.depE3, hA, hN]
    ring
  simp only [G.UFRep.S, sm6.eval23, sm6.eval20, sm6.atomE, depAux_98 hC.matNeZero d.valE2 σ hB s,
    depAux_115 hC.matNeZero d.valE2 σ hB s, G.AtomsInter.dep25 d hB hA, G.AtomsInter.dep24 d hB hA hN hΔ]
  simp only [subAux_105, subAux_29, G.UFRep.opTgt, weight, scale]
end Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
end
end

section -- P.M99577
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
open APF APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC)
/-- 求出 RLat.rel (x.eval f) (y.eval f) 的等价表达式。 -/ private theorem relEq_98 {α L : Type} [Lattice L] [RLat L] {f g : α → L}
    (h : ∀ x : sm6 α, RLat.val (x.eval f) = RLat.val (x.eval g)) (x y : sm6 α) : RLat.rel (x.eval f) (y.eval f) = RLat.rel (x.eval g) (y.eval g) := by
  have hxy := h (.inf x y)
  simp only [sm6.eval] at hxy
  simp only [RLat.rel, h x, hxy]
/-- 分情况证明关于赋值的断言。 -/ private theorem matrixValDistinct {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] :
    IsFrame (Matrix.of (valuationDistinct_6 dep p)) := by
  unfold IsFrame
  have hrows : (fun α l => (Matrix.of (valuationDistinct_6 dep p) α l).coeff 0) = fun α => Pi.basisFun (PFC p) (G.mat2 dep) α := by
    funext α l
    by_cases hl : l = α
    · subst hl; simp [valuationDistinct_6]
    · simp [valuationDistinct_6, hl]
  rw [hrows]
  exact (Pi.basisFun (PFC p) (G.mat2 dep)).linearIndependent
/-- 改写后证明条件 ArithAllDegreesFormCond_82。 -/ theorem depHmarked : ArithAllDegreesFormCond_82 := by
  intro hF hU ι _ _ dep n k hι hDepPos_3 hk ε hε hSubMemPow hmarkedImpl hc A ρ v₀ σ₀ hA hv₀ hP p _ _ W ζ ξ σ l B _ _ Z w V y hC hZImpl hw
    hσ hp
  obtain ⟨E, hE, -⟩ := hC.transport (I := Empty) (τ := fun _ => Unit) Z (Matrix.of w) (fun i => i.elim)
    (fun i => i.elim) hZImpl hw (fun i => i.elim)
  have hrel := relEq_98 (fun x => hF p W n ζ ξ (σ ^ 2) σ l dep Z w E (valuationDistinct_6 dep p) x hC hZImpl hw hE
    (matrixValDistinct dep p))
  have hbase : relDep_2 ξ Z w σ ⟨A, ε, hA, hε⟩ = relDep_2 ξ E (valuationDistinct_6 dep p) σ ⟨A, ε, hA, hε⟩ := hrel _ _
  obtain ⟨h1, h2⟩ := hU dep n k hι hDepPos_3 hk ε hε hSubMemPow hmarkedImpl hc A ρ v₀ σ₀ hA hv₀ hP p W ζ ξ σ l E y hC hE hσ hp
  refine ⟨hbase ▸ h1, fun x x' hx hx' hk' => ?_⟩
  rw [hbase]
  convert h2 x x' hx hx' hk' using 3
  exact hrel _ _
end Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
end
end

section -- P.M62314
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
open APF APF.PPM APF.PPM.WittGeo APF.PPM.WCP Arithmetic.AllDegreesForm
open APF.ResGeo (PFC)
/-- 逐点验证条件 DepPrimeCond_7。 -/ theorem depRep : DepPrimeCond_7 := by
  intro ι _ _ dep p _ Ω κ X P D m hch ok hCutEqMin
  obtain ⟨π, e, χ, hd, hENNRealEqBy, hl⟩ := hch p dep
  obtain ⟨ϱ, ν, hν, htrAux⟩ := hl _ D m.a.T m.a.rep fun I β => m.evRange hCutEqMin I β
  have hΔ : 0 < P.Δ := pos_of_mul_pos_right (by linarith [ok.facBd]) ok.ε_pos.le
  have inlInr : 0 < P.N := pos_of_mul_pos_right (by linarith [ok.variableChangeEq]) ok.ε_pos.le
  have hN : P.N ≤ p := by linarith [ok.hMulBound_2]
  obtain ⟨μ, hμ⟩ := RestrictRight.existsMvPoly_2 (K := PFC p) ν fun β β' =>
    RestrictRight.commute9 m.a.rep (hν.intMem β) (hν.intMem β')
  obtain ⟨b, hb⟩ := RestrictRight.smEqMap (π P.N) {a | finsuppWt p 1 a < P.N} (hd.surj P.N hN)
    ((hd.ker P.N hN).trans (congrArg (MvPolynomial.restrictSupport _) (Set.ext fun a => (not_lt (b := P.N)).symm)))
  exact ⟨⟨π, e, ϱ, μ, hd, (funext hμ).symm ▸ hν, b, hb⟩, χ, hENNRealEqBy, htrAux⟩
end Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
end
end

section -- P.M11310
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo APF.PPM.WCP Arithmetic.AllDegreesForm
open APF.ResGeo (PFC ResGG)
/-- 改写后证明条件 DepPrimeCond_5。 -/ theorem depMemFilter : DepPrimeCond_5 := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E d P ok hCutEqMin D m h s σ k V y a hZImpl hM hC hDepPos_3 hA hN hΔ ha hY
  cases a with
  | t v T θ =>
    obtain ⟨i, hi⟩ := ha.1
    have hT : (evalEqZero3 dep T).Nonempty := ⟨⟨(i, 0), (hDepPos_3 i).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    refine .inl ⟨y v, T, subAux_105 ξ E (fun j => (WittVector.frobenius)^[dep j - 1] (y v j)) T, θ * P.N, hT, hY v T θ rfl hT, ?_, rfl⟩
    exact hM dep p W n ζ ξ κ l E d P s σ hC ⟨⟨(i, 0), (hDepPos_3 i).1⟩⟩ hA hN hΔ _ T θ
  | c ω γ =>
    obtain ⟨i, hi⟩ := ha.2.1
    refine .inr (.inr ⟨ω, γ * P.N, ha.1, ⟨⟨(i, 0), (hDepPos_3 i).1⟩, hi⟩, ?_, rfl⟩)
    rw [G.ptA, (hZImpl dep p W n ζ ξ κ l E hC d.valE2 σ s).2.2.2 ω γ]
    exact G.AtomsInter.valMap d ⟨⟨(i, 0), (hDepPos_3 i).1⟩⟩ hA hN hΔ ω γ
end Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
end
end

section -- P.M11345
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo APF.PPM.WCP Arithmetic.AllDegreesForm
open APF.ResGeo (PFC ResGG)
/-- 由 htargetAux_3 推出 ArithAllDegreesFormCond_81。 -/ theorem depHcont_2 : ArithAllDegreesFormCond_81 := by
  intro htargetAux_3 hMod hClosedBallCons argumentAux_19 logNonnegDep logNonnegDep_2 hLen logNonneg_4 ι _ _ dep p _ _ W n ζ ξ κ l E P ok hCutEqMin s hp hDepPos_3 hcont
    hunif
  obtain ⟨d, D, m, hm⟩ := logNonnegDep_2 dep p W n ζ ξ κ l E P s hMod argumentAux_19 hp hDepPos_3 hcont hunif ok
  obtain ⟨h, χ, hENNRealEqBy, htrAux⟩ := logNonnegDep dep p W.M κ d.midMem P D m htargetAux_3 ok hCutEqMin
  refine ⟨d, D, m, h, fun y hy T hT => ⟨fun a => ?_, ?_⟩⟩
  · exact hLen dep p W n ζ ξ κ l E d P hClosedBallCons hcont ok _ T a hT
  · obtain ⟨x, hx⟩ := logNonneg_4 dep p D y
    exact ⟨x, χ y, hENNRealEqBy y, htrAux x y hx, fun d' a ha => hm y hy x hx T hT d' a ha⟩
end Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
end
end

section -- P.M85303
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
open Arithmetic.AllDegreesForm
namespace DepPrimeCond_6
/-- 改写后证明关于维特向量的断言。 -/ theorem surjectiveWittVector (p : ℕ) [Fact p.Prime] :
    Function.Surjective (WittVector.frobenius : WittVectorSubfieldCarrier p → WittVectorSubfieldCarrier p) := by
  have h := (WittVector.frobeniusEquiv p (APF.ResGeo.PFC p)).surjective
  rwa [WittVector.frobeniusEquiv_apply] at h
end DepPrimeCond_6
/-- 由 ι 推出 DepPrimeCond_6。 -/ theorem depElimInr : DepPrimeCond_6 := by
  intro ι _ _ dep p _ D y
  have h : ∀ β : APF.PPM.WCP.inrE dep, ∃ x : WittVectorSubfieldCarrier p,
      (WittVector.frobenius)^[D + β.1.2] x = (WittVector.frobenius)^[dep β.1.1 - 1] (y β.1.1) := fun β => (DepPrimeCond_6.surjectiveWittVector p).iterate _ _
  choose x hx using h
  exact ⟨x, hx⟩
end Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
end
end

section -- P.M10834
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo APF.PPM.WCP Arithmetic.AllDegreesForm
open APF.ResGeo (PFC ResGG)
/-- 由 ι 推出 DepPrimeCond_4。 -/ theorem depHcont : DepPrimeCond_4 := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E P s hMulEqOne_2 hBSubsetO hp2 hDepPos_3 hcont hunif hok
  obtain ⟨d, c, htRank⟩ := hBSubsetO p W n ζ ξ κ l dep E s hp2 hDepPos_3 hcont hunif
  obtain ⟨D, ⟨u, hu⟩, hmodAux⟩ := (htRank.and (hMulEqOne_2 p (inrE dep) (fIff dep) W.M κ d.midMem P hok c)).exists
  obtain ⟨m, hm⟩ := hmodAux u
  refine ⟨d, D, m, fun y hy x hx T hT d' a ha => ?_⟩
  refine hm x (evalEqZero3 dep T) _ hT (fun b => ?_) d' a ha
  exact hu y hy x hx (evalEqZero3 dep T) b
end Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
end
end

section -- P.M54059
namespace Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
/-- 由 hC 推出 ArithCond_53。 -/
theorem arithmeticAllDegreesForm_50 (h₁ : ConstantFamilyComparisonConstant) (h₂ : ArithAllDegreesFormCond_82) (h₃ : ArithAllDegreesFormCond_80) (h₄ : ArithAllDegreesFormCond_81)
    (h₅ : DepPrimeCond) (h₆ : DepPrimeCond_3) (h₇ : DepPrimeCond_5) (h₈ : DepPrimeCond_7) (h₉ : DepPrimeCond_4)
    (h₁₀ : DepPrimeCond_2) (h₁₁ : DepPrimeCond_6) : ArithCond_53 := fun hC hM hF hB hS => h₁ (h₂ hF (h₃ (h₄ hC hM hF hB h₈ h₉ h₁₀ h₁₁) h₅ h₆ h₇ hS))
end Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
end

section -- P.M21433
open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo Arithmetic.AllDegreesForm
/-- 逐步推得条件 ConstantFamilyComparisonConstant。 -/ theorem depConstantFamily : ConstantFamilyComparisonConstant := by
  intro polynomialPadicAlgCl_2 ι _ _ dep n k hNeA hDepPos_3 hι hn
  have hnum : E.ConstantFamily.ComparisonConstantMaxCond := E.ConstantFamily.oneLeMulOfOneLeOfOneLe_4 E.ConstantFamily.maxNonneg
  have hk : 1 ≤ k := le_trans (Fintype.card_pos_iff.2 hNeA) hι
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := hNeA
    exact le_trans (hDepPos_3 l).1 (hDepPos_3 l).2
  have : Nonempty (WCP.inrE dep) := by
    obtain ⟨l⟩ := hNeA
    exact ⟨⟨(l, 0), (hDepPos_3 l).1⟩⟩
  have hb1 : 1 ≤ E.ConstantFamily.sgEval dep := Fintype.card_pos
  have hbkAux : E.ConstantFamily.sgEval dep ≤ k ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : WCP.inrE dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc E.ConstantFamily.sgEval dep ≤ Fintype.card ι * n := h
      _ ≤ k * k := Nat.mul_le_mul hι hn
      _ = k ^ 2 := (sq k).symm
  have hordAux : ∀ β : WCP.inrE dep, fIff dep β + 1 ≤ n := fun β => lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2
  obtain ⟨hε0, hSubMemPow, hDep_5, poly120⟩ := E.ConstantFamily.maxNonneg.2 (E.ConstantFamily.sgEval dep) k hk
  obtain ⟨hA1, hN, hAF, hFAux_2, hIntermediateFieldEq_2⟩ := hnum (E.ConstantFamily.sgEval dep) n k hb1 hn1 hk
  obtain ⟨hA, hvAux, par⟩ := E.ConstantFamily.cardMulNonneg (WCP.inrE dep) (fIff dep) n
    (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k) hε0 hDep_5 hn1 hordAux
  have core := polynomialPadicAlgCl_2 dep n k hNeA hDepPos_3 hk (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k) hε0 hSubMemPow hDep_5 poly120
    (E.ConstantFamily.maxSqrt (E.ConstantFamily.sgEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k))
    (E.ConstantFamily.maxSqrt_2 (E.ConstantFamily.sgEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k))
    (E.ConstantFamily.maxMaxSqrt (E.ConstantFamily.sgEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k))
    (E.ConstantFamily.maxMaxSqrt_2 (E.ConstantFamily.sgEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k)) hA hvAux par
  have hmono : (E.ConstantFamily.comparisonConstant (E.ConstantFamily.sgEval dep) n k : ℝ) ≤ E.ConstantFamily.comparisonConstantDiagonal k := by
    exact_mod_cast E.ConstantFamily.leAddLeftPosOfNeZero _ _ _ _ _ _ hbkAux hn le_rfl
  refine ⟨⟨E.ConstantFamily.maxSqrt (E.ConstantFamily.sgEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k), E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k, hA, hε0⟩,
    hAF.trans hmono, hSubMemPow, ?_, ?_, ?_⟩
  · show E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k / E.ConstantFamily.maxSqrt (E.ConstantFamily.sgEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (E.ConstantFamily.comparisonConstantDiagonal k : ℝ) *
      (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k / E.ConstantFamily.maxSqrt (E.ConstantFamily.sgEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ ξ σ l A _ _ Z w V y hC hU hw hσ hp
    obtain ⟨hl, hZModEq_6⟩ := core p W ζ ξ σ l Z w y hC hU hw ((hIntermediateFieldEq_2.trans hmono).trans hσ) hp
    refine ⟨?_, hZModEq_6⟩
    calc (1 : ℝ) ≤ E.ConstantFamily.comparisonConstant (E.ConstantFamily.sgEval dep) n k *
          (E.ConstantFamily.maxMaxSqrt (E.ConstantFamily.sgEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k) / 2) := hFAux_2
      _ ≤ E.ConstantFamily.comparisonConstantDiagonal k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)
end Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
end
end

section -- P.M58916
namespace Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
/-- 由 depConstantFamily 推出 ArithCond_53。 -/ theorem hzeroDepDepHcont : ArithCond_53 :=
  arithmeticAllDegreesForm_50 depConstantFamily depHmarked hzeroDep depHcont_2 depKey depWeight depMemFilter
    depRep depHcont depValEq depElimInr
end Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
end

section -- P.M02549
open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.PPM APF.PPM.WittGeo FMS SMS
namespace PrimeSubfieldCond_20
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : FMS.{0} (midCl p)} {κ : ℝ}
omit [Fintype B] [DecidableEq B] in
/-- 证明 Measurable fun ω : srA B => (ω β).1。 -/ private theorem measurableGt_25 (β : B) : Measurable fun ω : srA B => (ω β).1 := (measurable_pi_apply β).fst
/-- 给出 X.algIndepEqZero P (X.C.cell E) 的上界。 -/ private theorem cellBd2 (X : MatZeroLocus p Ω j κ) (P : BindD) {E F : Set (srA B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ∩ P.srCl ⊆ F) : X.algIndepEqZero P (X.C.cell E) ≤ X.algIndepEqZero P (X.C.cell F) := by
  have hM : MeasurableSet (P.sr28 : Set (srA B)) := P.msSetSr
  have hK := hM.diff P.msSetSr2
  rw [SumPoly.rkBdIff, MatZeroLocus.M, MatZeroLocus.smMat5, ← X.C.hCellE _ _ hE hM, ← X.C.hCellE _ _ hF hM, ← X.C.hCell2 _ _ (hF.inter hM) hK]
  refine X.C.cellBd (hE.inter hM) ((hF.inter hM).union hK) (Filter.Eventually.of_forall fun ω hω => ?_)
  by_cases hR : ω ∈ P.srCl
  exacts [Or.inl ⟨h ⟨hω.1, hR⟩, hω.2⟩, Or.inr ⟨hω.2, hR⟩]
variable (p) in
/-- 用ω定义 subringAux_68。 -/ private def subringAux_68 (P : BindD) (D : ℕ) (H : Set (B → ℕ)) : Set (srA B) :=
  {ω | ∃ h ∈ H, ∀ β, MatZeroLocus.mvPEqZero (p := p) P D ω β = h β}
omit [DecidableEq B] [Fact p.Prime] in
/-- 证明 (subringAux_68 p P D H) 的集合的可测性。 -/
private theorem measurableSetSubring_10 (P : BindD) (D : ℕ) (H : Set (B → ℕ)) : MeasurableSet (subringAux_68 p P D H) := by
  have m : Measurable (MatZeroLocus.mvPEqZero (p := p) P D : srA B → B → ℤ) := Measurable.of_eval fun β => ((measurableGt_25 β).mul_const _).floor.const_sub _
  exact m (MeasurableSet.of_discrete (s := {k | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))
variable (p B) in
/-- 给出 piFinsetRange_4 的逐点定义。 -/ private def piFinsetRange_4 (P : BindD) (D : ℕ) : Finset (B → ℕ) := Fintype.piFinset fun _ =>
  Finset.range ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(P.A - P.R) * (p : ℝ) ^ D⌋).toNat + 1)
omit [Fact p.Prime] in
/-- 用线性估计证明ω的归属条件。 -/ private theorem subringMembership_88 (P : BindD) (D : ℕ) {ω : srA B} (hω : ω ∈ P.srCl) :
    ω ∈ subringAux_68 p P D (piFinsetRange_4 B p P D) := by
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ D := by positivity
  have normLeEval : ∀ β, ⌊(P.A - P.R) * (p : ℝ) ^ D⌋ ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ ∧ ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ := fun β => by
    have hvAux := hω.1 β
    have hx := hω.2 β
    simp only [morGt] at hvAux
    exact ⟨Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [hvAux.1, hx.2]) hq),
      Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [hvAux.2, hx.1]) hq)⟩
  refine ⟨fun β => (MatZeroLocus.mvPEqZero (p := p) P D ω β).toNat, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun β => ?_), fun β => ?_⟩
  · have := normLeEval β
    rw [Finset.mem_range, MatZeroLocus.mvPEqZero]
    omega
  · have := normLeEval β
    simp only [MatZeroLocus.mvPEqZero]
    omega
omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
/-- 用线性估计证明 |P.y ω β * (p : ℝ) ^ D - h| < 1。 -/
private theorem castSubCastNatCast (P : BindD) (D : ℕ) {ω : srA B} {β : B} {h : ℕ} (e : MatZeroLocus.mvPEqZero (p := p) P D ω β = h) :
    |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have e' : ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ : ℝ) - ⌊(ω β).1 * (p : ℝ) ^ D⌋) = h := by
    simpa only [MatZeroLocus.mvPEqZero, Int.cast_sub, Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) e
  rw [← e', BindD.y, sub_mul, abs_lt]
  constructor <;> linarith [Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D), Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D),
    Int.floor_le ((ω β).1 * (p : ℝ) ^ D), Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)]
omit [Fintype B] [DecidableEq B] in
/-- 给出 (h : ℝ) 的上界。 -/ private theorem powBoundAux_448 (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ} (l : h * p ^ j β ≤ d β + c * p ^ j β) :
    (h : ℝ) ≤ WittGeo.comapA p j D d β * (p : ℝ) ^ D + c := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e : (WittGeo.comapA p j D d β * (p : ℝ) ^ D + c) * (p : ℝ) ^ j β = d β + c * (p : ℝ) ^ j β := by
    rw [WittGeo.comapA, pow_add]
    field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hp (j β))
  rw [e]
  exact_mod_cast l
omit [Fintype B] [DecidableEq B] in
/-- 给出 |P.y ω β - WittGeo.comapA p j D d β| 的上界。 -/ private theorem oneLeCastOut (P : BindD) {D s : ℕ} (hs : s ≤ p ^ D) {ω : srA B} {β : B} {h : ℕ} {d : B → ℕ}
    (e : MatZeroLocus.mvPEqZero (p := p) P D ω β = h) (l : h * p ^ j β ≤ d β ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - WittGeo.comapA p j D d β| ≤ 2 := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have hq : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ hp
  have hj : (0 : ℝ) < (p : ℝ) ^ j β := by positivity
  have low : (h : ℝ) ≤ WittGeo.comapA p j D d β * (p : ℝ) ^ D := by
    simpa using powBoundAux_448 (j := j) (c := 0) D (l.1.trans (Nat.le_add_right _ _))
  have high : WittGeo.comapA p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := by
    have e : WittGeo.comapA p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
      rw [WittGeo.comapA, pow_add]
      field_simp
    refine le_of_mul_le_mul_right ?_ hj
    rw [e]
    have : d β ≤ (h + p ^ D) * p ^ j β := l.2.trans (add_mul h _ _ ▸ Nat.add_le_add_left
        (hs.trans (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _))) _)
    exact_mod_cast this
  have := abs_lt.1 (castSubCastNatCast P D e)
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hq) <;> nlinarith [this.1, this.2]
section Lift
variable {M : FMS.{0} (midCl p)} {c s : ℕ} {w : SubRead M j c} {η : ℝ} (g : LiftSubLiftInfCellData w s η)
omit [Fintype B] in
/-- 改写后证明 g.lift 的单调性。 -/ private theorem monotoneLift : Monotone g.lift := fun S S' h => by
  rw [← inf_eq_left, ← g.lift_inf, inf_eq_left.2 h]
omit [Fintype B] in
/-- 改写后证明 g.lift ⊥ = ⊥。 -/ private theorem liftEqSucc : g.lift ⊥ = ⊥ :=
  CRL.aEqBot (L := g.N.Sub Unit) ((g.logLePow ⊥).trans_eq (by rw [FMS.rank_bot, mul_zero]))
end Lift
/-- 用线性估计证明 rank (X.algIndepEqZero P S) ≤ 1。 -/
private theorem oneBound_117 (X : MatZeroLocus p Ω j κ) (P : BindD) (S : Ω.Sub Unit) : rank (X.algIndepEqZero P S) ≤ 1 := by
  have top : rank (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.hCellEqTop, ← subCardEq, X.C.hCellEqReal _ .univ, X.law, probReal_univ]
  have h₁ : rank (S ⊓ X.M P) ≤ rank (⊤ : Ω.Sub Unit) := strictrank.monotone le_top
  have h₂ : 0 ≤ rank (S ⊓ X.smMat5 P) := ENNReal.toReal_nonneg
  rw [SumPoly.rkBdE]
  linarith
/-- 求出 degNeEval (eval3 T) 0 ω 的等价表达式。 -/ private theorem sumEq_180 (T : Finset B) (ω : srA B) : degNeEval (eval3 T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [WittGeo.degNeEval, WittGeo.eval3, apply_ite ((↑) : ℝ≥0 → ℝ), ite_mul]
section Window
variable {X : MatZeroLocus p Ω j κ} {P : BindD} {D c s : ℕ} {η : ℝ} {w : SubRead (X.FlipH P) j (c + 1)} (g : LiftSubLiftInfCellData w s η)
  (hw : ∀ H : Set (B → ℕ), w.G.midFldGt H = X.algIndepEqZero P (X.C.cell {ω | ∃ h ∈ H, ∀ β, MatZeroLocus.mvPEqZero (p := p) P D ω β = h β}))
omit [DecidableEq B] [Fact p.Prime] in
/-- 改写后证明差的比较关系。 -/ private theorem measurableSetBound (d : B → ℕ) :
    MeasurableSet (P.srCl ∩ {ω : srA B | ∀ β, |P.y ω β - WittGeo.comapA p j D d β| ≤ 2}) := by
  refine P.msSetSr2.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le (((measurable_pi_apply β).comp P.msSr).sub_const _).abs measurable_const
include hw
/-- 给出 w.G.midFldGt H 的上界。 -/ private theorem cellBound_4 {H : Set (B → ℕ)} {F : Set (srA B)} (hF : MeasurableSet F)
    (h : subringAux_68 p P D H ∩ P.srCl ⊆ F) : w.G.midFldGt H ≤ X.algIndepEqZero P (X.C.cell F) :=
  (hw H).trans_le (cellBd2 X P (measurableSetSubring_10 P D H) hF h)
/-- 给出 g.a.G.midFldGt {d} 的上界。 -/ private theorem maxBound_3 (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.midFldGt {d} ≤ g.lift (X.algIndepEqZero P (X.C.cell (P.srCl ∩ {ω | ∀ β, |P.y ω β - WittGeo.comapA p j D d β| ≤ 2}))) := by
  refine (g.liftBd d).trans (monotoneLift g (cellBound_4 hw (measurableSetBound d) ?_))
  rintro ω ⟨⟨h, hh, e⟩, hω⟩
  exact ⟨hω, fun β => oneLeCastOut P hs (e β) (hh β)⟩
/-- 给出 g.lift (X.algIndepEqZero P (X.C.cell E)) 的上界。 -/
private theorem liftLeSub (hs : s ≤ p ^ D) (E : Set (srA B)) (hE : MeasurableSet E) : g.lift (X.algIndepEqZero P (X.C.cell E)) ≤
    g.a.G.midFldGt {d | ∃ ω ∈ E ∩ P.srCl, ∀ β, |P.y ω β - WittGeo.comapA p j D d β| ≤ 2} := by
  have cover : X.algIndepEqZero P (X.C.cell E) ≤ w.G.midFldGt {h | ∃ ω ∈ E ∩ P.srCl, ∀ β, MatZeroLocus.mvPEqZero (p := p) P D ω β = h β} := by
    rw [hw]
    refine cellBd2 X P hE (measurableSetSubring_10 (B := B) P D _) fun ω hω => ?_
    obtain ⟨h, -, e⟩ := subringMembership_88 (p := p) P D hω.2
    exact ⟨h, ⟨ω, hω, e⟩, e⟩
  refine (monotoneLift g cover).trans ((g.liftLePow _).trans (g.a.G.sSubLe ?_))
  rintro d ⟨h, ⟨ω, hω, e⟩, hd⟩ -
  exact ⟨ω, hω, fun β => oneLeCastOut P hs (e β) (hd β)⟩
/-- 用反证法证明 WittGeo.comapA p j D d β ≤ P.R + P.Δ + 2。 -/ private theorem addBound_510 (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) :
    WittGeo.comapA p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra! hβ
  have empty : P.srCl ∩ {ω : srA B | ∀ β, |P.y ω β - WittGeo.comapA p j D d β| ≤ 2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω ⟨hω, opTgt⟩ => ?_
    have h₁ := (abs_le.1 (opTgt β)).1
    have h₂ := (hω.1 β).1
    simp only [BindD.y, morGt] at h₁ h₂
    linarith [(hω.2 β).2]
  have := maxBound_3 g hw hs d
  rw [empty, X.C.cellEqBot, MatZeroLocus.algIndepEqZero, bot5, liftEqSucc g, le_bot_iff, WittGeo.SASupp.midFldGt, WittGeo.SASupp.inlEqSingleEq,
    ComplUnion.subIff8] at this
  exact hd this
/-- 以 g.lift (X.algIndepEqZero P (Y a)) 为上界。 -/ private theorem idealSpanLeLift_4 (u : SACell X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.algIndepEqZero P S).sub3 (w.U ξ).1 = X.algIndepEqZero P (S.sub3 (u.U ξ).1))
    (x : WCP.Pt p B (midCl p)) {T : Finset B} (hT : T.Nonempty) {Y : ℝ → Ω.Sub Unit}
    (hY : ∀ a, (X.Y 0 (eval3 T) 0 a).sub3 (u.U x).1 ≤ Y (a - c / (p : ℝ) ^ D))
    (d : B → ℕ) (a : ℝ) (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - WittGeo.comapA p j D d β)) :
    (g.a.G.midFldGt {d}).sub3 (idealSpan g.a.T x) ≤ g.lift (X.algIndepEqZero P (Y a)) := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hc' : (c : ℝ) + 2 ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  have hM : MeasurableSet (P.sr28 : Set (srA B)) := P.msSetSr
  have hL : MeasurableSet {ω : srA B | a + c / (p : ℝ) ^ D ≤ degNeEval (eval3 T) 0 ω} := measurableSet_le measurable_const (ms4 _ _)
  have cover : w.G.midFldGt {h | ∀ β, h β * p ^ j β ≤ d β + (c + 1) * p ^ j β} ≤ X.algIndepEqZero P (X.M P ⊓ X.Y 0 (eval3 T) 0 (a + c / (p : ℝ) ^ D)) := by
    have cut : X.M P ⊓ X.Y 0 (eval3 T) 0 (a + c / (p : ℝ) ^ D) = X.C.cell (P.sr28 ∩ {ω | a + c / (p : ℝ) ^ D ≤ degNeEval (eval3 T) 0 ω}) := by
      rw [X.one7]
      exact (X.C.hCellE _ _ hM hL).symm
    rw [cut]
    refine cellBound_4 hw (hM.inter hL) ?_
    rintro ω ⟨⟨h, hh, e⟩, hω⟩
    refine ⟨fun β => ⟨(hω.1 β).1, (hω.2 β).1⟩, ?_⟩
    have hz : ∀ β, P.A + P.Δ - 3 - WittGeo.comapA p j D d β + 1 ≤ (ω β).1 := fun β => by
      have h₁ := (abs_lt.1 (castSubCastNatCast P D (e β))).2
      have h₂ := powBoundAux_448 (j := j) D (hh β)
      have h₃ : P.y ω β ≤ WittGeo.comapA p j D d β + 1 := le_of_mul_le_mul_right (by push_cast at h₂; nlinarith) hq
      simp only [BindD.y] at h₃
      linarith
    have sum := Finset.sum_le_sum fun β (_ : β ∈ T) => hz β
    have card : (1 : ℝ) ≤ T.card := Nat.one_le_cast.2 hT.card_pos
    have small : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one hq).2 (by linarith)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at sum
    rw [Set.mem_ofPred_eq, sumEq_180]
    linarith
  refine (g.move _ d).trans (monotoneLift g ((ComplUnion.monotoneLLe _ cover).trans ?_))
  rw [hU _ _ inf_le_left]
  refine (sub31 _ Unit).mono ((ComplUnion.monotoneLLe _ inf_le_right).trans ((hY _).trans_eq ?_))
  rw [add_sub_cancel_right]
/-- 改写后证明g.a.G.midFldGt的比较关系。 -/ private theorem idealSpanLeLift_3 (u : SACell X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.algIndepEqZero P S).sub3 (w.U ξ).1 = X.algIndepEqZero P (S.sub3 (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ) (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - WittGeo.comapA p j D d β)) :
    (g.a.G.midFldGt {d}).sub3 (idealSpan g.a.T (WCP.wittVec2 p (midCl p) z)) ≤ g.lift (X.algIndepEqZero P (X.Y z (eval3 T) 0 a)) := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have : X.Y z (eval3 ∅) 0 a = ⊤ := by
      rw [X.fix z _ _ a fun β => by simp [eval3], X.one7, ← X.C.hCellEqTop]
      exact congrArg _ (Set.eq_univ_of_forall fun ω => by simpa [sumEq_180] using ha)
    rw [this, MatZeroLocus.algIndepEqZero, top6, g.lift_top]
    exact le_top
  exact idealSpanLeLift_4 g hw u hc hU _ hT (u.pt z T) d a ha
end Window
end PrimeSubfieldCond_20
open PrimeSubfieldCond_20 in
/-- 逐步推得条件 PrimeSubfieldCond_20。 -/ theorem mulPosIffOfPosLeftPos : PrimeSubfieldCond_20 := by
  intro p _ B _ _ j Ω κ X P hP c
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left hP.ε_pos).1 (by linarith [hP.facBd])
  have hη : 0 < P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B) := by
    have := hP.ε_pos
    have := hP.r_pos
    positivity
  obtain ⟨s, hs⟩ := existsOutPrime_2 (p := p) j (c + 1) hη
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop (c + 2)] with D boundedDegree_140 hComputableGt u
  have pow : D ≤ p ^ D := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  obtain ⟨w, hw, hU⟩ := prLeIcc u P
  obtain ⟨g⟩ := hs _ w
  refine ⟨{
    N := g.N
    a := g.a
    lift S := g.lift (X.algIndepEqZero P S)
    mono := (monotoneLift g).comp (sub31 (X.diffSubsetLe P) Unit).mono
    lift_inf S S' h := by rw [← g.lift_inf, MatZeroLocus.algIndepEqZero, leInfSubmSysEq _ ((Sub.nId _).trans_le h)]
    hLiftEq S := congrArg g.lift (SumPoly.leInfLeLeftEq _ S)
    lift_top := by rw [MatZeroLocus.algIndepEqZero, top6, g.lift_top]
    hLiftBound S := (SumPoly.rkBdE _ S).ge.trans (g.hLiftBound _)
    logLePow S := by
      rw [← SumPoly.rkBdE (X.diffSubsetLe P)]
      refine (g.logLePow _).trans ?_
      nlinarith [oneBound_117 X P S]
    top := addBound_510 g hw (boundedDegree_140.trans pow)
    liftBound_2 := maxBound_3 g hw (boundedDegree_140.trans pow)
    liftLeComap := liftLeSub g hw (boundedDegree_140.trans pow)
    move := idealSpanLeLift_3 g hw u (hComputableGt.trans pow) hU }, ?_⟩
  intro x T Y hT hY d a ha
  exact idealSpanLeLift_4 g hw u (hComputableGt.trans pow) hU x hT hY d a ha
end Arithmetic.AllDegreesForm
end
end

section -- P.M81070
namespace Arithmetic.AllDegreesForm.CMProps.MatAlg
/-- 由 mulPosIffOfPosLeftPos 推出 PrimeSubfieldCond_20。 -/ theorem mulPosIffOfPosLeftPos : PrimeSubfieldCond_20 := Arithmetic.AllDegreesForm.mulPosIffOfPosLeftPos
end Arithmetic.AllDegreesForm.CMProps.MatAlg
end

section -- P.M64578
open Filter Topology
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo APF.PPM.WCP Arithmetic.E.ConstantFamily Arithmetic.AllDegreesForm
open APF.ResGeo (ResGG)
section TruncCarrier
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
/-- 给出 matrixMatrix_11 的逐点定义。 -/
def matrixMatrix_11 (dep : ι → ℕ) (y : ι → WittVectorSubfieldCarrier p) : Matrix (G.mat2 dep) (G.mat2 dep) (WittVectorSubfieldCarrier p) :=
  Matrix.of (G.rkE dep y fun a => Pi.single a 1)
/-- 以 fun a => Pi.single a 1 定义此量。 -/ def matrixDep_12 (dep : ι → ℕ) : G.mat2 dep → G.mat2 dep → WittVectorSubfieldCarrier p := fun a => Pi.single a 1
end TruncCarrier
/-- 要求 IsFrame (matrixMatrix_11 dep y) 等条件。 -/
def PrimeNeZeroCond_67 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] {ι A : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (y : ι → WittVectorSubfieldCarrier p) (w : G.mat2 dep → A → WittVectorSubfieldCarrier p),
    IsFrame (matrixMatrix_11 dep y) ∧ Matrix.of (G.rkE dep y w) = matrixMatrix_11 dep y * Matrix.of w
/-- 规定极限所需满足的全称条件。 -/ def SubmodTendstoCond_2 : Prop := ∀ {α L : Type} [CRL L] (x : sm6 α) (f : α → L2F L) (b : α → ℝ),
  Tendsto (fun ε => RLat.val (x.eval fun a => (f a).step (b a - ε))) (𝓝[>] 0)
    (𝓝 (RLat.val (x.eval fun a => (f a).step (b a))))
/-- 规定 RLat.val (x.eval fun a => (f a).step (b a)) 的等价表达式。 -/ def SubmodLatticeHomCond : Prop := ∀ {α L : Type} [CRL L] (x : sm6 α) (f g : α → L2F L) (b : α → ℝ),
  (∀ ε > 0, ∃ Θ : LatticeHom L L, (∀ u, RLat.val (Θ u) = RLat.val u) ∧
    x.ForAllA fun a => ∀ c, Θ ((f a).step c) ≤ (g a).step (c - ε) ∧ (g a).step c ≤ Θ ((f a).step (c - ε))) →
  RLat.val (x.eval fun a => (f a).step (b a)) = RLat.val (x.eval fun a => (g a).step (b a))
/-- 要求 ZMod (p ^ n), LocU (fun ω α => E α ω) 等条件。 -/ def PrimeNeZeroCond_80 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (n : ℕ) (ζ : BotCases W n)
  (ξ : SubmodZModCarrier W n) (κ : ℝ) (l : ℝ≥0) {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
  (dep : ι → ℕ) (Z : A → MSS → ZMod (p ^ n)) (w : G.mat2 dep → A → WittVectorSubfieldCarrier p) (σ : ℝ) (x : sm6 (G.DepTight dep (ι → WittVectorSubfieldCarrier p))),
    ModuleRealization ζ ξ κ l → LocU (fun ω α => Z α ω) → IsFrame (Matrix.of w) → ∃ E : G.mat2 dep → MSS → ZMod (p ^ n), LocU (fun ω α => E α ω) ∧
      RLat.val (x.eval (subAux_29 ξ Z w σ)) = RLat.val (x.eval (subAux_29 ξ E (matrixDep_12 dep) σ))
/-- 规定维特向量所需满足的全称条件。 -/ def PrimeNeZeroCond_73 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (n : ℕ) (ζ : BotCases W n)
  (ξ : SubmodZModCarrier W n) (κ : ℝ) (l : ℝ≥0) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (E E' : G.mat2 dep → MSS → ZMod (p ^ n)) (σ : ℝ) (x : sm6 (G.DepTight dep (ι → WittVectorSubfieldCarrier p))),
    ModuleRealization ζ ξ κ l → LocU (fun ω α => E α ω) → LocU (fun ω α => E' α ω) →
    RLat.val (x.eval (subAux_29 ξ E (matrixDep_12 dep) σ)) = RLat.val (x.eval (subAux_29 ξ E' (matrixDep_12 dep) σ))
end Arithmetic.AllDegreesForm.CMProps
end
end

section -- P.M08118
open Filter Topology
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps
open APF APF.PPM
/-- 用归纳法证明 x.eval g ≤ x.eval h。 -/ private theorem evalBd7 {α : Type} {L : Type*} [Lattice L] {g h : α → L} (hgh : ∀ a, g a ≤ h a)
    (x : sm6 α) : x.eval g ≤ x.eval h := by
  induction x with
  | atom a => exact hgh a
  | sup x y hx hy => exact sup_le_sup hx hy
  | inf x y hx hy => exact inf_le_inf hx hy
/-- 给出 val (a ⊔ a') - val (b ⊔ b') 的上界。 -/ private theorem subLeAdd_21 {L : Type*} [Lattice L] [RLat L] {a b a' b' : L} (h : b ≤ a) (h' : b' ≤ a') :
    val (a ⊔ a') - val (b ⊔ b') ≤ (val a - val b) + (val a' - val b') := by
  have := RLat.strictMonotoneLe (inf_le_inf h h')
  linarith [RLat.val_sup_add_val_inf a a', RLat.val_sup_add_val_inf b b']
/-- 给出 val (a ⊓ a') - val (b ⊓ b') 的上界。 -/ private theorem subLeAdd {L : Type*} [Lattice L] [RLat L] {a b a' b' : L} (h : b ≤ a) (h' : b' ≤ a') :
    val (a ⊓ a') - val (b ⊓ b') ≤ (val a - val b) + (val a' - val b') := by
  have := RLat.strictMonotoneLe (sup_le_sup h h')
  linarith [RLat.val_sup_add_val_inf a a', RLat.val_sup_add_val_inf b b']
/-- 用线性估计证明极限的等式。 -/ private theorem tendstoGt_40 {L : Type*} [Lattice L] [RLat L] (op : L → L → L)
    (mono : ∀ {a b a' b' : L}, b ≤ a → b' ≤ a' → op b b' ≤ op a a')
    (bound : ∀ {a b a' b' : L}, b ≤ a → b' ≤ a' → val (op a a') - val (op b b') ≤ (val a - val b) + (val a' - val b'))
    {u v : ℝ → L} {u₀ v₀ : L} (minimalPeriodA : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u₀ ≤ u ε) (hv₀ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), v₀ ≤ v ε)
    (hu : Tendsto (fun ε => val (u ε)) (𝓝[>] 0) (𝓝 (val u₀)))
    (hvAux : Tendsto (fun ε => val (v ε)) (𝓝[>] 0) (𝓝 (val v₀))) : Tendsto (fun ε => val (op (u ε) (v ε))) (𝓝[>] 0) (𝓝 (val (op u₀ v₀))) := by
  have hupAux := (tendsto_const_nhds (x := val (op u₀ v₀))).add ((hu.sub_const (val u₀)).add (hvAux.sub_const (val v₀)))
  simp only [sub_self, add_zero] at hupAux
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupAux ?_ ?_
  · filter_upwards [minimalPeriodA, hv₀] with ε h h' using RLat.strictMonotoneLe (mono h h')
  · filter_upwards [minimalPeriodA, hv₀] with ε h h'
    linarith [bound h h']
/-- 用线性估计证明极限的等式。 -/ private theorem tendstoGtStep_16 {L : Type*} [CRL L] (y : L2F L) (c : ℝ) :
    Tendsto (fun ε => val (y.step (c - ε))) (𝓝[>] 0) (𝓝 (val (y.step c))) := by
  have : Nonempty (Set.Iio c) := ⟨⟨c - 1, by simp⟩⟩
  have hIsGLBEqBy : IsGLB (Set.range fun b : Set.Iio c => val (y.step b)) (val (y.step c)) := by
    have h := CRL.isGLBGt (y.anti.comp_monotone (fun _ _ h => h : Monotone ((↑) : Set.Iio c → ℝ))).directed_ge
    rwa [Function.comp_def, iInf_subtype'', ← y.left c] at h
  refine tendsto_order.2 ⟨fun a' ha' => ?_, fun a' ha' => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact ha'.trans_le (RLat.strictMonotoneLe (y.anti (by linarith)))
  · obtain ⟨_, ⟨⟨b, hb⟩, rfl⟩, -, hlt⟩ := hIsGLBEqBy.exists_between ha'
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (Set.mem_Iio.1 hb))] with ε hε
    exact (RLat.strictMonotoneLe (y.anti (show b ≤ c - ε by linarith [hε.2]))).trans_lt hlt
/-- 用归纳法证明条件 SubmodTendstoCond_2。 -/ theorem lowEval : SubmodTendstoCond_2 := by
  intro α L _ x f b
  have low : ∀ z : sm6 α, ∀ᶠ ε in 𝓝[>] (0 : ℝ), z.eval (fun a => (f a).step (b a)) ≤ z.eval (fun a => (f a).step (b a - ε)) := fun z => by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact evalBd7 (fun a => (f a).anti (by linarith)) z
  induction x with
  | atom a => exact tendstoGtStep_16 (f a) (b a)
  | sup x y hx hy => exact tendstoGt_40 (· ⊔ ·) sup_le_sup subLeAdd_21 (low x) (low y) hx hy
  | inf x y hx hy => exact tendstoGt_40 (· ⊓ ·) inf_le_inf subLeAdd (low x) (low y) hx hy
end Arithmetic.AllDegreesForm.CMProps
end
end

section -- P.M95158
open Filter Topology
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps
open APF APF.PPM
namespace SubmodLatticeHomCond
variable {α L : Type} [CRL L]
/-- 用归纳法证明 Θ (x.eval s) = x.eval fun a => Θ (s a)。 -/ theorem evalEq_298 (Θ : LatticeHom L L) (s : α → L) (x : sm6 α) :
    Θ (x.eval s) = x.eval fun a => Θ (s a) := by
  induction x with
  | atom a => simp [sm6.eval]
  | sup x y hx hy => simp [sm6.eval, hx, hy]
  | inf x y hx hy => simp [sm6.eval, hx, hy]
/-- 用归纳法证明 x.eval s ≤ x.eval t。 -/ theorem evalBoundAux_24 {s t : α → L} (x : sm6 α) (h : x.ForAllA fun a => s a ≤ t a) : x.eval s ≤ x.eval t := by
  induction x with
  | atom a => simpa [sm6.eval, sm6.ForAllA] using h
  | sup x y hx hy =>
    simp only [sm6.ForAllA] at h
    simpa [sm6.eval] using sup_le_sup (hx h.1) (hy h.2)
  | inf x y hx hy =>
    simp only [sm6.ForAllA] at h
    simpa [sm6.eval] using inf_le_inf (hx h.1) (hy h.2)
/-- 用归纳法证明 x.ForAllA q。 -/ theorem forAllData_15 {p q : α → Prop} (x : sm6 α) (h : x.ForAllA p) (hpq : ∀ a, p a → q a) : x.ForAllA q := by
  induction x with
  | atom a => simpa [sm6.ForAllA] using hpq a (by simpa [sm6.ForAllA] using h)
  | sup x y hx hy =>
    simp only [sm6.ForAllA] at h ⊢
    exact ⟨hx h.1, hy h.2⟩
  | inf x y hx hy =>
    simp only [sm6.ForAllA] at h ⊢
    exact ⟨hx h.1, hy h.2⟩
end SubmodLatticeHomCond
open SubmodLatticeHomCond in
/-- 由双向不等式得到条件 SubmodLatticeHomCond。 -/ theorem keyEval_2 (h : SubmodTendstoCond_2) : SubmodLatticeHomCond := by
  intro α L _ x f g b hΘ
  have key : ∀ (f g : α → L2F L), (∀ ε > 0, RLat.val (x.eval fun a => (g a).step (b a)) ≤ RLat.val (x.eval fun a => (f a).step (b a - ε))) →
      RLat.val (x.eval fun a => (g a).step (b a)) ≤ RLat.val (x.eval fun a => (f a).step (b a)) :=
    fun f g hfg => ge_of_tendsto (h x f b) (eventually_of_mem self_mem_nhdsWithin hfg)
  refine le_antisymm (key g f fun ε hε => ?_) (key f g fun ε hε => ?_)
  · obtain ⟨Θ, hvalAux, hallAux⟩ := hΘ ε hε
    have hle : (x.eval fun a => Θ ((f a).step (b a))) ≤ x.eval fun a => (g a).step (b a - ε) :=
      evalBoundAux_24 x (forAllData_15 x hallAux fun a ha => (ha (b a)).1)
    rw [← hvalAux, evalEq_298]
    exact RLat.strict.monotone hle
  · obtain ⟨Θ, hvalAux, hallAux⟩ := hΘ ε hε
    have hle : (x.eval fun a => (g a).step (b a)) ≤ Θ (x.eval fun a => (f a).step (b a - ε)) := by
      rw [evalEq_298]
      exact evalBoundAux_24 x (forAllData_15 x hallAux fun a ha => (ha (b a)).2)
    exact (RLat.strict.monotone hle).trans_eq (hvalAux _)
end Arithmetic.AllDegreesForm.CMProps
end
end

section -- P.M15524
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps
open APF APF.PPM Arithmetic.AllDegreesForm
namespace PrimeNeZeroCond_80
/-- 用sm6定义 isomRel。 -/ def isomRel {α : Type} : sm6 α → List α
  | .atom a => [a]
  | .sup x y => isomRel x ++ isomRel y
  | .inf x y => isomRel x ++ isomRel y
/-- 用归纳法证明 x.ForAllA (· ∈ isomRel x)。 -/ theorem forAllDataMembership {α : Type} (x : sm6 α) : x.ForAllA (· ∈ isomRel x) := by
  induction x with
  | atom a => exact List.mem_singleton_self a
  | sup x y ih ih' =>
    exact ⟨ih.mono fun _ h => List.mem_append_left _ h, ih'.mono fun _ h => List.mem_append_right _ h⟩
  | inf x y ih ih' =>
    exact ⟨ih.mono fun _ h => List.mem_append_left _ h, ih'.mono fun _ h => List.mem_append_right _ h⟩
end PrimeNeZeroCond_80
open PrimeNeZeroCond_80 in
/-- 改写后证明条件 PrimeNeZeroCond_80。 -/ theorem depTransport (h₁ : PrimeNeZeroCond_67) (h₂ : SubmodLatticeHomCond) : PrimeNeZeroCond_80 := by
  intro p _ _ W n ζ ξ κ l ι A _ _ _ _ dep Z w σ x hc hZImpl hw
  obtain ⟨E, hE, opTgt⟩ := hc.transport (τ := fun _ : Fin (isomRel x).length => G.mat2 dep) Z (Matrix.of w)
    (fun i => matrixMatrix_11 dep ((isomRel x).get i).y)
    (fun i => G.wt dep ((isomRel x).get i).s ((isomRel x).get i).t) hZImpl hw fun i => (h₁ p dep _ w).1
  refine ⟨E, hE, (h₂ x (fun a => ξ E (matrixMatrix_11 dep a.y) (G.wt dep a.s a.t))
    (fun a => ξ Z (Matrix.of (G.rkE dep a.y w)) (G.wt dep a.s a.t)) (fun a => a.β * σ) ?_).symm⟩
  intro ε hε
  obtain ⟨Φ, -, hΦ, -, -, hn⟩ := opTgt ε hε
  refine ⟨(Φ.app Unit : _), fun u => hΦ Unit u, (forAllDataMembership x).mono fun a ha c => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  have hi := hn i
  rw [← (h₁ p dep ((isomRel x).get i).y w).2] at hi
  exact ⟨hi.1 c, hi.2 c⟩
end Arithmetic.AllDegreesForm.CMProps
end
end

section -- P.M00639
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo APF.PPM.WCP Arithmetic.E.ConstantFamily Arithmetic.AllDegreesForm
/-- 用归纳法证明 (x.eval fun a => T (f a)) = T (x.eval f)。 -/ private theorem evalEq_480 {L L' α : Type} [Lattice L] [Lattice L'] (T : L → L')
    (hsup : ∀ a b, T (a ⊔ b) = T a ⊔ T b) (hinf : ∀ a b, T (a ⊓ b) = T a ⊓ T b) (f : α → L) (x : sm6 α) : (x.eval fun a => T (f a)) = T (x.eval f) := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => simp only [sm6.eval, ih, ih', hsup]
  | inf x y ih ih' => simp only [sm6.eval, ih, ih', hinf]
/-- 逐点验证条件 PrimeNeZeroCond_73。 -/ theorem depHE (h : PrimeNeZeroCond_67) : PrimeNeZeroCond_73 := by
  intro p _ _ W n ζ ξ κ l ι _ _ dep E E' σ x hc hE hEImpl
  obtain ⟨g, hg⟩ := ResGeo.LevelLift.algNumsEqConj hE hEImpl
  have hLocEq_60 : (fun α => moveVar g (E α)) = E' := funext fun α => funext fun ω => congrFun (congrFun hg ω) α
  have atom : ∀ a : G.DepTight dep (ι → WittVectorSubfieldCarrier p), subAux_29 ξ E' (matrixDep_12 dep) σ a =
      (W.act.hom g).app Unit (subAux_29 ξ E (matrixDep_12 dep) σ a) := by
    intro a
    have frame : IsFrame (Matrix.of (G.rkE dep a.y (matrixDep_12 dep))) := (h p dep a.y (matrixDep_12 dep)).1
    simp only [subAux_29]
    rw [← hLocEq_60, ← hc.matNeZero.zMod_5 E _ _ g hE frame]
    rfl
  have word : x.eval (subAux_29 ξ E' (matrixDep_12 dep) σ) = (W.act.hom g).app Unit (x.eval (subAux_29 ξ E (matrixDep_12 dep) σ)) := by
    rw [← evalEq_480 _ (map_sup _) (map_inf _)]
    exact congrArg (fun f => x.eval f) (funext atom)
  rw [word]
  exact (W.rank_act g Unit _).symm
end Arithmetic.AllDegreesForm.CMProps
end
end

section -- P.M04279
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps
open APF Arithmetic.AllDegreesForm
namespace PrimeNeZeroCond_67
variable {p : ℕ} [Fact p.Prime] {ι A : Type} [Fintype ι] [DecidableEq ι]
/-- 求出 Matrix.of (G.rkE dep y w) 的等价表达式。 -/
theorem matrixEqDep (dep : ι → ℕ) (y : ι → WittVectorSubfieldCarrier p) (w : G.mat2 dep → A → WittVectorSubfieldCarrier p) :
    Matrix.of (G.rkE dep y w) = matrixMatrix_11 dep y * Matrix.of w := by
  ext ⟨β, b⟩ a
  cases b <;>
    simp [G.rkE, matrixMatrix_11, Matrix.mul_apply, Pi.single_apply, add_mul, Finset.sum_add_distrib]
/-- 利用外延性证明矩阵的等式。 -/ theorem depEqOne_3 (dep : ι → ℕ) (y : ι → WittVectorSubfieldCarrier p) : matrixMatrix_11 dep y * matrixMatrix_11 dep (-y) = 1 := by
  refine (matrixEqDep dep y (matrixMatrix_11 dep (-y))).symm.trans ?_
  ext ⟨β, b⟩ a
  cases b <;> simp [G.rkE, matrixMatrix_11, Matrix.one_apply, Pi.single_apply, eq_comm]
end PrimeNeZeroCond_67
/-- 改写后证明条件 PrimeNeZeroCond_67。 -/ theorem matrixAux_226 : PrimeNeZeroCond_67 := by
  intro p _ _ ι A _ _ dep y w
  refine ⟨?_, PrimeNeZeroCond_67.matrixEqDep dep y w⟩
  set N := (matrixMatrix_11 dep y).map (WittVector.constantCoeff (p := p) (R := ResGeo.PFC p)) with hN
  have hinv : N * (matrixMatrix_11 dep (-y)).map WittVector.constantCoeff = 1 := by
    rw [hN, ← Matrix.map_mul, PrimeNeZeroCond_67.depEqOne_3, Matrix.map_one _ (map_zero _) (map_one _)]
  have := invertibleOfRightInverse N _ hinv
  exact Matrix.linearIndependent_rows_of_invertible N
end Arithmetic.AllDegreesForm.CMProps
end
end

section -- P.M16548
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps
/-- 改写后证明条件 PrimeNeZeroCond_58。 -/ theorem depHZ (h₁ : PrimeNeZeroCond_80) (h₂ : PrimeNeZeroCond_73) : PrimeNeZeroCond_58 := by
  intro p _ _ W n ζ ξ κ σ l ι A A' _ _ _ _ _ _ dep Z w Z' w' x hc hZImpl hw hZ' hw'
  obtain ⟨E, hE, e₁⟩ := h₁ p W n ζ ξ κ l dep Z w σ x hc hZImpl hw
  obtain ⟨E', hEImpl, e₂⟩ := h₁ p W n ζ ξ κ l dep Z' w' σ x hc hZ' hw'
  rw [e₁, e₂]
  exact h₂ p W n ζ ξ κ l dep E E' σ x hc hE hEImpl
end Arithmetic.AllDegreesForm.CMProps
end
end

section -- P.M40226
namespace Arithmetic.AllDegreesForm.CMProps
/-- 由 depHZ 推出 PrimeNeZeroCond_58。 -/ theorem depHZDepTransport : PrimeNeZeroCond_58 :=
  depHZ (depTransport matrixAux_226 (keyEval_2 lowEval)) (depHE matrixAux_226)
end Arithmetic.AllDegreesForm.CMProps
end

section -- P.M82408
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.PPM APF.PPM.WittGeo APF.PPM.WCP Arithmetic.E.ConstantFamily
open FMS
namespace DepDepCondCond_5
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
/-- 逐步推得最大值的比较关系。 -/
theorem subDepLeMax (depAux_146 : DepDepCondCond_8) (depAux_144 : DepDepCondCond_2) (depAux_143 : DepDepCondCond_3) (S : SrCan dep) (hS : S.P.ε ≤ 1)
    {C₀ : ℝ} {t : inrE dep → ℕ} (ht : S.GeneralPositionA t C₀) {Z : S.Ω.Sub Unit}
    {b : Submodule (midCl S.p) (DualCarrier S.p dep (midCl S.p) S.P.N)} (pair : ExpAlgebraMapCond S Z b) : (S.X.psIdl S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧
      RLat.rkDist (S.existsAlgIndepOnInjective t Z) (S.subDep t b) ≤ max (maxAux_22 (sgEval dep) C₀) (maxAux_37 (sgEval dep) C₀) * S.P.ε * S.X.analyticAtA S.P := by
  rcases pair with ⟨y, T, Y, θ, hT, hY, rfl, rfl⟩ | pair
  · exact ⟨⟨le_sup_right, sup_le inf_le_left S.interSubsetLeftEventuallyLELe⟩,
      (depAux_146 dep C₀ S hS t ht y T Y θ hT hY).trans (analyticAtBound_2 S (le_max_left _ _))⟩
  · exact subDepLeMax_2 depAux_144 depAux_143 dep C₀ S hS t ht Z b pair
end DepDepCondCond_5
/-- 逐步推得条件 ComparisonConstantDiagonalCond_2。 -/ theorem depMax_3 : ComparisonConstantDiagonalCond_2 := by
  intro depAux_141 depAux_146 depAux_144 depAux_143 depAux_140 encardBound_21 ι _ _ dep S hS α Z b x y hx hy
  have hD : maxAux_15 (sgEval dep) = 6 * max (max (max (maxAux_22 (sgEval dep) (coeffEqF (sgEval dep))) (maxAux_37 (sgEval dep) (coeffEqF (sgEval dep))))
      (maxAux_28 (sgEval dep) (coeffEqF (sgEval dep)))) (maxAux_30 (sgEval dep) (coeffEqF (sgEval dep))) := rfl
  show _ ≤ maxAux_15 (sgEval dep) * (saMvP2 x + saMvP2 y) * S.P.ε * S.X.analyticAtA S.P
  rw [hD]
  set C := max (max (max (maxAux_22 (sgEval dep) (coeffEqF (sgEval dep))) (maxAux_37 (sgEval dep) (coeffEqF (sgEval dep))))
      (maxAux_28 (sgEval dep) (coeffEqF (sgEval dep)))) (maxAux_30 (sgEval dep) (coeffEqF (sgEval dep)))
  obtain ⟨t, ht⟩ := depAux_141 dep S hS
  have encodeBd : ∀ a, ExpAlgebraMapCond S (Z a) (b a) → (S.X.psIdl S.P ≤ Z a ∧ Z a ≤ S.X.M S.P) ∧
      RLat.rkDist (S.existsAlgIndepOnInjective t (Z a)) (S.subDep t (b a)) ≤ C * S.P.ε * S.X.analyticAtA S.P := fun a pa =>
    have opTgt := DepDepCondCond_5.subDepLeMax depAux_146 depAux_144 depAux_143 S hS ht pa
    ⟨opTgt.1, opTgt.2.trans (analyticAtBound_2 S (le_max_of_le_left (le_max_of_le_left le_rfl)))⟩
  have addBd58 : ∀ Z', S.X.psIdl S.P ≤ Z' → Z' ≤ S.X.M S.P →
      |rank (S.existsAlgIndepOnInjective t Z') - (rank Z' - rank (S.X.psIdl S.P))| ≤ C * S.P.ε * S.X.analyticAtA S.P := fun Z' low high =>
    (depAux_140 dep _ S hS t ht Z' low high).trans (analyticAtBound_2 S (le_max_of_le_left (le_max_right _ _)))
  have mass := (encardBound_21 dep _ S hS t ht).trans (analyticAtBound_2 S (le_max_right _ _) : _ ≤ C * S.P.ε * S.X.analyticAtA S.P)
  have unifEqRoot := relEval (f := S.existsAlgIndepOnInjective t) (b := fun a => S.subDep t (b a)) (fun Z _ => S.liftInfMatrixDepEq t Z) addBd58
    (hx.mono fun a => encodeBd a) (hy.mono fun a => encodeBd a)
  have finrankDim_2 := analyticAtFinrank_2 S t (x.eval b) (y.eval b) mass
  have err : 0 ≤ C * S.P.ε * S.X.analyticAtA S.P := (abs_nonneg _).trans finrankDim_2
  have size : (1 : ℝ) ≤ saMvP2 x + saMvP2 y := by exact_mod_cast (oneBd17 x).trans (Nat.le_add_right ..)
  rw [S.relEqEval] at unifEqRoot
  calc _ ≤ _ := abs_sub_le _ (relativeFinrank (x.eval b) (y.eval b) * rank (S.oneLeVal t)) _
    _ ≤ 5 * (saMvP2 x + saMvP2 y) * (C * S.P.ε * S.X.analyticAtA S.P) + (saMvP2 x + saMvP2 y) * (C * S.P.ε * S.X.analyticAtA S.P) :=
      (add_le_add) unifEqRoot (finrankDim_2.trans (le_mul_of_one_le_left err size))
    _ = _ := by ring
end Arithmetic.AllDegreesForm
end
end

section -- P.M51129
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.Frames
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)
namespace SubmodZModCond_22
variable {p : ℕ} [Fact p.Prime]
/-- 证明 dist (e • x) (e • y) = dist x y。 -/ theorem distEq_101 {L : Type*} [CRL L] (e : APF.PPM.sg17 L) (x y : L2F L) :
    dist (e • x) (e • y) = dist x y := L2F.dist50 _ _ _ (APF.PPM.sg17.mat9 e x y)
/-- 给出 matrixAux_420 的逐点定义。 -/ def matrixAux_420 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (l : A) (d : ℤ) : Matrix Unit (A ⊕ B) ℤ :=
  Matrix.of fun _ x => (Pi.single (Sum.inr b) 1 : A ⊕ B → ℤ) x + d * (Pi.single (Sum.inl l) 1 : A ⊕ B → ℤ) x
/-- 化简后得到左端表达式等于 Y (Sum.inr b) + d * Y (Sum.inl l)。 -/
theorem matrixEqInr_3 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {q : ℕ} (b : B) (l : A) (d : ℤ) (Y : A ⊕ B → ZMod q) (u : Unit) :
    ∑ x, ((matrixAux_420 b l d u x : ℤ) : ZMod q) * Y x = Y (Sum.inr b) + d * Y (Sum.inl l) := by
  simp [matrixAux_420, add_mul, Finset.sum_add_distrib, Pi.single_apply]
/-- 化简后得到和的等式。 -/ theorem inrGt_11 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {q : ℕ} [NeZero q]
    {Y : A ⊕ B → MSS → ZMod q} (hY : LocU fun ω α => Y α ω) (b : B) (l : A) (d : ℤ) : LocU fun ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω := by
  let f : (A ⊕ B → ZMod q) →+ ZMod q :=
    { toFun := fun g => g (Sum.inr b) + d * g (Sum.inl l), map_zero' := by simp, map_add' := fun _ _ => by simp only [Pi.add_apply]; ring }
  have hf : Function.Surjective f := fun x => ⟨Pi.single (Sum.inr b) x, by simp [f]⟩
  exact hY.comp (ResGeo.cardEqSubtype f hf)
/-- 逐点验证 LocU fun ω (_ : Unit) => E ω。 -/ theorem zModToFunGt_5 {q : ℕ} [NeZero q] {E : MSS → ZMod q} (hE : LocU E) : LocU fun ω (_ : Unit) => E ω := by
  let f : ZMod q →+ (Unit → ZMod q) :=
    { toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun g => ⟨g (), funext fun _ => rfl⟩
  exact hE.comp (ResGeo.cardEqSubtype f hf)
/-- 证明 IsFrame w。 -/ theorem matrixGt_28 {C : Type} (w : Matrix Unit C (WittVectorSubfieldCarrier p)) (x : C) (h : (w () x).coeff 0 ≠ 0) : IsFrame w := by
  refine linearIndependent_unique_iff.2 fun e => h ?_
  exact congrFun e x
/-- 逐点验证维特向量的等式。 -/ theorem inrEq_30 {W : ResGeo.ResGG p} [NeZero p] {n : ℕ} {ζ : BotCases W n} {ξ : SubmodZModCarrier W n} {κ : ℝ}
    (rule : BaseSubmodZModBotData ζ ξ κ) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {Y : A ⊕ B → MSS → ZMod (p ^ n)} (hY : LocU fun ω α => Y α ω) (b : B) (l : A) (d : ℤ) (a : Unit × Fin n → ℝ≥0) :
    ξ Y ((matrixAux_420 b l d).map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) a = ζ (fun _ : Unit => fun ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω) a := by
  have hU := zModToFunGt_5 (inrGt_11 hY b l d)
  have e : (fun (u : Unit) ω => ∑ x, ((matrixAux_420 b l d u x : ℤ) : ZMod (p ^ n)) * Y x ω) = fun _ ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω :=
    funext fun u => funext fun ω => matrixEqInr_3 b l d (fun x => Y x ω) u
  have pull := rule.pull Y (matrixAux_420 b l d) (1 : Matrix Unit Unit (WittVectorSubfieldCarrier p)) a hY
    (by simpa only [matrixEqInr_3] using hU)
    (matrixGt_28 _ () (by simp))
  rw [e, Matrix.one_mul, rule.base _ a hU] at pull
  exact pull.symm
/-- 逐点验证和的比较关系。 -/ theorem subLeLog_6 {q : ℕ} {U X X' : MSS → ZMod q} (hX : ResGeo.Loc X) (hX' : ResGeo.Loc X') (d : ℤ) :
    ResGeo.H (fun ω => (U ω + d * X ω) - (U ω + d * X' ω)) ≤ ResGeo.H fun ω => X ω - X' ω := by
  have e : (fun ω => (U ω + d * X ω) - (U ω + d * X' ω)) = fun ω => (d : ZMod q) * (X ω - X' ω) := funext fun ω => by ring
  rw [e]
  exact ResGeo.logBdLe ((hX.evalEqZero hX').rootConjecture fun ω ω' h => congrArg (fun x => x.1 - x.2) h)
    fun ω ω' h => congrArg (fun x => (d : ZMod q) * x) h
/-- 逐步推得维特向量的比较关系。 -/ theorem singleLeMul_2 {W : ResGeo.ResGG p} [NeZero p] {n : ℕ} {ζ : BotCases W n} {ξ : SubmodZModCarrier W n} {κ κ₁ : ℝ}
    {l : ℝ≥0} (rule : BaseSubmodZModBotData ζ ξ κ) (hz : SmOnePt ζ κ κ₁ l) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] {Z Z' : A → MSS → ZMod (p ^ n)} {V : B → MSS → ZMod (p ^ n)}
    (hY : LocU fun ω α => Sum.elim Z V α ω) (hY' : LocU fun ω α => Sum.elim Z' V α ω) (b : B) (k : A) (d : ℤ)
    (j : Fin n) : dist (ξ (Sum.elim Z V) ((matrixAux_420 b k d).map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) (Pi.single ((), j) 1))
        (ξ (Sum.elim Z' V) ((matrixAux_420 b k d).map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) (Pi.single ((), j) 1)) ≤
      4 * l * √(ResGeo.H fun ω => Z k ω - Z' k ω) := by
  rw [inrEq_30 rule hY, inrEq_30 rule hY']
  refine (hz.mod _ _ _ (inrGt_11 hY b k d) (inrGt_11 hY' b k d)).trans ?_
  have hZImpl : ResGeo.Loc fun ω => Z k ω := hY.1.rootConjecture fun ω ω' e => congrFun e (Sum.inl k)
  have hZ' : ResGeo.Loc fun ω => Z' k ω := hY'.1.rootConjecture fun ω ω' e => congrFun e (Sum.inl k)
  have hH := subLeLog_6 (U := V b) hZImpl hZ' d
  have hs : ∑ i, (Pi.single ((), j) 1 : Unit × Fin n → ℝ≥0) ((), i) = 1 := by simp [Pi.single_apply]
  simp only [Sum.elim_inr, Sum.elim_inl, hs, NNReal.coe_one, mul_one]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hH) (by positivity)
/-- 求出 matrixAux_184 b k c (0 : ResGeo.PFC p) 的等价表达式。 -/ theorem matrixSubfield_2 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ) :
    matrixAux_184 b k c (0 : ResGeo.PFC p) = (matrixAux_420 b k 0).map (Int.cast : ℤ → WittVectorSubfieldCarrier p) := by
  ext u x
  rcases x with x | x <;> simp [matrixAux_184, matrixAux_420, Pi.single_apply]
/-- 分情况证明维特向量的等式。 -/ theorem inrMatrix {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ)
    (t : (ResGeo.PFC p)ˣ) : matrixAux_90 (Sum.inr b) t (matrixAux_184 b k c (t : ResGeo.PFC p)) = Matrix.of fun u x =>
      WittVector.teichmuller p (t : ResGeo.PFC p) * (matrixAux_420 b k ((p : ℤ) ^ c)).map (Int.cast : ℤ → WittVectorSubfieldCarrier p) u x := by
  ext u x
  rcases x with x | x <;> simp [matrixAux_184, matrixAux_420, matrixAux_90, Pi.single_apply] <;> split_ifs <;> simp [mul_comm]
end SubmodZModCond_22
open SubmodZModCond_22 SubfieldMatrixCond in
/-- 分情况证明条件 SubmodZModCond_22。 -/ theorem ruleHY : SubmodZModCond_22 := by
  intro hNlt p _ _ W n ζ ξ κ _ _ _ _ rule κ₁ l hz A B _ _ _ _ Z Z' V hY hY' hdescAux b k c t j
  -- 按条件 ht 是否成立分支。
  by_cases ht : t = 0
  · subst ht
    rw [matrixSubfield_2]
    exact singleLeMul_2 rule hz hY hY' b k 0 j
  set submodAux_36 : (ResGeo.PFC p)ˣ := Units.mk0 t ht
  set r := (matrixAux_420 b k ((p : ℤ) ^ c)).map (Int.cast : ℤ → WittVectorSubfieldCarrier p)
  set a : Unit × Fin n → ℝ≥0 := Pi.single ((), j) 1
  obtain ⟨N, hN, hN'⟩ := hdescAux b
  have coreAux_95 : IsFrame (matrixAux_184 b k c t) := matrixGt_28 _ (Sum.inr b) (by simp [matrixAux_184])
  have mulLeAdd : IsFrame r := matrixGt_28 _ (Sum.inr b) (by simp [r, matrixAux_420])
  have hu : ∀ _ : Unit, IsUnit (WittVector.teichmuller p t) := fun _ => submodAux_36.isUnit.map (WittVector.teichmuller p)
  have scale : ∀ {Y : A ⊕ B → MSS → ZMod (p ^ n)}, (LocU fun ω α => Y α ω) →
      ξ Y (matrixAux_90 (Sum.inr b) submodAux_36 (matrixAux_184 b k c t)) a = ξ Y r a := fun hY => by
    rw [show t = (submodAux_36 : ResGeo.PFC p) from rfl, inrMatrix]
    exact rule.unit _ _ _ _ hY mulLeAdd hu
  set T := fun D => APF.PPM.sgSub (N.tor p D (adjoinRoot D submodAux_36))
  have tendstoGtEval : ∀ {Y : A ⊕ B → MSS → ZMod (p ^ n)}, (LocU fun ω α => Y α ω) → MatrixSubfieldCond ζ ξ Y (Sum.inr b) N →
        ∃ e : ℝ, ∀ᶠ D in atTop, SuccH (T D • ξ Y (matrixAux_184 b k c t) a) (ξ Y r a) (e / (p : ℝ) ^ D) := fun hY hN => by
      rw [← scale hY]
      exact hN.2 (matrixAux_184 b k c t) a submodAux_36 coreAux_95
  obtain ⟨c₁, h₁⟩ := tendstoGtEval hY hN
  obtain ⟨c₂, h₂⟩ := tendstoGtEval hY' hN'
  have hDistEq_18 : ∀ (y y' : W.M.F) (e : ℝ), 0 ≤ e → SuccH y y' e → dist y y' ≤ e := fun y y' e he h => (hNlt p W.M fun _ => y).2.2 y y' e W.mass he h
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨D, hPowBd73, hPowBd75, hValueNonnegEq, hComputable_16⟩ := (h₁.and (h₂.and ((powBoundAux_241 (p := p) c₁ (half_pos hε)).and
    (powBoundAux_241 (p := p) c₂ (half_pos hε))))).exists
  have d₁ := hDistEq_18 _ _ _ (half_pos hε).le (hPowBd73.mono hValueNonnegEq)
  have d₂ := hDistEq_18 _ _ _ (half_pos hε).le (hPowBd75.mono hComputable_16)
  have bound := singleLeMul_2 rule hz hY hY' b k ((p : ℤ) ^ c) j
  rw [← distEq_101 (T D)]
  rw [dist_comm] at d₂
  linarith [dist_triangle4 (T D • ξ (Sum.elim Z V) (matrixAux_184 b k c t) a) (ξ (Sum.elim Z V) r a) (ξ (Sum.elim Z' V) r a)
    (T D • ξ (Sum.elim Z' V) (matrixAux_184 b k c t) a)]
end Arithmetic.AllDegreesForm.ModuleRealization.Frames
end
end

section -- P.M25190
open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
namespace PrimeNeZeroCond_21
open ArithAllDegreesFormCond_15
/-- 证明 SuccH (h • x) (h • y) c。 -/ theorem sfGe {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} (h : sgEquiv) {x y : W.M.F} {c : ℝ}
    (hn : SuccH x y c) : SuccH (h • x) (h • y) c := (isHomIff (W.rank_act h)).2 hn
/-- 逐点验证 let a : VecPow p m。 -/
theorem submodSubfield_27 {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : ℕ ↪ ℕ} {h : sgEquiv} {g : stabPow p m} {i k c : ℕ} {w : IsUnitRealZMODCondCarrier p}
    (hw0 : w 0 = 0) (hwi : w i = 0) (hk : w k ≠ 0) (hH : valStrictBd g (hyp 1 0) = hyp 1 0) (hgi : g.1 (bVec k) i = 0)
    (zMod_270 : moveVar h (isHomE ι (bVec k : VecPow p m)) = isHomE ι (g.1 (bVec k))) : let a : VecPow p m := (p : ZMod (p ^ (m + 1))) ^ c • bVec k
    a 0 = 0 ∧ a i = 0 ∧ g.1 a 0 = 0 ∧ g.1 a i = 0 ∧ moveVar h (isHomE ι a) = isHomE ι (g.1 a) := by
  intro a
  have hk0Aux : k ≠ 0 := fun e => hk (e ▸ hw0)
  have hki : k ≠ i := fun e => hk (e ▸ hwi)
  have off : ∀ j, j ≠ k → a j = 0 := fun j hj => by
    simp [a, Ne.symm hj]
  refine ⟨off 0 (Ne.symm hk0Aux), off i (Ne.symm hki), ?_, ?_, ?_⟩
  · exact valueEqZero_152 hH (off 0 (Ne.symm hk0Aux))
  · simp only [a, map_smul, Finsupp.smul_apply, hgi, smul_zero]
  · simp only [a, map_smul, isHomE, ResGeo.mulEqMvP]
    funext ω
    have e := congrFun zMod_270 ω
    simp only [moveVar, Function.comp_apply, isHomE] at e ⊢
    rw [e]
end PrimeNeZeroCond_21
open PrimeNeZeroCond_21 ArithAllDegreesFormCond_15 in
/-- 改写后证明条件 PrimeNeZeroCond_21。 -/ theorem limLam_2 : PrimeNeZeroCond_21 := by
  intro lim unifEqRoot linkAux_5 hz linkAux_6 p _ _ W _ D S U lam m hU hI ok ι Ω κ X φ hφ link O h g s i w hs hi0Aux hw0 hwi hg0 hH
    algMap147 hvar hfix
  obtain ⟨u, hu, huw⟩ := unifEqRoot p m w
  have encodeBd : ∀ l ∈ u, l.1 0 = 0 ∧ l.1 i = 0 ∧ g.1 l.1 0 = 0 ∧ g.1 l.1 i = 0 ∧ moveVar h (isHomE ι l.1) = isHomE ι (g.1 l.1) := fun l hl => by
    obtain ⟨k, hk, c, hc⟩ := hu l hl
    rw [hc]
    exact submodSubfield_27 hw0 hwi hk hH (algMap147 k hk).1 (algMap147 k hk).2
  set u' := u.map fun l => (g.1 l.1, l.2)
  have hCoeffEqHu : ∀ l ∈ u', l.1 0 = 0 := fun l hl => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
    exact (encodeBd y hy).2.2.1
  have hc' : (wittVectorTeichmuller u').RealZMODCond (m + 1) (sumMvPoly g w) := realZMODCondV (realZMODCond (realZMODCondGt g u)) (realZMODCond_2 g huw)
  have step : ∀ E, h • isHomA hφ (X.a s • X.rkEqSm E (submodSubfieldSubfield E u)) = isHomA hφ (X.a s • X.rkEqSm E (submodSubfieldSubfield E u')) := fun E => by
      have e := linkAux_5 hz linkAux_6 p W D S U lam m hU hI ok ι Ω κ X φ hφ link h g s i E (submodSubfieldSubfield E u) hs hi0Aux
        (fun l hl => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
          exact encodeBd y hy) hvar hfix
      rw [e]
      simp [u', submodSubfieldSubfield, List.map_map, Function.comp_def]
  obtain ⟨c₁, h₁⟩ := O.word u w (fun l hl => (encodeBd l hl).1) huw
  obtain ⟨c₂, h₂⟩ := O.word u' (sumMvPoly g w) hCoeffEqHu hc'
  have t₁ : AtTopCond_2 p (fun E => isHomA hφ (X.a s • X.rkEqSm E (submodSubfieldSubfield E u'))) (h • isHomA hφ (X.a s • O.pt w)) := ⟨c₁, h₁.mono fun E hE => by
      dsimp only at hE ⊢
      rw [← step E]
      exact sfGe h ((isHomIff hφ).2 (hE.smul _))⟩
  have t₂ : AtTopCond_2 p (fun E => isHomA hφ (X.a s • X.rkEqSm E (submodSubfieldSubfield E u')))
      (isHomA hφ (X.a s • O.pt (sumMvPoly g w))) := ⟨c₂, h₂.mono fun E hE => (isHomIff hφ).2 (hE.smul _)⟩
  exact (lim p W.M _).2.1 _ _ t₁ t₂
end Arithmetic.AllDegreesForm.ModuleRealization.IsAlgZero
end
end

section -- P.M72494
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}
/-- 根据条件分段定义 arithmeticAllDegreesForm_8。 -/ def arithmeticAllDegreesForm_8 {σ : Type} [DecidableEq σ] (α γ : σ) (j : Fin n) : σ × Fin n → ℝ≥0 := fun x =>
  if x.1 = α ∧ x.2 = j then 1 else if x.1 = γ ∧ (x.2 : ℕ) + 1 = j then 1 else 0
/-- 要求存在满足维特向量条件的 c。 -/ def SubmodZModCond_23 : Prop := PrimeSubfieldCond_2 → ModuleRealization.ArithAllDegreesFormCond_9 →
  PrimeNeZeroCond_5 fun {p} _ _ {_} {n} ζ ξ κ => SubmodZModCond_4 ξ → BaseSubmodZModBotData ζ ξ κ → SubmodZModCond_8 ζ ξ κ →
    ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n)) (α γ : A) (j : Fin n)
      (F : Finset (ResGeo.PFC p)), α ≠ γ → LocU (fun ω α => Z α ω) →
      ∃ c, IsUnitRelativeInequalityAtCond ξ κ Z (1 : Matrix A A (WittVectorSubfieldCarrier p)) α γ (arithmeticAllDegreesForm_8 α γ j) F c
/-- 用存在条件刻画与维特向量有关的性质。 -/ def SubmodZModCond_24 : Prop := PrimeSubfieldCond_2 →
  PrimeNeZeroCond_5 fun {p} _ _ {_} {n} ζ ξ κ => SubmodZModCond_4 ξ → BaseSubmodZModBotData ζ ξ κ →
    (∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n)) (α γ : A) (j : Fin n)
      (F : Finset (ResGeo.PFC p)), α ≠ γ → LocU (fun ω α => Z α ω) →
      ∃ c, IsUnitRelativeInequalityAtCond ξ κ Z (1 : Matrix A A (WittVectorSubfieldCarrier p)) α γ (arithmeticAllDegreesForm_8 α γ j) F c) →
    ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → MSS → ZMod (p ^ n))
      (w : Matrix σ A (WittVectorSubfieldCarrier p)) (α γ : σ) (j : Fin n) (F : Finset (ResGeo.PFC p)), α ≠ γ →
      LocU (fun ω α => Z α ω) → IsFrame w → ∃ c, IsUnitRelativeInequalityAtCond ξ κ Z w α γ (arithmeticAllDegreesForm_8 α γ j) F c
/-- 用存在条件刻画与维特向量有关的性质。 -/
def PrimeNeZeroCond_86 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ξ : SubmodZModCarrier W n) (κ : ℝ) (ζ : BotCases W n),
  BaseSubmodZModBotData ζ ξ κ → ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (α γ : σ), α ≠ γ → LocU (fun ω α => Z α ω) → IsFrame w →
    (∀ (j : Fin n) (F : Finset (ResGeo.PFC p)), ∃ c, IsUnitRelativeInequalityAtCond ξ κ Z w α γ (arithmeticAllDegreesForm_8 α γ j) F c) →
    ∀ (e : σ × Fin n → ℝ≥0) (F : Finset (ResGeo.PFC p)), (∀ l j, l ≠ α → l ≠ γ → e (l, j) = 0) →
      SubMem (fun j => e (α, j)) (fun j => e (γ, j)) → ∃ c, IsUnitRelativeInequalityAtCond ξ κ Z w α γ e F c
/-- 要求满足 SubmodZModCond_28。 -/ def ArithAllDegreesFormCond_102 : Prop := SubmodZModCond_23 → SubmodZModCond_24 → PrimeNeZeroCond_86 → SubmodZModCond_28
end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
end
end

section -- P.M24672
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open Classical in
/-- 规定维特向量所需满足的全称条件。 -/
def PrimeNeZeroCond_69 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ξ : SubmodZModCarrier W n) (κ : ℝ) (ζ : BotCases W n),
  BaseSubmodZModBotData ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : WittVectorSubfieldCarrier p)
    (a : σ × Fin n → ℝ≥0) (β : B) (j : Fin n) (θ : ℝ≥0) (c : BinFm.monEnd (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) W.M),
    LocU (fun ω α => Z α ω) → IsFrame w → Function.Injective (Sum.elim top bot) → (∀ β', SubMem (fun i => a (top β', i)) fun i => a (bot β', i)) →
    IsUnitRelativeInequalityAtCond ξ κ Z w (top β) (bot β) (arithmeticAllDegreesForm_8 (top β) (bot β) j)
      (insert ((s.coeff 0 : ResGeo.PFC p)) (Finset.univ.image fun v => ((N v : WittVectorSubfieldCarrier p).coeff 0 : ResGeo.PFC p))) c →
    SubmodZModMatrixBotData ξ κ Z w top bot N s a (θ • arithmeticAllDegreesForm_8 (top β) (bot β) j) (θ • c)
/-- 要求满足 PrimeNeZeroCond_28。 -/
def ArithAllDegreesFormCond_67 : Prop := PrimeNeZeroCond_36 → PrimeNeZeroCond_44 → PrimeNeZeroCond_54 → PrimeNeZeroCond_22 → PrimeNeZeroCond_69 →
  SubmodZModCond_23 → SubmodZModCond_24 → ModuleRealization.ArithAllDegreesFormCond_9 → PrimeNeZeroCond_28
end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
end
end

section -- P.M14953
open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open APF APF.Ultralimits RMA APF.PPM APF.ResGeo
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil.OmegaMulInvOfUnitTheory
section Omega
variable {p m : ℕ} [Fact p.Prime] {Ω : FMS.{0} (PFC p)} {κ : ℝ} (X : SFModules m Ω κ)
/-- 证明 sgSub (n.tor p D t) • y = y。 -/
private theorem torEqY_4 {n : MatMod Ω} {y : Ω.F} (h : n.DifferentiableIcc y) (D : ℕ) (t : (PFC p)ˣ) : sgSub (n.tor p D t) • y = y :=
  sgEqX fun a => MatMod.stabA (h a) _
/-- 逐点验证isHomA的等式。 -/
theorem isHomogEq_4 {M : FMS.{0} (PFC p)} {φ : Ω.toSMS.Hom M.toSMS} (h : FMS.SubAppH φ) (D : ℕ) (x : WittVectorSubfieldCarrier p) (y : Ω.F) :
    isHomA h (sgSub (ofFnUnits X.finsuppEqAdd D x) • y) = sgSub (ofFnUnits (fun z => (X.finsuppEqAdd z).map h) D x) • isHomA h y := by
  rw [isHomEqSgSub]
  congr 2
  rw [ofFnUnits, ofFnUnits, map_list_prod, List.map_ofFn]
  exact congrArg (fun f => (List.ofFn f).prod) (funext fun j => unitsEqTorUnits X.finsuppEqAdd D h _ _)
/-- 改写后证明 WittVector.teichmuller p (-1 : PFC p) = -1。 -/ private theorem wittVectorEq_136 (hp : p ≠ 2) : WittVector.teichmuller p (-1 : PFC p) = -1 := by
  have sq : WittVector.teichmuller p (-1 : PFC p) * WittVector.teichmuller p (-1 : PFC p) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  have h2 : (WittVector.teichmuller p (-1 : PFC p) - 1) * (WittVector.teichmuller p (-1 : PFC p) + 1) = 0 := by
    rw [mul_add, sub_mul, sub_mul, sq]; ring
  rcases mul_eq_zero.1 h2 with h | h
  · exfalso
    have c := congrArg (fun x : WittVectorSubfieldCarrier p => x.coeff 0) (sub_eq_zero.1 h)
    simp only [WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] at c
    have two : (2 : PFC p) = 0 := by linear_combination -c
    have vId2 : ((2 : ℕ) : PFC p) = 0 := by exact_mod_cast two
    rw [CharP.cast_eq_zero_iff (PFC p) p] at vId2
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 vId2)
  · exact eq_neg_of_add_eq_zero_left h
/-- 求出 WittVector.teichmuller p (-t) 的等价表达式。 -/ theorem wittVectorEq_126 (hp : p ≠ 2) (t : PFC p) :
    WittVector.teichmuller p (-t) = -WittVector.teichmuller p t := by
  rw [← neg_one_mul, map_mul, wittVectorEq_136 hp, neg_one_mul]
/-- 求出 subfieldAux_7 (D + k) t ^ p ^ k 的等价表达式。 -/ theorem powEq_214 (D k : ℕ) (t : PFC p) : subfieldAux_7 (D + k) t ^ p ^ k = subfieldAux_7 D t := by
  apply (iterateFrobeniusEquiv (PFC p) p D).injective
  rw [subfieldAux_7, subfieldAux_7, RingEquiv.apply_symm_apply, iterateFrobeniusEquiv_apply, iterateFrobenius_def,
    ← pow_mul, ← pow_add, add_comm k D, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply, RingEquiv.apply_symm_apply]
/-- 改写后证明 subfieldAux_7 D t ^ p ^ D = t。 -/ theorem powEqT (D : ℕ) (t : PFC p) : subfieldAux_7 D t ^ p ^ D = t := by
  rw [subfieldAux_7, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply, RingEquiv.apply_symm_apply]
/-- 改写后证明维特向量的等式。 -/ theorem wittVectorEq_114 (D : ℕ) (t : PFC p) :
    ofFnUnits X.finsuppEqAdd D (WittVector.teichmuller p (subfieldAux_7 (D + m) t)) = torUnits X.finsuppEqAdd D 1 (subfieldAux_7 D t) := by
  rw [ofFnUnits, List.ofFn_succ, List.prod_cons, List.prod_eq_one, mul_one]
  · simp only [Fin.val_zero, pow_zero, WittVector.teichmuller_coeff_zero, Nat.add_sub_cancel, Nat.sub_zero, powEq_214]
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    rw [Fin.val_succ, WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos _), zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), torEqOne]
/-- 改写后证明模整数环的等式。 -/ theorem zModEqAevalEq (D : ℕ) (τ : PFC p) :
    X.rkEqSm D [((2⁻¹ : ZMod (p ^ (m + 1))) • bVec 1, τ), (-((2⁻¹ : ZMod (p ^ (m + 1))) • bVec 1), -τ)] =
      sgSub (torUnits X.finsuppEqAdd D 1 τ) • X.ζ (eval2 (bVec 0)) := by
  rw [SFModules.torEqTor, one_mul, SFModules.rkEqSm, SFModules.subA6]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
/-- 求出 X.rkEqSm D [(bVec 1, (t : PFC p))] 的等价表达式。 -/ theorem subfieldEqTor (D : ℕ) (t : (PFC p)ˣ) :
    X.rkEqSm D [(bVec 1, (t : PFC p))] = sgSub ((X.nlA 0).tor p D t)⁻¹ • X.ζ (eval2 (bVec 0 + bVec 1)) := by
  have hk : (X.nlA 0).DifferentiableIcc (X.nlA 0).up := (X.powBd86 _ _).1
  rw [SFModules.rkEqSm, SFModules.subA6]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [SFModules.gam, dite_eq_right t.ne_zero]
  simp only [Units.mk0_val, mul_smul]
  rw [← X.aevalId2L, torEqY_4 hk, X.aevalId2L, X.zModSubfldEq _ (.inl (Submodule.fg_span_singleton _)), aevalId3L, smEqErase]
  congr 3
  simp
/-- 化简后得到关于维特向量的断言。 -/ private theorem powDvdZMod {k : ℕ} {x y z : ZMod (p ^ k)} (h : x - y - z = 0) :
    (p : WittVectorSubfieldCarrier p) ^ k ∣ (x.val : WittVectorSubfieldCarrier p) - y.val - z.val := by
  have hz : (((x.val : ℤ) - y.val - z.val : ℤ) : ZMod (p ^ k)) = 0 := by
    push_cast
    simpa only [ZMod.natCast_val, ZMod.cast_id', id] using h
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ k)).1 hz
  refine ⟨(c : WittVectorSubfieldCarrier p), ?_⟩
  have e := congrArg (Int.cast : ℤ → WittVectorSubfieldCarrier p) hc
  push_cast at e
  exact e
/-- 化简后得到关于模整数环的断言。 -/ theorem zModRealZMODCond (hp : p ≠ 2) (t : PFC p) :
    (wittVectorTeichmuller [((2⁻¹ : ZMod (p ^ (m + 1))) • (bVec 1 : VecPow p m), t), (-((2⁻¹ : ZMod (p ^ (m + 1))) • bVec 1), -t)]).RealZMODCond
      (m + 1) (wittVectorTeichmuller [((bVec 1 : VecPow p m), t)]) := by
  have two : (2 : ZMod (p ^ (m + 1))) * 2⁻¹ = 1 := by
    have isRelBind : Nat.Coprime 2 (p ^ (m + 1)) := Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hp))
    exact ZMod.mul_inv_of_unit _ (ZMod.unitOfCoprime 2 isRelBind).isUnit
  intro l
  simp only [wittVectorTeichmuller, mvPolyAux_30, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, Finsupp.mapRange_apply, smul_eq_mul, wittVectorEq_126 hp, neg_mul]
  have d := powDvdZMod (p := p) (x := ((2⁻¹ : ZMod (p ^ (m + 1))) • bVec 1 : VecPow p m) l)
    (y := (-((2⁻¹ : ZMod (p ^ (m + 1))) • bVec 1) : VecPow p m) l) (z := (bVec 1 : VecPow p m) l) (by
      simp only [Finsupp.smul_apply, Finsupp.coe_neg, Pi.neg_apply, smul_eq_mul, sub_neg_eq_add]
      linear_combination (bVec 1 : VecPow p m) l * two)
  convert dvd_mul_of_dvd_right d (WittVector.teichmuller p t) using 1
  simp only [Finsupp.smul_apply, smul_eq_mul]
  ring
omit [Fact p.Prime] in
/-- 改写后证明 eval2 u ⊓ eval2 v = ⊥。 -/ private theorem aevalEqEqBot_2 {u v : VecPow p m} {i : ℕ} (hu : u i = 1) (hvAux : v i = 0) : eval2 u ⊓ eval2 v = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro x ⟨hx, hx'⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hx'
  have e := congrArg (· i) hd
  simp only [Finsupp.smul_apply, hu, hvAux, smul_eq_mul, mul_zero, mul_one] at e
  rw [← e, zero_smul]
/-- 求出 X.ζ (eval2 u ⊔ eval2 v) 的等价表达式。 -/ private theorem eval11 {u v : VecPow p m} {i : ℕ} (hu : u i = 1) (hvAux : v i = 0) :
    X.ζ (eval2 u ⊔ eval2 v) = (APF.RMA.box (X.ζ (eval2 u)) (X.ζ (eval2 v))) := by
  rw [X.bGt.mod _ _ (.inl (Submodule.fg_span_singleton _)) (.inl (Submodule.fg_span_singleton _)), aevalEqEqBot_2 hu hvAux, X.bGt.bot, boxEqTop]
/-- 求出 ValNegSingleton.poly2 X a b s 的等价表达式。 -/ theorem dist55 {a b : ℕ} (h : a ≠ b) (s : ZMod (p ^ (m + 1))) :
    ValNegSingleton.poly2 X a b s = (APF.RMA.box (X.ζ (eval2 (bVec a + s • bVec b))) (X.ζ (eval2 ((p : ZMod (p ^ (m + 1))) • bVec b)))) := by
  rw [ValNegSingleton.poly2, primrecGtUnpair2, pow_zero, one_smul, zero_add, pow_one, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1)))]
  exact eval11 X (i := a) (by simp [h.symm]) (by simp [h.symm])
/-- 改写后证明ValNegSingleton.relIdx的等式。 -/ private theorem subfieldEqPoly {a b : ℕ} (h : a ≠ b) : ValNegSingleton.relIdx X a b ((0 : PFC p) : OnePoint (PFC p)) =
    (APF.RMA.box (ValNegSingleton.poly2 X a b 0) ((ValNegSingleton.mat152 X a b).up)) := by
  obtain ⟨g, h₀, h₁⟩ := rk6 (p := p) (m := m) h
  have fib := X.bGt.zMod_43 g 0
  rw [ValNegSingleton.sr7 h₀ h₁, ValNegSingleton.sr7 h₀ h₁, h₀, h₁, ZMod.val_zero, Nat.cast_zero, boxMidEqL, ← ValNegSingleton.matEqSpan2 X h] at fib
  have zero : ptEmb (K := PFC p) p ((0 : ZMod p) : OnePoint (ZMod p)) = (0 : PFC p) := congrArg OnePoint.some (map_zero (algebraMap (ZMod p) (PFC p)))
  rwa [zero] at fib
/-- 逐步推得模整数环的等式。 -/ theorem subfieldEqAevalEq : ValNegSingleton.wfDvdComap X 0 1 ((0 : PFC p) : OnePoint (PFC p)) =
    (APF.RMA.box (X.ζ (eval2 (bVec 0))) (X.ζ (eval2 ((p : ZMod (p ^ (m + 1))) • bVec 1)))) := by
  have e := (ValNegSingleton.mat152 X 0 1).topA.equivEqZero (ValNegSingleton.mat415 X zero_ne_one _)
    (ValNegSingleton.matPoly2 X zero_ne_one 0) ((ValNegSingleton.mat215 X zero_ne_one _).symm.trans (subfieldEqPoly X zero_ne_one))
  rw [e, dist55 X zero_ne_one, zero_smul, add_zero]
omit [Fact p.Prime] in
/-- 求出 (primrecGtUnpair2 0 0 1 1 : sr5 p m) 的等价表达式。 -/ private theorem subringEq_17 : (primrecGtUnpair2 0 0 1 1 : sr5 p m) = primrecGtUnpair2 0 1 0 1 := by
  have key : ∀ a b : ℕ, (primrecGtUnpair2 0 a b 1 : sr5 p m) ≤ primrecGtUnpair2 0 b a 1 := fun a b => by
    simp only [primrecGtUnpair2, pow_zero, one_smul, zero_add, pow_one]
    have e : (bVec a + bVec b : VecPow p m) = bVec b + bVec a := add_comm _ _
    have hm : (p • bVec b : VecPow p m) = p • (bVec b + bVec a) + -(p • bVec a) := by rw [smul_add]; abel
    refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup_left
      (e ▸ Submodule.mem_span_singleton_self _)))
      ((Submodule.span_singleton_le_iff_mem _ _).2 (hm ▸ Submodule.add_mem _
        (Submodule.mem_sup_left (nsmul_mem (Submodule.mem_span_singleton_self _) p))
        (Submodule.mem_sup_right (neg_mem (Submodule.mem_span_singleton_self _)))))
  exact le_antisymm (key 0 1) (key 1 0)
/-- 求出 ValNegSingleton.poly2 X 0 1 1 的等价表达式。 -/ private theorem equiv9 : ValNegSingleton.poly2 X 0 1 1 = ValNegSingleton.poly2 X 1 0 1 := by
  rw [ValNegSingleton.poly2, ValNegSingleton.poly2, subringEq_17]
/-- 求出 ValNegSingleton.relIdx X 0 1 ∞ 的等价表达式。 -/
private theorem subfieldEq_23 : ValNegSingleton.relIdx X 0 1 ∞ = ValNegSingleton.relIdx X 1 0 ((0 : PFC p) : OnePoint (PFC p)) := by
  classical
  let γ : GL (Fin 2) (PFC p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp)
  have e₀ : γ • ((0 : PFC p) : OnePoint (PFC p)) = ∞ := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : PFC p) : OnePoint (PFC p)) = (1 : PFC p) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e : γ • (∞ : OnePoint (PFC p)) = (0 : PFC p) := by simp [γ, OnePoint.smul_infty_eq_ite]
  have nodes : (oneMod3 p).image (γ • ·) = oneMod3 p := by
    simp only [oneMod3, Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [ValNegSingleton.relIdx, ValNegSingleton.relIdx, ValNegSingleton.elimBdMem, ValNegSingleton.elimBdMem, ← imE p _ (oneMod8 _ _ _) ∞ γ, nodes, e]
  refine rangeOnePtEq p _ _ _ _ (ValNegSingleton.sfIff4.2 ⟨?_, ?_, ?_⟩)
  · rw [inv_smul_eq_iff.2 e.symm, ValNegSingleton.oneEqC, ValNegSingleton.sfEqA]
  · rw [inv_smul_eq_iff.2 e₁.symm, ValNegSingleton.sfEqB, ValNegSingleton.sfEqB, equiv9]
  · rw [inv_smul_eq_iff.2 e₀.symm, ValNegSingleton.sfEqA, ValNegSingleton.oneEqC]
/-- 求出 ValNegSingleton.wfDvdComap X 0 1 ∞ 的等价表达式。 -/
theorem aevalEqEq_35 : ValNegSingleton.wfDvdComap X 0 1 ∞ = (APF.RMA.box (X.ζ (eval2 (bVec 1))) (X.ζ (eval2 ((p : ZMod (p ^ (m + 1))) • bVec 0)))) := by
  have hvAux : ValNegSingleton.mat152 X 1 0 = ValNegSingleton.mat152 X 0 1 := by
    simp only [ValNegSingleton.mat152, ValNegSingleton.submatEqMul, add_comm]
  have keep := ValNegSingleton.matPoly2 X one_ne_zero 0
  have equivPerm := subfieldEqPoly X one_ne_zero
  rw [hvAux] at keep equivPerm
  have e := (ValNegSingleton.mat152 X 0 1).topA.equivEqZero (ValNegSingleton.mat415 X zero_ne_one _) keep
    ((ValNegSingleton.mat215 X zero_ne_one _).symm.trans ((subfieldEq_23 X).trans equivPerm))
  rw [e, dist55 X one_ne_zero, zero_smul, add_zero]
/-- 改写后证明 sgSub (n.tor p D t)⁻¹ • y = y。 -/ private theorem torEqY_3 {n : MatMod Ω} {y : Ω.F} (h : n.DifferentiableIcc y) (D : ℕ) (t : (PFC p)ˣ) :
    sgSub (n.tor p D t)⁻¹ • y = y := by
  rw [map_inv, inv_smul_eq_iff, torEqY_4 h]
/-- 逐步推得维特向量的等式。 -/ theorem wittVectorGt_4 (hp : p ≠ 2) (hX : SubmodSubfieldSubfieldCond_2 X) (t : (PFC p)ˣ) :
    AtTopCond_2 p (fun D => (APF.RMA.box (sgSub (ofFnUnits X.finsuppEqAdd D (WittVector.teichmuller p (subfieldAux_7 (D + m) (t : PFC p)))) •
        X.ζ (eval2 (bVec 0))) (X.ζ (eval2 ((p : ZMod (p ^ (m + 1))) • bVec 1))))) (ValNegSingleton.wfDvdComap X 0 1 (t : PFC p)) := by
  have hKLePow : (X.nlA 0).DifferentiableIcc (X.ζ (eval2 ((p : ZMod (p ^ (m + 1))) • bVec 1))) := by
    rw [← X.mvP33]
    exact X.mvP196 0 (.inl (Submodule.fg_span_singleton _))
      ((Submodule.span_singleton_le_iff_mem _ _).2 (sgModIff.2 (by simp)))
  obtain ⟨c, hc⟩ := hX [((2⁻¹ : ZMod (p ^ (m + 1))) • (bVec 1 : VecPow p m), (t : PFC p)),
    (-((2⁻¹ : ZMod (p ^ (m + 1))) • bVec 1), -(t : PFC p))] [((bVec 1 : VecPow p m), (t : PFC p))] (by simp) (by simp)
    (zModRealZMODCond hp t)
  refine ⟨c + 3, hc.mono fun D hD => ?_⟩
  have opTgt := sfTor (ValNegSingleton.valEqZero306 X 0) (ValNegSingleton.poly27 X zero_ne_one) D (adjoinRoot D t)
  have e : ((adjoinRoot D t : (PFC p)ˣ) : PFC p) = subfieldAux_7 D t := rfl
  have hR : sgSub ((X.nlA 0).tor p D (adjoinRoot D t))⁻¹ • ValNegSingleton.poly2 X 0 1 1 =
      (APF.RMA.box (X.rkEqSm D [((bVec 1 : VecPow p m), ((adjoinRoot D t : (PFC p)ˣ) : PFC p))]) (X.ζ (eval2 ((p : ZMod (p ^ (m + 1))) • bVec 1)))) := by
    rw [dist55 X zero_ne_one, one_smul, sg17.boxE, torEqY_3 hKLePow, subfieldEqTor]
  rw [e, powEqT, hR] at opTgt
  have hw : X.rkEqSm D (submodSubfieldSubfield D [((2⁻¹ : ZMod (p ^ (m + 1))) • (bVec 1 : VecPow p m), (t : PFC p)),
      (-((2⁻¹ : ZMod (p ^ (m + 1))) • bVec 1), -(t : PFC p))]) =
      sgSub (ofFnUnits X.finsuppEqAdd D (WittVector.teichmuller p (subfieldAux_7 (D + m) (t : PFC p)))) • X.ζ (eval2 (bVec 0)) := by
    rw [wittVectorEq_114, ← zModEqAevalEq]
    simp [submodSubfieldSubfield, subfieldAux_7]
  rw [hw] at hD
  have key := (hD.box (SuccH.reflA (X.ζ (eval2 ((p : ZMod (p ^ (m + 1))) • bVec 1))) le_rfl)).trans opTgt.symm
  refine key.mono (le_of_eq ?_)
  simp only [add_zero, add_div]
end Omega
end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil.OmegaMulInvOfUnitTheory
end
end

section -- P.M25068
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
/-- 要求左端表达式等于 ξ Z w (Pi.single ((), ⟨o, ho⟩) 1)。 -/ def LamSubmodCond_9 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : SubmodZModCarrier W (m + 1)) (finIdx : SubmodZModCarrier W (o + 1)), LamGamCond S U lam m ξ →
    LamGamCond S U lam o finIdx → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ (m + 1)))
      (w : Matrix Unit A (WittVectorSubfieldCarrier p)), LocU (fun ω α => Z α ω) → IsFrame w →
      (∀ k, ∃ r : ℤ, (p : WittVectorSubfieldCarrier p) ^ (o + 1) ∣ w () k - r) →
      finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) = ξ Z w (Pi.single ((), ⟨o, ho⟩) 1)
/-- 用存在条件刻画与矩阵有关的性质。 -/ def LamSubmodCond_15 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ξ : SubmodZModCarrier W (m + 1)) (finIdx : SubmodZModCarrier W (o + 1)) (ι : ℕ ↪ ℕ)
    (Za : MSS → ZMod (p ^ (m + 1))), LamGamCond S U lam m ξ → LamGamCond S U lam o finIdx →
    (fun ω => ResGeo.lowDigits p (o + 1) (Za ω)) = isHomE ι (bVec 0 : VecPow p o) → LocU (fun ω b => submodZMod_20 Za (isHomE ι (bVec 1 : VecPow p m)) 0 b ω) →
    (∃ N : MatMod W.M, MatrixSubfieldCond (S.gramEqDet (gam U) (m + 1)) ξ (submodZMod_20 Za (isHomE ι (bVec 1 : VecPow p m)) 0) true N ∧
      N.up = S.wittLow (gam U) lam ι (eval2 (bVec 1 : VecPow p m)) ∧ N.degEv = S.wittLow (gam U) lam ι (hyp (1 : stabPow p m) 1)) ∧
    ∃ N' : MatMod W.M, MatrixSubfieldCond (S.gramEqDet (gam U) (o + 1)) finIdx
        (fun b ω => ResGeo.lowDigits p (o + 1) (submodZMod_20 Za (isHomE ι (bVec 1 : VecPow p m)) 0 b ω)) false N' ∧
      N'.up = S.wittLow (gam U) lam ι (eval2 (bVec 0 : VecPow p o)) ∧ N'.degEv = S.wittLow (gam U) lam ι (hyp (1 : stabPow p o) 0)
/-- 要求满足 LamSubmodCond_15。 -/ def ArithAllDegreesFormCond_96 : Prop := PrimeNeZeroCond_7 → PrimeNeZeroCond_4 → LamSubmodCond_15
/-- 要求存在满足模整数环条件的 C。 -/ def LamSubfieldCond_4 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (t : (PFC p)ˣ) (Za : MSS → ZMod (p ^ (m + 1))) (N N' : MatMod W.M), c ≤ o →
    (fun ω => ResGeo.lowDigits p (o + 1) (Za ω)) = isHomE ι (bVec 0 : VecPow p o) → LocU (fun ω b => submodZMod_20 Za (isHomE ι (bVec 1 : VecPow p m)) 0 b ω) →
    N.up = S.wittLow (gam U) lam ι (eval2 (bVec 1 : VecPow p m)) → N.degEv = S.wittLow (gam U) lam ι (hyp (1 : stabPow p m) 1) →
    N'.up = S.wittLow (gam U) lam ι (eval2 (bVec 0 : VecPow p o)) → N'.degEv = S.wittLow (gam U) lam ι (hyp (1 : stabPow p o) 0) → ∃ C : ℝ, ∀ᶠ D in atTop,
      SuccH (sgSub (N'.tor p D (adjoinRoot D t⁻¹)) •
          S.G (gam U) (o + 1) (o + 1) (fun ω => ResGeo.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c * isHomE ι (bVec 1 : VecPow p m) ω)))
        (sgSub (N.tor p D (adjoinRoot D t)) •
          S.G (gam U) (o + 1) (o + 1) (fun ω => ResGeo.lowDigits p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c * isHomE ι (bVec 1 : VecPow p m) ω)))
        (C / (p : ℝ) ^ D)
/-- 规定维特向量所需满足的全称条件。 -/ def LamSubmodCond_16 : Prop := PrimeNeZeroCond_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : SubmodZModCarrier W (m + 1)) (finIdx : SubmodZModCarrier W (o + 1)) (ι : ℕ ↪ ℕ)
    (Za : MSS → ZMod (p ^ (m + 1))) (c : ℕ) (t : PFC p), LamGamCond S U lam m ξ → LamGamCond S U lam o finIdx →
    (fun ω => ResGeo.lowDigits p (o + 1) (Za ω)) = isHomE ι (bVec 0 : VecPow p o) → LocU (fun ω b => submodZMod_20 Za (isHomE ι (bVec 1 : VecPow p m)) 0 b ω) →
    finIdx (fun b ω => ResGeo.lowDigits p (o + 1) (submodZMod_20 Za (isHomE ι (bVec 1 : VecPow p m)) 0 b ω))
             (matrixFinrank ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t)) (Pi.single ((), Fin.last o) 1) =
      ξ (submodZMod_20 Za (isHomE ι (bVec 1 : VecPow p m)) 0) (matrixFinrank ((p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t))
        (Pi.single ((), ⟨o, ho⟩) 1)
/-- 要求满足 LamSubmodCond_16。 -/
def ArithAllDegreesFormCond_56 : Prop := PrimeSubfieldCond_2 → LamSubmodCond_9 → LamSubmodCond_15 → LamSubfieldCond_4 → LamSubmodCond_16
/-- 记录与矩阵有关的约束。 -/ def LamCond_30 : Prop := LamSubmodCond_16 → PrimeNeZeroCond_3 fun S U lam m => LamSubmodCond_2 S U lam m DerivationMatrixPosValData
end Arithmetic.AllDegreesForm.ModuleRealization
end
end
