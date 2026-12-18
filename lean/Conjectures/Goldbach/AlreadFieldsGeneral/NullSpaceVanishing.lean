import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives2
import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldGaussianGeometry2
import Conjectures.Goldbach.AlreadFieldsGeneral.WittAuxiliaryPolynomials4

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

/- P.M44421 -/
/- 研究维特坐标多项式的求值及平移。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 finrankAux)
section chain
variable {ι κ φ : Type} {n s k : ℕ}
/-- 由定义得和式恒等式。 -/
theorem nullEq_2 (p : ℕ) [Fact p.Prime] (r : Pt p κ (psIdl (ResGeo.PFC p) fun _ : ι => n))
    (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → psIdl (ResGeo.PFC p) fun _ : ι => n) (j : ℕ) :
    null p (ResGeo.PFC p) n k r τ γ U (j + 1) =
        null p (ResGeo.PFC p) n k r τ γ U j ⊔ submSubfield_8 p n k r τ γ U j :=
  rfl
/-- 分情形证明所需的i存在。 -/
theorem nullNeSubfield (p : ℕ) [Fact p.Prime] (r : Pt p κ (psIdl (ResGeo.PFC p) fun _ : ι => n))
    (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → psIdl (ResGeo.PFC p) fun _ : ι => n) (w : Pt p ι (ResGeo.PFC p)) :
    ∀ (j : ℕ) (F : psIdl (ResGeo.PFC p) fun _ : ι => n), F ∈ null p (ResGeo.PFC p) n k r τ γ U j →
      ev (ResGeo.PFC p) (fun _ : ι => n) w F ≠ 0 →
      ∃ i < j, ∃ G ∈ submSubfield_8 p n k r τ γ U i, ev (ResGeo.PFC p) (fun _ : ι => n) w G ≠ 0
  | 0, F, hF, hNeA => by
    have h0 : F = 0 := (Submodule.mem_bot _).1 hF
    exact (hNeA (by rw [h0, map_zero])).elim
  | j + 1, F, hF, hNeA => by
    rw [nullEq_2] at hF
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
    by_cases hb0Aux : ev (ResGeo.PFC p) (fun _ : ι => n) w b = 0
    · have ha0 : ev (ResGeo.PFC p) (fun _ : ι => n) w a ≠ 0 := by
        intro h; exact hNeA (by rw [map_add, h, hb0Aux, add_zero])
      obtain ⟨i, hi, G, hG, hG0Aux⟩ := nullNeSubfield p r τ γ U w j a ha ha0
      exact ⟨i, Nat.lt_succ_of_lt hi, G, hG, hG0Aux⟩
    · exact ⟨j, Nat.lt_succ_self j, b, hb, hb0Aux⟩
end chain
section constants
/-- 由mvPolyBound推出mvPolyBound非负。 -/
private theorem valueNonneg_52 (k s j : ℕ) : 0 ≤ mvPolyBound k s j := by
  unfold mvPolyBound mvPolyGt eCCore
  split_ifs
  · exact le_rfl
  · positivity
/-- 由eCCore推出eCCore非负。 -/
theorem valueNonneg_99 (k : ℕ) : 0 ≤ eCCore k := by
  unfold eCCore; positivity
/-- 由线性关系推出intermediateFieldIoc的上界。 -/
theorem intermediateFieldBound_3 {k s : ℕ} (hθ : 0 < intermediateFieldAux_2 k s) (j : ℕ) : intermediateFieldAux_2 k s ≤ intermediateFieldIoc k s j := by
  unfold intermediateFieldIoc
  have : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  exact le_mul_of_one_le_left hθ.le (by linarith)
/-- 由mul_nonneg推出大小关系。 -/
theorem intermediateFieldBound_2 (k s j : ℕ) : intermediateFieldAux_2 k s ≤ intermediateFieldIoc_2 k s j := by
  unfold intermediateFieldIoc_2
  refine le_add_of_nonneg_right (mul_nonneg ?_ (Finset.sum_nonneg fun i _ => valueNonneg_52 k s i))
  unfold mvPolyGt; positivity
/-- 由线性关系推出arithConstantTuple的上界。 -/
theorem unfoldDivLeDivOfNonnegRightLe {k s i j : ℕ} (hij : i ≤ j) : arithConstantTuple k s i ≤ arithConstantTuple k s j := by
  unfold arithConstantTuple
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (valueNonneg_52 k s 1) (valueNonneg_99 k))
  refine pow_le_pow_right₀ ?_ (by omega)
  have : 0 ≤ (k : ℝ) ^ 2 / (3 * eCCore k) :=
      div_nonneg (sq_nonneg _) (by have := valueNonneg_99 k; positivity)
  linarith
end constants
section count
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
/-- 用外延性验证差恒等式。 -/
theorem univMemFilter (hs : 0 < s) : subgroupAux_10 (ι := ι) (φ := φ) κ (⟨s - 1, by omega⟩ : Fin s) =
    Finset.univ := by
  ext l
  simp only [subgroupAux_10, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  rcases l with m | c | castGt | matrixMvPoly | u
  · trivial
  · trivial
  · trivial
  · exact Fin.le_iff_val_le_val.2 (by have := matrixMvPoly.1.isLt; simp only; omega)
  · trivial
/-- 由多项式不等式推出基数的上界。 -/
theorem cardLePow_7 (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k)
    (hn : n ≤ k) (hs : s ≤ k) : Fintype.card (inrE (subgroupAux_11 ι κ φ n s)) ≤
        (4 * k ^ 2 + 2 * k + 1) * k := by
  have e : inrE (subgroupAux_11 ι κ φ n s) ≃ Σ l, Fin (subgroupAux_11 ι κ φ n s l) :=
    { toFun := fun v => ⟨v.1.1, ⟨v.1.2, v.2⟩⟩
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => Fintype.card_fin _)) ?_
  simp only [Fintype.sum_sum_type, subgroupAux_11, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul, Fintype.card_unit, mul_one, Fintype.card_sum]
  have h1 := Nat.mul_le_mul hι hn
  have h2 := Nat.mul_le_mul hκ hn
  have h3 := Nat.mul_le_mul hs hφ
  have h4 := Nat.mul_le_mul (Nat.mul_le_mul hs hι) hn
  have h5 : k * k ≤ k * k * k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h]
    · exact Nat.le_mul_of_pos_right _ h
  nlinarith
/-- 改写后证明维数为正。 -/
theorem finrankPos_2 {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ) {N : ℝ}
    (hN : 0 < N) : 0 < Module.finrank (ResGeo.PFC p) (DualCarrier p dep (ResGeo.PFC p) N) := by
  rw [Subspace.dual_finrank_eq]
  have h1 : (1 : psIdl (ResGeo.PFC p) dep) ∈ smDep5 p dep (ResGeo.PFC p) N := by
    rw [depIffSupp4]
    intro a ha
    rw [support_one, Finset.mem_singleton] at ha
    subst ha
    simpa [idlEqP] using hN
  exact Module.finrank_pos_iff_exists_ne_zero.2
      ⟨⟨1, h1⟩, fun h => one_ne_zero (congrArg Subtype.val h)⟩
/-- 由线性关系推出属于smDep。 -/
theorem rMemSubmDep {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {K : Type}
    [CommRing K]
    {θ N μ : ℝ} (T : Finset ι) (hN : 0 ≤ N) (hμ : θ ≤ μ) {R : psIdl K dep}
    (hR : R ∈ smDep6 p dep K 1 (θ * N)) :
    R ∈ smDep p dep K (valLtOne2 T) (μ * N) ∧ R ∈ smDep p dep K 1 (μ * N) := by
  have hMulEqMulLeMulOfNonnegRight_4 : θ * N ≤ μ * N := mul_le_mul_of_nonneg_right hμ hN
  constructor
  · rw [depIffSupp]
    intro a ha
    have h1 : idlEqP p (valLtOne2 T) a ≤ idlEqP p 1 a :=
      suppLeSumLe (fun l => by unfold valLtOne2; split_ifs <;> simp) a
    linarith [(depIffSupp4.1 hR) a ha]
  · rw [depIffSupp]
    intro a ha
    linarith [(depIffSupp4.1 hR) a ha]
end count
end Arithmetic.ConstTuple
end
end

/- P.M20063 -/
/- 比较迭代常数与显式幂塔。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.AtomDep
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 finrankAux)
/-- 汇集sz、normLePow等数据。 -/
class CardAbs where
  sz : ℕ → ℕ
  exists_ne_zero_ne_one : ∀ k, 100 * k ^ 3 + 24 ≤ sz k
  normLePow : ℕ → ℕ → ℕ → ℕ
  powBoundAux_92 : ∀ d n M, normLePow d n M ≤ arTuple2 d n M
variable [CardAbs]
/-- 由Fin构造CardZModCond。 -/
abbrev CardZModCond (ι φ : Type) (s k : ℕ) : Type :=
  (ι → Fin (CardAbs.sz k)) × (Fin s → Fin (k * k * CardAbs.sz k + 1)) × (Fin s → φ → Fin (k + 1)) ×
      (Fin s → φ → Bool)
/-- 由CardAbs.normLePow构造resultantIffRoots。 -/
def resultantIffRoots (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := CardAbs.normLePow (Fintype.card ι) n (intermediateFieldAux_7 k s)
/-- 由castLE构造traceEnd_2。 -/
def traceEnd_2 {ι : Type} [Fintype ι] {n s k : ℕ} (g : ι → Fin (resultantIffRoots ι n s k + 1)) (m : ι) :
    Fin (trEnd ι n s k + 1) :=
  (g m).castLE (Nat.succ_le_succ (CardAbs.powBoundAux_92 _ _ _))
section subgroupElim_2
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
/-- 汇集le、pos等数据。 -/
structure toAffPt2 : Prop where
  le : s ≤ k
  pos : 0 < intermediateFieldAux_2 k s
  count : arithConstantTuple k s s / CardAbs.sz k < (intermediateFieldAux_2 k s / 2) ^ Fintype.card (inrE (subgroupAux_11 ι κ φ n s))
  theta : 3 ≤ intermediateFieldAux_2 k s * CardAbs.sz k
  normLePow : resultantIffRoots ι n s k < CardAbs.sz k
  log : (k + 1 : ℝ) * Real.log ((gBCore (Fintype.card ι) n k s + 2) * (k + 1)) + 2 ≤
      eCCore k / k * CardAbs.sz k
  unifEqRoot : (k + 2) ^ s * ((1 + (resultantIffRoots ι n s k + 1) ^ Fintype.card ι) + 4) ≤ CardAbs.sz k
variable {ι κ φ s k}
/-- 由比值定义maxSubgroup。 -/
def maxSubgroup (x : CardZModCond ι φ s k) (l : ι) : ℝ≥0 := ((max 2 (x.1 l : ℕ) : ℕ) : ℝ≥0) / (CardAbs.sz k : ℝ≥0)
/-- 定义subgroupAux_14的取值规则。 -/
def subgroupAux_14 (x : CardZModCond ι φ s k) : sgA ι κ φ s → ℝ≥0
  | .inl l => maxSubgroup x l
  | .inr (.inr (.inr (.inl (_, l)))) => maxSubgroup x l
  | _ => 1
/-- 由比值定义subEvalEq。 -/
def subEvalEq (x : CardZModCond ι φ s k) (i : Fin s) : ℝ := (x.2.1 i : ℕ) / (CardAbs.sz k : ℝ)
variable (κ)
open Classical in
/-- 逐点定义sections。 -/
def singleLe (i : Fin s) : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k))) :=
  .sm45 (.atom (.t (.inr (.inr (i, fun _ => 0))) (subgroupAux_10 κ i) (2 * intermediateFieldAux_2 k s)))
    ((Finset.univ : Finset (ι → Fin (resultantIffRoots ι n s k + 1))).toList.map fun g =>
      .atom (.t (.inr (.inr (i, traceEnd_2 g))) (subgroupAux_10 κ i) (2 * intermediateFieldAux_2 k s)))
open Classical in
/-- 按条件分段定义subgroupAux_25。 -/
def subgroupAux_25 (x : CardZModCond ι φ s k) (i : Fin s) : sgA ι κ φ s → ℝ≥0 :=
  fun l => if l ∈ subgroupAux_10 κ i then subgroupAux_14 x l else 0
open Classical in
/-- 逐点定义subgroupElim_4。 -/
def subgroupElim_4 (x : CardZModCond ι φ s k) (i : Fin s) (Pre : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))) :
    SmRules (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)) where
  z := .inr (.inl i)
  T := subgroupAux_10 κ i
  θ := intermediateFieldAux_2 k s
  ω := subgroupAux_25 κ x i
  γ := intermediateFieldAux_14 k s (i + 1) (subEvalEq x i)
  pl := ((Finset.univ : Finset φ).toList.filter fun f => x.2.2.2 i f).map fun f =>
    { ϖ := .inr (.inr (.inl (i, f))), g := maxIntermediateField k s (i + 1) (x.2.2.1 i f), P :=
        Pre ⊓ singleLe κ n i ⊓ natAddZeta κ n }
/-- 定义subgroupElim_3的取值规则。 -/
def subgroupElim_3 (x : CardZModCond ι φ s k) : ℕ → sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))
  | 0 => natAddZeta κ n
  | j + 1 => if h : j < s then subgroupElim_3 x j ⊓ (subgroupElim_4 κ n x ⟨j, h⟩ (subgroupElim_3 x j)).K (.inl ()) else subgroupElim_3 x j
/-- 由subgroupElim_4构造sgElim。 -/
def sgElim (x : CardZModCond ι φ s k) (i : Fin s) : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k))) :=
  (subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)).K (.inl ())
variable (ι φ s k)
open Classical in
/-- 逐点定义subgroupElim_2。 -/
def subgroupElim_2 (x : CardZModCond ι φ s k) : FinRules where
  ι := sgA ι κ φ s
  V := elim6 ι s (trEnd ι n s k)
  fin := inferInstance
  dec := decAux_2 ι κ φ s
  k := CardAbs.sz k
  n := n
  dep := subgroupAux_11 ι κ φ n s
  τ := subgroupAux_14 x
  o := .inl ()
  small := {v | ∀ i, v ≠ .inr (.inl i)}
  rules := (List.finRange s).map fun i => subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)
end subgroupElim_2
end Arithmetic.ConstTuple.AtomDep
end
end

/- P.M61888 -/
/- 用相对维数条件推导零空间中的消失结论。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.AtomDep
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 finrankAux)
open Arithmetic.E
variable [CardAbs]
section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
/-- 要求Fin等条件同时成立。 -/
def MaxSubgroupCond (x : CardZModCond ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + eCCore k / k ≤ maxSubgroup x l ∧ (maxSubgroup x l : ℝ) ≤ τ l + eCCore k / k + 3 / CardAbs.sz k) ∧
  (∀ i : Fin s, γ i + 2 * eCCore k ≤ subEvalEq x i)
open Classical in
/-- 要求Fin等条件同时成立。 -/
def FilterExpCond_3 (x : CardZModCond ι φ s k) (dq : Fin s → φ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i : Fin s, intermediateFieldAux_14 k s (i + 1) (subEvalEq x i) + mvPolyBound k s (i + 1) * eCCore k ≤
      ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
          dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f) ≤ mvPolyBound k s (i + 1) * (k : ℝ) ^ 2 / 3)
end
/-- 要求CardAbs.sz的上界。 -/
def CardSubgroupElimCond : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → toAffPt2 ι κ φ n s k →
  k < CardAbs.sz k ∧ ∀ x : CardZModCond ι φ s k, (subgroupElim_2 ι κ φ n s k x).ArBd
/-- 要求所需的x存在。 -/
def CardCond_14 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (s k : ℕ), Fintype.card ι ≤ k →
    Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (natIdealEq_2 : ℕ → φ → ℝ),
      (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ natIdealEq_2 j f ∧ natIdealEq_2 j f ≤ 1 / 4) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f,
        g j f * natIdealEq_2 j f) →
    ∃ x : CardZModCond ι φ s k, MaxSubgroupCond x g τ γ ∧ FilterExpCond_3 x (fun i f => natIdealEq_2 i f) ∧
      ∀ (i : Fin s) (f : φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1 / (CardAbs.sz k : ℝ) ≤ natIdealEq_2 i f)
/-- 要求属于smDep6。 -/
def CardPrimeCond_2 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CardZModCond ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ),
    MaxSubgroupCond x g τ γ → (CardAbs.sz k : ℝ) ≤ N →
        ∀ (i : Fin s) (m : ℕ) (P : Fin m → psIdl (ResGeo.PFC p) (fun _ : ι => n)),
    (m : ℝ) ≤ mvPolyBound k s (i + 1) * N → (∀ a, P a ∈ smDep p _ _ 1 k ⊓ smDep p _ _ τ (γ i)) →
    ∀ R : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s),
        R ∈ smDep p _ _ (valLtOne2 (subgroupAux_10 κ i)) (intermediateFieldIoc k s (i + 1) * N) →
      (∏ a, supId (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        smDep6 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (fun l => (subgroupAux_25 κ x i l : ℝ))
                (intermediateFieldAux_14 k s (i + 1) (subEvalEq x i) * N)
/-- 要求subgroupElim_2至多为一。 -/
def SubgroupElimCond : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
    (x : CardZModCond ι φ s k), 1 ≤ k →
  ∀ l, (subgroupElim_2 ι κ φ n s k x).τ l ≤ 1
end Arithmetic.ConstTuple.AtomDep
end
end

/- P.M19009 -/
/- 用相对维数条件推导零空间中的消失结论。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.AtomDep
open APF APF.PPM.WCP MvPolynomial
variable [CardAbs]
namespace DivLeDivOfNonnegLeftHQ
/-- 化简后证明intHt为零。 -/
theorem valueEqZero_128 : intHt 0 = 0 := by simp [intHt]
/-- 由多项式不等式推出intHt的上界。 -/
theorem logBound_44 (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    intHt (a : ℤ) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hB : (0:ℝ) ≤ B := Nat.cast_nonneg B
  have hALeB : (a:ℝ) ≤ B := by exact_mod_cast h
  have h1 : (1:ℝ) ≤ ((B:ℝ) + 2) * (k + 1) := by nlinarith
  have diffExp : 0 ≤ Real.log (((B:ℝ) + 2) * (k + 1)) := Real.log_nonneg h1
  have hmax : max 1 |((a : ℤ) : ℝ)| ≤ ((B:ℝ) + 2) * (k + 1) := by
    refine max_le h1 ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg a)]
    nlinarith
  have h2 : intHt (a : ℤ) ≤ Real.log (((B:ℝ) + 2) * (k + 1)) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  nlinarith
/-- 由多项式不等式推出对数的上界。 -/
theorem valEqZero23 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
    (hL : toAffPt2 ι κ φ n s k) (hk : 1 ≤ k) :
    (24 : ℝ) ≤ CardAbs.sz k ∧ 2 / (CardAbs.sz k : ℝ) ≤ eCCore k / k ∧ eCCore k / k ≤ 1 / 12 ∧
    (k + 1 : ℝ) * Real.log ((gBCore (Fintype.card ι) n k s + 2) * (k + 1)) + 2 ≤
        eCCore k / k * CardAbs.sz k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk3 : (1:ℝ) ≤ (k:ℝ) ^ 3 := one_le_pow₀ hk'
  have he : eCCore k / k = 1 / (12 * (k:ℝ) ^ 3) := by unfold eCCore; ring
  have hpos : (0:ℝ) < 12 * (k:ℝ) ^ 3 := by positivity
  have zModCastHom_3 : 24 * (k:ℝ) ^ 3 ≤ CardAbs.sz k := by
    exact_mod_cast (show 24 * k ^ 3 ≤ CardAbs.sz k by have := CardAbs.exists_ne_zero_ne_one k; omega)
  refine ⟨by nlinarith, ?_, ?_, hL.log⟩
  · rw [he, div_le_div_iff₀ (by linarith) hpos]; nlinarith
  · rw [he, div_le_div_iff₀ hpos (by norm_num)]; nlinarith
/-- 由线性关系推出乘积的上界。 -/
theorem hasDerivAtGtAeval {a τ t e R J : ℝ} (hJA : 0 ≤ J) (ha : a ≤ τ * J) (ht : τ + e ≤ t) (he : 1 / R ≤ e) :
    a ≤ (t - 1 / R) * J := by
  have h := mul_le_mul_of_nonneg_right (show τ ≤ t - 1 / R by linarith) hJA
  linarith
/-- 由多项式不等式推出乘积的上界。 -/
theorem arrEq {a t R J : ℝ} (ht : t = 1) (hJA : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 3 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 hJA
  nlinarith
/-- 由多项式不等式推出乘积的上界。 -/
theorem mulBoundAux_16 {a t R J : ℝ} (ht : t = 1) (hJA : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    2 * a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 hJA
  nlinarith
/-- 由多项式不等式推出乘积的上界。 -/
theorem intermediateFieldBound {a L Q R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ L) (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12)
    (hR : 0 < R) (hJA : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h1 : L ≤ R := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left (ha.trans h1) hQ
  nlinarith
/-- 由多项式不等式推出乘积的上界。 -/
theorem valuationBound_18 {a L Q Q' R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ J / Q' + L) (hQ' : (Q + 1) * R ≤ Q')
    (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (hJA : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have hIdealEqPosOfNeZero : 0 < R := by linarith
  have hJ0Aux : 0 ≤ J := by nlinarith
  have hLtOfLtOfLeEq_12 : 0 < Q' := by nlinarith
  have h1 : Q / Q' ≤ 1 / R := by rw [div_le_div_iff₀ hLtOfLtOfLeEq_12 hIdealEqPosOfNeZero]; nlinarith
  have h1Core : Q * (J / Q') ≤ J / R := by
    have := mul_le_mul_of_nonneg_right h1 hJ0Aux
    calc Q * (J / Q') = Q / Q' * J := by ring
      _ ≤ 1 / R * J := this
      _ = J / R := by ring
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left hJ0Aux (by norm_num) hR
  have h3 : L ≤ R / 12 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hQ
  have h5 := mul_le_mul_of_nonneg_left ha hQ
  have h6Aux : Q * R ≤ J := by nlinarith
  nlinarith
end DivLeDivOfNonnegLeftHQ
end Arithmetic.ConstTuple.AtomDep
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.AtomDep
open APF APF.PPM.WCP MvPolynomial
variable [CardAbs]
section arith
/-- 由整数约束推出CardAbs.sz的上界。 -/
theorem factorialBoundLe (k : ℕ) : 2 ≤ CardAbs.sz k := by have := CardAbs.exists_ne_zero_ne_one k; omega
/-- 由整数约束推出幂的上界。 -/
theorem powBoundAux_271 (k : ℕ) : 36 * k ^ 3 ≤ CardAbs.sz k := by have := CardAbs.exists_ne_zero_ne_one k; omega
/-- 由整数约束推出CardAbs.sz的上界。 -/
private theorem arithConstantTupleLt (k : ℕ) : (0 : ℝ) < CardAbs.sz k := by
  have := factorialBoundLe k
  exact_mod_cast (show 0 < CardAbs.sz k by omega)
/-- 由多项式不等式推出乘积的上界。 -/
theorem mulBoundAux_62 {k : ℕ} (hk : 0 < k) : (3 * k : ℝ) / CardAbs.sz k ≤ eCCore k := by
  have hR : (36 * (k : ℝ) ^ 3) ≤ CardAbs.sz k := by exact_mod_cast powBoundAux_271 k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hIdealEqPosOfNeZero := arithConstantTupleLt k
  have hk2Aux : (0 : ℝ) < 12 * (k : ℝ) ^ 2 := by positivity
  rw [eCCore, div_le_div_iff₀ hIdealEqPosOfNeZero hk2Aux]
  nlinarith
/-- 改写后证明该量为正。 -/
theorem valuePos_58 {k : ℕ} (s : ℕ) (hk : 0 < k) : 0 < intermediateFieldAux_2 k s := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hq : 0 < mvPolyGt k := by unfold mvPolyGt; positivity
  have he : 0 < eCCore k := by unfold eCCore; positivity
  have hc : 0 < mvPolyBound k s 1 := by
    unfold mvPolyBound
    rw [if_neg one_ne_zero]
    positivity
  unfold intermediateFieldAux_2
  positivity
end arith
section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]
/-- 改写后证明maxSubgroup至多为一。 -/
theorem oneBound_99 (x : CardZModCond ι φ s k) (l : ι) : (maxSubgroup x l : ℝ) ≤ 1 := by
  have h2 := factorialBoundLe k
  have hx : (x.1 l : ℕ) < CardAbs.sz k := (x.1 l).isLt
  have hle : (max 2 (x.1 l : ℕ) : ℕ) ≤ CardAbs.sz k := max_le h2 hx.le
  simp only [maxSubgroup, NNReal.coe_div, NNReal.coe_natCast]
  rw [div_le_one (arithConstantTupleLt k)]
  exact_mod_cast hle
/-- 化简后证明subgroupAux_14至多为一。 -/
private theorem subgroupLeOne (x : CardZModCond ι φ s k) (l : sgA ι κ φ s) : (subgroupAux_14 x l : ℝ) ≤ 1 := by
  rcases l with l | c | pf | ⟨j, l⟩ | u
  · exact oneBound_99 x l
  · simp [subgroupAux_14]
  · simp [subgroupAux_14]
  · exact oneBound_99 x l
  · simp [subgroupAux_14]
/-- 化简后证明subgroupAux_25恒等式。 -/
theorem inlEq_20 (x : CardZModCond ι φ s k) (i : Fin s) (l : ι) : (subgroupAux_25 κ x i (.inl l) : ℝ) = maxSubgroup x l := by
  have hT : (Sum.inl l : sgA ι κ φ s) ∈ subgroupAux_10 κ i := by simp [subgroupAux_10]
  simp only [subgroupAux_25, hT, ↓reduceIte]
  rfl
/-- 分情形证明subgroupAux_25的上界。 -/
theorem reduceIteLe (x : CardZModCond ι φ s k) (i : Fin s) (l : sgA ι κ φ s) :
    (subgroupAux_25 κ x i l : ℝ) ≤ valLtOne2 (subgroupAux_10 κ i) l := by
  by_cases h : l ∈ subgroupAux_10 κ i
  · simp only [subgroupAux_25, valLtOne2, h, ↓reduceIte]
    exact subgroupLeOne x l
  · simp [subgroupAux_25, valLtOne2, h]
/-- 用归纳法证明和式恒等式。 -/
theorem addEq_154 {ι' : Type} {dep : ι' → ℕ} (τ : ι' → ℝ) (c : ℝ) (b : ProjH dep) :
    idlEqP p (fun l => τ l + c) b = idlEqP p τ b + c * idlEqP p 1 b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [idlEqP]
  | add a b ha hb =>
    rw [mLeAdd, mLeAdd, mLeAdd, ha, hb]; ring
  | single v e =>
    simp only [idlEqP, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply]; ring
omit [Fact p.Prime] in
/-- 用外延性验证Function.Injective。 -/
theorem injectiveAux_53 : Function.Injective (elimInrSubgroup (ι := ι) (κ := κ) (φ := φ) (s := s) n) := by
  intro v w h
  have h' := congrArg (fun u : inrE (subgroupAux_11 ι κ φ n s) => u.1) h
  simp only [elimInrSubgroup, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact Subtype.ext (Prod.ext h'.1 h'.2)
/-- 用归纳法证明idlEqP恒等式。 -/
theorem finsuppMapDomain_2 (ω : sgA ι κ φ s → ℝ) (b : ProjH (fun _ : ι => n)) :
    idlEqP p ω (Finsupp.mapDomain (elimInrSubgroup (κ := κ) (φ := φ) (s := s) n) b) =
            idlEqP p (fun l => ω (.inl l)) b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [idlEqP]
  | add a b ha hb => rw [Finsupp.mapDomain_add, mLeAdd, mLeAdd, ha, hb]
  | single v e =>
    rw [Finsupp.mapDomain_single]
    simp only [idlEqP, Finsupp.weight_single]
    rfl
/-- 改写后证明属于smDep。 -/
theorem supEq_9 {ω : sgA ι κ φ s → ℝ} {γ : ℝ} {P : psIdl (ResGeo.PFC p) (fun _ : ι => n)}
    (h : P ∈ smDep p _ (ResGeo.PFC p) (fun l => ω (.inl l)) γ) :
    supId (κ := κ) (φ := φ) (s := s) p n P ∈ smDep p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) ω γ := by
  classical
  refine depIffSupp.2 fun a ha => ?_
  change a ∈ (rename (elimInrSubgroup (κ := κ) (φ := φ) (s := s) n) P).support at ha
  rw [support_rename_of_injective injectiveAux_53] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  rw [finsuppMapDomain_2]
  exact depIffSupp.1 h b hb
/-- 整理多项式得属于smDep。 -/
theorem prodMemDep {K : Type} [CommRing K] {ι' : Type} {dep : ι' → ℕ} {ω : ι' → ℝ} {γ : ℝ} :
    ∀ (m : ℕ) (Q : Fin m → psIdl K dep), (∀ a, Q a ∈ smDep p dep K ω γ) → ∏ a, Q a ∈ smDep p dep K ω (m * γ)
  | 0, Q, _ => by
    rw [Fin.prod_univ_zero]
    simpa using powDep (Submodule.zero_mem (smDep p dep K ω γ)) 0
  | m + 1, Q, h => by
    rw [Fin.prod_univ_succ]
    have hh := mulDep (h 0) (prodMemDep m (fun a => Q a.succ) fun a => h a.succ)
    have e : ((m + 1 : ℕ) : ℝ) * γ = γ + m * γ := by push_cast; ring
    rw [e]
    exact hh
end
/-- 清分母后证明CardPrimeCond_2。 -/
theorem ltOfLtOfLeUnfold : CardPrimeCond_2 := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk g τ γ x p _ N elimSym_2 hN i m P hm hP R hR
  have hk : 0 < k := lt_of_lt_of_le hn hnk
  have hValueEqZero_15 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨-, hfτ, hAevalNeZero_6⟩ := elimSym_2
  have hUnfoldEq_8 : 0 ≤ subEvalEq x i := by unfold subEvalEq; positivity
  have hExpEq_2 := mulBoundAux_62 hk
  have he : 0 ≤ eCCore k := by unfold eCCore; positivity
  have hfac : ∀ a, supId (κ := κ) (φ := φ) (s := s) p n (P a) ∈
      smDep p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (fun l => (subgroupAux_25 κ x i l : ℝ)) (subEvalEq x i) := by
    intro a
    apply supEq_9
    refine depIffSupp.2 fun b hb => ?_
    have h1 : idlEqP p 1 b ≤ k := depIffSupp.1 (hP a).1 b hb
    have h2 : idlEqP p τ b ≤ γ i := depIffSupp.1 (hP a).2 b hb
    have hc : 0 ≤ eCCore k / k + 3 / CardAbs.sz k := by unfold eCCore; positivity
    have h3 : (eCCore k / k + 3 / CardAbs.sz k) * idlEqP p 1 b ≤ (eCCore k / k + 3 / CardAbs.sz k) * k :=
      mul_le_mul_of_nonneg_left h1 hc
    have lamAux_86 : eCCore k / k * k = eCCore k := by field_simp
    have lamAux_87 : 3 / (CardAbs.sz k : ℝ) * k = 3 * k / CardAbs.sz k := by ring
    have h4 : (eCCore k / k + 3 / CardAbs.sz k) * k = eCCore k + 3 * k / CardAbs.sz k := by rw [add_mul, lamAux_86, lamAux_87]
    have h5 := hAevalNeZero_6 i
    have key : idlEqP p (fun l => τ l + (eCCore k / k + 3 / CardAbs.sz k)) b ≤ subEvalEq x i := by
      rw [addEq_154]
      linarith
    refine (suppLeSumLe (fun l => ?_) b).trans key
    show (subgroupAux_25 κ x i (.inl l) : ℝ) ≤ _
    rw [inlEq_20]
    linarith [(hfτ l).2]
  have hprodA := prodMemDep m (fun a => supId (κ := κ) (φ := φ) (s := s) p n (P a)) hfac
  have hR' := SuppWt.qMemDep2 (reduceIteLe (κ := κ) x i) le_rfl hR
  have hmul := mulDep hprodA hR'
  have hθ := valuePos_58 s hk
  have hNpos : 0 < N := lt_of_lt_of_le (arithConstantTupleLt k) hN
  have hmgCore := mul_le_mul_of_nonneg_right hm hUnfoldEq_8
  have hNBound_7 := mul_pos hθ hNpos
  refine depIffSupp4.2 fun a ha => ?_
  have hd := depIffSupp.1 hmul a ha
  unfold intermediateFieldAux_14
  nlinarith
end Arithmetic.ConstTuple.AtomDep
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.AtomDep
variable [CardAbs]
/-- 由整数约束推出幂的上界。 -/
theorem powBoundAux_257 (k : ℕ) : 100 * k ^ 3 ≤ CardAbs.sz k := by have := CardAbs.exists_ne_zero_ne_one k; omega
/-- 由多项式不等式推出幂为正。 -/
theorem powPos_5 (k s j : ℕ) (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjs : j ≤ s) :
    0 < mvPolyBound k s j ∧ 0 ≤ mvPolyBound k s (j - 1) ∧ mvPolyBound k s (j - 1) ≤ mvPolyBound k s j * (1 / (12 * (k : ℝ) ^ 4)) ∧
      0 ≤ intermediateFieldAux_2 k s ∧ intermediateFieldAux_2 k s ≤ mvPolyBound k s j * (1 / (12 * (k : ℝ) ^ 4)) / 20 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have hq : 0 < 1 / (4 * mvPolyGt k) := by
    unfold mvPolyGt; apply one_div_pos.mpr; nlinarith
  have hr : eCCore k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold eCCore; ring
  have h12 : (0 : ℝ) < 12 * (k : ℝ) ^ 4 := mul_pos (by norm_num) (pow_pos hK0 4)
  have hr0 : 0 < 1 / (12 * (k : ℝ) ^ 4) := one_div_pos.mpr h12
  have hr1 : 1 / (12 * (k : ℝ) ^ 4) ≤ 1 := by
    rw [div_le_one h12]
    have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hK
    linarith
  have hcj : mvPolyBound k s j = 1 / (4 * mvPolyGt k) * (1 / (12 * (k : ℝ) ^ 4)) ^ (s - j) := by
    unfold mvPolyBound; rw [if_neg (by omega), hr]
  have hc1 : mvPolyBound k s 1 = 1 / (4 * mvPolyGt k) * (1 / (12 * (k : ℝ) ^ 4)) ^ (s - 1) := by
    unfold mvPolyBound; rw [if_neg (by omega), hr]
  have hcpos : 0 < mvPolyBound k s j := by rw [hcj]; exact mul_pos hq (pow_pos hr0 _)
  have hMulPosEq_3 : 0 < mvPolyBound k s 1 := by rw [hc1]; exact mul_pos hq (pow_pos hr0 _)
  have hprev : 0 ≤ mvPolyBound k s (j - 1) ∧ mvPolyBound k s (j - 1) ≤ mvPolyBound k s j * (1 / (12 * (k : ℝ) ^ 4)) := by
    rcases Nat.lt_or_ge 1 j with h | h
    · have hc' : mvPolyBound k s (j - 1) = 1 / (4 * mvPolyGt k) * (1 / (12 * (k : ℝ) ^ 4)) ^ (s - (j - 1)) := by
        unfold mvPolyBound; rw [if_neg (by omega), hr]
      have hsj : s - (j - 1) = s - j + 1 := by omega
      rw [hc', hsj, pow_succ, hcj]
      exact ⟨mul_nonneg hq.le (mul_nonneg (pow_nonneg hr0.le _) hr0.le), le_of_eq (by ring)⟩
    · have h0 : mvPolyBound k s (j - 1) = 0 := by
        have : j - 1 = 0 := by omega
        rw [this]; unfold mvPolyBound; simp
      rw [h0]
      exact ⟨le_refl 0, mul_nonneg hcpos.le hr0.le⟩
  have intermediateFieldAdjoin_53 : intermediateFieldAux_2 k s = mvPolyBound k s 1 * (1 / (12 * (k : ℝ) ^ 4)) / 20 := by
    unfold intermediateFieldAux_2; rw [← hr]; ring
  have hValuationEq_20 : mvPolyBound k s 1 ≤ mvPolyBound k s j := by
    rw [hc1, hcj]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1 (by omega)) hq.le
  refine ⟨hcpos, hprev.1, hprev.2, ?_, ?_⟩
  · rw [intermediateFieldAdjoin_53]; exact div_nonneg (mul_nonneg hMulPosEq_3.le hr0.le) (by norm_num)
  · rw [intermediateFieldAdjoin_53]
    have := mul_le_mul_of_nonneg_right hValuationEq_20 hr0.le
    linarith
/-- 由多项式不等式推出乘积的上界。 -/
theorem addLeS_2 (K R w c e c1 polyMvP mu ga placeMaxMembership S : ℝ) (hK : 1 ≤ K) (hR : 100 * K ^ 3 ≤ R) (hw : 0 ≤ w)
    (hc : c = 12 * K ^ 4 * w) (he : e = 1 / (12 * K ^ 2)) (hC1Nonneg : 0 ≤ c1) (hc1 : c1 ≤ w)
    (hValueNonneg_62 : 0 ≤ polyMvP) (intermediateFieldAdjoin_53 : polyMvP ≤ w / 20) (hmuCore : mu ≤ (1 + 2 * K) * polyMvP) (hGaNonneg : 0 ≤ ga)
    (hga : ga ≤ K ^ 2 / 4) (hAddBound_25 : placeMaxMembership ≤ ga + 2 * e + 1 / R)
    (hS : (c - 2 * c1 - 4 * polyMvP) * (ga + 1 / K - K ^ 2 * (1 / R)) - K * polyMvP ≤ S) :
    c * placeMaxMembership + mu + polyMvP + c * e ≤ S := by
  subst hc he
  have hK0 : 0 < K := by linarith
  have subgroupAux_124 : 1 ≤ K ^ 3 := one_le_pow₀ hK
  have hR0Aux : 0 < R := by linarith
  have hv0Aux : 0 ≤ 1 / R := one_div_nonneg.mpr hR0Aux.le
  have hu1 : 1 / K ≤ 1 := by rw [div_le_one hK0]; exact hK
  have hKu : K * (1 / K) = 1 := mul_one_div_cancel hK0.ne'
  have h12 : 12 * K ^ 2 * (1 / (12 * K ^ 2)) = 1 :=
    mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 2)).ne'
  have hF : 100 * K ^ 3 * (1 / R) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hR hv0Aux
    have hValueEqZero_16 : R * (1 / R) = 1 := mul_one_div_cancel hR0Aux.ne'
    linarith
  have hExpEqExpLeExp_2 : 0 ≤ K * w := mul_nonneg hK0.le hw
  have hPowEqMulNonneg_3 : 0 ≤ K ^ 3 * w := mul_nonneg (pow_nonneg hK0.le 3) hw
  have hcoordEach := mul_le_mul_of_nonneg_left hF hExpEqExpLeExp_2
  have NumLam := mul_le_mul_of_nonneg_left hF hPowEqMulNonneg_3
  have E1Core : K ^ 4 * w * (1 / K) = K ^ 3 * w := by linear_combination (K ^ 3 * w) * hKu
  have E2 : K ^ 4 * w * (1 / (12 * K ^ 2)) = K ^ 2 * w / 12 := by
    linear_combination (K ^ 2 * w / 12) * h12
  have colEqMemValRing : c1 * (1 / K) ≤ c1 := mul_le_of_le_one_right hC1Nonneg hu1
  have BinaryPolyCore : polyMvP * (1 / K) ≤ polyMvP := mul_le_of_le_one_right hValueNonneg_62 hu1
  have subIff : 0 ≤ c1 * (K ^ 2 * (1 / R)) := mul_nonneg hC1Nonneg (mul_nonneg (by positivity) hv0Aux)
  have ModelSpecCond : 0 ≤ polyMvP * (K ^ 2 * (1 / R)) := mul_nonneg hValueNonneg_62 (mul_nonneg (by positivity) hv0Aux)
  have ModelSpecCond_2 : c1 * ga ≤ w * (K ^ 2 / 4) := mul_le_mul hc1 hga hGaNonneg hw
  have AlgebraicNumbersSubgroupCond : polyMvP * ga ≤ w / 20 * (K ^ 2 / 4) := mul_le_mul intermediateFieldAdjoin_53 hga hGaNonneg (by linarith)
  have logLeFinrank_2 : K * polyMvP ≤ K * (w / 20) := mul_le_mul_of_nonneg_left intermediateFieldAdjoin_53 hK0.le
  have NumberFieldAlgebraicNumbersCond_3 : polyMvP ≤ K * polyMvP := le_mul_of_one_le_left hValueNonneg_62 hK
  have hMulEqMulLeMulOfNonnegLeft : 12 * K ^ 4 * w * placeMaxMembership ≤ 12 * K ^ 4 * w * (ga + 2 * (1 / (12 * K ^ 2)) + 1 / R) :=
    mul_le_mul_of_nonneg_left hAddBound_25 (mul_nonneg (by positivity) hw)
  have M0 : K ≤ K ^ 2 := by nlinarith
  have M1Core : K ^ 2 ≤ K ^ 3 := by nlinarith
  have M2 : K ^ 2 * w ≤ K ^ 3 * w := mul_le_mul_of_nonneg_right M1Core hw
  have M3Core : K * w ≤ K ^ 3 * w := mul_le_mul_of_nonneg_right (M0.trans M1Core) hw
  have NumberFieldValuationCond : w ≤ K ^ 3 * w := le_mul_of_one_le_left hw subgroupAux_124
  linarith
/-- 由线性关系推出属于max。 -/
theorem maxLePow_3 {φ : Type} [Fintype φ] (A : Finset φ) (K c b θ : ℝ) (G : φ → ℕ) (d : φ → ℝ)
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hb : b ≤ c) (hθ : 0 ≤ θ) (hcard : (Fintype.card φ : ℝ) ≤ K)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, (G f : ℝ) ≤ K) :
    ∑ f ∈ A, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ c * K ^ 2 / 3 := by
  have hKc : 0 ≤ K * c := mul_nonneg hK hc
  have htermA : ∀ f, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ 1 / 4 * (K * c) := by
    intro f
    have hG0Aux : (0 : ℝ) ≤ G f := Nat.cast_nonneg _
    have hm : max 0 ((G f : ℝ) * b - 4 * θ) ≤ K * c := by
      apply max_le hKc
      have : (G f : ℝ) * b ≤ (G f : ℝ) * c := mul_le_mul_of_nonneg_left hb hG0Aux
      have : (G f : ℝ) * c ≤ K * c := mul_le_mul_of_nonneg_right (hG f) hc
      linarith
    exact mul_le_mul (hd f).2 hm (le_max_left _ _) (by norm_num)
  have hMulNonnegEq_6 := mul_nonneg hK hKc
  calc ∑ f ∈ A, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ ∑ f, d f * max 0 ((G f : ℝ) * b - 4 * θ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
          (fun f _ _ => mul_nonneg (hd f).1 (le_max_left _ _))
    _ ≤ ∑ _f : φ, 1 / 4 * (K * c) := Finset.sum_le_sum (fun f _ => htermA f)
    _ = (Fintype.card φ : ℝ) * (1 / 4 * (K * c)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ K * (1 / 4 * (K * c)) := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ ≤ c * K ^ 2 / 3 := by linarith
/-- 由线性关系推出幂的上界。 -/
theorem powLeMax_5 {φ : Type} [Fintype φ] (A : Finset φ) (K R a θ γ : ℝ) (G : φ → ℕ) (d : φ → ℝ)
    (hK : 0 ≤ K) (hR0Aux : 0 < R) (ha : 0 ≤ a) (hθ : 0 ≤ θ) (hcard : (Fintype.card φ : ℝ) ≤ K)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, (G f : ℝ) ≤ K)
    (hA : ∀ f, f ∉ A → G f = 0 ∨ d f < 1 / R)
    (hsum : γ + 1 / K ≤ ∑ f, (G f : ℝ) * d f) :
    a * (γ + 1 / K - K ^ 2 * (1 / R)) - K * θ ≤ ∑ f ∈ A, d f * max 0 ((G f : ℝ) * a - 4 * θ) := by
  classical
  have hMulDistinct_2 : 0 ≤ K * (1 / R) := mul_nonneg hK (one_div_nonneg.mpr hR0Aux.le)
  have hdA : ∑ f ∈ A, d f ≤ K / 4 := by
    calc ∑ f ∈ A, d f ≤ ∑ f, d f :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun f _ _ => (hd f).1)
      _ ≤ ∑ _f : φ, (1 / 4 : ℝ) := Finset.sum_le_sum (fun f _ => (hd f).2)
      _ = (Fintype.card φ : ℝ) * (1 / 4) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K / 4 := by linarith
  have hex : ∑ f ∈ Aᶜ, (G f : ℝ) * d f ≤ K ^ 2 * (1 / R) := by
    have htermA : ∀ f ∈ Aᶜ, (G f : ℝ) * d f ≤ K * (1 / R) := by
      intro f hf
      rw [Finset.mem_compl] at hf
      rcases hA f hf with h | h
      · rw [h, Nat.cast_zero, zero_mul]; exact hMulDistinct_2
      · exact mul_le_mul (hG f) h.le (hd f).1 hK
    calc ∑ f ∈ Aᶜ, (G f : ℝ) * d f ≤ ∑ _f ∈ Aᶜ, K * (1 / R) := Finset.sum_le_sum htermA
      _ ≤ ∑ _f : φ, K * (1 / R) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hMulDistinct_2)
      _ = (Fintype.card φ : ℝ) * (K * (1 / R)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K * (K * (1 / R)) := mul_le_mul_of_nonneg_right hcard hMulDistinct_2
      _ = K ^ 2 * (1 / R) := by ring
  have hsplit : ∑ f ∈ A, (G f : ℝ) * d f + ∑ f ∈ Aᶜ, (G f : ℝ) * d f = ∑ f, (G f : ℝ) * d f :=
    Finset.sum_add_sum_compl A _
  have hinAux : γ + 1 / K - K ^ 2 * (1 / R) ≤ ∑ f ∈ A, (G f : ℝ) * d f := by linarith
  have hlowAux : ∑ f ∈ A, d f * ((G f : ℝ) * a - 4 * θ) ≤ ∑ f ∈ A,
      d f * max 0 ((G f : ℝ) * a - 4 * θ) :=
    Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hd f).1)
  have hexpAux : ∑ f ∈ A, d f * ((G f : ℝ) * a - 4 * θ) =
      a * ∑ f ∈ A, (G f : ℝ) * d f - 4 * θ * ∑ f ∈ A, d f := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun f _ => by ring)
  have h1 : a * (γ + 1 / K - K ^ 2 * (1 / R)) ≤ a * ∑ f ∈ A, (G f : ℝ) * d f :=
    mul_le_mul_of_nonneg_left hinAux ha
  have h2 : 4 * θ * ∑ f ∈ A, d f ≤ 4 * θ * (K / 4) := mul_le_mul_of_nonneg_left hdA (by linarith)
  linarith
/-- 先在任意有限集上估计加权和，再应用于筛出的指标。 -/
private theorem maxIntermediateFieldSumLe {φ : Type} [Fintype φ]
    (A : Finset φ) (k s : ℕ) (i : Fin s) (g : φ → ℕ) (d : φ → ℝ)
    (hφ : Fintype.card φ ≤ k) (hk : 1 ≤ k)
    (hd : ∀ f, g f ≤ k ∧ 0 ≤ d f ∧ d f ≤ 1 / 4) :
    ∑ f ∈ A, d f * maxIntermediateField k s (i + 1) (g f) ≤
      mvPolyBound k s (i + 1) * (k : ℝ) ^ 2 / 3 := by
  obtain ⟨hc, hprev, -, hθ, -⟩ := powPos_5 k s (↑i + 1) hk (by omega) (by omega)
  have hb : mvPolyBound k s (↑i + 1) - 2 * mvPolyBound k s (↑i + 1 - 1) -
      4 * intermediateFieldAux_2 k s ≤ mvPolyBound k s (↑i + 1) :=
    (sub_le_self _ (mul_nonneg (by norm_num) hθ)).trans (sub_le_self _ (mul_nonneg (by norm_num) hprev))
  unfold maxIntermediateField maxAux_7
  exact maxLePow_3 A (k : ℝ) (mvPolyBound k s (↑i + 1))
    (mvPolyBound k s (↑i + 1) - 2 * mvPolyBound k s (↑i + 1 - 1) - 4 * intermediateFieldAux_2 k s)
    (intermediateFieldAux_2 k s) g d (Nat.cast_nonneg _) hc.le hb hθ (Nat.cast_le.mpr hφ)
    (fun f => (hd f).2) (fun f => Nat.cast_le.mpr (hd f).1)
set_option maxHeartbeats 1000000 in
/-- 分情形证明CardCond_14。 -/
theorem oneLePow_2 : CardCond_14 := by
  intro ι φ _ _ s k _hι hφ hk _hs g τ γ natIdealEq_2 hτ hj
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have subgroupAux_124 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hK
  have hK2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hR : 100 * (k : ℝ) ^ 3 ≤ (CardAbs.sz k : ℝ) := by exact_mod_cast powBoundAux_257 k
  have hR0Aux : (0 : ℝ) < CardAbs.sz k := by linarith
  have hRangeMembership : (Fintype.card φ : ℝ) ≤ k := by exact_mod_cast hφ
  have heC : eCCore k = 1 / (12 * (k : ℝ) ^ 2) := rfl
  have he0 : 0 ≤ eCCore k := by rw [heC]; positivity
  have hOneDivEq : eCCore k ≤ 1 / 12 := by
    rw [heC]; apply one_div_le_one_div_of_le (by norm_num); nlinarith
  have mvPolyOptionEquivPoly : eCCore k / k ≤ 1 / 12 := le_trans (div_le_self he0 hK) hOneDivEq
  have hMulEqMulNonneg_9 : 0 ≤ eCCore k / k := div_nonneg he0 hK0.le
  have hZModEq_12 : ∀ j, j < s → ∑ f, (g j f : ℝ) * natIdealEq_2 j f ≤ (k : ℝ) ^ 2 / 4 := by
    intro j hj'
    have h := hj j hj'
    calc ∑ f, (g j f : ℝ) * natIdealEq_2 j f ≤ ∑ _f : φ, (k : ℝ) * (1 / 4) :=
          Finset.sum_le_sum (fun f _ => mul_le_mul (by exact_mod_cast (h.1 f).1) (h.1 f).2.2
            (h.1 f).2.1 hK0.le)
      _ = (Fintype.card φ : ℝ) * ((k : ℝ) * (1 / 4)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (k : ℝ) * ((k : ℝ) * (1 / 4)) := mul_le_mul_of_nonneg_right hRangeMembership (by positivity)
      _ = (k : ℝ) ^ 2 / 4 := by ring
  have hCardEq_22 : ∀ j, j < s → γ j ≤ (k : ℝ) ^ 2 / 4 := by
    intro j hj'
    have h1 := (hj j hj').2.2
    have h2 := hZModEq_12 j hj'
    have h3 : 0 ≤ 1 / (k : ℝ) := by positivity
    linarith
  have cardLeOfAddLeRight : ∀ l, ⌈(τ l + eCCore k / k) * (CardAbs.sz k : ℝ)⌉₊ < CardAbs.sz k := by
    intro l
    have hy0 : 0 ≤ (τ l + eCCore k / k) * (CardAbs.sz k : ℝ) := mul_nonneg (by linarith [(hτ l).1]) hR0Aux.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2 : (τ l + eCCore k / k) * (CardAbs.sz k : ℝ) ≤ (1 / 4 + 1 / 12) * (CardAbs.sz k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [(hτ l).2]) hR0Aux.le
    have h3 : (⌈(τ l + eCCore k / k) * (CardAbs.sz k : ℝ)⌉₊ : ℝ) < CardAbs.sz k := by linarith
    exact_mod_cast h3
  have hgq : ∀ i : Fin s, ⌈(γ i + 2 * eCCore k) * (CardAbs.sz k : ℝ)⌉₊ ≤ k * k * CardAbs.sz k := by
    intro i
    have hIsLtEq := hCardEq_22 i i.isLt
    have hValueNonneg_24 := (hj i i.isLt).2.1
    have hy0 : 0 ≤ (γ i + 2 * eCCore k) * (CardAbs.sz k : ℝ) := mul_nonneg (by linarith) hR0Aux.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2 : (γ i + 2 * eCCore k) * (CardAbs.sz k : ℝ) ≤ ((k : ℝ) ^ 2 / 4 + 1 / 6) * (CardAbs.sz k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hR0Aux.le
    have h4 : (CardAbs.sz k : ℝ) ≤ (k : ℝ) ^ 2 * (CardAbs.sz k : ℝ) := le_mul_of_one_le_left hR0Aux.le hK2
    have h3 : (⌈(γ i + 2 * eCCore k) * (CardAbs.sz k : ℝ)⌉₊ : ℝ) ≤ ((k * k * CardAbs.sz k : ℕ) : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast h3
  refine ⟨(fun l => ⟨⌈(τ l + eCCore k / k) * (CardAbs.sz k : ℝ)⌉₊, cardLeOfAddLeRight l⟩,
      fun i => ⟨⌈(γ i + 2 * eCCore k) * (CardAbs.sz k : ℝ)⌉₊, Nat.lt_succ_of_le (hgq i)⟩,
      fun i f => ⟨g i f, Nat.lt_succ_of_le ((hj i i.isLt).1 f).1⟩,
      fun i f => decide (1 ≤ g i f ∧ 1 / (CardAbs.sz k : ℝ) ≤ natIdealEq_2 i f)), ?_, ?_, ?_⟩
  · unfold MaxSubgroupCond
    refine ⟨?_, ?_, ?_⟩
    · intro i f h
      dsimp only at h ⊢
      simp only [decide_eq_true_eq] at h
      exact ⟨rfl, h.1⟩
    · intro l
      have hy0 : 0 ≤ (τ l + eCCore k / k) * (CardAbs.sz k : ℝ) :=
          mul_nonneg (by linarith [(hτ l).1]) hR0Aux.le
      have h1 := Nat.ceil_lt_add_one hy0
      have h0 := Nat.le_ceil ((τ l + eCCore k / k) * (CardAbs.sz k : ℝ))
      have h3 : (τ l + eCCore k / k + 3 / (CardAbs.sz k : ℝ)) * (CardAbs.sz k : ℝ) =
          (τ l + eCCore k / k) * (CardAbs.sz k : ℝ) + 3 := by
        rw [add_mul, div_mul_cancel₀ (3 : ℝ) hR0Aux.ne']
      unfold maxSubgroup
      dsimp only
      push_cast
      constructor
      · rw [le_div_iff₀ hR0Aux]
        exact le_trans h0 (le_max_right _ _)
      · rw [div_le_iff₀ hR0Aux, h3]
        apply max_le <;> linarith
    · intro i
      unfold subEvalEq
      dsimp only
      rw [le_div_iff₀ hR0Aux]
      exact Nat.le_ceil _
  · unfold FilterExpCond_3
    refine ⟨?_, ?_, ?_⟩
    · intro i f _
      exact ((hj i i.isLt).1 f).2.1
    · intro i
      unfold intermediateFieldAux_14 maxIntermediateField maxAux_7 subEvalEq
      dsimp only
      have hi := hj i i.isLt
      obtain ⟨hcpos, hValueNonneg_36, hByEq_20, hValuePos_26, hEmbeddingEqNormEmbeddingLeHouse⟩ := powPos_5 k s (↑i + 1) hk (by omega) (by omega)
      have h12 : 12 * (k : ℝ) ^ 4 * (1 / (12 * (k : ℝ) ^ 4)) = 1 :=
        mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 4)).ne'
      have hw : 0 ≤ mvPolyBound k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4)) :=
        mul_nonneg hcpos.le (one_div_nonneg.mpr (by positivity))
      have hwc : mvPolyBound k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4)) ≤ mvPolyBound k s (↑i + 1) * (1 / 12) := by
        apply mul_le_mul_of_nonneg_left _ hcpos.le
        apply one_div_le_one_div_of_le (by norm_num)
        have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hK
        linarith
      have hmuCore : intermediateFieldIoc k s (↑i + 1) ≤ (1 + 2 * (k : ℝ)) * intermediateFieldAux_2 k s := by
        unfold intermediateFieldIoc
        have : ((s - (↑i + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : s - (↑i + 1) ≤ k)
        exact mul_le_mul_of_nonneg_right (by linarith) hValuePos_26
      have hAddBound_25 : (⌈(γ ↑i + 2 * eCCore k) * (CardAbs.sz k : ℝ)⌉₊ : ℝ) / (CardAbs.sz k : ℝ) ≤
          γ ↑i + 2 * eCCore k + 1 / (CardAbs.sz k : ℝ) := by
        have h5 : (γ ↑i + 2 * eCCore k + 1 / (CardAbs.sz k : ℝ)) * (CardAbs.sz k : ℝ) =
            (γ ↑i + 2 * eCCore k) * (CardAbs.sz k : ℝ) + 1 := by
          linear_combination one_div_mul_cancel hR0Aux.ne'
        rw [div_le_iff₀ hR0Aux, h5]
        exact (Nat.ceil_lt_add_one (mul_nonneg (by linarith [hi.2.1]) hR0Aux.le)).le
      refine addLeS_2 (k : ℝ) (CardAbs.sz k : ℝ) (mvPolyBound k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4))) _ _
        (mvPolyBound k s (↑i + 1 - 1)) _ _ (γ ↑i) _ _ hK hR hw
        (by linear_combination (-mvPolyBound k s (↑i + 1)) * h12) heC hValueNonneg_36 hByEq_20 hValuePos_26 hEmbeddingEqNormEmbeddingLeHouse hmuCore hi.2.1
        (hCardEq_22 i i.isLt) hAddBound_25 ?_
      refine powLeMax_5 _ (k : ℝ) (CardAbs.sz k : ℝ) _ (intermediateFieldAux_2 k s) (γ ↑i) (fun f => g ↑i f)
        (fun f => natIdealEq_2 ↑i f) hK0.le hR0Aux (by linarith) hValuePos_26 hRangeMembership (fun f => ⟨(hi.1 f).2.1, (hi.1 f).2.2⟩)
        (fun f => by exact_mod_cast (hi.1 f).1) (fun f hf => ?_) hi.2.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, not_and,
        not_le] at hf
      by_cases hg : g ↑i f = 0
      · exact Or.inl hg
      · exact Or.inr (hf (by omega))
    · intro i
      exact maxIntermediateFieldSumLe _ k s i (g i) (natIdealEq_2 i) hφ hk (hj i i.isLt).1
  · intro i f
    simp only [decide_eq_true_eq]
end Arithmetic.ConstTuple.AtomDep
end
end
end

/- P.M04787 -/
/- 用相对维数条件推导零空间中的消失结论。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.AtomDep
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 finrankAux)
open APF.PPM.WittGeo (saMvP2)
variable [CardAbs]
namespace LengthFilterLeOfFnEqMap
/-- 由定义得交恒等式。 -/
theorem addEq_123 {α : Type} (a b : sm6 α) : saMvP2 (a ⊓ b) = saMvP2 a + saMvP2 b := rfl
/-- 由定义得saMvP2为一。 -/
theorem atomEqOne {α : Type} (a : α) : saMvP2 (sm6.atom a) = 1 := rfl
/-- 由定义得ForAllA的等价刻画。 -/
theorem forAllDataIff {α : Type} (q : α → Prop) (a b : sm6 α) : (a ⊓ b).ForAllA q ↔ a.ForAllA q ∧ b.ForAllA q := Iff.rfl
/-- 由整数约束推出saMvP2恒等式。 -/
theorem sumEq_49 {α : Type} (x₀ : sm6 α) : ∀ l : List (sm6 α), saMvP2 (sm6.sm45 x₀ l) = saMvP2 x₀ + (l.map saMvP2).sum
  | [] => by simp [sm6.sm45]
  | a :: l => by
    have ih := sumEq_49 x₀ l
    simp only [sm6.sm45] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, saMvP2, ih]
    omega
/-- 化简后证明sm6.sm45。 -/
theorem forAllD {α : Type} {q : α → Prop} (x₀ : sm6 α) (h₀ : x₀.ForAllA q) :
    ∀ l : List (sm6 α), (∀ w ∈ l, w.ForAllA q) → (sm6.sm45 x₀ l).ForAllA q
  | [], _ => by simpa [sm6.sm45] using h₀
  | a :: l, h => by
    have ih := forAllD x₀ h₀ l (fun w hw => h w (List.mem_cons_of_mem _ hw))
    simp only [sm6.sm45] at ih ⊢
    simp only [List.foldr_cons, sm6.ForAllA]
    exact ⟨h a (by simp), ih⟩
/-- 用归纳法证明saMvP2的上界。 -/
theorem addBound_107 {ι V : Type} (o : V) (r : SmRules ι V) (c : ℕ) (h : ∀ f ∈ r.pl, saMvP2 f.P ≤ c) :
    saMvP2 (r.K o) ≤ 1 + r.pl.length * (c + 1) := by
  have key : ∀ L : List (MatAct ι V), (∀ f ∈ L, saMvP2 f.P ≤ c) →
      ((L.map fun f => f.P ⊓ sm6.atom (IhCases.t o {f.ϖ} (f.g + r.θ))).map saMvP2).sum ≤ L.length * (c + 1) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons f L ih =>
      intro hL
      have h1 := hL f (by simp)
      have h2 := ih (fun g hg => hL g (by simp [hg]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, addEq_123, atomEqOne]
      nlinarith
  unfold SmRules.K
  rw [sumEq_49, atomEqOne]
  exact Nat.add_le_add_left (key r.pl h) 1
/-- 由定义得r.K。 -/
theorem forAllData_4 {ι V : Type} (o : V) (r : SmRules ι V) (q : IhCases ι V → Prop) (hc : q (IhCases.c r.ω r.γ))
    (hplAux : ∀ f ∈ r.pl, f.P.ForAllA q ∧ q (IhCases.t o {f.ϖ} (f.g + r.θ))) : (r.K o).ForAllA q := by
  unfold SmRules.K
  refine forAllD (q := q) (sm6.atom _) hc _ ?_
  intro w hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hw
  exact (forAllDataIff q _ _).2 ⟨(hplAux f hf).1, (hplAux f hf).2⟩
section valEqZero23
variable {k s : ℕ}
/-- 由hk推出eCCore为正。 -/
private theorem valuePos_28 (hk : 1 ≤ k) : 0 < eCCore k := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold eCCore; positivity
/-- 由多项式不等式推出eCCore至多为一。 -/
theorem oneBound_79 (hk : 1 ≤ k) : eCCore k ≤ 1 := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold eCCore
  rw [div_le_one (by positivity)]
  nlinarith
/-- 由he推出mvPolyBound非负。 -/
private theorem valueNonneg_52 (hk : 1 ≤ k) (j : ℕ) : 0 ≤ mvPolyBound k s j := by
  have he := valuePos_28 hk
  unfold mvPolyBound mvPolyGt
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by positivity) (pow_nonneg (div_nonneg he.le (by positivity)) _)
/-- 由多项式不等式推出mvPolyBound至多为一。 -/
theorem oneBound_84 (hk : 1 ≤ k) (j : ℕ) : mvPolyBound k s j ≤ 1 := by
  have he0 := valuePos_28 hk
  have he1 := oneBound_79 hk
  have hk1Aux : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold mvPolyBound mvPolyGt
  split_ifs
  · norm_num
  · have h1 : 1 / (4 * ((k : ℝ) ^ 2 + k)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have h3 : 0 ≤ eCCore k / (k : ℝ) ^ 2 := div_nonneg he0.le (by positivity)
    have h2 : eCCore k / (k : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    calc 1 / (4 * ((k : ℝ) ^ 2 + k)) * (eCCore k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 * 1 :=
          mul_le_mul h1 (pow_le_one₀ h3 h2) (pow_nonneg h3 _) zero_le_one
      _ = 1 := one_mul 1
/-- 由div_nonneg推出该量非负。 -/
theorem valueNonneg_66 (hk : 1 ≤ k) : 0 ≤ intermediateFieldAux_2 k s := by
  unfold intermediateFieldAux_2
  exact div_nonneg (mul_nonneg (valueNonneg_52 hk 1) (valuePos_28 hk).le) (by positivity)
/-- 由多项式不等式推出至多为一。 -/
theorem oneBound_35 (hk : 1 ≤ k) : intermediateFieldAux_2 k s ≤ 1 := by
  have hk1Aux : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold intermediateFieldAux_2
  rw [div_le_one (by positivity)]
  have := mul_le_mul (oneBound_84 (s := s) hk 1) (oneBound_79 hk) (valuePos_28 hk).le zero_le_one
  nlinarith
/-- 由mul_nonneg推出intermediateFieldIoc非负。 -/
theorem valueNonneg_93 (hk : 1 ≤ k) (j : ℕ) : 0 ≤ intermediateFieldIoc k s j :=
  mul_nonneg (by positivity) (valueNonneg_66 hk)
/-- 由多项式不等式推出intermediateFieldIoc的上界。 -/
theorem addBound_123 (hk : 1 ≤ k) (hs : s ≤ k) (j : ℕ) : intermediateFieldIoc k s j ≤ 1 + 2 * k := by
  unfold intermediateFieldIoc
  have h1 : ((s - j : ℕ) : ℝ) ≤ k := by exact_mod_cast (Nat.sub_le s j).trans hs
  have h0 : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 := valueNonneg_66 (s := s) hk
  have h3 := oneBound_35 (s := s) hk
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + 2 * ((s - j : ℕ) : ℝ)) (by linarith : (0 : ℝ) ≤ 1 - intermediateFieldAux_2 k s)]
/-- 由多项式不等式推出maxIntermediateField的上界。 -/
theorem kBound_2 (hk : 1 ≤ k) (j G : ℕ) (hG : G ≤ k) : maxIntermediateField k s j G ≤ k := by
  unfold maxIntermediateField maxAux_7
  have hc := oneBound_84 (s := s) hk j
  have hc' := valueNonneg_52 (s := s) hk (j - 1)
  have hθ := valueNonneg_66 (s := s) hk
  have hG0Aux : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have hEBd2 : (G : ℝ) ≤ k := by exact_mod_cast hG
  apply max_le (by positivity)
  nlinarith [mul_nonneg hG0Aux (by linarith : (0 : ℝ) ≤ 2 * mvPolyBound k s (j - 1) + 4 * intermediateFieldAux_2 k s),
    mul_le_mul_of_nonneg_left hc hG0Aux]
/-- 由线性关系推出γ'非负。 -/
theorem valueNonneg_98 (hk : 1 ≤ k) (j : ℕ) {γ' : ℝ} (hγ : 0 ≤ γ') : 0 ≤ intermediateFieldAux_14 k s j γ' := by
  unfold intermediateFieldAux_14
  have := mul_nonneg (valueNonneg_52 (s := s) hk j) hγ
  have := valueNonneg_93 (s := s) hk j
  have := valueNonneg_66 (s := s) hk
  linarith
/-- 由线性关系推出γ'的上界。 -/
theorem powBoundAux_207 (hk : 1 ≤ k) (hs : s ≤ k) (j : ℕ) {γ' : ℝ} (hγ : 0 ≤ γ') (hγ' : γ' ≤ (k : ℝ) ^ 2) :
    intermediateFieldAux_14 k s j γ' ≤ (k : ℝ) ^ 2 + 2 * k + 2 := by
  unfold intermediateFieldAux_14
  have := mul_le_mul (oneBound_84 (s := s) hk j) hγ' hγ zero_le_one
  have := addBound_123 hk hs j
  have := oneBound_35 (s := s) hk
  linarith
/-- 由多项式不等式推出和式的上界。 -/
theorem addBound_69 (W K G k : ℕ) (h : K ≤ 1 + k * (W + G + 2)) : W + K + G + 3 ≤ (k + 2) * (W + G + 3) := by
  nlinarith
end valEqZero23
section encodeBd
variable {ι V : Type}
/-- 由定义得IhCases.t的等价刻画。 -/
theorem atomForAllData (R : ℕ) (z : V) (T : Finset ι) (θ : ℝ) :
    (IhCases.t z T θ : IhCases ι V).SrLam R ↔ T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ R := Iff.rfl
/-- 由定义得IhCases.c的等价刻画。 -/
theorem iffIffSubalgebra (R : ℕ) (ω : ι → ℝ≥0) (γ : ℝ) :
    (IhCases.c ω γ : IhCases ι V).SrLam R ↔ (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ R := Iff.rfl
/-- 由trivial推出IhCases.c。 -/
theorem subalgebraAux_56 (A : Set V) (ω : ι → ℝ≥0) (γ : ℝ) : (IhCases.c ω γ : IhCases ι V).saA A := trivial
end encodeBd
section subgroupElim_2
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
/-- 由inr构造elimAux_51。 -/
def elimAux_51 (ι : Type) (s B : ℕ) : Set (elim6 ι s B) := {v | ∀ i, v ≠ .inr (.inl i)}
/-- 要求a.SrLam等条件同时成立。 -/
def FamSym (ι κ φ : Type) (s B k : ℕ) (a : IhCases (sgA ι κ φ s) (elim6 ι s B)) : Prop :=
  a.SrLam (CardAbs.sz k) ∧ a.saA (elimAux_51 ι s B)
/-- 化简后证明属于elimAux_51。 -/
theorem inlMemElim (B : ℕ) : (Sum.inl () : elim6 ι s B) ∈ elimAux_51 ι s B := by simp [elimAux_51]
/-- 化简后证明属于elimAux_51。 -/
theorem inrMemElim (B : ℕ) (i : Fin s) (g : ι → Fin (B + 1)) :
    (Sum.inr (Sum.inr (i, g)) : elim6 ι s B) ∈ elimAux_51 ι s B := by simp [elimAux_51]
/-- 化简后证明属于subgroupAux_10。 -/
theorem inrMembership_2 (i : Fin s) : (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) : sgA ι κ φ s) ∈ subgroupAux_10 κ i := by
  simp [subgroupAux_10]
/-- 化简后证明属于subgroupAux_29。 -/
theorem inrMembership_3 : (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) : sgA ι κ φ s) ∈ subgroupAux_29 κ := by
  simp [subgroupAux_29]
/-- 由整数约束推出商的上界。 -/
theorem subBound_18 (hR : 3 ≤ CardAbs.sz k) (x : CardZModCond ι φ s k) (l : ι) :
    2 / (CardAbs.sz k : ℝ) ≤ (maxSubgroup x l : ℝ) ∧ (maxSubgroup x l : ℝ) ≤ 1 - 1 / (CardAbs.sz k : ℝ) := by
  have hvAux : (x.1 l : ℕ) < CardAbs.sz k := (x.1 l).isLt
  have hm2Aux : 2 ≤ max 2 (x.1 l : ℕ) := le_max_left _ _
  have hm : max 2 (x.1 l : ℕ) + 1 ≤ CardAbs.sz k := by
    have : max 2 (x.1 l : ℕ) ≤ CardAbs.sz k - 1 := max_le (by omega) (by omega)
    omega
  have e : (maxSubgroup x l : ℝ) = ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) / (CardAbs.sz k : ℝ) := by
    rw [maxSubgroup, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
  have hR0Aux : (0 : ℝ) < CardAbs.sz k := by exact_mod_cast (show 0 < CardAbs.sz k by omega)
  have hMaxEq_6 : (2 : ℝ) ≤ ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) := by exact_mod_cast hm2Aux
  have hMLeR_2 : ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) + 1 ≤ CardAbs.sz k := by exact_mod_cast hm
  rw [e]
  refine ⟨div_le_div_of_nonneg_right hMaxEq_6 hR0Aux.le, ?_⟩
  rw [le_sub_iff_add_le, ← add_div, div_le_one hR0Aux]
  exact hMLeR_2
/-- 由定义得l'等条件至少一项成立。 -/
theorem oneEq_65 (x : CardZModCond ι φ s k) (l : sgA ι κ φ s) : (∃ l', subgroupAux_14 x l = maxSubgroup x l') ∨ subgroupAux_14 x l = 1 := by
  rcases l with l | c | p | ⟨j, l⟩ | u
  exacts [Or.inl ⟨l, rfl⟩, Or.inr rfl, Or.inr rfl, Or.inl ⟨l, rfl⟩, Or.inr rfl]
/-- 由线性关系推出商的上界。 -/
theorem oneEqSubBoundLe (hR : 3 ≤ CardAbs.sz k) (x : CardZModCond ι φ s k) (l : sgA ι κ φ s) :
    2 / (CardAbs.sz k : ℝ) ≤ (subgroupAux_14 x l : ℝ) ∧ (subgroupAux_14 x l : ℝ) ≤ 1 := by
  have hR0Aux : (0 : ℝ) < CardAbs.sz k := by exact_mod_cast (show 0 < CardAbs.sz k by omega)
  have hR3 : (3 : ℝ) ≤ CardAbs.sz k := by exact_mod_cast hR
  rcases oneEq_65 x l with ⟨l', h⟩ | h
  · rw [h]
    have hb := subBound_18 hR x l'
    have hp : 0 ≤ 1 / (CardAbs.sz k : ℝ) := by positivity
    exact ⟨hb.1, by linarith [hb.2]⟩
  · rw [h, NNReal.coe_one]
    exact ⟨by rw [div_le_one hR0Aux]; linarith, le_rfl⟩
/-- 由oneEqSubBoundLe推出subgroupAux_14至多为一。 -/
private theorem subgroupWeightBound (hR : 3 ≤ CardAbs.sz k) (x : CardZModCond ι φ s k) (l : sgA ι κ φ s) : subgroupAux_14 x l ≤ 1 := by
  have := (oneEqSubBoundLe hR x l).2
  exact_mod_cast this
/-- 由整数约束推出幂非负。 -/
theorem powNonneg_4 (hk : 1 ≤ k) (x : CardZModCond ι φ s k) (i : Fin s) : 0 ≤ subEvalEq x i ∧ subEvalEq x i ≤ (k : ℝ) ^ 2 := by
  have hR0Aux : (0 : ℝ) < CardAbs.sz k := by exact_mod_cast (show 0 < CardAbs.sz k by have := CardAbs.exists_ne_zero_ne_one k; omega)
  have hvAux : (x.2.1 i : ℕ) ≤ k * k * CardAbs.sz k := Nat.lt_succ_iff.1 (x.2.1 i).isLt
  have hVrEqExp : ((x.2.1 i : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 * CardAbs.sz k := by
    rw [sq]; exact_mod_cast hvAux
  unfold subEvalEq
  exact ⟨by positivity, by rw [div_le_iff₀ hR0Aux]; exact hVrEqExp⟩
/-- 用归纳法证明saMvP2恒等式。 -/
theorem elimEqCard_3 (i : Fin s) :
    saMvP2 (singleLe κ n i : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))) = 1 + (resultantIffRoots ι n s k + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ {β : Type} (L : List β) (f : β → sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))),
      (∀ b, saMvP2 (f b) = 1) → ((L.map f).map saMvP2).sum = L.length := by
    intro β L f hf
    induction L with
    | nil => simp
    | cons b L ih => simp only [List.map_cons, List.sum_cons, hf, ih, List.length_cons]; omega
  unfold singleLe
  rw [sumEq_49, atomEqOne, key _ _ (fun _ => rfl), Finset.length_toList, Finset.card_univ,
    Fintype.card_eq_nat_card, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
/-- 化简后证明f.P恒等式。 -/
theorem inrEq_6 (x : CardZModCond ι φ s k) (i : Fin s) (P : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k))))
    {f : MatAct (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k))} (hf : f ∈ (subgroupElim_4 κ n x i P).pl) :
    f.P = P ⊓ singleLe κ n i ⊓ natAddZeta κ n ∧
      ∃ f' : φ, f.ϖ = .inr (.inr (.inl (i, f'))) ∧ ∃ j, f.g = maxIntermediateField k s j (x.2.2.1 i f') := by
  simp only [subgroupElim_4, List.mem_map] at hf
  obtain ⟨f', -, rfl⟩ := hf
  exact ⟨rfl, f', rfl, _, rfl⟩
/-- 改写后证明subgroupElim_4的上界。 -/
theorem kBound_3 (hφ : Fintype.card φ ≤ k) (x : CardZModCond ι φ s k) (i : Fin s)
    (P : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))) : (subgroupElim_4 κ n x i P).pl.length ≤ k := by
  simp only [subgroupElim_4, List.length_map]
  exact (List.length_filter_le _ _).trans (by rw [Finset.length_toList, Finset.card_univ]; exact hφ)
/-- 逐步推得saMvP2的上界。 -/
theorem inlLeCard_2 (hφ : Fintype.card φ ≤ k) (x : CardZModCond ι φ s k) (i : Fin s)
    (P : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))) :
    saMvP2 ((subgroupElim_4 κ n x i P).K (.inl ())) ≤ 1 + k * (saMvP2 P + (1 + (resultantIffRoots ι n s k + 1) ^ Fintype.card ι) + 2) := by
  have h := addBound_107 (Sum.inl ()) (subgroupElim_4 κ n x i P) (saMvP2 P + (1 + (resultantIffRoots ι n s k + 1) ^ Fintype.card ι) + 1)
    (fun f hf => by rw [(inrEq_6 x i P hf).1, addEq_123, addEq_123, elimEqCard_3]; exact le_rfl)
  have hl := kBound_3 (κ := κ) (n := n) hφ x i P
  calc _ ≤ _ := h
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) 1
/-- 由定义得和式恒等式。 -/
theorem subgroupElimEq (x : CardZModCond ι φ s k) (j : ℕ) : subgroupElim_3 κ n x (j + 1) =
    if h : j < s then subgroupElim_3 κ n x j ⊓ sgElim κ n x ⟨j, h⟩ else subgroupElim_3 κ n x j := rfl
/-- 由整数约束推出基数的上界。 -/
theorem cardBound_103 (hφ : Fintype.card φ ≤ k) (x : CardZModCond ι φ s k) : ∀ j : ℕ,
    saMvP2 (subgroupElim_3 κ n x j) + (1 + (resultantIffRoots ι n s k + 1) ^ Fintype.card ι) + 3 ≤
      (k + 2) ^ j * ((1 + (resultantIffRoots ι n s k + 1) ^ Fintype.card ι) + 4)
  | 0 => by
    simp only [pow_zero, one_mul]
    show 1 + _ + 3 ≤ _
    omega
  | j + 1 => by
    have ih := cardBound_103 hφ x j
    rw [subgroupElimEq]
    split_ifs with h
    · rw [addEq_123]
      have hK : saMvP2 (sgElim κ n x ⟨j, h⟩) ≤
          1 + k * (saMvP2 (subgroupElim_3 κ n x j) + (1 + (resultantIffRoots ι n s k + 1) ^ Fintype.card ι) + 2) :=
        inlLeCard_2 hφ x ⟨j, h⟩ (subgroupElim_3 κ n x j)
      calc saMvP2 (subgroupElim_3 κ n x j) + saMvP2 (sgElim κ n x ⟨j, h⟩) + (1 + (resultantIffRoots ι n s k + 1) ^ Fintype.card ι) + 3
          ≤ (k + 2) * (saMvP2 (subgroupElim_3 κ n x j) + (1 + (resultantIffRoots ι n s k + 1) ^ Fintype.card ι) + 3) := addBound_69 _ _ _ _ hK
        _ ≤ (k + 2) * ((k + 2) ^ j * ((1 + (resultantIffRoots ι n s k + 1) ^ Fintype.card ι) + 4)) := Nat.mul_le_mul_left _ ih
        _ = (k + 2) ^ (j + 1) * ((1 + (resultantIffRoots ι n s k + 1) ^ Fintype.card ι) + 4) := by ring
    · exact ih.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
/-- 验证saMvP2恒等式。 -/
theorem rangeEq_54 (x : CardZModCond ι φ s k) : ∀ j : ℕ, saMvP2 (subgroupElim_3 κ n x j) =
    1 + ∑ i ∈ Finset.range j, (if h : i < s then saMvP2 (sgElim κ n x ⟨i, h⟩) else 0)
  | 0 => by rw [Finset.sum_range_zero]; rfl
  | j + 1 => by
    rw [Finset.sum_range_succ, subgroupElimEq]
    split_ifs with h
    · rw [addEq_123, rangeEq_54 x j]; omega
    · rw [rangeEq_54 x j]; omega
/-- 由整数约束推出List.finRange的上界。 -/
theorem cardLePow (hL : toAffPt2 ι κ φ n s k) (hφ : Fintype.card φ ≤ k)
    (x : CardZModCond ι φ s k) : ((List.finRange s).map fun i => saMvP2 (sgElim κ n x i)).sum ≤ CardAbs.sz k := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  have e1 : ∑ i : Fin s, saMvP2 (sgElim κ n x i) =
      ∑ i ∈ Finset.range s, (if h : i < s then saMvP2 (sgElim κ n x ⟨i, h⟩) else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < s then saMvP2 (sgElim κ n x ⟨i, h⟩) else 0) s]
    exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  have e2 := rangeEq_54 (κ := κ) (n := n) x s
  have h3 := cardBound_103 (κ := κ) (n := n) hφ x s
  have hB := hL.unifEqRoot
  omega
section valLtOne
variable (hk : 1 ≤ k) (hs : s ≤ k) (hR : (k : ℝ) ^ 2 + 2 * k + 2 ≤ CardAbs.sz k) (hR3 : 3 ≤ CardAbs.sz k)
include hk hR
/-- 由多项式不等式推出natAddZeta。 -/
theorem elimTraceEnd_8 : (natAddZeta κ n : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))).ForAllA (FamSym ι κ φ s (trEnd ι n s k) k) :=
  ⟨(atomForAllData _ _ _ _).2 ⟨⟨_, inrMembership_3⟩, valueNonneg_66 hk, by nlinarith [oneBound_35 (s := s) hk]⟩, inlMemElim _⟩
/-- 由多项式不等式推出singleLe。 -/
theorem elimTraceEnd_7 (i : Fin s) :
    (singleLe κ n i : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))).ForAllA (FamSym ι κ φ s (trEnd ι n s k) k) := by
  have h0 := valueNonneg_66 (s := s) hk
  have h1 := oneBound_35 (s := s) hk
  unfold singleLe
  refine forAllD (q := FamSym ι κ φ s (trEnd ι n s k) k) _ ?_ _ ?_
  · exact ⟨(atomForAllData _ _ _ _).2 ⟨⟨_, inrMembership_2 i⟩, by linarith, by nlinarith⟩, inrMemElim _ i _⟩
  · intro w hw
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact ⟨(atomForAllData _ _ _ _).2 ⟨⟨_, inrMembership_2 i⟩, by linarith, by nlinarith⟩, inrMemElim _ i _⟩
include hs hR3 in
/-- 由多项式不等式推出subgroupElim_4。 -/
theorem inlForAllData (x : CardZModCond ι φ s k) (i : Fin s) (P : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k))))
    (hP : P.ForAllA (FamSym ι κ φ s (trEnd ι n s k) k)) :
    ((subgroupElim_4 κ n x i P).K (.inl ())).ForAllA (FamSym ι κ φ s (trEnd ι n s k) k) := by
  have h0 := valueNonneg_66 (s := s) hk
  have h1 := oneBound_35 (s := s) hk
  have hg := powNonneg_4 hk x i
  apply forAllData_4
  · refine ⟨(iffIffSubalgebra _ _ _).2 ⟨fun l => ?_, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))), ?_⟩, ?_, ?_⟩, subalgebraAux_56 _ _ _⟩
    · show subgroupAux_25 κ x i l ≤ 1
      unfold subgroupAux_25
      split_ifs
      exacts [subgroupWeightBound hR3 x l, zero_le_one]
    · show 1 / 2 ≤ subgroupAux_25 κ x i (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
      unfold subgroupAux_25
      rw [if_pos (inrMembership_2 i)]
      show (1 / 2 : ℝ≥0) ≤ 1
      norm_num
    · exact valueNonneg_98 hk _ hg.1
    · exact (powBoundAux_207 hk hs _ hg.1 hg.2).trans hR
  · intro f hf
    obtain ⟨hfP, f', -, j, hgf⟩ := inrEq_6 x i P hf
    refine ⟨?_, ?_⟩
    · rw [hfP]
      exact ⟨⟨hP, elimTraceEnd_7 hk hR i⟩, elimTraceEnd_8 hk hR⟩
    · have hG := kBound_2 (s := s) hk j _ (Nat.lt_succ_iff.1 (x.2.2.1 i f').isLt)
      refine ⟨(atomForAllData _ _ _ _).2 ⟨⟨_, Finset.mem_singleton_self _⟩, ?_, ?_⟩, inlMemElim _⟩
      · show 0 ≤ f.g + intermediateFieldAux_2 k s
        rw [hgf]
        exact add_nonneg (le_max_left _ _) h0
      · show f.g + intermediateFieldAux_2 k s ≤ _
        rw [hgf]
        nlinarith
include hs hR3 in
/-- 验证subgroupElim_3。 -/
theorem forAllDataTraceEnd (x : CardZModCond ι φ s k) : ∀ j : ℕ, (subgroupElim_3 κ n x j).ForAllA (FamSym ι κ φ s (trEnd ι n s k) k)
  | 0 => elimTraceEnd_8 hk hR
  | j + 1 => by
    rw [subgroupElimEq]
    split_ifs with h
    · exact (forAllDataIff _ _ _).2 ⟨forAllDataTraceEnd x j, inlForAllData hk hs hR hR3 x ⟨j, h⟩ _ (forAllDataTraceEnd x j)⟩
    · exact forAllDataTraceEnd x j
end valLtOne
end subgroupElim_2
end LengthFilterLeOfFnEqMap
/-- 由多项式不等式推出CardSubgroupElimCond。 -/
theorem factorialBoundMulLeMul : CardSubgroupElimCond := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hL
  have hs := hL.le
  have hk : 1 ≤ k := by omega
  have hE : (4 * k ^ 2 + 2 * k + 1) * k ≤ CardAbs.sz k := by
    have := CardAbs.exists_ne_zero_ne_one k
    nlinarith [Nat.mul_le_mul hk (le_refl (k ^ 2)), Nat.mul_le_mul hk (le_refl k)]
  have hR : k ^ 2 + 2 * k + 2 ≤ CardAbs.sz k := by nlinarith
  have hR3 : 3 ≤ CardAbs.sz k := by nlinarith
  have sqrtCard_3 : (k : ℝ) ^ 2 + 2 * k + 2 ≤ CardAbs.sz k := by exact_mod_cast hR
  refine ⟨by nlinarith, fun x => ?_⟩
  refine ⟨⟨?_, (show n ≤ CardAbs.sz k by omega), (show 0 < CardAbs.sz k by omega)⟩, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))⟩, ?_, ?_, ?_, ?_, ?_⟩
  · show Fintype.card (sgA ι κ φ s) ≤ CardAbs.sz k
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    have h1 := Nat.mul_le_mul hs hφ
    have h2 := Nat.mul_le_mul hs hι
    nlinarith
  · intro l
    show 0 < subgroupAux_11 ι κ φ n s l ∧ subgroupAux_11 ι κ φ n s l ≤ n
    rcases l with l | c | p | q | u
    exacts [⟨hn, le_rfl⟩, ⟨hn, le_rfl⟩, ⟨Nat.one_pos, hn⟩, ⟨hn, le_rfl⟩, ⟨hn, le_rfl⟩]
  · intro l
    show 2 / ((CardAbs.sz k : ℕ) : ℝ) ≤ (subgroupAux_14 x l : ℝ) ∧ (subgroupAux_14 x l : ℝ) ≤ 2 - 1 / ((CardAbs.sz k : ℕ) : ℝ)
    have h := LengthFilterLeOfFnEqMap.oneEqSubBoundLe hR3 x l
    have hR0Aux : (1 : ℝ) ≤ CardAbs.sz k := by exact_mod_cast (show 1 ≤ CardAbs.sz k by omega)
    have : 1 / ((CardAbs.sz k : ℕ) : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hR0Aux
    exact ⟨h.1, by linarith [h.2]⟩
  · exact LengthFilterLeOfFnEqMap.inlMemElim _
  · show (((List.finRange s).map fun i => subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)).map
      fun r => saMvP2 (r.K (Sum.inl ()))).sum ≤ CardAbs.sz k
    rw [List.map_map]
    exact LengthFilterLeOfFnEqMap.cardLePow hL hφ x
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, LengthFilterLeOfFnEqMap.inlForAllData hk hs sqrtCard_3 hR3 x i _ (LengthFilterLeOfFnEqMap.forAllDataTraceEnd hk hs sqrtCard_3 hR3 x i), ?_⟩
    · show IhCases.SrLam (CardAbs.sz k) (IhCases.t (Sum.inr (Sum.inl i) : elim6 ι s (trEnd ι n s k)) (subgroupAux_10 κ i) (intermediateFieldAux_2 k s))
      exact (LengthFilterLeOfFnEqMap.atomForAllData _ _ _ _).2 ⟨⟨_, LengthFilterLeOfFnEqMap.inrMembership_2 i⟩, LengthFilterLeOfFnEqMap.valueNonneg_66 hk,
        by nlinarith [LengthFilterLeOfFnEqMap.oneBound_35 (s := s) hk]⟩
    · intro f hf
      obtain ⟨-, f', hϖ, j, hgf⟩ := LengthFilterLeOfFnEqMap.inrEq_6 x i _ hf
      refine ⟨?_, ?_⟩
      · show subgroupAux_11 ι κ φ n s f.ϖ = 1
        rw [hϖ]
        rfl
      · rw [hgf]
        exact le_max_left _ _
end Arithmetic.ConstTuple.AtomDep
end
end

/- P.M34217 -/
/- 用相对维数条件推导零空间中的消失结论。 -/
section
open scoped NNReal
namespace Arithmetic.ConstTuple.AtomDep
open Arithmetic.E
variable [CardAbs]
/-- 由整数约束推出SubgroupElimCond。 -/
theorem constantSizeCUnfold : SubgroupElimCond := by
  intro ι κ φ _ _ _ n s k x _ l
  have hR : 2 ≤ CardAbs.sz k := by have := CardAbs.exists_ne_zero_ne_one k; omega
  have hM : ∀ m : ι, maxSubgroup x m ≤ 1 := fun m => by
    unfold maxSubgroup
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast max_le hR (x.1 m).isLt.le
  show subgroupAux_14 x l ≤ 1
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u
  · exact hM m
  · exact le_rfl
  · exact le_rfl
  · exact hM m
  · exact le_rfl
end Arithmetic.ConstTuple.AtomDep
end

/- P.M76373 -/
/- 估计数域上用消失条件构造的格表达式。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.AtomDep.Over
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.AllDegreesForm
  Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion modularCard
open APF.PPM (sm6 finrankAux)
variable [CardAbs]
/-- 要求DepSubmDepCond。 -/
def CardPrimeCond_8 : Prop := PrimeDepCond_4 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittField p) (ρ : κ → MvPolynomial ι (WittField p)) (pl : ℕ → ι) (N : ℝ),
    (∀ c, (ρ c).totalDegree ≤ k) →
    ∀ (i : Fin s) (B : ProjH (fun _ : κ => n)) (A : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) (DA : ℝ),
      3 * intermediateFieldAux_2 k s * N < idlEqP p 1 B → A ∈ smDep p _ _ 1 DA → k * idlEqP p 1 B + DA < N →
      DepSubmDepCond p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl) (singleLe κ n i ⊓ natAddZeta κ n)
        (supId (κ := κ) (φ := Unit) (s := s) p n
          (ev (ResGeo.PFC p) (fun _ : κ => n) (evalWittVector p n ρ) (monomial B 1)) * A)
/-- 要求DepSubmDepCond。 -/
def CardPrimeCond_3 : Prop := PrimeDepCond_4 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittField p) (ρ : κ → MvPolynomial ι (WittField p)) (pl : ℕ → ι) (N : ℝ),
    ∀ (i : Fin s) (gg : ℝ) (E : ℕ) (A : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) (DA : ℝ),
      0 ≤ gg → (gg + 3 * intermediateFieldAux_2 k s) * N < E → A ∈ smDep p _ _ 1 DA → k * (E : ℝ) + DA < N →
      DepSubmDepCond p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl)
        (singleLe κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, ())))} (gg + intermediateFieldAux_2 k s)))
        (supId (κ := κ) (φ := Unit) (s := s) p n (grpOver p _ _ (X (pl i))) ^ E * A)
/-- 要求所需的S存在。 -/
def CardPrimeCond_7 : Prop := PrimeDepCond_4 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittField p) (ρ : κ → MvPolynomial ι (WittField p)) (pl : ℕ → ι) (N : ℝ),
    ∀ (i : Fin s) (C : psIdl (ResGeo.PFC p) (fun _ : ι => n))
        (A : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) (ElimCardValRingCond DA : ℝ),
      0 < (i : ℕ) → C ∈ smDep p _ _ 1 ElimCardValRingCond → A ∈ smDep p _ _ 1 DA → ElimCardValRingCond + DA < N →
      ∃ S : Finset (ProjH (fun _ : ι => n)), (∀ J ∈ S, idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N ∧
          subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => n) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := n) p i)
                (monomial J 1) ∈
              smDep p _ _ 1 ElimCardValRingCond ∧
          ∀ i' : Fin s, i' < i → subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => n) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := n) p i)
                (monomial J 1) ∈
              smDep p _ _ (valLtOne2 (subgroupAux_10 κ i')) (2 * intermediateFieldAux_2 k s * N)) ∧
        DepSubmDepCond p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl) (singleLe κ n i)
            (supId (κ := κ) (φ := Unit) (s := s) p n C * A -
          ∑ J ∈ S, subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => n) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := n) p i)
                (monomial J 1) * A)
/-- 要求DepSubmDepCond。 -/
def CardPrimeCond : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → toAffPt2 ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittField p) (ρ : κ → MvPolynomial ι (WittField p)) (pl : ℕ → ι)
      (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CardZModCond ι Unit s k) (N : ℝ),
    MaxSubgroupCond x (fun j _ => g j) τ γ → (∀ i, (ρ i).totalDegree ≤ k) →
    CardAbs.sz k < p → (CardAbs.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    ∀ (i : Fin s) (P : Fin (max6 k s (i + 1) N) → psIdl (ResGeo.PFC p) (fun _ : ι => n)),
      (∀ a, P a ∈ submSubfield_8 p n k (evalWittVector p n ρ) τ γ (fun j (_ : Unit) => grpOver p _ _ (X (pl j)) ^ g j) i) →
      ∀ R : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s),
          R ∈ smDep p _ _ (valLtOne2 (subgroupAux_10 κ i)) (intermediateFieldIoc k s (i + 1) * N) →
        R ∈ smDep p _ _ 1 (intermediateFieldIoc_2 k s (i + 1) * N) →
        DepSubmDepCond p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl) (sgElim κ n x i)
          ((∏ a, supId (κ := κ) (φ := Unit) (s := s) p n (P a)) * R)
/-- 要求CardPrimeCond。 -/
def ArithAllDegreesFormCond_40 : Prop := PrimeDepCond_4 → CardPrimeCond_2 → PrimeMvPolyCond_14 → CardPrimeCond_8 → CardPrimeCond_3 → CardPrimeCond_7 → CardPrimeCond
/-- 要求evalSubmSubfield的上界。 -/
def CardPrimeCond_4 : Prop := PrimeDepCond_7 → PrimeDepCond_4 → PrimeDepCond_8 CardAbs.normLePow →
    ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → toAffPt2 ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittField p) (ρ : κ → MvPolynomial ι (WittField p)) (pl : ℕ → ι)
    (x : CardZModCond ι Unit s k) (N : ℝ) (dp : elim6 ι s (trEnd ι n s k) → sgA ι κ Unit s → ℝ)
    (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    CardAbs.sz k < p → (CardAbs.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → FilterExpCond_3 x dq →
    E.RulesSumCond (subgroupElim_2 ι κ Unit n s k x) (evalSubmSubfield p (subgroupAux_11 ι κ Unit n s) N
        (valuesAux (s := s) (k := k) n z ρ pl)) dp (1 / (CardAbs.sz k : ℝ)) →
    ∀ i : Fin s, evalSubmSubfield p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl) (submSubgroup_2 κ n i)
        (sgElim κ n x i) ≤ arithConstantTuple k s i / CardAbs.sz k
/-- 要求pl。 -/
def CardPrimeCond_5 : Prop := PrimeDepCond_7 → PrimeDepCond_12 → PrimeDepCond_4 → PrimeDepCond_8 CardAbs.normLePow → CardPrimeCond →
    CardPrimeCond_4 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → toAffPt2 ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittField p) (ρ : κ → MvPolynomial ι (WittField p)) (pl : ℕ → ι)
    (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CardZModCond ι Unit s k) (N : ℝ)
    (dp : elim6 ι s (trEnd ι n s k) → sgA ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    CardAbs.sz k < p → (CardAbs.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → FilterExpCond_3 x dq →
    E.RulesSumCond (subgroupElim_2 ι κ Unit n s k x) (evalSubmSubfield p (subgroupAux_11 ι κ Unit n s) N
        (valuesAux (s := s) (k := k) n z ρ pl)) dp (1 / (CardAbs.sz k : ℝ)) →
    MaxSubgroupCond x (fun j _ => g j) τ γ → SubmSubfieldSubfieldCond p n s k z ρ pl g τ γ
/-- 要求RulesCond。 -/
def RulesCondSubgroupElimCond : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (x : CardZModCond ι Unit s k),
  RulesCond (subgroupElim_2 ι κ Unit n s k x)
/-- 要求subgroupElim_2。 -/
def NumberFieldCardCond_5 : Prop := NumberFieldMvPolyCond_24 → ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type)
    [Fintype ι]
    [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k →
        toAffPt2 ι κ Unit n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F) (q : ℕ)
    (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)) (x : CardZModCond ι Unit s k),
    (((Q + 1) * CardAbs.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ normFinrank (w j) ≤ J / 4) →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * CardAbs.sz k : ℕ) : ℝ) *
        (localHeight (y l) - e l * Real.log q) ≤ J) →
    (∀ i, TotalDegreeCoeffCond k ((Q + 1) * CardAbs.sz k) J (ρ i)) → (∀ j < s, y (pl j) = w j) →
        MaxSubgroupCond x (fun j _ => g j) τ γ →
    AdmLogSmallMachineData (subgroupElim_2 ι κ Unit n s k x) Q J q M (elimTraceEnd (s := s) (k := k) n y ρ pl)
      (elimTraceEnd_3 (s := s) (k := k) n e pl)
end Arithmetic.ConstTuple.AtomDep.Over
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.AtomDep.Over
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF.PPM (sm6 finrankAux)
open Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion.CardPrimeCond_8 in
/-- 逐点验证CardPrimeCond_8。 -/
theorem transLeSubgroup [CardAbs] : CardPrimeCond_8 := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N hρ i B A DA hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (sgA ι κ Unit s)) l, 0 ≤ valLtOne2 T l := fun T l => by
    unfold valLtOne2; split_ifs <;> norm_num
  rw [← subfieldEqSupEq (s := s) p ρ B, mulEqSupp2 _ _ A
      (fun a => intermediateFieldAux_2 k s * N < idlEqP p (valLtOne2 (univFilter_23 κ)) a)]
  set G := ev (ResGeo.PFC p) (fun _ : κ => n) (subfieldAux_53 κ n p) (monomial B 1) with hG
  set σ := ev (ResGeo.PFC p) (depAux_58 κ n) (subfieldSubgroup_2 (n := n) s p ρ) with hσ
  set y := valuesAux (s := s) (k := k) n z ρ pl with hy
  have hdegAux : ∀ a ∈ G.support, idlEqP p (valLtOne2 (Finset.univ : Finset (Bool × κ))) a = idlEqP p 1 B :=
      fun a ha => by
    have e1 : idlEqP p (1 : κ → ℝ) B = idlEqP p (valLtOne2 (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [valLtOne2]
    rw [e1, finsuppEq_12 (p := p) (dep := depAux_58 κ n) (n := n) (fun _ => le_rfl) _ a,
      finsuppEq_12 (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B,
          finsuppEq_37 p B a ha]
  have hOT : ∀ S : Finset (ProjH (depAux_58 κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ smDep5 p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := subfieldSubfieldSubgroup (s := s) p hn hk ρ hρ a
      rw [hdegAux a (hS ha)] at h1
      have h2 := mulDep (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact depIffSupp4.2 fun b hb => (depIffSupp.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => intermediateFieldAux_2 k s * N < idlEqP p (valLtOne2 (univFilter_23 κ)) a),
      G.coeff a • σ (monomial a 1) * A ∈
        smDep4 (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (y (.inl ()))
          (valLtOne2 (subgroupAux_29 (ι := ι) (φ := Unit) (s := s) κ)) (intermediateFieldAux_2 k s * N) := by
    have h0 : y (.inl ()) = 0 := funext fun l => Function.iterate_fixed (map_zero _) _
    rw [h0, depE9]
    refine Submodule.sum_mem _ fun a ha => ?_
    have ha2Aux := (Finset.mem_filter.1 ha).2
    have h1 := subfieldSubfieldSubgroup_2 (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ smDep7 p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p)
        (valLtOne2 (subgroupAux_29 (ι := ι) (φ := Unit) (s := s) κ)) (intermediateFieldAux_2 k s * N) :=
      depIffSupp5.2 fun b hb => ha2Aux.trans_le (depIffSupp3.1 h1 b hb)
    have h3 := mulDep6 h2 (depIffSupp3.2 fun b _ => degNonneg (hω _) b : A ∈ smDep3 p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have hspecA : ∀ g : ι → Fin (trEnd ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ intermediateFieldAux_2 k s * N < idlEqP p (valLtOne2 (univFilter_23 κ)) a),
        G.coeff a • σ (monomial a 1) * A ∈
        smDep4 (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (y (.inr (.inr (i, g))))
          (valLtOne2 (subgroupAux_10 (ι := ι) (φ := Unit) κ i)) (2 * intermediateFieldAux_2 k s * N) := by
    intro g
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨ha1Core, ha2Aux⟩ := Finset.mem_filter.1 ha
    have hsplit : idlEqP p (valLtOne2 (Finset.univ : Finset (Bool × κ))) a =
        idlEqP p (valLtOne2 (univFilter_23 κ)) a + idlEqP p (valLtOne2 (univFilter_24 κ)) a := by
      rw [← addEq_111]; congr 1; funext toAffPt
      rcases toAffPt with ⟨b, c⟩; cases b <;> simp [valLtOne2, univFilter_23, univFilter_24]
    have hE : 2 * intermediateFieldAux_2 k s * N < idlEqP p (valLtOne2 (univFilter_24 κ)) a := by
      have := hdegAux a ha1Core; push Not at ha2Aux; linarith
    have h1 := subgroupSubfield_2 (p := p) (s := s) hn z ρ pl i g a
    have h2 : σ (monomial a 1) ∈ smDep4 (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (y (.inr (.inr (i, g))))
        (valLtOne2 (subgroupAux_10 (ι := ι) (φ := Unit) κ i)) (2 * intermediateFieldAux_2 k s * N) :=
      Submodule.mem_comap.2 (depIffSupp5.2 fun b hb => hE.trans_le (depIffSupp3.1 h1 b hb))
    have h3 := mulDep5 (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold DepSubmDepCond
  refine ⟨add_mem (hOT _ (Finset.filter_subset _ _)) (hOT _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ submDep_8 p (subgroupAux_11 ι κ Unit n s) N y (singleLe κ n i) ⊔ submDep_8 p (subgroupAux_11 ι κ Unit n s) N y (natAddZeta κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, hOT _ (Finset.filter_subset _ _)⟩, ?_,
      ⟨_, hOT _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold singleLe
  refine qMemSubmDep_7 p _ N y _ _ (hspecA _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact hspecA _
open APF.PPM.WCP.SuppWt (qMemDep2 valNonneg21) in
/-- 由整数约束推出CardPrimeCond_7。 -/
theorem supEqSubfield [CardAbs] : CardPrimeCond_7 := by
  intro _h ι κ _ _ n s k _ _ hn _ _ p _ z ρ pl N i C A ElimCardValRingCond DA _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have hZModEq_7 : supId (κ := κ) (φ := Unit) (s := s) p (m + 1) C =
      ∑ J ∈ (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support,
        subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
          ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i)
              (monomial J 1) := by
    rw [← RenameXSupportMonomialSubset.inlGt_2 (κ := κ) (φ := Unit) (m := m) (s := s) (p := p) C,
      ← RenameXSupportMonomialSubset.pointSubm_3 (ι := ι) (κ := κ) (φ := Unit) (m := m) (p := p) i,
      eval10 _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [RenameXSupportMonomialSubset.pointSubmGt]
  have hdegAux : ∀ J : ProjH (fun _ : ι => m + 1),
      subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
        ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i)
            (monomial J 1) ∈
        smDep p _ _ 1 ElimCardValRingCond := by
    intro J
    have hB := RenameXSupportMonomialSubset.depMembership_18 (IntegerPrimeVanishingCriterion.CardPrimeCond_7.addBound_177 (ι := ι) (κ := κ) (s := s)) zero_le_one
      (RenameXSupportMonomialSubset.depUniv (p := p) i) (depMem J hC)
    have hH := RenameXSupportMonomialSubset.monomialMemDep_2 (IntegerPrimeVanishingCriterion.CardPrimeCond_7.addBound_177 (ι := ι) (κ := κ) (s := s))
      (RenameXSupportMonomialSubset.depAux_42 (p := p) Finset.univ i) J 1
    rw [RenameXSupportMonomialSubset.pointSubmGt, APF.PPM.WCP.SuppWt.univEqOne] at hB
    rw [APF.PPM.WCP.SuppWt.univEqOne] at hH
    exact qMemDep2 (fun _ => le_rfl) (by
        simp only [Int.cast_one, one_mul, sub_add_cancel, le_refl])
      (mulDep hB hH)
  have hoff : ∀ J : ProjH (fun _ : ι => m + 1), idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N → ∀ i' : Fin s, i' < i →
      subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
        ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i)
            (monomial J 1) ∈
        smDep p _ _ (valLtOne2 (subgroupAux_10 κ i')) (2 * intermediateFieldAux_2 k s * N) := by
    intro J hJA i' hi'
    have hB := RenameXSupportMonomialSubset.depMembership_18 (IntegerPrimeVanishingCriterion.CardPrimeCond_7.addBound_177 (ι := ι) (κ := κ) (s := s)) le_rfl
      (RenameXSupportMonomialSubset.depPointSubm (p := p) hi') (depMem J hC)
    have hH := RenameXSupportMonomialSubset.monomialMemDep_2 (IntegerPrimeVanishingCriterion.CardPrimeCond_7.addBound_177 (ι := ι) (κ := κ) (s := s))
      (RenameXSupportMonomialSubset.depAux_42 (p := p) (subgroupAux_10 κ i') i) J 1
    rw [RenameXSupportMonomialSubset.pointSubmGt] at hB
    exact qMemDep2 (fun _ => le_rfl)
      (by simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]; exact hJA)
          (mulDep hB hH)
  refine ⟨(isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support.filter
      (fun J => idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N),
    fun J hJA => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 hJA).2
    exact ⟨hJ', hdegAux J, hoff J hJ'⟩
  ·
    have hsplit : supId (κ := κ) (φ := Unit) (s := s) p (m + 1) C * A -
        ∑ J ∈ (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support.filter
            (fun J => idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N),
          subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i)
                (monomial J 1) * A =
        ∑ J ∈ (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support.filter
            (fun J => ¬ idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N),
          subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i)
                (monomial J 1) * A := by
      rw [hZModEq_7, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
        (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support
            (fun J => idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N)]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    have hOT : ∑ J ∈ (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support.filter
            (fun J => ¬ idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N),
          subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i)
                (monomial J 1) * A ∈
        smDep5 p (subgroupAux_11 ι κ Unit (m + 1) s) (ResGeo.PFC p) N :=
      Submodule.sum_mem _ fun J _ => depIffSupp4.2 fun a ha =>
          (depIffSupp.1 (mulDep (hdegAux J) hA) a ha).trans_lt hN
    have hptAux : ∀ g : ι → Fin (trEnd ι (m + 1) s k + 1),
        ∑ J ∈ (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support.filter
            (fun J => ¬ idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N),
          subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i)
                (monomial J 1) * A ∈
        smDep4 (subgroupAux_11 ι κ Unit (m + 1) s) (ResGeo.PFC p)
            (valuesAux (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))))
          (valLtOne2 (subgroupAux_10 κ i)) (2 * intermediateFieldAux_2 k s * N) := by
      intro g
      refine Submodule.sum_mem _ fun J hJA => ?_
      have hJ' : 2 * intermediateFieldAux_2 k s * N < idlEqP p 1 J := not_le.1 (Finset.mem_filter.1 hJA).2
      have hI := RenameXSupportMonomialSubset.monomialMemDep (IntegerPrimeVanishingCriterion.CardPrimeCond_7.addBound_177 (ι := ι) (κ := κ) (s := s))
        (IntegerPrimeVanishingCriterion.CardPrimeCond_7.depInl (p := p) i _ (IntegerPrimeVanishingCriterion.CardPrimeCond_7.valuesAux_2 (m + 1) z ρ pl i g)) hJ'
      have := mulDep5 (valNonneg21 _) hI
          (subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResGeo.PFC p) J C) * A)
      convert this using 1
      ring
    refine ⟨hOT, ?_⟩
    unfold singleLe
    refine IntegerPrimeVanishingCriterion.CardPrimeCond_7.qMemSubmDep_7 _ _ (hptAux _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact hptAux _
end Arithmetic.ConstTuple.AtomDep.Over
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.AtomDep.Over
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
  ConstTuple.GeoPlace ConstTuple.ContainsSpecialLinearNumberField
open APF.PPM (sm6 finrankAux)
section unifEqRoot
variable {L V : Type} [DecidableEq L] {p : ℕ} [Fact p.Prime] {dep : L → ℕ} {N : ℝ}
  {y : V → L → WittField p}
variable (p dep N y) in
/-- 由submDep_8构造submSubfield_18。 -/
private def submSubfield_18 (w : APF.PPM.sm6 (IhCases L V)) :
    Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) dep) :=
  (submDep_8 p dep N y w).map (smDep5 p dep (ResGeo.PFC p) N).subtype
/-- 由定义得属于submSubfield_18。 -/
private theorem submSubfieldIffDep_2 {w : APF.PPM.sm6 (IhCases L V)} {Q : psIdl (ResGeo.PFC p) dep} :
    Q ∈ submSubfield_18 p dep N y w ↔ DepSubmDepCond p dep N y w Q :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩
/-- 由map_sup推出交恒等式。 -/
private theorem submSubfieldEq_3 (w w' : APF.PPM.sm6 (IhCases L V)) :
    submSubfield_18 p dep N y (w ⊓ w') = submSubfield_18 p dep N y w ⊔ submSubfield_18 p dep N y w' :=
  Submodule.map_sup _ _ _
/-- 用归纳法证明属于submSubfield_18。 -/
private theorem qMemSubmSubfield {w : APF.PPM.sm6 (IhCases L V)}
    {l : List (APF.PPM.sm6 (IhCases L V))}
    {Q : psIdl (ResGeo.PFC p) dep} (h : Q ∈ submSubfield_18 p dep N y w)
    (hl : ∀ x ∈ l, Q ∈ submSubfield_18 p dep N y x) :
    Q ∈ submSubfield_18 p dep N y (.sm45 w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := submSubfieldIffDep_2.1 (hl x List.mem_cons_self)
    obtain ⟨h0, h3⟩ := submSubfieldIffDep_2.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact submSubfieldIffDep_2.2 ⟨h1, h2, h3⟩
/-- 由2推出属于submSubfield_18。 -/
private theorem qMemSubmSubfield_3 {v : V} {T : Finset L} {θ : ℝ} {Q : psIdl (ResGeo.PFC p) dep}
    (h : Q ∈ smDep5 p dep (ResGeo.PFC p) N)
    (hQ : Q ∈ smDep4 dep (ResGeo.PFC p) (y v) (valLtOne2 T) (θ * N)) :
    Q ∈ submSubfield_18 p dep N y (.atom (.t v T θ)) :=
  submSubfieldIffDep_2.2 ⟨h, hQ⟩
end unifEqRoot
/-- 改写后证明algIndepEqZero恒等式。 -/
private theorem depEqCoeff_3 {L : Type} {dep : L → ℕ} {p : ℕ} [Fact p.Prime]
    (y : Pt p L (ResGeo.PFC p)) (l : L)
    (h : 0 < dep l) : algIndepEqZero dep (ResGeo.PFC p) y (X (bottomCore l h)) =
        C ((y l).coeff 0) + X (bottomCore l h) := by
  rw [algIndepEqZero, ev, aeval_X]
  show ((Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) dep) y + aevalId p dep (ResGeo.PFC p) :
      Pt p L _) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, aevalEqEqBottom l h]
  rfl
/-- 用归纳法证明系数恒等式。 -/
private theorem coeffEq_96 {p : ℕ} [Fact p.Prime] {w : WittField p}
    (hw : WittVector.frobenius w = w) (j : ℕ) :
    w.coeff 0 ^ p ^ j = w.coeff 0 := by
  induction j with
  | zero => rw [pow_zero, pow_one]
  | succ j ih => rw [pow_succ, pow_mul, ih, ← WittVector.coeff_frobenius_charP, hw]
/-- 分情形证明CardPrimeCond_3。 -/
theorem oneLeCastInl [CardAbs] : CardPrimeCond_3 := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N i gg E A DA _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have hm0 : 0 < subgroupAux_11 ι κ Unit (m + 1) s (.inl (pl i)) := Nat.succ_pos m
  have h0 : 0 < subgroupAux_11 ι κ Unit (m + 1) s (.inr (.inr (.inl (i, ())))) := Nat.one_pos
  have toFunFinsupp : supId (κ := κ) (φ := Unit) (s := s) p (m + 1) (grpOver p _ _ (X (pl i))) =
      X (bottomCore _ hm0) ^ p ^ m := by
    rw [grpOver, aeval_X, map_pow, aevalEqEqBottom (pl i) (Nat.succ_pos m), Nat.add_sub_cancel]
    exact congrArg (· ^ p ^ m) (rename_X _ _)
  rw [toFunFinsupp]
  have logDetGt := fun ω j => depMembership_13 (p := p) (K := ResGeo.PFC p) (ω := ω) hm0 rfl j
  have hDepMembershipEq := fun ω j => depMembership_13 (p := p) (K := ResGeo.PFC p) (ω := ω) (m := 0) h0 rfl j
  simp only [pow_zero, pow_one] at hDepMembershipEq
  have hBottomEqBy : (X (bottomCore _ h0) : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit (m + 1) s)) ∈ smDep p _ _ 1 k := by
    have := SigDep.qDep (hDepMembershipEq 1 1)
    rw [pow_one] at this
    exact depBound_3 (by simpa using hk) this
  have hBottomEqBy_2 : (X (bottomCore _ hm0) ^ p ^ m : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit (m + 1) s)) ∈ smDep p _ _
      1 k := by
    have := SigDep.qDep (logDetGt 1 1)
    rw [pow_one] at this
    exact depBound_3 (by simpa using hk) this
  have iU : ∀ g : ι → Fin (trEnd ι (m + 1) s k + 1), algIndepEqZero (subgroupAux_11 ι κ Unit (m + 1) s) (ResGeo.PFC p)
      (valuesAux (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))))
      (X (bottomCore _ hm0) ^ p ^ m - X (bottomCore _ h0)) ∈ smDep3 p _ _ (valLtOne2 (subgroupAux_10 κ i)) 1 := fun g => by
    have sr57 : valuesAux (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))) (.inl (pl i)) =
        ((g (pl i) : ℕ) : WittField p) := by
      show (⇑WittVector.frobenius)^[m + 1 - (m + 1)] _ = _
      rw [Nat.sub_self]
      rfl
    have submZMod_12 : valuesAux (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g)))
        (.inr (.inr (.inl (i, ())))) =
        ((g (pl i) : ℕ) : WittField p) :=
      Function.iterate_fixed (map_natCast _ _) _
    have hw : WittVector.frobenius ((g (pl i) : ℕ) : WittField p) = ((g (pl i) : ℕ) : WittField p) :=
        map_natCast _ _
    rw [map_sub, map_pow, depEqCoeff_3, depEqCoeff_3, sr57, submZMod_12, add_pow_char_pow, ← map_pow,
        coeffEq_96 hw,
      (add_sub_add_left_eq_sub)]
    have h1 := SigDep.qDep5 (logDetGt (valLtOne2 (subgroupAux_10 κ i)) 1)
    have h2 := SigDep.qDep5 (hDepMembershipEq (valLtOne2 (subgroupAux_10 κ i)) 1)
    rw [pow_one, Nat.cast_one, one_mul, valLtOne2, ite_eq_left (by simp [subgroupAux_10])] at h1 h2
    exact Submodule.sub_mem _ h1 h2
  have y0A : valuesAux (s := s) (k := k) (m + 1) z ρ pl (.inl ()) = 0 :=
    funext fun _ => Function.iterate_fixed (map_zero _) _
  generalize (X (bottomCore _ hm0) ^ p ^ m : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit (m + 1) s)) =
      U at hBottomEqBy_2 iU ⊢
  generalize (X (bottomCore _ h0) : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit (m + 1) s)) = π at hDepMembershipEq hBottomEqBy iU ⊢
  refine submSubfieldIffDep_2.1 ?_
  have toFunFinsupp : U ^ E = (π + (U - π)) ^ E := by rw [add_sub_cancel]
  rw [submSubfieldEq_3, toFunFinsupp, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hjE : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have hOT : π ^ j * (U - π) ^ (E - j) * A ∈ smDep5 p (subgroupAux_11 ι κ Unit (m + 1) s) (ResGeo.PFC p) N :=
    SigDep.qDep3 (mulDep (mulDep (powDep hBottomEqBy j)
        (powDep (Submodule.sub_mem _ hBottomEqBy_2 hBottomEqBy) _)) hA) (by
      rw [Nat.cast_sub hjE]
      linarith)
  by_cases hj' : (gg + intermediateFieldAux_2 k s) * N < j
  · refine Submodule.mem_sup_right (qMemSubmSubfield_3 hOT ?_)
    rw [y0A, depE9, mul_assoc]
    refine SigDep.mulSmDep (SigDep.valNonneg21 _)
      (SigDep.qDep2 (SigDep.qDep5 (hDepMembershipEq _ j)) ?_) _
    rwa [valLtOne2, ite_eq_left (Finset.mem_singleton_self _), mul_one]
  · have normLePow : ∀ g, π ^ j * (U - π) ^ (E - j) * A ∈ submSubfield_18 p _ N
        (valuesAux (s := s) (k := k) (m + 1) z ρ pl)
        (.atom (.t (.inr (.inr (i, g))) (subgroupAux_10 κ i) (2 * intermediateFieldAux_2 k s))) := fun g =>
      qMemSubmSubfield_3 hOT (powMemSubmDep (SigDep.valNonneg21 _) (iU g) (by
        rw [Nat.cast_sub hjE]
        linarith) _ _)
    refine Submodule.mem_sup_left (qMemSubmSubfield (normLePow _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact normLePow _
end Arithmetic.ConstTuple.AtomDep.Over
end
end
end

/- P.M58124 -/
/- 在维特坐标上构造辅助多项式。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam.AdjugateFilterNe
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.elim2.ArithSubmMatrixCond_3
open Arithmetic.submoduleMatrix.RationalPointAux (mvPolyWittVector)
section ExpSr
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {s : ℕ}
/-- 逐点定义valuationLtOne_15。 -/
def valuationLtOne_15 (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) :
    Matrix (Fin s) (Fin s) (MvPolynomial (Fin s) K) :=
  Matrix.of fun i l => (pderiv l (f i)).map (WittVector.constantCoeff (p := p) (R := K))
variable {F : Type} [Field F] [Algebra (MvPolynomial (Fin s) K) F] [Algebra K F]
  [IsScalarTower K (MvPolynomial (Fin s) K) F]
/-- 按条件分段定义mvPolyAux_74。 -/
def mvPolyAux_74 (m k : ℕ) (l : Fin s) : mvPolyWittVector_2 F s m := if h : k < m then X (l, ⟨k, h⟩) else 0
/-- 逐点定义wittVector_75。 -/
def wittVector_75 (m : ℕ) (e : ℕ → Fin s → mvPolyWittVector_2 F s m) (l : Fin s) : WittVector p (mvPolyWittVector_2 F s m) :=
  inlE p (C (algebraMap _ F (X l : MvPolynomial (Fin s) K))) fun k : Fin m => e k l
/-- 用幂运算定义algebraMapDet。 -/
def algebraMapDet (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (k : ℕ) (i l : Fin s) : F :=
  ((algebraMap _ F (valuationLtOne_15 p f).det)⁻¹ * algebraMap _ F ((valuationLtOne_15 p f).adjugate i l)) ^ p ^ (k + 1)
/-- 以求和定义mvPolyEval_17。 -/
def mvPolyEval_17 (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (m : ℕ)
    (e : ℕ → Fin s → mvPolyWittVector_2 F s m) (k : ℕ) (i : Fin s) : mvPolyWittVector_2 F s m :=
  ∑ l, C (algebraMapDet p f k i l) * (mvPolyAux_74 m k l -
    (eval₂ (coeffEqSupp p K (mvPolyWittVector_2 F s m)) (fun l' => depSR.algIndepEqZero k (wittVector_75 (K := K) p m e l')) (f l)).coeff (k + 1))
/-- 由stepTerminationBy构造arithAux_85。 -/
def arithAux_85 (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (m : ℕ) : ℕ → Fin s → mvPolyWittVector_2 F s m :=
  stepTerminationBy (mvPolyEval_17 p f m)
omit [Fact p.Prime] [CharP K p] [Algebra K F] [IsScalarTower K (MvPolynomial (Fin s) K) F] in
/-- 用外延性验证depSR.algIndepEqZero恒等式。 -/
theorem subsemiringDepWittVector (m : ℕ) {e e' : ℕ → Fin s → mvPolyWittVector_2 F s m} {k : ℕ}
    (h : ∀ n < k, e n = e' n) (l : Fin s) :
    depSR.algIndepEqZero k (wittVector_75 (K := K) p m e l) = depSR.algIndepEqZero k (wittVector_75 (K := K) p m e' l) := by
  refine WittVector.ext fun n => ?_
  rw [subsemiringDepEqCoeff, subsemiringDepEqCoeff]
  split_ifs with hn
  · rcases n with _ | n
    · rfl
    · change (if h : n < m then e (⟨n, h⟩ : Fin m) l else 0) =
        (if h : n < m then e' (⟨n, h⟩ : Fin m) l else 0)
      split_ifs with hm
      · exact congrFun (h n (by omega)) l
      · rfl
  · rfl
omit [CharP K p] [IsScalarTower K (MvPolynomial (Fin s) K) F] in
/-- 逐点验证arithAux_85恒等式。 -/
theorem unfoldStepEq (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (m k : ℕ) :
    arithAux_85 (F := F) p f m k = mvPolyEval_17 p f m (arithAux_85 p f m) k := by
  unfold arithAux_85
  refine stepEq_26 _ (fun e e' k h => ?_) k
  unfold mvPolyEval_17
  have ht : (fun l' => depSR.algIndepEqZero k (wittVector_75 (K := K) p m e l')) =
      fun l' => depSR.algIndepEqZero k (wittVector_75 (K := K) p m e' l') :=
    funext (subsemiringDepWittVector p m h)
  rw [ht]
omit [CharP K p] in
/-- 分情形证明属于Ψ.F。 -/
theorem evalMemPow_2 {S : Type} [CommRing S] [CharP S p] [Algebra K S] (Ψ : WVD.MulSubgroups S)
    (monotoneAux_93 : Monotone Ψ.F) (hc : ∀ r : K, algebraMap K S r ∈ Ψ.F 0) (κ α β g : ℕ)
    (P : MvPolynomial (Fin s) (WittVector p K)) (hP : P.totalDegree ≤ g)
    (b : Fin s → WittVector p S)
    (j : ℕ) (hb0Aux : ∀ l, (b l).coeff 0 ∈ Ψ.F κ)
    (hb : ∀ l n, 1 ≤ n → n ≤ j → (b l).coeff n ∈ Ψ.F ((α * n - β : ℤ) * (p : ℤ) ^ n))
    (hbz : ∀ l n, j < n → (b l).coeff n = 0) (μ : ℤ) (h1 : (κ * g : ℤ) ≤ μ)
    (h2 : (κ * g - α + α * (j + 1) : ℤ) ≤ μ) (h3 : (κ * g - 2 * β + α * (j + 1) : ℤ) ≤ μ) :
    (eval₂ (coeffEqSupp p K S) b P).coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) := by
  classical
  obtain ⟨⟨Ψ₁, hWittVector_23, toAffineAux_6⟩, hI₁, redAux_15⟩ := primeArith p S Ψ α (j + 1) monotoneAux_93
  obtain ⟨⟨matrixMvPoly_41, hMonicEq_2, algebraMapAux_171⟩, hI₀, -⟩ := primeArith p S Ψ 0 (j + 1) monotoneAux_93
  have hp : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
  have hWittVector_7 : ∀ (γ : ℤ) w, AnalyticAtH Ψ γ (j + 1) w → w ∈ Ψ₁.F γ := fun γ w h => (toAffineAux_6 γ w).2 (hI₁ γ w h).1
  have hWittVector_6 : ∀ (γ : ℤ) w, AnalyticAtH Ψ γ (j + 1) w → w ∈ matrixMvPoly_41.F γ := fun γ w h => (algebraMapAux_171 γ w).2 (hI₀ γ w h).1
  have shift : ∀ (γ : ℤ) w, AnalyticAtH Ψ γ (j + 1) w → w.coeff 0 = 0 → w ∈ Ψ₁.F (γ - α) :=
    fun γ w h h0 => (toAffineAux_6 _ w).2 ((hI₁ γ w h).2 h0)
  have hAddEq_36 : ∀ (γ : ℤ) w, w ∈ matrixMvPoly_41.F γ → AnalyticAtH Ψ γ (j + 1) w := fun γ w h k hk => by
    simpa using (algebraMapAux_171 γ w).1 h k hk
  have hWittVectorEqBy_3 : ∀ (γ : ℤ) (t : S), t ∈ Ψ.F γ → AnalyticAtH Ψ γ (j + 1) (WittVector.teichmuller p t) := by
    intro γ t ht k _
    rcases k with _ | k
    · simpa using ht
    · simp
  have hcst : ∀ r : WittVector p K, AnalyticAtH Ψ 0 (j + 1) (coeffEqSupp p K S r) := by
    intro r k _
    rw [zero_mul, coeffEqSupp, WittVector.map_coeff]
    exact hc _
  set c := coeffEqSupp p K S with submAux_696
  have hc₁ : ∀ r, c r ∈ Ψ₁.F 0 := fun r => hWittVector_7 0 _ (hcst r)
  have hc₀ : ∀ r, c r ∈ matrixMvPoly_41.F 0 := fun r => hWittVector_6 0 _ (hcst r)
  obtain ⟨a, ha⟩ : ∃ a : Fin s → WittVector p S,
      ∀ o, a o = WittVector.teichmuller p ((b o).coeff 0) := ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Fin s → WittVector p S, ∀ o,
      h o = WittVector.mk p fun k => if k = 0 then 0 else (b o).coeff k := ⟨_, fun _ => rfl⟩
  have hSubsemiringDepEqAdd : ∀ o, b o = a o + h o := by
    intro o
    refine WittVector.ext fun k => ?_
    rw [WittVector.coeff_add_of_disjoint k (a o) (h o) ?_]
    · rcases k with _ | k
      · simp [ha, hh]
      · simp [ha, hh]
    · intro n
      rcases n with _ | n
      · right; simp [hh]
      · left; simp [ha]
  have ha₁ : ∀ o, a o ∈ Ψ₁.F ((κ : ℕ) : ℤ) := fun o => by
    rw [ha]; exact hWittVector_7 _ _ (hWittVectorEqBy_3 _ _ (hb0Aux o))
  have ha₀ : ∀ o, a o ∈ matrixMvPoly_41.F ((κ : ℕ) : ℤ) := fun o => by
    rw [ha]; exact hWittVector_6 _ _ (hWittVectorEqBy_3 _ _ (hb0Aux o))
  have hh₁ : ∀ o, h o ∈ Ψ₁.F (-((β : ℕ) : ℤ)) := by
    intro o
    refine (toAffineAux_6 _ _).2 fun k _ => ?_
    rw [hh]
    simp only [WittVector.coeff_mk]
    split_ifs with hk0Aux
    · exact zero_mem _
    · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      by_cases hnj : n + 1 ≤ j
      · convert hb o (n + 1) (by omega) hnj using 2
        push_cast; ring
      · rw [hbz o (n + 1) (by omega)]
        exact zero_mem _
  obtain ⟨hPa, hrem⟩ := asSumSumInduction (WittVector p K) (WittVector p S) (Fin s) c Ψ₁ κ β g a h P
    hWittVector_23 hc₁ (fun o => ⟨ha₁ o, hh₁ o⟩) hP
  have hTotalDegreeLeSub : ∀ Q : MvPolynomial (Fin s) (WittVector p K), Q.totalDegree ≤ g →
      eval₂ c a Q ∈ matrixMvPoly_41.F ((κ * g : ℕ) : ℤ) := fun Q hQ =>
    (asSumSumInduction (WittVector p K) (WittVector p S) (Fin s) c matrixMvPoly_41 κ 0 g a 0 Q
      hMonicEq_2 hc₀ (fun o => ⟨ha₀ o, by simp⟩) hQ).1
  obtain ⟨tt, httAux⟩ : ∃ tt : Fin s → WittVector p S, ∀ o,
      tt o = WittVector.teichmuller p ((eval₂ c a (pderiv o P)).coeff 0) := ⟨_, fun _ => rfl⟩
  have hXDistinct : ∀ o, (pderiv o P).totalDegree ≤ g := fun o => (pderivEqZero o P).trans hP
  have hAddEq_45 : ∀ o, AnalyticAtH Ψ ((κ * g : ℕ) : ℤ) (j + 1) (tt o) := fun o => by
    rw [httAux]; exact hWittVectorEqBy_3 _ _ (by simpa using hAddEq_36 _ _ (hTotalDegreeLeSub _ (hXDistinct o)) 0 (Nat.zero_le _))
  have hd : ∀ o, eval₂ c a (pderiv o P) - tt o ∈ Ψ₁.F (((κ * g : ℕ) : ℤ) - α) := by
    intro o
    refine shift _ _ (hAddEq_36 _ _ (sub_mem (hTotalDegreeLeSub _ (hXDistinct o)) (hWittVector_6 _ _ (hAddEq_45 o)))) ?_
    change WittVector.constantCoeff (p := p) (eval₂ c a (pderiv o P) - tt o) = 0
    rw [map_sub, httAux]
    exact sub_eq_zero.2 rfl
  obtain ⟨iteratedPreimage, hp1, hp2, hp3, hPowEqZeroLe⟩ : ∃ iteratedPreimage : Bool × Option (Fin s) → WittVector p S,
      iteratedPreimage (false, none) = eval₂ c a P ∧
      iteratedPreimage (true, none) = eval₂ c (a + h) P - eval₂ c a P - ∑ o, eval₂ c a (pderiv o P) * h o ∧
      (∀ o, iteratedPreimage (false, some o) = tt o * h o) ∧
      (∀ o, iteratedPreimage (true, some o) = (eval₂ c a (pderiv o P) - tt o) * h o) :=
    ⟨fun x => Option.elim x.2
      (cond x.1 (eval₂ c (a + h) P - eval₂ c a P - ∑ o, eval₂ c a (pderiv o P) * h o)
        (eval₂ c a P))
      (fun o => cond x.1 ((eval₂ c a (pderiv o P) - tt o) * h o) (tt o * h o)),
      rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  have hsum : eval₂ c (a + h) P = ∑ x, iteratedPreimage x := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option (fun subringEqColEq => iteratedPreimage (true, subringEqColEq)),
      Fintype.sum_option (fun subringEqColEq => iteratedPreimage (false, subringEqColEq)), hp1, hp2]
    simp only [hp3, hPowEqZeroLe]
    have e1 : ∑ o, eval₂ c a (pderiv o P) * h o =
        ∑ o, tt o * h o + ∑ o, (eval₂ c a (pderiv o P) - tt o) * h o := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun o _ => by ring
    linear_combination e1
  have hGBound_3 : (((κ * g : ℕ) : ℤ)) = (κ * g : ℤ) := by push_cast; ring
  have filter54 : (0 : ℤ) ≤ β := Int.natCast_nonneg β
  have hα0 : (0 : ℤ) ≤ α := Int.natCast_nonneg α
  have hball : ∀ x ∈ (Finset.univ : Finset (Bool × Option (Fin s))),
      CoeffCond_6 p Ψ α ((κ * g : ℕ) : ℤ) (j + 1) (iteratedPreimage x) := by
    rintro ⟨_ | _, _ | o⟩ _
    · rw [hp1]; exact (toAffineAux_6 _ _).1 hPa
    · rw [hp3]
      exact (toAffineAux_6 _ _).1 (hWittVector_23 (by linarith) (Ψ₁.mul (hWittVector_7 _ _ (hAddEq_45 o)) (hh₁ o)))
    · rw [hp2]; exact (toAffineAux_6 _ _).1 (hWittVector_23 (by linarith) hrem)
    · rw [hPowEqZeroLe]; exact (toAffineAux_6 _ _).1 (hWittVector_23 (by linarith) (Ψ₁.mul (hd o) (hh₁ o)))
  have hcar := redAux_15 ((κ * g : ℕ) : ℤ) _ Finset.univ iteratedPreimage hball (j + 1) (by omega) le_rfl
  have subMemL : ∀ (γ : ℤ) w, w ∈ Ψ₁.F γ → γ + α * ((j + 1 : ℕ) : ℤ) ≤ μ →
      w.coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) := by
    intro γ w hw hγ
    exact monotoneAux_93 (mul_le_mul_of_nonneg_right hγ (pow_nonneg hp _)) ((toAffineAux_6 γ w).1 hw (j + 1) le_rfl)
  have hcoefCore : ∀ x, (iteratedPreimage x).coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) := by
    rintro ⟨_ | _, _ | o⟩
    · rw [hp1]
      have h0 := hAddEq_36 _ _ (hTotalDegreeLeSub P hP) (j + 1) le_rfl
      exact monotoneAux_93 (mul_le_mul_of_nonneg_right (by rw [hGBound_3]; exact h1) (pow_nonneg hp _)) h0
    · rw [hp3, httAux, WVD.wittEqCoeff, hh]
      simp [hbz o (j + 1) (by omega)]
    · rw [hp2]; exact subMemL _ _ hrem (by push_cast at h3 ⊢; linarith)
    · rw [hPowEqZeroLe]; exact subMemL _ _ (Ψ₁.mul (hd o) (hh₁ o)) (by push_cast at h2 ⊢; linarith)
  have hle : (((κ * g : ℕ) : ℤ) - α + α * ((j + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (j + 1) ≤
      μ * (p : ℤ) ^ (j + 1) :=
    mul_le_mul_of_nonneg_right (by push_cast at h2 ⊢; linarith) (pow_nonneg hp _)
  have hIteratedPreimageMembership : (∑ x, iteratedPreimage x).coeff (j + 1) - ∑ x, (iteratedPreimage x).coeff (j + 1) +
      ∑ x, (iteratedPreimage x).coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) :=
    (add_mem) (monotoneAux_93 hle hcar) (sum_mem fun x _ => hcoefCore x)
  rw [sub_add_cancel] at hIteratedPreimageMembership
  rw [show b = a + h from funext hSubsemiringDepEqAdd, hsum]
  exact hIteratedPreimageMembership
omit [CharP K p] [IsScalarTower K (MvPolynomial (Fin s) K) F] in
/-- 用归纳法证明属于Ψ.F。 -/
theorem powMembership_6 (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (g : ℕ)
    (hf : ∀ i, (f i).totalDegree ≤ g) (m : ℕ) [CharP (mvPolyWittVector_2 F s m) p] (Ψ : WVD.MulSubgroups (mvPolyWittVector_2 F s m))
    (monotoneAux_93 : Monotone Ψ.F) (hc : ∀ r : K, algebraMap K (mvPolyWittVector_2 F s m) r ∈ Ψ.F 0) (κ α β τ : ℕ)
    (h0 : ∀ l, C (algebraMap _ F (X l : MvPolynomial (Fin s) K)) ∈ Ψ.F κ)
    (hM : ∀ k i l, C (algebraMapDet p f k i l) ∈ Ψ.F (τ * (p : ℤ) ^ (k + 1)))
    (hY : ∀ k l, k < m → mvPolyAux_74 m k l ∈ Ψ.F ((α * (k + 1) - β - τ : ℤ) * (p : ℤ) ^ (k + 1)))
    (hα : κ * g + β + τ ≤ α) (hβ : κ * g + τ ≤ β) :
    ∀ k < m, ∀ i, arithAux_85 p f m k i ∈ Ψ.F ((α * (k + 1) - β : ℤ) * (p : ℤ) ^ (k + 1)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk i
  have hIsIntegral : (κ * g + β + τ : ℤ) ≤ α := by exact_mod_cast hα
  have hIsIntegralEqBy : (κ * g + τ : ℤ) ≤ β := by exact_mod_cast hβ
  have hk0Aux : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  have hα0 : (0 : ℤ) ≤ α := Int.natCast_nonneg α
  rw [unfoldStepEq, mvPolyEval_17]
  have hsplit : ((α * (k + 1) - β : ℤ)) * (p : ℤ) ^ (k + 1) =
      (τ : ℤ) * (p : ℤ) ^ (k + 1) + (α * (k + 1) - β - τ : ℤ) * (p : ℤ) ^ (k + 1) := by ring
  rw [hsplit]
  refine sum_mem fun l _ => Ψ.mul (hM k i l) (sub_mem (hY k l hk) ?_)
  refine evalMemPow_2 p Ψ monotoneAux_93 hc κ α β g (f l) (hf l) _ k ?_ ?_ ?_ _ ?_ ?_ ?_
  · intro l'
    rw [subsemiringDepEqCoeff, ite_eq_left_of_eq_true _ _ (eq_true (Nat.zero_le k))]
    exact h0 l'
  · intro l' n hn1 hnk
    rw [subsemiringDepEqCoeff, ite_eq_left_of_eq_true _ _ (eq_true hnk)]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hDepthEq_2 : n' < m := by omega
    have e : (wittVector_75 (K := K) p m (arithAux_85 (F := F) p f m) l').coeff (n' + 1) =
        arithAux_85 (F := F) p f m n' l' := by
      change (if h : n' < m then arithAux_85 p f m ((⟨n', h⟩ : Fin m) : ℕ) l' else 0) = _
      simp only [hDepthEq_2, dite_true]
    rw [e]
    convert ih n' (by omega) hDepthEq_2 l' using 2
    push_cast
    ring
  · intro l' n hn
    rw [subsemiringDepEqCoeff, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  · nlinarith
  · linarith
  · linarith
end ExpSr
section Universal
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {s : ℕ}
omit [CharP K p] in
/-- 改写后证明系数恒等式。 -/
theorem coeffEqAeval_3 {A σ : Type} [CommRing A] [Algebra K A] (x : σ → WittVector p A)
    (P : MvPolynomial σ (WittVector p K)) :
    (mvPolyWittVector p K x P).coeff 0 =
      aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) := by
  change WittVector.constantCoeff (p := p) (eval₂ (WittVector.map (algebraMap K A)) x P) = _
  rw [eval₂_comp_left, aeval_def, eval₂_map]
  congr 1
omit [CharP K p] in
/-- 用外延性验证WittVector.map恒等式。 -/
theorem wittVectorEqSubfield {A B σ : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (ψ : A →ₐ[K] B) (x : σ → WittVector p A) (P : MvPolynomial σ (WittVector p K)) :
    WittVector.map (ψ : A →+* B) (mvPolyWittVector p K x P) =
      mvPolyWittVector p K (fun l => WittVector.map (ψ : A →+* B) (x l)) P := by
  change WittVector.map _ (eval₂ _ x P) = eval₂ _ _ P
  rw [eval₂_comp_left]
  congr 1
  refine RingHom.ext fun r => WittVector.ext fun n => ?_
  simp [WittVector.map_coeff]
/-- 整理多项式得和式恒等式。 -/
theorem sumEq_205 {L : Type} [Field L] [CharP L p] (n : ℕ) (d : L) (hd : d ≠ 0)
    (A J : Matrix (Fin s) (Fin s) L) (dependsOnAux_17 : A * J = d • 1) (z : Fin s → L) (i : Fin s) :
    ∑ l, (d⁻¹ * A i l) ^ p ^ n * ∑ l', J l l' ^ p ^ n * z l' = z i := by
  classical
  have key : ∀ l', ∑ l, (d⁻¹ * A i l) ^ p ^ n * J l l' ^ p ^ n = if i = l' then 1 else 0 := by
    intro l'
    have e1 : ∑ l, (d⁻¹ * A i l) ^ p ^ n * J l l' ^ p ^ n =
        (∑ l, d⁻¹ * A i l * J l l') ^ p ^ n := by
      rw [sum_pow_char_pow]
      exact Finset.sum_congr rfl fun l _ => (mul_pow _ _ _).symm
    have e2 : ∑ l, d⁻¹ * A i l * J l l' = d⁻¹ * (A * J) i l' := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e1, e2, dependsOnAux_17, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs
    · rw [mul_one, inv_mul_cancel₀ hd, one_pow]
    · rw [mul_zero, mul_zero, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  calc ∑ l, (d⁻¹ * A i l) ^ p ^ n * ∑ l', J l l' ^ p ^ n * z l'
      = ∑ l', (∑ l, (d⁻¹ * A i l) ^ p ^ n * J l l' ^ p ^ n) * z l' := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = z i := by simp [key]
/-- 用归纳法证明系数恒等式。 -/
theorem evalGtCoeff (f : Fin s → MvPolynomial (Fin s) (WittVector p K))
    {F : Type} [Field F] [Algebra (MvPolynomial (Fin s) K) F] [Algebra K F]
    [IsScalarTower K (MvPolynomial (Fin s) K) F]
    {L : Type} [Field L] [Algebra K L] (hMap_301 : F →+* L) (x : Fin s → WittVector p L)
    (mvPolyAux_1026 : ∀ a : MvPolynomial (Fin s) K, hMap_301 (algebraMap _ F a) = aeval (fun l => (x l).coeff 0) a)
    (hΔ : aeval (fun l => (x l).coeff 0) (valuationLtOne_15 p f).det ≠ 0) (m : ℕ) :
    ∀ k < m, ∀ i, eval₂ hMap_301 (fun v : Fin s × Fin m => (mvPolyWittVector p K x (f v.1)).coeff (v.2 + 1))
      (arithAux_85 (F := F) p f m k i) = (x i).coeff (k + 1) := by
  classical
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  set y : Fin s × Fin m → L := fun v => (mvPolyWittVector p K x (f v.1)).coeff (v.2 + 1) with hy
  set φ : mvPolyWittVector_2 F s m →+* L := eval₂Hom hMap_301 y with hφ
  have hEqAux_44 : ∀ Q, eval₂ hMap_301 y Q = φ Q := fun Q => rfl
  have hPolyEqEval : ∀ r, φ (C r) = hMap_301 r := fun r => eval₂_C _ _ _
  have hMvPolyEqMkQ : ∀ v, φ (X v) = y v := fun v => eval₂_X _ _ _
  have hOneEq_17 : ∀ r : K, hMap_301 (algebraMap K F r) = algebraMap K L r := by
    intro r
    rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin s) K) F, mvPolyAux_1026,
      MvPolynomial.algebraMap_eq, aeval_C]
  have hmapAux : ∀ w : WittVector p K, WittVector.map φ (coeffEqSupp p K (mvPolyWittVector_2 F s m) w) = coeffEqSupp p K L w := by
    intro w
    refine WittVector.ext fun n => ?_
    rw [coeffEqSupp, coeffEqSupp, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff,
      MvPolynomial.algebraMap_apply, hPolyEqEval, hOneEq_17]
  set castAddEqEval : MvPolynomial (Fin s) K →+* L := (aeval fun l => (x l).coeff 0).toRingHom with finsuppSingle_54
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk i
  rw [hEqAux_44]
  have hagreeA : ∀ l', depSR.algIndepEqZero k (x l') =
      WittVector.map φ (depSR.algIndepEqZero k (wittVector_75 (K := K) p m (arithAux_85 (F := F) p f m) l')) := by
    intro l'
    refine WittVector.ext fun n => ?_
    rw [WittVector.map_coeff, subsemiringDepEqCoeff, subsemiringDepEqCoeff]
    split_ifs with hn
    · rcases n with _ | n
      · change (x l').coeff 0 = φ (C (algebraMap _ F (X l' : MvPolynomial (Fin s) K)))
        rw [hPolyEqEval, mvPolyAux_1026, aeval_X]
      · have hnm : n < m := by omega
        change (x l').coeff (n + 1) = φ (if h : n < m then arithAux_85 (F := F) p f m n l' else 0)
        simp only [hnm, ↓reduceDIte]
        rw [← hEqAux_44, ih n (by omega) hnm l']
    · rw [map_zero]
  have hL := primeArith_4 p asSumSumInduction (WittVector p K) L (Fin s) (coeffEqSupp p K L) x
  have hrestA : ∀ l, φ ((eval₂ (coeffEqSupp p K (mvPolyWittVector_2 F s m))
      (fun l' => depSR.algIndepEqZero k (wittVector_75 (K := K) p m (arithAux_85 (F := F) p f m) l')) (f l)).coeff (k + 1)) =
      (eval₂ (coeffEqSupp p K L) (fun l' => depSR.algIndepEqZero k (x l')) (f l)).coeff (k + 1) := by
    intro l
    rw [← WittVector.map_coeff, eval₂_comp_left]
    congr 2
    · exact RingHom.ext hmapAux
    · funext l'
      exact (hagreeA l').symm
  have hJA : ∀ l l', (eval₂ (coeffEqSupp p K L) x (pderiv l' (f l))).coeff 0 = castAddEqEval (valuationLtOne_15 p f l l') :=
    fun l l' => coeffEqAeval_3 p x _
  have uniformPoints_2 : ∀ l, y (l, ⟨k, hk⟩) -
      (eval₂ (coeffEqSupp p K L) (fun l' => depSR.algIndepEqZero k (x l')) (f l)).coeff (k + 1) =
      ∑ l', castAddEqEval (valuationLtOne_15 p f l l') ^ p ^ (k + 1) * (x l').coeff (k + 1) := by
    intro l
    have h := hL (f l) k
    simp only [hJA] at h
    change (eval₂ (coeffEqSupp p K L) x (f l)).coeff (k + 1) - _ = _
    rw [h]
    ring
  have dependsOnAux_17 : ((valuationLtOne_15 p f).adjugate.map castAddEqEval) * ((valuationLtOne_15 p f).map castAddEqEval) = castAddEqEval (valuationLtOne_15 p f).det • 1 := by
    have h := congrArg (RingHom.mapMatrix castAddEqEval) (Matrix.adjugate_mul (valuationLtOne_15 p f))
    rw [map_mul] at h
    refine h.trans ?_
    ext a b
    by_cases hab : a = b <;> simp [hab]
  rw [unfoldStepEq, mvPolyEval_17, map_sum]
  have htermA : ∀ l, φ (C (algebraMapDet p f k i l) * (mvPolyAux_74 m k l -
      (eval₂ (coeffEqSupp p K (mvPolyWittVector_2 F s m))
        (fun l' => depSR.algIndepEqZero k (wittVector_75 (K := K) p m (arithAux_85 (F := F) p f m) l'))
        (f l)).coeff (k + 1))) =
      ((castAddEqEval (valuationLtOne_15 p f).det)⁻¹ * ((valuationLtOne_15 p f).adjugate.map castAddEqEval) i l) ^ p ^ (k + 1) *
        ∑ l', ((valuationLtOne_15 p f).map castAddEqEval) l l' ^ p ^ (k + 1) * (x l').coeff (k + 1) := by
    intro l
    rw [map_mul, map_sub, hrestA, hPolyEqEval, mvPolyAux_74]
    simp only [hk, ↓reduceDIte]
    rw [hMvPolyEqMkQ, uniformPoints_2, algebraMapDet, map_pow, map_mul, map_inv₀, mvPolyAux_1026, mvPolyAux_1026]
    rfl
  simp only [htermA]
  exact sumEq_205 p (k + 1) _ hΔ _ _ dependsOnAux_17 _ i
/-- 逐点定义specCommRingCat。 -/
def specCommRingCat (s : ℕ) : Fin s → WittVector p (MvPolynomial (Fin s × ℕ) K) :=
  fun l => WittVector.mk p fun n => X (l, n)
/-- 用归纳法证明该结论。 -/
theorem letIAux_6 (f : Fin s → MvPolynomial (Fin s) (WittVector p K))
    (hΔ : (valuationLtOne_15 p f).det ≠ 0) (m : ℕ) (k : ℕ) (hk : k < m) (i : Fin s) :
    letI U := MvPolynomial (Fin s × ℕ) K
    letI F := FractionRing (MvPolynomial (Fin s) K)
    letI L := FractionRing U
    letI ι₀ : MvPolynomial (Fin s) K →+* L :=
      (algebraMap U L).comp (rename fun l : Fin s => (l, 0)).toRingHom
    ∃ hι : Function.Injective ι₀,
      eval₂ (IsFractionRing.lift hι) (fun v : Fin s × Fin m =>
          algebraMap U L ((mvPolyWittVector p K (specCommRingCat p s) (f v.1)).coeff (v.2 + 1)))
        (arithAux_85 (F := F) p f m k i) = algebraMap U L (X (i, k + 1)) := by
  classical
  have hAevalEq_4 : Function.Injective (rename fun l : Fin s => ((l, 0) : Fin s × ℕ) :
      MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin s × ℕ) K) :=
    rename_injective _ fun a b h => by simpa using congrArg Prod.fst h
  have hι : Function.Injective ((algebraMap (MvPolynomial (Fin s × ℕ) K)
      (FractionRing (MvPolynomial (Fin s × ℕ) K))).comp
      (rename fun l : Fin s => ((l, 0) : Fin s × ℕ)).toRingHom) :=
    (IsFractionRing.injective _ _).comp hAevalEq_4
  refine ⟨hι, ?_⟩
  set U := MvPolynomial (Fin s × ℕ) K
  set L := FractionRing U
  let periodPairWeierstrassP_2 : Fin s → WittVector p L := fun l => WittVector.map (algebraMap U L) (specCommRingCat p s l)
  have hx0 : ∀ l, (periodPairWeierstrassP_2 l).coeff 0 = algebraMap U L (X (l, 0)) := fun l => by
    simp [periodPairWeierstrassP_2, specCommRingCat, WittVector.map_coeff]
  have htRank : ∀ a : MvPolynomial (Fin s) K, aeval (fun l => (periodPairWeierstrassP_2 l).coeff 0) a =
      algebraMap U L (rename (fun l : Fin s => ((l, 0) : Fin s × ℕ)) a) := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C r => rw [aeval_C, rename_C, IsScalarTower.algebraMap_apply K U L]; rfl
    | add a b ha hb => simp [ha, hb]
    | mul_X a l ha =>
      simp only [map_mul, aeval_X, rename_X]
      rw [ha, hx0]
  have mvPolyAux_1026 : ∀ a : MvPolynomial (Fin s) K,
      IsFractionRing.lift hι (algebraMap _ (FractionRing (MvPolynomial (Fin s) K)) a) =
      aeval (fun l => (periodPairWeierstrassP_2 l).coeff 0) a := by
    intro a
    rw [IsFractionRing.lift_algebraMap, htRank]
    rfl
  have hValueNeZero_15 : aeval (fun l => (periodPairWeierstrassP_2 l).coeff 0) (valuationLtOne_15 p f).det ≠ 0 := by
    rw [← mvPolyAux_1026]
    exact fun h => hΔ ((injective_iff_map_eq_zero
      (algebraMap _ (FractionRing (MvPolynomial (Fin s) K)))).1
      (IsFractionRing.injective _ _) _ ((map_eq_zero _).1 h))
  have hy : (fun v : Fin s × Fin m =>
      algebraMap U L ((mvPolyWittVector p K (specCommRingCat p s) (f v.1)).coeff (v.2 + 1)))
      = fun v => (mvPolyWittVector p K periodPairWeierstrassP_2 (f v.1)).coeff (v.2 + 1) := by
    funext v
    change _ = (mvPolyWittVector p K (fun l => WittVector.map ((IsScalarTower.toAlgHom K U L : U →ₐ[K] L) :
      U →+* L) (specCommRingCat p s l)) (f v.1)).coeff _
    rw [← wittVectorEqSubfield, WittVector.map_coeff]
    rfl
  rw [hy, evalGtCoeff p f _ periodPairWeierstrassP_2 mvPolyAux_1026 hValueNeZero_15 m k hk i]
  change (WittVector.map (algebraMap U L) (specCommRingCat p s i)).coeff (k + 1) = _
  rw [WittVector.map_coeff]
  rfl
end Universal
end Arithmetic.V.SubIffFam.AdjugateFilterNe
end
end
end
