import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesAbcConstants3
import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesFormSteps
import Conjectures.Goldbach.AlreadFieldsGeneral.ArtinHasseExponentials2
import Conjectures.Goldbach.AlreadFieldsGeneral.CharPElimination3
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives7
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations2
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations2Part2
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations3
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations5
import Conjectures.Goldbach.AlreadFieldsGeneral.RelativeForm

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

/- P.M45117 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
open APF APF.Ultralimits
open Arithmetic.E (sm16 LocMes saMvP submAux_21 ZModCond MesEquiv SubmExpCond NeZeroSubmCond_6 SubmDependsOnCond_2 SubmSubgroupEquivCond_5)
open Arithmetic.E.UFRep (eNNRealId)
namespace SubmFamCond
variable {𝒜 : Type}
/-- 按条件分段定义submAux_364。 -/
def submAux_364 [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → sm16) (t : Finset 𝒜) : 𝒜 → sm16 :=
  fun α ω => Z α ω + if α ∈ t then f (fun β => Z β ω) α else 0
/-- 逐点验证submAux_364恒等式。 -/
theorem submEqZ_5 [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → sm16) : submAux_364 f Z ∅ = Z := by
  funext α ω
  simp [submAux_364]
/-- 逐点验证submAux_364恒等式。 -/
theorem submEqAdd_6 [Fintype 𝒜] [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → sm16) :
    submAux_364 f Z Finset.univ = eNNRealId (fun v => v + f v) Z := by
  funext α ω
  simp [submAux_364, eNNRealId]
/-- 化简后证明submAux_364恒等式。 -/
theorem submEq_179 [DecidableEq 𝒜] {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (rEqZero : ∀ v, ∀ α ∉ s, f v α = 0)
    (Z : 𝒜 → sm16) (t : Finset 𝒜) (ω : MSS) {β : 𝒜} (hβ : β ∉ s) : submAux_364 f Z t β ω = Z β ω := by
  simp [submAux_364, rEqZero _ β hβ]
/-- 分情形证明submAux_364恒等式。 -/
theorem submEqUpdate [DecidableEq 𝒜] {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (hfsCore : ∀ α, DependsOn (fun v => f v α) sᶜ) (rEqZero : ∀ v, ∀ α ∉ s, f v α = 0)
    (Z : 𝒜 → sm16) {a : 𝒜} {t : Finset 𝒜} (ha : a ∉ t) :
    submAux_364 f Z (insert a t) = Function.update (submAux_364 f Z t) a
      (fun ω => submAux_364 f Z t a ω + f (fun β => submAux_364 f Z t β ω) a) := by
  funext α ω
  have key : f (fun β => submAux_364 f Z t β ω) a = f (fun β => Z β ω) a :=
    hfsCore a fun β hβ => submEq_179 rEqZero Z t ω hβ
  by_cases h : α = a
  · subst h
    simp only [Function.update_self]
    rw [key]
    simp [submAux_364, ha]
  · simp [submAux_364, h]
/-- 分情形证明DependsOn。 -/
theorem dependsOnGt_2 {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (hfsCore : ∀ α, DependsOn (fun v => f v α) sᶜ) (rEqZero : ∀ v, ∀ α ∉ s, f v α = 0) (a : 𝒜) :
    DependsOn (fun v => f v a) ({a}ᶜ : Set 𝒜) := by
  by_cases ha : a ∈ s
  · refine (hfsCore a).mono fun β hβ => ?_
    rintro rfl
    exact hβ ha
  · intro v w _
    simp only [rEqZero v a ha, rEqZero w a ha]
/-- 用归纳法证明LocMes。 -/
theorem submCard_13 [Fintype 𝒜] [DecidableEq 𝒜] (hAdd : SubmDependsOnCond_2) {Z : 𝒜 → sm16} {z : 𝒜 → ℝ} {x : ℝ}
    (hZImpl : LocMes Z z 0)
    {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (hfsCore : ∀ α, DependsOn (fun v => f v α) sᶜ) (rEqZero : ∀ v, ∀ α ∉ s, f v α = 0)
    (prodMulDistribHprod : ∀ v : 𝒜 → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) →
      ∀ α, |(f v α : ℝ)| ≤ Real.exp (z α - x))
    (t : Finset 𝒜) : LocMes (submAux_364 f Z t) z (t.card * (2 * Real.exp (-x))) := by
  induction t using Finset.induction_on with
  | empty => simpa [submEqZ_5] using hZImpl
  | insert a t ha ih =>
    have h := hAdd (submAux_364 f Z t) z _ ih a (fun v => f v a)
      (dependsOnGt_2 hfsCore rEqZero a) (Real.exp (z a - x)) fun v hvAux => prodMulDistribHprod v hvAux a
    rw [← submEqUpdate hfsCore rEqZero Z ha] at h
    have e : 2 * Real.exp (z a - x) / Real.exp (z a) = 2 * Real.exp (-x) := by
      rw [mul_div_assoc, ← Real.exp_sub]
      congr 2
      ring
    refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
    rw [e, Finset.card_insert_of_notMem ha]
    push_cast
    ring
/-- 改写后证明幂的上界。 -/
theorem powLeExp2 {p : ℕ} (hp : 0 < p) {memOfValuationLeOne : ℝ} (h : Real.log p ≤ memOfValuationLeOne) (n : ℕ) :
    ((p ^ n : ℕ) : ℝ) ≤ Real.exp (n * memOfValuationLeOne) := by
  have h1 : (p : ℝ) ≤ Real.exp memOfValuationLeOne := (Real.log_le_iff_le_exp (by exact_mod_cast hp)).1 h
  rw [Real.exp_nat_mul]
  push_cast
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 n
/-- 借助单调性证明指数的上界。 -/
theorem expLeCard_4 [Fintype 𝒜] {z : 𝒜 → ℝ} {x L : ℝ} (hx : ∀ α, x ≤ z α) {q : ℕ}
    (hq : (q : ℝ) ≤ Real.exp L) :
    ∑ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α)) ≤
      2 * Fintype.card 𝒜 * Real.exp (L - x) := by
  have term : ∀ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α)) ≤
      2 * Real.exp (L - x) := by
    intro α
    split_ifs
    · positivity
    · calc 2 * (q : ℝ) / Real.exp (z α) ≤ 2 * (q : ℝ) / Real.exp x :=
            div_le_div_of_nonneg_left (by positivity) (Real.exp_pos x)
              (Real.exp_le_exp.2 (hx α))
        _ ≤ 2 * Real.exp L / Real.exp x := by gcongr
        _ = 2 * Real.exp (L - x) := by rw [Real.exp_sub]; ring
  calc ∑ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α))
      ≤ ∑ _α : 𝒜, 2 * Real.exp (L - x) := Finset.sum_le_sum fun α _ => term α
    _ = 2 * Fintype.card 𝒜 * Real.exp (L - x) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
end SubmFamCond
open SubmFamCond in
/-- 整理多项式得该结论。 -/
theorem arithPos_3 : HeightTransferCond_14 := by
  obtain ⟨-, -, -, -, -, -, hAdd, -, -, -, -, -, -, -, hclosedAux_4, hHasDerivAtEqDifferentiableAt_2, -, -, -, -, -, -, -, -, -, -, -,
    -, -, arithAux_375⟩ := Arithmetic.E.arithElimInr
  intro 𝒜 _ _ Z z x hZImpl
  refine ⟨fun {A} {n} S hx => ?_, fun s f hfsCore rEqZero prodMulDistribHprod => ?_⟩
  · intro P hP
    have hp : 0 < (P.1 : ℕ) := P.1.2.pos
    have hR := hclosedAux_4 Z z 0 hZImpl (fun _ => (P.1 : ℕ) ^ n) fun _ => Nat.one_le_pow _ _ hp
    have hR' : MesEquiv Z (fun _ => (P.1 : ℕ) ^ n) (2 * Fintype.card 𝒜 * Real.exp (n * S.memOfValuationLeOne - x)) := by
      unfold MesEquiv at hR ⊢
      refine hR.trans ?_
      rw [zero_add]
      exact expLeCard_4 hx (powLeExp2 hp (S.hP P hP).2 n)
    exact hHasDerivAtEqDifferentiableAt_2 _ Z _ hZImpl.1 hR'
  · obtain ⟨g, hg⟩ := arithAux_375 Z _ z 0 _ hZImpl (submCard_13 hAdd hZImpl hfsCore rEqZero prodMulDistribHprod Finset.univ)
    refine ⟨g, ?_⟩
    rw [submEqAdd_6] at hg
    unfold saMvP at hg ⊢
    refine hg.trans (le_of_eq ?_)
    rw [Finset.card_univ]
    ring
end Arithmetic.AllDegreesForm.BigOperatorsLam
end
end
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
open APF APF.Ultralimits
open Arithmetic.E (castGtNeSec)
open Arithmetic.E.UFRep (eNNRealId)
namespace SubmElimCond
/-- 由线性关系推出指数的上界。 -/
private theorem expBound_125 {a b x : ℝ} (h : a + x ≤ b) :
    Real.exp a / Real.exp b ≤ Real.exp (-x) := by
  rw [← Real.exp_sub]
  exact Real.exp_le_exp.2 (by linarith)
/-- 用外延性验证指数为零。 -/
private theorem measureEqZero_4 (z₁ : ℝ) :
    (mes4 z₁).real {v : ℤ | Real.exp z₁ < |(v : ℝ)|} = 0 := by
  rw [mes4, unifEqNcard (Set.finite_Icc _ _)]
  have e :
      Set.Icc (-⌊Real.exp z₁⌋) ⌊Real.exp z₁⌋ ∩ {v : ℤ | Real.exp z₁ < |(v : ℝ)|} = ∅ := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and, not_lt]
    rintro ⟨h1, h2⟩
    have h3 : |v| ≤ ⌊Real.exp z₁⌋ := abs_le.2 ⟨h1, h2⟩
    have h4 : ((|v| : ℤ) : ℝ) ≤ (⌊Real.exp z₁⌋ : ℝ) := by exact_mod_cast h3
    rw [Int.cast_abs] at h4
    exact h4.trans (Int.floor_le _)
  rw [e, Set.ncard_empty, Nat.cast_zero, zero_div]
/-- 由线性关系推出乘积的上界。 -/
private theorem mulLeAdd_28 (v : ℤ) {u : ℕ} (hu : 0 < u) :
    (u : ℝ) * |((v / (u : ℤ) : ℤ) : ℝ)| ≤ |(v : ℝ)| + u := by
  have hu' : (0 : ℤ) < u := by exact_mod_cast hu
  have e := Int.mul_ediv_add_emod v u
  have tendstoGtAtTop := Int.emod_nonneg v hu'.ne'
  have r1 := Int.emod_lt_of_pos v hu'
  have e' : (u : ℝ) * ((v / (u : ℤ) : ℤ) : ℝ) = v - ((v % (u : ℤ) : ℤ) : ℝ) := by
    have : ((u : ℤ) * (v / (u : ℤ)) : ℤ) = v - v % (u : ℤ) := by omega
    exact_mod_cast this
  have submSubsetSpan : (0 : ℝ) ≤ ((v % (u : ℤ) : ℤ) : ℝ) := by exact_mod_cast tendstoGtAtTop
  have hOfRealEqDet : ((v % (u : ℤ) : ℤ) : ℝ) < u := by exact_mod_cast r1
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u), ← abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u), e']
  calc |(v : ℝ) - ((v % (u : ℤ) : ℤ) : ℝ)| ≤ |(v : ℝ)| + |((v % (u : ℤ) : ℤ) : ℝ)| := abs_sub _ _
    _ ≤ |(v : ℝ)| + u := by rw [abs_of_nonneg submSubsetSpan]; linarith
/-- 逐点验证对数的上界。 -/
theorem measureLeExp_11 (z z₁ x : ℝ) {u : ℕ} (hu : 0 < u) (hx : 0 ≤ x) (h₁ : Real.log u + x ≤ z₁)
    (h₂ : z₁ + x ≤ z) :
    fderivEqAdd (((mes4 z₁).prod (mes4 (z - Real.log u))).map fun c => c.1 + (u : ℤ) * c.2) (mes4 z) ≤
      8 * Real.exp (-x) := by
  set p := mes4 (z - Real.log u)
  set q := mes4 z₁ with hq
  have hu1 : 1 ≤ u := hu
  have hSpecEqFromSpec : (0 : ℝ) < u := by exact_mod_cast hu
  have hres := isProbMeasMeas (u := u) (by exact_mod_cast hu1)
  set sh : ℤ × ℤ → ℤ × ℤ := fun c => (c.1 + c.2 / (u : ℤ), c.2) with hsh
  set fractionMap : ℤ × ℤ → ℤ × ℤ := fun c => (c.1, c.2 % (u : ℤ)) with hrd
  set cbA : ℤ × ℤ → ℤ := fun c => (u : ℤ) * c.1 + c.2 with hcb
  have hcomp : ((fun c : ℤ × ℤ => c.1 + (u : ℤ) * c.2) ∘ Prod.swap) = cbA ∘ fractionMap ∘ sh := by
    funext c
    simp only [Function.comp, Prod.fst_swap, Prod.snd_swap, hcb, hrd, hsh]
    have := Int.mul_ediv_add_emod c.2 u
    linear_combination (-1 : ℤ) * this
  have hswap :
      (q.prod p).map (fun c => c.1 + (u : ℤ) * c.2) = ((p.prod q).map (fractionMap ∘ sh)).map cbA := by
    rw [← Measure.prod_swap, Measure.map_map Measurable.of_discrete measurable_swap, hcomp,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have hu_le : (u : ℝ) ≤ Real.exp z₁ := by
    rw [← Real.exp_log hSpecEqFromSpec]
    exact Real.exp_le_exp.2 (by linarith)
  have hE1 : Real.exp z₁ / Real.exp z ≤ Real.exp (-x) := expBound_125 h₂
  have hE2Core : (u : ℝ) / Real.exp z₁ ≤ Real.exp (-x) := by
    rw [← Real.exp_log hSpecEqFromSpec]
    exact expBound_125 h₁
  have hMap_3 : (u : ℝ) / Real.exp z ≤ Real.exp (-x) :=
    (div_le_div_of_nonneg_right hu_le (Real.exp_pos z).le).trans hE1
  have hexpAux : Real.exp (z - Real.log u) = Real.exp z / u := by
    rw [Real.exp_sub, Real.exp_log hSpecEqFromSpec]
  have hA : fderivEqAdd ((p.prod q).map sh) (p.prod q) ≤ 4 * Real.exp (-x) := by
    have h := prodLeReal p p q (fun v y => y + v / (u : ℤ)) {v : ℤ | Real.exp z₁ < |(v : ℝ)|}
      (ε := 4 * Real.exp (-x)) (by positivity) fun v hvAux => ?_
    · rw [hq, measureEqZero_4, add_zero] at h
      exact h
    · simp only [Set.mem_ofPred_eq, not_lt] at hvAux
      refine (mesLeExp2 _ _).trans ?_
      rw [hexpAux, div_div_eq_mul_div, mul_assoc, mul_comm (|_|) (u : ℝ)]
      have hm := mulLeAdd_28 v hu
      calc 2 * ((u : ℝ) * |((v / (u : ℤ) : ℤ) : ℝ)|) / Real.exp z ≤
            2 * (Real.exp z₁ + Real.exp z₁) / Real.exp z := by
            gcongr
            linarith
        _ = 4 * (Real.exp z₁ / Real.exp z) := by ring
        _ ≤ 4 * Real.exp (-x) := by gcongr
  have hProdEq_9 : (p.prod q).map fractionMap = p.prod (q.map fun y => y % (u : ℤ)) := by
    have e := Measure.map_prod_map p q measurable_id
      (Measurable.of_discrete (f := fun y : ℤ => y % (u : ℤ)))
    rw [Measure.map_id] at e
    rw [e]
    rfl
  have hB :
      fderivEqAdd ((p.prod q).map (fractionMap ∘ sh)) (p.prod (q.map fun y => y % (u : ℤ))) ≤ 4 * Real.exp (-x) := by
    rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete, ← hProdEq_9]
    exact (ciSupLeApplyLe _ _ fractionMap).trans hA
  have := isProbabilityMeasureMeasure_2 z hu1
  have hC : fderivEqAdd (p.prod (q.map fun y => y % (u : ℤ))) (mesAux10 z u) ≤ 2 * Real.exp (-x) := by
    refine (prodLeAdd _ _ _ _).trans ?_
    rw [valEqZero39, zero_add]
    refine (mesLeExp z₁ hu1).trans ?_
    rw [mul_div_assoc]
    gcongr
  have hD : fderivEqAdd ((mesAux10 z u).map cbA) (mes4 z) ≤ 2 * Real.exp (-x) := by
    refine (measureLeExp_3 z hu1).trans ?_
    rw [mul_div_assoc]
    gcongr
  rw [hswap]
  have hBC := (ciSupLeApplyLe _ _ cbA).trans ((addBd17 _ _ _).trans (add_le_add hB hC))
  have := addBd17 (((p.prod q).map (fractionMap ∘ sh)).map cbA) ((mesAux10 z u).map cbA) (mes4 z)
  linarith
/-- 逐点验证对数恒等式。 -/
theorem measureEq_39 {𝒜 : Type} [Fintype 𝒜] (z z₁ : 𝒜 → ℝ) (u : ℕ) :
    (Measure.pi fun i => mes4 (Sum.elim z₁ (fun α => z α - Real.log u) i)).map
        (fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) =
      Measure.pi fun α => ((mes4 (z₁ α)).prod (mes4 (z α - Real.log u))).map
        fun c => c.1 + (u : ℤ) * c.2 := by
  have e1 : (Measure.pi fun i => mes4 (Sum.elim z₁ (fun α => z α - Real.log u) i)) =
      ((Measure.pi fun α => mes4 (z₁ α)).prod
        (Measure.pi fun α => mes4 (z α - Real.log u))).map fun c => Sum.elim c.1 c.2 := by
    rw [ArHeights6.mesId15]
    congr 1
    funext i
    cases i <;> rfl
  have e2 := (measurePreserving_arrowProdEquivProdArrow ℤ ℤ 𝒜 (fun α => mes4 (z₁ α))
    (fun α => mes4 (z α - Real.log u))).map_eq
  have e3A := Measure.pi_map_pi (μ := fun α => (mes4 (z₁ α)).prod (mes4 (z α - Real.log u)))
    (f := fun _ (c : ℤ × ℤ) => c.1 + (u : ℤ) * c.2) fun _ => Measurable.of_discrete.aemeasurable
  rw [e1, ← e2, Measure.map_map Measurable.of_discrete (MeasurableEquiv.measurable _),
    Measure.map_map Measurable.of_discrete
      (Measurable.of_discrete.comp (MeasurableEquiv.measurable _)), ← e3A]
  rfl
end SubmElimCond
open SubmElimCond in
/-- 由多项式不等式推出该结论。 -/
theorem isProbabilityMeasureUnfold : HeightTransferCond_15 := by
  intro 𝒜 _ _ Z z z₁ u x hu hx hc hz
  have : IsProbabilityMeasure (castGtNeSec Z) := by
    unfold castGtNeSec
    infer_instance
  refine ⟨fun α => ((hc.1 (.inl α)).evalEqZero (hc.1 (.inr α))).comp fun c => c.1 + (u : ℤ) * c.2, ?_⟩
  have hPowEqMatrix : castGtNeSec (eNNRealId (fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) Z) =
      (castGtNeSec Z).map fun v α => v (.inl α) + (u : ℤ) * v (.inr α) := by
    unfold castGtNeSec
    rw [Measure.map_map Measurable.of_discrete (msGt2 hc.1)]
    rfl
  have h0 := (ciSupLeApplyLe _ _ fun (v : 𝒜 ⊕ 𝒜 → ℤ) α => v (.inl α) + (u : ℤ) * v (.inr α)).trans hc.2
  have h1 := (mesLeSum _ (fun α => mes4 (z α))).trans
    (Finset.sum_le_sum fun α _ => measureLeExp_11 (z α) (z₁ α) x hu hx (hz α).1 (hz α).2)
  rw [← measureEq_39] at h1
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  rw [hPowEqMatrix]
  have h2 := addBd17 ((castGtNeSec Z).map fun v α => v (.inl α) + (u : ℤ) * v (.inr α))
    ((Measure.pi fun i => mes4 (Sum.elim z₁ (fun α => z α - Real.log u) i)).map
      fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) (Measure.pi fun α => mes4 (z α))
  have h3 : (0 : ℝ) ≤ Fintype.card 𝒜 * Real.exp (-x) := by positivity
  nlinarith
end Arithmetic.AllDegreesForm.BigOperatorsLam
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 ZModCond)
namespace SubmCardCond_7
variable {A : SmMask} {n : ℕ} (S : SubRead A n)
/-- 由S.bGt.nonneg推出S.lamBinEnt非负。 -/
theorem valNonneg22 : 0 ≤ S.lamBinEnt := by
  have := S.bGt.nonneg
  unfold SubRead.lamBinEnt
  positivity
/-- 改写后证明S.MatrixCondZModCond。 -/
theorem contSmul {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {P : A.prodMes}
    (hP : P ∈ S.W) (Z : 𝒜 → sm16) {w : σ → 𝒜 → A.psIdl} (hw : MatrixCond_2 P w) (p : ℝ) :
    S.MatrixCondZModCond P Z w 0 0 0 p := by
  refine ⟨hw, fun E hE => ?_⟩
  have hptAux : S.mvPEqEval w 0 P E = 0 := by
    have h := (S.cont P hP).matNeZero.smul E (Matrix.of fun α l => P.2 (w α l)) 0 0 hE.1 hw
    rw [zero_smul, zero_smul'] at h
    exact h
  have hred : A.reduceFil P 0 = 0 := by
    have h := A.resE P 0 0
    rwa [zero_smul', zero_smul'] at h
  rw [hptAux, hred, dist_self]
end SubmCardCond_7
open SubmCardCond_7 in
/-- 用归纳法证明HeightTransferCond_9。 -/
theorem hgoodHterm : HeightTransferCond_9 := by
  intro parAux_21 hTr _ lamAux_85 A n S 𝒜 σ _ _ _ _ ι _ Z w a y R D e p m hy hR hD hgood
  classical
  have hK := parAux_21 S
  have htermA : ∀ i, 0 ≤ D i + S.lamBinEnt := fun i =>
    (add_nonneg) ((A.valNonneg4 (hy i).1).trans (hy i).2.2) (valNonneg22 S)
  have hsub : ∀ s : Finset ι, ∑ i ∈ s, (D i + S.lamBinEnt) ≤ S.TrdegOverCondition := fun s =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ => htermA i).trans hD
  have key : ∀ s : Finset ι, ∃ x, A.FamInter (s.card * R) (∑ i ∈ s, (D i + S.lamBinEnt)) x ∧
      S.EvalGtNcard (m + s.card * S.lamBinEntropy_2) fun P => (MatrixCond_2 P w ∧ ∀ i, S.MatrixCondZModCond P Z w (a i) (y i) (e i) p) ∧
        S.MatrixCondZModCond P Z w (∑ i ∈ s, a i) x (∑ i ∈ s, (e i + S.algIndepEqZero)) p := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, ⟨SmMask.IsFinGenerated.aevalIff, by simpa using BinFm.IntStep.aevalIff, by simp [A.depEqOne]⟩, ?_⟩
      refine hK.mono hgood (by simp) fun P hP hq => ⟨hq, ?_⟩
      simpa using contSmul S hP Z hq.1 p
    | @insert j s hj ih =>
      obtain ⟨x, ⟨fx, lx, derivationRatFunc_2⟩, hx⟩ := ih
      have hcard : s.card * R ≤ S.ratFuncSubmodule :=
        (Nat.mul_le_mul_right R (Finset.card_le_univ s)).trans hR
      have hMonoEq_32 : S.SmH x := ⟨fx, lx.mono hcard, derivationRatFunc_2.trans (hsub s)⟩
      have honeA : R ≤ S.ratFuncSubmodule :=
        (Nat.le_mul_of_pos_left R (Fintype.card_pos_iff.2 ⟨j⟩)).trans hR
      have hMonoEq_27 : S.SmH (y j) := ⟨(hy j).1, (hy j).2.1.mono honeA,
        (hy j).2.2.trans ((le_add_of_nonneg_right (valNonneg22 S)).trans
          ((Finset.single_le_sum (fun i _ => htermA i) (Finset.mem_univ j)).trans (hsub _)))⟩
      obtain ⟨hZeroSmul, -, htrAux⟩ := hTr S x (y j) hMonoEq_32 hMonoEq_27
      refine ⟨(APF.RMA.box (x) (y j)), ⟨fx.box (hy j).1, ?_, ?_⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem hj, Nat.succ_mul]
        exact lx.box (hy j).2.1
      · rw [Finset.sum_insert hj]
        linarith [(hy j).2.2]
      · refine hK.mono (hK.and hx htrAux) ?_ fun P hP hq => ⟨hq.1.1, ?_⟩
        · rw [Finset.card_insert_of_notMem hj]
          push_cast
          linarith
        have h := (lamAux_85 S P Z w _ x _ p hP hq.1.2).box (a j) (y j) (e j) S.algIndepEqZero (hq.1.1.2 j) hq.2.2.1
        rw [Finset.sum_insert hj, Finset.sum_insert hj, add_comm (a j)]
        convert h using 1
        ring
  obtain ⟨x, hx, hrep⟩ := key Finset.univ
  rw [Finset.card_univ] at hx hrep
  exact ⟨x, hx, hK.mono hrep le_rfl fun _ _ hq => hq.2⟩
end Arithmetic.AllDegreesForm.BigOperatorsLam
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
open APF APF.Ultralimits RMA NumberField modularCard
/-- 由线性关系推出差的上界。 -/
private theorem subLeAdd_11 (hF : NumberFieldExpCond_2) {F : Type} [Field F] [NumberField F]
    (s : 𝓞 F) {N : ℤ} {H : ℕ} (hN : |N| ≤ H) : localHeight (s - (N : 𝓞 F)) ≤ localHeight s + H + 1 := by
  obtain ⟨-, -, -, -, hneg, -, hint, -⟩ := hF (N : 𝓞 F) s
  obtain ⟨-, -, -, haddAux, -⟩ := hF s (-(N : 𝓞 F))
  have real33 : |(N : ℝ)| ≤ (H : ℝ) := by exact_mod_cast hN
  have hexpAux : (H : ℝ) ≤ Real.exp H := by linarith [Real.add_one_le_exp (H : ℝ)]
  have hN' := hint N H (Nat.cast_nonneg H) (real33.trans hexpAux)
  rw [sub_eq_add_neg]
  linarith
/-- 由整数约束推出两项恒等式。 -/
private theorem aEqB_48 {p H : ℕ} {a b : ℤ} (hp : 2 * H < p) (ha : |a| ≤ H)
    (hb : |b| ≤ H) (e : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have hd : (p : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  obtain ⟨b1A, b2A⟩ := abs_le.1 hb
  have hlt : |b - a| < (p : ℤ) := abs_lt.2 ⟨by omega, by omega⟩
  exact (Int.eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd hd hlt)).symm
/-- 整理多项式得该结论。 -/
theorem bGtRed : HeightTransferCond_12 := by
  intro hM hF A n S k R H N z C s X T hs hH hX hT
  have L := hM S
  obtain ⟨f, g, hfg, hg, hred⟩ := S.bGt.evalEqMap.red C
  have hValueEqZero_15 : (0 : ℝ) ≤ 2 * (k * R) := by positivity
  have hg' : PrimePadicValNatCond g (2 * (k * R) * X) :=
    ⟨hg.1, fun t => (hg.2 t).trans (mul_le_mul_of_nonneg_left hX hValueEqZero_15)⟩
  have m1 := L.hMulGt hfg hg' S.hValuePos_2
  have diffExp : ∀ v, normFinrank (s - (N v : A.psIdl)) ≤ T := fun v =>
    (hF (s - (N v : A.psIdl)) 0).2.1.trans ((subLeAdd_11 hF s (C.le v)).trans hT)
  have prodEqMul := L.all Finset.univ (2 * T) (fun v P => IsUnit (P.2 (s - (N v : A.psIdl))))
    fun v _ => L.unit _ T (sub_ne_zero.2 (hs v)) (diffExp v)
  have maxLeMaxRightMap : S.EvalGtNcard 0 fun P : A.prodMes => Function.Injective fun v => (N v : ZMod P.1) :=
    L.of_forall fun P hP v w e =>
      C.inj (aEqB_48 (hH.trans_le (S.hP P hP).1) (C.le v) (C.le w) e)
  refine L.mono (L.and (L.and maxLeMaxRightMap prodEqMul) m1) ?_ ?_
  · simp only [Finset.card_univ, Fintype.card_fin]
    exact le_of_eq (by ring)
  · rintro P hP ⟨⟨hinj, hunit⟩, hfP⟩
    have hu : ∀ v, IsUnit (P.2 s - (N v : WittField P.1)) := fun v => by
      simpa only [map_sub, map_intCast] using hunit v (Finset.mem_univ v)
    refine ⟨hinj, hu, Real.le_sqrt_of_sq_le ?_⟩
    calc _ ≤ 4 * (k * R) * f P := hred P s (hH.trans_le (S.hP P hP).1) hu
      _ ≤ 4 * (k * R) * S.η := mul_le_mul_of_nonneg_left hfP (by positivity)
end Arithmetic.AllDegreesForm.BigOperatorsLam
end
end
end

/- P.M59432 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF
/-- 整理多项式得幂恒等式。 -/
private theorem powEq_50 {J : ℝ} (hJA : 0 ≤ J) (k : ℕ) :
    (J ^ (1 / 20 : ℝ)) ^ k = J ^ ((k : ℝ) / 20) := by
  rw [← Real.rpow_mul_natCast hJA]
  congr 1
  ring
/-- 由多项式不等式推出幂的上界。 -/
private theorem powLeExp_18 {u : ℕ} (hu : 5 ≤ u) :
    ((2 ^ (u + 2) : ℕ) : ℝ) ≤ Real.exp u := by
  have hl := Real.log_two_lt_d9
  have hAlgNeZero : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu' : (5 : ℝ) ≤ u := by exact_mod_cast hu
  have hle : ((u + 2 : ℕ) : ℝ) * Real.log 2 ≤ u := by
    push_cast
    nlinarith
  calc ((2 ^ (u + 2) : ℕ) : ℝ) = Real.exp (Real.log 2) ^ (u + 2) := by
        rw [Real.exp_log (by norm_num)]; push_cast; ring
    _ = Real.exp (((u + 2 : ℕ) : ℝ) * Real.log 2) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp u := Real.exp_le_exp.2 hle
/-- 由线性关系推出乘积的上界。 -/
private theorem binEntropyLePow_4 {u N x t q : ℝ} (hu : 100 ≤ u) (hN : 1 ≤ N)
    (hNu : N ≤ Real.exp u) (hx : 1 ≤ x) (hxu : x ≤ u) (hut : u ^ 20 ≤ t) (h2u : 2 * u ≤ t)
    (hxt : 2 + 11 * x * t ≤ t ^ 2)
    (hq0Aux : 0 ≤ q) (hq : q ≤ 300 * Real.exp (-10 * t)) :
    √(Real.binEntropy q + q * (x * (11 * t))) ≤ 1 / (40 * u ^ 6 * N * x) := by
  have ht0Aux : 0 ≤ t := le_trans (by positivity) hut
  have hu0 : 0 < u := by linarith
  have he : Real.exp (-10 * t) ≤ 1 / 1000 := by
    rw [show -10 * t = -(10 * t) by ring, Real.exp_neg, one_div]
    have h1 := Real.add_one_le_exp (10 * t)
    have hu2 : (100 : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by norm_num) hu 2
    have : u ^ 2 ≤ u ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact inv_anti₀ (by norm_num) (by linarith)
  have hq1Aux : q ≤ 1 := by linarith
  have hs0 := Real.sqrt_nonneg q
  have hss := Real.mul_self_sqrt hq0Aux
  have hs1 : √q ≤ 1 := Real.sqrt_le_one.mpr hq1Aux
  have hqs : q ≤ √q :=
    calc q = √q * √q := hss.symm
      _ ≤ √q * 1 := mul_le_mul_of_nonneg_left hs1 hs0
      _ = √q := mul_one _
  have subNeZero : Real.exp (-5 * t) ^ 2 = Real.exp (-10 * t) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have hsq : √q ≤ 18 * Real.exp (-5 * t) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, subNeZero]; linarith [Real.exp_pos (-10 * t)]⟩
  have hY : Real.binEntropy q + q * (x * (11 * t)) ≤ 18 * t ^ 2 * Real.exp (-5 * t) :=
    calc Real.binEntropy q + q * (x * (11 * t)) ≤ 2 * √q + √q * (x * (11 * t)) :=
          (add_le_add) (APF.ResGeo.AbsLeEqCard.binLeMul hq0Aux hq1Aux)
            (mul_le_mul_of_nonneg_right hqs (by positivity))
      _ = √q * (2 + 11 * x * t) := by ring
      _ ≤ (18 * Real.exp (-5 * t)) * t ^ 2 := mul_le_mul hsq hxt (by positivity) (by positivity)
      _ = 18 * t ^ 2 * Real.exp (-5 * t) := by ring
  have hc : 40 * u ^ 6 * N * x ≤ 40 * u ^ 7 * Real.exp u :=
    calc 40 * u ^ 6 * N * x ≤ 40 * u ^ 6 * Real.exp u * u := by gcongr
      _ = 40 * u ^ 7 * Real.exp u := by ring
  have hu3 : (28800 : ℝ) ≤ u ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hu 3
    norm_num at this
    linarith
  have hWithZeroEq_2 : Real.exp u ^ 2 ≤ Real.exp t := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hte : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hT : 18 * t ^ 2 * (40 * u ^ 6 * N * x) ^ 2 ≤ Real.exp (5 * t) :=
    calc 18 * t ^ 2 * (40 * u ^ 6 * N * x) ^ 2 ≤ 18 * t ^ 2 * (40 * u ^ 7 * Real.exp u) ^ 2 := by
          gcongr
      _ = (28800 * u ^ 14) * t ^ 2 * Real.exp u ^ 2 := by ring
      _ ≤ (u ^ 3 * u ^ 14) * t ^ 2 * Real.exp t := by gcongr
      _ = u ^ 17 * t ^ 2 * Real.exp t := by ring
      _ ≤ t * t ^ 2 * Real.exp t := by
          gcongr
          exact (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hut
      _ = t ^ 3 * Real.exp t := by ring
      _ ≤ Real.exp t ^ 3 * Real.exp t := by gcongr
      _ ≤ Real.exp (5 * t) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hcpos : 0 < 40 * u ^ 6 * N * x := by positivity
  refine Real.sqrt_le_iff.2 ⟨by positivity, hY.trans ?_⟩
  rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
  calc 18 * t ^ 2 * Real.exp (-5 * t) * (40 * u ^ 6 * N * x) ^ 2
      = 18 * t ^ 2 * (40 * u ^ 6 * N * x) ^ 2 * Real.exp (-5 * t) := by ring
    _ ≤ Real.exp (5 * t) * Real.exp (-5 * t) := by gcongr
    _ = 1 := by rw [← Real.exp_add]; norm_num
/-- 由多项式不等式推出所需的Finset存在。 -/
private theorem logLtCard {d J t : ℝ} {U : ℕ} (hd : d ≤ Real.exp t) (hJ1 : 1 ≤ J)
    (hJA : J ≤ Real.exp t) (hU : (2 * U ^ 13 : ℝ) < Real.exp t) (ht : 100 ≤ t) :
    ∃ 𝒬 : Finset Nat.Primes, (∀ q ∈ 𝒬, 2 * U ^ 13 < (q : ℕ) ∧ Real.log (q : ℕ) ≤ t ^ 2) ∧
      d * J ^ 6 < 𝒬.card := by
  set e := Real.exp t with he
  have he1 : 1 ≤ e := Real.one_le_exp (by linarith)
  have he0 : 0 ≤ e := by linarith
  have hte : 1 + t ≤ e := by linarith [Real.add_one_le_exp t]
  have hPowEqBy_164 : (361 : ℝ) ^ 2 ≤ e := by
    have : (361 : ℝ) ^ 2 ≤ t ^ 6 / 720 := by
      have := pow_le_pow_left₀ (by norm_num) ht 6
      linarith
    have h6Aux := Real.pow_div_factorial_le_exp (x := t) (by linarith) 6
    norm_num [Nat.factorial] at h6Aux
    linarith
  refine ⟨Arithmetic.E.primeIntervalSet e, fun q hq => ?_, ?_⟩
  · obtain ⟨-, hq1Aux, hq2Aux⟩ := Arithmetic.E.PairUpper.powBoundAux_135 he0 hq
    have hMulLeMulOfNonnegLeftEq_6 : e ≤ e ^ 10 := le_self_pow₀ he1 (by norm_num)
    refine ⟨by exact_mod_cast hU.trans_le (hMulLeMulOfNonnegLeftEq_6.trans hq1Aux), ?_⟩
    have hq0Aux : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
    rw [Real.log_le_iff_le_exp hq0Aux]
    calc ((q : ℕ) : ℝ) ≤ 2 * e ^ 10 := hq2Aux
      _ ≤ Real.exp 1 * Real.exp (10 * t) := by
          gcongr
          · linarith [Real.add_one_le_exp 1]
          · rw [he, ← Real.exp_nat_mul]; norm_num
      _ = Real.exp (1 + 10 * t) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (t ^ 2) := Real.exp_le_exp.2 (by nlinarith)
  · rw [Arithmetic.E.PairUpper.cardEq_44]
    have hc := Arithmetic.E.PairUpper.WinWt.leTransOneLePow e hPowEqBy_164
    have hE1Bound : 1 < e := by linarith
    calc d * J ^ 6 ≤ e * e ^ 6 := by
          gcongr
      _ = e ^ 7 := by ring
      _ < e ^ 9 := pow_lt_pow_right₀ hE1Bound (by norm_num)
      _ ≤ _ := hc
/-- 清分母后证明CardCondCond_10。 -/
theorem hcardPar : CardCondCond_10 := by
  intro hB A n S₀ S b C Q V U p j₀ J t G Ω hP
  obtain ⟨hlam, hLamEqFieldSimp, -, ⟨hLogNonneg_6, -, -⟩, -, hHcard, hByEq_2, htrAux, hcard, hHcard_3, hHcard_6, hnt⟩ := hB hP
  obtain ⟨⟨hQ, hn, hNLeQ, hParEq, hUt⟩, -, -, ⟨hcongAux_3, hdegAux⟩, ⟨-, -, -, htLeRk⟩, -⟩ := hP.par
  have hLog9 := hP.facBd.logBd7
  obtain ⟨polynomialEqMvPolynomial, hAbove, filterGtElim, hAbove_3, hCardEquiv, -, hAbove_2, eη⟩ := hP.above.eq
  have hN := hP.num
  have hByEq_5 : (20 : ℝ) ≤ J := hP.facBd.powBd9
  have hJ0Aux : 0 ≤ J := by linarith
  set w : ℝ := J ^ (1 / 20 : ℝ)
  have hpowA := powEq_50 hJ0Aux
  have subNeZero_2 : w ^ 20 = J := by rw [hpowA]; norm_num
  have e2 : J ^ (1 / 10 : ℝ) = w ^ 2 := by rw [hpowA]; norm_num
  have e4 : J ^ (1 / 5 : ℝ) = w ^ 4 := by rw [hpowA]; norm_num
  have e5 : J ^ (1 / 4 : ℝ) = w ^ 5 := by rw [hpowA]; norm_num
  have hPowEq_90 : J ^ (11 / 2 : ℝ) = w ^ 110 := by rw [hpowA]; norm_num
  have hw1 : 1 ≤ w := Real.one_le_rpow (by linarith) (by norm_num)
  have hVU : V ≤ U := (Nat.le_mul_of_pos_left V (by positivity)).trans hLogNonneg_6
  have hSigma : 100 ≤ U :=
    calc 100 ≤ Q := hQ
      _ ≤ Q ^ 100 := Nat.le_self_pow (by norm_num) Q
      _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ U := hLogNonneg_6
  have hu : (100 : ℝ) ≤ U := by exact_mod_cast hSigma
  have hu1 : (1 : ℝ) ≤ U := by linarith
  have hu0 : (0 : ℝ) < U := by linarith
  have hvAux : (V : ℝ) ≤ U := by exact_mod_cast hVU
  have hPowEqOneLePow_6 : (8 : ℝ) ≤ V := by exact_mod_cast hParEq
  have hMulLeU_2 : 10 * n ≤ U :=
    calc 10 * n ≤ Q * Q := Nat.mul_le_mul (by omega) hNLeQ
      _ = Q ^ 2 := (sq Q).symm
      _ ≤ Q ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ U := hLogNonneg_6
  have hnuCore : (n : ℝ) ≤ U := by exact_mod_cast (show n ≤ U by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hNEq_2 : ∀ k ≤ 60, (U : ℝ) ^ k ≤ t := fun k hk => (pow_le_pow_right₀ hu1 hk).trans hUt
  have hut : (U : ℝ) ≤ t := by simpa using hNEq_2 1 (by norm_num)
  have ht1Aux : 1 ≤ t := hu1.trans hut
  have ht0Aux : 0 ≤ t := by linarith
  have hl1Aux : (1 : ℝ) ≤ S.lam := (one_le_pow₀ ht1Aux).trans hlam
  rw [e2] at hLamEqFieldSimp
  rw [e4] at hHcard_3
  rw [e5] at hHcard_6
  have htwAux : t ≤ w := by
    have hPowEqPowBound_2 : t ^ 2 ≤ w ^ 2 :=
      calc t ^ 2 ≤ t ^ 20 * t ^ 29 := by
            rw [← pow_add]; exact pow_le_pow_right₀ ht1Aux (by norm_num)
        _ ≤ S.lam * t ^ 29 := by gcongr
        _ ≤ w ^ 2 := hLamEqFieldSimp
    nlinarith only [hPowEqPowBound_2, ht0Aux, hw1]
  have valuationAux_86 : (S.lam : ℝ) ≤ w ^ 2 :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht1Aux)).trans hLamEqFieldSimp
  have huw : ∀ k ≤ 60, (U : ℝ) ^ k ≤ w := fun k hk => (hNEq_2 k hk).trans htwAux
  have hmul : ∀ (c : ℝ) (k : ℕ), c ≤ 100 → k < 60 → c * (U : ℝ) ^ k ≤ w := fun c k hc hk =>
    calc c * (U : ℝ) ^ k ≤ U * (U : ℝ) ^ k := by gcongr; linarith
      _ = (U : ℝ) ^ (k + 1) := by ring
      _ ≤ w := huw (k + 1) (by omega)
  have hPowEq_315 : ∀ (c : ℝ) (k : ℕ), 0 ≤ c → c ≤ 100 → k < 59 → c * (U : ℝ) ^ k * V ≤ w :=
    fun c k hc0 hc hk =>
    calc c * (U : ℝ) ^ k * V ≤ c * (U : ℝ) ^ k * U := by gcongr
      _ = c * (U : ℝ) ^ (k + 1) := by ring
      _ ≤ w := hmul c (k + 1) hc (by omega)
  have hJV : J ≤ V * J := le_mul_of_one_le_left hJ0Aux (by linarith)
  have hMaxEqLeMaxRight_7 : (2000 : ℝ) ≤ t := by
    have := pow_le_pow_left₀ (by norm_num) hu 2
    linarith [hNEq_2 2 (by norm_num)]
  have hWithZeroEq : (1000 : ℝ) ≤ Real.exp (10 * t) := by linarith [Real.add_one_le_exp (10 * t)]
  have hMulLeMulOfNonnegRightEq_35 := mul_le_mul_of_nonneg_right hnt ht0Aux
  have hte : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hNe : (((2 ^ (U + 2) : ℕ) : ℝ)) ≤ Real.exp U := powLeExp_18 (by omega)
  have hN1 : (1 : ℝ) ≤ ((2 ^ (U + 2) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  refine ⟨⟨hSigma, hn, hMulLeU_2⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩,
    ⟨Real.exp_pos _, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ht1Aux, ?_⟩, ⟨?_, hdegAux, ?_, ?_⟩, ?_⟩
  · change (U : ℝ) ^ 30 ≤ S.lam
    exact (hNEq_2 30 (by norm_num)).trans ((le_self_pow₀ ht1Aux (by norm_num)).trans hlam)
  · change (S.lam : ℝ) ^ 2 / 3 ≤ S.κ
    rw [hCardEquiv, hAbove_3]
    linarith [hN.zilberHeights.1, hN.zilberHeights.2.1]
  · change S.κ ≤ 2 / 5 * (S.lam : ℝ) ^ 2
    rw [hCardEquiv, hAbove_3]
    exact hN.zilberHeights.2.2.2
  · change U ^ 15 * ⌈(U : ℝ) ^ 9 * S.lam⌉₊ ≤ S.ratFuncSubmodule
    have hx : 1 ≤ (U : ℝ) ^ 9 * S.lam := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu1) hl1Aux
    have hc : (⌈(U : ℝ) ^ 9 * S.lam⌉₊ : ℝ) ≤ 2 * ((U : ℝ) ^ 9 * S.lam) := by
      linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ (U : ℝ) ^ 9 * S.lam)]
    have zModCastHom_3 : 2 * (U : ℝ) ^ 24 ≤ t ^ 29 :=
      calc 2 * (U : ℝ) ^ 24 ≤ U * (U : ℝ) ^ 24 := by gcongr; linarith
        _ = (U : ℝ) ^ 25 := by ring
        _ ≤ t := hNEq_2 25 (by norm_num)
        _ ≤ t ^ 29 := le_self_pow₀ ht1Aux (by norm_num)
    have : (U : ℝ) ^ 15 * ⌈(U : ℝ) ^ 9 * S.lam⌉₊ ≤ S.ratFuncSubmodule :=
      calc (U : ℝ) ^ 15 * ⌈(U : ℝ) ^ 9 * S.lam⌉₊ ≤ (U : ℝ) ^ 15 * (2 * ((U : ℝ) ^ 9 * S.lam)) := by
            gcongr
        _ = 2 * (U : ℝ) ^ 24 * S.lam := by ring
        _ ≤ t ^ 29 * S.lam := by gcongr
        _ ≤ w ^ 2 := by linarith
        _ ≤ w ^ 4 := pow_le_pow_right₀ hw1 (by norm_num)
        _ ≤ S.ratFuncSubmodule := hHcard_3
    exact_mod_cast this
  · change (U : ℝ) ^ 16 * (U * (S.lam : ℝ) ^ 2 * (V * J)) ≤ S.TrdegOverCondition
    rw [hAbove_2, hN.TrdegOverCondition, ← subNeZero_2]
    have depAux_132 := hPowEq_315 1 17 (by norm_num) (by norm_num) (by norm_num)
    calc (U : ℝ) ^ 16 * (U * (S.lam : ℝ) ^ 2 * (V * w ^ 20))
        = (1 * U ^ 17 * V) * (S.lam : ℝ) ^ 2 * w ^ 20 := by ring
      _ ≤ w * (w ^ 2) ^ 2 * w ^ 20 := by gcongr
      _ = w ^ 25 := by ring
      _ ≤ w ^ 60 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = (w ^ 20) ^ 3 := by ring
  · change S.algIndepEqZero ≤ 1
    exact htrAux.trans ((div_le_one (by linarith)).2 ht1Aux)
  · change 2 * U ^ 13 < S.pmin
    rw [hAbove]
    have hp := hN.pmin
    rw [← subNeZero_2] at hp
    have : (2 * U ^ 13 : ℝ) < S₀.pmin :=
      calc (2 * U ^ 13 : ℝ) < U * U ^ 13 := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = (U : ℝ) ^ 14 := by ring
        _ ≤ w := huw 14 (by norm_num)
        _ ≤ (w ^ 20) ^ 10 := by rw [← pow_mul]; exact le_self_pow₀ hw1 (by norm_num)
        _ ≤ S₀.pmin := hp
    exact_mod_cast this
  · change (U : ℝ) ^ 60 * (S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 3) ≤ V * J
    rw [polynomialEqMvPolynomial]
    have relIndexAux_2 := hNEq_2 60 le_rfl
    refine le_trans ?_ hJV
    calc (U : ℝ) ^ 60 * (2000 * (S.ratFuncSubmodule : ℝ) ^ 3) = ((U : ℝ) ^ 60 * 2000) * (S.ratFuncSubmodule : ℝ) ^ 3 := by ring
      _ ≤ (t * t) * (w ^ 5) ^ 3 := by gcongr
      _ ≤ (w * w) * (w ^ 5) ^ 3 := by gcongr
      _ = w ^ 17 := by ring
      _ ≤ w ^ 20 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = J := subNeZero_2
  · change (U : ℝ) ^ 15 * S.lamBinEntropy_2 ≤ J ^ (11 / 2 : ℝ)
    rw [hPowEq_90]
    have hl' : S.lamBinEntropy_2 ≤ 24 * (w ^ 20) ^ 5 := by rw [subNeZero_2]; exact hByEq_2
    have zModCastHom_3 := hmul 24 15 (by norm_num) (by norm_num)
    calc (U : ℝ) ^ 15 * S.lamBinEntropy_2 ≤ (U : ℝ) ^ 15 * (24 * (w ^ 20) ^ 5) := by gcongr
      _ = (24 * (U : ℝ) ^ 15) * w ^ 100 := by ring
      _ ≤ w * w ^ 100 := by gcongr
      _ = w ^ 101 := by ring
      _ ≤ w ^ 110 := pow_le_pow_right₀ hw1 (by norm_num)
  · change 40 * S.ratFuncSubmodule * ((U : ℝ) ^ 14 * (U * (S.lam : ℝ) ^ 2 * (V * J))) / S.η ≤ J ^ (11 / 2 : ℝ)
    rw [eη, hN.η, inv_pow, div_inv_eq_mul, hPowEq_90, ← subNeZero_2]
    have hOrderBound := hPowEq_315 40 15 (by norm_num) (by norm_num) (by norm_num)
    calc 40 * S.ratFuncSubmodule * ((U : ℝ) ^ 14 * (U * (S.lam : ℝ) ^ 2 * (V * w ^ 20))) * (w ^ 20) ^ 2
        = (40 * (U : ℝ) ^ 15 * V) * S.ratFuncSubmodule * (S.lam : ℝ) ^ 2 * w ^ 60 := by ring
      _ ≤ w * w ^ 5 * (w ^ 2) ^ 2 * w ^ 60 := by gcongr
      _ = w ^ 70 := by ring
      _ ≤ w ^ 110 := pow_le_pow_right₀ hw1 (by norm_num)
  · change (U : ℝ) ^ 15 * (V * J) ^ 2 ≤ J ^ (11 / 2 : ℝ)
    rw [hPowEq_90, ← subNeZero_2]
    have dep131 := hPowEq_315 1 15 (by norm_num) (by norm_num) (by norm_num)
    have hV2 : (V : ℝ) ^ 2 ≤ (U : ℝ) * V := by rw [sq]; gcongr
    calc (U : ℝ) ^ 15 * (V * w ^ 20) ^ 2 = (U : ℝ) ^ 15 * V ^ 2 * (w ^ 20) ^ 2 := by ring
      _ ≤ (U : ℝ) ^ 15 * (U * V) * (w ^ 20) ^ 2 := by gcongr
      _ = (1 * (U : ℝ) ^ 16 * V) * (w ^ 20) ^ 2 := by ring
      _ ≤ w * (w ^ 20) ^ 2 := by gcongr; exact hPowEq_315 1 16 (by norm_num) (by norm_num) (by norm_num)
      _ = w ^ 41 := by ring
      _ ≤ w ^ 110 := pow_le_pow_right₀ hw1 (by norm_num)
  · change (U : ℝ) ^ 2 * J ^ (11 / 2 : ℝ) < S.card
    rw [hPowEq_90]
    have hc' : (w ^ 20) ^ 8 ≤ S.card := by rw [subNeZero_2]; exact hcard
    calc (U : ℝ) ^ 2 * w ^ 110 < (U : ℝ) ^ 3 * w ^ 110 :=
          mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by linarith) (by norm_num)) (by positivity)
      _ ≤ w * w ^ 110 := by gcongr; exact huw 3 (by norm_num)
      _ = w ^ 111 := by ring
      _ ≤ w ^ 160 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = (w ^ 20) ^ 8 := by ring
      _ ≤ S.card := hc'
  · change Real.exp (-10 * t) ≤ 1 / 1000
    rw [show -10 * t = -(10 * t) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) hWithZeroEq
  · change (U : ℝ) ^ 20 * ((2 ^ (U + 2) : ℕ) : ℝ) * Real.exp (n * S.memOfValuationLeOne - t ^ 2) ≤
      Real.exp (-10 * t)
    rw [filterGtElim, hN.memOfValuationLeOne]
    have hInjectiveEqBy : n * (11 * t) - t ^ 2 ≤ -20 * t := by linarith
    have hA : (U : ℝ) ^ 20 * ((2 ^ (U + 2) : ℕ) : ℝ) ≤ Real.exp (10 * t) :=
      calc (U : ℝ) ^ 20 * ((2 ^ (U + 2) : ℕ) : ℝ) ≤ t * Real.exp U := by
            gcongr; exact hNEq_2 20 (by norm_num)
        _ ≤ Real.exp t * Real.exp t := by
            gcongr
        _ = Real.exp (2 * t) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (10 * t) := Real.exp_le_exp.2 (by linarith)
    calc (U : ℝ) ^ 20 * ((2 ^ (U + 2) : ℕ) : ℝ) * Real.exp (n * (11 * t) - t ^ 2)
        ≤ Real.exp (10 * t) * Real.exp (-20 * t) := by gcongr
      _ = Real.exp (-10 * t) := by rw [← Real.exp_add]; ring_nf
  · change 0 ≤ S.memOfValuationLeOne
    rw [filterGtElim, hN.memOfValuationLeOne]
    linarith
  · change 1 ≤ 2 ^ (U + 2)
    exact Nat.one_le_two_pow
  · change ∀ q, 0 ≤ q → q ≤ 300 * Real.exp (-10 * t) →
      (U : ℝ) * ((2 ^ (U + 2) : ℕ) : ℝ) * S.binBd q ≤ (S.lam : ℝ) / (U : ℝ) ^ 5 / 10
    intro q hq0Aux hq
    have hxt : 2 + 11 * (n : ℝ) * t ≤ t ^ 2 := by linarith
    have h2u : 2 * (U : ℝ) ≤ t := by
      have := mul_le_mul_of_nonneg_right hu hu0.le
      linarith [hNEq_2 2 (by norm_num)]
    have hs := binEntropyLePow_4 hu hN1 hNe hn1 hnuCore (hNEq_2 20 (by norm_num)) h2u hxt hq0Aux hq
    rw [← hN.memOfValuationLeOne, ← filterGtElim] at hs
    have hc0 : (0 : ℝ) < 40 * (U : ℝ) ^ 6 * ((2 ^ (U + 2) : ℕ) : ℝ) * n := by positivity
    unfold SubRead.binBd
    calc (U : ℝ) * ((2 ^ (U + 2) : ℕ) : ℝ) *
          (4 * ((S.lam : ℝ) * n) * √(Real.binEntropy q + q * (n * S.memOfValuationLeOne)))
        ≤ (U : ℝ) * ((2 ^ (U + 2) : ℕ) : ℝ) *
          (4 * ((S.lam : ℝ) * n) * (1 / (40 * (U : ℝ) ^ 6 * ((2 ^ (U + 2) : ℕ) : ℝ) * n))) := by
          gcongr
      _ = (S.lam : ℝ) / (U : ℝ) ^ 5 / 10 := by
          field_simp
          ring
  · change (U : ℝ) ^ 36 * (t + t ^ 2) ≤ V * J
    refine le_trans ?_ hJV
    have pointsAux_13 := hmul 2 36 (by norm_num) (by norm_num)
    calc (U : ℝ) ^ 36 * (t + t ^ 2) ≤ (U : ℝ) ^ 36 * (t ^ 2 + t ^ 2) := by
          gcongr
          exact le_self_pow₀ ht1Aux (by norm_num)
      _ = (2 * (U : ℝ) ^ 36) * t ^ 2 := by ring
      _ ≤ w * w ^ 2 := by gcongr
      _ = w ^ 3 := by ring
      _ ≤ w ^ 20 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = J := subNeZero_2
  · change logFinrank_2 A.F ≤ V * J
    refine le_trans ?_ hJV
    have hToBlocksEqSym : 0 ≤ indicatorEq_3 A.F n := by unfold indicatorEq_3; positivity
    have hdiff := hP.par.size.2.1
    have hQ1Aux : (1 : ℝ) ≤ (Q : ℝ) ^ 100 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ Q))
    rcases le_or_gt 0 (logFinrank_2 A.F) with h0 | h0
    · calc logFinrank_2 A.F ≤ (Q : ℝ) ^ 100 * logFinrank_2 A.F := le_mul_of_one_le_left h0 hQ1Aux
        _ ≤ (Q : ℝ) ^ 100 * (logAux_4 A.F + logFinrank_2 A.F + indicatorEq_3 A.F n) := by
            gcongr
            linarith
        _ ≤ J := htLeRk
    · linarith
  · change (U : ℝ) ≤ t ^ 2
    exact hut.trans (le_self_pow₀ ht1Aux (by norm_num))
  · change FinSupportMonomialMvPolyData A S.c₀
    rw [polynomialEqMvPolynomial]
    exact hP.elimA3
  · change (U : ℝ) ^ 50 * (U * (S.lam : ℝ) ^ 2 * (V * J)) ≤ S.TrdegOverCondition
    rw [hAbove_2, hN.TrdegOverCondition, ← subNeZero_2]
    have hPowBound_96 := hPowEq_315 1 51 (by norm_num) (by norm_num) (by norm_num)
    calc (U : ℝ) ^ 50 * (U * (S.lam : ℝ) ^ 2 * (V * w ^ 20))
        = (1 * U ^ 51 * V) * (S.lam : ℝ) ^ 2 * w ^ 20 := by ring
      _ ≤ w * (w ^ 2) ^ 2 * w ^ 20 := by gcongr
      _ = w ^ 25 := by ring
      _ ≤ w ^ 60 := pow_le_pow_right₀ hw1 (by norm_num)
      _ = (w ^ 20) ^ 3 := by ring
  · change S.η ≤ 1
    rw [eη, hN.η, inv_pow]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  · change ∃ 𝒬 : Finset Nat.Primes, (∀ q ∈ 𝒬, 2 * U ^ 13 < (q : ℕ) ∧ Real.log (q : ℕ) ≤ t ^ 2) ∧
      A.dim * J ^ (11 / 2 : ℝ) < 𝒬.card
    have hMvPolyEqCoeff : J ≤ Real.exp t := (Real.log_le_iff_le_exp (by linarith)).1 hLog9
    have hdU : A.dim ≤ (2 : ℝ) ^ U := by
      have hd := Nat.le_pow_clog (by norm_num : 1 < 2) (Module.finrank ℚ A.F)
      have hc : Nat.clog 2 (Module.finrank ℚ A.F) ≤ U := by
        have := hcongAux_3
        unfold indicator2 at this
        omega
      unfold SmMask.dim
      exact_mod_cast hd.trans (Nat.pow_le_pow_right (by norm_num) hc)
    have hde : A.dim ≤ Real.exp t :=
      calc A.dim ≤ (2 : ℝ) ^ U := hdU
        _ ≤ ((2 ^ (U + 2) : ℕ) : ℝ) := by
            push_cast
            exact pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ Real.exp U := hNe
        _ ≤ Real.exp t := Real.exp_le_exp.2 hut
    have hUe : (2 * U ^ 13 : ℝ) < Real.exp t :=
      calc (2 * U ^ 13 : ℝ) < U * U ^ 13 := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = (U : ℝ) ^ 14 := by ring
        _ ≤ t := hNEq_2 14 (by norm_num)
        _ < Real.exp t := by linarith [Real.add_one_le_exp t]
    obtain ⟨𝒬, offAux, hOff_3⟩ := logLtCard hde (by linarith) hMvPolyEqCoeff hUe (by linarith)
    refine ⟨𝒬, offAux, lt_of_le_of_lt ?_ hOff_3⟩
    have h0 : 0 ≤ A.dim := by linarith [A.one_le_dim]
    gcongr
    rw [hPowEq_90, ← subNeZero_2, ← pow_mul]
    exact pow_le_pow_right₀ hw1 (by norm_num)
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M78386 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21 ZModCond)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH dep3 DepCond_2)
open Arithmetic.G (InrD mat2)
variable {ι : Type} [Finite ι] [DecidableEq ι]
/-- 由多项式不等式推出商的上界。 -/
private theorem sumBound_64 {n : ℕ} {dep : ι → ℕ} (hDepPos_3 : ∀ l, dep l ≤ n) (κ : ℝ)
    (hκ : 0 ≤ κ) (s t : InrD dep → ℝ≥0) (β : InrD dep) (hβ : 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β) :
    κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * cardEqT (mat2 dep) n κ x y * G.wt dep s t y := by
  have hnn : ∀ x y, 0 ≤ (G.wt (n := n) dep s t x : ℝ) * cardEqT (mat2 dep) n κ x y * G.wt dep s t y := by
    intro x y
    have : 0 ≤ cardEqT (mat2 dep) n κ x y := by
      unfold cardEqT
      split_ifs <;> positivity
    positivity
  have hj : G.InrD.matDep β < n := G.nBd2 hDepPos_3 β
  have key : ∀ (b : Bool) (u : ℝ≥0), 1 / 2 ≤ u → (u = if b then t β else s β) →
      κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * cardEqT (mat2 dep) n κ x y * G.wt dep s t y := by
    intro b u hu hubAux
    set x₀ : mat2 dep × Fin n := ((β, b), ⟨G.InrD.matDep β, hj⟩)
    have hw : (G.wt (n := n) dep s t x₀ : ℝ) = u := by
      cases b <;> simp [x₀, G.wt, hubAux]
    have hg : cardEqT (mat2 dep) n κ x₀ x₀ = ((G.InrD.matDep β : ℕ) + 1) * κ := by
      simp [cardEqT, x₀]
    have hu' : (1 / 2 : ℝ) ≤ u := by exact_mod_cast hu
    have hj1 : (1 : ℝ) ≤ (G.InrD.matDep β : ℕ) + 1 := by
      linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (G.InrD.matDep β : ℕ))]
    calc κ / 4 ≤ (u : ℝ) * (((G.InrD.matDep β : ℕ) + 1) * κ) * u := by
          have h1 : κ ≤ ((G.InrD.matDep β : ℕ) + 1) * κ := le_mul_of_one_le_left hκ hj1
          nlinarith [mul_le_mul hu' hu' (by norm_num) (by linarith)]
      _ = (G.wt (n := n) dep s t x₀ : ℝ) * cardEqT (mat2 dep) n κ x₀ x₀ * G.wt dep s t x₀ := by
          rw [hw, hg]
      _ ≤ ∑ y, (G.wt (n := n) dep s t x₀ : ℝ) * cardEqT (mat2 dep) n κ x₀ y * G.wt dep s t y :=
          Finset.single_le_sum (fun y _ => hnn x₀ y) (Finset.mem_univ _)
      _ ≤ _ := Finset.single_le_sum (f := fun x => ∑ y, (G.wt (n := n) dep s t x : ℝ) *
            cardEqT (mat2 dep) n κ x y * G.wt dep s t y)
            (fun x _ => Finset.sum_nonneg fun y _ => hnn x y)
            (Finset.mem_univ _)
  rcases hβ with h | h
  · exact key false (s β) h rfl
  · exact key true (t β) h rfl
/-- 改写后证明RLat.rkDist的上界。 -/
private theorem stepBoundAux_17 {L : Type*} [CRL L] (w : L2F L) (x x' : ℝ) :
    RLat.rkDist (w.step x) (w.step x') ≤ |RLat.val (w.step x) - RLat.val (w.step x')| := by
  rcases le_total x x' with h | h
  · rw [RLat.supInfCommEq, RLat.subE3 (w.anti h)]
    exact le_abs_self _
  · rw [RLat.subE3 (w.anti h), abs_sub_comm]
    exact le_abs_self _
/-- 清分母后证明DepCondCond_15。 -/
theorem depVar : DepCondCond_15 := by
  intro depAux_142 _ _ varArithFamBox A n ι _ _ K dep τ a hK hS N c z s t y l b h hN hw hy hl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, cardAux_125, hNV, hNS, -⟩ := Arithmetic.E.BoundCond.hUSupAtomDeg
  obtain ⟨hyAux_3, hunitAux_4⟩ := hy
  obtain ⟨hWEqPoly, hdegAux⟩ := (varArithFamBox K hK).step c y l hyAux_3
  have hlam := hK.lamStrictBd
  refine ⟨hWEqPoly, ?_, ?_⟩
  · have hmarkedCore : (100 : ℝ) ≤ K.D₀ := by
      have := hK.powLeF (i := 0) (j := 60) (by norm_num)
      rw [pow_zero, mul_one] at this
      exact this.trans (hK.powBd9.trans hK.low.2.2.1)
    push_cast
    linarith
  refine (depAux_142 K.S).mono hunitAux_4 (by push_cast; nlinarith [hK.valueNonneg_10]) fun P hP hPR E hE => ?_
  obtain ⟨hF, hT⟩ := hPR
  have hEImpl : ZModCond ((P.1 : ℕ) ^ n) a.F E ((90 : ℕ) * K.π) := by exact_mod_cast hE
  have hdy := hT E hEImpl
  have hU : LocU (fun ω α => E α ω) := hE.1
  have hJA := (K.S.cont P hP).matNeZero
  set w := K.S.mvPEqEval (matrixDep_4 K dep z) (G.wt dep s t) P E with starAux_8
  have hsmCore : K.S.mvPEqEval (matrixDep_4 K dep z) ((N : ℝ≥0) • G.wt dep s t) P E = (N : ℝ≥0) • w :=
    hJA.smul E _ _ _ hU hF
  have hNpos : (0 : ℝ≥0) < N := by exact_mod_cast hN
  set y' : A.M.F := (N : ℝ≥0)⁻¹ • y with depAux_148
  have hd : dist (A.reduceFil P y') w ≤ K.tiA 52 := by
    have hw' : w = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0) • w) := (inv_smul_smul₀ hNpos.ne' w).symm
    rw [depAux_148, SmMask.resE, hw', ← hsmCore, RMA.distE]
    calc (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) *
          dist (A.reduceFil P y) (K.S.mvPEqEval (matrixDep_4 K dep z) ((N : ℝ≥0) • G.wt dep s t) P E)
        ≤ (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * K.tiA 52) :=
          mul_le_mul_of_nonneg_left hdy (by positivity)
      _ = K.tiA 52 := by
        have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        push_cast
        field_simp
  have hnorm : w.rankMes = ProbabilityTheory.gaussianReal 0 (radius w ^ 2).toNNReal :=
    hJA.normal E _ _ hU hF
  set v : ℝ≥0 := (radius w ^ 2).toNNReal with hvdef
  have hvAux : K.lam ^ 2 / 12 ≤ (v : ℝ) := by
    have transvectionAux_6 : radius w ^ 2 =
        ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * cardEqT (mat2 dep) n K.S.κ x y * G.wt dep s t y := by
      rw [← RMA.matEqPow]
      exact hJA.gram E _ _ _ hU hF
    obtain ⟨β, hβ⟩ := hw.2
    have hq4 := sumBound_64 (fun l => (hS.hDepPos l).2) K.S.κ K.S.hValueNonneg_3 s t β hβ
    rw [hvdef, Real.coe_toNNReal _ (sq_nonneg _), transvectionAux_6]
    obtain ⟨k1A, -⟩ := hK.zilberHeights
    linarith
  have hv0Aux : (0 : ℝ) < v := lt_of_lt_of_le (by positivity) hvAux
  have hValuationEqZeroLtIff_3 : 0 < v := by exact_mod_cast hv0Aux
  have hsq : K.lam / 2 ≤ Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_mul hv0Aux.le]
    apply Real.le_sqrt_of_sq_le
    nlinarith [Real.pi_gt_three]
  have hSqrtEqSqrtNonneg : K.lam / 2 ≤ Real.sqrt (2 * Real.pi * v) := by
    rw [mul_comm (2 * Real.pi), Real.sqrt_mul hv0Aux.le]
    exact hsq
  have hstepA : y'.step ((l : ℝ) / N) = y.step l := by
    rw [depAux_148, L2F.stepBd (inv_ne_zero hNpos.ne')]
    congr 1
    have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    push_cast
    field_simp
  have hr := hK.valPos4 35
  have hR := hNS _ (A.reduceFil P y') w v (K.tiA 52) (K.tiA 35) ((l : ℝ) / N) hValuationEqZeroLtIff_3 hr hnorm hd
  rw [SmMask.resEqRed, hstepA] at hR
  have hshift : RLat.rkDist (w.step ((l : ℝ) / N)) (w.step b) ≤ 2 * h / K.lam := by
    refine (stepBoundAux_17 w _ _).trans ?_
    rw [hNV _ w v hValuationEqZeroLtIff_3 hnorm, hNV _ w v hValuationEqZeroLtIff_3 hnorm]
    refine (cardAux_125 _ _ _ (Real.sqrt_pos.2 hv0Aux)).trans ?_
    have hh : 0 ≤ h := (abs_nonneg _).trans hl
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq) hlam]
    nlinarith [mul_le_mul_of_nonneg_left hsq hh, mul_le_mul_of_nonneg_right hl hlam.le]
  have infinitePlaceAux_41 : K.tiA 52 / K.tiA 35 = 1 / (K.Q : ℝ) ^ 17 := by
    rw [div_eq_div_iff hr.ne' (hK.powBd2 17).ne',
      ← hK.powEq_4 (a := 17) (i := 35) (j := 52) rfl]
    ring
  have hsq2 : 2 * (K.tiA 52 / K.tiA 35) ^ 2 = 2 / (K.Q : ℝ) ^ 34 := by
    rw [infinitePlaceAux_41, div_pow, one_pow, ← pow_mul]
    ring
  have hradAux : 2 * K.tiA 35 / Real.sqrt (2 * Real.pi * v) ≤ 4 / (K.Q : ℝ) ^ 35 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hSqrtEqSqrtNonneg) (hK.powBd2 35)]
    have h1 := hK.powEq_4 (a := 35) (i := 0) (j := 35) rfl
    rw [RealDep.LamLowDepData.lamEq_3] at h1
    linarith
  have finsuppSingle_53 : 2 / (K.Q : ℝ) ^ 34 + 4 / (K.Q : ℝ) ^ 35 ≤ 1 / (K.Q : ℝ) ^ 32 := by
    have h32 := hK.powBd2 32
    have hMaxEqBy_6 : (K.Q : ℝ) ^ 34 = (K.Q : ℝ) ^ 2 * (K.Q : ℝ) ^ 32 := by ring
    have hPowEq_73 : (K.Q : ℝ) ^ 35 = (K.Q : ℝ) ^ 3 * (K.Q : ℝ) ^ 32 := by ring
    have hQ2Aux : (10000 : ℝ) ≤ (K.Q : ℝ) ^ 2 :=
      calc (10000 : ℝ) = 100 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) * K.Q := mul_le_mul hK.leTransOnePosLe hK.leTransOnePosLe (by norm_num) hK.starPos.le
        _ = (K.Q : ℝ) ^ 2 := by ring
    have hPowBound_80 : (1000000 : ℝ) ≤ (K.Q : ℝ) ^ 3 :=
      calc (1000000 : ℝ) = 10000 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) ^ 2 * K.Q := mul_le_mul hQ2Aux hK.leTransOnePosLe (by norm_num) (by positivity)
        _ = (K.Q : ℝ) ^ 3 := by ring
    rw [hMaxEqBy_6, hPowEq_73, ← div_div, ← div_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ h32.le
    have : 2 / (K.Q : ℝ) ^ 2 ≤ 2 / 10000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hQ2Aux
    have : 4 / (K.Q : ℝ) ^ 3 ≤ 4 / 1000000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hPowBound_80
    linarith
  change RLat.rkDist (A.polyE P (y.step l)) (w.step b) ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam
  calc RLat.rkDist (A.polyE P (y.step l)) (w.step b)
      ≤ RLat.rkDist (A.polyE P (y.step l)) (w.step ((l : ℝ) / N)) +
          RLat.rkDist (w.step ((l : ℝ) / N)) (w.step b) :=
        RLat.relBd4 _ _ _
    _ ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam := by linarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
/-- 由线性关系推出并的上界。 -/
private theorem addBd39 {L : Type*} [Lattice L] [RLat L] (a a' b b' : L) :
    RLat.rkDist (a ⊔ a') (b ⊔ b') ≤ RLat.rkDist a b + RLat.rkDist a' b' := by
  have right := RLat.relLeAddLe2 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [RLat.relBd4 (a ⊔ a') (b ⊔ a') (b ⊔ b'), RLat.relLeAddLe2 a b a']
/-- 由线性关系推出交的上界。 -/
private theorem addBd31 {L : Type*} [Lattice L] [RLat L] (a a' b b' : L) :
    RLat.rkDist (a ⊓ a') (b ⊓ b') ≤ RLat.rkDist a b + RLat.rkDist a' b' := by
  have right := RLat.relLeAddLe a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [RLat.relBd4 (a ⊓ a') (b ⊓ a') (b ⊓ b'), RLat.relLeAddLe a b a']
set_option maxRecDepth 4096 in
/-- 由线性关系推出幂的上界。 -/
private theorem powBoundAux_309 {A : SmMask} {n : ℕ} {K : RealDep A n} (hK : K.LamLowDepData) {c c' : ℕ} {X : ℝ}
    (hX : X ≤ ((c : ℝ) + c') * K.D₀) (hcc : c + c' ≤ K.Q ^ 9) :
    2 * X / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ := by
  have hMaxEqLeMaxLeft : (c : ℝ) + c' ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hcc
  have hD := hK.valuePos_12
  have hq := hK.powBd2 60
  have h9Aux := hK.powLeF (i := 9) (j := 20) (by norm_num)
  have hLeIffValLeVal := (hK.powBd2 9).le
  have e1 : (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.μ / (K.Q : ℝ) ^ 60 :=
    calc (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ := hK.powLeMul_9
      _ ≤ 1 / (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hK.tr.2 hK.valueNonneg_10
      _ = K.μ / (K.Q : ℝ) ^ 60 := by ring
  have e2 : (K.Q : ℝ) ^ 20 * K.D₀ * (K.Q : ℝ) ^ 60 ≤ K.μ := (le_div_iff₀ hq).1 e1
  have e3A : 2 * X ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
    have e4 : 2 * (((c : ℝ) + c') * K.D₀) ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) hD.le
    linarith
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right e3A hq.le).trans e2
set_option maxRecDepth 4096 in
/-- 由线性关系推出DepCondCond_19。 -/
theorem varArithDep_9 : DepCondCond_19 := by
  intro finishAux A n ι _ _ K dep τ a hK _ T T' U U' ϱ real38 c c' hT
  have algMapGt := finishAux K.S
  obtain ⟨hTMembership_2, natDegreeLeIffCoeffEqZeroCoeffEq, addMembership⟩ := hT
  have hD := hK.valuePos_12
  have hμ := hK.valueNonneg_10
  refine ⟨fun hLamBd3 hc => ?_, fun hT' hcc => ?_⟩
  · have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
    exact ⟨hTMembership_2, natDegreeLeIffCoeffEqZeroCoeffEq.trans (mul_le_mul_of_nonneg_right hc' hD.le),
      algMapGt.mono addMembership (mul_le_mul_of_nonneg_right hc' hμ) fun P _ hP E hE => (hP E hE).trans hLamBd3⟩
  obtain ⟨hHTAux_2, hHTAux_3, hHTAux⟩ := hT'
  obtain ⟨hsum, hsup, hinf, bsup, hBsupBGt⟩ := K.S.bGt.box.sup T T' hTMembership_2 hHTAux_2
  have hε : (0 : ℝ) < 1 / (K.Q : ℝ) ^ 60 := by
    have := hK.powBd2 60
    positivity
  have hX : 4 - A.idlEqP T - A.idlEqP T' ≤ ((c : ℝ) + c') * K.D₀ := by linarith
  have hcountA := powBoundAux_309 hK hX hcc
  have count : (c : ℝ) * K.μ + c' * K.μ + 2 * (4 - A.idlEqP T - A.idlEqP T') / (1 / (K.Q : ℝ) ^ 60) ≤
      ((c + c' + 1 : ℕ) : ℝ) * K.μ := by
    push_cast
    linarith
  have hAndEq_2 := algMapGt.and (algMapGt.and addMembership hHTAux) (algMapGt.hMulGt bsup hsum hε)
  have hAndEq := algMapGt.and (algMapGt.and addMembership hHTAux) (algMapGt.hMulGt hBsupBGt hsum hε)
  refine ⟨⟨SmMask.smsSup hTMembership_2 hHTAux_2, ?_, algMapGt.mono hAndEq_2 count fun P _ hP E hE => ?_⟩,
    ⟨SmMask.smsInf hTMembership_2 hHTAux_2, ?_, algMapGt.mono hAndEq count fun P _ hP E hE => ?_⟩⟩
  · push_cast
    linarith
  · linarith [addBd39 (A.polyE P T) (A.polyE P T') (U P E) (U' P E),
      RLat.relBd4 (A.polyE P (T ⊔ T')) (A.polyE P T ⊔ A.polyE P T') (U P E ⊔ U' P E),
      hP.1.1 E hE, hP.1.2 E hE, hP.2]
  · push_cast
    linarith
  · linarith [addBd31 (A.polyE P T) (A.polyE P T') (U P E) (U' P E),
      RLat.relBd4 (A.polyE P (T ⊓ T')) (A.polyE P T ⊓ A.polyE P T') (U P E ⊓ U' P E),
      hP.1.1 E hE, hP.1.2 E hE, hP.2]
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21 ZModCond)
open Arithmetic.E.UFRep (eNNRealId DepCond_2)
open Arithmetic.G (InrD mat2)
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0}
/-- 改写后证明K.ssrMvP。 -/
private theorem depGe (hR : ArithCond_7) (hF : DepMatrixDepCond) {a : DepPrimesMatrixDepData K dep τ} (hK : K.LamLowDepData)
    (V : a.DepSubMembershipFinDepData) {g : APF.Ultralimits.sgEquiv} {z : ι → K.C → ℤ} {s t : InrD dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hoff : saMvP (submAux_21 g a.F) (eNNRealId (matrixDep_3 K dep z) a.F) K.π) :
    K.ssrMvP a.F (matrixDep_4 K dep z) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t) ((1 : ℕ) * K.tiA 52)
      90 1 := by
  obtain ⟨h₀, -, -, hpullCore, -⟩ := (hF K).2 dep z 0
  rw [h₀, zero_add] at hpullCore
  have hoff' : saMvP (submAux_21 g a.F) (eNNRealId (matrixDep_3 K dep z) a.F) (((1 : ℕ) : ℝ) * K.π) := by
    rwa [Nat.cast_one, one_mul]
  have h₁ := (hR K hK a.F (K.mvPIffEval (mat2 dep))).carry a.F (matrixDep_3 K dep z) (matrixDep_4 K dep z) g
    (G.wt dep s t) (V.x s t) (K.tiA 60) 99 1 1 a.hElimGt.1 hoff' hpullCore (V.rep s t hst).2.1
  have h₂ := (hR K hK a.F (matrixDep_4 K dep z)).mono _ _ _ _ _ 90 _ 1 h₁
    (hK.powLeLeOneInvPosLe (i := 52) (j := 60) (by norm_num)) (by norm_num) le_rfl
  simpa using h₂
/-- 改写后证明a.submAux_47。 -/
private theorem stepSpecialisesElim (hS : DepCond_7) {a : DepPrimesMatrixDepData K dep τ} (hK : K.LamLowDepData)
    (depAux_133 : DepTauDep K dep τ) (V : a.DepSubMembershipFinDepData) {g : APF.Ultralimits.sgEquiv} {z : ι → K.C → ℤ} {s t : InrD dep → ℝ≥0} (l : ℤ)
    (hw : DepCond_2 s t)
    (h : K.ssrMvP a.F (matrixDep_4 K dep z) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t)
      ((1 : ℕ) * K.tiA 52) 90 1) :
    a.submAux_47 (A.cardPos2 g ((V.x s t).step l)) (specialisesElim K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 := by
  have h₁ := hS a hK depAux_133 1 1 z s t (g • V.x s t) l (l : ℝ) 0 one_pos hw h (by simp)
  have e : (1 / (K.Q : ℝ) ^ 32 + 2 * 0 / K.lam) = 1 / (K.Q : ℝ) ^ 32 := by simp
  rw [e] at h₁
  exact h₁
/-- 清分母后证明DepCondCond_21。 -/
theorem depSubgroupEquiv : DepCondCond_21 := by
  intro hR hF hP hS hO A n ι _ _ K dep τ a hK depAux_133 V
  have exMatFull : ∀ (g : APF.Ultralimits.sgEquiv) z s t (l : ℤ), DepCond_2 s t →
      saMvP (submAux_21 g a.F) (eNNRealId (matrixDep_3 K dep z) a.F) K.π →
      a.submAux_47 (A.cardPos2 g ((V.x s t).step l)) (specialisesElim K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
      (s ≤ t → a.submAux_47 (A.cardPos2 g ((V.x s t).step l)) (specialisesElim K 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3) := by
    intro g z s t l hw hoff
    have hrp := depGe hR hF hK V hw.1 hoff
    refine ⟨stepSpecialisesElim hS hK depAux_133 V l hw hrp, fun hle => stepSpecialisesElim hS hK depAux_133 V l hw ?_⟩
    exact hP K hK a.F z 0 s t _ _ _ _ _ (fun β => Or.inl (hle β)) hrp
  have hadm : ∀ x, a.SrLam x → ExpLogCond K a.q a.PrimrecConstCond 2 x.y := fun x hx l I =>
    (hx.1 l I).trans (by gcongr; norm_num)
  refine ⟨exMatFull, fun x hx => ⟨(exMatFull (a.mv x.y) x.y x.s x.t _ hx.2 (a.submMatrixDep x.y (hadm x hx))).1,
    ?_⟩⟩
  have hrp := depGe hR hF hK V hx.2.1 (a.submMatrixDep x.y (hadm x hx))
  have hIcoInclusion := V.subA x.s x.t x.β
  have hb : |((V.subMemL x.s x.t x.β : ℤ) : ℝ) / ((1 : ℕ) : ℝ) - x.β * K.sig| ≤ 2 * K.tiA 4 := by
    rw [Nat.cast_one, div_one, abs_le]
    constructor <;> linarith [hIcoInclusion.1, hIcoInclusion.2]
  have h₁ := hS a hK depAux_133 1 1 x.y x.s x.t _ _ _ _ one_pos hx.2 hrp hb
  have e : 2 * (2 * K.tiA 4) / K.lam = 4 / (K.Q : ℝ) ^ 4 := by
    rw [RealDep.LamLowDepData.lamEq_4]
    field_simp [hK.lamStrictBd.ne', (hK.powBd2 4).ne']
    ring
  have h32 : 1 / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (hK.powBd2 4) (hK.relLe (by norm_num))
  have hle : 1 / (K.Q : ℝ) ^ 32 + 2 * (2 * K.tiA 4) / K.lam ≤ 5 / (K.Q : ℝ) ^ 4 := by
    rw [e]
    have : 1 / (K.Q : ℝ) ^ 4 + 4 / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 := by ring
    linarith
  exact (hO a hK depAux_133 _ (V.val x) _ (V.coordPart x) _ _ _ _ h₁).1 hle le_rfl
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA
namespace DepCond_9
/-- 由hm推出radius至多为一。 -/
theorem oneBound_65 (A : SmMask) (T : A.M.Sub Unit) : radius (L2F.ofLatEl T).negShift ≤ 1 := by
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  have h₁ := L2F.rBd2 hm (L2F.ofLatEl T)
  have h₂ : radius (L2F.ofLatEl T) ^ 2 ≤ 1 := (L2F.pow5 T).trans_le ((L2F.leTopNonnegLe T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (valNN _)).1 h₂)
/-- 由hz推出ExpLogCond。 -/
theorem mulLeMulOfNonnegRight_3 {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : DepPrimesMatrixDepData K dep τ) {z : ι → K.C → ℤ} (hz : a.UnifDiff z) :
    ExpLogCond K a.q a.PrimrecConstCond 2 z := fun l I =>
  (hz l I).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
end DepCond_9
open DepCond_9
/-- 清分母后证明DepCondCond_18。 -/
theorem depBGt : DepCondCond_18 := by
  intro finishAux_2 arithCond liouvilleAux_6 liouvilleAux_10 A n ι _ _ K dep τ a hK hS V z x hz hx htLeRk
  have bGt := arithCond K hK
  have existsUnivEqConvLhs := finishAux_2 K.S a.F
  obtain ⟨injectiveWord, hdegAux, hLevelFrame⟩ := liouvilleAux_10 a hK hS V x hx htLeRk
  have hEvalEq_23 : K.SubmSubmCondCond (((1 : ℕ) : ℝ≥0) • L2F.ofLatEl (x.eval V.val)) :=
    (bGt.ind 1 _ 0 injectiveWord hdegAux hK.matrixZModEqPow (bGt.mono 0 1 0 bGt.zero zero_le_one)).1
  have algMap147 := bGt.mv (a.mv z)⁻¹ _ hEvalEq_23.1
  have hmid := algMap147.2.2.2.2 hEvalEq_23
  have hinv := ((liouvilleAux_6 K).2 dep z 0).2.2.1
  have carrier18 := ((liouvilleAux_6 K).2 dep (-z) 0).2.2.2.1.1
  have hIndepEq_12 : K.S.NatDegreeBoundedDegreeCond_2 a.F (((1 : ℕ) : ℝ≥0) • L2F.ofLatEl (x.eval V.val))
      (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) (10 * K.π + K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    existsUnivEqConvLhs.mono _ _ _ _ _ _ _ (hLevelFrame 1) le_rfl (by linarith [hK.arithmeticOrder.1])
      (mul_le_mul_of_nonneg_right (hK.relLe (by norm_num)) hK.valueNonneg_10)
  have hsh := existsUnivEqConvLhs.move (matrixDep_3 K dep z) (matrixDep_3 K dep (-z)) (a.mv z) _ _ _ _ _ a.hElimGt.1
    (a.submMatrixDep z (mulLeMulOfNonnegRight_3 a hz)) carrier18 hinv hIndepEq_12
  have htop := a.top _ _ hmid (by positivity) hsh
  have hvol : (A.natNeEval2 a.q).intE (a.mv z • a.Λ) = 0 := (A.intE3 a.q (a.mv z) a.Λ).1.trans a.intE
  have h₃ := K.S.bGt.twist.ind a.q (a.mv z • a.Λ) (x.eval V.val) ((1 : ℕ) : ℝ≥0) hvol
  have h₁ := (K.S.bGt.twist.inv a.q (a.mv z) a.Λ).2 _ hmid.1
  rw [smul_inv_smul, h₃] at h₁
  have hΨ : a.matDep2 z (x.eval V.val) =
      -A.logAux_2 a.q a.Λ ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • L2F.ofLatEl (x.eval V.val)) := by
    rw [← h₁]
    simp [DepPrimesMatrixDepData.matDep2]
  have hn : radius ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • L2F.ofLatEl (x.eval V.val)).negShift ≤ 1 := by
    rw [algMap147.2.1, L2F.eqNeSimpEq, val3]
    simpa using oneBound_65 A (x.eval V.val)
  have hJA := hK.valuePos_3
  have e₁ : K.tiA 10 * K.J * radius ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • L2F.ofLatEl (x.eval V.val)).negShift ≤
      K.tiA 10 * K.J := mul_le_of_le_one_right (mul_nonneg (hK.valPos4 10).le hJA.le) hn
  have e₂ : (K.Q : ℝ) ^ 11 * K.lam * K.J * (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) = K.tiA 4 * K.J := by
    have := hK.powBd2 15
    have := hK.powBd2 4
    simp only [RealDep.tiA, RealDep.lam, Nat.cast_one]
    field_simp
  have e₃ : K.tiA 10 + K.tiA 4 + K.tiA 40 ≤ K.tiA 2 := by
    linarith [hK.powLeLeOneInvPosLe (i := 3) (j := 10) (by norm_num), hK.powLeLeOneInvPosLe (i := 3) (j := 4) (by norm_num),
      hK.powLeLeOneInvPosLe (i := 3) (j := 40) (by norm_num), hK.mulBoundAux_6 (i := 2) (j := 3) (by norm_num),
      hK.valPos4 3]
  have e₄ := mul_le_mul_of_nonneg_right e₃ hJA.le
  rw [hΨ]
  linarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
end

/- P.M69108 -/
/- 借助坐标重排研究随机变量的独立性。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes)
namespace BlockCopies
/-- 汇集V、R等数据。 -/
structure MetDep (A : SmMask) (n : ℕ) where
  V : Type
  R : Type
  gramA : Fintype V
  gram2 : DecidableEq V
  gram3 : Fintype R
  gramAux_5 : DecidableEq R
  Z : V → sm16
  z : V → ℝ
  w : R → V → A.psIdl
  a : R × Fin n → ℝ≥0
  y : A.M.F
  e : ℝ
  c : ℕ
/-- 给出Fintype的实例。 -/
local instance {A : SmMask} {n : ℕ} (s : MetDep A n) : Fintype s.V := s.gramA
/-- 给出DecidableEq的实例。 -/
local instance {A : SmMask} {n : ℕ} (s : MetDep A n) : DecidableEq s.V := s.gram2
/-- 给出Fintype的实例。 -/
local instance {A : SmMask} {n : ℕ} (s : MetDep A n) : Fintype s.R := s.gram3
/-- 给出DecidableEq的实例。 -/
local instance {A : SmMask} {n : ℕ} (s : MetDep A n) : DecidableEq s.R := s.gramAux_5
variable {A : SmMask} {n : ℕ}
/-- 要求LocMes等条件同时成立。 -/
def ElimInlInrCond (K : RealDep A n) (s : MetDep A n) (p : sgEquiv × (s.V → sm16)) : Prop :=
  LocMes (Sum.elim s.Z p.2) (Sum.elim s.z s.z) 0 ∧
    K.ssrMvP (Sum.elim s.Z p.2) (inlInr_4 s.w s.w) (inlInr_5 s.a s.a) ((APF.RMA.box (s.y) (p.1 • s.y)))
      (2 * s.e + 1) 100 (2 * s.c + 1) ∧
    valLtOne K.S (inlInr_5 s.a s.a) 0 = √2 * valLtOne K.S s.a 0
open Classical in
/-- 按条件分段定义comapEqVal。 -/
def comapEqVal (K : RealDep A n) (s : MetDep A n) : sgEquiv × (s.V → sm16) :=
  if h : ∃ p, ElimInlInrCond K s p then h.choose else (1, s.Z)
/-- 由comapEqVal推出ElimInlInrCond。 -/
theorem unfoldAux_11 {K : RealDep A n} {s : MetDep A n} (h : ∃ p, ElimInlInrCond K s p) :
    ElimInlInrCond K s (comapEqVal K s) := by
  unfold comapEqVal
  split
  · next h' => exact h'.choose_spec
  · contradiction
/-- 由s.V构造next。 -/
def next (K : RealDep A n) (s : MetDep A n) : MetDep A n where
  V := s.V ⊕ s.V
  R := s.R ⊕ s.R
  gramA := inferInstance
  gram2 := inferInstance
  gram3 := inferInstance
  gramAux_5 := inferInstance
  Z := Sum.elim s.Z (comapEqVal K s).2
  z := Sum.elim s.z s.z
  w := inlInr_4 s.w s.w
  a := inlInr_5 s.a s.a
  y := (APF.RMA.box (s.y) ((comapEqVal K s).1 • s.y))
  e := 2 * s.e + 1
  c := 2 * s.c + 1
/-- 定义dAt的取值规则。 -/
def dAt (K : RealDep A n) (s₀ : MetDep A n) : ℕ → MetDep A n
  | 0 => s₀
  | l + 1 => next K (dAt K s₀ l)
/-- 汇集hElimGt、size等数据。 -/
structure SizeCardRepGramData (K : RealDep A n) (N : ℕ) (g : ℝ) (l : ℕ) (s : MetDep A n) : Prop where
  hElimGt : LocMes s.Z s.z 0
  size : ∀ α, K.realAux_2 ≤ s.z α
  card : Fintype.card s.V ≤ 2 ^ l * N
  rep : K.ssrMvP s.Z s.w s.a s.y s.e 100 s.c
  err : s.e + 1 = 2 ^ l * (K.tiA 60 + 1)
  logLeRk : s.c + 1 = 2 ^ (l + 1)
  gram : valLtOne K.S s.a 0 = √2 ^ l * g
/-- 由线性关系推出幂的上界。 -/
theorem powLeExp {K : RealDep A n} (hK : K.LamLowDepData) {l : ℕ} (hl : l ≤ K.j₀) :
    2 ^ (l + 1) ≤ 4 * K.Q ^ 42 := by
  have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
  rw [pow_succ]
  linarith [hK.depth.2.1]
/-- 由线性关系推出SizeCardRepGramData。 -/
theorem powBoundPowSucc {K : RealDep A n} (hK : K.LamLowDepData) (hD : SubmSubgroupEquivCond_2) {N : ℕ} {g : ℝ} {l : ℕ}
    {s : MetDep A n} (hl : l < K.j₀) (I : SizeCardRepGramData K N g l s) :
    SizeCardRepGramData K N g (l + 1) (next K s) := by
  have hc : 2 * s.c ≤ K.Q ^ 60 := by
    have h₁ : 2 ^ (l + 1 + 1) ≤ 4 * K.Q ^ 42 := powLeExp hK hl
    have h₂ := hK.powBoundAux_13 (i := 42) (j := 60) (by norm_num)
    have h₃ : 2 ^ (l + 1 + 1) = 2 * 2 ^ (l + 1) := by rw [pow_succ, mul_comm]
    linarith [I.logLeRk]
  obtain ⟨g', Z', elimAux_171, hrep, transvectionAux_6⟩ := hD K hK s.Z s.z s.w s.a s.y s.e 100 s.c I.hElimGt I.rep hc
  obtain ⟨h₁, h₂, h₃⟩ := unfoldAux_11 ⟨(g', Z'), elimAux_171, hrep, transvectionAux_6⟩
  refine ⟨h₁, ?_, ?_, h₂, ?_, ?_, ?_⟩
  · rintro (α | α) <;> exact I.size α
  · change Fintype.card (s.V ⊕ s.V) ≤ 2 ^ (l + 1) * N
    rw [Fintype.card_sum, pow_succ]
    linarith [I.card]
  · change 2 * s.e + 1 + 1 = 2 ^ (l + 1) * (K.tiA 60 + 1)
    rw [pow_succ]
    linear_combination 2 * I.err
  · change 2 * s.c + 1 + 1 = 2 ^ (l + 1 + 1)
    rw [pow_succ 2 (l + 1)]
    linarith [I.logLeRk]
  · change valLtOne K.S (inlInr_5 s.a s.a) 0 = √2 ^ (l + 1) * g
    rw [h₃, I.gram, pow_succ]
    ring
/-- 验证SizeCardRepGramData。 -/
theorem dataAt_3 {K : RealDep A n} (hK : K.LamLowDepData) (hD : SubmSubgroupEquivCond_2) {N : ℕ} {g : ℝ} {s₀ : MetDep A n}
    (h₀ : SizeCardRepGramData K N g 0 s₀) : ∀ l ≤ K.j₀, SizeCardRepGramData K N g l (dAt K s₀ l)
  | 0, _ => h₀
  | l + 1, hl => powBoundPowSucc hK hD hl (dataAt_3 hK hD h₀ l (Nat.le_of_succ_le hl))
/-- 由线性关系推出K.SubmCond_8等条件同时成立。 -/
theorem submCondLePow {K : RealDep A n} (hK : K.LamLowDepData) (hM : ArithCond_8) (hB : SubmCardCond_5) (hR : FamDistCond)
    {N : ℕ} (hN : N ≤ K.Q ^ 15 * 2 ^ K.r) {g : ℝ} {l : ℕ} {s : MetDep A n} (hl : l ≤ K.j₀)
    (I : SizeCardRepGramData K N g l s) :
    K.SubmCond_8 (K.Q ^ 43) s.y ∧ radius s.y.negShift ≤ √2 ^ l * g + 2 ^ l * (2 * K.tiA 60) := by
  have h₄ := powLeExp hK hl
  have indepAux_50 := hK.powBoundAux_13 (i := 42) (j := 43) (by norm_num)
  have hPowBoundEq_6 := hK.powBoundAux_13 (i := 42) (j := 59) (by norm_num)
  have hPowBoundEq_4 := hK.powBoundAux_13 (i := 57) (j := 60) (by norm_num)
  have hcnt := I.logLeRk
  refine ⟨(hM K hK).mono s.c _ s.y I.rep.1 (by linarith), ?_⟩
  have hcard : Fintype.card s.V ≤ K.Q ^ 60 * 2 ^ K.r := by
    have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
    calc Fintype.card s.V ≤ 2 ^ l * N := I.card
      _ ≤ 2 ^ K.j₀ * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul h₁ hN
      _ ≤ 2 * K.Q ^ 42 * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul_right _ hK.depth.2.1
      _ = 2 * K.Q ^ 57 * 2 ^ K.r := by ring
      _ ≤ K.Q ^ 60 * 2 ^ K.r := Nat.mul_le_mul_right _ (by linarith [Nat.zero_le (K.Q ^ 57)])
  have hfam := ((hB K hK).1 s.Z s.z 10 I.hElimGt I.size hcard (by norm_num)).1
  have sqrtLog_7 := (hR K hK s.Z s.w s.a s.a s.y s.y s.e s.e 100 100 s.c s.c hfam I.rep I.rep
    (by norm_num) (by norm_num) (by linarith)).2.2.1
  have torsionPoints_2 := hK.oneBound_7 (i := 60) le_rfl
  have h2 : (0 : ℝ) ≤ 2 ^ l := by positivity
  have hmul := mul_le_mul_of_nonneg_left torsionPoints_2 h2
  have hErrBd := I.err
  rw [I.gram] at sqrtLog_7
  linarith [(abs_sub_le_iff.1 sqrtLog_7).1]
end BlockCopies
open BlockCopies in
/-- 化简后证明DepH。 -/
theorem hsizeHcard : DepH := by
  intro hM _ hB hR hD A n K hK 𝒜 σ _ _ _ _ Z z w a y elimAux_171 hsize hcard hrep
  let s₀ : MetDep A n := ⟨𝒜, σ, inferInstance, inferInstance, inferInstance, inferInstance,
    Z, z, w, a, y, K.tiA 60, 1⟩
  have h₀ : SizeCardRepGramData K (K.Q ^ 15 * 2 ^ K.r) (valLtOne K.S a 0) 0 s₀ :=
    ⟨elimAux_171, hsize, by simpa using hcard, hrep, by simp [s₀], by simp [s₀], by simp [s₀]⟩
  refine ⟨fun l => (dAt K s₀ l).y, fun l => (comapEqVal K (dAt K s₀ l)).1, rfl, fun _ => rfl, ?_⟩
  intro l hl
  exact submCondLePow hK hM hB hR le_rfl hl (dataAt_3 hK hD h₀ l hl)
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open Arithmetic.E.UFRep (dep3 eNNRealId)
open Arithmetic.E (sm16 saMvP submAux_21)
open APF RMA
/-- 改写后证明APF.RMA.box恒等式。 -/
private theorem negAddRevEq_2 {L : Type*} [CRL L] (u v : L2F L) : (APF.RMA.box (u.negShift) (v.negShift)) = ((APF.RMA.box (u) (v))).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2, RMA.boxMidEqL,
    L2F.natAbsE, L2F.addE, neg_add_rev]
/-- 由多项式不等式推出幂的上界。 -/
private theorem powBoundAux_301 {a v e s k δ : ℝ} (a0 : 0 ≤ a) (v0 : 0 ≤ v) (e0 : 0 ≤ e) (e1 : e ≤ 1)
    (mvPA : 0 ≤ k)
    (δ0 : 0 ≤ δ) (hv2Core : v ^ 2 = a ^ 2 + k ^ 2 * e ^ 2 + 2 * (k * s)) (hcs : s ≤ e * a) :
    -a ^ 2 + δ * a + v * a + δ * v ≤ k * s + k ^ 2 / 2 + δ * (2 * a + k) := by
  have mul8 : k * s ≤ k * (e * a) := mul_le_mul_of_nonneg_left hcs mvPA
  have h1 : v ^ 2 ≤ (a + k * e) ^ 2 := by nlinarith
  have finsuppStrictBd : 0 ≤ a + k * e := add_nonneg a0 (mul_nonneg mvPA e0)
  have h2 : v ≤ a + k * e := by nlinarith
  have castHomEq : k * e ≤ k := mul_le_of_le_one_right mvPA e1
  have he2Core : k ^ 2 * e ^ 2 ≤ k ^ 2 := mul_le_of_le_one_right (sq_nonneg k) (pow_le_one₀ e0 e1)
  have hOneLeMul_7 : δ * v ≤ δ * (a + k) := mul_le_mul_of_nonneg_left (by linarith) δ0
  nlinarith [sq_nonneg (v - a)]
/-- 由线性关系推出该结论。 -/
theorem hdistLog : DepCondHeightTransferCond := by
  intro A C J δ X Y q Λ p x T R k hB hR hk hx hxR hT hΛ hp hJA hδ hdist hb hX hY
  show (k : ℝ) * A.poly2 q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * cPair (L2F.ofLatEl T).negShift x.negShift + (k : ℝ) ^ 2 / 2 + δ * (2 * radius x.negShift + k))
  have hX' : -A.logAux_2 q Λ ((APF.RMA.box (x) ((k : ℝ≥0) • L2F.ofLatEl T))) ≤ X := hX
  have hY' : A.logAux_2 q Λ x ≤ Y := hY
  have hLogEqHdist : Real.log q * dist p Λ ≤ J * (radius x.negShift + δ) := hdist
  have hb' : Real.log q * (A.natNeEval2 q).b x Λ + J * radius x.negShift ^ 2 - δ * J * radius x.negShift ≤
      Real.log q * (A.natNeEval2 q).b x p := by
    rw [← matEqPow]; exact hb
  have hI : A.IsFinGenerated ((k : ℝ≥0) • L2F.ofLatEl T) := (SmMask.IsFinGenerated.adjTop hT).smul _
  have hIR : BinFm.IntStep ((k : ℝ≥0) • L2F.ofLatEl T) R :=
    ((Ultralimits.InfLeSupIsLat.ceilNonposOne T).smul k).mono (by simpa using hk)
  have hind : A.logAux_2 q p ((k : ℝ≥0) • L2F.ofLatEl T) = -((k : ℝ) * A.poly2 q p T) := by
    rw [hB.ind q p T (k : ℝ≥0) hp, NNReal.coe_natCast]
  have prodMulDistribHprod : A.logAux_2 q p ((APF.RMA.box (x) ((k : ℝ≥0) • L2F.ofLatEl T))) ≤
      A.logAux_2 q p x + A.logAux_2 q p ((k : ℝ≥0) • L2F.ofLatEl T) + C * R * Real.log (2 * R) :=
    hB.box q p x ((k : ℝ≥0) • L2F.ofLatEl T) R hp hR hx hI hxR hIR
  have hlip : |A.logAux_2 q p ((APF.RMA.box (x) ((k : ℝ≥0) • L2F.ofLatEl T))) - A.logAux_2 q Λ ((APF.RMA.box (x) ((k : ℝ≥0) • L2F.ofLatEl T)))| ≤
      Real.log q * (radius ((APF.RMA.box (x) ((k : ℝ≥0) • L2F.ofLatEl T))).negShift * dist p Λ) :=
    (hB.evalBd q p Λ hp hΛ).2.1 _
  have hAbsLeEq := (abs_le.1 hlip).1
  have hxp : A.logAux_2 q p x = A.logAux_2 q Λ x + Real.log q * ((A.natNeEval2 q).b x Λ - (A.natNeEval2 q).b x p) := by
    unfold SmMask.logAux_2; ring
  have e1 : radius (L2F.ofLatEl T).negShift ≤ 1 := by
    have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.mass
    have exComputableCase := (Ultralimits.InfLeSupIsLat.ceilNonposOne (M := A.M) T).exComputableCase.filterLeB
        (Nat.cast_nonneg _) hm.le
    exact (L2F.rBd2 hm _).trans (by simpa using exComputableCase)
  have hV : ((APF.RMA.box (x) ((k : ℝ≥0) • L2F.ofLatEl T))).negShift = (APF.RMA.box (x.negShift) ((k : ℝ≥0) • (L2F.ofLatEl T).negShift)) := by
    rw [← negAddRevEq_2, L2F.eqNeSimpEq]
  have hv2Core : radius ((APF.RMA.box (x) ((k : ℝ≥0) • L2F.ofLatEl T))).negShift ^ 2 =
      radius x.negShift ^ 2 + (k : ℝ) ^ 2 * radius (L2F.ofLatEl T).negShift ^ 2 + 2 *
              ((k : ℝ) * cPair (L2F.ofLatEl T).negShift x.negShift) := by
    rw [hV, powEqMat, val3, matE2, matE x.negShift, NNReal.coe_natCast, mul_pow]
  have hcs : cPair (L2F.ofLatEl T).negShift x.negShift ≤ radius x.negShift * radius (L2F.ofLatEl T).negShift :=
    (le_abs_self _).trans ((matLeMul _ _).trans_eq (mul_comm _ _))
  set a := radius x.negShift
  set v := radius ((APF.RMA.box (x) ((k : ℝ≥0) • L2F.ofLatEl T))).negShift
  set e := radius (L2F.ofLatEl T).negShift
  set s := cPair (L2F.ofLatEl T).negShift x.negShift
  have a0 : 0 ≤ a := valNN _
  have v0 : 0 ≤ v := valNN _
  have e0 : 0 ≤ e := valNN _
  have mvPA : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have key := powBoundAux_301 a0 v0 e0 e1 mvPA hδ hv2Core (by rw [mul_comm]; exact hcs)
  have hMulLeMulOfNonnegLeftEq_17 := mul_le_mul_of_nonneg_left key hJA
  have hRangeNotMem := mul_le_mul_of_nonneg_left hLogEqHdist v0
  have hLamEq_2 : A.logAux_2 q p x ≤ Y - J * a ^ 2 + δ * J * a := by linarith
  have hVleCore : -A.logAux_2 q p ((APF.RMA.box (x) ((k : ℝ≥0) • L2F.ofLatEl T))) ≤ X + v * (J * (a + δ)) := by linarith
  have argumentAux_22 : (k : ℝ) * A.poly2 q p T ≤
      A.logAux_2 q p x - A.logAux_2 q p ((APF.RMA.box (x) ((k : ℝ≥0) • L2F.ofLatEl T))) + C * R * Real.log (2 * R) := by
        linarith
  linarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open Arithmetic.E.UFRep (dep3 eNNRealId)
open Arithmetic.E (sm16 saMvP submAux_21)
open APF APF.Ultralimits RMA
/-- 逐点验证A.toGsGeo.actFil恒等式。 -/
private theorem cardPosEq_2 {A : SmMask} (g : APF.Ultralimits.sgEquiv) (T : A.M.Sub Unit) :
    A.toGsGeo.actFil g (L2F.ofLatEl T) = L2F.ofLatEl (A.cardPos2 g T) := by
  refine L2F.ext (funext fun a => ?_)
  rw [A.toGsGeo.stepEqAct]
  simp only [L2F.stepEqBot2]
  split_ifs <;> simp [SmMask.cardPos2]
/-- 改写后证明A.toGsGeo.actFil恒等式。 -/
private theorem natAbsEq {A : SmMask} (g : APF.Ultralimits.sgEquiv) (y : A.M.F) :
    A.toGsGeo.actFil g y.negShift = (A.toGsGeo.actFil g y).negShift := by
  show A.toGsGeo.actFil g (y.shift (-y.mom1)) =
    (A.toGsGeo.actFil g y).shift (-(A.toGsGeo.actFil g y).mom1)
  rw [A.toGsGeo.natAbs3, A.toGsGeo.sgMatEq]
/-- 改写后证明基数恒等式。 -/
private theorem sEq_38 {A : SmMask} (g : APF.Ultralimits.sgEquiv) (S : A.M.Sub Unit) : A.cardPos2 g (A.cardPos2 g⁻¹ S) = S := by
  simp only [SmMask.cardPos2]
  rw [← A.arActA.mul g g⁻¹ Unit S, mul_inv_cancel, A.arActA.one]
/-- 由线性关系推出该结论。 -/
theorem hxSub : DepCondHeightTransferCond_7 := by
  intro A C J c toFunFinsupp eL eg q Λ p g x x' S K domDeg hS hK hp hJA hc hx' hU hL hg
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  have ext4 : A.cardPos2 g (A.cardPos2 g⁻¹ S) = S := sEq_38 g S
  have hArithActionEq_2 : A.StepGen (A.cardPos2 g⁻¹ S) := hS.arActA g⁻¹
  have univPiFinset := (domDeg.fromColsBound q p S K hS hK).2
  have hInlEq_22 := hU (S ⊔ K) (Or.inl rfl)
  have hInrEq_27 := hU (S ⊓ K) (Or.inr rfl)
  have hXEq_3 := hL K
  have hCardPosEq := hL (A.cardPos2 g⁻¹ S)
  have hEvalEqEq_3 := (domDeg.inv q g p).1 _ hArithActionEq_2
  have hEvalEqEq_2 := (domDeg.inv q g Λ).1 _ hArithActionEq_2
  rw [ext4] at hEvalEqEq_3 hEvalEqEq_2
  have hgp : (A.natNeEval2 q).intE (g • p) = 0 := by rw [(A.intE3 q g p).1]; exact hp
  have t2 := (domDeg.evalBd q (g • p) p hgp hp).1 S
  have hCLeMax := (abs_le.1 t2).2
  have e1 : ∀ T : A.M.Sub Unit, cPair (L2F.ofLatEl T).negShift x.negShift = cPair (L2F.ofLatEl T) x - val T * x.mom1 :=
      fun T => by
    rw [L2F.matE23 hm, L2F.matIdEq]
  have hMatrixEq_30 : cPair (L2F.ofLatEl (A.cardPos2 g⁻¹ S)).negShift x.negShift = cPair (L2F.ofLatEl S) (g • x) - val S * x.mom1 := by
    rw [← A.toGsGeo.mat34 g, natAbsEq, natAbsEq, cardPosEq_2, ext4, L2F.matE23 hm,
        L2F.matIdEq,
      A.toGsGeo.sgMatEq]
    rfl
  have existsDerivation_6 := L2F.matLeMul2 (le_sup_right : K ≤ S ⊔ K) hc
  have matrixMembership_6 := L2F.mulLeMat2 (inf_le_left : S ⊓ K ≤ S) hx'
  have n1 := matLeDist (L2F.ofLatEl S) x' x
  have n2A := matLeDist (L2F.ofLatEl (S ⊓ K)) x x'
  have toNNRealSubm := matLeDist (L2F.ofLatEl S) x (g • x)
  have b1A := APF.ResGeo.ExpectConst.oneBd3 hm S
  have b2A := APF.ResGeo.ExpectConst.oneBd3 hm (S ⊓ K)
  have d1 : radius (L2F.ofLatEl S) * dist x' x ≤ dist x x' := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg b1A
  have d2 : radius (L2F.ofLatEl (S ⊓ K)) * dist x x' ≤ dist x x' := mul_le_of_le_one_left dist_nonneg b2A
  have d3 : radius (L2F.ofLatEl S) * dist x (g • x) ≤ dist (g • x) x := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg b1A
  have hmodAux : val (S ⊔ K) * x.mom1 + val (S ⊓ K) * x.mom1 = val S * x.mom1 + val K * x.mom1 := by
    rw [← add_mul, ← add_mul, RLat.val_sup_add_val_inf]
  have hrel := RLat.relEqSub2 S K
  have hB : cPair (L2F.ofLatEl (S ⊔ K)).negShift x.negShift + cPair (L2F.ofLatEl (S ⊓ K)).negShift x.negShift - cPair
      (L2F.ofLatEl K).negShift x.negShift -
      cPair (L2F.ofLatEl (A.cardPos2 g⁻¹ S)).negShift x.negShift ≤
               c * RLat.rel S K + (dist (g • x) x + 2 * dist x x') := by
    rw [e1, e1, e1, hMatrixEq_30, hrel]
    linarith
  have hJB := mul_le_mul_of_nonneg_left hB hJA
  linarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits
open Arithmetic.E (sm16 LocMes DependsMes)
open Arithmetic.G (InrD mat2)
/-- 改写后证明LocMes。 -/
private theorem leOfEq {β : Type} [Fintype β] {V : β → sm16} {w : β → ℝ} {I : Finset MAI}
    (h : DependsMes V w I) : LocMes V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, valEqZero39])⟩
/-- 由hI推出K.realAux_2的上界。 -/
private theorem filterBound_6 {A : SmMask} {n : ℕ} {K : RealDep A n} (hK : K.LamLowDepData) {σ : Type} {z : σ → ℝ}
    (hz : ∀ α, K.realAux_2 ≤ z α) (l : σ × K.C) : K.realAux_2 ≤ K.filterAux_4 z l := by
  have hI : (l.2.card : ℝ) ≤ K.r := by
    exact_mod_cast (Finset.card_le_univ l.2).trans_eq (Fintype.card_fin _)
  have hoff : 0 ≤ cardAux_18 K.x l.2 :=
    mul_nonneg (mul_nonneg zero_le_two hK.logDetEqMax.2.2.2.2.2) (sub_nonneg.2 hI)
  exact (hz l.1).trans (le_add_of_nonneg_right hoff)
/-- 逐点验证该结论。 -/
theorem varArithDep_6 : DepCondHeightTransferCond_2 := by
  intro liouvilleAux liouvilleAux_45 liouvilleAux_26 exMatDiagonal A n ι _ _ K dep τ hstdCore hshapeCore
  obtain ⟨unfoldMeasure, -, -, -, -, -, -, boxMeasureEq, derivationDetLaw, -⟩ := Arithmetic.E.arithElimInr
  have bGt := liouvilleAux K dep τ hstdCore.num hshapeCore
  obtain ⟨hDepInl, I₁, -, hIndepEqMono⟩ := boxMeasureEq (∅ : Finset MAI) (K.filterAux_4 (logLeRk2 K dep ∘ Sum.inl))
  obtain ⟨hHdisjDep, I₂, hdisj, ratFunc_85⟩ := boxMeasureEq I₁ (K.filterAux_4 (logLeRk2 K dep ∘ Sum.inr))
  have hDepEq_8 := derivationDetLaw hDepInl (K.filterAux_4 (logLeRk2 K dep ∘ Sum.inl)) 0 0 hHdisjDep (fun _ _ => 0)
    (K.filterAux_4 (logLeRk2 K dep ∘ Sum.inr)) (fun _ => 0) I₁ I₂ ratFunc_85 hdisj (by intro b x y h; rfl) hIndepEqMono.1
    (leOfEq hIndepEqMono) (fun _ => le_rfl) (by simp [APF.ResGeo.eventProb])
  set Z : toLexA K dep × K.C → sm16 := Sum.elim hDepInl hHdisjDep ∘ Equiv.sumProdDistrib _ _ _ with hZImpl
  have elimAux_171 : LocMes Z (K.filterAux_4 (logLeRk2 K dep)) 0 := by
    have := unfoldMeasure _ _ _ hDepEq_8 (Equiv.sumProdDistrib (DepMatrixCarrier K dep) (mat2 dep) K.C).toEmbedding
    convert this using 1
    · funext l ω
      rcases l with ⟨x | x, c⟩ <;> simp [hZImpl]
    · funext l
      rcases l with ⟨x | x, c⟩ <;> rfl
    · simp
  have hElimEq_7 : LocMes (Z ∘ Prod.map Sum.inl id) (K.filterAux_4 (logLeRk2 K dep ∘ Sum.inl)) 0 :=
    unfoldMeasure _ _ _ elimAux_171 ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
  have hElimEq_9 : LocMes (Z ∘ Prod.map (algMap K dep τ) id) (K.filterAux_4 (logLeRk2 K dep ∘ algMap K dep τ)) 0 :=
    unfoldMeasure _ _ _ elimAux_171 ⟨Prod.map (algMap K dep τ) id, bGt.injectiveAux_2.prodMap Function.injective_id⟩
  obtain ⟨y₀, -, hy₀, -⟩ := liouvilleAux_45 K hstdCore (Z ∘ Prod.map Sum.inl id) (logLeRk2 K dep ∘ Sum.inl) (rangeInclusionDep K dep τ)
    hElimEq_7 (fun x => (bGt.size (.inl x)).1) bGt.card.2.1 bGt.sum.1
  obtain ⟨yp, hFilterGt, hyp, -⟩ := liouvilleAux_45 K hstdCore Z (logLeRk2 K dep) (depAux_5 K dep τ) elimAux_171
    (fun x => (bGt.size x).1) bGt.card.1 bGt.sum.2.1
  have hIntEq_2 : ∀ α : mat2 dep, K.CardAbs (IntMetricSpaceMulActionDepClass.int α) ((logLeRk2 K dep ∘ algMap K dep τ) α) := fun α => by
    rw [← bGt.kind.2 α]
    exact (bGt.size _).1
  choose Θ hΘ using fun ω => liouvilleAux_45 K hstdCore (Z ∘ Prod.map (algMap K dep τ) id) (logLeRk2 K dep ∘ algMap K dep τ)
    (polyMvP K dep τ ω) hElimEq_9 hIntEq_2 bGt.card.2.2 (bGt.sum.2.2 ω)
  have ha0 : ∀ x : toLexA K dep × Fin n, x.1 ∉ Set.range Sum.inl → aevalEqCoeff K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  have hDep10 : K.ssrMvP Z (K.mvPIffEval _) (aevalEqCoeff K dep τ) y₀ (K.tiA 60) 100 1 :=
    liouvilleAux_26 K hstdCore.num Sum.inl Z _ _ _ _ _ _ elimAux_171.1 Sum.inl_injective (fun _ => rfl)
      (fun _ _ => rfl) ha0 hy₀
  have hcard : Fintype.card (toLexA K dep × K.C) ≤ K.Q ^ 15 * 2 ^ K.r := by
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ bGt.card.1
  obtain ⟨U, h, hU⟩ := exMatDiagonal K hstdCore.num Z (K.filterAux_4 (logLeRk2 K dep)) (K.mvPIffEval _) (aevalEqCoeff K dep τ) y₀ elimAux_171
    (filterBound_6 hstdCore.num fun x => (bGt.size x).2) hcard hDep10
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Z
    y₀ := y₀
    yp := yp
    Θ := Θ
    U := U
    h := h
    disjointSpan := hdisj
    dependsOnInl := fun x c => hIndepEqMono.1 (x, c)
    dependsOnInr := fun x c => ratFunc_85.1 (x, c)
    hElimGt := elimAux_171
    depFilter := hElimEq_9
    inlDep := hy₀
    depAux_9 := hDep10
    toPDet := ⟨hFilterGt, hyp⟩
    depMatrix := fun ω => (hΘ ω).2.1
    depAux_16 := fun ω => liouvilleAux_26 K hstdCore.num (algMap K dep τ) Z _ _ _ _ _ _ elimAux_171.1 bGt.injectiveAux_2
      bGt.kind.2 (bGt.hDepEq ω).1 (bGt.hDepEq ω).2 (hΘ ω).2.1
    exMatDiagonal := hU }⟩
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
end

/- P.M86673 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21 ZModCond)
open Arithmetic.E.UFRep (eNNRealId)
variable {A : SmMask} {n : ℕ} {L : LiftData A n}
/-- 由线性关系推出L.U的上界。 -/
private theorem hmarkedLe (h : L.FieldEqSubmatrixCond) : (2 : ℝ) ≤ L.U := by
  have hmarkedCore : (100 : ℝ) ≤ L.U := by exact_mod_cast h.arithAllDegreesFormLe.1
  linarith
/-- 由hmarkedLe推出幂的上界。 -/
private theorem powBoundAux_917 (h : L.FieldEqSubmatrixCond) {k : ℕ} (hk : 0 < k) : (2 : ℝ) ≤ (L.U : ℝ) ^ k :=
  (hmarkedLe h).trans (le_self_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans (hmarkedLe h)) hk.ne')
/-- 由one_le_pow₀推出幂的上界。 -/
private theorem oneLeLam (h : L.FieldEqSubmatrixCond) (k : ℕ) : (1 : ℝ) ≤ (L.U : ℝ) ^ k :=
  one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans (hmarkedLe h))
/-- 由oneLeLam推出L.S.lam的上界。 -/
private theorem lamBound_3 (h : L.FieldEqSubmatrixCond) : (1 : ℝ) ≤ L.S.lam := (oneLeLam h 30).trans h.lam.1
/-- 由线性关系推出L.J非负。 -/
private theorem valueNonneg_113 (h : L.FieldEqSubmatrixCond) : 0 ≤ L.J := by
  have hx : (0 : ℝ) ≤ L.x := (Nat.cast_nonneg _).trans h.size.2.2.2
  exact (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (by linarith [h.size.2.2.1])).trans h.size.1
/-- 由div_nonneg推出L.h非负。 -/
private theorem valueNonneg_58 (h : L.FieldEqSubmatrixCond) : 0 ≤ L.h :=
  div_nonneg (mul_nonneg (sq_nonneg _) (valueNonneg_113 h)) (pow_nonneg (Nat.cast_nonneg _) _)
/-- 由mul_nonneg推出L.top非负。 -/
private theorem topNonneg_2 (h : L.FieldEqSubmatrixCond) : 0 ≤ L.top :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (valueNonneg_113 h)
/-- 整理多项式得乘积的上界。 -/
private theorem mulLeTop_7 (h : L.FieldEqSubmatrixCond) {c : ℕ} (hc : c ≤ L.U) :
    (c : ℝ) * L.h ≤ L.top := by
  have hh : L.h ≤ (L.S.lam : ℝ) ^ 2 * L.J :=
    div_le_self (mul_nonneg (sq_nonneg _) (valueNonneg_113 h)) (oneLeLam h 3)
  calc (c : ℝ) * L.h ≤ L.U * ((L.S.lam : ℝ) ^ 2 * L.J) :=
        mul_le_mul (by exact_mod_cast hc) hh (valueNonneg_58 h) (Nat.cast_nonneg _)
    _ = L.top := by rw [LiftData.top]; ring
/-- 由线性关系推出L.S.SmH。 -/
private theorem finLab_2 (h : L.FieldEqSubmatrixCond) {y : A.M.F} {E : ℝ} (hy : A.FamInter L.ρ E y)
    (hE : E ≤ 2 * L.top) : L.S.SmH y := by
  obtain ⟨fin, lab, hD⟩ := hy
  have hρ : L.ρ ≤ L.S.ratFuncSubmodule :=
    (Nat.le_mul_of_pos_left _ (pow_pos (by linarith [h.arithAllDegreesFormLe.1]) 15)).trans h.low.1
  have hMaxBound_2 : 2 * L.top ≤ L.S.TrdegOverCondition :=
    (mul_le_mul_of_nonneg_right (powBoundAux_917 h (by norm_num : 0 < 16)) (topNonneg_2 h)).trans
      h.low.2.1
  exact ⟨fin, BinFm.IntStep.mono lab hρ, hD.trans (hE.trans hMaxBound_2)⟩
/-- 由多项式不等式推出L.S.lamBinEnt的上界。 -/
private theorem leOrGtMulNonposOfNonposOfNonnegLe (h : L.FieldEqSubmatrixCond) : L.S.lamBinEnt ≤ L.h := by
  rcases le_or_gt L.S.c₀ 0 with hc | hc
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)).trans (valueNonneg_58 h)
  have hR : (1 : ℝ) ≤ L.S.ratFuncSubmodule := by exact_mod_cast L.S.one_le
  have hNormLeExp : (0 : ℝ) < (L.U : ℝ) ^ 3 := pow_pos (by linarith [hmarkedLe h]) 3
  have hsq : (L.S.ratFuncSubmodule : ℝ) ^ 2 ≤ (L.S.ratFuncSubmodule : ℝ) ^ 3 := pow_le_pow_right₀ hR (by norm_num)
  have hAlgebraMapEqMulLeMul : 2 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 60 := by
    have := powBoundAux_917 h (by norm_num : 0 < 57)
    calc 2 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 57 * (L.U : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right this hNormLeExp.le
      _ = (L.U : ℝ) ^ 60 := by ring
  have hc₀ : 0 ≤ L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3 := by positivity
  have hJA : L.J ≤ (L.S.lam : ℝ) ^ 2 * L.J :=
    le_mul_of_one_le_left (valueNonneg_113 h) (one_le_pow₀ (lamBound_3 h))
  rw [LiftData.h, le_div_iff₀ hNormLeExp, SubRead.lamBinEnt]
  calc 2 * L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 2 * (L.U : ℝ) ^ 3
      ≤ 2 * (L.U : ℝ) ^ 3 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3) := by
        have k : 0 ≤ 2 * L.S.c₀ * (L.U : ℝ) ^ 3 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hsq k]
    _ ≤ (L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3) := mul_le_mul_of_nonneg_right hAlgebraMapEqMulLeMul hc₀
    _ ≤ L.J := h.powLeAdd
    _ ≤ _ := hJA
/-- 由线性关系推出L.S.algIndepEqZero的上界。 -/
private theorem submatrixLeTrace (h : L.FieldEqSubmatrixCond) : L.S.algIndepEqZero ≤ L.ε / 2 := by
  have hMinGt_2 : (0 : ℝ) < (L.U : ℝ) ^ 5 := pow_pos (by linarith [hmarkedLe h]) 5
  have h2 : 2 ≤ L.ε := by
    rw [LiftData.ε, le_div_iff₀ hMinGt_2]
    calc 2 * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 25 * (L.U : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right (powBoundAux_917 h (by norm_num)) hMinGt_2.le
      _ = (L.U : ℝ) ^ 30 := by ring
      _ ≤ L.S.lam := h.lam.1
  linarith [h.low.2.2.1]
/-- 由h0推出L.S.lamBinEntropy_2的上界。 -/
private theorem addBound_132 (h : L.FieldEqSubmatrixCond) (h0 : 0 ≤ L.S.lamBinEntropy_2) : L.S.lamBinEntropy_2 ≤ L.μ₁ :=
  (le_mul_of_one_le_left h0 (oneLeLam h 15)).trans h.lamBinEntropy_2.1
/-- 逐步推得指数的上界。 -/
private theorem spanLeW (h : L.FieldEqSubmatrixCond) {k : ℕ} (hk : k ≤ L.N) :
    2 * (k : ℝ) * Real.exp (n * L.S.memOfValuationLeOne - L.x) ≤ L.π := by
  have hk' : (k : ℝ) ≤ L.N := by exact_mod_cast hk
  have he := (Real.exp_pos (n * L.S.memOfValuationLeOne - L.x)).le
  calc 2 * (k : ℝ) * Real.exp (n * L.S.memOfValuationLeOne - L.x)
      ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.memOfValuationLeOne - L.x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (powBoundAux_917 h (by norm_num)) hk' (Nat.cast_nonneg _)
          (pow_nonneg (Nat.cast_nonneg _) _)) he
    _ ≤ L.π := h.arithmeticOrder.2.2.1
/-- 由线性关系推出指数的上界。 -/
private theorem maxBound_18 (h : L.FieldEqSubmatrixCond) {k : ℕ} (hk : k ≤ L.N) :
    2 * (k : ℝ) * Real.exp (-L.x) ≤ L.π := by
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) (spanLeW h hk)
  have : 0 ≤ (n : ℝ) * L.S.memOfValuationLeOne := mul_nonneg (Nat.cast_nonneg _) h.arithmeticOrder.2.2.2.1
  linarith
/-- 逐点验证该结论。 -/
theorem transferFinish : HeightTransferCond_25 := by
  intro finishAux transfer finishAux_6 finishAux_5 finish A n L hL 𝒜 σ _ _ _ _ 𝒜' σ' _ _ _ _
    z z' w w' a a' D D' c c' hD hD' ok lift lift' Z hZImpl
  have K := finishAux L.S
  have hInlEqArith : LocMes (Z ∘ Sum.inl) z 0 := Arithmetic.E.arithElimInr.1 Z _ 0 hZImpl .inl
  have hInrEqArith : LocMes (Z ∘ Sum.inr) z' 0 := Arithmetic.E.arithElimInr.1 Z _ 0 hZImpl .inr
  obtain ⟨y₁, obj₁, hObjLift_2⟩ := lift _ hInlEqArith
  obtain ⟨y₂, obj₂, hObjLift⟩ := lift' _ hInrEqArith
  have hc : (c : ℝ) + c' ≤ L.U := by exact_mod_cast ok.logLeRk
  have hc₁ : c ≤ L.U := (Nat.le_add_right c c').trans ok.logLeRk
  have hc₂ : c' ≤ L.U := (Nat.le_add_left c' c).trans ok.logLeRk
  have ht := ok.ht
  have hLow4 : L.S.SmH y₁ := finLab_2 hL obj₁ (by linarith [mulLeTop_7 hL hc₁])
  have hLow5 : L.S.SmH y₂ := finLab_2 hL obj₂ (by linarith [mulLeTop_7 hL hc₂])
  obtain ⟨hZeroSmul, hTransfer_13, hTransfer_12⟩ := transfer L.S y₁ y₂ hLow4 hLow5
  have rep : L.S.SmBd Z (inlInr_4 w w') (inlInr_5 a a') ((APF.RMA.box (y₁) (y₂)))
      (c * L.ε + c' * L.ε + L.S.algIndepEqZero) (90 * L.π) (c * L.μ₁ + c' * L.μ₁ + L.S.lamBinEntropy_2) := by
    refine K.mono (K.and (K.and hObjLift_2 hObjLift) hTransfer_12) le_rfl fun P hP hq => ?_
    obtain ⟨⟨r₁, r₂⟩, -, t, -⟩ := hq
    have r := finishAux_5 L.S P (Z ∘ Sum.inl) (Z ∘ Sum.inr) w w' a a' y₁ y₂ _ _ _ _ hP
      (fun α => hZImpl.1 _) (fun α => hZImpl.1 _) r₁ r₂ t
    rw [Sum.elim_comp_inl_inr] at r
    obtain ⟨fr, opTgt⟩ := r
    refine ⟨fr, fun E hE => opTgt E ?_⟩
    obtain ⟨u, valLtOne3⟩ := hE
    exact ⟨u, valLtOne3.trans (by linarith [hL.arithmeticOrder.1])⟩
  have evalEqZero_3 : L.S.GradedFam Z L.π := by
    intro P hP
    obtain ⟨E, u, valLtOne3⟩ := (finishAux_6 Z _ L.x hZImpl).1 L.S ok.exists_ne_zero_ne_one P hP
    exact ⟨E, u, valLtOne3.trans (spanLeW hL ok.card)⟩
  obtain ⟨g, hg⟩ := (finishAux_6 Z _ L.x hZImpl).2 ∅ (fun _ _ => 0) (fun _ => by intro _ _ _; rfl)
    (fun _ _ _ => rfl) fun _ _ _ => by simpa using (Real.exp_pos _).le
  have e : eNNRealId (fun v => v + (fun _ _ => (0 : ℤ)) v) Z = Z := by
    funext β ω
    simp [eNNRealId]
  rw [e] at hg
  have off : saMvP (submAux_21 g (eNNRealId id Z)) Z L.π := le_trans hg (maxBound_18 hL ok.card)
  have hDle : A.D ((APF.RMA.box (y₁) (y₂))) ≤ ((1 : ℝ≥0) : ℝ) * (D + D' + ((c + c' + 1 : ℕ) : ℝ) * L.h) := by
    obtain ⟨-, -, d₁⟩ := obj₁
    obtain ⟨-, -, d₂⟩ := obj₂
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [leOrGtMulNonposOfNonposOfNonnegLe hL]
  obtain ⟨hIntegrableOnGtRel_2, -, -⟩ := obj₁
  obtain ⟨hIntegrableOnGtRel, -, -⟩ := obj₂
  obtain ⟨y, hFinishInlInr_2, hFinishInlInr⟩ := finish L hL Z Z id (inlInr_4 w w') (inlInr_4 w w')
    (inlInr_5 a a') ((APF.RMA.box (y₁) (y₂))) g 1 (D + D' + ((c + c' + 1 : ℕ) : ℝ) * L.h)
    (c * L.ε + c' * L.ε + L.S.algIndepEqZero) (c * L.μ₁ + c' * L.μ₁ + L.S.lamBinEntropy_2)
    one_pos (hIntegrableOnGtRel_2.box hIntegrableOnGtRel) hDle (by rw [one_smul, NNReal.coe_one, one_mul]; exact rep) evalEqZero_3 hZImpl.1 off
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩ ok.card ok.sum
  refine ⟨y, hFinishInlInr_2, K.mono hFinishInlInr (by push_cast; linarith [addBound_132 hL hTransfer_13]) fun P _ hq => ?_⟩
  obtain ⟨fr, opTgt⟩ := hq
  exact ⟨fr, fun E hE => (opTgt E hE).trans (by push_cast; linarith [submatrixLeTrace hL])⟩
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21 DependsMes)
open Arithmetic.E.UFRep (eNNRealId)
namespace ElimLogCond_2
variable {𝒜 : Type}
/-- 逐点定义inlInr_50。 -/
def inlInr_50 (u : ℕ) (v : 𝒜 ⊕ 𝒜 → ℤ) : 𝒜 → ℤ := fun α => v (.inl α) + u * v (.inr α)
/-- 逐点验证ValFinty。 -/
theorem inlInr_73 (u : ℕ) : ValFinty (inlInr_50 (𝒜 := 𝒜) u) := by
  refine ⟨fun v v' => ?_, fun v => ⟨Sum.elim v 0, ?_⟩⟩
  · funext α
    simp only [inlInr_50, Pi.add_apply]
    ring
  · funext α
    simp [inlInr_50]
/-- 整理多项式得TopBotCond。 -/
theorem inlInrGtElim [Fintype 𝒜] {R : Type} [CommRing R] (u : ℕ) (w : 𝒜 → R) :
    TopBotCond (inlInr_50 u) (fun _ : Unit => w) fun _ : Unit => Sum.elim w fun l => u * w l := by
  refine ⟨inlInr_73 u, fun _ v => ?_⟩
  simp only [natDeg, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, inlInr_50,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  push_cast
  ring
/-- 改写后证明LocMes。 -/
theorem leOfEq {β : Type} [Fintype β] {V : β → sm16} {w : β → ℝ} {I : Finset MAI}
    (h : DependsMes V w I) : LocMes V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, valEqZero39])⟩
end ElimLogCond_2
open ElimLogCond_2 in
/-- 由多项式不等式推出CardCondCond_6。 -/
theorem finishHlift : CardCondCond_6 := by
  intro finishAux finishAux_3 finishAux_6 finishAux_10 finish A n L hL 𝒜 _ _ z z₁ w a u D c hok hu hz hlift
    Z hZImpl
  obtain ⟨-, -, -, -, -, -, -, boxMeasureEq, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    arithElimInr_2, -, -, -, hZLoc⟩ := Arithmetic.E.arithElimInr
  set z₂ : 𝒜 ⊕ 𝒜 → ℝ := Sum.elim z₁ fun α => z α - Real.log u with hz₂
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.arithAllDegreesFormLe.1
  have hpowA : (100 : ℝ) ≤ (L.U : ℝ) ^ 20 :=
    hU.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hcard : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) ≤ L.N := by exact_mod_cast hok.card
  have hexpAux : Real.exp (-L.x) ≤ Real.exp (n * L.S.memOfValuationLeOne - L.x) :=
    Real.exp_le_exp.2 (by nlinarith [hL.arithmeticOrder.2.2.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hIsProbabilityMeasureEqUnfold := hL.arithmeticOrder.2.2.1
  have hcard2 : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) = 2 * Fintype.card 𝒜 := by
    rw [Fintype.card_sum]; push_cast; ring
  have inlInr : (0 : ℝ) ≤ L.N := le_trans (Nat.cast_nonneg _) hcard
  have he0 := (Real.exp_pos (n * L.S.memOfValuationLeOne - L.x)).le
  have finsuppSingle_53 : 20 * (Fintype.card 𝒜 : ℝ) * Real.exp (-L.x) ≤ L.π := by
    have h1 : 20 * (Fintype.card 𝒜 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
    calc _ ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.memOfValuationLeOne - L.x) :=
          mul_le_mul h1 hexpAux (Real.exp_pos _).le (by positivity)
      _ ≤ L.π := hIsProbabilityMeasureEqUnfold
  have hCardEqBy_49 : 2 * (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) * Real.exp (n * L.S.memOfValuationLeOne - L.x) ≤ L.π := by
    refine le_trans ?_ hIsProbabilityMeasureEqUnfold
    exact mul_le_mul_of_nonneg_right (by nlinarith) he0
  have hJA : 0 ≤ L.J := by
    have := hL.size.1
    have : 0 ≤ L.H + L.x := by
      linarith [hL.size.2.2.1, hL.size.2.2.2, (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U)]
    nlinarith [pow_nonneg (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U) 36]
  have hh : 0 ≤ L.h := by unfold LiftData.h; positivity
  have hε : 0 ≤ L.ε := by unfold LiftData.ε; positivity
  have hμ : 0 ≤ L.μ₁ := le_trans (by positivity) hL.lamBinEntropy_2.2.2.1
  obtain ⟨V, I, -, hV⟩ := boxMeasureEq (∅ : Finset MAI) z₂
  have hVc : LocMes V z₂ 0 := leOfEq hV
  obtain ⟨y, hy, hLevelMapEqBy⟩ := hlift V hVc
  have prodMulDistribHprod := finishAux_10 V z z₁ u L.x hu (by linarith [hL.size.2.2.1, hL.size.2.2.2,
    (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U)]) hVc hz
  have happ : eNNRealId (fun v α => v (.inl α) + u * v (.inr α)) V = eNNRealId (inlInr_50 u) V := rfl
  rw [happ] at prodMulDistribHprod
  obtain ⟨g, hg⟩ := hZLoc _ Z z _ 0 prodMulDistribHprod hZImpl
  have hoff : saMvP (submAux_21 g (eNNRealId (inlInr_50 u) V)) Z L.π := by
    unfold saMvP at hg ⊢
    linarith
  have hfam : L.S.GradedFam V L.π := by
    intro P hP
    obtain ⟨E, hE⟩ := (finishAux_6 V z₂ L.x hVc).1 L.S hok.exists_ne_zero_ne_one P hP
    exact ⟨E, arithElimInr_2 _ V E _ _ hE hCardEqBy_49⟩
  have hrep : L.S.SmBd V (fun _ : Unit => Sum.elim w fun l => u * w l) ((1 : ℝ≥0) • a) y
      (1 * (c * L.ε)) (90 * L.π) (c * L.μ₁) := by
    rw [one_smul, one_mul]
    refine (finishAux L.S).mono hLevelMapEqBy le_rfl fun P hP hq => ?_
    exact (finishAux_3 L.S P V _ a y _ _ hP hq).opTgt y _ _ (by rw [dist_self, zero_add])
      (by linarith [hL.arithmeticOrder.1])
  have hD : A.D y ≤ (1 : ℝ≥0) * (D + ((c + 1 : ℕ) : ℝ) * L.h) := by
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [hy.2.2]
  obtain ⟨y', hy', hHy_5⟩ :=
    finish L hL V Z (inlInr_50 u) _ (fun _ : Unit => w) a y g 1 _ _ _ one_pos
    hy.1 hD hrep hfam (fun α => hVc.1 α) hoff (inlInrGtElim u w)
    (by have := hok.card; rw [Fintype.card_sum] at this; omega) hok.sum
  refine ⟨y', hy', (finishAux L.S).mono hHy_5 ?_ fun P hP hq => ?_⟩
  · push_cast
    nlinarith
  · refine (finishAux_3 L.S P Z _ a y' _ _ hP hq).opTgt y' _ _ ?_ le_rfl
    rw [dist_self, zero_add]
    push_cast
    linarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open NumberField Module Arithmetic.modularCard
variable {F : Type} [Field F] [NumberField F]
/-- 由discr推出logRootDiscriminant非负。 -/
private theorem valueNonneg_48 : 0 ≤ logRootDiscriminant F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)
/-- 由多项式不等式推出对数的上界。 -/
private theorem logBound_462 : 4 * (1 + Real.log (finrank ℚ F)) ^ 2 ≤ logFinrank_2 F := by
  have := valueNonneg_48 (F := F)
  unfold logFinrank_2
  nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
/-- 由positivity推出logFinrank_2非负。 -/
private theorem valueNonneg_211 : 0 ≤ logFinrank_2 F :=
  le_trans (by positivity) (logBound_462 (F := F))
/-- 由整数约束推出幂的上界。 -/
private theorem clogLeMul (d : ℕ) (hd : 0 < d) : 2 ^ Nat.clog 2 (d + 1) ≤ 4 * d := by
  have h := Nat.pow_pred_clog_lt_self 2 (x := d + 1) (by omega)
  have hr : 0 < Nat.clog 2 (d + 1) := Nat.clog_pos (by norm_num) (by omega)
  obtain ⟨t, ht⟩ : ∃ t, Nat.clog 2 (d + 1) = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hr).symm⟩
  rw [ht, pow_succ]
  rw [ht] at h
  change 2 ^ t < d + 1 at h
  omega
/-- 化简后证明所需的e存在。 -/
private theorem emptyEq_7 {d r : ℕ} (h : d + 1 ≤ 2 ^ r) :
    ∃ e : Option (Fin d) ↪ Finset (Fin r), e none = ∅ := by
  classical
  obtain ⟨e₀⟩ : Nonempty (Option (Fin d) ↪ Finset (Fin r)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨e₀.trans (Equiv.swap (e₀ none) ∅).toEmbedding, by simp⟩
/-- 化简后证明localHeight为零。 -/
private theorem valueEqZero_330 : localHeight (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  simp [localHeight, h]
/-- 化简后证明localHeight为零。 -/
private theorem valueEqZero_390 : localHeight (0 : 𝓞 F) = 0 := by
  have h : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  simp [localHeight, h]
/-- 改写后证明共轭绝对值的上界。 -/
private theorem houseLeExp (x : 𝓞 F) : house (x : F) ≤ Real.exp (localHeight x) := by
  rw [localHeight, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _
/-- 由多项式不等式推出localHeight的上界。 -/
private theorem oneLeExpExpLe {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)} (hω : BasisFinrankHouseGramSchmidtData F ω)
    (j : Fin (finrank ℚ F)) : localHeight (ω j) ≤ logFinrank_2 F := by
  have hS : 1 ≤ expLog F := Real.one_le_exp (by positivity)
  have hD : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp valueNonneg_48
  calc localHeight (ω j) ≤ Real.log (expLog F * Real.exp (logRootDiscriminant F)) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
          (max_le (one_le_mul_of_one_le_of_one_le hS hD) (hω.normLeHeight j))
    _ = 4 * (1 + Real.log (finrank ℚ F)) ^ 2 + logRootDiscriminant F := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, expLog, Real.log_exp]
    _ ≤ logFinrank_2 F := by
        unfold logFinrank_2
        nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
/-- 分情形证明TypCondCond。 -/
theorem basisFinrank_2 : TypCondCond := by
  intro basis F _ _
  classical
  obtain ⟨ω, hω⟩ := basis F
  have hd0Aux : 0 < finrank ℚ F := finrank_pos
  obtain ⟨e, he⟩ := emptyEq_7 (d := finrank ℚ F) (r := Nat.clog 2 (finrank ℚ F + 1))
    (Nat.le_pow_clog (by norm_num) _)
  let m : Option (Fin (finrank ℚ F)) → 𝓞 F := fun o => o.elim 1 fun j => ω j
  refine ⟨⟨Nat.clog 2 (finrank ℚ F + 1), clogLeMul _ hd0Aux, Function.extend e m 0, ?_, ?_, ?_⟩⟩
  · rw [← he, e.injective.extend_apply]
    rfl
  · intro I
    by_cases h : ∃ o, e o = I
    · obtain ⟨o, rfl⟩ := h
      rw [e.injective.extend_apply]
      cases o with
      | none => exact valueEqZero_330.trans_le valueNonneg_211
      | some j => exact oneLeExpExpLe hω j
    · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, valueEqZero_390]
      exact valueNonneg_211
  · intro x
    let c : Option (Fin (finrank ℚ F)) → ℤ := fun o => o.elim 0 fun j => ω.repr x j
    refine ⟨Function.extend e c 0, ?_, ?_, ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map,
        Fintype.sum_option]
      · simp only [e.injective.extend_apply, c, m, Option.elim, Int.cast_zero, zero_mul, zero_add]
        conv_lhs => rw [← ω.sum_repr x]
        simp [zsmul_eq_mul]
      · intro I _ hI
        have h : ¬∃ o, e o = I := fun ⟨o, ho⟩ => hI (Finset.mem_map.2 ⟨o, Finset.mem_univ _, ho⟩)
        rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, Int.cast_zero, zero_mul]
    · rintro rfl
      funext I
      by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        cases o <;> simp [c]
      · rw [Function.extend_apply' _ _ _ h]
    · intro I
      have hpos : 0 ≤ Real.exp (logFinrank_2 F + localHeight x) := (Real.exp_pos _).le
      by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        cases o with
        | none => simpa [c] using hpos
        | some j =>
          have hS : expLog F ≤ Real.exp (logFinrank_2 F) :=
            Real.exp_le_exp.2 logBound_462
          calc |((ω.repr x j : ℤ) : ℝ)| ≤ expLog F * house (x : F) := hω.hReprLeExpLog x j
            _ ≤ Real.exp (logFinrank_2 F) * Real.exp (localHeight x) :=
              mul_le_mul hS (houseLeExp x) (house_nonneg _) (Real.exp_pos _).le
            _ = Real.exp (logFinrank_2 F + localHeight x) := (Real.exp_add _ _).symm
      · rw [Function.extend_apply' _ _ _ h]
        simpa using hpos
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M42436 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace InjectiveSupportMonomialCond
/-- 化简后证明PrimesMass.exMvIdeal为一。 -/
theorem detEqOne_9 (N : ℤ) : (PrimesMass.exMvIdeal N).det = 1 := by
  simp [PrimesMass.exMvIdeal, Matrix.det_fin_two_of]
/-- 改写后证明maxAbs的上界。 -/
theorem hBoundAux_2 {N : ℤ} {H : ℕ} (hN : |N| ≤ H) (hH : 1 ≤ H) :
    maxAbs (PrimesMass.exMvIdeal N) ≤ H := by
  unfold maxAbs
  refine Finset.sup_le fun p _ => ?_
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [PrimesMass.exMvIdeal]
  all_goals first | exact hH | (rw [Int.abs_eq_natAbs] at hN; exact_mod_cast hN)
/-- 化简后证明乘积不等。 -/
theorem pairwiseNeMul {F : Type} [Field F] [CharZero F] {k : ℕ} {N : Fin k → ℤ}
    (hN : Function.Injective N) :
    Pairwise fun v w => matZ F (PrimesMass.exMvIdeal (N v)) 0 0 * matZ F
        (PrimesMass.exMvIdeal (N w)) 0 1 ≠
      matZ F (PrimesMass.exMvIdeal (N v)) 0 1 * matZ F (PrimesMass.exMvIdeal (N w)) 0 0 := by
  intro v w hvw h
  simp [PrimesMass.exMvIdeal, matZ] at h
  exact hvw (hN h).symm
end InjectiveSupportMonomialCond
open InjectiveSupportMonomialCond in
/-- 改写后证明该结论。 -/
theorem detCastDet : InjectiveSupportMonomialCond := by
  intro A k R H N z hN hle hH hz
  exact ⟨{ E := { g := fun v => matZ A.F (PrimesMass.exMvIdeal (N v))
                  det := fun v => by rw [← Int.cast_det, detEqOne_9, Int.cast_one]; exact one_ne_zero
                  pairwise_point_ne := pairwiseNeMul hN
                  z := z
                  R := fun _ => R
                  int := fun v => (hz v).2
                  exIsFac := fun v => PrimesMass.exMvIdeal (N v)
                  cast := fun _ => rfl
                  one := fun v => detEqOne_9 (N v)
                  fin := fun v => (hz v).1
                  H := H
                  bound := fun v => hBoundAux_2 (hle v) hH }
           exIsFac := fun _ => rfl
           lab := fun _ => rfl
           range := fun _ => rfl
           diteEqLeftConstEq := rfl
           inj := hN
           le := hle }⟩
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam APF.BinFm
namespace RangeMatrixCond
/-- 改写后证明属于Set.Ioc。 -/
theorem iocIffSub {R j : ℕ} {a : ℝ} : a ∈ Set.Ioc ((R : ℝ) - j - 1) (R - j) ↔ ⌈a⌉ =
    (R : ℤ) - j := by
  rw [Int.ceil_eq_iff, Set.mem_Ioc]
  push_cast
  rfl
/-- 分情形证明A.idlEqP恒等式。 -/
theorem stepEqRange_2 (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) {p : A.F × A.F} (hp : E.saMvP p) (a : ℝ) :
    A.idlEqP ((E.rHBd p).step a) = ∑ j ∈ Finset.range (2 * E.sumR),
      (Set.Ioc ((E.sumR : ℝ) - j - 1) (E.sumR - j)).indicator
        (fun _ => A.idlEqP ((E.sections (j + 1)).map (monomialRow p (j + 1)))) a := by
  rw [E.stepEqComapNe hp]
  simp only [Set.indicator_apply, iocIffSub]
  have hidx : E.sectionAt a = ((E.sumR : ℤ) - ⌈a⌉ + 1).toNat := rfl
  generalize E.sectionAt a = e at hidx ⊢
  by_cases h1 : (E.sumR : ℤ) < ⌈a⌉
  · obtain rfl : e = 0 := by omega
    rw [Finset.sum_eq_zero fun j _ => ite_eq_right (by omega), SMS.Sub.sId2 (E.sections 0) ⊥,
        SMS.Sub.subEqBot2,
      A.degEqZero]
  by_cases h2 : ⌈a⌉ ≤ -(E.sumR : ℤ)
  · rw [Finset.sum_eq_zero fun j hj => ite_eq_right (by simp at hj; omega),
        E.top12 hp (by omega), A.degEqZero2]
  · obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    rw [Finset.sum_eq_single_of_mem j (by simp; omega) fun i _ hi => ite_eq_right (by omega),
        ite_eq_left (by omega)]
end RangeMatrixCond
open RangeMatrixCond in
/-- 逐点验证RangeMatrixCond。 -/
theorem integralFinsetSumIntegrable : RangeMatrixCond := by
  intro A k E p hp
  rw [SmMask.D, funext (stepEqRange_2 A E hp), integral_finsetSum _ fun j _ =>
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
  rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc, smul_eq_mul]
  norm_num
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
end
end
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
open APF Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
/-- 由线性关系推出SubDegCond_2。 -/
theorem submSystemSub_10 : SubDegCond_2 := by
  intro A S
  rw [SMS.Sub.sId2 S ⊥]
  have hsum : A.dg.deg (⊥ : A.M.Sub (Unit ⊕ Fin 0)) =
      A.dg.deg (⊥ : A.M.Sub Unit) + A.dg.deg (⊥ : A.M.Sub (Fin 0)) := by
    rw [← A.dg.directSum ⊥ ⊥ (SMS.GeneratedBy.bot _) (SMS.GeneratedBy.bot _), SMS.Sub.subEqBot12]
  have permAux_11 : A.dg.deg (⊥ : A.M.Sub (Unit ⊕ Fin 0)) = A.dg.deg (⊥ : A.M.Sub Unit) := by
    rw [← A.dg.reindex (Equiv.sumEmpty Unit (Fin 0)).symm ⊥ (SMS.GeneratedBy.bot _), SMS.Sub.subEqBot2]
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam APF.BinFm Polynomial
namespace DegLogCond
variable {K : Type} [Field K]
/-- 逐点定义toFunTail。 -/
def toFunTail (e : ℕ) : Fin (e + 1) ≃ Unit ⊕ Fin e where
  toFun i := Fin.cases (Sum.inl ()) Sum.inr i
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv x := by rcases x with _ | j <;> simp
/-- 用外延性验证乘积为一。 -/
theorem matrixEqOne_82 (e : ℕ) : reindexMat K (toFunTail e).symm * reindexMat K
    (toFunTail e) = 1 := by
  ext i j
  simp [Matrix.mul_apply, reindexMat, Matrix.one_apply, eq_comm]
/-- 用外延性验证乘积为一。 -/
theorem matrixEqOne_41 (e : ℕ) : reindexMat K (toFunTail e) * reindexMat K
    (toFunTail e).symm = 1 := by
  ext i j
  simp [Matrix.mul_apply, reindexMat, Matrix.one_apply, eq_comm]
/-- 用外延性验证乘积恒等式。 -/
theorem matrixEqSupportMonomial_3 (e : ℕ) :
    matZ K (projLeftMat Unit (Fin e)) * reindexMat K (toFunTail e) = monomialRow ((0 : K), 1) (e + 1) := by
  ext u i
  cases i using Fin.cases <;> simp [Matrix.mul_apply, projLeftMat, reindexMat, toFunTail, monomialRow, matZ]
/-- 用外延性验证乘积恒等式。 -/
theorem matrixEqSupportMonomial (e : ℕ) :
    reindexMat K (toFunTail e).symm * matZ K (inclRightMat Unit (Fin e)) = linMat (1 : K) 0 e := by
  ext i j
  simp [Matrix.mul_apply, inclRightMat, reindexMat, toFunTail, linMat, matZ, Fin.ext_iff, eq_comm]
  split_ifs <;> simp_all
/-- 化简后证明symMat恒等式。 -/
theorem matrixEqCoeff_4 (a : K) (n : ℕ) (i j : Fin n) :
    symMat (matrixAux_261 a) n i j = ((X + C a) ^ (j : ℕ)).coeff i := by
  simp [symMat, rowPoly, matrixAux_261]
/-- 用外延性验证乘积为一。 -/
theorem matrixEqOne_56 (a : K) (n : ℕ) :
    symMat (matrixAux_261 a) n * symMat (matrixAux_261 (-a)) n = 1 := by
  rw [← matE16, ← matEqOne3 n]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixAux_261]
/-- 化简后证明乘积为一。 -/
theorem matrixEqOne_77 (a : K) (n : ℕ) :
    symMat (matrixAux_261 (-a)) n * symMat (matrixAux_261 a) n = 1 := by
  simpa using matrixEqOne_56 (-a) n
/-- 用外延性验证乘积恒等式。 -/
theorem add104 (a : K) (e : ℕ) :
    symMat (matrixAux_261 a) (e + 1) * linMat (1 : K) 0 e = linMat 1 a e * symMat (matrixAux_261 a) e := by
  ext i j
  have hdegAux : ((X + C a) ^ (j : ℕ)).natDegree < e := by
    rw [natDegree_pow, natDegree_X_add_C]
    simp
  have lhs : (symMat (matrixAux_261 a) (e + 1) * linMat (1 : K) 0 e) i j =
      ((X + C a) ^ ((j : ℕ) + 1)).coeff i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j.succ]
    · simp [matrixEqCoeff_4, linMat]
    · intro k _ hk
      have : (k : ℕ) ≠ j + 1 := fun h => hk (Fin.ext (by simpa using h))
      simp [linMat, this]
    · simp
  rw [lhs, pow_succ', Matrix.mul_apply]
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' ((X + C a) ^ (j : ℕ)) hdegAux, Finset.mul_sum,
                finsetSum_coeff]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [matrixEqCoeff_4, mat30, polyMat, mul_left_comm, coeff_C_mul, mul_comm]
  simp
end DegLogCond
open DegLogCond
/-- 用外延性验证DegLogCond。 -/
theorem matrixFinCases : DegLogCond := by
  intro A k E s hs e
  have hσ : ∀ n, mvPolyFractionRing (symMat (matrixAux_261 s) n) = symMat (matrixAux_261 (s : A.F)) n := by
    intro n
    rw [mvPolyFractionRing, mat35]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrixAux_261]
  have hSubmSystemEq_6 : ∀ n, A.B.toGsGeo.StepGen (E.sections n) :=
      fun n => (E.submSys2 (fun v => (E.fin v).2) n n).2
  have hAddEqSubmSystem : A.B.toGsGeo.StepGen (subAux_80 E s (e + 1)) := SMS.GeneratedBy.map _ (hSubmSystemEq_6 _)
  have hMatrixEq_99 : A.B.toGsGeo.StepGen ((subAux_80 E s (e + 1)).map (reindexMat A.F (toFunTail e))) :=
    SMS.GeneratedBy.map _ hAddEqSubmSystem
  have hCutEqMin := A.dg.cut _ hMatrixEq_99
  have hreCore := A.dg.reindex (toFunTail e) _ hAddEqSubmSystem
  have hUnfoldE : 0 ≤ A.B.globalDefect (projLeftMat Unit (Fin e))
      ((subAux_80 E s (e + 1)).map (reindexMat A.F (toFunTail e))) :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have himageA : ((subAux_80 E s (e + 1)).map (reindexMat A.F (toFunTail e))).map
      (matZ A.F (projLeftMat Unit (Fin e))) =
      (E.sections (e + 1)).map (monomialRow ((s : A.F), 1) (e + 1)) := by
    rw [subAux_80, hσ, SMS.Sub.hIdL, SMS.Sub.hIdL, matrixEqSupportMonomial_3, mat38]
    simp [matrixAux_261]
  have hoff : E.saMvP (-(s : A.F), -1) := by
    refine ⟨fun h => by simpa using congrArg Prod.snd h, fun v => ?_⟩
    have h := hs.2 v
    simp only [BinFm.Data.degNeEval] at h ⊢
    intro h'
    exact h (by linear_combination -h')
  have hflatA : ((subAux_80 E s (e + 1)).map (reindexMat A.F (toFunTail e))).comap
      (matZ A.F (inclRightMat Unit (Fin e))) =
      subAux_80 E s e := by
    rw [SMS.Sub.comapSmE (matrixEqOne_41 e) (matrixEqOne_82 e), SMS.Sub.comapEqV,
      matrixEqSupportMonomial, subAux_80, subAux_80, hσ, hσ,
      SMS.Sub.comapSmE (matrixEqOne_56 _ _) (matrixEqOne_77 _ _),
      SMS.Sub.comapSmE (matrixEqOne_56 _ _) (matrixEqOne_77 _ _),
      SMS.Sub.comapEqV, add104, ← SMS.Sub.comapEqV, BinFm.Data.comapSmId5 _ hoff]
  have hcard : ((Fintype.card (Unit ⊕ Fin e) : ℕ) : ℝ) = e + 1 := by simp [add_comm]
  rw [hreCore, himageA, hflatA, hcard] at hCutEqMin
  unfold SmMask.idlEqP
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
open APF NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam APF.BinFm
namespace SubDegCond_3
variable {F : Type} [Field F] [NumberField F]
/-- 用外延性验证乘积为一。 -/
theorem mulEqOne_77 {R : Type} [CommRing R] (s : R) : matrixAux_261 s * matrixAux_261 (-s) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixAux_261, Matrix.mul_apply, Fin.sum_univ_two]
/-- 改写后证明Function.Injective。 -/
theorem injectiveMulVec_8 {R : Type} [CommRing R] (s : R) (e : ℕ) :
    Function.Injective (symMat (matrixAux_261 s) e).mulVec := by
  have h : symMat (matrixAux_261 (-s)) e * symMat (matrixAux_261 s) e = 1 := by
    rw [← matE16, mulEqOne_77, matEqOne3]
  intro v w hvw
  have := congrArg (symMat (matrixAux_261 (-s)) e).mulVec hvw
  simpa only [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] using this
/-- 借助单调性证明共轭绝对值的上界。 -/
theorem houseBound_32 (s : 𝓞 F) (p n q : ℕ) :
    house (((s ^ p * (n : 𝓞 F) * 1 ^ q : 𝓞 F)) : F) ≤ n * house (s : F) ^ p := by
  have : ((s ^ p * (n : 𝓞 F) * 1 ^ q : 𝓞 F) : F) = (n : F) * (s : F) ^ p := by
    push_cast
    ring
  rw [this, house_nat_mul]
  gcongr
  exact (house_pow _ _).le
/-- 由线性关系推出localHeight的上界。 -/
theorem logBound_357 (s : 𝓞 F) (e : ℕ) (k i : Fin e) :
    localHeight (symMat (matrixAux_261 s) e k i) ≤ e * (Real.log 2 + localHeight s) := by
  set m : ℝ := max 1 (house (s : F)) with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have hNormLeX : symMat (matrixAux_261 s) e k i =
      s ^ ((i : ℕ) - k) * ((i : ℕ).choose k : 𝓞 F) * 1 ^ (e - 1 - i) :=
    FromColsSubTh.matEqPow7 s 1 k i
  have hch : ((i : ℕ).choose k : ℝ) ≤ 2 ^ e := by
    have h1 := Nat.choose_le_two_pow (i : ℕ) k
    have h2 : 2 ^ (i : ℕ) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) i.2.le
    exact_mod_cast h1.trans h2
  have hpowA : house (s : F) ^ ((i : ℕ) - k) ≤ m ^ e :=
    (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ hm1 (by omega))
  have hB : 1 ≤ 2 ^ e * m ^ e := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ hm1)
  have hle : max 1 (house ((symMat (matrixAux_261 s) e k i : 𝓞 F) : F)) ≤ 2 ^ e * m ^ e := by
    refine max_le hB ?_
    rw [hNormLeX]
    refine (houseBound_32 s _ _ _).trans ?_
    exact mul_le_mul hch hpowA (pow_nonneg (house_nonneg _) _) (by positivity)
  have diffExp := Real.log_le_log (by positivity) hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at diffExp
  unfold localHeight
  rw [← hm]
  linarith
end SubDegCond_3
/-- 由hS推出SubDegCond_3。 -/
theorem logLogBound : SubDegCond_3 := by
  intro A s e S hS
  have h := A.dg.matrixSub_7 (symMat (matrixAux_261 s) e) S (e * (Real.log 2 + localHeight s)) hS
    (SubDegCond_3.injectiveMulVec_8 s e) (SubDegCond_3.logBound_357 s e)
  rwa [Fintype.card_fin] at h
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
open APF Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace MatrixSubCond_5
/-- 用外延性验证matZ恒等式。 -/
theorem matrixEq_379 (K : Type) [Field K] (ι κ : Type) [DecidableEq ι] :
    matZ K (projLeftMat ι κ) = Matrix.fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K) := by
  ext i (j | j) <;> simp [projLeftMat, Matrix.one_apply, eq_comm]
/-- 由线性关系推出对数的上界。 -/
theorem logBd161 (m : ℕ) : m * Real.log 2 ≤ lamBinEnt m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [lamBinEnt]
  · refine mul_le_mul_of_nonneg_left (Real.log_le_log two_pos ?_) (Nat.cast_nonneg m)
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
    linarith
end MatrixSubCond_5
open MatrixSubCond_5 in
/-- 由线性关系推出MatrixSubCond_5。 -/
theorem submSystemInf_2 : MatrixSubCond_5 := by
  intro A ι κ _ _ _ _ t Λ hΛ
  set X := RedEmptyLeft.evalNeEqSm (matZ A.F t) Λ
  have hX : A.B.toGsGeo.StepGen X :=
    SMS.GeneratedBy.inf (SMS.GeneratedBy.dirSubmodules (SMS.GeneratedBy.top ι) hΛ) (SMS.GeneratedBy.comap _ (SMS.GeneratedBy.bot κ))
  have cut := A.dg.cut X hX
  have hmapAux : X.map (matZ A.F (projLeftMat ι κ)) = Λ.comap (matZ A.F t) := by
    rw [matrixEq_379]; exact RedEmptyLeft.fromEqSm _ _
  have hbot : A.dg.deg (X.comap (matZ A.F (inclRightMat ι κ)) : A.M.Sub κ) ≤ 0 :=
    A.dg.nonpos _ (SMS.GeneratedBy.comap _ hX)
  have hUnfoldE : 0 ≤ A.B.globalDefect (projLeftMat ι κ) X :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
        ENNReal.toReal_nonneg
  have hmgCore := logBd161 (Fintype.card ι + Fintype.card κ)
  rw [hmapAux, Fintype.card_sum] at cut
  push_cast at hmgCore cut
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
end
end
end
