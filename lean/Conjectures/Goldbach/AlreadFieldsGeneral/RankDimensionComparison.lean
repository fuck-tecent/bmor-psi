import Conjectures.Goldbach.AlreadFieldsGeneral.BoundedFiltrationIntegrals
import Conjectures.Goldbach.AlreadFieldsGeneral.RandomIntegerVariables
import Conjectures.Goldbach.AlreadFieldsGeneral.RingOfIntegersGenerators6
import Conjectures.Goldbach.AlreadFieldsGeneral.RingOfIntegersGenerators8
import Conjectures.Goldbach.AlreadFieldsGeneral.RingOfIntegersGenerators9
import Conjectures.Goldbach.AlreadFieldsGeneral.WittCellGeometry
import Conjectures.Goldbach.AlreadFieldsGeneral.WordMatrices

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

/- P.M07047 -/
/- 分析整数随机变量在平移和取模下的分布。 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits
/-- 取sm16为MSS → ℤ。 -/
abbrev sm16 := MSS → ℤ
variable {σ τ : Type} [Fintype σ] [Fintype τ]
/-- 逐点定义castGtNeSec。 -/
def castGtNeSec (Z : σ → sm16) : Measure (σ → ℤ) := prodMes.map fun ω α => Z α ω
/-- 要求Loc等条件同时成立。 -/
def LocMes (Z : σ → sm16) (z : σ → ℝ) (π : ℝ) : Prop :=
  (∀ α, Loc (Z α)) ∧ fderivEqAdd (castGtNeSec Z) (Measure.pi fun α => mes4 (z α)) ≤ π
/-- 要求Loc等条件同时成立。 -/
def SizedCore (X : sm16) (x π : ℝ) : Prop := Loc X ∧ fderivEqAdd (prodMes.map X) (mes4 x) ≤ π
/-- 要求degMinpoly的上界。 -/
def saMvP (Z Z' : σ → sm16) (π : ℝ) : Prop := eventProb (fun ω => ∃ α, Z α ω ≠ Z' α ω) ≤ π
/-- 要求fderivEqAdd的上界。 -/
def MesEquiv (Z : σ → sm16) (Q : σ → ℕ) (π : ℝ) : Prop :=
  fderivEqAdd (prodMes.map fun ω α => Z α ω % (Q α : ℤ)) (Measure.pi fun α => mesAux6 (Q α : ℤ)) ≤ π
/-- 逐点定义submAux_21。 -/
def submAux_21 (g : sgEquiv) (Z : σ → sm16) : σ → sm16 := fun α => moveVar g (Z α)
/-- 逐点定义sm42。 -/
def sm42 [DecidableEq σ] (Z : σ → sm16) (α γ : σ) (β χ : ℤ) : σ → sm16 :=
  Function.update Z α fun ω => β * Z α ω + χ * Z γ ω
/-- 要求DependsOn等条件同时成立。 -/
def DependsMes (V : τ → sm16) (w : τ → ℝ) (I' : Finset MAI) : Prop :=
  (∀ β, DependsOn (V β) (I' : Set MAI)) ∧ castGtNeSec V = Measure.pi fun β => mes4 (w β)
/-- 要求LocU等条件同时成立。 -/
def ZModCond [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16) (E : σ → MSS → ZMod q) (p : ℝ) : Prop :=
  LocU (fun ω α => E α ω) ∧ eventProb (fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤ p
end Arithmetic.E
end
end

/- P.M30928 -/
/- 比较高斯几何中的秩和维特坐标空间的维数比。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo.ProbabilityMin
open FMS SMS
section CMS
variable {K : Type} [Field K] {M : FMS.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 验证GaloisConnection。 -/
theorem galoisConnectionSub_3 (t : Matrix κ ι M.toSMS.saEnd) :
    GaloisConnection (Sub.sub34 t : M.Sub ι → M.Sub κ) (Sub.sub53 t) :=
  fun _ _ => Submodule.map_le_iff_le_comap
/-- 改写后证明秩的上界。 -/
theorem subBound_40 (f : M.toSMS.saEnd) {A F : M.Sub ι} (h : F ≤ Sub.sub18 f ⊥) :
    rank (A.sub3 f : M.Sub ι) + rank F ≤ rank (A ⊔ F) := by
  rw [sub6 f (A ⊔ F)]
  exact add_le_add (strictrank.monotone ((Sub.galConnectionSub f).monotone_l le_sup_left))
    (strictrank.monotone (le_inf le_sup_right h))
/-- 改写后证明秩恒等式。 -/
theorem subEq_41 (t : Matrix κ ι M.toSMS.saEnd) (A : M.Sub ι) (B : M.Sub κ) :
    rank (A.sub34 t ⊔ B : M.Sub κ) - rank B = rank A - rank (A ⊓ B.sub53 t) := by
  have h := congrArg ENNReal.toReal (M.rel26 t A B)
  rw [rel4, rel4, RLat.rel, RLat.rel, inf_eq_right.2 le_sup_right] at h
  exact h
/-- 逐点验证U.sub3的上界。 -/
theorem singleSubLe (t : Matrix Unit ι M.toSMS.saEnd) (U : M.Sub Unit) (i : ι) :
    U.sub3 (t () i) ≤ (U.pow ι).sub34 t := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨Pi.single i (x ()), Sub.evalSm3.2 fun k => ?_, funext fun _ => ?_⟩
  · rcases eq_or_ne k i with rfl | hk
    · simpa using hx
    · rw [Pi.single_eq_of_ne hk]
      exact U.1.zero_mem
  · rw [sum15, Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk, map_zero]) (by simp),
      Pi.single_eq_same]
    rfl
end CMS
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : ResidueParameter dep) (t : WCP.inrE dep → ℕ)
/-- 由Sub.mul15推出S.oneLeVal恒等式。 -/
theorem subEq_155 (f : S.m.N.toSMS.saEnd) :
    (S.oneLeVal t).sub3 f = Sub.sub3 (f * S.m.a.G.degMinpoly (S.intBd t)) ⊤ := (Sub.mul15 _ _ _).symm
/-- 由线性关系推出基数的上界。 -/
theorem subLeMvPoly {a : WCP.ProjH dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.submAux_35) :
    rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap) ≤
      rank (((S.oneLeVal t).sub3 (S.h.ϱ (MvPolynomial.monomial a 1))).sub3 (S.m.a.G.degMinpoly (S.intBd (t + a)))) := by
  rw [← Sub.mul15, subEq_155, S.integralBoundEqMvPoly, ← subEq_155]
  have h₁ := sub6 (S.h.μ (MvPolynomial.monomial a 1)) (S.oneLeVal t)
  have h₂ := strictrank.monotone (inf_le_inf_left (S.oneLeVal t) (S.subBound_14 h))
  linarith
/-- 用归纳法证明基数的上界。 -/
theorem cardLeSup (𝒜 : Finset (WCP.ProjH dep)) (h : ∀ a ∈ 𝒜, ∀ β, a β ≤ S.p ^ β.1.2 * S.submAux_35) :
    𝒜.card * (rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap)) ≤
      rank (𝒜.sup fun a => (S.oneLeVal t).sub3 (S.h.ϱ (MvPolynomial.monomial a 1))) := by
  classical
  induction 𝒜 using Finset.induction_on_min_value (WCP.affHt (dep := dep) S.p) with
  | empty => simp [FMS.rank_bot]
  | insert a s hasAux hminAux ih =>
    have kill : (s.sup fun a' => (S.oneLeVal t).sub3 (S.h.ϱ (MvPolynomial.monomial a' 1))) ≤
        Sub.sub18 (S.m.a.G.degMinpoly (S.intBd (t + a))) ⊥ := Finset.sup_le fun a' ha' => (Sub.galConnectionSub _ _ _).1 <| by
      rw [← Sub.mul15, subEq_155, S.integralBoundEqZero_3 (ne_of_mem_of_not_mem ha' hasAux) (hminAux a' ha'), Sub.botE]
    have h₁ := subBound_40 (A := (S.oneLeVal t).sub3 (S.h.ϱ (MvPolynomial.monomial a 1))) _ kill
    have h₂ := subLeMvPoly S t (h a (Finset.mem_insert_self a s))
    have h₃ := ih fun a' ha' => h a' (Finset.mem_insert_of_mem ha')
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hasAux, Nat.cast_succ]
    linarith
/-- 由线性关系推出S.oneLeVal的上界。 -/
theorem mvPolyLeComap (ht : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ) {a : WCP.ProjH dep}
    (ha : WCP.finsuppWt S.p 1 a < S.P.N - 4 * Fintype.card (WCP.inrE dep) * S.P.Δ) :
    (S.oneLeVal t).sub3 (S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.a.G.midFldGt {d | ∑ β, S.comapA d β < S.P.N - 2 * Fintype.card (WCP.inrE dep)} := by
  refine (S.mvPolyLeDep a t).trans (S.m.a.G.sSubLe ?_)
  rintro d ⟨s, hs, hd⟩ -
  have one : ∀ β, S.comapA d β ≤ s β / (S.p : ℝ) ^ β.1.2 + (3 * S.P.Δ + 1) := fun β => by
    have h₁ := (S.toCMemIntegralBound.1 hd β).2
    have h₂ : 1 / (S.p : ℝ) ^ β.1.2 ≤ 1 := div_le_self zero_le_one (oneLeLam S β)
    rw [Pi.add_apply, Nat.cast_add, add_div, add_div] at h₁
    linarith [ht β]
  have sum := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_add_distrib, ← sum100, hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at sum
  have hb : (Fintype.card (WCP.inrE dep) : ℝ) * 8 ≤ Fintype.card (WCP.inrE dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left S.factorialBoundValuePosLe (Nat.cast_nonneg _)
  have hb0Aux : (0 : ℝ) ≤ Fintype.card (WCP.inrE dep) := Nat.cast_nonneg _
  rw [Set.mem_setOf_eq]
  linarith
/-- 由线性关系推出基数的上界。 -/
theorem ptsLeMatrixDep (ht : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ) :
    (pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) 0 0 (S.P.N - 4 * Fintype.card (WCP.inrE dep) * S.P.Δ)).ncard *
        (rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap)) + rank (S.m.lift (S.X.psIdl S.P)) ≤
      rank (((S.oneLeVal t).pow _).sub34 S.matDep2 ⊔ S.m.lift (S.X.psIdl S.P) : S.m.N.Sub Unit) := by
  have fin := pts_2 (oneLeLam S) 0 0 (S.P.N - 4 * Fintype.card (WCP.inrE dep) * S.P.Δ)
  have cardBd2 : 0 ≤ 4 * Fintype.card (WCP.inrE dep) * S.P.Δ := by have := S.factorialBoundValuePosLe; positivity
  have small : ∀ a ∈ fin.toFinset, ∀ β, a β ≤ S.p ^ β.1.2 * S.submAux_35 := fun a ha β => by
    have h₁ := (singleLeSumMemUnivMem _ _ _ _ (fin.mem_toFinset.1 ha) β).2
    rw [div_le_iff₀' (zero_lt_one.trans_le (oneLeLam S β))] at h₁
    have h₂ : S.P.N - 4 * Fintype.card (WCP.inrE dep) * S.P.Δ ≤ S.submAux_35 := (sub_le_self _ cardBd2).trans (Nat.le_ceil _)
    exact_mod_cast h₁.trans (mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans (oneLeLam S β)))
  have lead := cardLeSup S t _ small
  set F := fin.toFinset.sup fun a => (S.oneLeVal t).sub3 (S.h.ϱ (MvPolynomial.monomial a 1))
  have inside : F ≤ ((S.oneLeVal t).pow _).sub34 S.matDep2 := Finset.sup_le fun a ha =>
    singleSubLe S.matDep2 _ ⟨a, (ptsIff.1 (fin.mem_toFinset.1 ha)).trans_le (by linarith)⟩
  have opTgt := Finset.sup_le fun a ha => mvPolyLeComap S t ht (ptsIff.1 (fin.mem_toFinset.1 ha))
  have mat15 : F ⊓ S.m.lift (S.X.psIdl S.P) = ⊥ := bot_unique <| by
    refine (inf_le_inf opTgt S.liftLeCard_2).trans ?_
    rw [← SASupp.inter3, ← S.m.a.G.emptyEqBot]
    exact S.m.a.G.sSubLe fun d hd _ => lt_irrefl _ (lt_of_lt_of_le (α := ℝ) hd.1 hd.2)
  have add := rankinf F (S.m.lift (S.X.psIdl S.P))
  have mono := strictrank.monotone (sup_le_sup_right inside (S.m.lift (S.X.psIdl S.P)))
  rw [mat15, FMS.rank_bot] at add
  rw [Set.ncard_eq_toFinset_card _ fin]
  linarith
end APF.PPM.WittGeo.ProbabilityMin
end
end

/- P.M69628 -/
/- 比较高斯几何中的秩和维特坐标空间的维数比。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
namespace ResidueParameter
variable (S : ResidueParameter dep) (t : WCP.inrE dep → ℕ)
/-- 改写后证明交恒等式。 -/
theorem liftInfMatrixDepEq (Z : S.Ω.Sub Unit) {Z' : S.Ω.Sub Unit} (h : S.X.psIdl S.P ≤ Z') :
    S.existsAlgebraicIndepOnInjective t (Z ⊓ Z') = S.existsAlgebraicIndepOnInjective t Z ⊓ S.existsAlgebraicIndepOnInjective t Z' := by
  rw [existsAlgebraicIndepOnInjective, S.m.lift_inf Z Z' (S.diffEventuallySubsetLe.trans h), (ProbabilityMin.galoisConnectionSub_3 S.matDep2).u_inf, inf_inf_distrib_left]
  rfl
/-- 改写后证明基数恒等式。 -/
theorem cardEqPts : (Fintype.card (toLexA S.p dep S.P.N) : ℝ) =
    (pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  exact congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun _ => ProbabilityMin.ptsIff.symm))
/-- 由abs_nonneg推出C₀非负。 -/
private theorem GeneralPositionA.valNonneg3 {S : ResidueParameter dep} {t : WCP.inrE dep → ℕ} {C₀ : ℝ} (h : S.GeneralPositionA t C₀) : 0 ≤ C₀ :=
  nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h.mass) S.ok.r_pos) S.ok.ε_pos
/-- 由多项式不等式推出秩的上界。 -/
private theorem subLeLift {Z : S.Ω.Sub Unit} (h : S.X.psIdl S.P ≤ Z) :
    rank (Z ⊓ S.X.M S.P) - rank (S.X.smMat5 S.P) ≤ rank (S.m.lift Z) ∧
      rank (S.m.lift Z) ≤ rank (Z ⊓ S.X.M S.P) - rank (S.X.smMat5 S.P) + 2 * S.P.ε * S.X.analyticAtA S.P := by
  have lower := S.m.hLiftBound Z
  have upper := S.m.logLePow Z
  rw [inf_eq_right.2 (S.diffEventuallySubsetLe.trans h)] at lower upper
  have hε := S.ok.ε_pos
  have err : S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) ≤ S.P.ε * (2 * S.X.analyticAtA S.P) :=
    mul_le_mul (by nlinarith [ProbabilityMin.oneBound_44 S]) S.cardLeAnalyticAt_2
      (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith [S.factorialBoundValuePosLe]) _)) hε.le
  exact ⟨lower, by linarith⟩
/-- 改写后证明S.X.analyticAtA恒等式。 -/
private theorem analyticAtEqSub : S.X.analyticAtA S.P = rank (S.X.M S.P) - rank (S.X.psIdl S.P) := by
  rw [MatZeroLocus.analyticAtA, RLat.rel, inf_eq_right.2 S.interSubsetLeftEventuallyLELe]
  rfl
end ResidueParameter
/-- 由多项式不等式推出基数的上界。 -/
theorem disjointUnionA (dep : ι → ℕ) (C₀ : ℝ) : DepCond_6 dep fun S C => ∀ t, S.GeneralPositionA t C₀ →
    |Fintype.card (toLexA S.p dep S.P.N) * rank (S.oneLeVal t) - S.X.analyticAtA S.P| ≤ C * S.P.ε * S.X.analyticAtA S.P := by
  obtain ⟨C, hC, count⟩ := ProbabilityMin.depNonneg dep
  refine ⟨2 * (C + (1 + C) * |C₀| + 10 * Fintype.card (WCP.inrE dep)), 1, by positivity, one_pos, fun S _ t ht => ?_⟩
  obtain ⟨low, up⟩ := count S
  have hC₀ := ht.valNonneg3
  obtain ⟨m₁, m₂⟩ := abs_le.1 ht.mass
  obtain ⟨l₁, l₂⟩ := abs_le.1 S.analyticAtLeCard
  have hValuationBoundEq := ProbabilityMin.volumeLeAnalyticAt S
  have hε := S.ok.ε_pos
  have hε₁ := ProbabilityMin.oneBound_44 S
  have hr := S.ok.r_pos
  have hm : 0 ≤ rank (S.oneLeVal t) := ENNReal.toReal_nonneg
  rw [abs_of_nonneg hC₀, S.cardEqPts]
  set V := volume.real (coeffCond (WCP.inrE dep) S.P.N)
  have hV : 0 ≤ V := measureReal_nonneg
  set E := S.P.ε * (S.P.r * V) with hE
  have hE0 : 0 ≤ E := by positivity
  have lower : S.P.r * V - C₀ * E ≤ V * (S.elimInrDep_6 * rank (S.oneLeVal t)) := by
    nlinarith [mul_le_mul_of_nonneg_left m₁ hV]
  have upper : (1 + C * S.P.ε) * (V * (S.elimInrDep_6 * rank (S.oneLeVal t))) ≤ S.P.r * V + (C + (1 + C) * C₀) * E := by
    have h₁ : V * (S.elimInrDep_6 * rank (S.oneLeVal t)) ≤ S.P.r * V + C₀ * E := by nlinarith [mul_le_mul_of_nonneg_left m₂ hV]
    have h₂ : C * C₀ * E * S.P.ε ≤ C * C₀ * E := mul_le_of_le_one_right (by positivity) hε₁
    nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1 + C * S.P.ε by positivity)]
  have scale : (C + (1 + C) * C₀ + 10 * Fintype.card (WCP.inrE dep)) * E ≤
      (C + (1 + C) * C₀ + 10 * Fintype.card (WCP.inrE dep)) * (S.P.ε * (2 * S.X.analyticAtA S.P)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hValuationBoundEq hε.le) (by positivity)
  have hCE : 0 ≤ (C + C * C₀) * E := by positivity
  have optionEquivLeftNeAeval := mul_le_mul_of_nonneg_right low hm
  have up' := mul_le_mul_of_nonneg_right up hm
  rw [abs_le]
  constructor <;> linarith
/-- 由线性关系推出秩的上界。 -/
private theorem depCondGtGeneralPosition (dep : ι → ℕ) (C₀ : ℝ) : DepCond_6 dep fun S C => ∀ t, S.GeneralPositionA t C₀ →
    rank (⊤ : S.m.N.Sub Unit) - rank (((S.oneLeVal t).pow _).sub34 S.matDep2 ⊔ S.m.lift (S.X.psIdl S.P) : S.m.N.Sub Unit) ≤
      C * S.P.ε * S.X.analyticAtA S.P := by
  obtain ⟨C, hC, count⟩ := ProbabilityMin.depNonneg_2 dep
  refine ⟨2 * (C + 2 * |C₀| + 10 * Fintype.card (WCP.inrE dep)) + 2, 1, by positivity, one_pos, fun S _ t ht => ?_⟩
  obtain ⟨V', low, hV', V₁, V₂⟩ := count S
  have hC₀ := ht.valNonneg3
  have image := ProbabilityMin.ptsLeMatrixDep S t ht.high
  have top := (S.subLeLift (le_top (a := S.X.psIdl S.P))).2
  have bottomCore := (S.subLeLift le_rfl).1
  rw [S.m.lift_top, top_inf_eq] at top
  rw [inf_eq_left.2 S.interSubsetLeftEventuallyLELe] at bottomCore
  have l₂ := (abs_le.1 S.analyticAtLeCard).2
  have hValuationBoundEq := ProbabilityMin.volumeLeAnalyticAt S
  have hε := S.ok.ε_pos
  have hr := S.ok.r_pos
  have hmkCore : 0 ≤ rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap) := sub_nonneg.2 (strictrank.monotone inf_le_left)
  have mk : S.P.r - 2 * C₀ * S.P.ε * S.P.r ≤ S.elimInrDep_6 * (rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap)) := by
    linarith [(abs_le.1 ht.mass).1, ht.ker]
  rw [abs_of_nonneg hC₀]
  set V := volume.real (coeffCond (WCP.inrE dep) S.P.N)
  have h₁ := mul_le_mul_of_nonneg_right low hmkCore
  have h₂ := mul_le_mul_of_nonneg_left mk hV'
  have h₃ := mul_le_mul_of_nonneg_left V₂ hr.le
  have h₄ := mul_le_mul_of_nonneg_left V₁ (show 0 ≤ 2 * C₀ * S.P.ε * S.P.r by positivity)
  have scale : (C + 2 * C₀ + 10 * Fintype.card (WCP.inrE dep)) * (S.P.ε * (S.P.r * V)) ≤
      (C + 2 * C₀ + 10 * Fintype.card (WCP.inrE dep)) * (S.P.ε * (2 * S.X.analyticAtA S.P)) := by gcongr
  linarith [S.analyticAtEqSub]
/-- 由线性关系推出秩的上界。 -/
theorem zBound (dep : ι → ℕ) (C₀ : ℝ) : DepCond_6 dep fun S C => ∀ t, S.GeneralPositionA t C₀ → ∀ Z, S.X.psIdl S.P ≤ Z → Z ≤ S.X.M S.P →
    |rank (S.existsAlgebraicIndepOnInjective t Z) - (rank Z - rank (S.X.psIdl S.P))| ≤ C * S.P.ε * S.X.analyticAtA S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, tot⟩ := disjointUnionA dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, basAux⟩ := depCondGtGeneralPosition dep C₀
  refine ⟨C₁ + C₂ + 2, min ε₁ ε₂, by positivity, lt_min hε₁ hε₂, fun S hS t ht Z hO hM => ?_⟩
  obtain ⟨t₁, t₂⟩ := abs_le.1 (tot S (hS.trans (min_le_left ..)) t ht)
  have completionE := basAux S (hS.trans (min_le_right ..)) t ht
  have elimNeZero := ProbabilityMin.subEq_41 S.matDep2 ((S.oneLeVal t).pow _) (S.m.lift Z)
  have below := strictrank.monotone (sup_le_sup_left (S.m.mono hO) (((S.oneLeVal t).pow _).sub34 S.matDep2))
  have above := strictrank.monotone (le_top (a := ((S.oneLeVal t).pow _).sub34 S.matDep2 ⊔ S.m.lift Z))
  obtain ⟨u₁, lamSm⟩ := S.subLeLift (le_top (a := S.X.psIdl S.P))
  obtain ⟨z₁, z₂⟩ := S.subLeLift hO
  rw [S.m.lift_top, top_inf_eq] at u₁ lamSm
  rw [inf_eq_left.2 hM] at z₁ z₂
  rw [subEqCard2] at elimNeZero
  have pos : 0 ≤ C₂ * S.P.ε * S.X.analyticAtA S.P := mul_nonneg (mul_nonneg hC₂ S.ok.ε_pos.le) S.analyticAtPos.le
  rw [ResidueParameter.existsAlgebraicIndepOnInjective, abs_le]
  constructor <;> linarith [S.analyticAtEqSub]
end APF.PPM.WittGeo
end
end

/- P.M92652 -/
/- 比较高斯几何中的秩和维特坐标空间的维数比。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo.ProbabilityMono
open FMS SMS
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
omit [DecidableEq ι] in
/-- 整理多项式得WCP.finsuppWt恒等式。 -/
theorem elimInrE (p : ℕ) (ω : ι → ℝ) (a : WCP.ProjH dep) :
    WCP.finsuppWt p ω a = ∑ β : WCP.inrE dep, ω β.1.1 * (a β / (p : ℝ) ^ β.1.2) := by
  rw [WCP.finsuppWt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [nsmul_eq_mul]
  ring
omit [Fintype ι] [DecidableEq ι] in
/-- 改写后证明restrictSupport的上界。 -/
theorem mvPolyLeU {K : Type} [Field K] {s : Set (WCP.ProjH dep)} {U : Submodule K (WCP.psIdl K dep)}
    (h : ∀ a ∈ s, MvPolynomial.monomial a 1 ∈ U) : MvPolynomial.restrictSupport K s ≤ U := fun φ hφ => by
  rw [φ.as_sum]
  refine U.sum_mem fun a ha => ?_
  have := U.smul_mem (φ.coeff a) (h a (hφ ha))
  rwa [MvPolynomial.smul_monomial, smul_eq_mul, mul_one] at this
/-- 分情形证明eval3恒等式。 -/
theorem aevalEqEq_32 (T : Finset ι) (β : WCP.inrE dep) : (eval3 (evalEqZero3 dep T) β : ℝ) = WCP.valLtOne2 T β.1.1 := by
  by_cases h : β.1.1 ∈ T <;> simp [eval3, evalEqZero3, WCP.valLtOne2, h]
variable (S : ResidueParameter dep)
/-- 由S.oneLeVal构造finrankBound_4。 -/
def finrankBound_4 (t : WCP.inrE dep → ℕ) (L : S.m.N.Sub Unit) : Submodule (midCl S.p) (WCP.psIdl (midCl S.p) dep) := {
  carrier := {φ | (S.oneLeVal t).sub3 (S.h.ϱ φ) ≤ L}, add_mem' {φ ψ} hφ hψ := by
    rw [Set.mem_ofPred_eq, map_add]
    exact (Sub.addBd11 _ _ _).trans (sup_le hφ hψ)
  zero_mem' := by
    rw [Set.mem_ofPred_eq, map_zero, Sub.botE]
    exact bot_le
  smul_mem' c φ hφ := by
    rw [Set.mem_ofPred_eq, map_smul]
    exact (Sub.smulMemLe _ _ _).trans hφ }
/-- 由Nat.cast_pos.2推出S.p的上界。 -/
theorem castPosOutLt : (0 : ℝ) < S.p := Nat.cast_pos.2 S.hp.out.pos
/-- 由one_le_pow₀推出幂的上界。 -/
theorem oneLeLam (k : ℕ) : (1 : ℝ) ≤ (S.p : ℝ) ^ k := one_le_pow₀ (Nat.one_le_cast.2 S.hp.out.pos)
/-- 由castPosOutLt推出S.comapA非负。 -/
theorem comapNonneg_2 (d : WCP.inrE dep → ℕ) (β : WCP.inrE dep) : 0 ≤ S.comapA d β := by
  have := castPosOutLt S
  unfold ResidueParameter.comapA WittGeo.comapA
  positivity
/-- 化简后证明和式恒等式。 -/
theorem comapEq_17 (d w : WCP.inrE dep → ℕ) (β : WCP.inrE dep) :
    S.comapA (d + w) β = S.comapA d β + w β / (S.p : ℝ) ^ (S.ddA + β.1.2) := by
  simp only [ResidueParameter.comapA, WittGeo.comapA, Pi.add_apply, Nat.cast_add, add_div]
/-- 由多项式不等式推出基数的上界。 -/
theorem cardBound_75 : Fintype.card (WCP.inrE dep) * S.P.Δ ≤ S.P.N / 100 := by
  have := S.ok.cardDepLe
  have := S.ok.ε_pos
  have := S.valPos7
  rw [S.ok.variableChangeEq]
  nlinarith
variable {S} {t : WCP.inrE dep → ℕ} {C₀ : ℝ}
/-- 由线性关系推出幂的上界。 -/
theorem powLeComap (h : S.GeneralPositionA t C₀) {s : WCP.ProjH dep} {d : WCP.inrE dep → ℕ} (hd : d ∈ S.intBd (t + s)) (β : WCP.inrE dep) :
    2 * S.P.Δ + s β / (S.p : ℝ) ^ β.1.2 ≤ S.comapA d β ∧ S.comapA d β ≤ 3 * S.P.Δ + 1 + s β / (S.p : ℝ) ^ β.1.2 := by
  have hd := S.toCMemIntegralBound.1 hd β
  have one : 1 / (S.p : ℝ) ^ β.1.2 ≤ 1 := div_le_one_of_le₀ (oneLeLam S _) (pow_pos (castPosOutLt S) _).le
  simp only [Pi.add_apply, Nat.cast_add, add_div] at hd
  constructor <;> linarith [h.low β, h.high β, hd.1, hd.2]
/-- 由线性关系推出WCP.smDep9的上界。 -/
theorem submDepLeFinrankBound (h : S.GeneralPositionA t C₀) : WCP.smDep9 S.p dep (midCl S.p) 1 S.P.N ≤ finrankBound_4 S t (S.m.lift (S.X.psIdl S.P)) := by
  refine mvPolyLeU fun a (ha : S.P.N ≤ _) => ?_
  refine (S.mvPolyLeDep a t).trans (le_trans (S.m.a.G.sSubLe ?_) S.cardLeLift)
  rintro d ⟨s, hs, hd⟩ -
  have low := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => (powLeComap h hd β).1
  rw [← hs, elimInrE] at ha
  simp only [Pi.one_apply, one_mul] at ha
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at low
  have : (Fintype.card (WCP.inrE dep) : ℝ) * (S.P.Δ + 2) ≤ Fintype.card (WCP.inrE dep) * (2 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  rw [Set.mem_setOf_eq]
  linarith
/-- 逐点验证S.oneLeVal的上界。 -/
theorem scalarColumnImageBound_7 {Z : S.Ω.Sub Unit} {v : toLexA S.p dep S.P.N → midCl S.p}
    (hvAux : ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ finrankBound_4 S t (S.m.lift Z)) : (S.oneLeVal t).colImage v ≤ S.existsAlgebraicIndepOnInjective t Z := by
  intro x hx
  obtain ⟨g, hg, rfl⟩ := Sub.scalarImIff.1 hx
  refine ⟨Sub.evalSm3.2 fun a => (S.oneLeVal t).1.smul_mem (v a) hg, hvAux ⟨_, hg, funext fun _ => ?_⟩⟩
  simp [sum15, ResidueParameter.matDep2]
/-- 改写后证明S.m.lift的上界。 -/
theorem liftBound_6 (Y : S.Ω.Sub Unit) : S.m.lift Y ≤ S.m.lift (S.X.M S.P ⊓ Y ⊔ S.X.psIdl S.P) := by
  rw [← S.m.hLiftEq Y, inf_comm]
  exact S.m.mono (sup_le_sup_left S.diffEventuallySubsetLe _)
/-- 由线性关系推出U.sub3的上界。 -/
theorem logLeMax {f : S.m.N.toSMS.saEnd} (hf : f ∈ WCP.iteratedPreimage S.p (midCl S.p) (dep := WCP.elimInrDep dep) S.m.a.T
    fun w => (S.p : ℝ) ≤ ∑ β, (w β : ℝ) / (S.p : ℝ) ^ (S.ddA + β.1.2)) (U : S.m.N.Sub Unit) :
    U.sub3 f ≤ S.m.lift (S.X.psIdl S.P) := by
  refine (Sub.monotoneLLe f (le_top.trans S.m.a.G.univEqTop.ge)).trans ((S.depSubm_2 hf _).trans ?_)
  refine le_trans (S.m.a.G.sSubLe ?_) S.cardLeLift
  rintro _ ⟨d, -, w, hw, rfl⟩ -
  have : (Fintype.card (WCP.inrE dep) : ℝ) * (S.P.Δ + 2) ≤ Fintype.card (WCP.inrE dep) * (2 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have nonneg : 0 ≤ ∑ β, S.comapA d β := Finset.sum_nonneg fun β _ => comapNonneg_2 S d β
  rw [Set.mem_setOf_eq]
  simp only [comapEq_17, Finset.sum_add_distrib]
  linarith [cardBound_75 S, S.cut, S.ok.hMulBound_2, S.factorialBoundValuePosLe, S.valPos7]
/-- 由线性关系推出乘积的上界。 -/
theorem sizeBound_10 (h : S.GeneralPositionA t C₀) (z : WCP.inrE dep → ℤ) (T : Finset ι) {θ : ℝ} {a : WCP.ProjH dep}
    (ha : WCP.finsuppWt S.p (WCP.valLtOne2 T) a ≤ θ - 3 * Fintype.card (WCP.inrE dep) * S.P.Δ) {J : S.m.N.toSMS.saEnd}
    (hJA : J ∈ WCP.iteratedPreimage S.p (midCl S.p) (dep := WCP.elimInrDep dep) S.m.a.T fun w => ∀ β, w β ≤ 2 * S.p ^ (S.ddA + β.1.2)) :
    (S.oneLeVal t).sub3
        (WCP.val (dep := WCP.elimInrDep dep) S.m.a.T (WCP.wittVec2 S.p (midCl S.p) z) * J * S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.lift (S.X.Y z (eval3 (evalEqZero3 dep T)) 0 ((evalEqZero3 dep T).card * S.P.A - θ)) := by
  rw [Sub.mul15, Sub.mul15]
  refine (Sub.monotoneLLe _ ((Sub.monotoneLLe J (S.mvPolyLeDep a t)).trans (S.depSubm_2 hJA _))).trans ?_
  refine S.m.a.G.sBd3 ?_
  rintro _ ⟨d, ⟨s, hs, hd⟩, w, hw, rfl⟩
  refine S.m.move z _ _ _ ?_
  have powNeZero : ∀ β ∈ evalEqZero3 dep T, S.P.A - (2 * S.P.Δ + 6) - s β / (S.p : ℝ) ^ β.1.2 ≤
      S.P.A + S.P.Δ - 3 - S.comapA (d + w) β := fun β _ => by
    have two : w β / (S.p : ℝ) ^ (S.ddA + β.1.2) ≤ 2 :=
      (div_le_iff₀ (pow_pos (castPosOutLt S) _)).2 (by exact_mod_cast hw β)
    linarith [comapEq_17 S d w β, (powLeComap h hd β).2]
  refine le_trans ?_ (Finset.sum_le_sum powNeZero)
  rw [← hs, elimInrE] at ha
  simp only [← aevalEqEq_32, evalIdEqSum] at ha
  have card : ((evalEqZero3 dep T).card : ℝ) * (2 * S.P.Δ + 6) ≤ Fintype.card (WCP.inrE dep) * (3 * S.P.Δ) :=
    mul_le_mul (Nat.cast_le.2 (Finset.card_le_univ _)) (by linarith [S.factorialBoundValuePosLe]) (by linarith [S.factorialBoundValuePosLe])
      (Nat.cast_nonneg _)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith
/-- 改写后证明基数的上界。 -/
theorem submDepLeFinrankBound_3 (h : S.GeneralPositionA t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (WCP.smDep10 S.p dep (midCl S.p) (WCP.valLtOne2 T) (θ - 3 * Fintype.card (WCP.inrE dep) * S.P.Δ)).map
      (LinearMap.mulLeft (midCl S.p) (S.h.e z)) ≤ finrankBound_4 S t (S.m.lift (S.subAux_73 z T θ)) := by
  refine Submodule.map_le_iff_le_comap.2 (mvPolyLeU fun a ha => ?_)
  obtain ⟨J, hJA, err⟩ := S.h.lift.point z
  have main := (sizeBound_10 h (fun β => z β.1.1) T ha hJA).trans (liftBound_6 _)
  have small := (logLeMax err ((S.oneLeVal t).sub3 (S.h.ϱ (MvPolynomial.monomial a 1)))).trans
    (S.m.mono (le_sup_right : _ ≤ S.subAux_73 z T θ))
  rw [← Sub.mul15] at small
  have total := (Sub.addBd11 _ _ _).trans (sup_le main small)
  rw [← add_mul, add_sub_cancel, ← map_mul] at total
  exact total
/-- 由线性关系推出WCP.smDep9的上界。 -/
theorem submDepLeFinrankBound_2 (h : S.GeneralPositionA t C₀) (ω : ι → ℝ≥0) (γ : ℝ) :
    WCP.smDep9 S.p dep (midCl S.p) (fun l => ω l) γ ≤ finrankBound_4 S t (S.m.lift (S.subAux_74 ω γ)) := by
  refine mvPolyLeU fun a (ha : γ ≤ _) => ?_
  refine (S.mvPolyLeDep a t).trans (S.m.a.G.coordLeZero ?_)
  rintro d ⟨s, hs, hd⟩
  refine (S.m.liftBound_2 d).trans (le_trans (S.m.mono ?_) (liftBound_6 _))
  have measGt : MeasurableSet {x : srA (WCP.inrE dep) | ∀ β, |S.P.y x β - S.comapA d β| ≤ 2} := by
    have := S.P.msSr (B := WCP.inrE dep)
    rw [Set.ofPred_forall]
    exact .iInter fun β => measurableSet_le (by fun_prop) measurable_const
  rw [S.X.one7]
  refine S.X.C.cellBd (S.P.msSetSr2.inter measGt) (msSetBd2 _ _ _)
    (LE.le.eventuallySubset ?_)
  rintro x ⟨⟨box, -⟩, opTgt⟩
  rw [← hs, elimInrE] at ha
  refine ha.trans (Finset.sum_le_sum fun β _ => ?_)
  have v : S.P.A ≤ (x β).1 + (x β).2 := (box β).1
  have y : -2 ≤ S.P.A + S.P.Δ - (x β).1 - S.comapA d β := (abs_le.1 (opTgt β)).1
  rw [Pi.zero_apply, NNReal.coe_zero, zero_mul, zero_add]
  exact mul_le_mul_of_nonneg_left (by linarith [(powLeComap h hd β).1, S.factorialBoundValuePosLe]) (ω _).2
end APF.PPM.WittGeo.ProbabilityMono
end
end

/- P.M89801 -/
/- 比较高斯几何中的秩和维特坐标空间的维数比。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo.ProbabilityMono
open FMS SMS
section Fixed
variable {Ω L : Type} [MeasurableSpace Ω] [CRL L] {C : MsSpaceCell Ω L} {g : L ≃o L}
end Fixed
section mEAux
variable {B : Type} [Fintype B] [DecidableEq B]
omit [DecidableEq B] in
/-- 化简后证明degNeEval恒等式。 -/
theorem sumEq_406 (t : B → ℝ≥0) (ω : srA B) : degNeEval 0 t ω = ∑ β, t β * (ω β).2 := by simp [degNeEval]
variable {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : FMS.{0} (midCl p)} {κ : ℝ} (X : MatZeroLocus p Ω j κ) (P : BindD)
/-- 改写后证明所需的g存在。 -/
theorem zModE3 (z : B → ℤ) : ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, rank (g S) = rank S) ∧
    (∀ s t c, g (X.Y 0 s t c) = X.Y z s t c) ∧ g (X.M P) = X.M P ∧ g (X.psIdl P) = X.psIdl P := by
  obtain ⟨g, len, hg⟩ := X.move z
  have level : ∀ s t c, s ≤ t → ArHeights2 X.C g {ω | c ≤ degNeEval s t ω} := fun s t c h =>
    ⟨msSetBd2 s t c, by rw [← X.one7, hg, X.fix z s t c h]⟩
  have v : ∀ β c, ArHeights2 X.C g {ω | c ≤ morGt ω β} := fun β c => by
    simpa only [singleEqMorGt] using level (Pi.single β 1) (Pi.single β 1) c le_rfl
  have x : ∀ β, ArHeights2 X.C g {ω | 0 ≤ (ω β).2} := fun β => by
    simpa only [single52] using level 0 (Pi.single β 1) 0 zero_le
  have sum : ArHeights2 X.C g {ω | P.N ≤ ∑ β, (ω β).2} := by
    simpa [sumEq_406] using level 0 1 P.N zero_le
  have M : ArHeights2 X.C g P.sr28 := by
    rw [BindD.sr28, Set.ofPred_forall]
    exact .memInter fun β => (v β P.A).eval24 (x β)
  have out : ArHeights2 X.C g {ω | ∃ β, P.A + P.Δ ≤ morGt ω β} := by
    rw [Set.ofPred_exists]
    exact .indicatorA2 fun β => v β _
  exact ⟨g, len, hg, M.2, (M.eval24 (out.mvPNeEval2 sum)).2⟩
/-- 改写后证明秩恒等式。 -/
theorem realEq_14 (s t : B → ℝ≥0) (c : ℝ) :
    rank (X.M P ⊓ X.Y 0 s t c ⊔ X.psIdl P) = (exCastSubmat j κ).real (P.sr28 ∩ {ω | c ≤ degNeEval s t ω} ∪ P.sr50) := by
  have inter := P.msSetSr.inter (msSetBd2 s t c)
  rw [← cellEqFIff X (inter.union P.msSetSr3), X.C.hCell2 _ _ inter P.msSetSr3,
    X.C.hCellE _ _ P.msSetSr (msSetBd2 s t c), X.one7]
  rfl
/-- 改写后证明秩恒等式。 -/
theorem realEq_7 (z : B → ℤ) (s t : B → ℝ≥0) (c : ℝ) :
    rank (X.M P ⊓ X.Y z s t c ⊔ X.psIdl P) = (exCastSubmat j κ).real (P.sr28 ∩ {ω | c ≤ degNeEval s t ω} ∪ P.sr50) := by
  obtain ⟨g, len, hg, hM, hO⟩ := zModE3 X P z
  rw [← realEq_14 X, ← len (X.M P ⊓ X.Y 0 s t c ⊔ X.psIdl P), g.map_sup, g.map_inf, hg, hM, hO]
omit [DecidableEq B] in
/-- 由not_le.1推出属于P.sr49。 -/
theorem subringStrictBound_2 {ω : srA B} (h : ω ∈ P.sr28) (h' : ω ∉ P.sr50) :
    ω ∈ P.sr49 ∧ (∀ β, 0 ≤ (ω β).2) ∧ ∑ β, (ω β).2 < P.N := by
  refine ⟨fun β => ⟨(h β).1, not_le.1 fun le => h' ⟨h, .inl ⟨β, le⟩⟩⟩, fun β => (h β).2,
    not_le.1 fun le => h' ⟨h, .inr le⟩⟩
/-- 分情形证明基数的上界。 -/
theorem aevalEqLeReal (hΔ : 0 ≤ P.Δ) (z : B → ℤ) (T : Finset B) (θ : ℝ) :
    rank (X.M P ⊓ X.Y z (eval3 T) 0 (T.card * P.A - θ) ⊔ X.psIdl P) - rank (X.psIdl P) ≤
      (exCastSubmat j κ).real (P.subringAux_55 (CoeffEvalCond (fun β => eval3 T β) (θ + Fintype.card B * P.Δ) P.N)) := by
  rw [realEq_7, MatZeroLocus.psIdl, cellEqFIff X P.msSetSr3, sub_le_iff_le_add]
  refine le_trans (measureReal_mono fun ω hω => ?_) (measureReal_union_le _ _)
  by_cases out : ω ∈ P.sr50
  · exact .inr out
  obtain ⟨hM, hω⟩ := hω.resolve_right out
  obtain ⟨box, pos, lt⟩ := subringStrictBound_2 P hM out
  refine .inl ⟨box, pos, lt, ?_⟩
  rw [Set.mem_ofPred_eq, sum175, evalIdEqSum] at hω
  have powNeZero := Finset.sum_le_sum fun β (_ : β ∈ T) => (box β).2.le
  have card : (T.card : ℝ) * P.Δ ≤ Fintype.card B * P.Δ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ _)) hΔ
  simp only [morGt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at powNeZero
  rw [evalIdEqSum]
  linarith
/-- 由线性关系推出秩的上界。 -/
theorem subLeAnalyticAt (t : B → ℝ≥0) (γ : ℝ) : rank (X.M P ⊓ X.Y 0 0 t γ ⊔ X.psIdl P) - rank (X.psIdl P) ≤
    X.analyticAtA P - (exCastSubmat j κ).real (P.subringAux_55 (CoeffEvalCond (fun β => t β) (γ - 1) P.N)) := by
  have le : X.psIdl P ≤ X.M P :=
    X.C.cellBd P.msSetSr3 P.msSetSr (Filter.Eventually.of_forall fun _ hx => hx.1)
  have disjointSpan : Disjoint (P.sr28 ∩ {ω | γ ≤ degNeEval 0 t ω} ∪ P.sr50) (P.subringAux_55 (CoeffEvalCond (fun β => t β) (γ - 1) P.N)) := by
    refine Set.disjoint_left.2 ?_
    rintro ω (⟨-, hω⟩ | ⟨-, ⟨β, hω⟩ | hω⟩) ⟨box, -, lt, low⟩
    · rw [Set.mem_ofPred_eq, sumEq_406] at hω
      linarith
    · exact (box β).2.not_ge hω
    · exact lt.not_ge hω
  have sub : P.sr28 ∩ {ω | γ ≤ degNeEval 0 t ω} ∪ P.sr50 ∪ P.subringAux_55 (CoeffEvalCond (fun β => t β) (γ - 1) P.N) ⊆ P.sr28 :=
    Set.union_subset (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
      fun ω hω β => ⟨(hω.1 β).1, hω.2.1 β⟩
  have add := measureReal_mono (μ := exCastSubmat j κ) sub
  rw [measureReal_union disjointSpan (P.measurableSetSubring_6 (measurableSetAux_3 _ _ _))] at add
  rw [realEq_7, MatZeroLocus.analyticAtA, RLat.rel, inf_eq_right.2 le, subCardEq, subCardEq, MatZeroLocus.M, cellEqFIff X P.msSetSr]
  linarith
end mEAux
end APF.PPM.WittGeo.ProbabilityMono
end
end

/- P.M19465 -/
/- 比较高斯几何中的秩和维特坐标空间的维数比。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo.ProbabilityMono
open FMS SMS
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : ResidueParameter dep)
/-- 由S.P.r构造zMod7。 -/
def zMod7 (τ : WCP.inrE dep → ℝ) (c N' : ℝ) : ℝ := S.P.r * volume.real (CoeffEvalCond τ c N')
/-- 逐点定义logLeRk。 -/
def logLeRk (τ : WCP.inrE dep → ℝ) (c : ℝ) : ℝ := (pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) τ c S.P.N).ncard
/-- 要求两项条件等条件同时成立。 -/
def sm3 (τ : WCP.inrE dep → ℝ) : Prop := (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) ∧ ∃ β, 1 / 2 ≤ τ β
/-- 由线性关系推出基数至多为一。 -/
theorem cardLeOne_5 : 100 * (Fintype.card (WCP.inrE dep) * S.P.ε) ≤ 1 := by linarith [S.ok.cardDepLe, S.ok.ε_pos]
/-- 由线性关系推出S.P.ε至多为一。 -/
theorem oneBound_44 : S.P.ε ≤ 1 := by
  have : 0 ≤ Fintype.card (WCP.inrE dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  linarith [S.ok.cardDepLe, S.ok.ε_pos]
/-- 由mul_nonneg推出zMod7非负。 -/
theorem zModNonneg (τ : WCP.inrE dep → ℝ) (c N' : ℝ) : 0 ≤ zMod7 S τ c N' := mul_nonneg S.ok.r_pos.le measureReal_nonneg
/-- 由volumeBound推出zMod7的上界。 -/
theorem zModBound_5 (τ : WCP.inrE dep → ℝ) {c c' N₁ N₂ : ℝ} (hc : c ≤ c') (hN : N₁ ≤ N₂) : zMod7 S τ c N₁ ≤ zMod7 S τ c' N₂ :=
  mul_le_mul_of_nonneg_left (volumeBound hc hN) S.ok.r_pos.le
/-- 由多项式不等式推出系数的上界。 -/
theorem volumeLeAnalyticAt_2 : S.P.r * volume.real (coeffCond (WCP.inrE dep) S.P.N) ≤ 2 * S.X.analyticAtA S.P := by
  have pos : 0 ≤ S.P.r * volume.real (coeffCond (WCP.inrE dep) S.P.N) := zModNonneg S 0 0 _
  have opTgt := (abs_le.1 S.analyticAtLeCard).1
  nlinarith [cardLeOne_5 S]
/-- 化简后证明zMod7的上界。 -/
theorem zModBd (τ : WCP.inrE dep → ℝ) (c : ℝ) : zMod7 S τ c S.P.N ≤ 2 * S.X.analyticAtA S.P := by
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_ (volumeNeTop _ _ _)) S.ok.r_pos.le) (volumeLeAnalyticAt_2 S)
  exact fun x hx => ⟨hx.1, hx.2.1, by simp⟩
/-- 由线性关系推出差的上界。 -/
theorem depLeCard (τ : WCP.inrE dep → ℝ) (c : ℝ) : |(exCastSubmat (fIff dep) S.κ).real (S.P.subringAux_55 (CoeffEvalCond τ c S.P.N)) - zMod7 S τ c S.P.N| ≤
    20 * Fintype.card (WCP.inrE dep) * S.P.ε * S.X.analyticAtA S.P := by
  have flat := S.ok.hMulBound_9 _ (measurableSetAux_3 τ c S.P.N) fun x hx β =>
    ⟨(singleLeSumMemUnivMem τ c _ x hx β).1, by linarith [(singleLeSumMemUnivMem τ c _ x hx β).2, S.valPos7]⟩
  have pos : 0 ≤ 10 * Fintype.card (WCP.inrE dep) * S.P.ε := by have := S.ok.ε_pos; positivity
  exact flat.trans ((mul_le_mul_of_nonneg_left (zModBd S τ c) pos).trans_eq (by ring))
/-- 由线性关系推出所需的C存在。 -/
theorem submLeZMod (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : ResidueParameter dep) (τ : WCP.inrE dep → ℝ) (c : ℝ), sm3 τ →
    zMod7 S τ (c + 4 * Fintype.card (WCP.inrE dep) * S.P.Δ) (S.P.N + 4 * Fintype.card (WCP.inrE dep) * S.P.Δ) ≤
      zMod7 S τ c S.P.N + C * S.P.ε * S.X.analyticAtA S.P := by
  obtain ⟨C, hC, evalBd⟩ := volumeBound_2 (WCP.inrE dep)
  refine ⟨8 * Fintype.card (WCP.inrE dep) * C, by positivity, fun S τ c hτ => ?_⟩
  have hΔ : 0 ≤ S.P.Δ := by linarith [S.factorialBoundValuePosLe]
  have hε := S.ok.ε_pos
  have cardBd2 := (evalBd S.P.N (4 * Fintype.card (WCP.inrE dep) * S.P.Δ) S.valPos7 (by positivity)
    (by linarith [cardBound_75 S, S.valPos7])).2 τ c hτ.1 hτ.2
  have ratio : 4 * Fintype.card (WCP.inrE dep) * S.P.Δ / S.P.N = 4 * Fintype.card (WCP.inrE dep) * S.P.ε := by
    rw [S.ok.variableChangeEq, div_eq_iff S.valPos7.ne']
    ring
  rw [ratio] at cardBd2
  have injEqMap := mul_le_mul_of_nonneg_left cardBd2 S.ok.r_pos.le
  have bound := mul_le_mul_of_nonneg_left (volumeLeAnalyticAt_2 S)
    (show 0 ≤ C * (4 * Fintype.card (WCP.inrE dep) * S.P.ε) by positivity)
  unfold zMod7
  linarith
variable {S} {t : WCP.inrE dep → ℕ} {C₀ : ℝ}
/-- 借助单调性证明秩的上界。 -/
theorem mulBoundAux_122 (h : S.GeneralPositionA t C₀) : |S.elimInrDep_6 * rank (S.oneLeVal t) - S.P.r| ≤ |C₀| * S.P.ε * S.P.r :=
  h.mass.trans (by have := S.ok.ε_pos; have := S.ok.r_pos; gcongr; exact le_abs_self C₀)
/-- 由线性关系推出zMod7的上界。 -/
theorem zModLeAnalyticAt (h : S.GeneralPositionA t C₀) {τ : WCP.inrE dep → ℝ} (hτ : sm3 τ) (c : ℝ) :
    zMod7 S τ c S.P.N ≤ logLeRk S τ c * rank (S.oneLeVal t) + 2 * |C₀| * S.P.ε * S.X.analyticAtA S.P := by
  have count := mul_le_mul_of_nonneg_right (volumeLePts (w := fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2)
    (fun β => oneLeLam S _) (fun β => (hτ.1 β).1) c S.P.N) (CRL.padicNonneg (S.oneLeVal t))
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 (mulBoundAux_122 h)).1
    (measureReal_nonneg (μ := volume) (s := CoeffEvalCond τ c S.P.N))
  have bound := mul_le_mul_of_nonneg_left (zModBd S τ c) (mul_nonneg (abs_nonneg C₀) S.ok.ε_pos.le)
  unfold zMod7 logLeRk ResidueParameter.elimInrDep_6 at *
  rw [subCardEq] at count
  linarith
/-- 由线性关系推出所需的C存在。 -/
theorem cardBound_94 (dep : ι → ℕ) (C₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : ResidueParameter dep) t, S.GeneralPositionA t C₀ →
    ∀ (τ : WCP.inrE dep → ℝ) (c c' : ℝ), sm3 τ → c + Fintype.card (WCP.inrE dep) ≤ c' + 4 * Fintype.card (WCP.inrE dep) * S.P.Δ →
      logLeRk S τ c * rank (S.oneLeVal t) ≤ zMod7 S τ c' S.P.N + C * S.P.ε * S.X.analyticAtA S.P := by
  obtain ⟨C, hC, cardBd2⟩ := submLeZMod dep
  refine ⟨C + |C₀| * (2 + C), by positivity, fun S t h τ c c' hτ hc => ?_⟩
  have hε := S.ok.ε_pos
  have hl := S.analyticAtPos
  have count := mul_le_mul_of_nonneg_right (ptsLeVolume (w := fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2)
    (fun β => oneLeLam S _) hτ.1 c S.P.N) (CRL.padicNonneg (S.oneLeVal t))
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 (mulBoundAux_122 h)).2 (measureReal_nonneg (μ := volume)
    (s := CoeffEvalCond τ (c + Fintype.card (WCP.inrE dep)) (S.P.N + Fintype.card (WCP.inrE dep))))
  have wide : (Fintype.card (WCP.inrE dep) : ℝ) * 1 ≤ Fintype.card (WCP.inrE dep) * (4 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have opTgt := (zModBound_5 S τ hc (N₁ := S.P.N + Fintype.card (WCP.inrE dep)) (by linarith)).trans (cardBd2 S τ c' hτ)
  have small : C * S.P.ε * S.X.analyticAtA S.P ≤ C * 1 * S.X.analyticAtA S.P := by gcongr; exact oneBound_44 S
  have bound : zMod7 S τ (c + Fintype.card (WCP.inrE dep)) (S.P.N + Fintype.card (WCP.inrE dep)) ≤ (2 + C) * S.X.analyticAtA S.P := by
    linarith [zModBd S τ c']
  have injEqMap := mul_le_mul_of_nonneg_left bound (mul_nonneg (abs_nonneg C₀) hε.le)
  unfold zMod7 logLeRk ResidueParameter.elimInrDep_6 at *
  rw [subCardEq] at count
  linarith
variable (S)
/-- 化简后证明属于pts。 -/
theorem ptsIff (ω : ι → ℝ) (c : ℝ) (a : WCP.ProjH dep) :
    a ∈ pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) (fun β => ω β.1.1) c S.P.N ↔
      WCP.finsuppWt S.p 1 a < S.P.N ∧ WCP.finsuppWt S.p ω a ≤ c := by
  have := castPosOutLt S
  simp only [elimInrE, Pi.one_apply, one_mul]
  exact and_iff_right fun β => by positivity
/-- 改写后证明秩恒等式。 -/
theorem finrankEq_7 (t : WCP.inrE dep → ℕ) (b : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N)) :
    rank (S.subDep t b) = Module.finrank (midCl S.p) b * rank (S.oneLeVal t) := by
  rw [ResidueParameter.subDep, singleEqRk, LinearEquiv.finrank_map_eq]
/-- 由2推出S.subDep的上界。 -/
theorem leRflSubmLe (t : WCP.inrE dep → ℕ) {b b' : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N)} (h : b ≤ b') :
    S.subDep t b ≤ S.subDep t b' := singleEqIffScalarColumnImage.2 fun v hvAux => singleEqIffScalarColumnImage.1 le_rfl v (Submodule.map_mono h hvAux)
/-- 改写后证明S.submDep_11的上界。 -/
theorem distSubmLe (z : ι → ℤ) (T : Finset ι) {θ θ' : ℝ} (h : θ ≤ θ') : S.submDep_11 z T θ ≤ S.submDep_11 z T θ' := by
  rw [ResidueParameter.submDep_11, ResidueParameter.submDep_11, ← S.h.dist.real21 _ S.cutValuePosLe, ← S.h.dist.real21 _ S.cutValuePosLe]
  exact Submodule.map_mono (Submodule.map_mono
    (MvPolynomial.restrictSupport_mono _ fun a (ha : _ ≤ θ) => ha.trans h))
/-- 用外延性验证维数恒等式。 -/
theorem finrankEqAevalEq (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (Module.finrank (midCl S.p) (S.submDep_11 z T θ) : ℝ) = logLeRk S (fun β => eval3 (evalEqZero3 dep T) β) θ := by
  rw [ResidueParameter.submDep_11, WCP.finrankEqDep, logLeRk]
  simp only [aevalEqEq_32]
  exact congrArg (fun s : Set (WCP.ProjH dep) => (s.ncard : ℝ)) (Set.ext fun a => (ptsIff S _ θ a).symm)
/-- 改写后证明基数的上界。 -/
theorem cardLeFinrank_3 (ω : ι → ℝ≥0) (γ : ℝ) : (Fintype.card (toLexA S.p dep S.P.N) : ℝ) ≤
    Module.finrank (midCl S.p) (S.submDep_12 ω γ) + logLeRk S (fun β => ω β.1.1) γ := by
  have fin := pts_2 (w := fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) fun β => oneLeLam S _
  have total := ptsIff S 0 0
  rw [S.cardEqPts, ResidueParameter.submDep_12, WCP.finrankEqDep_3, logLeRk, ← Nat.cast_add, Nat.cast_le]
  refine le_trans (Set.ncard_le_ncard (fun a ha => ?_) (.union ((fin 0 0 S.P.N).subset fun a ha => ?_) (fin _ _ _)))
    (Set.ncard_union_le _ _)
  · have lt := ((total a).1 ha).1
    exact (le_total γ _).imp (fun le => ⟨lt, le⟩) fun le => (ptsIff S (fun l => ω l) γ a).2 ⟨lt, le⟩
  · exact (total a).2 ⟨ha.1, by simp [elimInrE]⟩
/-- 分情形证明sm3。 -/
theorem submGtAevalEq {T : Finset ι} (h : (evalEqZero3 dep T).Nonempty) : sm3 fun β => (eval3 (evalEqZero3 dep T) β : ℝ) := by
  obtain ⟨β, hβ⟩ := h
  refine ⟨fun β => ?_, β, by norm_num [eval3, hβ]⟩
  by_cases h : β ∈ evalEqZero3 dep T <;> simp [eval3, h]
end APF.PPM.WittGeo.ProbabilityMono
end
end

/- P.M38633 -/
/- 比较高斯几何中的秩和维特坐标空间的维数比。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
namespace ResidueParameter
variable (S : ResidueParameter dep)
/-- 由le_sup_right推出S.X.psIdl的上界。 -/
theorem leSupRightSupLeLe (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : S.X.psIdl S.P ≤ S.subAux_73 z T θ ∧ S.subAux_73 z T θ ≤ S.X.M S.P :=
  ⟨le_sup_right, sup_le inf_le_left S.interSubsetLeftEventuallyLELe⟩
/-- 由le_sup_right推出S.X.psIdl的上界。 -/
theorem leSupRightSupLeLe_2 (ω : ι → ℝ≥0) (γ : ℝ) : S.X.psIdl S.P ≤ S.subAux_74 ω γ ∧ S.subAux_74 ω γ ≤ S.X.M S.P :=
  ⟨le_sup_right, sup_le inf_le_left S.interSubsetLeftEventuallyLELe⟩
/-- 改写后证明S.oneLeVal的上界。 -/
theorem scalarColumnImageBound_8 {t C₀} (h : S.GeneralPositionA t C₀) (φ : WCP.psIdl (midCl S.p) dep) {Z : S.Ω.Sub Unit} (hZImpl : S.X.psIdl S.P ≤ Z)
    (hφ : (S.oneLeVal t).sub3 (S.h.ϱ φ) ≤ S.m.lift Z) :
    (S.oneLeVal t).colImage (S.h.bas.equivFun (S.h.π S.P.N φ)) ≤ S.existsAlgebraicIndepOnInjective t Z := by
  set v := S.h.bas.equivFun (S.h.π S.P.N φ)
  have statement_eq_proof_type : S.h.π S.P.N (∑ a, v a • MvPolynomial.monomial a.1 1) = S.h.π S.P.N φ := by
    simp only [map_sum, map_smul, ← S.h.xEqY_25]
    exact S.h.bas.sum_equivFun _
  have signE : φ - ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ ProbabilityMono.finrankBound_4 S t (S.m.lift (S.X.psIdl S.P)) := by
    refine ProbabilityMono.submDepLeFinrankBound h ((S.h.dist.ker _ S.cutValuePosLe).le ?_)
    rw [LinearMap.mem_ker, map_sub, statement_eq_proof_type, sub_self]
  have hMvPEqLeTrans : φ - ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ ProbabilityMono.finrankBound_4 S t (S.m.lift Z) := le_trans signE (S.m.mono hZImpl)
  exact ProbabilityMono.scalarColumnImageBound_7 (((ProbabilityMono.finrankBound_4 S t (S.m.lift Z)).sub_mem_iff_right hφ).1 hMvPEqLeTrans)
/-- 由定义得S.subDep的上界。 -/
private theorem subDepBound_5 {t C₀} (h : S.GeneralPositionA t C₀) {U : Submodule (midCl S.p) (WCP.psIdl (midCl S.p) dep)}
    {Z : S.Ω.Sub Unit} (hZImpl : S.X.psIdl S.P ≤ Z) (hU : U ≤ ProbabilityMono.finrankBound_4 S t (S.m.lift Z)) :
    S.subDep t (U.map (S.h.π S.P.N)) ≤ S.existsAlgebraicIndepOnInjective t Z := by
  refine singleEqIffScalarColumnImage.2 ?_
  rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
  exact S.scalarColumnImageBound_8 h φ hZImpl (hU hφ)
/-- 改写后证明基数的上界。 -/
theorem subDepBound_3 {t C₀} (h : S.GeneralPositionA t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    S.subDep t (S.submDep_11 z T (θ - 3 * Fintype.card (WCP.inrE dep) * S.P.Δ)) ≤ S.existsAlgebraicIndepOnInjective t (S.subAux_73 z T θ) := by
  rw [submDep_11, ← S.h.dist.real21 _ S.cutValuePosLe]
  exact S.subDepBound_5 h (S.leSupRightSupLeLe z T θ).1 (ProbabilityMono.submDepLeFinrankBound_3 h z T θ)
/-- 改写后证明S.subDep的上界。 -/
theorem subDepBound_4 {t C₀} (h : S.GeneralPositionA t C₀) (ω : ι → ℝ≥0) (γ : ℝ) : S.subDep t (S.submDep_12 ω γ) ≤ S.existsAlgebraicIndepOnInjective t (S.subAux_74 ω γ) := by
  rw [submDep_12, ← S.h.dist.signE _ S.cutValuePosLe _ fun l => (ω l).coe_nonneg]
  exact S.subDepBound_5 h (S.leSupRightSupLeLe_2 ω γ).1 (ProbabilityMono.submDepLeFinrankBound_2 h ω γ)
/-- 由线性关系推出秩的上界。 -/
theorem subLeFIff (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : rank (S.subAux_73 z T θ) - rank (S.X.psIdl S.P) ≤ (exCastSubmat (fIff dep) S.κ).real
    (S.P.subringAux_55 (CoeffEvalCond (fun β => eval3 (evalEqZero3 dep T) β) (θ + Fintype.card (WCP.inrE dep) * S.P.Δ) S.P.N)) :=
  ProbabilityMono.aevalEqLeReal S.X S.P (by linarith [S.factorialBoundValuePosLe]) _ _ θ
/-- 由subLeAnalyticAt推出秩的上界。 -/
theorem subLeAnalyticAt_2 (ω : ι → ℝ≥0) (γ : ℝ) : rank (S.subAux_74 ω γ) - rank (S.X.psIdl S.P) ≤
    S.X.analyticAtA S.P - (exCastSubmat (fIff dep) S.κ).real (S.P.subringAux_55 (CoeffEvalCond (fun β => ω β.1.1) (γ - 1) S.P.N)) :=
  ProbabilityMono.subLeAnalyticAt S.X S.P _ γ
end ResidueParameter
/-- 由线性关系推出RLat.rkDist的上界。 -/
theorem depLeAnalyticAt (dep : ι → ℕ) (C₀ : ℝ) : DepCond_6 dep fun S C => ∀ t, S.GeneralPositionA t C₀ → ∀ z T θ, (evalEqZero3 dep T).Nonempty →
    RLat.rkDist (S.existsAlgebraicIndepOnInjective t (S.subAux_73 z T θ)) (S.subDep t (S.submDep_11 z T θ)) ≤ C * S.P.ε * S.X.analyticAtA S.P := by
  obtain ⟨C₁, ε₀, hC₁, hε₀, existsAlgebraicIndepOnInjective⟩ := zBound dep C₀
  obtain ⟨C₂, hC₂, cardBd2⟩ := ProbabilityMono.submLeZMod dep
  obtain ⟨C₃, hValuePos_31, count⟩ := ProbabilityMono.cardBound_94 dep C₀
  refine ⟨C₁ + 20 * Fintype.card (WCP.inrE dep) + C₂ + C₃ + 4 * |C₀|, ε₀, by positivity, hε₀,
    fun S hε t h z T θ hT => ?_⟩
  have hτ := ProbabilityMono.submGtAevalEq hT
  have wide : (Fintype.card (WCP.inrE dep) : ℝ) * 1 ≤ Fintype.card (WCP.inrE dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have nonneg : (0 : ℝ) ≤ Fintype.card (WCP.inrE dep) := Nat.cast_nonneg _
  set θ' := θ - 3 * Fintype.card (WCP.inrE dep) * S.P.Δ with hIcoMem
  have below := S.subDepBound_3 h z T θ
  have hIioE := ProbabilityMono.leRflSubmLe S t (ProbabilityMono.distSubmLe S z T (show θ' ≤ θ by linarith))
  have triA := RLat.relBd4 (S.existsAlgebraicIndepOnInjective t (S.subAux_73 z T θ)) (S.subDep t (S.submDep_11 z T θ')) (S.subDep t (S.submDep_11 z T θ))
  rw [RLat.supInfCommEq _ (S.subDep t (S.submDep_11 z T θ')), RLat.subE3 below, RLat.subE3 hIioE] at triA
  simp only [subCardEq, ProbabilityMono.finrankEq_7, ProbabilityMono.finrankEqAevalEq] at triA
  have len := (abs_le.1 (existsAlgebraicIndepOnInjective S hε t h _ (S.leSupRightSupLeLe z T θ).1 (S.leSupRightSupLeLe z T θ).2)).2
  have szZMod := S.subLeFIff z T θ
  have flat := (abs_le.1 (ProbabilityMono.depLeCard S (fun β => eval3 (evalEqZero3 dep T) β) (θ + Fintype.card (WCP.inrE dep) * S.P.Δ))).2
  have cut := (ProbabilityMono.zModBound_5 S _ (c := θ + Fintype.card (WCP.inrE dep) * S.P.Δ) (N₁ := S.P.N) (by linarith)
    (by linarith)).trans (cardBd2 S _ θ' hτ)
  have low := ProbabilityMono.zModLeAnalyticAt h hτ θ'
  have high := count S t h _ θ θ' hτ (by linarith)
  linarith
/-- 由线性关系推出RLat.rkDist的上界。 -/
theorem elimInrGe (dep : ι → ℕ) (C₀ : ℝ) : DepCond_6 dep fun S C => ∀ t, S.GeneralPositionA t C₀ → ∀ (ω : ι → ℝ≥0) γ, (∀ l, ω l ≤ 1) →
    (∃ β : WCP.inrE dep, 1 / 2 ≤ ω β.1.1) →
    RLat.rkDist (S.existsAlgebraicIndepOnInjective t (S.subAux_74 ω γ)) (S.subDep t (S.submDep_12 ω γ)) ≤ C * S.P.ε * S.X.analyticAtA S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, existsAlgebraicIndepOnInjective⟩ := zBound dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, all⟩ := disjointUnionA dep C₀
  obtain ⟨C₃, hValuePos_31, count⟩ := ProbabilityMono.cardBound_94 dep C₀
  refine ⟨C₁ + 20 * Fintype.card (WCP.inrE dep) + C₂ + C₃, min ε₁ ε₂, by positivity, lt_min hε₁ hε₂,
    fun S hε t h ω γ hω mulReal => ?_⟩
  have hτ : ProbabilityMono.sm3 fun β : WCP.inrE dep => (ω β.1.1 : ℝ) :=
    ⟨fun β => ⟨(ω _).2, hω _⟩, mulReal.imp fun β hβ => by exact_mod_cast hβ⟩
  have wide : (Fintype.card (WCP.inrE dep) : ℝ) * 1 ≤ Fintype.card (WCP.inrE dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have one : (1 : ℝ) ≤ Fintype.card (WCP.inrE dep) := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨mulReal.choose⟩)
  rw [RLat.supInfCommEq, RLat.subE3 (S.subDepBound_4 h ω γ), subCardEq, subCardEq, ProbabilityMono.finrankEq_7]
  have len := (abs_le.1 (existsAlgebraicIndepOnInjective S (hε.trans (min_le_left _ _)) t h _ (S.leSupRightSupLeLe_2 ω γ).1 (S.leSupRightSupLeLe_2 ω γ).2)).2
  have szZMod := S.subLeAnalyticAt_2 ω γ
  have flat := (abs_le.1 (ProbabilityMono.depLeCard S (fun β => ω β.1.1) (γ - 1))).1
  have fueterPolyaConjectureStatement := (abs_le.1 (all S (hε.trans (min_le_right _ _)) t h)).1
  have dim := mul_le_mul_of_nonneg_right (ProbabilityMono.cardLeFinrank_3 S ω γ) (CRL.padicNonneg (S.oneLeVal t))
  have high := count S t h _ γ (γ - 1) hτ (by linarith)
  rw [subCardEq] at dim
  linarith
end APF.PPM.WittGeo
end
end

/- P.M64699 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.OfDiscreteIco
open UFTopUnif IdxDiscrete
variable {R : UFTopUnif} {σ κ τ : Type} [Fintype σ] [Fintype κ] [Fintype τ]
/-- 由comp推出Tendsto。 -/
theorem tendstoGtLog_8 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendstoFilter
/-- 由comp推出对数至少为一。 -/
theorem oneLeLog_13 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Real.log (R.J i) :=
  (Real.tendsto_log_atTop.comp tendstoFilter).eventually_ge_atTop 1
/-- 由多项式不等式推出R.J的上界。 -/
theorem expBound_138 {z : ℕ → ℝ} (hz : R.FilterLogCond z) : ∀ᶠ i in (R.U : Filter ℕ), R.J i ≤ Real.exp (z i) := by
  filter_upwards [hz.1, oneLeLog_13, valuePos_18] with i h₁ h₂ hJA
  rw [← Real.log_le_iff_le_exp hJA]
  rw [logA17] at h₁
  nlinarith
/-- 由线性关系推出R.FilterRealCond。 -/
theorem expGt_4 {x y : ℕ → ℝ} {a c : ℕ → ℕ} (hx : R.FilterLogCond x) (h : ∀ᶠ i in (R.U : Filter ℕ),
    1 ≤ c i ∧ R.J i * c i ≤ Real.exp (y i) ∧ R.J i * (a i * Real.exp (y i)) ≤ c i * Real.exp (x i)) :
    R.FilterRealCond fun i => 2 * (a i * Real.exp (y i) / c i + 1) / Real.exp (x i) + 2 * c i / Real.exp (y i) +
      2 * c i / Real.exp (x i + Real.log (c i)) := by
  refine FilterRealCond.add (FilterRealCond.add ?_ (expGt_6 (h.mono fun _ h => h.2.1))) (expGt_6 ?_)
  · refine fEq_5 (mulOneDivIsBigOReflGt 4) (fun i => by positivity) ?_
    filter_upwards [h, expBound_138 hx, valuePos_18] with i h hx hJA
    have hc : (0 : ℝ) < c i := by exact_mod_cast h.1
    have h₁ : R.J i * (a i * Real.exp (y i) / c i) ≤ Real.exp (x i) := by
      rw [← mul_div_assoc, div_le_iff₀' hc]
      exact h.2.2
    rw [div_le_div_iff₀ (Real.exp_pos _) hJA]
    linarith
  · filter_upwards [h, expBound_138 hx] with i h hx
    have hc : (0 : ℝ) < c i := by exact_mod_cast h.1
    rw [Real.exp_add, Real.exp_log hc]
    gcongr
/-- 改写后证明Measure.pi恒等式。 -/
theorem measureEqProd_2 (μ : σ → Measure ℤ) [∀ α, IsProbabilityMeasure (μ α)] {α γ : σ} (hNeA : α ≠ γ) :
    (Measure.pi μ).map (fun v => (v α, v γ)) = (μ α).prod (μ γ) := by
  have h := (iIndepFun_pi (μ := μ) (X := fun _ x => x) fun _ => aemeasurable_id).indepFun hNeA
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply α).aemeasurable
    (measurable_pi_apply γ).aemeasurable).1 h, (measurePreserving_eval μ α).map_eq, (measurePreserving_eval μ γ).map_eq]
/-- 沿滤子验证R.MesUnif。 -/
theorem addGtLog_4 {Z : σ → smVarieties} {z : σ → ℕ → ℝ} (h : R.LocMeasureCond_2 Z z) {α γ : σ} (hNeA : α ≠ γ) {a c : ℕ → ℕ}
    (hac : ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (a i) (c i))
    (hc : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ c i ∧ R.J i * c i ≤ Real.exp (z γ i) ∧
      R.J i * (a i * Real.exp (z γ i)) ≤ c i * Real.exp (z α i))
    (hs : R.FilterLogCond fun i => z α i + Real.log (c i)) :
    R.MesUnif (coeffEqSupp c • Z α + coeffEqSupp a • Z γ) fun i => z α i + Real.log (c i) := by
  refine monoValueNonneg_4 (fun i => ((h.1 α i).evalEqZero (h.1 γ i)).comp fun v => c i * v.1 + a i * v.2) hs ?_
  refine ((h.measureGt_2 fun i v => (c i : ℤ) * v α + a i * v γ).add (expGt_4 (h.2.1 α) hc)).mono'
    (Eventually.of_forall fun _ => valNonneg27 _ _) ?_
  filter_upwards [hac, hc] with i hac hc
  refine (addBd17 _ _ _).trans (add_le_add le_rfl ?_)
  have := measureLeExp_7 (z α i) (z γ i) hc.1 hac
  rwa [← measureEqProd_2 (fun α => mes4 (z α i)) hNeA, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    at this
/-- 沿滤子验证R.FilterRealCond。 -/
theorem measureGt_3 {z : ℕ → ℝ} {t : ℝ} (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) {Q : ℕ → ℕ}
    (h1 : ∀ i, 1 ≤ Q i) (hE : R.FilterExp2 (coeffEqSupp Q)) (hQ : Q = 1 ∨ R.logLeRk2 (fun i => Real.log (Q i)) < t) :
    R.FilterRealCond fun i => fderivEqAdd ((mes4 (z i)).map fun x => x % (Q i : ℤ)) (mesAux6 (Q i)) := by
  rcases hQ with hQ | hQ
  · simp only [hQ, Pi.one_apply, Nat.cast_one, mes14, valEqZero39]
    exact zeroGt
  refine (expGt_6 ?_).mono (fun _ => valNonneg27 _ _) fun i => mesLeExp _ (h1 i)
  have h₁ := tendstoGtLog_8.add hE.filterGtLog.1
  rw [zero_add] at h₁
  filter_upwards [h₁.eventually_lt hz hQ, valuePos_18] with i hi hJA
  have hAevalGtElim : (0 : ℝ) < Q i := by exact_mod_cast h1 i
  rw [← add_div, div_lt_div_iff_of_pos_right hJA, ← Real.log_mul hJA.ne' hAevalGtElim.ne'] at hi
  exact ((Real.log_lt_iff_lt_exp (mul_pos hJA hAevalGtElim)).1 hi).le
/-- 逐点验证R.subfieldAux_2。 -/
theorem subfieldGtElim_2 {X Y : κ → smVarieties} {W : τ → smVarieties} {x y : ℕ → ℝ} {w : τ → ℕ → ℝ} {u : ℕ → ℕ}
    (h : R.LocMeasureCond_2 (Sum.elim X (Sum.elim Y W)) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w)))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧ R.J i * u i ≤ Real.exp (y i) ∧
      R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i)) {t t' : ℝ}
    (ht : Tendsto (fun i => (x i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t))
    (ht' : Tendsto (fun i => (y i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t')) :
    R.subfieldAux_2 (Sum.elim (fun k => coeffEqSupp u • X k + Y k) (Sum.elim X W))
      (Sum.elim (fun _ => t) (Sum.elim (fun _ => t') fun β => R.logLeRk2 (w β))) := by
  intro Q h1 hE hQ
  have h1Core : ∀ s i, (1 : ℤ) ≤ Q s i := fun s i => by exact_mod_cast h1 s i
  let φ : ℕ → κ → ℤ × ℤ → ℤ × ℤ := fun i k v => ((u i * v.1 + v.2) % Q (.inl k) i, v.1 % Q (.inr (.inl k)) i)
  let ψ : ℕ → τ → ℤ → ℤ := fun i β v => v % Q (.inr (.inr β)) i
  have pair27 : ∀ k, R.FilterRealCond fun i => fderivEqAdd (((mes4 (x i)).prod (mes4 (y i))).map (φ i k))
      ((mesAux6 (Q (.inl k) i)).prod (mesAux6 (Q (.inr (.inl k)) i))) := fun k => by
    have hx : R.FilterLogCond x := h.2.1 (.inl k)
    refine ((expGt_4 (a := fun _ => 1) hx hu).add ((measureGt_3 ht (h1 (.inl k)) (hE _) (hQ _)).add
      (measureGt_3 ht' (h1 (.inr (.inl k))) (hE _) (hQ _)))).mono' (Eventually.of_forall fun _ => valNonneg27 _ _) ?_
    filter_upwards [hu] with i hu using measureLeExp_5 _ _ hu.1 (h1Core _ _) (h1Core _ _)
  have hW : ∀ β, R.FilterRealCond fun i => fderivEqAdd ((mes4 (w β i)).map (ψ i β)) (mesAux6 (Q (.inr (.inr β)) i)) := fun β =>
    have hw : R.FilterLogCond (w β) := h.2.1 (.inr (.inr β))
    measureGt_3 hw.tendstoGtTop5 (h1 _) (hE _) (hQ (.inr (.inr β)))
  have hmapAux := h.measureGt_2 fun i v =>
    liE (fun k => φ i k (v (.inl k), v (.inr (.inl k))), fun β => ψ i β (v (.inr (.inr β))))
  refine (hmapAux.add ((FilterRealCond.mprA pair27).add (FilterRealCond.mprA hW))).mono (fun _ => valNonneg27 _ _) fun i => ?_
  have := fun s => isProbMeasMeas (h1Core s i)
  have hglue := measureLeInl (fun s => mes4 (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w) s i))
    (fun s => mesAux6 (Q s i)) (φ i) (ψ i)
  simp only [Sum.elim_inl, Sum.elim_inr] at hglue
  refine (addBd17 _ _ _).trans (add_le_add (le_of_eq ?_) hglue)
  refine congrArg (fun F => fderivEqAdd (prodMes.map F) _) (funext fun ω => funext fun s => ?_)
  rcases s with k | k | β <;> rfl
end APF.Ultralimits.OfDiscreteIco
end

/- P.M67877 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal
namespace APF.Ultralimits.OfDiscreteIco
open ResGeo (coordIdx coordVar)
/-- 分情形证明prodMes.map恒等式。 -/
theorem mes16 {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {E : MSS → ∀ α, ZMod (q α)} (h : LocU E) :
    prodMes.map (fun ω α => ((E ω α).val : ℤ)) = Measure.pi fun α => mesAux6 (q α) := by
  have := fun α => isProbMeasMeas (u := q α) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (q α)))
  have l : Loc fun ω α => ((E ω α).val : ℤ) := h.1.comp fun x α => ((x α).val : ℤ)
  refine Measure.ext_of_singleton fun c => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), Measure.pi_singleton,
    ENNReal.toReal_prod, ← measureReal_def, map_measureReal_apply (msA l) MeasurableSet.of_discrete]
  have hc : ∀ α, (Set.Ico (0 : ℤ) (q α)).ncard = q α := fun α => by
    rw [← Finset.coe_Ico, Set.ncard_coe_finset]
    simp
  simp only [← measureReal_def, unifEqNcard2 (Set.finite_Ico _ _), hc]
  by_cases hinAux : ∀ α, c α ∈ Set.Ico (0 : ℤ) (q α)
  · have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = {ω | E ω = fun α => (c α : ZMod (q α))} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
      refine forall_congr' fun α => ⟨fun h' => by rw [← h', Int.cast_natCast, ZMod.natCast_zmod_val], fun h' => ?_⟩
      rw [h', ZMod.val_intCast, Int.emod_eq_of_lt (hinAux α).1 (hinAux α).2]
    rw [e]
    refine (h.2 _).trans ?_
    simp [hinAux]
  · obtain ⟨α, hα⟩ := not_forall.1 hinAux
    have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => hα ?_
      rw [← Set.mem_singleton_iff.1 hω]
      exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt _)⟩
    rw [e, measureReal_empty, Finset.prod_eq_zero (Finset.mem_univ α) (by simp [hα])]
variable {κ σ ι : Type} [Fintype κ] [Fintype σ] [DecidableEq ι] (detCol : σ → ι) (c : κ → ι) {Q : κ → ℕ}
/-- 由整数约束推出所需的F存在。 -/
theorem flatLeCard (hQ : ∀ b, 2 ≤ Q b) (hc : Pairwise fun b b' => Nat.Coprime (Q b) (Q b')) (idx : κ × σ ↪ ℕ) :
    ∃ F : MSS → σ → ℤ, Loc F ∧ (prodMes.map F = Measure.pi fun α => mesAux6 (∏ b with c b = detCol α, Q b : ℕ)) ∧
      ∀ b α, detCol α = c b → ∀ ω ω' : MSS, ω (coordIdx (Q b) (idx (b, α))) = ω' (coordIdx (Q b) (idx (b, α))) →
        F ω α ≡ F ω' α [ZMOD Q b] := by
  classical
  have e : ∀ α, ∏ b with c b = detCol α, Q b = ∏ b : {b // c b = detCol α}, Q b := fun α =>
    Finset.prod_subtype _ (by simp) _
  simp only [e]
  have : ∀ b, NeZero (Q b) := fun b => ⟨by have := hQ b; omega⟩
  have : ∀ α, NeZero (∏ b : {b // c b = detCol α}, Q b) := fun α => ⟨Finset.prod_ne_zero_iff.2 fun b _ => NeZero.ne _⟩
  let evalLeN := fun α => ZMod.prodEquivPi (fun b : {b // c b = detCol α} => Q b) fun b b' h => hc (Subtype.coe_ne_coe.2 h)
  let comapFiniteIndex : (Σ α, {b // c b = detCol α}) ↪ ℕ := ⟨fun p => idx (p.2, p.1), by
    rintro ⟨α, b, hb⟩ ⟨α', b', hb'⟩ h
    obtain ⟨rfl, rfl⟩ : b = b' ∧ α = α' := Prod.ext_iff.1 (idx.injective h)
    rfl⟩
  have hE := (coordGt3 (fun p : Σ α, {b // c b = detCol α} => Q p.2) (fun p => hQ _) comapFiniteIndex).comp (ResGeo.uniqueSymmApply
    ((Equiv.piCurry fun α (b : {b // c b = detCol α}) => ZMod (Q b)).trans
      (Equiv.piCongrRight fun α => (evalLeN α).symm.toEquiv)))
  refine ⟨_, hE.1.comp fun x α => ((x α).val : ℤ), mes16 hE, fun b α hb ω ω' h => ?_⟩
  have hrootsAux_9 : ∀ x, (((ZMod.val x : ℕ) : ℤ) : ZMod (Q b)) = evalLeN α x ⟨b, hb.symm⟩ := fun x => by
    rw [Int.cast_natCast, ZMod.natCast_val]
    exact ((ZMod.prodEquivPi_apply (fun b : {b // c b = detCol α} => Q b) _ x ⟨b, hb.symm⟩).trans
      (ZMod.castHom_apply _)).symm
  have key : ∀ ω : MSS, ((((evalLeN α).symm fun b => coordVar (Q b) (idx (b, α)) ω).val : ℤ) : ZMod (Q b)) =
      coordVar (Q b) (idx (b, α)) ω := fun ω => by
    have := congrFun ((evalLeN α).apply_symm_apply fun b => coordVar (Q b) (idx (b, α)) ω) ⟨b, hb.symm⟩
    exact (hrootsAux_9 _).trans this
  refine (ZMod.intCast_eq_intCast_iff _ _ _).1 ((key ω).trans (Eq.trans ?_ (key ω').symm))
  simp only [coordVar, h]
/-- 用反证法证明所需的g存在。 -/
theorem exetaleChart {Z : σ → MSS → ℤ} (l : ∀ α, Loc (Z α)) (hQ : ∀ b, 2 ≤ Q b)
    (hc : Pairwise fun b b' => Nat.Coprime (Q b) (Q b')) (idx : κ × σ ↪ ℕ) :
    ∃ g : APF.ResGeo.MixRen, ∀ b α, detCol α = c b → ∀ h : APF.ResGeo.MixRen,
      (∀ ω, (g⁻¹ * h * g : APF.ResGeo.MixRen).1 ω (coordIdx (Q b) (idx (b, α))) = ω (coordIdx (Q b) (idx (b, α)))) →
      prodMes.real {ω | ¬ Z α ω ≡ moveVar h (Z α) ω [ZMOD Q b]} ≤
        2 * fderivEqAdd (prodMes.map fun ω α => Z α ω % (∏ b with c b = detCol α, Q b : ℕ))
          (Measure.pi fun α => mesAux6 (∏ b with c b = detCol α, Q b : ℕ)) := by
  obtain ⟨F, lF, hF, hres⟩ := flatLeCard detCol c hQ hc idx
  have locAux_68 : Loc fun ω α => Z α ω % (∏ b with c b = detCol α, Q b : ℕ) :=
    (ResGeo.Loc.prodSubms l).comp fun x α => x α % (∏ b with c b = detCol α, Q b : ℕ)
  obtain ⟨g, hg⟩ := realBd2 lF locAux_68
  rw [hF, absMesEq] at hg
  refine ⟨g, fun b α hb h hh => ?_⟩
  set suppLeLog : MSS → Prop := fun ω => moveVar g F ω ≠ fun α => Z α ω % (∏ b with c b = detCol α, Q b : ℕ) with hUnivGtGood
  have hLocEq_21 : Loc suppLeLog := ((lF.locA g).evalEqZero locAux_68).comp fun v => v.1 ≠ v.2
  have hgood : ∀ ω, ¬ suppLeLog ω → F (g.1.symm ω) α ≡ Z α ω [ZMOD Q b] := fun ω hω => by
    rw [show F (g.1.symm ω) α = _ from congrFun (not_not.1 hω) α]
    refine (Int.mod_modEq _ _).of_dvd (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem _ ?_))
    simp [hb]
  have hsub : {ω | ¬ Z α ω ≡ moveVar h (Z α) ω [ZMOD Q b]} ⊆ {ω | suppLeLog ω} ∪ {ω | moveVar h suppLeLog ω} := fun ω hω => by
    by_contra hcon
    obtain ⟨h₁, h₂⟩ := not_or.1 hcon
    refine hω ((hgood ω h₁).symm.trans ((hres b α hb _ _ ?_).trans (hgood _ h₂)))
    rw [← hh (g.1.symm (h.1.symm ω))]
    simp [Equiv.Perm.inv_def]
  have homMove : prodMes.real {ω | moveVar h suppLeLog ω} = prodMes.real {ω | suppLeLog ω} := ResGeo.locE2 h hLocEq_21
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [homMove, two_mul]
  exact add_le_add hg hg
end APF.Ultralimits.OfDiscreteIco
end

/- P.M40987 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
namespace UFTopUnif
open IdxDiscrete OfDiscreteIco
variable {R : UFTopUnif} {κ τ : Type} [Fintype κ] [Fintype τ]
/-- 汇集hElimGt、idealQuotient等数据。 -/
structure IsCMCond (R : UFTopUnif) (X Y : κ → smVarieties) (W : τ → smVarieties) (x y : ℕ → ℝ) (w : τ → ℕ → ℝ) (u : ℕ → ℕ) : Prop where
  hElimGt : R.LocMeasureCond_2 (Sum.elim X (Sum.elim Y W)) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w))
  idealQuotient : ∀ᶠ i in (R.U : Filter ℕ), x i = y i + 2 * Real.log (R.J i)
  hLogBound_4 : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i ∧ Real.log (u i) + Real.log (R.J i) ≤ y i
  depth : 0 < R.logLeRk2 fun i => Real.log (u i)
  transLt : R.FilterLogCond y
  size : R.FilterLogCond fun i => x i + Real.log (u i)
variable {X Y : κ → smVarieties} {W : τ → smVarieties} {x y w u}
/-- 由线性关系推出Tendsto。 -/
private theorem IsCMCond.tendstoGtLog_27 (h : R.IsCMCond X Y W x y w u) : Tendsto (fun i => Real.log (u i) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.logLeRk2 fun i => Real.log (u i))) := by
  obtain ⟨c, -, hc⟩ := h.transLt.2
  refine (FilterExp2.filterGtLog ⟨c, ?_⟩).1
  filter_upwards [hc, h.hLogBound_4, oneLeLog_13] with i hc hu hJA
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu.1.trans_lt' two_pos
  rw [Int.cast_natCast, Nat.abs_cast, ← Real.log_le_iff_le_exp hu0]
  linarith [hu.2]
/-- 改写后证明Tendsto。 -/
private theorem IsCMCond.tendstoGtFilter_5 (h : R.IsCMCond X Y W x y w u) :
    Tendsto (fun i => x i / R.J i) (R.U : Filter ℕ) (𝓝 (R.logLeRk2 y)) := by
  have := h.transLt.tendstoGtTop5.add (tendstoGtLog_8.const_mul 2)
  rw [mul_zero, add_zero] at this
  refine this.congr' (h.idealQuotient.mono fun i hi => ?_)
  simp only [hi, add_div, mul_div_assoc]
/-- 化简后证明Tendsto。 -/
private theorem IsCMCond.tendstoGtLog_20 (h : R.IsCMCond X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t + R.logLeRk2 fun i => Real.log (u i))) := by
  simpa only [add_div] using hz.add h.tendstoGtLog_27
/-- 化简后证明Tendsto。 -/
private theorem IsCMCond.tendstoGtLog_21 (h : R.IsCMCond X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t - R.logLeRk2 fun i => Real.log (u i))) := by
  simpa only [sub_div] using hz.sub h.tendstoGtLog_27
/-- 由线性关系推出指数至少为一。 -/
private theorem IsCMCond.oneLeExp_8 (h : R.IsCMCond X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (y i) ∧ R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i) := by
  filter_upwards [h.idealQuotient, h.hLogBound_4, oneLeLog_13, valuePos_18] with i hx hu hl hJA
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu.1.trans_lt' two_pos
  have hlu := Real.log_natCast_nonneg (u i)
  rw [Nat.cast_one, one_mul, ← Real.exp_log hu0, ← Real.exp_log hJA, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, Real.exp_le_exp]
  exact ⟨by omega, by linarith [hu.2], by linarith⟩
/-- 由线性关系推出指数至少为一。 -/
private theorem IsCMCond.oneLeExp_4 (h : R.IsCMCond X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (x i) ∧ R.J i * ((1 : ℕ) * Real.exp (x i)) ≤ u i * Real.exp (y i) := by
  have h3 := tendstoGtLog_8 (R := R).const_mul 3
  rw [mul_zero] at h3
  filter_upwards [h.idealQuotient, h.hLogBound_4, oneLeLog_13, valuePos_18, h3.eventually_lt h.tendstoGtLog_27 h.depth]
    with i hx hu hl hJA hd
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu.1.trans_lt' two_pos
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hJA] at hd
  rw [Nat.cast_one, one_mul, ← Real.exp_log hu0, ← Real.exp_log hJA, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, Real.exp_le_exp]
  exact ⟨by omega, by linarith [hu.2], by linarith⟩
/-- 由线性关系推出R.FilterLogCond。 -/
private theorem IsCMCond.logGt_2 (h : R.IsCMCond X Y W x y w u) : R.FilterLogCond fun i => y i + Real.log (u i) := by
  obtain ⟨c, hc, hx⟩ := h.size.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [h.transLt.1] with i hi using hi.trans (le_add_of_nonneg_right (Real.log_natCast_nonneg _))
  · filter_upwards [hx, h.idealQuotient, oneLeLog_13] with i h₁ h₂ h₃
    linarith
/-- 逐点验证系数恒等式。 -/
private theorem zEq_49 (Z : smVarieties) : coeffEqSupp (fun _ => 1) • Z = Z := by
  funext i ω
  simp
/-- 化简后证明R.MesUnif。 -/
theorem IsCMCond.addGtLog_3 (h : R.IsCMCond X Y W x y w u) (k : κ) :
    R.MesUnif (X k + coeffEqSupp u • Y k) fun i => y i + Real.log (u i) := by
  have := addGtLog_4 h.hElimGt (α := .inr (.inl k)) (γ := .inl k) (by simp) (a := fun _ => 1)
    (Eventually.of_forall fun i => Nat.coprime_one_left (u i)) h.oneLeExp_4 h.logGt_2
  rwa [zEq_49, add_comm] at this
/-- 化简后证明R.MesUnif。 -/
theorem IsCMCond.addGtLog_2 (h : R.IsCMCond X Y W x y w u) (k : κ) :
    R.MesUnif (coeffEqSupp u • X k + Y k) fun i => x i + Real.log (u i) := by
  have := addGtLog_4 h.hElimGt (α := .inl k) (γ := .inr (.inl k)) (by simp) (a := fun _ => 1)
    (Eventually.of_forall fun i => Nat.coprime_one_left (u i)) h.oneLeExp_8 h.size
  rwa [zEq_49] at this
/-- 由线性关系推出对数的上界。 -/
theorem IsCMCond.logEq_32 (h : R.IsCMCond X Y W x y w u) : R.logLeRk2 (fun i => Real.log (u i)) ≤ R.logLeRk2 y ∧ R.logLeRk2 x = R.logLeRk2 y ∧
    R.logLeRk2 (fun i => x i + Real.log (u i)) = R.logLeRk2 y + R.logLeRk2 (fun i => Real.log (u i)) ∧
    R.logLeRk2 (fun i => y i + Real.log (u i)) = R.logLeRk2 y + R.logLeRk2 fun i => Real.log (u i) := by
  refine ⟨le_of_tendsto_of_tendsto h.tendstoGtLog_27 h.transLt.tendstoGtTop5 ?_, limsupReal h.tendstoGtFilter_5,
    limsupReal (h.tendstoGtLog_20 h.tendstoGtFilter_5), limsupReal (h.tendstoGtLog_20 h.transLt.tendstoGtTop5)⟩
  filter_upwards [h.hLogBound_4, oneLeLog_13, valuePos_18] with i hu hl hJA
  exact div_le_div_of_nonneg_right (by linarith [hu.2]) hJA.le
/-- 逐点验证R.subfieldAux_2。 -/
theorem IsCMCond.subfieldGtElim (h : R.IsCMCond X Y W x y w u) :
    R.subfieldAux_2 (Sum.elim (fun k => X k + coeffEqSupp u • Y k) (Sum.elim Y W))
      (Sum.elim (fun _ => R.logLeRk2 y + R.logLeRk2 fun i => Real.log (u i))
        (Sum.elim (fun _ => R.logLeRk2 y - R.logLeRk2 fun i => Real.log (u i)) fun β => R.logLeRk2 (w β))) := by
  have hswap : R.LocMeasureCond_2 (Sum.elim Y (Sum.elim X W)) (Sum.elim (fun _ => y) (Sum.elim (fun _ => x) w)) := by
    let e : κ ⊕ κ ⊕ τ → κ ⊕ κ ⊕ τ := Sum.elim (fun k => .inr (.inl k)) (Sum.elim .inl fun β => .inr (.inr β))
    have he : Function.Involutive e := by rintro (k | k | β) <;> rfl
    convert h.hElimGt.comp ⟨e, he.injective⟩ using 1 <;> funext s <;> rcases s with k | k | β <;> rfl
  simpa only [add_comm (X _)] using
    subfieldGtElim_2 hswap h.oneLeExp_4 (h.tendstoGtLog_20 h.transLt.tendstoGtTop5) (h.tendstoGtLog_21 h.tendstoGtFilter_5)
/-- 由h.hElimGt推出R.subfieldAux_2。 -/
theorem IsCMCond.subfieldGtElim_3 (h : R.IsCMCond X Y W x y w u) :
    R.subfieldAux_2 (Sum.elim (fun k => coeffEqSupp u • X k + Y k) (Sum.elim X W))
      (Sum.elim (fun _ => R.logLeRk2 y + R.logLeRk2 fun i => Real.log (u i))
        (Sum.elim (fun _ => R.logLeRk2 y - R.logLeRk2 fun i => Real.log (u i)) fun β => R.logLeRk2 (w β))) :=
  subfieldGtElim_2 h.hElimGt h.oneLeExp_8 (h.tendstoGtLog_20 h.tendstoGtFilter_5) (h.tendstoGtLog_21 h.transLt.tendstoGtTop5)
/-- 由定义得所需的H存在。 -/
theorem existsProjectiveVarietiesReal_2 {σ ι : Type} [Fintype σ] [DecidableEq κ] [DecidableEq ι] {Z : σ → smVarieties} (l : ∀ α i, Loc (Z α i))
    (detCol : σ → ι) (c : κ → ι) (Q : κ → ℕ → ℕ) (hQ : ∀ᶠ i in (R.U : Filter ℕ), (∀ b, 2 ≤ Q b i) ∧
      Pairwise fun b b' => Nat.Coprime (Q b i) (Q b' i))
    (hu : R.MeasureUniformOnCond_3 Z fun α i => ∏ b with c b = detCol α, Q b i) :
    ∃ H : κ → Set ProjVarsAux, ProjectiveVarietiesPairwiseCond H ∧ ∀ b, ∀ g ∈ H b, ∀ α, detCol α = c b → R.RealZMODCond (Q b) (Z α) (g • Z α) := by
  obtain ⟨idx⟩ := nonempty_embedding_nat (κ × σ)
  let I : κ → ℕ → Finset MAI := fun b i => Finset.univ.image fun α => ResGeo.coordIdx (Q b i) (idx (b, α))
  choose! g hg using fun i (hi : (∀ b, 2 ≤ Q b i) ∧ Pairwise fun b b' => Nat.Coprime (Q b i) (Q b' i)) =>
    exetaleChart detCol c (fun α => l α i) hi.1 hi.2 idx
  refine ⟨_, ⟨g, I, fun i b b' hb => ?_, fun _ => rfl⟩, fun b h hh α hα => ?_⟩
  · refine Finset.disjoint_left.2 fun m hm hm' => ?_
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨α', -, e⟩ := Finset.mem_image.1 hm'
    exact hb (congrArg Prod.fst (idx.injective (congrArg Prod.snd e))).symm
  · refine (FilterRealCond.algMapA6 hu 2).mono' (Eventually.of_forall fun _ => measureReal_nonneg) (hQ.mono fun i hi => ?_)
    exact hg i hi b α hα (h i) fun ω => hh i ω _ (Finset.mem_image_of_mem _ (Finset.mem_univ α))
end UFTopUnif
end APF.Ultralimits
end

/- P.M68977 -/
/- 用维特向量标架和格拉姆矩阵描述模的作用。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
/-- 记录valSr的组成与约束。 -/
inductive valSr
  | fin (u : ℕ → ℕ)
  | inf (u : ℕ → ℕ)
/-- 定义u的取值规则。 -/
def valSr.u : valSr → ℕ → ℕ | .fin u => u | .inf u => u
/-- 定义finInf的取值规则。 -/
def valSr.finInf : valSr → unifOnA | .fin u => coeffEqSupp u | .inf _ => 1
/-- 定义natDeg的取值规则。 -/
def valSr.natDeg : valSr → smVarieties → smVarieties → smVarieties
  | .fin u, X, Y => X + coeffEqSupp u • Y
  | .inf u, X, Y => coeffEqSupp u • X + Y
/-- 取对数定义depth。 -/
noncomputable def valSr.depth (R : UFTopUnif) (𝔭 : valSr) : ℝ := R.logLeRk2 fun i => Real.log (𝔭.u i)
/-- 要求in等条件同时成立。 -/
def valSr.SrLam (R : UFTopUnif) (𝔭 : valSr) : Prop :=
  (∀ᶠ i in (R.U : Filter ℕ), 2 ≤ 𝔭.u i) ∧ R.FilterExp2 (coeffEqSupp 𝔭.u) ∧ ∀ u, 𝔭 = .inf u → 0 < 𝔭.depth R
/-- 定义该量的取值规则。 -/
def valSr.LinearIndependentCond_2 (R : UFTopUnif) : valSr → valSr → Prop
  | .fin u, .fin v => ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (u i) (v i)
  | .inf _, .inf _ => False
  | _, _ => True
/-- 按条件分段定义wt。 -/
def wt (n i : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = n then i else 1
/-- 按条件分段定义top。 -/
def top (n : ℕ) (t : ℝ≥0) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = n then t else 0
/-- 汇集X、isoWithEq等数据。 -/
structure LocalGeometry (R : UFTopUnif) where
  X : Type
  [cone : MetricCone X]
  [act : MulAction ProjVarsAux X]
  isoWithEq : ∀ (g : ProjVarsAux) (x y : X), g • ((APF.Ultralimits.MetricCone.box (x) (y))) = (APF.Ultralimits.MetricCone.box (g • x) (g • y))
  projectiveVarieties_8 : ∀ (g : ProjVarsAux) (t : ℝ≥0) (x : X), g • t • x = t • g • x
  mat11 : ∀ (g : ProjVarsAux) (x y : X), cPair (g • x) (g • y) = cPair x y
  D : X → ℝ
  valNonneg4 : ∀ x, 0 ≤ D x
  natAbsEqMul2 : ∀ (t : ℝ≥0) x, D (t • x) = t * D x
  antisymmInvSmulSmulEq : ∀ (g : ProjVarsAux) x, D (g • x) = D x
  lowerSemicontinuousAux : LowerSemicontinuous D
  bdd : ℝ≥0 → Set X
  clip : ℝ≥0 → X → X
  hClipMemBdd : ∀ A x, clip A x ∈ bdd (2 * A)
  repLeastLe : ∀ A x, D (clip A x) ≤ D x
  shortLipschitzWithLe : ∀ A x, radius (clip A x) ≤ radius x
  tendstoGtAtTop_11 : ∀ x, Tendsto (fun A => clip A x) atTop (𝓝 x)
  bdd_smul : ∀ A (t : ℝ≥0) x, x ∈ bdd A → t • x ∈ bdd (t * A)
  κ : ℝ
  hValuePos_7 : 0 < κ
  K : {σ : Type} → [Fintype σ] → (σ → smVarieties) → (σ × Fin R.n → ℝ≥0) → X
  combEq_2 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → smVarieties), (∀ α, ∃ z, R.MesUnif (Z α) z) → R.MeasureUniformOnCond_2 Z →
    ∃ c : CombAddEqMatrixCombData X (σ × Fin R.n) (cardEqT σ R.n κ), c.comb = K Z
  locLamGt : ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → smVarieties) (e : τ ↪ σ) (a : σ × Fin R.n → ℝ≥0),
    (∀ α, ∃ z, R.MesUnif (Z α) z) → R.MeasureUniformOnCond_2 Z → (∀ p, p.1 ∉ Set.range e → a p = 0) →
    K Z a = K (Z ∘ e) fun p => a (e p.1, p.2)
  impSmulGt : ∀ {σ : Type} [Fintype σ] (Z : σ → smVarieties) (g : ProjVarsAux) a, (∀ α, ∃ z, R.MesUnif (Z α) z) →
    g • K Z a = K (fun α => g • Z α) a
  impLocEq : ∀ {σ : Type} [Fintype σ] (Z Z' : σ → smVarieties) a, (∀ α, ∃ z, R.MesUnif (Z α) z) → (∀ α i, Loc (Z' α i)) →
    (∀ α, R.RealCond_2 (Z α) (Z' α)) → K Z a = K Z' a
  updateEq_2 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → smVarieties) (α γ : σ) (β χ : unifOnA) a, α ≠ γ →
    (∀ α, ∃ z, R.MesUnif (Z α) z) → R.MeasureUniformOnCond_2 Z → R.FilterExp2 β → R.FilterExp2 χ → (∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) →
    (∃ z, R.MesUnif (β • Z α + χ • Z γ) z) → (∀ l, subMemL (fun j => a (α, j)) l ≤ subMemL (fun j => a (γ, j)) l) →
    K (Function.update Z α (β • Z α + χ • Z γ)) a = K Z a
  mulBoundAux_50 : ∀ (Z : smVarieties) z (a : Fin R.n → ℝ≥0), R.MesUnif Z z →
    D (K (fun _ : Unit => Z) fun p => a p.2) ≤ eNNRealLeMetric R.n κ a * R.logLeRk2 z
  B : valSr → Type
  [mBCore : ∀ 𝔭, MetricSpace (B 𝔭)]
  [cBCore : ∀ 𝔭, CAT0 (B 𝔭)]
  [botGt : ∀ 𝔭, MulAction ProjVarsAux (B 𝔭)]
  [iMemRules : ∀ 𝔭, IsIsometricSMul ProjVarsAux (B 𝔭)]
  ν : ∀ 𝔭, X → B 𝔭
  limTop : ∀ 𝔭, X → B 𝔭 → ℝ
  subgroupEquiv_5 : ∀ 𝔭 (g : ProjVarsAux) x, 𝔭.SrLam R → ν 𝔭 (g • x) = g • ν 𝔭 x
  hDistBound : ∀ 𝔭 x y, 𝔭.SrLam R → dist (ν 𝔭 x) (ν 𝔭 y) ≤ dist x y
  hDistEq_3 : ∀ 𝔭 x, 𝔭.SrLam R → dist (ν 𝔭 x) (ν 𝔭 0) = radius x
  distZero : ∀ 𝔭 x, 𝔭.SrLam R → CAT0.IsGeodesicallyConcave (limTop 𝔭 x)
  valueEqZero_54 : ∀ 𝔭 x, 𝔭.SrLam R → limTop 𝔭 x (ν 𝔭 0) = 0
  natAbsEqMul : ∀ 𝔭 (t : ℝ≥0) x p, 𝔭.SrLam R → limTop 𝔭 (t • x) p = t * limTop 𝔭 x p
  subgroupEquiv_6 : ∀ 𝔭 (g : ProjVarsAux) x p, 𝔭.SrLam R → limTop 𝔭 (g • x) (g • p) = limTop 𝔭 x p
  subLeDist_3 : ∀ 𝔭 x y p q, 𝔭.SrLam R → (limTop 𝔭 x p - limTop 𝔭 y p) - (limTop 𝔭 x q - limTop 𝔭 y q) ≤ dist x y * dist p q
  matrixBound_9 : ∀ 𝔭 x z, 𝔭.SrLam R → cPair x z ≤ limTop 𝔭 x (ν 𝔭 z)
  hDistBound_4 : ∀ 𝔭 x p, 𝔭.SrLam R → dist p (ν 𝔭 x) ^ 2 ≤ dist p (ν 𝔭 0) ^ 2 + radius x ^ 2 - 2 * limTop 𝔭 x p
  col : ∀ {ι : Type} [Fintype ι] (𝔭 : ι → valSr) (p : ∀ a, B (𝔭 a)) (x z : X), (∀ a, (𝔭 a).SrLam R) →
    Pairwise (fun a a' => (𝔭 a).LinearIndependentCond_2 R (𝔭 a')) →
    (-D x + ∑ a, (𝔭 a).depth R * limTop _ x (p a)) + (-D z + ∑ a, (𝔭 a).depth R * limTop _ z (p a)) ≤
      -D ((APF.Ultralimits.MetricCone.box (x) (z))) + ∑ a, (𝔭 a).depth R * limTop _ ((APF.Ultralimits.MetricCone.box (x) (z))) (p a)
  distLeE : ∀ (Ps : ℕ → Finset ℕ) x y (e : ℝ), (∀ i, ∀ P ∈ Ps i, P.Prime) → (valSr.fin fun i => ∏ P ∈ Ps i, P).SrLam R →
    (∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → dist (ν (.fin P) x) (ν (.fin P) y) ≤ e) →
    dist (ν (.fin fun i => ∏ P ∈ Ps i, P) x) (ν (.fin fun i => ∏ P ∈ Ps i, P) y) ≤ e
/-- 给出MetricCone的实例。 -/
instance {R : UFTopUnif} (W : LocalGeometry R) : MetricCone W.X := W.cone
/-- 给出MulAction的实例。 -/
instance {R : UFTopUnif} (W : LocalGeometry R) : MulAction ProjVarsAux W.X := W.act
/-- 给出MetricSpace的实例。 -/
instance {R : UFTopUnif} (W : LocalGeometry R) (p : valSr) : MetricSpace (W.B p) := W.mBCore p
/-- 给出CAT0的实例。 -/
instance {R : UFTopUnif} (W : LocalGeometry R) (p : valSr) : CAT0 (W.B p) := W.cBCore p
/-- 给出MulAction的实例。 -/
instance {R : UFTopUnif} (W : LocalGeometry R) (p : valSr) : MulAction ProjVarsAux (W.B p) := W.botGt p
/-- 给出IsIsometricSMul的实例。 -/
instance {R : UFTopUnif} (W : LocalGeometry R) (p : valSr) : IsIsometricSMul ProjVarsAux (W.B p) := W.iMemRules p
namespace LocalGeometry
variable {R : UFTopUnif} (W : LocalGeometry R)
/-- 逐点定义ζ。 -/
def ζ (t : ℝ≥0) (Z : smVarieties) : W.X := W.K (fun _ : Unit => Z) fun p => top R.n t p.2
/-- 取z2A为R.n * W.κ。 -/
def z2A : ℝ := R.n * W.κ
/-- 由W.limTop构造contEqFderiv。 -/
def contEqFderiv (𝔭 : valSr) (z x : W.X) : ℝ := W.limTop 𝔭 z (W.ν 𝔭 x) - cPair x z
/-- 要求W.contEqFderiv为零。 -/
def ScalarColumnImageDepCond (𝔭 : valSr) (S : Set W.X) : Prop := ∀ x ∈ S, ∀ z ∈ S, W.contEqFderiv 𝔭 z x = 0
/-- 要求Set.range。 -/
def RangeValRingCond (𝔭 : valSr) (𝔖 : Set (ℕ → ℝ)) : Prop :=
  ∀ {σ : Type} [Fintype σ] (Z : σ → smVarieties) z, R.LocMeasureCond_2 Z z → (∀ α, z α ∈ 𝔖) → W.ScalarColumnImageDepCond 𝔭 (Set.range (W.K Z))
/-- 要求和式恒等式。 -/
def MatIsSymmCases (𝔭 : valSr) (𝔖 : Set (ℕ → ℝ)) (w w' : ℕ → ℝ) : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → smVarieties) z (α γ : σ) a, α ≠ γ → R.LocMeasureCond_2 Z z → z α = w → z γ = w' →
    (∀ δ, δ ≠ α → δ ≠ γ → z δ ∈ 𝔖) → SubMem (fun j => a (α, j)) (fun j => a (γ, j)) →
    W.ν 𝔭 (W.K (Function.update Z α (Z α + 𝔭.finInf • Z γ)) a) = W.ν 𝔭 (W.K Z a)
/-- 要求R.FilterLogCond等条件同时成立。 -/
def DepLamCond (𝔭 : valSr) (𝔖 : Set (ℕ → ℝ)) (r : ℕ) (z : ℕ → ℕ → ℝ) : Prop :=
  (∀ α ≤ r, z α ∈ 𝔖 ∧ R.FilterLogCond (z α)) ∧ ∀ α < r, W.MatIsSymmCases 𝔭 𝔖 (z α) (z (α + 1)) ∧
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * 𝔭.finInf i * Real.exp (z (α + 1) i) ≤ Real.exp (z α i)
/-- 要求W.RangeValRingCond等条件同时成立。 -/
def ValH (𝔖 : Set (ℕ → ℝ)) (P : ℕ → ℕ) : Prop :=
  W.RangeValRingCond (.fin P) 𝔖 ∧
  (∀ (Z : Fin 2 → smVarieties) z, R.LocMeasureCond_2 Z z → (∀ α, z α ∈ 𝔖) →
    (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
    W.ScalarColumnImageDepCond (.fin P) (Set.range (W.K ![Z 0 + Z 1, Z 0]))) ∧
  ∀ w ∈ 𝔖, ∀ w' ∈ 𝔖,
    (∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (w' i) ≤ Real.exp (w i)) → W.MatIsSymmCases (.fin P) 𝔖 w w'
/-- 汇集m、u等数据。 -/
structure CharZeroInj where
  m : ℕ
  u : Fin m → ℕ → ℕ
  pt : ∀ a, W.B (.fin (u a))
  ok : ∀ a, (valSr.fin (u a)).SrLam R
  pairwise_disjoint_blocks : Pairwise fun a a' => (valSr.fin (u a)).LinearIndependentCond_2 R (.fin (u a'))
  squarefreePull : ∀ a i, Squarefree (u a i)
  fixed : ∃ H : Fin m → Set ProjVarsAux, UFTopUnif.ProjectiveVarietiesPairwiseCond H ∧ ∀ a, ∀ g ∈ H a, g • pt a = pt a
  𝔞 : ℝ
  hValBd : ∀ a, (valSr.fin (u a)).depth R * dist (pt a) (W.ν _ 0) ≤ 𝔞
/-- 以求和定义mvP4。 -/
noncomputable def CharZeroInj.mvP4 {W : LocalGeometry R} (τ : W.CharZeroInj) (x : W.X) : ℝ :=
  ∑ a, (valSr.fin (τ.u a)).depth R * W.limTop _ x (τ.pt a)
/-- 用幂运算定义bound。 -/
noncomputable def CharZeroInj.bound {W : LocalGeometry R} (τ : W.CharZeroInj) : ℝ := 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * τ.𝔞
end LocalGeometry
/-- 汇集distGt、good等数据。 -/
structure DistGtValRingFilterDepth (R : UFTopUnif) (a b c : ℕ → ℕ) extends LocalGeometry R where
  distGt : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → smVarieties) z (α γ : σ) w (𝔭 : valSr), α ≠ γ →
    R.LocMeasureCond_2 Z z → (∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) → 𝔭.SrLam R →
    SubMem (fun j => w (α, j)) (fun j => w (γ, j)) →
    (∃ lowOnePt, R.MesUnif (𝔭.natDeg (Z α) (Z γ)) lowOnePt) →
    ∀ ε > 0, ∃ x : X, dist x (K (Function.update Z α (𝔭.natDeg (Z α) (Z γ))) w) ≤ ε ∧
      𝔭.depth R * (radius (K Z w) ^ 2 - (eNNRealLeMetric R.n κ (fun j => w (α, j)) - eNNRealLeMetric R.n κ fun j => w (γ, j))) + D x
        - D (K Z w) - ε ≤ 𝔭.depth R * toLocalGeometry.limTop 𝔭 x (ν 𝔭 (K Z w))
  good : ∀ 𝔖 : Set (ℕ → ℝ), 𝔖.Countable → ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.subA i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.algMapGt ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) →
      toLocalGeometry.ValH 𝔖 P
  hMvPolyLeBound : ∀ (τ : toLocalGeometry.CharZeroInj) x, -D x + τ.mvP4 x ≤ τ.bound * radius x
  S : X → X → X → ℝ
  distBd116 : ∀ x y z x' y' z', S x y z - S x' y' z' ≤ dist x x' + dist y y' + dist z z'
  tendstoGtMvPoly : (ℕ → ℕ) → X → X → ℝ
  infLog : X → X → ℝ
  valRingEq_4 : ∀ (v v' u : ℕ → ℕ) (r : ℕ) y z, (∀ i, v i = v' i * u i ^ r) → (valSr.fin u).SrLam R →
    (valSr.fin v').depth R = 0 → R.FilterExp2 (coeffEqSupp v') → (∀ᶠ i in (R.U : Filter ℕ), v' i ≠ 0) →
    tendstoGtMvPoly v y z = (valSr.fin u).depth R * toLocalGeometry.limTop _ y (ν (.fin u) ((r : ℝ≥0) • z))
  valueEqZero_252 : ∀ v y z, (valSr.fin v).depth R = 0 → R.FilterExp2 (coeffEqSupp v) → tendstoGtMvPoly v y z = 0
  valRingEq_3 : ∀ (u : ℕ → ℕ) (ξ : ℝ≥0) y z, (valSr.inf u).SrLam R →
    R.logLeRk2 (fun i => Real.log (c i / a i)) = ξ * (valSr.inf u).depth R →
    infLog y z = (valSr.inf u).depth R * toLocalGeometry.limTop _ y (ν (.inf u) (ξ • z))
  subLeValRing : ∀ v y z y' z', R.FilterExp2 (coeffEqSupp v) → tendstoGtMvPoly v y z - tendstoGtMvPoly v y' z' ≤
    (valSr.fin v).depth R * (dist y y' * radius z + radius y' * dist z z')
  UnifBd : ∀ (τ : toLocalGeometry.CharZeroInj) (A₀ A₁ : ℝ≥0) (z₀ z₁ existsEqNegOfNatSmul y : X),
    (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (a i * b i * c i * (a i + c i))) →
    z₀ ∈ bdd A₀ → z₁ ∈ bdd A₀ → existsEqNegOfNatSmul ∈ bdd A₀ → y ∈ bdd A₁ →
    -D y + τ.mvP4 y + tendstoGtMvPoly a y z₀ + tendstoGtMvPoly b y z₁ + tendstoGtMvPoly c y existsEqNegOfNatSmul + infLog y z₀ ≤
      (valSr.fin c).depth R * (radius y * (S z₀ z₁ existsEqNegOfNatSmul + radius y) + 9 * A₁ ^ 2) +
      ((D z₀ - τ.mvP4 z₀) + (D z₁ - τ.mvP4 z₁) + (D existsEqNegOfNatSmul - τ.mvP4 existsEqNegOfNatSmul)) + 2 * (3 * A₀ + A₁) * τ.bound
  κ₁ : ℝ
  filterLeLog : ∀ (Z : Fin 2 → smVarieties) z, R.LocMeasureCond_2 Z z → (∀ α, 0 < R.logLeRk2 (z α)) →
    (∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) →
    (2 * κ - 3 / 2 * κ₁) * R.n ≤ √(R.n * κ) * (2 * √(Real.log 2) + 2 * √(5 * (R.n * κ) -
      S (toLocalGeometry.ζ 1 (Z 0)) (toLocalGeometry.ζ 1 (Z 0 + Z 1)) (toLocalGeometry.ζ 1 (Z 1)) ^ 2))
namespace DistGtValRingFilterDepth
variable {R : UFTopUnif} {a b c : ℕ → ℕ} (W : DistGtValRingFilterDepth R a b c)
/-- 汇集σ、ι等数据。 -/
structure SeparatedFamily (R : UFTopUnif) where
  σ : Type
  [finiteIndexAux_40 : Fintype σ]
  ι : Type
  [fι : Fintype ι]
  [hHasFDerivAtEq_2 : DecidableEq ι]
  detCol : σ → ι
  Z : σ → smVarieties
  z : σ → ℕ → ℝ
  t : ι → ℝ
  valPos5 : ∀ k, 0 < t k
  card : ∀ k, (Finset.univ.filter fun α => detCol α = k).card ≤ 2
  hElimGt : ∀ k, R.LocMeasureCond_2 (fun α : {α // detCol α = k} => Z α) fun α => z α
  valuePos_32 : ∀ α, 0 < R.logLeRk2 (z α)
  valE2 : ∀ Q : ι → ℕ → ℕ, (∀ k i, 1 ≤ Q k i) → (∀ k, R.FilterExp2 (coeffEqSupp (Q k)) ∧ (valSr.fin (Q k)).depth R < t k) →
    R.MeasureUniformOnCond_3 Z fun α => Q (detCol α)
/-- 给出Fintype的实例。 -/
instance (d : SeparatedFamily R) : Fintype d.σ := d.finiteIndexAux_40
/-- 给出Fintype的实例。 -/
instance (d : SeparatedFamily R) : Fintype d.ι := d.fι
/-- 给出DecidableEq的实例。 -/
instance (d : SeparatedFamily R) : DecidableEq d.ι := d.hHasFDerivAtEq_2
/-- 以求和定义smFunc。 -/
noncomputable def smFunc (d : SeparatedFamily R) (x : W.X) : ℝ :=
  ∑ k, d.t k * cPair x (W.K (fun α : {α // d.detCol α = k} => d.Z α) fun p => top R.n 1 p.2)
end DistGtValRingFilterDepth
/-- 用幂运算定义inlEqOne。 -/
noncomputable def inlEqOne (n r : ℕ) : ℝ := √(32 * n / r + 64 * n ^ 2 / r ^ 2)
/-- 用幂运算定义depthAux_6。 -/
noncomputable def depthAux_6 (n r : ℕ) : ℝ := 3 * √(8 * inlEqOne n r + 4 * inlEqOne n r ^ 2)
end APF.Ultralimits
end

/- P.M63356 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
/-- 用外延性验证和式恒等式。 -/
theorem topEqMul_2 {n : ℕ} (hn : 0 < n) (t : ℝ≥0) (f : ℕ → ℝ) :
    ∑ j : Fin n, (top n t j : ℝ) * f j = t * f (n - 1) := by
  rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
  · rw [top, ite_eq_left (by simp only; omega)]
  · intro j _ hj
    rw [top, ite_eq_right fun h => hj (Fin.ext (by simp only; omega)), NNReal.coe_zero, zero_mul]
  · simp
/-- 化简后证明eNNRealLeMetric恒等式。 -/
theorem topEqMul {n : ℕ} (κ : ℝ) (t : ℝ≥0) : eNNRealLeMetric n κ (top n t) = t * (n * κ) := by
  cases n with
  | zero => simp [eNNRealLeMetric]
  | succ m => simpa [eNNRealLeMetric, mul_assoc] using topEqMul_2 m.succ_pos t fun j => (j + 1) * κ
/-- 由整数约束推出subMemL为零。 -/
theorem subMemEqZero2 {n l : ℕ} (a : Fin n → ℝ≥0) (h : n ≤ l) : subMemL a l = 0 :=
  Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)
/-- 化简后证明subMemL的上界。 -/
theorem subMembershipLeT (n : ℕ) (t : ℝ≥0) (l : ℕ) : subMemL (top n t) l ≤ t := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [subMemL]
  · refine (Finset.sum_le_sum fun j _ => ite_le_sup _ _ _).trans (le_of_eq (NNReal.eq ?_))
    simpa using topEqMul_2 hn t fun _ => 1
/-- 逐点验证和式恒等式。 -/
theorem addEqTop (n i : ℕ) : wt n (i + 1) = wt n i + top n 1 := by
  funext j
  simp only [wt, top, Pi.add_apply]
  split_ifs <;> simp
/-- 由整数约束推出SubMem。 -/
theorem subMembershipAddLeAdd (n i : ℕ) : SubMem (wt n (i + 1)) (wt n i) := fun l => by
  have up : ∀ l, subMemL (wt n (i + 1)) l ≤ subMemL (wt n i) l + 1 := fun l => by
    rw [addEqTop, subMemE]
    exact add_le_add le_rfl (subMembershipLeT n 1 l)
  refine ⟨?_, up l, ?_⟩
  · rw [addEqTop, subMemE]
    exact le_self_add
  · rcases lt_or_ge (l + 1) n with h | h
    · have := subMemE3 (wt n i) ⟨l, by omega⟩
      rw [wt, ite_eq_right h.ne, add_comm] at this
      exact (up (l + 1)).trans this.ge
    · rw [subMemEqZero2 _ h]
      exact zero_le
/-- 化简后证明和式恒等式。 -/
theorem sumEqMin {σ : Type} [Fintype σ] [DecidableEq σ] (n : ℕ) (κ : ℝ) (f g : σ × Fin n → ℝ) :
    ∑ p, ∑ q, f p * cardEqT σ n κ p q * g q =
      ∑ α, ∑ j : Fin n, ∑ j' : Fin n, f (α, j) * g (α, j') * ((min (j : ℕ) j' + 1) * κ) := by
  simp only [Fintype.sum_prod_type, cardEqT, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_right_comm (f _)]
/-- 用归纳法证明属于Finset.range。 -/
theorem rangeEqAdd_8 (m : ℕ) : ∑ j ∈ Finset.range m, ∑ j' ∈ Finset.range m, ((min j j' : ℕ) + 1 : ℝ) =
    m * (m + 1) * (2 * m + 1) / 6 := by
  have side : ∀ m : ℕ, ∑ j ∈ Finset.range m, ((j : ℝ) + 1) = m * (m + 1) / 2 := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  induction m with
  | zero => simp
  | succ m ih =>
    have row : ∑ j ∈ Finset.range m, ((min j m : ℕ) + 1 : ℝ) = m * (m + 1) / 2 := by
      rw [← side]
      exact Finset.sum_congr rfl fun j hj => by rw [min_eq_left (Finset.mem_range.1 hj).le]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib (g := fun j => ((min j m : ℕ) + 1 : ℝ)), ih, row,
      min_comm m, min_self]
    push_cast
    ring
/-- 由多项式不等式推出和式的上界。 -/
theorem topLePow_2 (n i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((wt n i j : ℝ) - top n i j) * (wt n i j' - top n i j') * (min (j : ℕ) j' + 1) ≤ n ^ 3 / 3 := by
  cases n with
  | zero => simp
  | succ m =>
    have last : (wt (m + 1) i (Fin.last m) : ℝ) - top (m + 1) i (Fin.last m) = 0 := by simp [wt, top]
    have init : ∀ j : Fin m, (wt (m + 1) i j.castSucc : ℝ) - top (m + 1) i j.castSucc = 1 := fun j => by
      simp [wt, top, j.2.ne]
    simp only [Fin.sum_univ_castSucc, last, init, Fin.val_castSucc, mul_zero, zero_mul, add_zero, one_mul,
      Finset.sum_const_zero]
    have := rangeEqAdd_8 m
    simp only [Finset.sum_range] at this
    rw [this]
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    push_cast
    nlinarith [mul_nonneg hm hm]
namespace LocalGeometry
variable {R : UFTopUnif} (W : LocalGeometry R)
/-- 要求R.MesUnif等条件同时成立。 -/
def GradedFam {σ : Type} [Fintype σ] (R : UFTopUnif) (Z : σ → smVarieties) : Prop := (∀ α, ∃ z, R.MesUnif (Z α) z) ∧ R.MeasureUniformOnCond_2 Z
variable {σ τ : Type} [Fintype σ] [Fintype τ] {Z : σ → smVarieties}
/-- 由h.addGtLog推出GradedFam。 -/
theorem GradedFam.famAux_2 {z} (h : R.LocMeasureCond_2 Z z) : GradedFam R Z := ⟨fun α => ⟨_, h.addGtLog α⟩, h.cardCompTendsto⟩
/-- 由h.1推出Loc。 -/
theorem GradedFam.detLog (h : GradedFam R Z) (α i) : Loc (Z α i) := (h.1 α).elim fun _ hz => hz.1 () i
/-- 由h.1推出GradedFam。 -/
theorem GradedFam.comp (h : GradedFam R Z) (e : τ ↪ σ) : GradedFam R (Z ∘ e) := ⟨fun β => h.1 (e β), h.2.comp h.detLog e⟩
/-- 分情形证明GradedFam。 -/
theorem GradedFam.mvPDvdEval [DecidableEq σ] (h : GradedFam R Z) {α γ : σ} (hNeA : α ≠ γ) {β χ : unifOnA} (hβ : R.FilterExp2 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.MesUnif (β • Z α + χ • Z γ) z) :
    GradedFam R (Function.update Z α (β • Z α + χ • Z γ)) := by
  refine ⟨fun δ => ?_, h.2.mvPDvdEval h.detLog hNeA hβ h0⟩
  by_cases hδ : δ = α
  · rwa [hδ, Function.update_self]
  · rw [Function.update_of_ne hδ]
    exact h.1 δ
/-- 改写后证明W.X为零。 -/
theorem valEqZero4 (g : ProjVarsAux) : g • (0 : W.X) = 0 := by
  rw [← MetricCone.zero_smul' (0 : W.X), W.projectiveVarieties_8, MetricCone.zero_smul', MetricCone.zero_smul']
/-- 改写后证明距离恒等式。 -/
theorem distEq_85 (g : ProjVarsAux) (x y : W.X) : dist (g • x) (g • y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricCone.distsub, MetricCone.distsub, W.mat11, W.mat11, W.mat11]
/-- 改写后证明W.K为零。 -/
theorem valueEqZero_197 (h : GradedFam R Z) : W.K Z 0 = 0 := by
  classical
  obtain ⟨c, hc⟩ := W.combEq_2 Z h.1 h.2
  rw [← hc, c.combEqZero]
/-- 改写后证明和式恒等式。 -/
theorem addEq_24 (h : GradedFam R Z) (a b) : W.K Z (a + b) = (APF.Ultralimits.MetricCone.box (W.K Z a) (W.K Z b)) := by
  classical
  obtain ⟨c, hc⟩ := W.combEq_2 Z h.1 h.2
  rw [← hc, c.add7]
/-- 改写后证明W.K恒等式。 -/
theorem combEqFamEq (h : GradedFam R Z) (t : ℝ≥0) (a) : W.K Z (t • a) = t • W.K Z a := by
  classical
  obtain ⟨c, hc⟩ := W.combEq_2 Z h.1 h.2
  rw [← hc, c.spanEq]
/-- 改写后证明cPair恒等式。 -/
theorem matrixEqMin (h : GradedFam R Z) (a b) : cPair (W.K Z a) (W.K Z b) =
    ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n, (a (α, j) : ℝ) * b (α, j') * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.combEq_2 Z h.1 h.2
  rw [← hc, c.matE95, sumEqMin]
/-- 改写后证明距离恒等式。 -/
theorem distEqMin (h : GradedFam R Z) (a b) : dist (W.K Z a) (W.K Z b) ^ 2 = ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n,
    ((a (α, j) : ℝ) - b (α, j)) * (a (α, j') - b (α, j')) * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.combEq_2 Z h.1 h.2
  rw [← hc, c.distEqSum, sumEqMin]
/-- 由hc推出Continuous。 -/
theorem continuousAux_12 (h : GradedFam R Z) : Continuous (W.K Z) := by
  classical
  obtain ⟨c, hc⟩ := W.combEq_2 Z h.1 h.2
  exact hc ▸ c.continuousComb
/-- 由W.locLamGt推出W.K恒等式。 -/
theorem toEmbeddingAbsurdGt (h : GradedFam R Z) (e : τ ≃ σ) (a) : W.K (Z ∘ e) (fun p => a (e p.1, p.2)) = W.K Z a :=
  (W.locLamGt Z e.toEmbedding a h.1 h.2 fun p hp => absurd (e.surjective p.1) hp).symm
/-- 用反证法证明W.K恒等式。 -/
theorem embeddingSubtypeEq {Z' : σ → smVarieties} (h : GradedFam R Z) (h' : GradedFam R Z') (a) (e : ∀ α, (∃ j, a (α, j) ≠ 0) → Z α = Z' α) :
    W.K Z a = W.K Z' a := by
  classical
  let i : {α // ∃ j, a (α, j) ≠ 0} ↪ σ := Function.Embedding.subtype _
  have off : ∀ p, p.1 ∉ Set.range i → a p = 0 := fun p hp => by
    by_contra hNeA
    exact hp ⟨⟨p.1, p.2, hNeA⟩, rfl⟩
  rw [W.locLamGt Z i a h.1 h.2 off, W.locLamGt Z' i a h'.1 h'.2 off]
  exact congrArg (W.K · _) (funext fun α => e α α.2)
/-- 逐点验证W.K恒等式。 -/
theorem iteEqRightIteEqLeftGt [DecidableEq σ] (h : GradedFam R Z) (α : σ) (y : Fin R.n → ℝ≥0) :
    W.K Z (fun p => if p.1 = α then y p.2 else 0) = W.K (fun _ : Unit => Z α) fun p => y p.2 := by
  rw [W.locLamGt Z ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ _ h.1 h.2 fun p hp => ite_eq_right fun e => hp ⟨(), e.symm⟩]
  exact congrArg (W.K _) (funext fun p => ite_eq_left rfl)
/-- 逐点验证W.K恒等式。 -/
theorem finCasesConvLhsGt {X Y : smVarieties} (h : GradedFam R ![X, Y]) (a : Fin 2 × Fin R.n → ℝ≥0) : W.K ![X, Y] a =
    (APF.Ultralimits.MetricCone.box (W.K (fun _ : Unit => X) (fun p => a (0, p.2))) (W.K (fun _ : Unit => Y) fun p => a (1, p.2))) := by
  have split : a = (fun p => if p.1 = 0 then a (0, p.2) else 0) + fun p => if p.1 = 1 then a (1, p.2) else 0 := by
    funext ⟨α, j⟩
    fin_cases α <;> simp
  conv_lhs => rw [split]
  rw [W.addEq_24 h, W.iteEqRightIteEqLeftGt h 0 fun j => a (0, j), W.iteEqRightIteEqLeftGt h 1 fun j => a (1, j)]
  rfl
/-- 逐点验证W.ζ恒等式。 -/
theorem famFamEq {X z} (h : R.MesUnif X z) (t : ℝ≥0) : W.ζ t X = t • W.ζ 1 X := by
  rw [ζ, ζ, ← W.combEqFamEq (GradedFam.famAux_2 h)]
  refine congrArg (W.K _) (funext fun p => ?_)
  simp [top]
/-- 由整数约束推出cPair恒等式。 -/
theorem matrixEq_218 (h : GradedFam R Z) (a) (α : σ) : cPair (W.K Z a) (W.ζ 1 (Z α)) = eNNRealLeMetric R.n W.κ fun j => a (α, j) := by
  classical
  rw [ζ, ← W.iteEqRightIteEqLeftGt h α (top R.n 1), W.matrixEqMin h, Finset.sum_eq_single α (fun β _ hβ => by simp [hβ]) (by simp)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have last := topEqMul_2 j.pos 1 fun j' => ((min (j : ℕ) j' : ℕ) + 1) * W.κ
  rw [min_eq_left (by omega), NNReal.coe_one, one_mul] at last
  simp only [ite_true, mul_assoc, ← Finset.mul_sum, last]
/-- 改写后证明radius恒等式。 -/
theorem mulEq_122 {X z} (h : R.MesUnif X z) (t : ℝ≥0) : radius (W.ζ t X) = t * √W.z2A := by
  have one : radius (W.ζ 1 X) ^ 2 = W.z2A := by
    rw [MetricCone.powEqRk]
    exact (W.matrixEq_218 (GradedFam.famAux_2 h) _ ()).trans ((topEqMul _ _).trans (one_mul _))
  rw [W.famFamEq h, MetricCone.val3, ← one, Real.sqrt_sq dist_nonneg]
/-- 由线性关系推出W.D的上界。 -/
theorem addBound_47 (x y : W.X) : W.D ((APF.Ultralimits.MetricCone.box (x) (y))) ≤ W.D x + W.D y := by
  have := W.col (ι := Empty) (fun a => a.elim) (fun a => a.elim) x y (fun a => a.elim) fun a => a.elim
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at this
  linarith
/-- 改写后证明W.D为零。 -/
theorem depEqOne : W.D 0 = 0 := by
  rw [← MetricCone.zero_smul' (0 : W.X), W.natAbsEqMul2, NNReal.coe_zero, zero_mul]
/-- 用归纳法证明W.D的上界。 -/
theorem sumBound_48 {z : σ → ℕ → ℝ} (h : ∀ α, R.MesUnif (Z α) (z α)) (hi : R.MeasureUniformOnCond_2 Z) (a) :
    W.D (W.K Z a) ≤ ∑ α, eNNRealLeMetric R.n W.κ (fun j => a (α, j)) * R.logLeRk2 (z α) := by
  classical
  have hZImpl : GradedFam R Z := ⟨fun α => ⟨_, h α⟩, hi⟩
  have part : ∀ s : Finset σ, W.D (W.K Z fun p => if p.1 ∈ s then a p else 0) ≤
      ∑ α ∈ s, eNNRealLeMetric R.n W.κ (fun j => a (α, j)) * R.logLeRk2 (z α) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ((congrArg W.D (W.valueEqZero_197 hZImpl)).trans W.depEqOne).le
    | insert α s hα ih =>
      have split : (fun p : σ × Fin R.n => if p.1 ∈ insert α s then a p else 0) =
          (fun p => if p.1 = α then a (α, p.2) else 0) + fun p => if p.1 ∈ s then a p else 0 := by
        funext ⟨β, j⟩
        by_cases hβ : β = α <;> simp [hβ, hα]
      rw [split, W.addEq_24 hZImpl, W.iteEqRightIteEqLeftGt hZImpl α fun j => a (α, j), Finset.sum_insert hα]
      exact (W.addBound_47 _ _).trans (add_le_add (W.mulBoundAux_50 _ _ (fun j => a (α, j)) (h α)) ih)
  simpa using part Finset.univ
/-- 改写后证明所需的g存在。 -/
theorem fderivE {Z' : σ → smVarieties} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i)) (hl : R.SameLaw Z Z') :
    ∃ g : ProjVarsAux, ∀ {ρ : Type} [Fintype ρ] (f : ρ → ℕ → (σ → ℤ) → ℤ),
      (∀ γ, ∃ y, R.MesUnif (fun i ω => f γ i fun α => Z α i ω) y) → ∀ a,
      g • W.K (fun γ i ω => f γ i fun α => Z α i ω) a = W.K (fun γ i ω => f γ i fun α => Z' α i ω) a := by
  obtain ⟨g, hg⟩ := UFTopUnif.existsProjectiveVarietiesReal l l' hl
  refine ⟨g, fun f hf a => ?_⟩
  rw [W.impSmulGt _ g a hf]
  exact W.impLocEq _ _ a (fun γ => (hf γ).imp fun _ hy => hy.smul g)
    (fun γ i => (ResGeo.Loc.prodSubms fun α => l' α i).comp (f γ i)) fun γ => UFTopUnif.RealCond_2.comp hg (f γ)
end LocalGeometry
end APF.Ultralimits
end

/- P.M64188 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
namespace LocalGeometry
variable {R : UFTopUnif} (W : LocalGeometry R)
/-- 由2推出depth非负。 -/
private theorem depthNonneg_3 {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) : 0 ≤ 𝔭.depth R := hWeightedHomogeneousComponent.2.1.filterGtLog.2
/-- 改写后证明W.contEqFderiv非负。 -/
theorem valueNonneg_101 {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) (z x : W.X) : 0 ≤ W.contEqFderiv 𝔭 z x := by
  rw [contEqFderiv, MetricCone.matE]
  exact sub_nonneg.2 (W.matrixBound_9 𝔭 z x hWeightedHomogeneousComponent)
/-- 改写后证明W.contEqFderiv恒等式。 -/
theorem subgroupEquivMatrixEqEq {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) (g : ProjVarsAux) (z x : W.X) : W.contEqFderiv 𝔭 (g • z) (g • x) = W.contEqFderiv 𝔭 z x := by
  rw [contEqFderiv, contEqFderiv, W.subgroupEquiv_5 𝔭 g x hWeightedHomogeneousComponent, W.subgroupEquiv_6 𝔭 g z _ hWeightedHomogeneousComponent, W.mat11]
/-- 改写后证明W.limTop为零。 -/
private theorem valueEqZero_242 {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) (p) : W.limTop 𝔭 0 p = 0 := by
  rw [← MetricCone.zero_smul' (0 : W.X), W.natAbsEqMul 𝔭 0 0 p hWeightedHomogeneousComponent, NNReal.coe_zero, zero_mul]
/-- 化简后证明差的上界。 -/
theorem lamLeDist {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) (x : W.X) (p q) : W.limTop 𝔭 x p - W.limTop 𝔭 x q ≤ radius x * dist p q := by
  simpa only [W.valueEqZero_242 hWeightedHomogeneousComponent, sub_zero] using W.subLeDist_3 𝔭 x 0 p q hWeightedHomogeneousComponent
/-- 化简后证明差的上界。 -/
theorem subLeDist_12 {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) (x y : W.X) (p) :
    W.limTop 𝔭 x p - W.limTop 𝔭 y p ≤ dist x y * dist p (W.ν 𝔭 0) := by
  simpa only [W.valueEqZero_54 𝔭 _ hWeightedHomogeneousComponent, sub_zero] using W.subLeDist_3 𝔭 x y p (W.ν 𝔭 0) hWeightedHomogeneousComponent
/-- 由线性关系推出Continuous。 -/
theorem contGt3 {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) : Continuous fun q : W.X × W.B 𝔭 => W.limTop 𝔭 q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (g := fun q => dist q.1 p.1 * dist q.2 (W.ν 𝔭 0) + radius p.1 * dist q.2 p.2)
    (fun _ => dist_nonneg) (fun q => ?_) ?_
  · have h₁ := W.subLeDist_12 hWeightedHomogeneousComponent q.1 p.1 q.2
    have h₂ := W.subLeDist_12 hWeightedHomogeneousComponent p.1 q.1 q.2
    have h₃ := W.lamLeDist hWeightedHomogeneousComponent p.1 q.2 p.2
    have h₄ := W.lamLeDist hWeightedHomogeneousComponent p.1 p.2 q.2
    rw [dist_comm p.1 q.1] at h₂
    rw [dist_comm p.2 q.2] at h₄
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  · exact (by fun_prop : Continuous fun q : W.X × W.B 𝔭 =>
      dist q.1 p.1 * dist q.2 (W.ν 𝔭 0) + radius p.1 * dist q.2 p.2).tendsto' p 0 (by simp)
/-- 化简后证明W.limTop的上界。 -/
private theorem mulBoundAux_256 {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) (x z : W.X) : W.limTop 𝔭 x (W.ν 𝔭 z) ≤ radius x * radius z := by
  simpa only [W.valueEqZero_54 𝔭 x hWeightedHomogeneousComponent, sub_zero, W.hDistEq_3 𝔭 z hWeightedHomogeneousComponent] using W.lamLeDist hWeightedHomogeneousComponent x (W.ν 𝔭 z) (W.ν 𝔭 0)
/-- 整理多项式得W.limTop恒等式。 -/
theorem powEq_77 {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) (t : ℝ≥0) (x : W.X) : W.limTop 𝔭 x (W.ν 𝔭 (t • x)) = t * radius x ^ 2 := by
  refine le_antisymm ((W.mulBoundAux_256 hWeightedHomogeneousComponent x _).trans_eq ?_) (le_of_eq_of_le ?_ (W.matrixBound_9 𝔭 x _ hWeightedHomogeneousComponent))
  · rw [MetricCone.val3]
    ring
  · rw [MetricCone.matrixEq_90, MetricCone.powEqRk]
/-- 由线性关系推出W.ν恒等式。 -/
theorem distLeAntisymmEq {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) {x z : W.X} (hn : radius x = radius z)
    (h : radius z ^ 2 ≤ W.limTop 𝔭 x (W.ν 𝔭 z)) : W.ν 𝔭 x = W.ν 𝔭 z := by
  have hd := W.hDistBound_4 𝔭 x (W.ν 𝔭 z) hWeightedHomogeneousComponent
  rw [W.hDistEq_3 𝔭 z hWeightedHomogeneousComponent, hn] at hd
  have zero : dist (W.ν 𝔭 z) (W.ν 𝔭 x) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 zero)).symm
/-- 由多项式不等式推出幂的上界。 -/
private theorem distLeMul8 {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) (x z : W.X) (t ς : ℝ≥0) :
    ς * W.contEqFderiv 𝔭 z (t • x) - ς ^ 2 * (t * radius z ^ 2 / 2) ≤ W.limTop 𝔭 x (W.ν 𝔭 (t • x)) +
      W.limTop 𝔭 (ς • z) (W.ν 𝔭 (t • x)) - W.limTop 𝔭 ((APF.Ultralimits.MetricCone.box (x) (ς • z))) (W.ν 𝔭 (t • x)) := by
  have upper := W.mulBoundAux_256 hWeightedHomogeneousComponent ((APF.Ultralimits.MetricCone.box (x) (ς • z))) (t • x)
  have box : radius ((APF.Ultralimits.MetricCone.box (x) (ς • z))) ^ 2 = radius x ^ 2 + ς ^ 2 * radius z ^ 2 + 2 * (ς * cPair x z) := by
    rw [MetricCone.powEqRk, MetricCone.hMatrixEq, ← MetricCone.powEqRk, ← MetricCone.powEqRk, MetricCone.val3, MetricCone.matrixEq_90,
      mul_pow]
  have mean : radius ((APF.Ultralimits.MetricCone.box (x) (ς • z))) * radius x ≤ radius x ^ 2 + ς * cPair x z + ς ^ 2 * radius z ^ 2 / 2 := by
    nlinarith [sq_nonneg (radius ((APF.Ultralimits.MetricCone.box (x) (ς • z))) - radius x)]
  have mean' := mul_le_mul_of_nonneg_left mean t.coe_nonneg
  rw [MetricCone.val3] at upper
  rw [W.powEq_77 hWeightedHomogeneousComponent, W.natAbsEqMul 𝔭 ς z _ hWeightedHomogeneousComponent, contEqFderiv, MetricCone.mat9]
  linarith
/-- 由线性关系推出和式的上界。 -/
theorem depthLeD {ι : Type} [Fintype ι] (𝔭 : ι → valSr) (hWeightedHomogeneousComponent : ∀ a, (𝔭 a).SrLam R)
    (hd : Pairwise fun a a' => (𝔭 a).LinearIndependentCond_2 R (𝔭 a')) (x z : W.X) (d : ℝ)
    (h : ∀ᶠ ς : ℝ≥0 in 𝓝[>] 0, W.D x + W.D (ς • z) - W.D ((APF.Ultralimits.MetricCone.box (x) (ς • z))) ≤ ς * d) (t : ι → ℝ≥0) :
    ∑ a, (𝔭 a).depth R * W.contEqFderiv (𝔭 a) z (t a • x) ≤ d := by
  set C : ℝ := ∑ a, (𝔭 a).depth R * (t a * radius z ^ 2 / 2) with hC
  have lim : Tendsto (fun ς : ℝ≥0 => d + ς * C) (𝓝[>] 0) (𝓝 d) :=
    ((by fun_prop : Continuous fun ς : ℝ≥0 => d + ς * C).tendsto' 0 d (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [h, self_mem_nhdsWithin] with ς renaming10 pos
  have col := W.col 𝔭 (fun a => W.ν (𝔭 a) (t a • x)) x (ς • z) hWeightedHomogeneousComponent hd
  have powNeZero := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (W.distLeMul8 (hWeightedHomogeneousComponent a) x z (t a) ς) (depthNonneg_3 (hWeightedHomogeneousComponent a))
  have left : ∑ a, (𝔭 a).depth R * (ς * W.contEqFderiv (𝔭 a) z (t a • x) - ς ^ 2 * (t a * radius z ^ 2 / 2)) =
      ς * ∑ a, (𝔭 a).depth R * W.contEqFderiv (𝔭 a) z (t a • x) - ς ^ 2 * C := by
    rw [hC, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [left] at powNeZero
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at powNeZero
  exact le_of_mul_le_mul_left (by linarith) (NNReal.coe_pos.2 pos)
/-- 由多项式不等式推出距离恒等式。 -/
theorem distEq_95 {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) {S : Set W.X} (h : W.ScalarColumnImageDepCond 𝔭 S) {x y : W.X} (hx : x ∈ S) (hy : y ∈ S) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 y) = dist x y := by
  have h1 := W.subLeDist_3 𝔭 x y (W.ν 𝔭 x) (W.ν 𝔭 y) hWeightedHomogeneousComponent
  have hxx := h x hx x hx
  have hxy := h x hx y hy
  have hyx := h y hy x hx
  have hyyAux := h y hy y hy
  unfold contEqFderiv at hxx hxy hyx hyyAux
  have hd := MetricCone.distsub x y
  have hc := MetricCone.matE x y
  refine le_antisymm (W.hDistBound 𝔭 x y hWeightedHomogeneousComponent) ?_
  rcases (dist_nonneg : 0 ≤ dist x y).eq_or_lt with h0 | h0
  · rw [← h0]; exact dist_nonneg
  · exact le_of_mul_le_mul_left (by nlinarith) h0
/-- 由线性关系推出商恒等式。 -/
theorem midEq_14 {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) {S : Set W.X} (h : W.ScalarColumnImageDepCond 𝔭 S) {x y : W.X} (hx : x ∈ S) (hy : y ∈ S)
    (hm : (1 / 2 : ℝ≥0) • ((APF.Ultralimits.MetricCone.box (x) (y))) ∈ S) :
    W.ν 𝔭 ((1 / 2 : ℝ≥0) • ((APF.Ultralimits.MetricCone.box (x) (y)))) = CAT0.mid (W.ν 𝔭 x) (W.ν 𝔭 y) := by
  have left := MetricCone.distBd5 x x y
  have right := MetricCone.distBd5 y x y
  rw [dist_self] at left
  rw [dist_self, dist_comm y x, dist_comm y] at right
  refine CAT0.pId (by norm_num) ?_ ?_
  · rw [W.distEq_95 hWeightedHomogeneousComponent h hx hm, W.distEq_95 hWeightedHomogeneousComponent h hx hy]
    exact le_of_sq_le_sq (by linarith) (by positivity)
  · rw [W.distEq_95 hWeightedHomogeneousComponent h hm hy, W.distEq_95 hWeightedHomogeneousComponent h hx hy]
    exact le_of_sq_le_sq (by linarith) (by positivity)
/-- 改写后证明该结论。 -/
theorem boundSubsingleton {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) {S : Set W.X}
    (h : ∀ x ∈ S, ∀ z ∈ S, ∀ t : ℝ≥0, W.D ((APF.Ultralimits.MetricCone.box (x) (t • z))) = W.D x + W.D (t • z)) : W.ScalarColumnImageDepCond 𝔭 S := by
  intro x hx z hz
  have bound := W.depthLeD (fun _ : Unit => 𝔭) (fun _ => hWeightedHomogeneousComponent) Subsingleton.pairwise x z 0
    (Eventually.of_forall fun ς => by rw [h x hx z hz ς, sub_self, mul_zero]) fun _ => 1
  rw [Fintype.sum_unique, one_smul] at bound
  exact le_antisymm (nonpos_of_mul_nonpos_right bound hd) (W.valueNonneg_101 hWeightedHomogeneousComponent z x)
/-- 改写后证明和式恒等式。 -/
private theorem combEqMid {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) {S : Set W.X} (h : W.ScalarColumnImageDepCond 𝔭 S) {ι : Type} [Fintype ι]
    {Γ : ι → ι → ℝ} (c : CombAddEqMatrixCombData W.X ι Γ) (hc : Set.range c.comb ⊆ S) (a b : ι → ℝ≥0) :
    W.ν 𝔭 (c.comb ((1 / 2 : ℝ≥0) • (a + b))) = CAT0.mid (W.ν 𝔭 (c.comb a)) (W.ν 𝔭 (c.comb b)) := by
  have eq : c.comb ((1 / 2 : ℝ≥0) • (a + b)) = (1 / 2 : ℝ≥0) • ((APF.Ultralimits.MetricCone.box (c.comb a) (c.comb b))) := by
    rw [c.spanEq, c.add7]
  rw [eq]
  exact W.midEq_14 hWeightedHomogeneousComponent h (hc ⟨a, rfl⟩) (hc ⟨b, rfl⟩) (hc ⟨_, eq⟩)
/-- 改写后证明距离的上界。 -/
theorem distLeE_3 {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) (x x' : W.X) (e N : ℝ)
    (h : ∀ m : ℕ, ∃ (y : Fin m → W.X) (S S' : Set W.X), W.ScalarColumnImageDepCond 𝔭 S ∧ W.ScalarColumnImageDepCond 𝔭 S' ∧
      (∀ l, radius (y l) ≤ N) ∧ Pairwise (fun l l' => cPair (y l) (y l') = 0) ∧
      (∃ (Γ Γ' : Option (Fin m) → Option (Fin m) → ℝ) (c : CombAddEqMatrixCombData W.X _ Γ) (c' : CombAddEqMatrixCombData W.X _ Γ'),
        Set.range c.comb ⊆ S ∧ Set.range c'.comb ⊆ S' ∧ c.comb (Pi.single none 1) = x ∧
        c'.comb (Pi.single none 1) = x' ∧
        ∀ l, c.comb (Pi.single (some l) 1) = y l ∧ c'.comb (Pi.single (some l) 1) = y l) ∧
      ∀ l, dist (W.ν 𝔭 ((APF.Ultralimits.MetricCone.box (x) (y l)))) (W.ν 𝔭 ((APF.Ultralimits.MetricCone.box (x') (y l)))) ≤ e) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e := by
  have small : Tendsto (fun j : ℕ => √((1 / 2) ^ j * N ^ 2)) atTop (𝓝 0) := by
    simpa only [zero_mul, Real.sqrt_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_const (N ^ 2)).sqrt
  have lim := (small.add_const e).add small
  rw [zero_add, add_zero] at lim
  refine ge_of_tendsto' lim fun j => ?_
  obtain ⟨y, S, S', hS, hS', hN, suppE, ⟨Γ, Γ', c, c', hc, hc', rfl, rfl, hy⟩, he⟩ := h (2 ^ j)
  have opTgt := SumRangeAddComb.distLePow_18 c j (Pi.single none 1) (fun l => Pi.single (some l) 1) (N := N)
    (by simpa only [(hy _).1] using hN) (by simpa only [(hy _).1] using suppE)
  have valuationIff_2 := SumRangeAddComb.distLePow_18 c' j (Pi.single none 1) (fun l => Pi.single (some l) 1) (N := N)
    (by simpa only [(hy _).2] using hN) (by simpa only [(hy _).2] using suppE)
  have meanA := SumRangeAddComb.distLeE_4 (f := fun a => W.ν 𝔭 (c.comb a)) (f' := fun a => W.ν 𝔭 (c'.comb a)) (e := e)
    (W.combEqMid hWeightedHomogeneousComponent hS c hc) (W.combEqMid hWeightedHomogeneousComponent hS' c' hc') j
    (fun l => Pi.single none 1 + Pi.single (some l) 1) (fun l => Pi.single none 1 + Pi.single (some l) 1)
    (by simpa only [c.add7, c'.add7, (hy _).1, (hy _).2] using he)
  refine (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add ((W.hDistBound 𝔭 _ _ hWeightedHomogeneousComponent).trans opTgt) meanA) ?_)
  rw [dist_comm]
  exact (W.hDistBound 𝔭 _ _ hWeightedHomogeneousComponent).trans valuationIff_2
/-- 由多项式不等式推出距离的上界。 -/
theorem distBound_112 {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) (x' x'' ω : W.X) (h : cPair x' ω ≤ cPair x'' ω) :
    dist (W.ν 𝔭 ((APF.Ultralimits.MetricCone.box (x') (ω)))) (W.ν 𝔭 ((APF.Ultralimits.MetricCone.box (x'') (ω)))) ^ 2 ≤ 8 * dist (W.ν 𝔭 x') (W.ν 𝔭 x'') * radius ω +
      4 * dist (W.ν 𝔭 x') (W.ν 𝔭 x'') ^ 2 + 8 * W.contEqFderiv 𝔭 ω x' := by
  set p := W.ν 𝔭 x' with hp
  set q' := W.ν 𝔭 ((APF.Ultralimits.MetricCone.box (x') (ω))) with hq'
  set q'' := W.ν 𝔭 ((APF.Ultralimits.MetricCone.box (x'') (ω))) with hq''
  set δ := dist p (W.ν 𝔭 x'') with hδ
  have δ0 : 0 ≤ δ := dist_nonneg
  have valuationIff_2 : dist p q' ≤ radius ω + δ := by
    linarith [W.hDistBound 𝔭 x' ((APF.Ultralimits.MetricCone.box (x') (ω))) hWeightedHomogeneousComponent, MetricCone.distBound_71 x' ω]
  have hDistEqBy_20 : dist p q'' ≤ radius ω + δ := by
    linarith [W.hDistBound 𝔭 x'' ((APF.Ultralimits.MetricCone.box (x'') (ω))) hWeightedHomogeneousComponent, MetricCone.distBound_71 x'' ω, dist_triangle p (W.ν 𝔭 x'') q'']
  have low : ∀ x, cPair x ω + radius ω ^ 2 ≤ W.limTop 𝔭 ω (W.ν 𝔭 ((APF.Ultralimits.MetricCone.box (x) (ω)))) := fun x => by
    rw [MetricCone.powEqRk, MetricCone.matE]
    exact (MetricCone.hMatrixBound_8 ω x ω).trans (W.matrixBound_9 𝔭 ω _ hWeightedHomogeneousComponent)
  have hMatrixEqBy_45 : cPair x' ω + radius ω ^ 2 ≤ W.limTop 𝔭 ω (CAT0.mid q' q'') := by
    refine le_trans ?_ (W.distZero 𝔭 ω hWeightedHomogeneousComponent q' q'' (1 / 2) (by norm_num))
    linarith [low x', low x'']
  have signE : radius ω ^ 2 - dist p (CAT0.mid q' q'') ^ 2 ≤ 2 * W.contEqFderiv 𝔭 ω x' := by
    have evalBd := W.lamLeDist hWeightedHomogeneousComponent ω (CAT0.mid q' q'') p
    rw [dist_comm _ p] at evalBd
    rw [contEqFderiv, ← hp]
    nlinarith [sq_nonneg (radius ω - dist p (CAT0.mid q' q''))]
  have cn := CAT0.distBd20 q' q'' p
  have sq' := pow_le_pow_left₀ dist_nonneg valuationIff_2 2
  have hPowLePowLeftEq_4 := pow_le_pow_left₀ dist_nonneg hDistEqBy_20 2
  linarith
end LocalGeometry
end APF.Ultralimits
end

/- P.M29879 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.MeasureRealNonnegMeasureRealMono
open UFTopUnif Function
variable {R : UFTopUnif} {σ : Type}
/-- 化简后证明finInf非负。 -/
theorem finInfNonneg (𝔭 : valSr) (i : ℕ) : 0 ≤ 𝔭.finInf i := by
  cases 𝔭 <;> simp [valSr.finInf]
/-- 改写后证明R.BelowA。 -/
theorem belowAux_2 {Y : smVarieties} {N N' : ℕ → ℝ} (h : R.BelowA Y N) (u : unifOnA)
    (hu : ∀ᶠ i in (R.U : Filter ℕ), |(u i : ℝ)| * N i ≤ N' i) : R.BelowA (u • Y) N' := by
  refine FilterRealCond.mono' h (Eventually.of_forall fun _ => measureReal_nonneg)
    (hu.mono fun i hi => measureReal_mono fun ω hω => ?_)
  rw [Set.mem_ofPred_eq, mul127, Int.cast_mul, abs_mul] at hω
  exact lt_of_mul_lt_mul_left (hi.trans_lt hω) (abs_nonneg _)
/-- 由update构造mvPDvdEval。 -/
def mvPDvdEval [DecidableEq σ] (α γ : σ) (u : unifOnA) (Z : σ → smVarieties) : σ → smVarieties := update Z α (Z α + u • Z γ)
section ValuationFilterCond
variable [DecidableEq σ] {α β γ : σ}
/-- 化简后证明mvPDvdEval恒等式。 -/
theorem zEq_43 (hNeA : α ≠ γ) (u : unifOnA) (Z : σ → smVarieties) : mvPDvdEval α γ u (mvPDvdEval α γ (-u) Z) = Z := by
  simp [mvPDvdEval, hNeA.symm]
/-- 分情形证明mvPDvdEval恒等式。 -/
theorem mulEq_710 (hαβ : α ≠ β) (hNeAux_8 : β ≠ γ) (hαγ : α ≠ γ) (u v : unifOnA) (Z : σ → smVarieties) :
    mvPDvdEval α β (-u) (mvPDvdEval β γ (-v) (mvPDvdEval α β u (mvPDvdEval β γ v Z))) = mvPDvdEval α γ (u * v) Z := by
  funext δ
  by_cases hα : δ = α
  · simp only [hα, mvPDvdEval, update_self, update_of_ne hαβ, update_of_ne hαβ.symm, update_of_ne hNeAux_8.symm,
      update_of_ne hαγ.symm]
    module
  · by_cases hβ : δ = β
    · simp only [hβ, mvPDvdEval, update_self, update_of_ne hαβ.symm, update_of_ne hNeAux_8.symm, update_of_ne hαγ.symm]
      module
    · simp only [mvPDvdEval, update_of_ne hα, update_of_ne hβ]
variable [Fintype σ]
/-- 由线性关系推出R.LocMeasureCond_2。 -/
theorem updateAux {Z : σ → smVarieties} {s} (h : R.LocMeasureCond_2 Z s) (hNeA : α ≠ γ) {u : unifOnA}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (s γ i) ≤ Real.exp (s α i)) :
    R.LocMeasureCond_2 (mvPDvdEval α γ u Z) s := by
  refine (updateGt_3 h α (fun i x => u i * x γ) (fun i x y hxy => congrArg (u i * ·) (hxy γ hNeA.symm)) ⟨1, ?_⟩).1
  refine belowAux_2 (h.addGtLog γ).finEqRk u ?_
  filter_upwards [hu, IdxDiscrete.valuePos_18] with i hi hJA
  rw [le_div_iff₀ hJA]
  linarith
variable (W : LocalGeometry R) (𝔭 : valSr) (s : σ → ℕ → ℝ) (a : σ × Fin R.n → ℝ≥0)
/-- 要求R.LocMeasureCond_2等条件同时成立。 -/
def stepCan (α γ : σ) (u : unifOnA) : Prop := ∀ Z : σ → smVarieties, R.LocMeasureCond_2 Z s →
  R.LocMeasureCond_2 (mvPDvdEval α γ u Z) s ∧ W.ν 𝔭 (W.K (mvPDvdEval α γ u Z) a) = W.ν 𝔭 (W.K Z a)
variable {W 𝔭 s a}
/-- 改写后证明stepCan。 -/
theorem stepCan.dualAux_20 (hαβ : α ≠ β) (hNeAux_8 : β ≠ γ) (hαγ : α ≠ γ) {u v : unifOnA} (hu : stepCan W 𝔭 s a α β u)
    (hu' : stepCan W 𝔭 s a α β (-u)) (hvAux : stepCan W 𝔭 s a β γ v) (hv' : stepCan W 𝔭 s a β γ (-v)) :
    stepCan W 𝔭 s a α γ (u * v) := fun Z h => by
  obtain ⟨c₁, e₁⟩ := hvAux Z h
  obtain ⟨c₂, e₂⟩ := hu _ c₁
  obtain ⟨c₃, e₃⟩ := hv' _ c₂
  obtain ⟨c₄, e₄⟩ := hu' _ c₃
  rw [← mulEq_710 hαβ hNeAux_8 hαγ]
  exact ⟨c₄, e₄.trans (e₃.trans (e₂.trans e₁))⟩
/-- 改写后证明stepCan等条件同时成立。 -/
theorem finInf_3 {𝔖} (hs : ∀ δ, s δ ∈ 𝔖) (hNeA : α ≠ γ) (hE : W.MatIsSymmCases 𝔭 𝔖 (s α) (s γ))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * 𝔭.finInf i * Real.exp (s γ i) ≤ Real.exp (s α i))
    (ha : SubMem (fun j => a (α, j)) fun j => a (γ, j)) :
    stepCan W 𝔭 s a α γ 𝔭.finInf ∧ stepCan W 𝔭 s a α γ (-𝔭.finInf) := by
  have habs : ∀ i, |(𝔭.finInf i : ℝ)| = 𝔭.finInf i := fun i => abs_of_nonneg (by exact_mod_cast finInfNonneg 𝔭 i)
  have step : ∀ Z, R.LocMeasureCond_2 Z s → W.ν 𝔭 (W.K (mvPDvdEval α γ 𝔭.finInf Z) a) = W.ν 𝔭 (W.K Z a) :=
    fun Z h => hE Z s α γ a hNeA h rfl rfl (fun δ _ _ => hs δ) ha
  refine ⟨fun Z h => ⟨updateAux h hNeA (by simpa only [habs] using hu), step Z h⟩, fun Z h => ?_⟩
  have h' : R.LocMeasureCond_2 (mvPDvdEval α γ (-𝔭.finInf) Z) s :=
    updateAux h hNeA (by simpa only [Pi.neg_apply, Int.cast_neg, abs_neg, habs] using hu)
  exact ⟨h', by rw [← step _ h', zEq_43 hNeA]⟩
/-- 用归纳法证明stepCan等条件同时成立。 -/
theorem finInf_2 {𝔖 r z} (hl : W.DepLamCond 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = wt R.n (r - k)) (k : ℕ) (hk : k < r) :
    stepCan W 𝔭 s a (e 0) (e (k + 1)) (𝔭.finInf ^ (k + 1)) ∧ stepCan W 𝔭 s a (e 0) (e (k + 1)) (-𝔭.finInf ^ (k + 1)) := by
  have step : ∀ k < r, stepCan W 𝔭 s a (e k) (e (k + 1)) 𝔭.finInf ∧ stepCan W 𝔭 s a (e k) (e (k + 1)) (-𝔭.finInf) := by
    intro k hk
    refine finInf_3 hs (he _ _ k.lt_succ_self hk) ?_ ?_ ?_
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).1
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).2
    · rw [ha k hk.le, ha _ hk, show r - k = r - (k + 1) + 1 by omega]
      exact subMembershipAddLeAdd _ _
  induction k with
  | zero => simpa only [zero_add, pow_one] using step 0 hk
  | succ k ih =>
    obtain ⟨p, p'⟩ := ih (by omega)
    obtain ⟨q, q'⟩ := step (k + 1) hk
    have h₁ := he 0 (k + 1) (by omega) (by omega)
    have h₂ := he (k + 1) (k + 1 + 1) (by omega) (by omega)
    have h₃ := he 0 (k + 1 + 1) (by omega) (by omega)
    rw [pow_succ _ (k + 1), ← neg_mul]
    exact ⟨p.dualAux_20 h₁ h₂ h₃ p' q q', p'.dualAux_20 h₁ h₂ h₃ (by rwa [neg_neg]) q q'⟩
end ValuationFilterCond
/-- 用归纳法证明指数的上界。 -/
theorem finInfLeExp {W : LocalGeometry R} {𝔭 : valSr} {𝔖 r z} (hl : W.DepLamCond 𝔭 𝔖 r z) (k : ℕ) (hk : k ≤ r) :
    ∀ᶠ i in (R.U : Filter ℕ), (𝔭.finInf i : ℝ) ^ k * Real.exp (z k i) ≤ Real.exp (z 0 i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    filter_upwards [ih (by omega), (hl.2 k hk).2, tendstoFilter.eventually_ge_atTop 1] with i h₁ h₂ hJA
    have h0 : (0 : ℝ) ≤ 𝔭.finInf i := by exact_mod_cast finInfNonneg 𝔭 i
    have h₃ : 𝔭.finInf i * Real.exp (z (k + 1) i) ≤ Real.exp (z k i) := by
      refine le_trans ?_ h₂
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) hJA
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans h₁
end APF.Ultralimits.MeasureRealNonnegMeasureRealMono
end
