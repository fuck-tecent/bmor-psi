import Conjectures.Goldbach.AlreadFieldsGeneral.BinaryFormAbc
import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldAtomBounds
import Conjectures.Goldbach.AlreadFieldsGeneral.RankDimensionComparison2
import Conjectures.Goldbach.AlreadFieldsGeneral.ScaleRegimes2
import Conjectures.Goldbach.AlreadFieldsGeneral.Ultralimits3
import Conjectures.Goldbach.AlreadFieldsGeneral.Ultralimits4
import Conjectures.Goldbach.AlreadFieldsGeneral.WittAuxiliaryPolynomials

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

/- P.M92926 -/
/- 控制二元齐次式的平移、取模和候选消失阶。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open MvPolynomial NumberField Arithmetic.modularCard Arithmetic.F
open APF.PPM.RadicalEqProdPrimeFactorsRadical (ex)
/-- 由aeval构造mvPDvdEval。 -/
def mvPDvdEval {R : Type} [CommRing R] (j : R) (G : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  aeval ![X 0 - C j * X 1, X 1] G
end Arithmetic.HomogSquarefreeCond
end
end

/- P.M99866 -/
/- 通过无穷位估计二元齐次式的系数大小。 -/
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open MvPolynomial NumberField Module Arithmetic.modularCard Arithmetic.F
/-- 要求对数恒等式。 -/
def NumberFieldFinrankCond_40 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), y ≠ 0 →
  (finrank ℚ F : ℝ) * AbcStatement.ht ((x : F) / y) + Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) =
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (x : F)) (w (y : F)))
/-- 要求所需的j存在。 -/
def NumberFieldMvPolyCond_26 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)),
  G ≠ 0 → G.IsHomogeneous q → ∀ (x y : 𝓞 F) (H : ℝ),
      (∀ w : InfinitePlace F, H ≤ Real.log (max (w (x : F)) (w (y : F)))) →
    ∃ j : ℕ, j ≤ finrank ℚ F + q ∧ rangeCoeff G (-(j : 𝓞 F)) 1 ≠ 0 ∧
      ∀ w : InfinitePlace F, H - Real.log (2 * (finrank ℚ F + q + 1)) ≤
          Real.log (w ((x : F) + j * y))
/-- 要求G.IsHomogeneous等条件同时成立。 -/
def MvPolyHomogCond_17 : Prop := ∀ (R : Type) [CommRing R] (j : R) (G : MvPolynomial (Fin 2) R),
  (∀ q, G.IsHomogeneous q → (mvPDvdEval j G).IsHomogeneous q) ∧
  (∀ x y : R, rangeCoeff (mvPDvdEval j G) (x + j * y) y = rangeCoeff G x y) ∧
  rangeCoeff (mvPDvdEval j G) 0 1 = rangeCoeff G (-j) 1 ∧
  (∀ (S : Type) [CommRing S] (f : R →+* S), map f (mvPDvdEval j G) = mvPDvdEval (f j) (map f G)) ∧
  mvPDvdEval (-j) (mvPDvdEval j G) = G
/-- 要求Squarefree。 -/
def MvPolySquarefreeCond : Prop := ∀ (K : Type) [Field K] (j : K) (G : MvPolynomial (Fin 2) K),
  Squarefree G → Squarefree (mvPDvdEval j G)
/-- 要求系数的上界。 -/
def NumberFieldMvPolyCond_27 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (j : ℕ), G.IsHomogeneous q → 0 ≤ B → (∀ i, localHeight (G.coeff i) ≤ B) →
    ∀ i, localHeight ((mvPDvdEval (j : 𝓞 F) G).coeff i) ≤ B + q * Real.log (2 * (j + 1)) + Real.log (q + 1)
/-- 要求polynomialAux_7等条件同时成立。 -/
def MvPolyHomogCond_21 : Prop := ∀ (R : Type) [CommRing R] (q : ℕ) (G : MvPolynomial (Fin 2) R),
    G.IsHomogeneous q →
  (∀ i, (polynomialAux_7 G).coeff i =
    if i ≤ q then G.coeff (Finsupp.single 0 (q - i) + Finsupp.single 1 i) else 0) ∧
  ∀ (S : Type) [CommRing S] (f : R →+* S), polynomialAux_7 (map f G) = (polynomialAux_7 G).map f
/-- 要求polynomialAux_7恒等式。 -/
def CharZeroMvPolyCond_23 : Prop := ∀ (K : Type) [Field K] [CharZero K] (q : ℕ)
    (G : MvPolynomial (Fin 2) K),
  G.IsHomogeneous q → Squarefree G → rangeCoeff G 0 1 ≠ 0 →
    (polynomialAux_7 G).natDegree = q ∧ (polynomialAux_7 G).Separable
/-- 要求存在性。 -/
def NumberFieldPolyCond_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (f : Polynomial (𝓞 F))
    (B' : ℝ),
  1 ≤ q → f.natDegree = q → (f.map (algebraMap (𝓞 F) F)).Separable → 0 ≤ B' →
      (∀ i, localHeight (f.coeff i) ≤ B') →
    ∃ (wittVectorSubfield_16 : 𝓞 F) (u w : Polynomial (𝓞 F)), wittVectorSubfield_16 ≠ 0 ∧ u * f + w * Polynomial.derivative f =
        Polynomial.C wittVectorSubfield_16 ∧
      localHeight wittVectorSubfield_16 ≤ 8 * q ^ 2 * (B' + 1)
/-- 要求Ideal.span的上界。 -/
def NumberFieldMvPolyCond_23 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F))
  (x y : 𝓞 F), y ≠ 0 → rangeCoeff G x y ≠ 0 →
    uniqueFactorizationMonoidAux (Ideal.span {rangeCoeff G x y}) ≤
      finrank ℚ F * heightOneSpectrumIntValuation q G x y + Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ)
/-- 要求a₁恒等式。 -/
def NumberFieldMvPolyCond_19 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F))
  (a b a₁ μ : 𝓞 F), G.IsHomogeneous q → b ≠ 0 → μ ≠ 0 → a₁ * b = μ * a →
    heightOneSpectrumIntValuation q G a₁ μ = heightOneSpectrumIntValuation q G a b
/-- 要求乘积恒等式。 -/
def NumberFieldMvPolyCond_28 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F))
  (j : ℕ) (x y : 𝓞 F), heightOneSpectrumIntValuation q (mvPDvdEval (j : 𝓞 F) G) (x + j * y) y =
      heightOneSpectrumIntValuation q G x y
/-- 要求localHeight的上界。 -/
def NumberFieldMvPolyCond_17 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (x y : 𝓞 F), G.IsHomogeneous q → 0 ≤ B → (∀ i, localHeight (G.coeff i) ≤ B) →
    localHeight (rangeCoeff G x y) ≤ B + Real.log (q + 1) + q * max (localHeight x) (localHeight y)
/-- 要求该结论。 -/
def ArithCond_86 : Prop := NumberFieldFinrankCond_62 → NumberFieldFinrankCond_40
/-- 要求MvPolySquarefreeCond。 -/
def ArithCond_184 : Prop := MvPolyHomogCond_17 → MvPolySquarefreeCond
/-- 要求该结论。 -/
def ArithCond_166 : Prop := MvPolyHomogCond_17 → NumberFieldMvPolyCond_28
end Arithmetic.HomogSquarefreeCond
end
end

/- P.M60969 -/
/- 研究维特坐标多项式的求值及平移。 -/
section
section
noncomputable section
namespace Arithmetic.AdditivePointCond_2
open Module MvPolynomial
variable {F : Type} [Field F] {M : ℕ}
/-- 逐点定义lift。 -/
def lift (f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) F) (x : Fin (M + 1) → F) : Fin (M + 1) → F :=
  fun l => eval x (f l)
end Arithmetic.AdditivePointCond_2
end
end
end

/- P.M59858 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA PrimesMass
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 汇集g、oneBound_33等数据。 -/
structure ProjectiveVarietiesRealCondData {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → smVarieties) (α γ : σ) (w : σ × Fin R.n → ℝ≥0) (k : ℕ)
    (N : Fin k → ℤ) (a : ℝ≥0) where
  g : Fin k → ProjVarsAux
  oneBound_33 : ∀ v, N v = 0 → g v = 1
  hRealCondGt : ∀ v δ, R.RealCond_2 (g v • Z δ) (Function.update Z α (Z α + (fun _ => N v : unifOnA) • Z γ) δ)
  mvPolyAux_7 : ℕ → S.A.M.F
  rep : S.RepresentsFn mvPolyAux_7 (S.truncate a (S.K Z w)).1
  ht : S.ht mvPolyAux_7 ≤ S.D (S.K Z w)
  E : ℕ → AGG.SuppDeg S.A k
  exIsFac : ∀ i v, (E i).exIsFac v = !![1, -N v; 0, 1]
  z : ∀ i v, (E i).z v = g v i • mvPolyAux_7 i
  range : ∀ i v, (E i).R v = ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
  H : ℕ
  diteEqLeftConstEq : ∀ i, (E i).H = H
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → smVarieties} {z : σ → ℕ → ℝ} {α γ : σ} {w : σ × Fin R.n → ℝ≥0}
  {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0}
/-- 分情形证明所需的g存在。 -/
private theorem logBd8 (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (u : ℤ) : ∃ g : ProjVarsAux, (u = 0 → g = 1) ∧
      ∀ δ, R.RealCond_2 (g • Z δ) (Function.update Z α (Z α + (fun _ => u : unifOnA) • Z γ) δ) := by
  by_cases hu : u = 0
  · refine ⟨1, fun _ => rfl, fun δ => ?_⟩
    have statement_eq_proof_type : Z α + (fun _ => u : unifOnA) • Z γ = Z α := by
      funext i ω
      simp [hu]
    rw [statement_eq_proof_type, Function.update_eq_self, one_smul]
    exact .reflA _
  · have small : R.BelowA (fun i ω => u * Z γ i ω) fun i => |(u : ℝ)| * Real.exp (z α i) / R.J i := by
      refine (hZImpl.addGtLog γ).finEqRk.mono' (.of_forall fun _ => measureReal_nonneg) ?_
      filter_upwards [hz, UFTopUnif.tendstoFilter.eventually_gt_atTop 0] with i hi hJA
      refine measureReal_mono ?_
      intro ω hω
      simp only [Set.mem_setOf_eq] at hω ⊢
      refine lt_of_le_of_lt (b := Real.exp (z α i) / R.J i) ?_ ?_
      · rwa [le_div_iff₀ hJA, ← Real.exp_log hJA, ← Real.exp_add, Real.exp_le_exp]
      · rwa [Int.cast_mul, abs_mul, mul_div_assoc, mul_lt_mul_iff_right₀ (abs_pos.2 (Int.cast_ne_zero.2 hu))] at hω
    obtain ⟨hElimGt, law⟩ := UFTopUnif.updateGt_3 hZImpl α (fun _ x => u * x γ)
      (fun _ _ _ h => congrArg (u * ·) (h γ hNeA.symm)) ⟨_, small⟩
    obtain ⟨g, hg⟩ := UFTopUnif.existsProjectiveVarietiesReal hZImpl.1 hElimGt.1 law
    exact ⟨g, fun h => absurd h hu, hg⟩
/-- 化简后证明Nonempty。 -/
theorem logBoundRep (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (w) (hN : Function.Injective N) (a) :
    Nonempty (S.ProjectiveVarietiesRealCondData Z α γ w k N a) := by
  choose g oneBound_33 hRealCondGt using fun v => logBd8 hZImpl hNeA hz (N v)
  obtain ⟨y, rep, least⟩ := S.inlCondEq (S.K Z w)
  obtain ⟨mvPolyAux_7, coeffEqAeval, height, -, lab⟩ := rep.truncate a
  let D : ℕ → BinFm.Data S.A.M k := fun i =>
    { g := fun v => matZ ℚ (exMvIdeal (N v))
      det := fun v => by simp [matZ, Matrix.det_fin_two]
      pairwise_point_ne := fun v v' h => by simpa [matZ] using hN.ne h.symm
      z := fun v => g v i • mvPolyAux_7 i
      R := fun _ => ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
      int := fun v => TransIsLtOne.mapTopBot (lab i) (g v i) }
  let E : ℕ → AGG.SuppDeg S.A k := fun i =>
    { D i with
      exIsFac := fun v => exMvIdeal (N v)
      cast := fun _ => rfl
      one := fun v => by simp [Matrix.det_fin_two]
      fin := fun v => (coeffEqAeval.1.fin i).valStrictBd (g v i)
      H := Finset.univ.sup fun v => maxAbs (exMvIdeal (N v))
      bound := fun v => Finset.le_sup (f := fun v => maxAbs (exMvIdeal (N v))) (Finset.mem_univ v) }
  exact ⟨⟨g, oneBound_33, hRealCondGt, mvPolyAux_7, coeffEqAeval, height.trans_eq least, E, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, _,
    fun _ => rfl⟩⟩
namespace ProjectiveVarietiesRealCondData
variable {S} (F : S.ProjectiveVarietiesRealCondData Z α γ w k N a)
/-- 化简后证明S.RepresentsFn。 -/
private theorem inlCondGt_2 (v : Fin k) : S.RepresentsFn (fun i => (F.E i).z v) (F.g v • S.truncate a (S.K Z w)).1 := by
  simp only [F.z]
  exact (F.rep.valStrictBd (F.g v)).1
/-- 化简后证明OneMod。 -/
private theorem oneInf : OneMod S F.E N F.H (k * (2 * a + 1)) where
  exIsFac := F.exIsFac
  adm v := (F.inlCondGt_2 v).1
  range := (lamBd12 S (2 * a)).mono fun i hi => by
    simp only [BinFm.Data.sumR, F.range, Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.cast_mul, NNReal.coe_mul,
      NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, mul_assoc (k : ℝ)] at hi ⊢
    exact mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg k)
  diteEqLeftConstEq := F.diteEqLeftConstEq
/-- 改写后证明S.KillingSm。 -/
private theorem updateZMod_3 (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ) {E} (hE : R.FilterPrimesPrimes Z E) (v : Fin k) :
    S.KillingSm (F.g v • S.K Z w) (updateZMod_2 S E α γ w (N v)) := by
  rw [S.impSmulGt Z _ w fun δ => ⟨_, hZImpl.addGtLog δ⟩]
  exact S.overEqUnfoldGt (fun δ => ⟨_, (hZImpl.smul (F.g v)).addGtLog δ⟩)
    ((updateGt_5 hE hNeA (N v)).fEqIsBigO fun δ => (F.hRealCondGt v δ).symm) w
/-- 化简后证明Tendsto。 -/
private theorem tendstoGtDist_12 (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ) {E} (hE : R.FilterPrimesPrimes Z E) :
    Tendsto (fun p => (∑ v, dist (S.A.reduceFil p.2 ((F.E p.1).z v)) (updateZMod_2 S E α γ w (N v) p)) / S.lam p.1) R.filterPrimes
      (𝓝 (k * dist (S.K Z w) (S.truncate a (S.K Z w)))) := by
  have powNeZero : ∀ v, Tendsto (fun p => dist (S.A.reduceFil p.2 ((F.E p.1).z v)) (updateZMod_2 S E α γ w (N v) p) / S.lam p.1)
      R.filterPrimes (𝓝 (dist (S.K Z w) (S.truncate a (S.K Z w)))) := fun v =>
    ((S.valLePow3.distEq_85 (F.g v) _ _).trans (dist_comm _ _)) ▸
      (resGt (F.inlCondGt_2 v)).tendstoGtDist (F.updateZMod_3 hZImpl hNeA hE v)
  simpa only [← Finset.sum_div, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
    tendsto_finsetSum Finset.univ fun v _ => powNeZero v
/-- 改写后证明Tendsto。 -/
private theorem tendstoGtRes_2 : Tendsto (fun p : ℕ × Nat.Primes =>
    (∑ v, RMA.radius (S.A.reduceFil p.2 ((F.E p.1).z v))) / S.lam p.1) R.filterPrimes (𝓝 (k * radius (S.truncate a (S.K Z w)))) := by
  have powNeZero : ∀ v, Tendsto (fun p : ℕ × Nat.Primes => RMA.radius (S.A.reduceFil p.2 ((F.E p.1).z v)) / S.lam p.1)
      R.filterPrimes (𝓝 (radius (S.truncate a (S.K Z w)))) := fun v => by
    rw [radius, ← S.valLePow3.distEq_85 (F.g v), S.valLePow3.valEqZero4]
    exact (resGt (F.inlCondGt_2 v)).tendstoGtLam
  simpa only [← Finset.sum_div, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
    tendsto_finsetSum Finset.univ fun v _ => powNeZero v
end ProjectiveVarietiesRealCondData
/-- 改写后证明z₀。 -/
theorem distInlCond (hn : 0 < R.n) (F : S.ProjectiveVarietiesRealCondData Z α γ w k N a)
    (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ) (hk : 0 < k) (hN : Function.Injective N)
    (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) (s₁ s₂ : unifOnA) (h₁ : R.FilterExp2 s₁) (h₂ : R.FilterExp2 s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i)
    (hL : ∃ lowOnePt, R.MesUnif (s₂ • Z α + s₁ • Z γ) lowOnePt) :
    let z₀ := S.K Z w
    let tendstoGtCoeff := dist z₀ (S.truncate a z₀)
    let m := eNNRealLeMetric R.n S.κ (fun j => w (α, j)) - eNNRealLeMetric R.n S.κ fun j => w (γ, j)
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.RepresentsFn y x.1 ∧
      (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).rHBd (atTopElim (s₁ i, s₂ i)) ∧ BinFm.IntStep (y i) (F.E i).sumR) ∧
      k * radius z₀ ^ 2 - m - k * tendstoGtCoeff * radius z₀ ≤ radius x * radius z₀ ∧ radius x ≤ k * radius z₀ ∧
      dist ((k : ℝ≥0)⁻¹ • x) (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) ≤ tendstoGtCoeff + √(2 * m / k) := by
  intro z₀ tendstoGtCoeff m
  have unit := hs.mono fun _ hi => hi.1
  have evalEqZero_3 := LocalGeometry.GradedFam.famAux_2 hZImpl
  obtain ⟨E, hE⟩ := UFTopUnif.zModLePow hZImpl.1 evalEqZero_3.2
  obtain ⟨x, y, rep, fibre⟩ := F.oneInf.filterE2 h₁ h₂ hs
  have hx := F.oneInf.lowDigits hN h₁ h₂ (hs.mono fun _ hi => ⟨hi.1, hi.2.2⟩) rep (fibre.mono fun _ hi => hi.1)
  have hz : S.KillingSm _ (updateZMod S E α γ w s₁ s₂) := S.overEqUnfoldGt (evalEqZero_3.mvPDvdEval hNeA h₂ unit hL).1 (hE.mvPDvdEval hNeA h₂ unit) w
  have norm : radius (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) = radius z₀ := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricCone.powEqRk, MetricCone.powEqRk]
    exact (S.valLePow3.matrixEqMin (evalEqZero_3.mvPDvdEval hNeA h₂ unit hL) w w).trans (S.valLePow3.matrixEqMin evalEqZero_3 w w).symm
  have evalBd := distBound_135 S hN (fun v p => S.A.reduceFil p.2 ((F.E p.1).z v)) (fun v => updateZMod_2 S E α γ w (N v)) s₁ s₂
  obtain ⟨lower, opTgt⟩ := comapSmId7 hk hx hz (evalBd.mono fun _ hp => hp.1) (F.tendstoGtDist_12 hZImpl hNeA hE)
    (by simpa only [← sub_div] using (tendstoGtLam4 S fun j => w (α, j)).sub (tendstoGtLam4 S fun j => w (γ, j)))
    (univBd2 S w hE hNeA hN h₂ unit) (updateZModBound S w hn hE hNeA hN hw h₂ unit)
  refine ⟨x, y, rep, fibre, ?_, ?_, opTgt⟩
  · rw [← norm]
    exact lower.trans (le_of_abs_le (MetricCone.matLeMul _ _))
  · refine le_trans (le_of_tendsto_of_tendsto hx.tendstoGtLam F.tendstoGtRes_2 (evalBd.mono fun p hp => ?_))
      (mul_le_mul_of_nonneg_left (S.shortLipschitzWithLe a z₀) (Nat.cast_nonneg k))
    exact div_le_div_of_nonneg_right hp.2 (Nat.cast_nonneg _)
end IndepH
end APF.Ultralimits
end
end

/- P.M90239 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRight
variable {R : UFTopUnif} {S : IndepH R}
/-- 逐点定义rangeBd。 -/
def rangeBd (k : ℕ) : Fin (k + 1) → ℤ := fun v => -((v : ℕ) : ℤ)
/-- 用外延性验证Function.Injective。 -/
theorem injectiveGtZMod_2 (k : ℕ) : Function.Injective (rangeBd k) := fun v w h => by
  simp only [rangeBd] at h
  exact Fin.ext (by omega)
/-- 定义den的取值规则。 -/
def den : valSr → unifOnA
  | .fin _ => 1
  | .inf u => coeffEqSupp u
/-- 化简后证明natDeg恒等式。 -/
theorem evalE11 (𝔭 : valSr) (X Y : smVarieties) : 𝔭.natDeg X Y = den 𝔭 • X + 𝔭.finInf • Y := by
  cases 𝔭 <;> simp [valSr.natDeg, den, valSr.finInf]
/-- 由exacts推出R.FilterExp2等条件同时成立。 -/
theorem finInfDen {𝔭 : valSr} (h : 𝔭.SrLam R) : R.FilterExp2 𝔭.finInf ∧ R.FilterExp2 (den 𝔭) := by
  cases 𝔭
  exacts [⟨h.2.1, UFTopUnif.cGt 1⟩, ⟨UFTopUnif.cGt 1, h.2.1⟩]
/-- 由多项式不等式推出den不等。 -/
theorem denNeIsCoprime {𝔭 : valSr} (h : 𝔭.SrLam R) (k : ℕ) : ∀ᶠ i in (R.U : Filter ℕ),
    den 𝔭 i ≠ 0 ∧ IsCoprime (𝔭.finInf i) (den 𝔭 i) ∧ ∀ v, 𝔭.finInf i ≠ rangeBd k v * den 𝔭 i := by
  filter_upwards [h.1] with i hi
  cases 𝔭 with
  | fin u =>
    refine ⟨one_ne_zero, isCoprime_one_right, fun v => ?_⟩
    change 2 ≤ u i at hi
    change (u i : ℤ) ≠ -((v : ℕ) : ℤ) * 1
    omega
  | inf u =>
    change 2 ≤ u i at hi
    refine ⟨by change (u i : ℤ) ≠ 0; omega, isCoprime_one_left, fun v => ?_⟩
    change (1 : ℤ) ≠ -((v : ℕ) : ℤ) * (u i : ℤ)
    nlinarith [mul_nonneg (Int.natCast_nonneg v) (Int.natCast_nonneg (u i))]
/-- 由filterGtLog推出Tendsto等条件同时成立。 -/
theorem tendstoGtLog {𝔭 : valSr} (h : 𝔭.SrLam R) :
    Tendsto (fun i => Real.log (𝔭.u i) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) ∧ 0 ≤ 𝔭.depth R :=
  h.2.1.filterGtLog
/-- 整理多项式得幂的上界。 -/
theorem powLeG_3 {x c : S.X} {y z : ℕ → S.A.M.F} (hy : S.RepresentsFn y x.1) (hz : S.RepresentsFn z c.1) {L G e : ℕ → ℝ} {l g : ℝ}
    (hL : Tendsto (fun i => L i / R.J i) (R.U : Filter ℕ) (𝓝 l))
    (hG : Tendsto (fun i => G i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 g))
    (he : Tendsto (fun i => e i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 0)) (k : ℝ)
    (h : ∀ᶠ i in (R.U : Filter ℕ), L i * RMA.radius (y i).negShift ^ 2 -
      k * (L i * RMA.radius (z i).negShift * RMA.radius (y i).negShift) + S.d.D (y i) - (k + 1) * S.d.D (z i) - (k + 1) * e i ≤
        G i) :
    l * radius x ^ 2 - k * (l * radius c * radius x) + S.ht y - (k + 1) * S.ht z ≤ g := by
  have ny := (IndepH.RepresentsFn.tendstoGtLam hy).2.1
  have nz := (IndepH.RepresentsFn.tendstoGtLam hz).2.1
  have lim := ((((hL.mul (ny.pow 2)).sub (((hL.mul nz).mul ny).const_mul k)).add
    (IndepH.IntLog.tendstoBound_3 hy.1).1).sub ((IndepH.IntLog.tendstoBound_3 hz.1).1.const_mul (k + 1))).sub (he.const_mul (k + 1))
  rw [mul_zero, sub_zero] at lim
  refine le_of_tendsto_of_tendsto lim hG ?_
  filter_upwards [h, UFTopUnif.tendstoFilter.eventually_gt_atTop 0] with i hi hJA
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right hi (by positivity))
  ring
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → smVarieties} {α γ : σ} {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {a : ℝ≥0}
  (F : S.ProjectiveVarietiesRealCondData Z α γ w (k + 1) (rangeBd k) a)
/-- 由S.lam构造mulMemMap。 -/
abbrev mulMemMap (S : IndepH R) (a : ℝ≥0) (i : ℕ) : ℕ := ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
/-- 改写后证明S.d。 -/
theorem mvPolyAux_448 (i : ℕ) : RangeHeightNormTrivData S.d (F.E i) (mulMemMap S a i) (S.d.D (F.mvPolyAux_7 i)) (RMA.radius (F.mvPolyAux_7 i).negShift) where
  exIsFac v := by rw [F.exIsFac, rangeBd, neg_neg]
  range := F.range i
  height v := by rw [F.z]; exact S.d.actAbsEq _ (F.rep.1.fin i)
  norm v := by
    have negShift : (F.g v i • F.mvPolyAux_7 i).negShift = F.g v i • (F.mvPolyAux_7 i).negShift := by
      rw [GsGeo.arLeftMat, L2F.negShift, GsGeo.sgMatEq]; rfl
    rw [F.z, negShift, RMA.radius, RMA.radius, ← dist_smul (F.g v i) (F.mvPolyAux_7 i).negShift 0, GsGeo.arLeftMat _ _ 0,
      GsGeo.exFilter]
/-- 改写后证明F.E恒等式。 -/
theorem mvPolyEq_187 (i : ℕ) : (F.E i).z 0 = F.mvPolyAux_7 i := by
  rw [F.z, F.oneBound_33 0 rfl, Pi.one_apply, one_smul]
/-- 化简后证明Tendsto。 -/
theorem tendstoGtLam7 : Tendsto (fun i => log7 S.c₀ (k + 1) (mulMemMap S a i) (F.E i).H / ((S.lam i : ℝ) ^ 2 * R.J i))
    (R.U : Filter ℕ) (𝓝 0) := by
  simp only [F.diteEqLeftConstEq]
  exact tendstoGtLam_16 _ _ _ (lamBd12 S (2 * a))
variable {x : S.X} {y : ℕ → S.A.M.F}
/-- 沿滤子验证幂的上界。 -/
theorem valRingBound_6 {u : ℕ → ℕ} (hu : (valSr.fin u).SrLam R) (hy : S.RepresentsFn y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).rHBd (atTopElim (u i, 1))) :
    (valSr.fin u).depth R * radius x ^ 2 - k * ((valSr.fin u).depth R * radius (S.truncate a (S.K Z w)) * radius x) + S.ht y -
      (k + 1) * S.ht F.mvPolyAux_7 ≤ (valSr.fin u).depth R * (S.surjIffVal _).limTop x ((S.surjIffVal (.fin u)).ν (S.truncate a (S.K Z w))) := by
  have zero : (valSr.fin 1).depth R = 0 := by
    simpa [valSr.depth, valSr.u, UFTopUnif.logLeRk2] using UFTopUnif.limsupReal (R := R) (tendsto_const_nhds (x := (0 : ℝ)))
  have mvP4 := S.valRingEq_4 u 1 u 1 x (S.truncate a (S.K Z w)) (by simp) hu zero (UFTopUnif.cGt 1) (by simp)
  rw [Nat.cast_one, one_smul] at mvP4
  rw [← mvP4]
  refine powLeG_3 hy F.rep (tendstoGtLog hu).1 (S.tendstoGtMvPoly_2 hu.2.1 hy F.rep) (tendstoGtLam7 F) k ?_
  filter_upwards [e, hu.1] with i e hi
  rw [e]
  simpa only [mvPolyEq_187, valSr.u] using (mvPolyAux_448 F i).fin S.hA.clsA3 hi
/-- 清分母后证明幂的上界。 -/
theorem valRingBound_4 {u : ℕ → ℕ} (hu : (valSr.inf u).SrLam R) (hy : S.RepresentsFn y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).rHBd (atTopElim (1, u i)) ∧ BinFm.IntStep (y i) (F.E i).sumR) :
    (valSr.inf u).depth R * radius x ^ 2 - k * ((valSr.inf u).depth R * radius (S.truncate a (S.K Z w)) * radius x) + S.ht y -
      (k + 1) * S.ht F.mvPolyAux_7 ≤ (valSr.inf u).depth R * (S.surjIffVal _).limTop x ((S.surjIffVal (.inf u)).ν (S.truncate a (S.K Z w))) := by
  have log : ∀ᶠ i in (R.U : Filter ℕ), 0 < Real.log (u i) :=
    hu.1.mono fun i hi => Real.log_pos (by exact_mod_cast hi)
  have ranges : ∀ᶠ i in (R.U : Filter ℕ), BinFm.IntStep (y i) ((k + 1) * mulMemMap S a i) ∧ BinFm.IntStep (F.mvPolyAux_7 i) (mulMemMap S a i) ∧
      (((k + 1) * mulMemMap S a i : ℕ) : ℝ) ≤ (k + 1) * ((2 * a : ℝ≥0) + 1) * S.lam i ∧
      (mulMemMap S a i : ℝ) ≤ (k + 1) * ((2 * a : ℝ≥0) + 1) * S.lam i ∧ 1 ≤ |(u i : ℚ)| := by
    filter_upwards [e, hu.1, lamBd12 S (2 * a)] with i e hi hr
    have exists_ne_zero_ne_one : (((k + 1) * mulMemMap S a i : ℕ) : ℝ) ≤ (k + 1) * ((2 * a : ℝ≥0) + 1) * S.lam i := by
      rw [Nat.cast_mul, Nat.cast_succ, mul_assoc]
      gcongr
    refine ⟨?_, ?_, exists_ne_zero_ne_one, le_trans (by exact_mod_cast Nat.le_mul_of_pos_left _ k.succ_pos) exists_ne_zero_ne_one, ?_⟩
    · simpa [BinFm.Data.sumR, F.range, mulMemMap] using e.2
    · simpa only [mvPolyEq_187, F.range] using (F.E i).int 0
    · rw [Nat.abs_cast]
      exact_mod_cast Nat.le_of_succ_le hi
  have one : Tendsto (fun i => Real.log |((u i : ℚ) : ℝ)| / Real.log (u i)) (R.U : Filter ℕ) (𝓝 ((1 : ℝ≥0) : ℝ)) :=
    tendsto_const_nhds.congr' (log.mono fun i hi => by simp [hi.ne'])
  have lim := (tendstoGtLog hu).1.mul
    ((S.infAux_3 hu).logBd16 x (S.truncate a (S.K Z w)) y F.mvPolyAux_7 _ _ _ (fun i => u i) 1 hy F.rep ranges one)
  rw [one_smul] at lim
  refine powLeG_3 hy F.rep (tendstoGtLog hu).1
    (G := fun i => S.d.logBd16 (y i) (F.mvPolyAux_7 i) ((k + 1) * mulMemMap S a i) (mulMemMap S a i) (u i)) (lim.congr' ?_)
    (tendstoGtLam7 F) k ?_
  · filter_upwards [log] with i hi
    simp only [valSr.u]
    field_simp
  · filter_upwards [e, hu.1] with i e hi
    rw [e.1]
    simpa only [mvPolyEq_187, valSr.u] using (mvPolyAux_448 F i).degLeN S.hA.clsA3 hi
/-- 借助单调性证明幂的上界。 -/
theorem depthBound_3 {𝔭 : valSr} (h : 𝔭.SrLam R) (hy : S.RepresentsFn y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).rHBd (atTopElim (𝔭.finInf i, den 𝔭 i)) ∧ BinFm.IntStep (y i) (F.E i).sumR) :
    𝔭.depth R * radius x ^ 2 - k * (𝔭.depth R * radius (S.K Z w) * radius x) + S.D x - (k + 1) * S.D (S.K Z w) ≤
      𝔭.depth R * (S.surjIffVal 𝔭).limTop x ((S.surjIffVal 𝔭).ν (S.truncate a (S.K Z w))) := by
  have main : 𝔭.depth R * radius x ^ 2 - k * (𝔭.depth R * radius (S.truncate a (S.K Z w)) * radius x) + S.ht y -
      (k + 1) * S.ht F.mvPolyAux_7 ≤ 𝔭.depth R * (S.surjIffVal 𝔭).limTop x ((S.surjIffVal 𝔭).ν (S.truncate a (S.K Z w))) := by
    cases 𝔭
    exacts [valRingBound_6 F h hy (e.mono fun _ => And.left), valRingBound_4 F h hy e]
  have depth := (tendstoGtLog h).2
  refine le_trans ?_ main
  gcongr
  exacts [S.shortLipschitzWithLe a _, S.csInfLeInlCondLe hy, F.ht]
end APF.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRight
end
end

/- P.M70859 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRight
variable {R : UFTopUnif} {S : IndepH R}
/-- 清分母后证明幂的上界。 -/
theorem sumBound_40 {n X m tendstoGtCoeff k : ℝ} (hk : 0 ≤ k) (h : (k + 1) * n ^ 2 - m - (k + 1) * tendstoGtCoeff * n ≤ X * n) :
    n ^ 2 - m - (m / (k + 1) + (k + 2) * tendstoGtCoeff * n) ≤ (X ^ 2 - k * (n * X)) / (k + 1) := by
  have pos : 0 < k + 1 := by linarith
  rw [le_div_iff₀ pos]
  have e : (n ^ 2 - m - (m / (k + 1) + (k + 2) * tendstoGtCoeff * n)) * (k + 1) =
      (k + 1) * n ^ 2 - (k + 2) * (m + (k + 1) * tendstoGtCoeff * n) := by
    field_simp
    ring
  have := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ k + 2)
  rw [e]
  nlinarith [sq_nonneg ((k + 1) * n - X)]
/-- 改写后证明差的上界。 -/
theorem subLeDist_28 {v : S.LimitPlace} (h : v.ColumnAxioms) (x z z' : S.X) :
    v.limTop x (v.ν z) - v.limTop x (v.ν z') ≤ radius x * dist z z' := by
  have zero : ∀ p, v.limTop 0 p = 0 := fun p => by simpa [MetricCone.zero_smul'] using h.natAbsEqMul 0 x p
  have := h.subLeDist_3 x 0 (v.ν z) (v.ν z')
  rw [zero, zero, sub_zero, sub_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_left (h.hDistBound z z') dist_nonneg)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → smVarieties} {z : σ → ℕ → ℝ} {α γ : σ} {w : σ × Fin R.n → ℝ≥0}
/-- 清分母后证明z₀。 -/
theorem polyE2 (hn : 0 < R.n) {𝔭 : valSr} (hNeA : α ≠ γ) (hZImpl : R.LocMeasureCond_2 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (hWeightedHomogeneousComponent : 𝔭.SrLam R)
    (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ lowOnePt, R.MesUnif (𝔭.natDeg (Z α) (Z γ)) lowOnePt)
    (k : ℕ) (a : ℝ≥0) :
    let z₀ := S.K Z w
    let tendstoGtCoeff := dist z₀ (S.truncate a z₀)
    let m := eNNRealLeMetric R.n S.κ (fun j => w (α, j)) - eNNRealLeMetric R.n S.κ fun j => w (γ, j)
    ∃ x : S.X, dist x (S.K (Function.update Z α (𝔭.natDeg (Z α) (Z γ))) w) ≤ tendstoGtCoeff + √(2 * m / (k + 1)) ∧
      𝔭.depth R * (radius z₀ ^ 2 - m) + S.D x - S.D z₀ - 𝔭.depth R * (m / (k + 1) + (k + 3) * tendstoGtCoeff * radius z₀) ≤
        𝔭.depth R * (S.surjIffVal 𝔭).limTop x ((S.surjIffVal 𝔭).ν z₀) := by
  intro z₀ tendstoGtCoeff m
  obtain ⟨F⟩ := S.logBoundRep hZImpl hNeA hz w (injectiveGtZMod_2 k) a
  rw [evalE11] at hL ⊢
  obtain ⟨x, y, hy, e, lower, upper, opTgt⟩ := S.distInlCond hn F hZImpl hNeA k.succ_pos (injectiveGtZMod_2 k) hw 𝔭.finInf (den 𝔭)
    (finInfDen hWeightedHomogeneousComponent).1 (finInfDen hWeightedHomogeneousComponent).2 (denNeIsCoprime hWeightedHomogeneousComponent k) hL
  have pos : (0 : ℝ) < k + 1 := by positivity
  have depth := (tendstoGtLog hWeightedHomogeneousComponent).2
  have bGt := S.bGt hWeightedHomogeneousComponent
  refine ⟨((k + 1 : ℕ) : ℝ≥0)⁻¹ • x, by exact_mod_cast opTgt, ?_⟩
  push_cast at lower upper
  have main := div_le_div_of_nonneg_right (depthBound_3 F hWeightedHomogeneousComponent hy e) pos.le
  have distBd4 := mul_le_mul_of_nonneg_left (sumBound_40 k.cast_nonneg lower) depth
  have move : (S.surjIffVal 𝔭).limTop x ((S.surjIffVal 𝔭).ν (S.truncate a z₀)) / (k + 1) ≤
      (S.surjIffVal 𝔭).limTop x ((S.surjIffVal 𝔭).ν z₀) / (k + 1) + tendstoGtCoeff * radius z₀ := by
    have evalBd := subLeDist_28 bGt x (S.truncate a z₀) z₀
    rw [dist_comm] at evalBd
    have := mul_le_mul_of_nonneg_right upper (dist_nonneg : 0 ≤ tendstoGtCoeff)
    rw [div_add' _ _ _ pos.ne']
    exact div_le_div_of_nonneg_right (by linarith) pos.le
  have moveEqStep := mul_le_mul_of_nonneg_left move depth
  have split : (𝔭.depth R * radius x ^ 2 - k * (𝔭.depth R * radius z₀ * radius x) + S.D x - (k + 1) * S.D z₀) / (k + 1) =
      𝔭.depth R * ((radius x ^ 2 - k * (radius z₀ * radius x)) / (k + 1)) + S.D x / (k + 1) - S.D z₀ := by
    field_simp
  rw [split, mul_div_assoc] at main
  rw [S.natAbsEqMul2, bGt.natAbsEqMul]
  push_cast
  rw [inv_mul_eq_div, inv_mul_eq_div]
  linarith
end APF.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRight
end
end

/- P.M16449 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 由线性关系推出所需的x存在。 -/
theorem distGt (hn : 0 < R.n) :
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → smVarieties) z (α γ : σ) w (𝔭 : valSr), α ≠ γ →
    R.LocMeasureCond_2 Z z → (∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) → 𝔭.SrLam R →
    SubMem (fun j => w (α, j)) (fun j => w (γ, j)) →
    (∃ lowOnePt, R.MesUnif (𝔭.natDeg (Z α) (Z γ)) lowOnePt) →
    ∀ ε > 0, ∃ x : S.X, dist x (S.K (Function.update Z α (𝔭.natDeg (Z α) (Z γ))) w) ≤ ε ∧
      𝔭.depth R * (radius (S.K Z w) ^ 2 - (eNNRealLeMetric R.n S.κ (fun j => w (α, j)) - eNNRealLeMetric R.n S.κ fun j => w (γ, j))) + S.D x
        - S.D (S.K Z w) - ε ≤ 𝔭.depth R * S.valLePow3.limTop 𝔭 x (S.valLePow3.ν 𝔭 (S.K Z w)) := by
  intro σ _ _ Z z α γ w 𝔭 hNeA hZImpl hz hWeightedHomogeneousComponent hw hL ε hε
  have hz' : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i := by
    filter_upwards [hz, UFTopUnif.tendstoFilter.eventually_ge_atTop 1] with i hi hJA
    linarith [Real.log_nonneg hJA]
  set m := eNNRealLeMetric R.n S.κ (fun j => w (α, j)) - eNNRealLeMetric R.n S.κ fun j => w (γ, j)
  have nodes : ∀ c : ℝ, Tendsto (fun k : ℕ => c / (k + 1)) atTop (𝓝 0) := fun c =>
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have root : Tendsto (fun k : ℕ => √(2 * m / (k + 1))) atTop (𝓝 0) := by simpa using (nodes (2 * m)).sqrt
  obtain ⟨k, hk₁, hk₂⟩ := ((root.eventually_le_const (half_pos hε)).and
    ((nodes (𝔭.depth R * m)).eventually_le_const (half_pos hε))).exists
  have tail : Tendsto (fun a => dist (S.K Z w) (S.truncate a (S.K Z w))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := S.K Z w)).dist (S.tendstoGtAtTop_11 (S.K Z w))
  have tail' := tail.const_mul (𝔭.depth R * (k + 3) * radius (S.K Z w))
  rw [mul_zero] at tail'
  obtain ⟨a, ha₁, ha₂⟩ :=
    ((tail.eventually_le_const (half_pos hε)).and (tail'.eventually_le_const (half_pos hε))).exists
  obtain ⟨x, opTgt, elimBd4⟩ := IsCoprimeOneLeftIsCoprimeOneRight.polyE2 (S := S) hn hNeA hZImpl hz' hWeightedHomogeneousComponent hw hL k a
  rw [mul_div_assoc] at hk₂
  exact ⟨x, by linarith, le_trans (by linarith) elimBd4⟩
/-- 由fin_cases推出所需的ρ存在。 -/
private theorem existsFinCasesExacts {x y z : S.A.M.F} (hx : ∃ ρ, BinFm.IntStep x ρ) (hy : ∃ ρ, BinFm.IntStep y ρ)
    (hz : ∃ ρ, BinFm.IntStep z ρ) (v : Fin 3) : ∃ ρ, BinFm.IntStep (![x, y, z] v) ρ := by
  fin_cases v
  exacts [hx, hy, hz]
/-- 由1推出所需的ρ存在。 -/
private theorem RepresentsFn.lab {x : S.filterAux_6} {y} (h : S.RepresentsFn y x) (i : ℕ) : ∃ ρ, BinFm.IntStep (y i) ρ :=
  ⟨_, h.1.range.choose_spec.1 i⟩
variable {S} in
/-- 化简后证明商的上界。 -/
private theorem triLeDist {x y z u v w : S.filterAux_6} {x' y' z' u' v' w'} (hx : S.RepresentsFn x' x) (hy : S.RepresentsFn y' y)
    (hz : S.RepresentsFn z' z) (hu : S.RepresentsFn u' u) (hvAux : S.RepresentsFn v' v) (hw : S.RepresentsFn w' w) (i : ℕ) :
    RMA.radius (S.triA (x' i) (y' i) (z' i)) / S.lam i - RMA.radius (S.triA (u' i) (v' i) (w' i)) / S.lam i ≤
      dist (x' i) (u' i) / S.lam i + dist (y' i) (v' i) / S.lam i + dist (z' i) (w' i) / S.lam i ∧
    RMA.radius (S.triA (x' i) (y' i) (z' i)) / S.lam i ≤
      RMA.radius (x' i) / S.lam i + RMA.radius (y' i) / S.lam i + RMA.radius (z' i) / S.lam i := by
  have evalBd := distBound_75 S.A.mass injectiveOnePoint (S.existsFinCasesExacts (RepresentsFn.lab S hx i) (RepresentsFn.lab S hy i) (RepresentsFn.lab S hz i))
    (S.existsFinCasesExacts (RepresentsFn.lab S hu i) (RepresentsFn.lab S hvAux i) (RepresentsFn.lab S hw i)) (s := (0, 1)) (by simp)
  simp only [Fin.sum_univ_three, Matrix.cons_val] at evalBd
  have triA := dist_triangle (S.triA (x' i) (y' i) (z' i)) (S.triA (u' i) (v' i) (w' i)) 0
  simp only [← sub_div, ← add_div]
  exact ⟨div_le_div_of_nonneg_right ((sub_le_iff_le_add.2 triA).trans evalBd.1) (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right evalBd.2 (Nat.cast_nonneg _)⟩
variable {S} in
/-- 改写后证明Tendsto。 -/
private theorem tendstoGtTri_2 {x y z : S.filterAux_6} {x' y' z'} (hx : S.RepresentsFn x' x) (hy : S.RepresentsFn y' y) (hz : S.RepresentsFn z' z) :
    Tendsto (fun i => RMA.radius (S.triA (x' i) (y' i) (z' i)) / S.lam i) (R.U : Filter ℕ)
      (𝓝 (ultralimit R.U fun i => RMA.radius (S.triA (x' i) (y' i) (z' i)) / S.lam i)) := by
  have sum := ((RepresentsFn.tendstoGtLam hx).1.add (RepresentsFn.tendstoGtLam hy).1).add (RepresentsFn.tendstoGtLam hz).1
  refine tendstoTendstoGt R.U (C := RMA.radius x + RMA.radius y + RMA.radius z + 1)
    ((sum.eventually_le_const (lt_add_one _)).mono fun i hi => ?_)
  rw [abs_of_nonneg (div_nonneg (RMA.valNN _) (Nat.cast_nonneg _))]
  exact (triLeDist hx hy hz hx hy hz i).2.trans hi
variable {S} in
/-- 由tendstoGtTri_2推出商的上界。 -/
private theorem triLeDist_3 {x y z u v w : S.filterAux_6} {x' y' z' u' v' w'} (hx : S.RepresentsFn x' x) (hy : S.RepresentsFn y' y)
    (hz : S.RepresentsFn z' z) (hu : S.RepresentsFn u' u) (hvAux : S.RepresentsFn v' v) (hw : S.RepresentsFn w' w) :
    (ultralimit R.U fun i => RMA.radius (S.triA (x' i) (y' i) (z' i)) / S.lam i) -
      (ultralimit R.U fun i => RMA.radius (S.triA (u' i) (v' i) (w' i)) / S.lam i) ≤ dist x u + dist y v + dist z w :=
  le_of_tendsto_of_tendsto' ((tendstoGtTri_2 hx hy hz).sub (tendstoGtTri_2 hu hvAux hw))
    (((RepresentsFn.tendstoGtDist hx hu).add (RepresentsFn.tendstoGtDist hy hvAux)).add (RepresentsFn.tendstoGtDist hz hw))
    fun i => (triLeDist hx hy hz hu hvAux hw i).1
/-- 改写后证明Tendsto。 -/
theorem tendstoGtTri {x y z : S.X} {x' y' z'} (hx : S.RepresentsFn x' x.1) (hy : S.RepresentsFn y' y.1) (hz : S.RepresentsFn z' z.1) :
    Tendsto (fun i => RMA.radius (S.triA (x' i) (y' i) (z' i)) / S.lam i) (R.U : Filter ℕ) (𝓝 (S.SSCore x y z)) := by
  have le := triLeDist_3 hx hy hz (S.inlCondRep x) (S.inlCondRep y) (S.inlCondRep z)
  have ge := triLeDist_3 (S.inlCondRep x) (S.inlCondRep y) (S.inlCondRep z) hx hy hz
  simp only [dist_self, add_zero, sub_nonpos] at le ge
  rw [SSCore, le_antisymm ge le]
  exact tendstoGtTri_2 hx hy hz
/-- 由triLeDist_3推出差的上界。 -/
theorem subLeDist_26 (x y z x' y' z' : S.X) : S.SSCore x y z - S.SSCore x' y' z' ≤ dist x x' + dist y y' + dist z z' :=
  triLeDist_3 (S.inlCondRep x) (S.inlCondRep y) (S.inlCondRep z) (S.inlCondRep x') (S.inlCondRep y') (S.inlCondRep z')
end IndepH
end APF.Ultralimits
end
end

/- P.M92612 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 由comp推出Tendsto。 -/
theorem tendstoGtLam_27 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.tendstoGtLam_2.mono_left R.hU)
/-- 由filter_mono推出幂至少为一。 -/
theorem oneLeLam_3 : ∀ᶠ i in (R.U : Filter ℕ),
    1 ≤ (S.lam i : ℝ) ∧ 1 ≤ R.J i ∧ (S.lam i : ℝ) ≤ R.J i ^ (1 / 20 : ℝ) :=
  (S.tendstoGtLam_27.eventually_ge_atTop 1).and
    ((UFTopUnif.tendstoFilter.eventually_ge_atTop 1).and (S.lamLeExp.filter_mono R.hU))
/-- 沿滤子验证幂为正。 -/
theorem lamPos : ∀ᶠ i in (R.U : Filter ℕ), 0 < (S.lam i : ℝ) ^ 2 * R.J i := by
  filter_upwards [S.oneLeLam_3] with i ⟨hl, hJA, _⟩
  positivity
/-- 整理多项式得幂的上界。 -/
theorem powBoundAux_359 (R : UFTopUnif) (K : ℝ) {s t ε : ℝ} (h : s < t) (hε : 0 < ε) :
    ∀ᶠ i in (R.U : Filter ℕ), K * R.J i ^ s ≤ ε * R.J i ^ t := by
  have lim : Tendsto (fun i => K * R.J i ^ (-(t - s))) (R.U : Filter ℕ) (𝓝 (K * 0)) :=
    ((tendsto_rpow_neg_atTop (sub_pos.2 h)).comp UFTopUnif.tendstoFilter).const_mul K
  rw [mul_zero] at lim
  filter_upwards [lim.eventually_le_const hε, UFTopUnif.tendstoFilter.eventually_gt_atTop 0] with i hi hJA
  have e : R.J i ^ s = R.J i ^ (-(t - s)) * R.J i ^ t := by rw [← Real.rpow_add hJA]; congr 1; ring
  rw [e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hi (Real.rpow_nonneg hJA.le t)
/-- 沿滤子验证幂的上界。 -/
theorem powLeLam_11 (K : ℝ) {s ε : ℝ} (h : s < 1) (hε : 0 < ε) :
    ∀ᶠ i in (R.U : Filter ℕ), K * R.J i ^ s ≤ ε * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  filter_upwards [powBoundAux_359 R K h hε, S.oneLeLam_3] with i hi ⟨hl, hJA, _⟩
  rw [Real.rpow_one] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hl)) hε.le)
/-- 由线性关系推出对数的上界。 -/
theorem logBound_146 {C B a ε : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (ha : 0 ≤ a) (hε : 0 < ε) :
    ∀ᶠ i in (R.U : Filter ℕ), ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ R.J i ^ (1 / 2 : ℝ) →
      C * ρ * Real.log (2 + ρ * B * (a * (S.lam i * R.J i))) ≤ ε * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  filter_upwards [S.powLeLam_11 (C * (8 * (2 + B * a) ^ (1 / 8 : ℝ))) (s := 3 / 4) (by norm_num) hε, S.oneLeLam_3]
    with i hi ⟨hl, hJA, hLamEqDivEqMulInv⟩ ρ h0 hρ
  have J0A : 0 < R.J i := by positivity
  have exists_ne_zero_ne_one : ρ * (S.lam i * R.J i) ≤ R.J i ^ (2 : ℝ) := calc
    _ ≤ R.J i ^ (1 / 2 : ℝ) * (R.J i ^ (1 / 2 : ℝ) * R.J i ^ (1 : ℝ)) := by
      rw [Real.rpow_one]
      gcongr
      exact hLamEqDivEqMulInv.trans (Real.rpow_le_rpow_of_exponent_le hJA (by norm_num))
    _ = _ := by rw [← Real.rpow_add J0A, ← Real.rpow_add J0A]; norm_num
  have arg : 2 + ρ * B * (a * (S.lam i * R.J i)) ≤ (2 + B * a) * R.J i ^ (2 : ℝ) := by
    have := mul_le_mul_of_nonneg_left exists_ne_zero_ne_one (mul_nonneg hB ha)
    have := Real.one_le_rpow hJA zero_le_two
    linarith
  have log : Real.log (2 + ρ * B * (a * (S.lam i * R.J i))) ≤
      8 * (2 + B * a) ^ (1 / 8 : ℝ) * R.J i ^ (1 / 4 : ℝ) := by
    refine (Real.log_le_log (by positivity) arg).trans ((Real.log_le_rpow_div (by positivity)
      (by norm_num : (0 : ℝ) < 1 / 8)).trans_eq ?_)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul J0A.le]
    norm_num
    ring
  refine le_trans ?_ hi
  calc _ ≤ C * R.J i ^ (1 / 2 : ℝ) * (8 * (2 + B * a) ^ (1 / 8 : ℝ) * R.J i ^ (1 / 4 : ℝ)) :=
        mul_le_mul (by gcongr) log (Real.log_nonneg (by
          have : 0 ≤ ρ * B * (a * (S.lam i * R.J i)) := by positivity
          linarith)) (by positivity)
    _ = _ := by
      rw [show (3 / 4 : ℝ) = 1 / 2 + 1 / 4 by norm_num, Real.rpow_add J0A]
      ring
/-- 借助单调性证明对数的上界。 -/
theorem rLeLam_2 {C e ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ i in (R.U : Filter ℕ), ∀ r : ℝ, 0 ≤ r → r ≤ e * S.lam i →
      C * r ^ 3 * Real.log (2 * r) ≤ ε * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  filter_upwards [S.powLeLam_11 (C * (2 * e ^ 4)) (s := 1 / 5) (by norm_num) hε, S.oneLeLam_3]
    with i hi ⟨hl, hJA, hLamEqDivEqMulInv⟩ r h0 hr
  have pow : (S.lam i : ℝ) ^ 4 ≤ R.J i ^ (1 / 5 : ℝ) := by
    refine (pow_le_pow_left₀ (by positivity) hLamEqDivEqMulInv 4).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  refine le_trans ?_ hi
  calc _ ≤ C * r ^ 3 * (2 * r) := mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity)
    _ = C * (2 * r ^ 4) := by ring
    _ ≤ C * (2 * (e * S.lam i) ^ 4) := by gcongr
    _ = C * (2 * e ^ 4) * (S.lam i : ℝ) ^ 4 := by ring
    _ ≤ _ := by gcongr
/-- 由线性关系推出Tendsto。 -/
theorem tendstoGtMax_2 (a : ℝ≥0) :
    Tendsto (fun i => ((max 1 ⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 a) := by
  have up : Tendsto (fun i => (a : ℝ) + (S.lam i : ℝ)⁻¹) (R.U : Filter ℕ) (𝓝 (a + 0)) :=
    S.tendstoGtLam_27.inv_tendsto_atTop.const_add _
  rw [add_zero] at up
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_ <;>
    filter_upwards [S.oneLeLam_3] with i ⟨hl, _, _⟩
  · rw [le_div_iff₀ (by positivity), Nat.cast_max]
    exact (Nat.le_ceil _).trans (le_max_right _ _)
  · have h0 : (0 : ℝ) ≤ a * S.lam i := by positivity
    rw [div_le_iff₀ (by positivity), add_mul, inv_mul_cancel₀ (by positivity), Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (Nat.ceil_lt_add_one h0).le
/-- 沿滤子验证乘积的上界。 -/
theorem lamBound_33 {f : ℕ → ℝ} {c c' : ℝ} (h : Tendsto (fun i => f i / S.lam i) (R.U : Filter ℕ) (𝓝 c))
    (hc : c < c') : ∀ᶠ i in (R.U : Filter ℕ), f i ≤ c' * S.lam i := by
  filter_upwards [h.eventually_le_const hc, S.oneLeLam_3] with i hi ⟨hl, _, _⟩
  rwa [div_le_iff₀ (by positivity)] at hi
end IndepH
end APF.Ultralimits
namespace APF.Ultralimits.UFTopUnif
export APF.Ultralimits.IndepH (powBoundAux_359)
end APF.Ultralimits.UFTopUnif
end
end

/- P.M39996 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R) {u : ℕ → ℕ}
/-- 由mem_subtype推出属于valEqZero7。 -/
theorem primeFactorsIff {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ valEqZero7 m ↔ (ℓ : ℕ) ∈ m.primeFactors := Finset.mem_subtype
/-- 由hp推出对数为正。 -/
theorem logPos5 {m : ℕ} {ℓ : Nat.Primes} (h : ℓ ∈ valEqZero7 m) : 0 < Real.log ℓ / m.factorization ℓ := by
  obtain ⟨hp, hd, h0⟩ := Nat.mem_primeFactors.1 (primeFactorsIff.1 h)
  exact div_pos (Real.log_pos (by exact_mod_cast hp.one_lt)) (by exact_mod_cast hp.factorization_pos_of_dvd h0 hd)
/-- 改写后证明属于valEqZero7。 -/
theorem factorizationEqLog_2 (m : ℕ) : ∑ ℓ ∈ valEqZero7 m, (m.factorization ℓ : ℝ) * Real.log ℓ = Real.log m := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  exact Finset.sum_subtype_of_mem (fun p : ℕ => (m.factorization p : ℝ) * Real.log p)
    fun p hp => Nat.prime_of_mem_primeFactors hp
/-- 由div_nonneg推出S.logFactorization非负。 -/
theorem valueNonneg_224 (n n' : S.MvPolyAevalCond) (i : ℕ) : 0 ≤ S.logFactorization u n n' i :=
  div_nonneg (Finset.sum_nonneg fun _ h => mul_nonneg (logPos5 h).le (sq_nonneg _))
    (mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))
/-- 由线性关系推出S.logFactorization的上界。 -/
theorem nBound_24 (n n' n'' : S.MvPolyAevalCond) (i : ℕ) : S.logFactorization u n n'' i ≤ 2 * S.logFactorization u n n' i + 2 * S.logFactorization u n' n'' i := by
  simp only [logFactorization, ← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ℓ h => ?_)
    (mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))
  have triA := pow_le_pow_left₀ dist_nonneg (dist_triangle (n i ℓ) (n' i ℓ) (n'' i ℓ)) 2
  have sq := triA.trans (add_sq_le (a := dist (n i ℓ) (n' i ℓ)) (b := dist (n' i ℓ) (n'' i ℓ)))
  linarith [mul_le_mul_of_nonneg_left sq (logPos5 h).le]
/-- 清分母后证明对数的上界。 -/
theorem distLeLog_15 (n n' : S.MvPolyAevalCond) {i : ℕ} (hu : 2 ≤ u i) (hl : 0 < (S.lam i : ℝ)) :
    (∑ ℓ ∈ valEqZero7 (u i), dist (n i ℓ) (n' i ℓ) * Real.log ℓ) ^ 2 ≤
      (Real.log (u i) * S.lam i) ^ 2 * S.logFactorization u n n' i := by
  have log : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast hu)
  refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (valEqZero7 (u i))
    (f := fun ℓ => ((u i).factorization ℓ : ℝ) * Real.log ℓ)
    (g := fun ℓ => Real.log ℓ / (u i).factorization ℓ * dist (n i ℓ) (n' i ℓ) ^ 2)
    (fun ℓ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
    (fun ℓ h => mul_nonneg (logPos5 h).le (sq_nonneg _)) fun ℓ h => le_of_eq ?_).trans_eq ?_
  · have : ((u i).factorization ℓ : ℝ) ≠ 0 := fun e => by simpa [e] using logPos5 h
    field_simp
  · rw [factorizationEqLog_2, logFactorization]
    field_simp
/-- 用反证法证明所需的ν存在。 -/
theorem suppEqSum {A : AGG} {m : ℕ} (hm : 0 < m) (v : Fin m → ℕ)
    (n : Fin m → ∀ ℓ, A.X ℓ) (hn : ∀ k ℓ, (A.pl ℓ).intE (n k ℓ) = 0) :
    ∃ (ν : AGG.CharZeroInj A) (c : Nat.Primes → Fin m), (∀ ℓ ∈ ν.supp, ℓ ∈ valEqZero7 (v (c ℓ))) ∧
      (∀ ℓ, ν.n ℓ = n (c ℓ) ℓ) ∧ ((Pairwise fun k k' => Nat.Coprime (v k) (v k')) → ∀ f : ∀ ℓ, A.X ℓ → ℝ,
        ∑ ℓ ∈ ν.supp, f ℓ (ν.n ℓ) = ∑ k, ∑ ℓ ∈ valEqZero7 (v k), f ℓ (n k ℓ)) := by
  classical
  have block : ∀ ℓ : Nat.Primes, ∃ k, ∀ k', ℓ ∈ valEqZero7 (v k') → ℓ ∈ valEqZero7 (v k) := fun ℓ => by
    by_cases h : ∃ k, ℓ ∈ valEqZero7 (v k)
    exacts [h.imp fun _ hk _ _ => hk, ⟨⟨0, hm⟩, fun k hk => absurd ⟨k, hk⟩ h⟩]
  choose c hc using block
  refine ⟨⟨Finset.univ.biUnion fun k => valEqZero7 (v k), fun ℓ => n (c ℓ) ℓ, fun ℓ => hn _ ℓ⟩, c, fun ℓ hℓ => ?_,
    fun _ => rfl, fun isRelBind f => ?_⟩
  · obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hℓ
    exact hc ℓ k hk
  · have disjointSpan : Pairwise fun k k' => Disjoint (valEqZero7 (v k)) (valEqZero7 (v k')) := fun k k' h =>
      Finset.disjoint_left.2 fun ℓ h₁ h₂ =>
        Finset.disjoint_left.1 (isRelBind h).disjoint_primeFactors (primeFactorsIff.1 h₁) (primeFactorsIff.1 h₂)
    rw [Finset.sum_biUnion fun k _ k' _ h => disjointSpan h]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ℓ hℓ => ?_
    have e : c ℓ = k := by_contra fun h => Finset.disjoint_left.1 (disjointSpan h) (hc ℓ k hℓ) hℓ
    rw [← e]
variable (hu : (valSr.fin u).SrLam R)
include hu
/-- 由1推出Tendsto。 -/
theorem tendstoGtLog :
    Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 ((valSr.fin u).depth R)) :=
  hu.2.1.filterGtLog.1
/-- 化简后证明IntegralEqFilterCond等条件同时成立。 -/
theorem finEq_5 : S.IntegralEqFilterCond u (fun _ _ => L2Pt.o) ∧ (S.surjIffVal (.fin u)).ν 0 = S.mvPEqEval u fun _ _ => L2Pt.o := by
  simpa only [RMA.valEqZero10, GeoPlace.intEq] using (S.finAux_3 hu).inlCond_2 0 _ repEqZero_2
/-- 由线性关系推出所需的n存在。 -/
theorem existsLinkFin (Γ : ℕ → Subgroup sgEquiv) (p : (S.surjIffVal (.fin u)).B)
    (hp : ∀ h : ProjVarsAux, (∀ i, h i ∈ Γ i) → h • p = p) :
    ∃ n, S.IntegralEqFilterCond u n ∧ S.mvPEqEval u n = p ∧ ∀ i, ∀ ℓ ∈ valEqZero7 (u i), ∀ h ∈ Γ i, h • n i ℓ = n i ℓ := by
  have link := S.finAux_3 hu
  obtain ⟨n, valLePow, rfl⟩ := link.surj p
  have : ∀ i ℓ, IsIsometricSMul (Γ i) (S.A.X ℓ) := fun i ℓ => ⟨fun g => isometry_smul (S.A.X ℓ) g.1⟩
  have one := fun i => CAT0.distBound_87 (G := Γ i) (X := S.A.X) (valEqZero7 (u i)) (fun _ => logPos5)
    (fun ℓ => (S.A.pl ℓ).integralEqEq_5) (fun _ => L2Pt.o) (fun g ℓ => (S.A.intE3 ℓ g.1 L2Pt.o).2) (n i)
    fun g ℓ => ⟨S.A.B_pl_eq_univ ℓ ▸ Set.mem_univ _, (S.A.intE3 ℓ g.1 _).1.trans (valLePow.1 i ℓ)⟩
  choose n' h mem fix opTgt using one
  obtain ⟨existsCharZeroDet, submGt_4⟩ := link.existsSmulInvSmulCastNeZero (fun i => h i) n valLePow
  have exMatFull := link.distEqPow _ _ existsCharZeroDet valLePow
  rw [← submGt_4, hp _ fun i => (h i).2, dist_self, zero_pow two_ne_zero] at exMatFull
  have close : Tendsto (S.logFactorization u n' n) (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero (S.valueNonneg_224 _ _) (fun i => ?_) (by simpa using exMatFull.const_mul 2)
    rw [logFactorization, logFactorization, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (opTgt i) (mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))
  have sumGtNorm : S.IntegralEqFilterCond u n' := by
    obtain ⟨C, hC⟩ := valLePow.2
    refine ⟨fun i ℓ => (mem i ℓ).2, 2 * 1 + 2 * C, ?_⟩
    filter_upwards [hC, close.eventually_le_const one_pos] with i h₁ h₂
    linarith [S.nBound_24 (u := u) n' n (fun _ _ => L2Pt.o) i]
  refine ⟨n', sumGtNorm, ?_, fun i ℓ hℓ g hg => fix i ⟨g, hg⟩ ℓ hℓ⟩
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (tendsto_nhds_unique (link.distEqPow _ _ sumGtNorm valLePow) close))
/-- 清分母后证明Tendsto。 -/
theorem tendstoGtLog_11 {x : S.X} {y} {n : S.MvPolyAevalCond} (hy : S.RepresentsFn y x.1) (hn : S.IntegralEqFilterCond u n) :
    Tendsto (fun i => (∑ ℓ ∈ valEqZero7 (u i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((valSr.fin u).depth R * (S.surjIffVal (.fin u)).limTop x (S.mvPEqEval u n))) := by
  refine ((tendstoGtLog hu).mul ((S.finAux_3 hu).hTendstoGt x y n hy hn)).congr' ?_
  filter_upwards [hu.1] with i hi
  have log : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast hi)
  field_simp
/-- 清分母后证明属于valEqZero7。 -/
theorem distLeLam2 {n : S.MvPolyAevalCond} (hn : S.IntegralEqFilterCond u n) {a : ℝ}
    (ha : (valSr.fin u).depth R * dist (S.mvPEqEval u n) ((S.surjIffVal (.fin u)).ν 0) < a) : ∀ᶠ i in (R.U : Filter ℕ),
    ∑ ℓ ∈ valEqZero7 (u i), dist (n i ℓ) L2Pt.o * Real.log ℓ ≤ a * (S.lam i * R.J i) := by
  have h0 : 0 ≤ (valSr.fin u).depth R * dist (S.mvPEqEval u n) ((S.surjIffVal (.fin u)).ν 0) :=
    mul_nonneg hu.2.1.filterGtLog.2 dist_nonneg
  have lim := ((tendstoGtLog hu).pow 2).mul ((S.finAux_3 hu).distEqPow _ _ hn (S.finEq_5 hu).1)
  rw [← (S.finEq_5 hu).2, ← mul_pow] at lim
  filter_upwards [lim.eventually_le_const (pow_lt_pow_left₀ ha h0 two_ne_zero), hu.1, S.oneLeLam_3]
    with i hi h2 ⟨hl, hJA, _⟩
  have a0 : 0 ≤ a := h0.trans ha.le
  refine (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun ℓ _ => mul_nonneg dist_nonneg (Real.log_natCast_nonneg _))
    (by positivity) two_ne_zero).1 ((S.distLeLog_15 (u := u) n (fun _ _ => L2Pt.o) h2 (by positivity)).trans ?_)
  refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_right hi (sq_nonneg (S.lam i * R.J i))).trans_eq (by ring))
  field_simp
end IndepH
end APF.Ultralimits
namespace APF.Ultralimits
export APF.Ultralimits.IndepH (suppEqSum)
end APF.Ultralimits
end
end

/- P.M62512 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 由mul_nonneg推出τ.𝔞非负。 -/
private theorem valueNonneg_235 (τ : S.valLePow3.CharZeroInj) (hm : 0 < τ.m) : 0 ≤ τ.𝔞 :=
  (mul_nonneg (τ.ok ⟨0, hm⟩).2.1.filterGtLog.2 dist_nonneg).trans (τ.hValBd ⟨0, hm⟩)
/-- 化简后证明τ.bound非负。 -/
private theorem boundNonneg (τ : S.valLePow3.CharZeroInj) : 0 ≤ τ.bound := by
  rcases τ.m.eq_zero_or_pos with hm | hm
  · simp [LocalGeometry.CharZeroInj.bound, hm]
  · exact mul_nonneg (by positivity) (S.valueNonneg_235 τ hm)
/-- 化简后证明所需的g存在。 -/
private theorem pairwiseEqValuationBound (τ : S.valLePow3.CharZeroInj) :
    ∃ (g : ProjVarsAux) (I : Fin τ.m → ℕ → Finset MAI) (n : Fin τ.m → S.MvPolyAevalCond),
      (∀ i, Pairwise fun k k' => Disjoint (I k i) (I k' i)) ∧ ∀ k, S.IntegralEqFilterCond (τ.u k) (n k) ∧
        S.mvPEqEval (τ.u k) (n k) = τ.pt k ∧ ∀ i, ∀ ℓ ∈ valEqZero7 (τ.u k i), ∀ h ∈ adjLeSm (coordPart (I k i)),
          (g i * h * (g i)⁻¹) • n k i ℓ = n k i ℓ := by
  obtain ⟨H, ⟨g, I, hI, hH⟩, fix⟩ := τ.fixed
  have one := fun k => S.existsLinkFin (τ.ok k)
    (fun i => (adjLeSm (coordPart (I k i))).comap (MulAut.conj (g i)).symm.toMonoidHom) (τ.pt k) fun h hh =>
      fix k h (hH k ▸ fun i ω m hm => congrFun (hh i ω) ⟨m, hm⟩)
  choose n valLePow e fixed using one
  refine ⟨g, I, n, hI, fun k => ⟨valLePow k, e k, fun i ℓ hℓ h hh => fixed k i ℓ hℓ _ ?_⟩⟩
  simpa [Subgroup.mem_comap, mul_assoc] using hh
/-- 由线性关系推出所需的ν存在。 -/
theorem filterLeBound (τ : S.valLePow3.CharZeroInj) : ∃ ν : ℕ → AGG.CharZeroInj S.A,
    (∀ i, ∀ ℓ ∈ (ν i).supp, ∃ k, (ℓ : ℕ) ∣ τ.u k i) ∧
    (∀ (x : S.X) y, S.RepresentsFn y x.1 → Tendsto (fun i => S.d.suppLog (ν i) (y i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.ht y - τ.mvP4 x))) ∧
    ∀ (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ) (c ε : ℝ), 0 < ε → (∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (y i) ∧
      BinFm.IntStep (y i) (ρ i) ∧ (ρ i : ℝ) ≤ R.J i ^ (1 / 2 : ℝ) ∧ RMA.radius (y i).negShift ≤ c * S.lam i) →
      ∀ᶠ i in (R.U : Filter ℕ), -S.d.suppLog (ν i) (y i) ≤ (τ.bound * c + ε) * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  rcases τ.m.eq_zero_or_pos with hm | hm
  ·
    have : IsEmpty (Fin τ.m) := hm ▸ inferInstanceAs (IsEmpty (Fin 0))
    refine ⟨fun _ => .triv S.A, fun i ℓ h => absurd h (Finset.notMem_empty ℓ), fun x y hy => ?_,
      fun y ρ c ε hε hy => ?_⟩
    · simpa [ArakDeg.trivE, LocalGeometry.CharZeroInj.mvP4] using (IntLog.tendstoBound_3 hy.1).1
    · filter_upwards [hy, S.lamPos] with i hi pos
      simp only [ArakDeg.trivE, LocalGeometry.CharZeroInj.bound, hm]
      have := S.d.valNonneg4 hi.1
      have := mul_pos hε pos
      norm_num
      linarith
  obtain ⟨g, I, n, hI, hn⟩ := S.pairwiseEqValuationBound τ
  choose ν detCol mem pts sum using fun i =>
    suppEqSum hm (fun k => τ.u k i) (fun k => n k i) fun k => (hn k).1.1 i
  refine ⟨ν, fun i ℓ h => ⟨_, Nat.dvd_of_mem_primeFactors (primeFactorsIff.1 (mem i ℓ h))⟩, fun x y hy => ?_,
    fun y ρ c ε hε hy => ?_⟩
  · have isRelBind : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun k k' => Nat.Coprime (τ.u k i) (τ.u k' i) := by
      simp only [Pairwise, eventually_all]
      exact fun k k' h => τ.pairwise_disjoint_blocks h
    have lim := (IntLog.tendstoBound_3 hy.1).1.sub
      (tendsto_finsetSum Finset.univ fun k _ => S.tendstoGtLog_11 (τ.ok k) hy (hn k).1)
    simp only [fun k => (hn k).2.1] at lim
    refine lim.congr' ?_
    filter_upwards [isRelBind] with i hi
    rw [ArakDeg.suppLog, sum i hi fun ℓ p => Real.log ℓ * (S.A.pl ℓ).b (y i) p, sub_div, Finset.sum_div]
  ·
    obtain ⟨a, close, ha⟩ : ∃ a, 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * a * c < τ.bound * c + ε / 2 ∧ τ.𝔞 < a := by
      have cont : ContinuousAt (fun a => 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * a * c) τ.𝔞 := by fun_prop
      exact (((cont.eventually_lt_const (lt_add_of_pos_right _ (half_pos hε))).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi τ.𝔞))).exists
    have a0 : 0 ≤ a := (S.valueNonneg_235 τ hm).trans ha.le
    have size := eventually_all.2 fun k => S.distLeLam2 (τ.ok k) (hn k).1 (a := a)
      ((hn k).2.1 ▸ (τ.hValBd k).trans_lt ha)
    filter_upwards [hy, size, S.oneLeLam_3, S.logBound_146 (C := S.c₀ * (τ.m : ℝ) ^ (3 / 2 : ℝ)) (B := τ.m)
      (mul_nonneg S.hA.nonneg (by positivity)) (Nat.cast_nonneg _) a0 (half_pos hε)]
      with i ⟨fin, int, hρ, hc⟩ size ⟨hl, hJA, _⟩ err
    have ssAux := S.hA.clsA5 τ.m (fun k => I k i) (g i) (ν i) (detCol i) (a * (S.lam i * R.J i)) (hI i)
      (fun ℓ hℓ h hh => pts i ℓ ▸ (hn _).2.2 i ℓ (mem i ℓ hℓ) h hh) (fun k => le_trans ?_ (size k)) _ _ fin int
    · have main := mul_le_mul_of_nonneg_left hc
        (show 0 ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * (a * (S.lam i * R.J i)) by positivity)
      have := mul_le_mul_of_nonneg_right close.le (show 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i by positivity)
      linarith [err _ (Nat.cast_nonneg _) hρ]
    · rw [Finset.sum_congr rfl fun ℓ hℓ => by rw [pts i ℓ, (Finset.mem_filter.1 hℓ).2]]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun ℓ hℓ => ?_) fun ℓ _ _ =>
        mul_nonneg dist_nonneg (Real.log_natCast_nonneg _)
      exact (Finset.mem_filter.1 hℓ).2 ▸ mem i ℓ (Finset.mem_filter.1 hℓ).1
/-- 由线性关系推出和式的上界。 -/
theorem ssAux (τ : S.valLePow3.CharZeroInj) (x : S.X) : -S.D x + τ.mvP4 x ≤ τ.bound * radius x := by
  obtain ⟨ν, -, lim, bound⟩ := S.filterLeBound τ
  obtain ⟨y, hy, least⟩ := S.inlCondEq x
  obtain ⟨ρ, int, hρ⟩ := hy.1.range
  obtain ⟨K, hK⟩ := hρ.bound
  have range : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ R.J i ^ (1 / 2 : ℝ) := by
    filter_upwards [hK, R.powBoundAux_359 K (s := 1 / 10) (t := 1 / 2) (by norm_num) one_pos, S.oneLeLam_3] with i h₁ h₂ h
    rw [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans h.2.1) _)] at h₁
    linarith
  have le : ∀ ε > 0, -(S.ht y - τ.mvP4 x) ≤ τ.bound * (radius x + ε) + ε := fun ε hε => by
    have norm := S.lamBound_33 hy.tendstoGtLam.2.1 (lt_add_of_pos_right _ hε)
    refine le_of_tendsto (lim x y hy).neg ?_
    filter_upwards [bound y ρ (radius x + ε) ε hε ((range.and norm).mono fun i h => ⟨hy.1.fin i, int i, h⟩),
      S.lamPos] with i hi pos
    rwa [← neg_div, div_le_iff₀ pos]
  have cont : ContinuousAt (fun ε => τ.bound * (radius x + ε) + ε) 0 := by fun_prop
  have := ge_of_tendsto (cont.tendsto.mono_left nhdsWithin_le_nhds) 
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) le)
  rw [least] at this
  linarith
/-- 化简后证明R.FilterExp2。 -/
private theorem monoLeTrans {a c : ℕ → ℕ} (hc : R.FilterExp2 (coeffEqSupp c)) (h : ∀ i, a i ≤ c i) : R.FilterExp2 (coeffEqSupp a) := by
  obtain ⟨C, hC⟩ := hc
  refine ⟨C, hC.mono fun i hi => le_trans ?_ hi⟩
  simpa using h i
/-- 清分母后证明和式的上界。 -/
theorem mvPolyLeValRing {a b c : ℕ → ℕ} (h : ∀ i, 0 < a i ∧ a i ≤ b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i))
    (hc : R.FilterExp2 (coeffEqSupp c)) : ∀ (τ : S.valLePow3.CharZeroInj) (A₀ A₁ : ℝ≥0) (z₀ z₁ existsEqNegOfNatSmul y : S.X),
    (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (a i * b i * c i * (a i + c i))) →
    z₀ ∈ S.isBddGtFm A₀ → z₁ ∈ S.isBddGtFm A₀ → existsEqNegOfNatSmul ∈ S.isBddGtFm A₀ → y ∈ S.isBddGtFm A₁ →
    -S.D y + τ.mvP4 y + S.tendstoGtMvPoly a y z₀ + S.tendstoGtMvPoly b y z₁ + S.tendstoGtMvPoly c y existsEqNegOfNatSmul + S.infLog a c y z₀ ≤
      (valSr.fin c).depth R * (radius y * (S.SSCore z₀ z₁ existsEqNegOfNatSmul + radius y) + 9 * A₁ ^ 2) +
      ((S.D z₀ - τ.mvP4 z₀) + (S.D z₁ - τ.mvP4 z₁) + (S.D existsEqNegOfNatSmul - τ.mvP4 existsEqNegOfNatSmul)) + 2 * (3 * A₀ + A₁) * τ.bound := by
  intro τ A₀ A₁ z₀ z₁ existsEqNegOfNatSmul y isRelBind b₀ b₁ bi hEdivLtOfLtMulEq
  have hac : ∀ i, 0 < a i ∧ a i ≤ c i := fun i => ⟨(h i).1, (h i).2.2.1 ▸ Nat.le_add_right _ _⟩
  have hbc : ∀ i, b i ≤ c i := fun i => (h i).2.2.1 ▸ Nat.le_add_left _ _
  obtain ⟨ν, supp, lim, bound⟩ := S.filterLeBound τ
  obtain ⟨x₀, r₀, e₀, i₀⟩ := S.inlCondEqSupportMonomial b₀
  obtain ⟨x₁, r₁, e₁, i₁⟩ := S.inlCondEqSupportMonomial b₁
  obtain ⟨xiA, relIndexNeZero, condInr, ii⟩ := S.inlCondEqSupportMonomial bi
  obtain ⟨w, rw, vAddRingChar, submAux_59⟩ := S.inlCondEqSupportMonomial hEdivLtOfLtMulEq
  set ρ₀ : ℕ → ℕ := fun i => max 1 ⌈(A₀ : ℝ) * S.lam i⌉₊
  set ρ₁ : ℕ → ℕ := fun i => max 1 ⌈(A₁ : ℝ) * S.lam i⌉₊
  have l₀ : Tendsto (fun i => (ρ₀ i : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 A₀) := S.tendstoGtMax_2 A₀
  have l₁ : Tendsto (fun i => (ρ₁ i : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 A₁) := S.tendstoGtMax_2 A₁
  have int : ∀ i v, BinFm.IntStep (![x₀ i, x₁ i, xiA i, w i] v) (![ρ₀ i, ρ₀ i, ρ₀ i, ρ₁ i] v) := fun i v => by
    fin_cases v
    exacts [(i₀ i).mono (le_max_right _ _), (i₁ i).mono (le_max_right _ _), (ii i).mono (le_max_right _ _),
      (submAux_59 i).mono (le_max_right _ _)]
  have fin : ∀ i v, S.A.IsFinGenerated (![x₀ i, x₁ i, xiA i, w i] v) := fun i v => by
    fin_cases v
    exacts [r₀.1.fin i, r₁.1.fin i, relIndexNeZero.1.fin i, rw.1.fin i]
  choose h' powLeAck isIntIff hFinIdx3 elimBd4 using fun i =>
    supportMonomialLeSupp S.hA.cls4 (h i) (le_max_left _ _) (le_max_left _ _) (fin i) (int i) (ν i)
  have off : ∀ᶠ i in (R.U : Filter ℕ), ∀ ℓ ∈ (ν i).supp, ¬ (ℓ : ℕ) ∣ a i * b i * c i * (a i + c i) := by
    filter_upwards [eventually_all.2 isRelBind] with i hi ℓ hℓ hd
    obtain ⟨k, hk⟩ := supp i ℓ hℓ
    exact ℓ.2.ne_one (Nat.eq_one_of_dvd_coprimes (hi k) hk hd)
  have real := S.tendstoGtLam_15 hac hc (ρ := ρ₁) (ρ' := ρ₀) (e := A₀ + A₁ + 1) rw r₀ (by
    filter_upwards [S.lamBound_33 l₁ (c' := A₀ + A₁ + 1) (by linarith [A₀.coe_nonneg]),
      S.lamBound_33 l₀ (c' := A₀ + A₁ + 1) (by linarith [A₁.coe_nonneg])] with i h₁ h₀
    exact ⟨int i 3, int i 0, h₁, h₀⟩)
  have left := ((((lim y w rw).neg.add (S.tendstoGtMvPoly_2 (monoLeTrans hc fun i => (hac i).2) rw r₀)).add
    (S.tendstoGtMvPoly_2 (monoLeTrans hc hbc) rw r₁)).add (S.tendstoGtMvPoly_2 hc rw relIndexNeZero)).add real
  have right := (hc.filterGtLog.1.mul ((rw.tendstoGtLam.2.1.mul ((S.tendstoGtTri r₀ r₁ relIndexNeZero).add rw.tendstoGtLam.1)).add
    ((l₁.pow 2).const_mul 9))).add (((lim z₀ x₀ r₀).add (lim z₁ x₁ r₁)).add (lim existsEqNegOfNatSmul xiA relIndexNeZero))
  rw [e₀, e₁, condInr] at right
  rw [vAddRingChar] at left
  have total : Tendsto (fun i => ((3 * ρ₀ i + ρ₁ i : ℕ) : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 (3 * A₀ + A₁)) :=
    ((l₀.const_mul 3).add l₁).congr fun i => by push_cast; ring
  have le := fun ε (hε : 0 < ε) => le_of_tendsto (b := τ.bound * (3 * A₀ + A₁ + ε) + ε + ε) (left.sub right) (by
    have range := S.lamBound_33 total (lt_add_of_pos_right _ hε)
    have ssAux := bound h' (fun i => 3 * ρ₀ i + ρ₁ i) (3 * A₀ + A₁ + ε) ε hε (by
      filter_upwards [range, S.oneLeLam_3,
        R.powBoundAux_359 (3 * A₀ + A₁ + ε) (s := 1 / 20) (t := 1 / 2) (by norm_num) one_pos] with i hi ⟨_, _, hl⟩ hJA
      have := mul_le_mul_of_nonneg_left hl (show 0 ≤ 3 * (A₀ : ℝ) + A₁ + ε by positivity)
      exact ⟨powLeAck i, isIntIff i, by linarith, (hFinIdx3 i).trans hi⟩)
    filter_upwards [ssAux, off, range, S.rLeLam_2 (e := 3 * A₀ + A₁ + ε) S.hA.nonneg hε, S.oneLeLam_3]
      with i ssAux off range err ⟨hl, hJA, _⟩
    have := elimBd4 i off
    have := err _ (Nat.cast_nonneg _) range
    rw [← mul_le_mul_iff_left₀ (show 0 < (S.lam i : ℝ) ^ 2 * R.J i by positivity)]
    simp only [triA]
    field_simp
    linarith)
  have cont : ContinuousAt (fun ε => τ.bound * (3 * A₀ + A₁ + ε) + ε + ε) 0 := by fun_prop
  have := ge_of_tendsto (cont.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) le)
  have := mul_nonneg (S.boundNonneg τ) (show 0 ≤ 3 * (A₀ : ℝ) + A₁ by positivity)
  change _ ≤ R.logLeRk2 (fun i => Real.log (c i)) * (RMA.radius y.1 * (_ + RMA.radius y.1) + _) + _ + _
  linarith
end IndepH
end APF.Ultralimits
end
end

/- P.M46114 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
/-- 由线性关系推出所需的q存在。 -/
theorem addBound_174 (x : ℝ) : ∃ q : ℕ, Odd q ∧ (0 < x → 3 ≤ q ∧ x ≤ q ∧ (q : ℝ) ≤ x + 3) := by
  refine ⟨2 * ⌈x / 2⌉₊ + 1, odd_two_mul_add_one _, fun hx => ?_⟩
  have h₀ : 1 ≤ ⌈x / 2⌉₊ := Nat.one_le_ceil_iff.2 (by linarith)
  have h₁ := Nat.le_ceil (x / 2)
  have h₂ := Nat.ceil_lt_add_one (by linarith : 0 ≤ x / 2)
  refine ⟨by omega, ?_, ?_⟩ <;> push_cast <;> linarith
/-- 由整数约束推出所需的l₁存在。 -/
theorem pairwiseGtDisjoint (q : ℕ) (I : Finset MAI) : ∃ l₁ l₂, l₁ ≠ l₂ ∧ Disjoint I (filterLab q l₁ l₂) := by
  refine ⟨I.sup Prod.snd + 1, I.sup Prod.snd + 2, by omega, Finset.disjoint_left.2 fun m hm h => ?_⟩
  have le : m.2 ≤ I.sup Prod.snd := Finset.le_sup (f := Prod.snd) hm
  rcases Finset.mem_insert.1 h with e | e
  · have : m.2 = I.sup Prod.snd + 1 := congrArg Prod.snd e
    omega
  · have : m.2 = I.sup Prod.snd + 2 := congrArg Prod.snd (Finset.mem_singleton.1 e)
    omega
namespace UFTopUnif
variable {R : UFTopUnif}
/-- 由线性关系推出对数的上界。 -/
theorem logBound_14 {q : ℕ → ℕ} (h : ∀ᶠ i in (R.U : Filter ℕ), (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3) :
    ∀ᶠ i in (R.U : Filter ℕ), Real.log (q i) ≤ (11 * R.n + 2) * Real.log (R.J i) := by
  filter_upwards [h, tendstoFilter.eventually_ge_atTop 4] with i h SubmIdealCondCond
  have LamAlgebraicNumbersCondition : 1 ≤ R.J i := by linarith
  have P : (2 * R.P₀ i : ℝ) ≤ R.J i ^ 11 := by
    have h₁ : (R.P₀ i : ℝ) < R.J i ^ 10 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith [powBoundAux_25 SubmIdealCondCond LamAlgebraicNumbersCondition (by norm_num : 10 < 11), one_le_pow₀ (n := 10) LamAlgebraicNumbersCondition]
  have le : (q i : ℝ) ≤ R.J i ^ (11 * R.n + 2) := by
    have h₁ : R.J i * (2 * R.P₀ i) ^ R.n ≤ R.J i ^ (11 * R.n + 1) := by
      rw [pow_succ', pow_mul]; gcongr
    linarith [powBoundAux_25 SubmIdealCondCond LamAlgebraicNumbersCondition (by norm_num : 11 * R.n + 1 < 11 * R.n + 2), one_le_pow₀ (n := 11 * R.n + 1) LamAlgebraicNumbersCondition]
  rcases Nat.eq_zero_or_pos (q i) with e | pos
  · rw [e, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (by positivity) (Real.log_nonneg LamAlgebraicNumbersCondition)
  · simpa using Real.log_le_log (by exact_mod_cast pos) le
/-- 沿滤子验证所需的I存在。 -/
theorem FilterPrimesPrimes.pairwiseGtDisjoint {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → smVarieties} {E} (h : R.FilterPrimesPrimes Z E) :
    ∃ I : ℕ → Finset MAI, ∀ᶠ p in R.filterPrimes, DependsOn (fun ω α => E p α ω) (I p.1 : Set MAI) := by
  obtain ⟨I, hI⟩ := (h.1.mono fun p hp => hp.1).choice
  refine ⟨fun i => ((R.subA i).subtype Nat.Prime : Finset Nat.Primes).biUnion fun P => I (i, P), ?_⟩
  filter_upwards [hI, tendsto_comap.eventually R.aMembershipEventuallyMem] with p hp hw
  refine hp.mono fun m hm => ?_
  exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨p.2, Finset.mem_subtype.2 hw, hm⟩)
variable {Z : Fin 2 → smVarieties} {z : Fin 2 → ℕ → ℝ}
/-- 由线性关系推出R.MesUnif。 -/
theorem LocMeasureCond_2.sizeLeMax (hZImpl : R.LocMeasureCond_2 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) : R.MesUnif (Z 0 + Z 1) (z 0) := by
  have below : R.BelowA (Z 1) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine IsBigO.trans (IsBigO.of_bound 1 ?_) (hZImpl.addGtLog 1).finEqRk
    filter_upwards [hz, tendstoFilter.eventually_ge_atTop 1] with i hz LamAlgebraicNumbersCondition
    have le : Real.exp (z 1 i) ≤ 1 * Real.exp (z 0 i) / R.J i := by
      rw [one_mul, ← Real.exp_log (by linarith : 0 < R.J i), ← Real.exp_sub]
      exact Real.exp_le_exp.2 (by linarith [Real.log_nonneg LamAlgebraicNumbersCondition])
    rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg, one_mul (prodMes.real _)]
    exact measureReal_mono (fun ω hω => le.trans_lt hω) (measure_ne_top prodMes _)
  exact (updateGt_3 hZImpl 0 (fun _ w => w 1) (fun _ _ _ h => h 1 (by simp)) ⟨1, below⟩).1.addGtLog 0
/-- 取fmA为![Z 0, Z 0 + Z 1, Z 1]。 -/
def fmA (Z : Fin 2 → smVarieties) : Fin 3 → smVarieties := ![Z 0, Z 0 + Z 1, Z 1]
/-- 由fin_cases推出所需的y存在。 -/
theorem LocMeasureCond_2.existsForms (hZImpl : R.LocMeasureCond_2 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) (v : Fin 3) :
    ∃ y, R.MesUnif (fmA Z v) y := by
  fin_cases v
  exacts [⟨_, hZImpl.addGtLog 0⟩, ⟨_, hZImpl.sizeLeMax hz⟩, ⟨_, hZImpl.addGtLog 1⟩]
/-- 用外延性验证R.FilterPrimesPrimes。 -/
theorem FilterPrimesPrimes.fmA {E} (h : R.FilterPrimesPrimes Z E) (v : Fin 3) :
    R.FilterPrimesPrimes (fun _ : Unit => fmA Z v) fun p _ => ![E p 0, E p 0 + E p 1, E p 1] v := by
  let e (α : Fin 2) : Unit ↪ Fin 2 := ⟨fun _ => α, fun _ _ _ => rfl⟩
  fin_cases v
  · exact h.comp (e 0)
  · have := (h.mvPDvdEval (α := 0) (γ := 1) (by decide) (β := fun _ => 1) (χ := fun _ => 1) (cGt 1)
      (.of_forall fun _ => one_ne_zero)).comp (e 0)
    have he : ∀ u, e 0 u = 0 := fun _ => rfl
    convert this using 2 <;> ext <;> simp [he, UFTopUnif.fmA]
  · exact h.comp (e 1)
end UFTopUnif
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R) {Z : Fin 2 → smVarieties} {z : Fin 2 → ℕ → ℝ}
/-- 逐点定义adjoinEqA。 -/
def adjoinEqA (Z : Fin 2 → smVarieties) (v : Fin 3) : S.X := S.K (fun _ : Unit => UFTopUnif.fmA Z v) fun p => top R.n 1 p.2
/-- 由resGt推出S.SuccH。 -/
theorem resGt_2 (hZImpl : R.LocMeasureCond_2 Z z) (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) {E}
    (hE : R.FilterPrimesPrimes Z E) (v : Fin 3) :
    S.SuccH (fun p => S.A.reduceFil p.2 (S.rep (S.adjoinEqA Z v) p.1)) fun p => isHomogeneousDvdCastRingHom (S.ζ p) (E p) v :=
  (resGt (S.inlCondRep _)).opTgt (S.overEqUnfoldGt (fun _ => hZImpl.existsForms hz v) (hE.fmA v) _)
end IndepH
end APF.Ultralimits
end
end

/- P.M84940 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
/-- 清分母后证明幂的上界。 -/
theorem dLePow_4 {D δ c l L : ℝ} (hl : 0 < l) (hδ : 0 ≤ δ) (hL : L ≤ c * l)
    (h : D ^ 2 ≤ 12 * δ * √(9 / 2 * (l ^ 2 * L)) + 9 * δ ^ 2) :
    D ≤ √(12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l := by
  have s : √(9 / 2 * (l ^ 2 * L)) ≤ √(9 / 2 * (c / l)) * l ^ 2 := by
    rw [← Real.sqrt_sq (sq_nonneg l), ← Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (sq_nonneg l)]
    refine Real.sqrt_le_sqrt ?_
    calc 9 / 2 * (l ^ 2 * L) ≤ 9 / 2 * (l ^ 2 * (c * l)) := by gcongr
      _ = _ := by field_simp
  calc D ≤ √((12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l ^ 2) := by
        refine Real.le_sqrt_of_sq_le (h.trans ?_)
        have : 9 * (δ / l) ^ 2 * l ^ 2 = 9 * δ ^ 2 := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left s hδ]
    _ = _ := by rw [Real.sqrt_mul' _ (sq_nonneg l), Real.sqrt_sq hl.le]
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R) (q l₁ l₂ : ℕ → ℕ)
/-- 要求对数非负。 -/
def distLeAdd (c : ℝ) : Prop := 0 ≤ c ∧
  ∀ᶠ i in (R.U : Filter ℕ), 3 ≤ q i ∧ Odd (q i) ∧ l₁ i ≠ l₂ i ∧ Real.log (q i) ≤ c * S.lam i
/-- 由finiteTypeEqSpec构造lamMatrixZMod。 -/
abbrev lamMatrixZMod (v : Fin 3) (i : ℕ) : S.A.M.F := finiteTypeEqSpec S.A (S.lam i) (q i) (l₁ i) (l₂ i) (R.matZMod i) v
variable {S q l₁ l₂} {c : ℝ}
/-- 借助单调性证明对数的上界。 -/
theorem distLeAdd.expE (h : S.distLeAdd q l₁ l₂ c) : ∀ᶠ i in (R.U : Filter ℕ),
    ((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i) ≤ c * R.sumEv i ^ 3 := by
  filter_upwards [h.2, S.logLeLam_2] with i ⟨_, _, _, hq⟩ ⟨_, hl⟩
  have := h.1
  rw [NNReal.coe_natCast]
  calc (S.lam i : ℝ) ^ 2 * Real.log (q i) ≤ S.lam i ^ 2 * (c * S.lam i) := by gcongr
    _ = c * S.lam i ^ 3 := by ring
    _ ≤ _ := by gcongr
/-- 由线性关系推出对数为正。 -/
theorem distLeAdd.delta (h : S.distLeAdd q l₁ l₂ c) : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.matZMod i ∧
    2 + 2 * (((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i)) / R.matZMod i ≤ 2 + 2 * c := by
  filter_upwards [h.expE, R.oneLeMatrixZMod] with i hc ⟨r₁, r₂, _⟩
  have := mul_le_mul_of_nonneg_left r₂ h.1
  refine ⟨r₁, add_le_add le_rfl ?_⟩
  rw [div_le_iff₀ (by exact_mod_cast r₁)]
  linarith
/-- 由整数约束推出S.SubmCond_8等条件同时成立。 -/
theorem distLeAdd.submCondFilter (h : S.distLeAdd q l₁ l₂ c) (v : Fin 3) : S.SubmCond_8 1 (S.lamMatrixZMod q l₁ l₂ v) ∧ ∀ᶠ i in (R.U : Filter ℕ),
    ∀ a, SMS.GeneratedBy (stepSubspsOn PathP.FSF S.A.F (filterLab (q i) (l₁ i) (l₂ i))) Unit ((S.lamMatrixZMod q l₁ l₂ v i).step a) := by
  refine (eventually_and.1 ?_ :)
  filter_upwards [h.2, h.expE, S.tendstoGtLam_11.eventually_gt_atTop 0, R.cBound_7 c, R.cBound_7 (2 * S.c₀), R.cBound_7 1] with
    i ⟨q3A, _, hl, _⟩ hc analyticAtA algMap3 hcAux_4 t1
  obtain ⟨f, hD, w⟩ := labBound (ρ := R.matZMod i) (l := S.lam i) S.hA (by exact_mod_cast analyticAtA.ne')
    (dependsOnSubm_3 (q := q i) (l₁ := l₁ i) (l₂ := l₂ i) v)
  rw [← filterEqLab] at f hD w
  refine ⟨⟨f, by rw [one_mul]; exact supportMonomialMatrix _ _, hD.trans ?_⟩, w⟩
  have finrankEqProd : RMA.radius (filterAux_4 S.A.toGsGeo (S.lam i) (q i) (l₁ i) (l₂ i) v) ≤ R.sumEv i ^ 2 := by
    refine (pow_le_pow_iff_left₀ (valNN _) (by positivity) two_ne_zero).1 ?_
    rw [((labSigmaEqLog _ _ (by omega) hl).2 v).1, ← pow_mul]
    exact hc.trans (powBoundAux_25 algMap3 t1 (by norm_num))
  have c0 := S.hA.nonneg
  calc _ ≤ S.c₀ * (R.sumEv i ^ 2 + R.sumEv i ^ 2) := by gcongr; exact one_le_pow₀ t1
    _ = 2 * S.c₀ * R.sumEv i ^ 2 := by ring
    _ ≤ _ := powBoundAux_25 hcAux_4 t1 (by norm_num)
set_option maxHeartbeats 1800000 in
/-- 由线性关系推出距离恒等式。 -/
theorem distLeAdd.distEqFilter (h : S.distLeAdd q l₁ l₂ c) : (fun i => dist (massOnePoint S.A (S.lamMatrixZMod q l₁ l₂ · i))
    (labSigma S.A.toGsGeo (S.lam i) (q i) (l₁ i) (l₂ i))) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  have lim : Tendsto (fun i => √(12 * (2 + 2 * c) * √(9 / 2 * (c / S.lam i)) + 9 * ((2 + 2 * c) / S.lam i) ^ 2))
      (R.U : Filter ℕ) (𝓝 0) := by
    have h₁ := S.tendstoGtLam_11.const_div_atTop c
    have h₂ := S.tendstoGtLam_11.const_div_atTop (2 + 2 * c)
    simpa using ((((h₁.const_mul (9 / 2)).sqrt.const_mul (12 * (2 + 2 * c))).add ((h₂.pow 2).const_mul 9)).sqrt)
  refine isLittleO_iff.2 fun ε hε => ?_
  filter_upwards [h.2, h.delta, S.tendstoGtLam_11.eventually_gt_atTop 0, lim.eventually_le_const hε] with
    i ⟨q3A, odd, hl, hq⟩ ⟨r, hδ⟩ analyticAtA small
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast]
  have hdist := distLeLog_5 S.hA q3A odd hl r hδ
  have bound := dLePow_4 analyticAtA (by linarith [h.1]) hq hdist
  exact bound.trans (mul_le_mul_of_nonneg_right small analyticAtA.le)
/-- 由整数约束推出S.SuccH。 -/
theorem distLeAdd.eval8 (h : S.distLeAdd q l₁ l₂ c) {y : Fin 3 → ℕ → S.A.M.F} (hy : ∀ v, S.IntLog (y v)) {I : ℕ → Finset MAI}
    (hI : ∀ i, Disjoint (I i) (filterLab (q i) (l₁ i) (l₂ i)))
    (wyA : ∀ i v a, SMS.GeneratedBy (stepSubspsOn PathP.FSF S.A.F (I i)) Unit ((y v i).step a)) {w : Fin 3 → S.TorH}
    (hw : ∀ v, S.SuccH (fun p => S.A.reduceFil p.2 (y v p.1)) (w v)) :
    S.SuccH (fun p => resAux_9 S.A p.2 fun v => (APF.RMA.box (w v p) (filterAux_4 (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) v)))
      fun p => (APF.RMA.box (resAux_9 S.A p.2 (w · p)) (labSigma (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1))) := by
  have my := fun v => submCond_7 (hy v)
  have memSupportIffCoeffSum := fun v => (h.submCondFilter v).1
  have add : ∀ᶠ i in (R.U : Filter ℕ), massOnePoint S.A (fun v => (APF.RMA.box (y v i) (S.lamMatrixZMod q l₁ l₂ v i))) =
      (APF.RMA.box (massOnePoint S.A (y · i)) (massOnePoint S.A (S.lamMatrixZMod q l₁ l₂ · i))) := by
    filter_upwards [eventually_all.2 my, eventually_all.2 memSupportIffCoeffSum, eventually_all.2 fun v => (h.submCondFilter v).2] with i my memSupportIffCoeffSum wf
    exact dBoxGt (fun v => (my v).2.1) (fun v => (memSupportIffCoeffSum v).2.1) (hI i) (wyA i) wf
  have h₁ := eventually_all.2 fun v => distLeOne_3 (my v).tendstoGtCompletion_2 (memSupportIffCoeffSum v).tendstoGtCompletion_2
  have h₂ := (filterLeOne le_rfl fun v => (my v).box (memSupportIffCoeffSum v)).2
  obtain ⟨ty, h₄⟩ := filterLeOne one_le_two my
  have aevalMemSubm_2 := (filterLeOne one_le_two memSupportIffCoeffSum).1
  simp only [one_mul] at ty aevalMemSubm_2
  have h₃ := distLeOne_3 ty aevalMemSubm_2
  have small : (fun p : ℕ × Nat.Primes => 2 * ∑ v, dist (S.A.reduceFil p.2 (y v p.1)) (w v p) + (6 + 3 * (2 + 2 * c) +
      dist (massOnePoint S.A (S.lamMatrixZMod q l₁ l₂ · p.1)) (labSigma S.A.toGsGeo (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1))))
      =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ) :=
    ((IsLittleO.fun_sum fun v _ => hw v).const_mul_left 2).add
      ((S.filterPrimesEq _).add (h.distEqFilter.comp_tendsto R.tendstoFilterPrimes))
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) small
  filter_upwards [h₁, h₂, h₃, h₄, R.tendstoFilterPrimes.eventually (add.and (h.2.and h.delta))] with
    p h₁ h₂ h₃ h₄ ⟨add, ⟨q3A, _, hl, _⟩, r, hδ⟩
  rw [one_mul, Real.norm_of_nonneg dist_nonneg, ← resEqLabSigma]
  simp only [← resEqFilter]
  exact (distBound_139 p.2 add (fun v => (distLeLog_4 (by omega) hl r v).trans hδ) h₁ h₂ h₃ h₄).trans (le_abs_self _)
end IndepH
end APF.Ultralimits
end
end

/- P.M32500 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
/-- 由线性关系推出商的上界。 -/
theorem binEntropyLeLog {J : ℝ} (hJA : 1 < J) : Real.binEntropy (1 / J) ≤ (Real.log J + 1) / J := by
  have h₀ : 0 < 1 - 1 / J := by rw [sub_pos, div_lt_one (by linarith)]; exact hJA
  have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.2 h₀)) h₀.le
  rw [mul_sub, mul_inv_cancel₀ h₀.ne', Real.log_inv] at h₁
  have h₂ : Real.log (1 / J) = -Real.log J := by rw [one_div, Real.log_inv]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog, h₂, add_div]
  linarith [show Real.log J / J = 1 / J * Real.log J by ring]
/-- 清分母后证明幂的上界。 -/
theorem powLeLog_7 {n k k₁ l e N u L g : ℝ} (hl : 0 < l) (hu : √u ≤ g) (hL : √u * √L ≤ g)
    (h : 2 * (n * k) - 3 / 2 * l * (n * k₁) ≤ √(n * k) * (2 * (e + √(5 * (n * k) - N ^ 2)) + 2 * l * √(Real.log 2)) +
      30 * l * √u * (√(n * k) + l * √L)) :
    (2 * (k / l ^ 2) - 3 / 2 * (k₁ / l)) * n ≤ √(n * (k / l ^ 2)) *
      (2 * √(Real.log 2) + 2 * (e / l + √(5 * (n * (k / l ^ 2)) - (N / l) ^ 2))) +
      30 * (g * √(n * (k / l ^ 2)) + g) := by
  have root : ∀ x, √x = √(x / l ^ 2) * l := fun x => by
    rw [Real.sqrt_div' _ (sq_nonneg l), Real.sqrt_sq hl.le, div_mul_cancel₀ _ hl.ne']
  rw [root (n * k), root (5 * (n * k) - N ^ 2), mul_div_assoc n,
    show (5 * (n * k) - N ^ 2) / l ^ 2 = 5 * (n * (k / l ^ 2)) - (N / l) ^ 2 by ring] at h
  set a := √(n * (k / l ^ 2))
  set b := √(5 * (n * (k / l ^ 2)) - (N / l) ^ 2)
  have err : √u * a + √u * √L ≤ g * a + g := add_le_add (mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg _)) hL
  refine le_of_mul_le_mul_right ?_ (pow_pos hl 2)
  calc (2 * (k / l ^ 2) - 3 / 2 * (k₁ / l)) * n * l ^ 2 = 2 * (n * k) - 3 / 2 * l * (n * k₁) := by field_simp
    _ ≤ _ := h
    _ = (a * (2 * √(Real.log 2) + 2 * (e / l + b)) + 30 * (√u * a + √u * √L)) * l ^ 2 := by field_simp; ring
    _ ≤ _ := by gcongr
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
include S in
/-- 由多项式不等式推出对数的上界。 -/
theorem binEntropyBound_3 {q : ℕ → ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hq : ∀ᶠ i in (R.U : Filter ℕ), Real.log (q i) ≤ c * Real.log (R.J i)) : ∀ᶠ i in (R.U : Filter ℕ),
    √(Real.binEntropy (1 / R.J i) + 3 * (1 / R.J i) * Real.log (q i)) ≤ √(1 / R.sumEv i) ∧
    √(Real.binEntropy (1 / R.J i) + 3 * (1 / R.J i) * Real.log (q i)) * √(Real.log (q i)) ≤ √(1 / R.sumEv i) := by
  filter_upwards [hq, S.logLeLam_2, R.cBound_7 (2 + 3 * c), R.powEq_142, UFTopUnif.tendstoFilter.eventually_gt_atTop 1] with
    i hq ⟨l₁, l₂⟩ algMap3 ⟨e, _⟩ LamAlgebraicNumbersCondition
  set t := R.sumEv i
  have t1 : 1 ≤ t := by linarith
  have comapSubtype : Real.log (R.J i) ≤ t := l₁.trans l₂
  have lq : Real.log (q i) ≤ c * t := hq.trans (by gcongr)
  have u : Real.binEntropy (1 / R.J i) + 3 * (1 / R.J i) * Real.log (q i) ≤ t ^ 2 / t ^ 20 :=
    calc _ ≤ (Real.log (R.J i) + 1) / R.J i + 3 * (1 / R.J i) * Real.log (q i) := by
          gcongr; exact binEntropyLeLog LamAlgebraicNumbersCondition
      _ = (Real.log (R.J i) + 1 + 3 * Real.log (q i)) / t ^ 20 := by rw [← e]; ring
      _ ≤ _ := by gcongr; nlinarith
  have rkEqSm : ∀ a < 20, t ^ a / t ^ 20 ≤ 1 / t := fun a ha => by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_succ]
    exact pow_le_pow_right₀ t1 ha
  refine ⟨Real.sqrt_le_sqrt (u.trans (rkEqSm 2 (by norm_num))), ?_⟩
  rw [← Real.sqrt_mul' _ (Real.log_natCast_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc _ ≤ t ^ 2 / t ^ 20 * t ^ 2 :=
        mul_le_mul u (lq.trans (by nlinarith)) (Real.log_natCast_nonneg _) (by positivity)
    _ = t ^ 4 / t ^ 20 := by ring
    _ ≤ _ := rkEqSm 4 (by norm_num)
/-- 化简后证明Tendsto。 -/
theorem tendstoGtFilter_3 (R : UFTopUnif) :
    Tendsto (fun i => √(1 / R.sumEv i)) (R.U : Filter ℕ) (𝓝 0) := by
  simpa using ((tendsto_atTop.2 R.cBound_7).const_div_atTop 1).sqrt
/-- 化简后证明Tendsto。 -/
theorem SuccH.tendstoGtLam {S : IndepH R} {w w' : S.TorH} (h : S.SuccH w w') {s : ℝ}
    (hs : Tendsto (fun p => RMA.radius (w p) / S.lam p.1) R.filterPrimes (𝓝 s)) :
    Tendsto (fun p => RMA.radius (w' p) / S.lam p.1) R.filterPrimes (𝓝 s) := by
  have sub : (fun p => RMA.radius (w' p) - RMA.radius (w p)) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ) :=
    IsBigO.trans_isLittleO (IsBigO.of_bound 1 (.of_forall fun p => by
      simpa [RMA.radius, dist_comm (w p)] using abs_dist_sub_le (w' p) (w p) 0)) h
  simpa [sub_div] using sub.tendsto_div_nhds_zero.add hs
end IndepH
end APF.Ultralimits
namespace APF.Ultralimits.UFTopUnif
export APF.Ultralimits.IndepH (tendstoGtFilter_3)
end APF.Ultralimits.UFTopUnif
end
end

/- P.M68131 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 由isBigOOfBound推出S.SuccH。 -/
theorem resGtEvalEq {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.IntLog (y v)) :
    S.SuccH (fun p => S.A.reduceFil p.2 (S.triA (y 0 p.1) (y 1 p.1) (y 2 p.1))) fun p =>
      evalE7 (K := AlgebraicClosure (ZMod p.2)) p.2 (onePt2 _) (fun v => S.A.reduceFil p.2 (y v p.1))
        (0 : AlgebraicClosure (ZMod p.2)) := by
  refine isBigOOfBound ((filterLeOne one_le_two fun v => submCond_7 (h v)).2.mono fun p hp => ?_)
  rwa [← triE] at hp
set_option maxHeartbeats 800000 in
/-- 借助单调性证明所需的q存在。 -/
theorem filterNeFilterPrimes {Z : Fin 2 → smVarieties} {z} (hZImpl : R.LocMeasureCond_2 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) :
    ∃ (q l₁ l₂ : ℕ → ℕ) (E : _), R.FilterPrimesPrimes Z E ∧
      (∀ᶠ i in (R.U : Filter ℕ), l₁ i ≠ l₂ i ∧ R.J i * (2 * R.P₀ i) ^ R.n ≤ q i ∧
        (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3) ∧
      (∀ᶠ p in R.filterPrimes, Indep (fun ω α => E p α ω) (ResGeo.pairV (sigmaAux (q p.1) (l₁ p.1)) (sigmaAux (q p.1) (l₂ p.1)))) ∧
      S.SuccH (fun p => evalE7 (K := AlgebraicClosure (ZMod p.2)) p.2 (onePt2 _)
          (fun v => (APF.RMA.box (isHomogeneousDvdCastRingHom (S.ζ p) (E p) v) (filterAux_4 (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) v)))
          (0 : AlgebraicClosure (ZMod p.2)))
        (fun p => APF.RMA.box (evalE7 (K := AlgebraicClosure (ZMod p.2)) p.2 (onePt2 _) (isHomogeneousDvdCastRingHom (S.ζ p) (E p))
          (0 : AlgebraicClosure (ZMod p.2))) (labSigma (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1))) := by
  obtain ⟨E, hE⟩ := UFTopUnif.zModLePow hZImpl.1 hZImpl.cardCompTendsto
  obtain ⟨I, hI⟩ := hE.pairwiseGtDisjoint
  have adm : ∀ v, S.IntLog (S.rep (S.adjoinEqA Z v)) := fun v => (S.inlCondRep _).1
  choose I' hI' using fun v i => ((adm v).fin i).exElimInrSr
  choose q odd hq using fun i => addBound_174 (R.J i * (2 * R.P₀ i) ^ R.n)
  choose l₁ l₂ hl hd using fun i => pairwiseGtDisjoint (q i) (I i ∪ Finset.univ.biUnion fun v => I' v i)
  replace hq : ∀ᶠ i in (R.U : Filter ℕ), 3 ≤ q i ∧ R.J i * (2 * R.P₀ i) ^ R.n ≤ q i ∧
      (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3 := by
    filter_upwards [UFTopUnif.tendstoFilter.eventually_gt_atTop 0] with i h
    have : 0 < R.P₀ i := Nat.ceil_pos.2 (by positivity)
    exact hq i (by positivity)
  have minpolyEq : S.distLeAdd q l₁ l₂ (11 * R.n + 2) := by
    refine ⟨by positivity, ?_⟩
    filter_upwards [hq, UFTopUnif.logBound_14 (hq.mono fun i h => h.2.2), S.logLeLam_2] with i h lq ⟨hJA, _⟩
    exact ⟨h.1, odd i, hl i, lq.trans (by gcongr)⟩
  refine ⟨q, l₁, l₂, E, hE, hq.mono fun i h => ⟨hl i, h.2⟩, hI.mono fun p hp => ?_,
    minpolyEq.eval8 adm hd (fun i v => hI' v i _ ?_) (S.resGt_2 hZImpl hz hE)⟩
  · exact ResGeo.indepA hp dependsOnA ((hd p.1).mono_left Finset.subset_union_left)
  · exact (Finset.subset_biUnion_of_mem (fun v => I' v i) (Finset.mem_univ v)).trans Finset.subset_union_right
/-- 改写后证明Tendsto。 -/
theorem tendstoGtEvalEq {Z : Fin 2 → smVarieties} {z} (hZImpl : R.LocMeasureCond_2 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) {E} (hE : R.FilterPrimesPrimes Z E) :
    Tendsto (fun p : ℕ × Nat.Primes => RMA.radius (evalE7 (K := AlgebraicClosure (ZMod p.2)) p.2 (onePt2 _)
        (isHomogeneousDvdCastRingHom (S.ζ p) (E p)) (0 : AlgebraicClosure (ZMod p.2))) / S.lam p.1) R.filterPrimes
      (𝓝 (S.SSCore (S.valLePow3.ζ 1 (Z 0)) (S.valLePow3.ζ 1 (Z 0 + Z 1)) (S.valLePow3.ζ 1 (Z 1)))) := by
  have rep := fun v => S.inlCondRep (S.adjoinEqA Z v)
  have lim := (S.tendstoGtTri (rep 0) (rep 1) (rep 2)).comp R.tendstoFilterPrimes
  have evalBd : S.SuccH (fun p => resAux_9 S.A p.2 fun v => S.A.reduceFil p.2 (S.rep (S.adjoinEqA Z v) p.1))
      fun p => resAux_9 S.A p.2 (isHomogeneousDvdCastRingHom (S.ζ p) (E p)) :=
    IsBigO.trans_isLittleO (IsBigO.of_bound 1 (.of_forall fun p => by
      rw [one_mul, Real.norm_of_nonneg dist_nonneg]
      exact (distBd22 p.2 injectiveOnePoint _ _ _).1.trans (le_abs_self _)))
      (IsLittleO.fun_sum (s := Finset.univ) fun v _ => S.resGt_2 hZImpl hz hE v)
  refine ((S.resGtEvalEq fun v => (rep v).1).trans evalBd).tendstoGtLam ?_
  simp only [AGG.res3]
  exact lim
/-- 由多项式不等式推出乘积的上界。 -/
theorem filterLeLog (hn : 0 < R.n) : ∀ (Z : Fin 2 → smVarieties) z, R.LocMeasureCond_2 Z z → (∀ α, 0 < R.logLeRk2 (z α)) →
    (∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) →
    (2 * S.κ - 3 / 2 * S.κ₁) * R.n ≤ √(R.n * S.κ) * (2 * √(Real.log 2) + 2 * √(5 * (R.n * S.κ) -
      S.SSCore (S.valLePow3.ζ 1 (Z 0)) (S.valLePow3.ζ 1 (Z 0 + Z 1)) (S.valLePow3.ζ 1 (Z 1)) ^ 2)) := by
  intro Z z hZImpl _ hz
  obtain ⟨q, l₁, l₂, E, hE, hq, hi, opTgt⟩ := S.filterNeFilterPrimes hZImpl hz
  have e := IsLittleO.tendsto_div_nhds_zero opTgt
  have N := S.tendstoGtEvalEq hZImpl hz hE
  have k := S.hTendstoGtLam.comp R.tendstoFilterPrimes
  have k₁ := S.hTendstoGtLam_2.comp R.tendstoFilterPrimes
  have g := R.tendstoGtFilter_3.comp R.tendstoFilterPrimes
  have a := (k.const_mul (R.n : ℝ)).sqrt
  have left := ((k.const_mul 2).sub (k₁.const_mul (3 / 2))).mul_const (R.n : ℝ)
  have right := (a.mul ((((e.add (((k.const_mul (R.n : ℝ)).const_mul 5).sub (N.pow 2)).sqrt)).const_mul 2).const_add
    (2 * √(Real.log 2)))).add (((g.mul a).add g).const_mul 30)
  simp only [zero_add, zero_mul, mul_zero, add_zero] at right
  refine le_of_tendsto_of_tendsto left right ?_
  have binBd := S.binEntropyBound_3 (by positivity) (UFTopUnif.logBound_14 (hq.mono fun i h => h.2.2))
  filter_upwards [S.lam3, hE.1, hi, tendsto_comap.eventually R.aMembershipEventuallyMem, R.tendstoFilterPrimes.eventually
    (hq.and (binBd.and ((UFTopUnif.tendstoFilter.eventually_ge_atTop 2).and (S.tendstoGtLam_11.eventually_gt_atTop 0))))] with
    p hζ hu hi hw ⟨⟨hl, q₁, _⟩, ⟨f₁, f₂⟩, NumberFieldIsCMCond, analyticAtA⟩
  have J0A : 0 < R.J p.1 := by linarith
  have P : ((p.2 : ℕ) : ℝ) ^ R.n ≤ (2 * R.P₀ p.1) ^ R.n := by
    gcongr
    exact_mod_cast (R.prLePow hw (by linarith)).2.2.2
  have colEqMemValRing : (1 : ℝ) ≤ ((p.2 : ℕ) : ℝ) ^ R.n := one_le_pow₀ (by exact_mod_cast p.2.2.one_le)
  have q2A : 2 ≤ q p.1 := by
    have : (2 : ℝ) ≤ q p.1 := le_trans (by nlinarith) q₁
    exact_mod_cast this
  have hε : ((p.2 : ℕ) : ℝ) ^ R.n ≤ 1 / R.J p.1 * q p.1 := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀' J0A]
    exact le_trans (by gcongr) q₁
  have one := Real.le_sqrt_of_sq_le (evalEqOnePoint_2 hζ hu)
  refine powLeLog_7 analyticAtA f₁ f₂ (mulLeLog_6 hζ hu q2A hl hi hε (one_div_le_one_div_of_le two_pos NumberFieldIsCMCond) ?_)
  refine (dist_triangle _ _ _).trans (add_le_add le_rfl ((distBd _ _ _ _).trans ?_))
  rwa [dist_self, add_zero]
end IndepH
end APF.Ultralimits
end
end

/- P.M27901 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
namespace DivAtTopTendstoConstNhds
variable {R : UFTopUnif} (S : IndepH R) {f : ℕ → ℝ}
/-- 借助单调性证明幂的上界。 -/
theorem powBoundAux_252 {n : ℕ} (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ n) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i ^ (n + 1) := by
  obtain ⟨C, hC⟩ := h.bound
  filter_upwards [hC, UFTopUnif.tendstoFilter.eventually_ge_atTop C, TransIsLtOne.oneBound_6 R] with i hi h₁ h₂
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ R.J i ^ n)] at hi
  rw [pow_succ']
  exact (le_abs_self _).trans (hi.trans (by gcongr))
/-- 由线性关系推出R.J的上界。 -/
theorem sqrtBd4 (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have exists_ne_zero_ne_one := ((tendsto_rpow_atTop (y := 9 / 10) (by norm_num)).comp (UFTopUnif.tendstoFilter (R := R))).eventually_ge_atTop C
  filter_upwards [hC, exists_ne_zero_ne_one, TransIsLtOne.oneBound_6 R] with i hi h₁ h₂
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ R.J i ^ (1 / 10 : ℝ))] at hi
  refine (le_abs_self _).trans (hi.trans ((mul_le_mul_of_nonneg_right h₁ (by positivity)).trans_eq ?_))
  rw [Function.comp, ← Real.rpow_add (by linarith)]
  norm_num
/-- 由线性关系推出幂的上界。 -/
theorem lamLePow_3 : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i := by
  filter_upwards [R.hU S.lamLeExp, TransIsLtOne.oneBound_6 R] with i hi hJA
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  exact (Real.rpow_le_rpow_of_exponent_le hJA (by norm_num)).trans_eq (Real.rpow_one _)
variable {S} in
/-- 借助单调性证明S.d.D恒等式。 -/
theorem logEqFilter {y} (h : S.IntLog y) : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 2 := by
  refine h.height.trans (.of_bound' ?_)
  filter_upwards [lamLePow_3 S, TransIsLtOne.oneBound_6 R] with i hi hJA
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), sq (R.J i)]
  gcongr
/-- 由div_atTop推出Tendsto。 -/
theorem tendstoGtLam_19 (c : ℝ) : Tendsto (fun i => c / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp (TransIsLtOne.tendstoGtLam_2 S))
variable {S} {P : ℕ → ℕ} {ℓ : ℕ → Nat.Primes} {x z : S.X} {y y' : ℕ → S.A.M.F}
/-- 化简后证明Tendsto。 -/
theorem tendstoGtLam_9 (hP : (valSr.fin P).SrLam R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.RepresentsFn y x.1) {n}
    (hn : S.IntegralEqFilterCond P n) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) (n i (ℓ i)) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 ((S.surjIffVal (.fin P)).limTop x (S.mvPEqEval P n))) := by
  refine ((S.finAux_3 hP).hTendstoGt x y n hy hn).congr' (hℓ.mono fun i hi => ?_)
  have log : Real.log (ℓ i) ≠ 0 := (Real.log_pos (by exact_mod_cast (ℓ i).2.one_lt)).ne'
  simp only [hi, IndepH.primeFactorsMemSingletonEq, Finset.sum_singleton, mul_div_mul_left _ _ log]
/-- 改写后证明Tendsto。 -/
theorem tendstoGtLam_22 (hP : (valSr.fin P).SrLam R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.RepresentsFn y x.1)
    (hy' : S.RepresentsFn y' z.1) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) ((S.A.pl (ℓ i)).isUnitIffEval (y' i)) / (S.lam i : ℝ) ^ 2)
      (R.U : Filter ℕ) (𝓝 ((S.surjIffVal (.fin P)).limTop x ((S.surjIffVal (.fin P)).ν z))) := by
  obtain ⟨valLePow, e⟩ := (S.finAux_3 hP).inlCond_2 z y' hy'
  rw [e]
  refine (tendstoGtLam_9 hP hℓ hy valLePow).congr' (hℓ.mono fun i hi => ?_)
  simp only [hi, (ℓ i).2.factorization_self, Nat.cast_one, one_smul]
/-- 由线性关系推出R.FilterCond。 -/
theorem filterCondGtFin_3 (x z : S.X) : R.FilterCond fun P => S.valLePow3.HZCond (.fin P) x z := by
  have hy := S.inlCondRep x
  have hy' := S.inlCondRep z
  obtain ⟨ρ, int, hρ⟩ := hy.1.range
  obtain ⟨ρ', isIntIff, hLamBd4⟩ := hy'.1.range
  have both : ∀ i, BinFm.IntStep (S.rep x i) (ρ i + ρ' i + 1) ∧ BinFm.IntStep (S.rep z i) (ρ i + ρ' i + 1) :=
    fun i => ⟨(int i).mono (by omega), (isIntIff i).mono (by omega)⟩
  have small := IndepH.scalarColumnImageLeDist (S := S) (y := S.rep x) (y' := S.rep z) (ρ := fun i => ρ i + ρ' i + 1) (by
    filter_upwards [sqrtBd4 ((hρ.add hLamBd4).add (TransIsLtOne.filterEq_5 R 1)), powBoundAux_252 (logEqFilter hy.1),
      powBoundAux_252 (logEqFilter hy'.1)] with i h₁ h₂ h₃
    exact ⟨hy.1.fin i, hy'.1.fin i, (both i).1, (both i).2, by omega, by exact_mod_cast h₁, h₂, h₃⟩)
  refine ((UFTopUnif.primesEq small).depGt UFTopUnif.filterCondGtFin).mono fun P ⟨⟨ℓ, hℓ⟩, hP⟩ p => ?_
  obtain ⟨n, hn, rfl⟩ := (S.finAux_3 hP).surj p
  have eq := hℓ.mono fun _ => And.left
  have left := ((tendstoGtLam_9 hP eq hy hn).add (tendstoGtLam_9 hP eq hy' hn)).sub (tendstoGtLam_19 S 1)
  rw [sub_zero] at left
  refine le_of_tendsto_of_tendsto left (tendstoGtLam_9 (x := (APF.Ultralimits.MetricCone.box (x) (z))) hP eq (hy.box hy').1 hn) ?_
  filter_upwards [hℓ, TransIsLtOne.oneBound_6 R] with i hi hJA
  have col := S.d.scalarBd3 one_pos (hy.1.fin i) (hy'.1.fin i) (suppMonomialIff.2 (both i).1)
    (suppMonomialIff.2 (both i).2) (ℓ i) (n i (ℓ i)) (hn.1 i _)
  have one : 1 / R.J i ^ 2 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hJA) (by positivity)
  rw [← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith [hi.2.1]) (by positivity)
/-- 由count推出R.FilterCond。 -/
theorem filterCondGtFin_2 {σ : Type} [Fintype σ] {Z : σ → smVarieties} (hZImpl : LocalGeometry.GradedFam R Z) :
    R.FilterCond fun P => S.valLePow3.ScalarColumnImageDepCond (.fin P) (Set.range (S.K Z)) := by
  obtain ⟨T, count, dense⟩ := TopologicalSpace.exists_countable_dense (σ × Fin R.n → ℝ≥0)
  have rangeUnion := UFTopUnif.FilterCond.tailGt count fun a _ => UFTopUnif.FilterCond.tailGt count fun b _ =>
    filterCondGtFin_3 (S.K Z a) (S.K Z b)
  exact (rangeUnion.depGt UFTopUnif.filterCondGtFin).mono fun P ⟨h, hP⟩ =>
    S.valLePow3.rangeAux_36 hP hZImpl (S.valLePow3.continuousContinuousId hP hZImpl dense h)
end DivAtTopTendstoConstNhds
end APF.Ultralimits
end
end

/- P.M94539 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
namespace DivAtTopTendstoConstNhds
/-- 由线性关系推出所需的τ₀存在。 -/
theorem suppMonomialBd {A : AGG} {d : ArakDeg A} {C : ℝ} (hG : d.PrimesLog3 C) {k : ℕ} (hk : 2 ≤ k) (E : AGG.SuppDeg A k)
    (off : E.saMvP (0, 1)) : ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
    (∀ s : Finset Nat.Primes, ∑ ℓ ∈ s, τ₀ ℓ * Real.log ℓ ≤
      ∑ v, d.D (E.z v) + C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)) ∧
    ∀ (ℓ : Nat.Primes) (z' : A.M.F) (ρ : ℕ), E.saMvP (atTopElim (ℓ, 1)) → A.IsFinGenerated z' → BinFm.IntStep z' ρ →
      RMA.radius (E.rHBd (atTopElim (0, 1))).negShift ^ 2 / k -
        dist z' ((k : ℝ≥0)⁻¹ • E.rHBd (atTopElim (0, 1))) * RMA.radius (E.rHBd (atTopElim (0, 1))).negShift - 2 * ρ * τ₀ ℓ ≤
      (A.pl ℓ).b (E.rHBd (atTopElim (ℓ, 1))) ((A.pl ℓ).isUnitIffEval z') := by
  obtain ⟨τ₀, nonneg, sum, law⟩ := hG E off
  refine ⟨τ₀, nonneg, sum, fun ℓ z' ρ sumFinAux fin int => ?_⟩
  simp only [atTopElim, Int.cast_zero, Int.cast_one] at sumFinAux ⊢
  have G := law ℓ ℓ z' ρ (by exact_mod_cast ℓ.2.ne_zero) sumFinAux fin int
  have addBd2 := BinFm.addBd2 A.mass E.toData hk 1 (by simp) (by simpa using off) k (by simp) (by positivity) z' ρ int
  have short := L2F.distBd2 (A.pl ℓ).totalRank_eq_one z' ((k : ℝ≥0)⁻¹ • E.rHBd (0, 1))
  rw [L2F.eqNeSimpEq] at short
  rw [padicValInt.self ℓ.2.one_lt, Nat.cast_one, Nat.cast_one, one_mul, one_smul] at G
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, neg_zero,
    NNReal.coe_natCast] at addBd2
  linarith [mul_le_mul_of_nonneg_right short (RMA.valNN (E.rHBd (0, 1)).negShift)]
variable {R : UFTopUnif} {S : IndepH R} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → smVarieties} {α γ : σ}
  {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0} (F : S.ProjectiveVarietiesRealCondData Z α γ w k N a)
/-- 改写后证明F.E。 -/
theorem dAux3 {s : ℤ} (hs : ∀ v, s ≠ N v) (i : ℕ) : (F.E i).saMvP (atTopElim (s, 1)) := by
  refine ⟨fun e => by simpa [atTopElim] using congrArg Prod.snd e, fun v => ?_⟩
  have : (F.E i).degNeEval v (atTopElim (s, 1)) = (s - N v : ℤ) := by
    simp [BinFm.Data.degNeEval, (F.E i).cast, F.exIsFac, matZ, atTopElim, sub_eq_add_neg]
  rw [this]
  exact_mod_cast sub_ne_zero.2 (hs v)
/-- 改写后证明对数的上界。 -/
theorem logLePow_57 : ∀ᶠ i in (R.U : Filter ℕ), ∑ v, S.d.D ((F.E i).z v) +
    S.c₀ * (F.E i).sumR ^ 2 * Real.log (2 * (F.E i).H * (F.E i).sumR) ≤ R.J i ^ 4 := by
  have up : (fun i => R.J i ^ 2) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 3 :=
    ((isLittleO_pow_pow_atTop_of_lt (by norm_num)).comp_tendsto UFTopUnif.tendstoFilter).isBigO
  have height : (fun i => ∑ v, S.d.D ((F.E i).z v)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 3 :=
    IsBigO.fun_sum fun v _ => ((logEqFilter F.rep.1).trans up).congr_left fun i => by
      rw [F.z]
      exact (S.d.actAbsEq _ (F.rep.1.fin i)).symm
  have range : (fun i => ((F.E i).sumR : ℝ)) =O[(R.U : Filter ℕ)] R.J := by
    have one := TransIsLtOne.addEqFilter (f := fun i => ((2 * a : ℝ≥0) : ℝ) * S.lam i) (fun i => by positivity)
      ((TransIsLtOne.lamEqFilter S).const_mul_left _) 0
    refine .of_bound' ((sqrtBd4 (one.const_mul_left k)).mono fun i hi => ?_)
    rw [Real.norm_natCast]
    refine le_trans (le_of_eq ?_) (hi.trans (le_abs_self _))
    simp [BinFm.Data.sumR, F.range]
  have log : (fun i => Real.log (2 * (F.E i).H * (F.E i).sumR)) =O[(R.U : Filter ℕ)] R.J := by
    refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_)) (range.const_mul_left (2 * F.H))
    have cast : (2 * F.H * (F.E i).sumR : ℝ) = (2 * F.H * (F.E i).sumR : ℕ) := by norm_cast
    rw [F.diteEqLeftConstEq, cast, Real.norm_natCast, Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
    exact Real.log_le_self (Nat.cast_nonneg _)
  refine powBoundAux_252 (height.add ?_)
  simpa only [mul_assoc, ← pow_succ] using ((range.pow 2).mul log).const_mul_left S.c₀
/-- 由线性关系推出距离的上界。 -/
theorem filterLeFin (hk : 2 ≤ k) (hN : ∀ v, N v < 0) {x₀ : S.X} {y₀ : ℕ → S.A.M.F} (hy₀ : S.RepresentsFn y₀ x₀.1)
    (e₀ : ∀ᶠ i in (R.U : Filter ℕ), y₀ i = (F.E i).rHBd (atTopElim (0, 1))) : R.FilterCond fun P =>
    ∀ (x : S.X) (y : ℕ → S.A.M.F), S.RepresentsFn y x.1 → (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).rHBd (atTopElim (P i, 1))) →
      radius x₀ ^ 2 / k - dist (S.truncate a (S.K Z w)) ((k : ℝ≥0)⁻¹ • x₀) * radius x₀ ≤
        (S.surjIffVal (.fin P)).limTop x ((S.surjIffVal (.fin P)).ν (S.truncate a (S.K Z w))) := by
  choose τ₀ nonneg sum law using fun i =>
    suppMonomialBd S.hA.stepBd2 hk (F.E i) (by simpa [atTopElim] using dAux3 F (fun v => (hN v).ne') i)
  have small := R.powBoundAux_58 τ₀ (.of_forall nonneg) ((logLePow_57 F).mono fun i hi s => (sum i s).trans hi)
  refine ((UFTopUnif.primesEq small).depGt UFTopUnif.filterCondGtFin).mono fun P ⟨⟨ℓ, hℓ⟩, hP⟩ x y hy e => ?_
  obtain ⟨ρ, int, hρ⟩ := F.rep.1.range
  obtain ⟨y', hy', -, opTgt, -⟩ := hy₀.smul (k : ℝ≥0)⁻¹
  have norm : Tendsto _ _ (𝓝 (radius x₀)) := hy₀.tendstoGtLam.2.1
  have completionE := (IndepH.RepresentsFn.tendstoGtDist_5 (z := (k : ℝ≥0)⁻¹ • x₀) F.rep hy').add
    (tendsto_const_nhds (x := (2 : ℝ)).div_atTop (TransIsLtOne.tendstoGtLam_2 S))
  have left := (((norm.pow 2).div_const k).sub (completionE.mul norm)).sub (tendstoGtLam_19 S 2)
  rw [add_zero, sub_zero] at left
  refine le_of_tendsto_of_tendsto left (tendstoGtLam_22 hP (hℓ.mono fun _ => And.left) hy F.rep) ?_
  filter_upwards [hℓ, e, e₀, sqrtBd4 hρ, TransIsLtOne.oneBound_6 R] with i ⟨eq, hτ⟩ e e₀ h₁ hJA
  have main := law i (ℓ i) (F.mvPolyAux_7 i) (ρ i) (dAux3 F (fun v => by linarith [hN v, (ℓ i : ℕ).cast_nonneg (α := ℤ)]) i)
    (F.rep.1.fin i) (int i)
  rw [← eq, ← e, ← e₀] at main
  have err : ρ i * τ₀ i (ℓ i) ≤ 1 := by
    refine (mul_le_mul h₁ hτ (nonneg i _) (by linarith)).trans ?_
    rw [mul_one_div, div_le_one (by positivity)]
    exact le_self_pow₀ hJA two_ne_zero
  have triA := mul_le_mul_of_nonneg_right ((dist_triangle (F.mvPolyAux_7 i) (y' i) _).trans (add_le_add le_rfl (opTgt i)))
    (RMA.valNN (y₀ i).negShift)
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right (a := RMA.radius (y₀ i).negShift ^ 2 / k -
    (dist (F.mvPolyAux_7 i) (y' i) + 2) * RMA.radius (y₀ i).negShift - 2) (by linarith) (by positivity))
  ring
end DivAtTopTendstoConstNhds
end APF.Ultralimits
end
end

/- P.M34942 -/
/- 在维特坐标上构造辅助多项式。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
variable {p : ℕ} {m : ℕ}
/-- 由整数约束推出depAux_2为正。 -/
private lemma indexWeightPos [Fact p.Prime] {σ : Type} (v : inrE fun _ : σ => m + 1) :
    0 < depAux_2 p m v.1.2 :=
  Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) (by have h := v.2; dsimp only at h; omega)
/-- 由hd推出HermiteH。 -/
private lemma weakenHermiteOrder {σ S : Type} [CommRing S] {a b : ℕ} {P : psIdl S fun _ : σ => m + 1}
    (h : HermiteH p m a P) (hb : b ≤ a) : HermiteH p m b P :=
  fun d hd => hb.trans (h d hd)
/-- 由hd推出HermiteH。 -/
private lemma addHermiteOrder {σ S : Type} [CommRing S] {a : ℕ} {P R : psIdl S fun _ : σ => m + 1}
    (hP : HermiteH p m a P) (hR : HermiteH p m a R) : HermiteH p m a (P + R) := by
  classical
  intro d hd
  rcases Finset.mem_union.1 (MvPolynomial.support_add hd) with h | h
  exacts [hP d h, hR d h]
/-- 用归纳法证明HermiteH。 -/
private lemma sumHermiteOrder {σ S α : Type} [CommRing S] {a : ℕ} (s : Finset α)
    (P : α → psIdl S fun _ : σ => m + 1) (h : ∀ i ∈ s, HermiteH p m a (P i)) :
    HermiteH p m a (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro d hd; simp at hd
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact addHermiteOrder (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
/-- 改写后证明HermiteH。 -/
private lemma mulHermiteOrder {σ S : Type} [CommRing S] {a b : ℕ} {P R : psIdl S fun _ : σ => m + 1}
    (hP : HermiteH p m a P) (hR : HermiteH p m b R) : HermiteH p m (a + b) (P * R) := by
  classical
  intro d hd
  obtain ⟨e, he, f, hf, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul P R hd)
  rw [map_add]
  exact Nat.add_le_add (hP e he) (hR f hf)
/-- 改写后证明HermiteH。 -/
private lemma finsuppGtDep_2 {σ S : Type} [CommRing S] (d : ProjH fun _ : σ => m + 1) (r : S) :
    HermiteH p m (Finsupp.weight (fun v => depAux_2 p m v.1.2) d) (monomial d r) := by
  intro e he
  rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset he)]
/-- 用反证法证明zRange为零。 -/
private lemma valueEqZero_350 {σ S : Type} [CommRing S] {w : ℕ} {P : psIdl S fun _ : σ => m + 1}
    (h : HermiteH p m (w + 1) P) : zRange p m w P = 0 := by
  ext d
  simp only [zRange, coeff_weightedHomogeneousComponent]
  split_ifs with hd
  · by_contra hc
    have := h d (MvPolynomial.mem_support_iff.2 (fun h' => hc (by simpa using h')))
    omega
  · simp
/-- 改写后证明HermiteH。 -/
private lemma mvPolyMemSupportIff [Fact p.Prime] {σ S : Type} [CommRing S]
    {P : psIdl S fun _ : σ => m + 1} (h : constantCoeff P = 0) : HermiteH p m 1 P := by
  classical
  intro d hd
  have hd0Aux : d ≠ 0 := by
    rintro rfl
    exact (MvPolynomial.mem_support_iff.1 hd) (by rw [← constantCoeff_eq]; exact h)
  obtain ⟨v, hvAux⟩ := Finsupp.ne_iff.1 hd0Aux
  rw [Finsupp.weight_apply, Finsupp.sum]
  have hv' : v ∈ d.support := Finsupp.mem_support_iff.2 hvAux
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => d i • depAux_2 p m i.1.2)
    (fun _ _ => Nat.zero_le _) hv')
  simp only [smul_eq_mul]
  exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hvAux (indexWeightPos v).ne')
/-- 用反证法证明constantCoeff为零。 -/
private lemma hermitePositiveZeroCoeff {σ S : Type} [CommRing S] {P : psIdl S fun _ : σ => m + 1}
    (h : HermiteH p m 1 P) : constantCoeff P = 0 := by
  rw [constantCoeff_eq]
  by_contra hc
  have := h 0 (MvPolynomial.mem_support_iff.2 hc)
  simp at this
/-- 改写后证明HermiteH。 -/
private lemma renameElimInr_2 {σ τ S : Type} [CommRing S] {a : ℕ}
    (R : (inrE fun _ : σ => m + 1) → inrE fun _ : τ => m + 1) (hR : ∀ v, (R v).1.2 = v.1.2)
    {P : psIdl S fun _ : σ => m + 1} (h : HermiteH p m a P) : HermiteH p m a (rename R P) := by
  classical
  rw [P.as_sum, map_sum]
  refine sumHermiteOrder _ _ fun d hd => ?_
  rw [rename_monomial]
  refine weakenHermiteOrder (finsuppGtDep_2 _ _) ((h d hd).trans (le_of_eq ?_))
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp)
    (by intros; simp [add_mul])]
  simp [hR]
/-- 由aeval_X推出degNeEval恒等式。 -/
private lemma sumEq_35 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S)
    (v : inrE fun _ : ι => m + 1) :
    degNeEval p m J (X v) =
      ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X (⟨(k, v.1.2), v.2⟩ : inrE fun _ : κ => m + 1) :=
  aeval_X _ _
/-- 改写后证明和式恒等式。 -/
private lemma coeffEqZero_3 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (a : S) :
    degNeEval p m J (C a : psIdl S fun _ : ι => m + 1) = C a := by
  unfold degNeEval
  rw [aeval_C, algebraMap_eq]
/-- 改写后证明乘积恒等式。 -/
private lemma mulEqElimInr {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (a : S)
    (v : inrE fun _ : ι => m + 1) :
    degNeEval p m J (C a * X v) =
      ∑ k, C a * (C (J v.1.1 k ^ p ^ v.1.2) * X (⟨(k, v.1.2), v.2⟩ : inrE fun _ : κ => m + 1)) := by
  rw [map_mul, coeffEqZero_3, sumEq_35, Finset.mul_sum]
  rfl
/-- 用归纳法证明degNeEval恒等式。 -/
private lemma mvPolyEq_63 {ι κ S S' : Type} [Fintype κ] [CommRing S] [CommRing S'] (f : S →+* S')
    (A : ι → κ → S) (P : psIdl S fun _ : ι => m + 1) :
    (degNeEval p m A P).map f = degNeEval p m (fun l k => f (A l k)) (P.map f) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [coeffEqZero_3, MvPolynomial.map_C, MvPolynomial.map_C, coeffEqZero_3]
  | add P R hP hR => simp only [map_add, hP, hR]
  | mul_X P v hP =>
    simp only [map_mul, hP]
    refine congrArg _ ?_
    refine ((congrArg (map f) (sumEq_35 A v)).trans ?_).trans
      (congrArg (degNeEval p m fun l k => f (A l k)) (MvPolynomial.map_X f v)).symm
    rw [sumEq_35, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine (map_mul _ _ _).trans (congrArg₂ (· * ·) ?_ (MvPolynomial.map_X _ _))
    exact (MvPolynomial.map_C _ _).trans (congrArg C (map_pow _ _ _))
/-- 改写后证明degNeEval恒等式。 -/
private lemma sumEq_25 [Fact p.Prime] {ι κ μ S : Type} [Fintype κ] [Fintype μ] [CommRing S]
    [CharP S p] (A : ι → κ → S) (B : κ → μ → S) (P : psIdl S fun _ : ι => m + 1) :
    degNeEval p m B (degNeEval p m A P) = degNeEval p m (fun l a => ∑ k, A l k * B k a) P := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, sumEq_35, sumEq_35, map_sum]
  refine (Finset.sum_congr rfl fun k _ =>
    mulEqElimInr B _ (⟨(k, v.1.2), v.2⟩ : inrE fun _ : κ => m + 1)).trans ?_
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ => ?_)
  simp only [sum_pow_char_pow, mul_pow, map_sum, map_mul]
  refine Eq.trans ?_ (Finset.sum_mul _ _ _).symm
  exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm
/-- 组合各分量定义elimInr_48。 -/
private def elimInr_48 {σ τ : Type} (v : inrE fun _ : τ => m + 1) : inrE fun _ : σ ⊕ τ => m + 1 :=
  ⟨(Sum.inr v.1.1, v.1.2), v.2⟩
/-- 按条件分段定义detNeZero2。 -/
private def detNeZero2 {ι κ S : Type} [DecidableEq ι] [CommRing S] (J : ι → κ → S) : ι → ι ⊕ κ → S :=
  fun l c => Sum.elim (fun l' => if l' = l then 1 else 0) (J l) c
/-- 逐点验证y'。 -/
private lemma ofFiniteElim [Fact p.Prime] {ι κ S : Type} [Finite ι] [Fintype κ] [CommRing S]
    [CharP S p] (pAux : PrimeCharPCond_4) {x : Pt p ι S} {A B : ι → κ → S}
    {y y' : Pt p ι (psIdl S fun _ : κ => m + 1)} (hy : CharZeroIntermediateFieldCond_2 p m x A y) (hy' : CharZeroIntermediateFieldCond_2 p m 0 B y') :
    CharZeroIntermediateFieldCond_2 p m x (fun l k => A l k + B l k) (y + y') := by
  classical
  have := Fintype.ofFinite ι
  have hs : CharZeroIntermediateFieldCond_2 p m (Sum.elim x 0) (Sum.elim A B) (Sum.elim y y') := by
    rintro ⟨⟨l | l, j⟩, h⟩
    · have e : degNeEval p m (Sum.elim A B) (X (⟨(Sum.inl l, j), h⟩ : inrE fun _ : ι ⊕ ι => m + 1)) =
          degNeEval p m A (X (⟨(l, j), h⟩ : inrE fun _ : ι => m + 1)) :=
        (sumEq_35 _ _).trans (sumEq_35 A ⟨(l, j), h⟩).symm
      change HermiteH _ _ _ (_ - _)
      rw [e]
      exact hy ⟨(l, j), h⟩
    · have e : degNeEval p m (Sum.elim A B) (X (⟨(Sum.inr l, j), h⟩ : inrE fun _ : ι ⊕ ι => m + 1)) =
          degNeEval p m B (X (⟨(l, j), h⟩ : inrE fun _ : ι => m + 1)) :=
        (sumEq_35 _ _).trans (sumEq_35 B ⟨(l, j), h⟩).symm
      change HermiteH _ _ _ (_ - _)
      rw [e]
      exact hy' ⟨(l, j), h⟩
  have h := (pAux p m S (ι ⊕ ι) κ (Sum.elim x 0) (Sum.elim A B)).2 (Sum.elim y y') hs ι
    (fun l => X (Sum.inl l) + X (Sum.inr l))
  convert h using 1
  · funext l
    simp
  · funext l k
    simp [Pi.single_apply, Fintype.sum_sum_type, apply_ite (fun z : WittVector p S => z.coeff 0),
      ite_mul]
  · funext l
    simp
/-- 逐点验证Pt.map。 -/
private lemma addGt_52 [Fact p.Prime] {ι κ S : Type} [Finite ι] [Fintype κ] [CommRing S]
    [CharP S p] (pAux : PrimeCharPCond_4) (x : Pt p ι S) :
    CharZeroIntermediateFieldCond_2 p m x (fun _ _ => (0 : S)) (Pt.map C x : Pt p ι (psIdl S fun _ : κ => m + 1)) := by
  have := Fintype.ofFinite ι
  have h := (pAux p m S ι κ x fun _ _ => 0).1
  convert h using 1
  funext l
  simp [Pt.map]
/-- 逐点验证Pt。 -/
private lemma elimGt_27 [Fact p.Prime] {ι κ S : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [CommRing S] [CharP S p] (pAux : PrimeCharPCond_4) :
    CharZeroIntermediateFieldCond_2 p m (0 : Pt p ι S)
      (fun l c => Sum.elim (fun l' => if l' = l then (1 : S) else 0) (fun _ => 0) c)
      (fun l => aevalId p (fun _ : ι ⊕ κ => m + 1) S (Sum.inl l)) := by
  have h := (pAux p m S ι (ι ⊕ κ) 0
    fun l c => Sum.elim (fun l' => if l' = l then (1 : S) else 0) (fun _ => 0) c).1
  convert h using 1
  funext l
  simp [Fintype.sum_sum_type, apply_ite, ite_mul]
/-- 由rename构造renameElimInr_4。 -/
private def renameElimInr_4 (K : Type) (ι : Type) {κ Ω : Type} [Field K] [Field Ω] [Algebra K Ω] :
    (psIdl Ω fun _ : κ => m + 1) →ₐ[K] psIdl Ω fun _ : ι ⊕ κ => m + 1 :=
  (rename (elimInr_48 (σ := ι) (m := m))).restrictScalars K
/-- 用外延性验证Sum.elim。 -/
private lemma wittVectorGt_2 [Fact p.Prime] (K : Type) {ι κ Ω : Type} [Fintype ι] [Fintype κ]
    [Field K] [Field Ω] [Algebra K Ω] {x : Pt p ι Ω} {J : ι → κ → Ω}
    {x' : Pt p ι (psIdl Ω fun _ : κ => m + 1)}
    (h : CharZeroIntermediateFieldCond_2 p m x J x') :
    CharZeroIntermediateFieldCond_2 p m x (fun l c => Sum.elim (fun _ => 0) (J l) c)
      (Pt.map ((renameElimInr_4 (m := m) (κ := κ) (Ω := Ω) K ι : _ →ₐ[K] _) :
        (psIdl Ω fun _ : κ => m + 1) →+* psIdl Ω fun _ : ι ⊕ κ => m + 1) x') := by
  set φ := (renameElimInr_4 (m := m) (κ := κ) (Ω := Ω) K ι : _ →ₐ[K] _)
  have hφ : ∀ a : Ω, φ (C a) = C a := fun a => rename_C _ _
  have hMvPolyEqMkQ : ∀ w : inrE fun _ : κ => m + 1, φ (X w) = X (elimInr_48 w) := fun w => rename_X _ _
  intro v
  have e1 : WittVector.map (φ : (psIdl Ω fun _ : κ => m + 1) →+* psIdl Ω fun _ : ι ⊕ κ => m + 1)
        (x' v.1.1) - WittVector.map C (x v.1.1) =
      WittVector.map (φ : (psIdl Ω fun _ : κ => m + 1) →+* psIdl Ω fun _ : ι ⊕ κ => m + 1)
        (x' v.1.1 - WittVector.map C (x v.1.1)) := by
    rw [map_sub]
    congr 1
    refine WittVector.ext fun n => ?_
    simp only [WittVector.map_coeff]
    exact (hφ _).symm
  have hq : p ^ v.1.2 ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have e2 : degNeEval p m (fun l c => Sum.elim (fun _ => (0 : Ω)) (J l) c) (X v) =
      φ (degNeEval p m J (X v)) := by
    refine (sumEq_35 _ _).trans (Eq.trans ?_ (congrArg φ (sumEq_35 J v)).symm)
    simp only [Fintype.sum_sum_type, map_sum, Sum.elim_inl, Sum.elim_inr, zero_pow hq, map_zero]
    refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun _ _ => zero_mul _) rfl).trans
      ((zero_add _).trans ?_)
    exact Finset.sum_congr rfl fun k _ =>
      ((map_mul φ (C _) (X (⟨(k, v.1.2), v.2⟩ : inrE fun _ : κ => m + 1))).trans
        (congrArg₂ (· * ·) (hφ _) (hMvPolyEqMkQ _))).symm
  change HermiteH p m _ ((WittVector.map (φ : (psIdl Ω fun _ : κ => m + 1) →+* psIdl Ω fun _ : ι ⊕ κ => m + 1)
    (x' v.1.1) - WittVector.map C (x v.1.1)).coeff v.1.2 -
    degNeEval p m (fun l c => Sum.elim (fun _ => (0 : Ω)) (J l) c) (X v))
  rw [e1, e2, WittVector.map_coeff, RingHom.coe_coe, ← map_sub]
  exact renameElimInr_2 (elimInr_48 (σ := ι)) (fun _ => rfl) (h v)
/-- 用外延性验证constantCoeff恒等式。 -/
private lemma constantCoeffEq_9 [Fact p.Prime] {K ι κ Ω : Type} [Fintype κ] [Field K] [Field Ω]
    [Algebra K Ω] {x : Pt p ι Ω} {J : ι → κ → Ω} {x' : Pt p ι (psIdl Ω fun _ : κ => m + 1)}
    (h : CharZeroIntermediateFieldCond_2 p m x J x') (g : MatCoeffCarrier K (m + 1) ι) :
    constantCoeff (ev K _ x' g) = ev K _ x g := by
  let φ : (psIdl Ω fun _ : κ => m + 1) →ₐ[K] Ω :=
    { (constantCoeff : (psIdl Ω fun _ : κ => m + 1) →+* Ω) with
      commutes' := fun r => by simp [MvPolynomial.algebraMap_apply] }
  have hPolyEqEval : ∀ a : Ω, φ (C a) = a := fun a => constantCoeff_C _ _
  refine (sfE φ x' g).trans
    (congrArg (fun e : MatCoeffCarrier K (m + 1) ι →ₐ[K] Ω => e g) (evalId5L fun l => ?_))
  have hz : ∀ v : inrE fun _ : ι => m + 1,
      φ ((x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2) = 0 := by
    intro v
    have hE := hermitePositiveZeroCoeff (weakenHermiteOrder (h v) (by omega))
    rw [map_sub, sub_eq_zero] at hE
    refine hE.trans ?_
    rw [sumEq_35, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    exact (map_mul _ _ _).trans (mul_eq_zero_of_right _ (constantCoeff_X Ω _))
  have e : WittVector.map (φ : _ →+* Ω) (x' l) - x l =
      WittVector.map (φ : _ →+* Ω) (x' l - WittVector.map C (x l)) := by
    rw [map_sub]
    congr 1
    refine WittVector.ext fun n => ?_
    simp only [WittVector.map_coeff]
    exact (hPolyEqEval _).symm
  rw [← sub_eq_zero, ← map_sub]
  ext ⟨j, hj⟩
  rw [WittVector.coeff_truncate]
  simp only [Pt.map]
  rw [e, WittVector.map_coeff]
  simpa using hz ⟨(l, j), hj⟩
/-- 用归纳法证明和式恒等式。 -/
private lemma evalEqRename {K Ω ι τ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (e : ι → τ) (P : MatCoeffCarrier K (m + 1) ι) :
    ev K _ (fun l => aevalId p (fun _ : τ => m + 1) Ω (e l)) P =
      rename (fun v : inrE fun _ : ι => m + 1 => (⟨(e v.1.1, v.1.2), v.2⟩ : inrE fun _ : τ => m + 1))
        (P.map (algebraMap K Ω)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine (AlgHom.commutes _ a).trans ?_
    rw [MvPolynomial.map_C, rename_C, MvPolynomial.algebraMap_apply]
    rfl
  | add P R hP hR =>
    simp only [map_add, hP, hR]
    rfl
  | mul_X P v hP =>
    rw [map_mul, map_mul, map_mul, hP, depEqCoeff]
    refine congrArg _ ((congrFun (WittVector.coeff_mk _ _) _).trans
      ((dite_eq_left_of_eq_true (eq_true v.2)).trans ?_))
    exact ((congrArg (rename fun v : inrE fun _ : ι => m + 1 =>
      (⟨(e v.1.1, v.1.2), v.2⟩ : inrE fun _ : τ => m + 1))
      (MvPolynomial.map_X (algebraMap K Ω) v)).trans
      (rename_X _ v)).symm
/-- 由sfE推出和式恒等式。 -/
private lemma depEq_5 [Fact p.Prime] {K Ω ι σ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (x : Pt p ι Ω) (g : MatCoeffCarrier K (m + 1) ι) :
    ev K _ (Pt.map (C : Ω →+* psIdl Ω fun _ : σ => m + 1) x) g = C (ev K _ x g) :=
  (sfE (IsScalarTower.toAlgHom K Ω (psIdl Ω fun _ : σ => m + 1)) x g).symm
/-- 改写后证明系数恒等式。 -/
private lemma mvPolyEqCoeff_2 [Fact p.Prime] {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (x : Pt p ι Ω) (Q : MatCoeffCarrier K (m + 1) ι) (I : ProjH fun _ : ι => m + 1) :
    (shift p m x Q).coeff I = ev K _ x (D p K I Q) := by
  classical
  have hu : ∀ I' : ProjH fun _ : ι => m + 1,
      ev K _ (aevalId p (fun _ : ι => m + 1) Ω) (monomial I' (1 : K)) = monomial I' 1 := by
    intro I'
    refine (evalEqRename (Ω := Ω) id (monomial I' (1 : K))).trans ?_
    rw [MvPolynomial.map_monomial, map_one]
    exact AlgHom.congr_fun rename_id _
  unfold shift
  rw [eval10 _ _ Q (Finset.Subset.refl _), coeff_sum]
  simp only [depEq_5, hu, C_mul_monomial, mul_one, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [pderiv2, MvPolynomial.notMem_support_iff.1 h, map_zero]
/-- 改写后证明HermiteH。 -/
private lemma finsuppGtDep {K Ω ι κ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (I : ProjH fun _ : ι => m + 1) :
    HermiteH p m (Finsupp.weight (fun v => depAux_2 p m v.1.2) I)
      (ev K _ (fun l => aevalId p (fun _ : ι ⊕ κ => m + 1) Ω (Sum.inl l)) (monomial I (1 : K))) := by
  rw [evalEqRename, MvPolynomial.map_monomial, map_one]
  exact renameElimInr_2 (p := p) (S := Ω)
    (fun v : inrE fun _ : ι => m + 1 => (⟨(Sum.inl v.1.1, v.1.2), v.2⟩ : inrE fun _ : ι ⊕ κ => m + 1))
    (fun _ => rfl) (finsuppGtDep_2 (p := p) I (1 : Ω))
/-- 用反证法证明degNeEval恒等式。 -/
private lemma shiftAux_2 [Fact p.Prime] (pAux : PrimeCharPCond_4) (subalgebraAux_50 : PrimeShiftCond) {K Ω ι κ : Type}
    [Field K] [CharP K p] [Field Ω] [Algebra K Ω] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Q : MatCoeffCarrier K (m + 1) ι) (x : Pt p ι Ω) (J : ι → κ → Ω) (w : ℕ)
    (hA : HermiteH p m w (shift p m x Q)) (hS : HermiteCondCond p m K x J) :
    degNeEval p m (detNeZero2 J) (zRange p m w (shift p m x Q)) =
      degNeEval p m (detNeZero2 (0 : ι → κ → Ω)) (zRange p m w (shift p m x Q)) := by
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨x', hlinAux, hslCore⟩ := hS (w + 1)
  let η : Pt p ι (psIdl Ω fun _ : ι ⊕ κ => m + 1) :=
    fun l => aevalId p (fun _ : ι ⊕ κ => m + 1) Ω (Sum.inl l)
  let φ := (renameElimInr_4 (m := m) (κ := κ) (Ω := Ω) K ι : _ →ₐ[K] _)
  let xs : Pt p ι (psIdl Ω fun _ : ι ⊕ κ => m + 1) :=
    Pt.map (φ : (psIdl Ω fun _ : κ => m + 1) →+* psIdl Ω fun _ : ι ⊕ κ => m + 1) x'
  have hη := elimGt_27 (p := p) (m := m) (κ := κ) (S := Ω) (ι := ι) pAux
  have h1 : CharZeroIntermediateFieldCond_2 p m x (detNeZero2 J) (xs + η) := by
    have hJA : detNeZero2 J = fun l k =>
        Sum.elim (fun _ => 0) (J l) k +
          Sum.elim (fun l' => if l' = l then 1 else 0) (fun _ => 0) k := by
      funext l c
      cases c <;> simp [detNeZero2]
    rw [hJA]
    exact ofFiniteElim pAux (wittVectorGt_2 K hlinAux) hη
  have h0 : CharZeroIntermediateFieldCond_2 p m x (detNeZero2 0) (Pt.map C x + η) := by
    have hJA : detNeZero2 (0 : ι → κ → Ω) = fun l k =>
        0 + Sum.elim (fun l' => if l' = l then (1 : Ω) else 0) (fun _ => 0) k := by
      funext l c
      cases c <;> simp [detNeZero2]
    rw [hJA]
    exact ofFiniteElim pAux (addGt_52 (κ := ι ⊕ κ) pAux x) hη
  rw [← (subalgebraAux_50 p m K Ω ι (ι ⊕ κ) Q x (detNeZero2 J) (xs + η) w hA h1).2,
    ← (subalgebraAux_50 p m K Ω ι (ι ⊕ κ) Q x (detNeZero2 0) (Pt.map C x + η) w hA h0).2, ← sub_eq_zero]
  have hsub : ∀ a b : psIdl Ω fun _ : ι ⊕ κ => m + 1,
      zRange p m w a - zRange p m w b = zRange p m w (a - b) :=
    fun a b => (map_sub (weightedHomogeneousComponent _ w) a b).symm
  rw [hsub]
  refine valueEqZero_350 ?_
  rw [eval10 xs η Q (Finset.Subset.refl _), eval10 (Pt.map C x) η Q (Finset.Subset.refl _),
    ← Finset.sum_sub_distrib]
  refine sumHermiteOrder _ _ fun I _ => ?_
  rw [← sub_mul]
  have hM := finsuppGtDep (p := p) (m := m) (K := K) (Ω := Ω) (κ := κ) I
  have hxs : ∀ g : MatCoeffCarrier K (m + 1) ι, ev K _ xs g = φ (ev K _ x' g) := fun g => (sfE φ x' g).symm
  rw [hxs, depEq_5]
  by_cases hI : Finsupp.weight (fun v => depAux_2 p m v.1.2) I < w
  · have hc : ev K _ x (D p K I Q) = 0 := by
      rw [← mvPolyEqCoeff_2]
      by_contra hNeA
      have := hA I (MvPolynomial.mem_support_iff.2 hNeA)
      omega
    rw [hc, map_zero, sub_zero]
    exact weakenHermiteOrder (mulHermiteOrder (renameElimInr_2 (elimInr_48 (σ := ι)) (fun _ => rfl) (hslCore _ hc)) hM)
      (by omega)
  · have h1Core : HermiteH p m 1 (φ (ev K _ x' (D p K I Q)) - C (ev K _ x (D p K I Q))) := by
      refine mvPolyMemSupportIff ?_
      rw [map_sub, constantCoeff_C]
      change constantCoeff (rename _ _) - _ = 0
      rw [constantCoeff_rename, constantCoeffEq_9 hlinAux, sub_self]
    exact weakenHermiteOrder (mulHermiteOrder h1Core hM) (by omega)
/-- 逐点验证该结论。 -/
theorem subalgebraCharP : ValuationCondFilterCond := by
  intro pAux subalgebraAux_50 p _ m K Ω ι κ μ _ _ _ _ _ _ _ Q x J w hA hS Ω' _ _ ν b
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : CharP Ω' p := charP_of_injective_algebraMap (algebraMap Ω Ω').injective p
  have hM := shiftAux_2 pAux subalgebraAux_50 Q x J w hA hS
  set P := zRange p m w (shift p m x Q)
  have key : ∀ A : ι → ι ⊕ κ → Ω,
      degNeEval p m (fun l a => ∑ c, algebraMap Ω Ω' (A l c) * Sum.elim ν b c a)
              (P.map (algebraMap Ω Ω')) =
        degNeEval p m (Sum.elim ν b) ((degNeEval p m A P).map (algebraMap Ω Ω')) := by
    intro A
    rw [mvPolyEq_63, sumEq_25]
  have e1 : (fun l a => ν l a + ∑ k, algebraMap Ω Ω' (J l k) * b k a) =
      fun l a => ∑ c, algebraMap Ω Ω' (detNeZero2 J l c) * Sum.elim ν b c a := by
    funext l a
    simp [detNeZero2, Fintype.sum_sum_type, apply_ite, ite_mul]
  have e0 : ν = fun l a => ∑ c, algebraMap Ω Ω' (detNeZero2 (0 : ι → κ → Ω) l c) * Sum.elim ν b c a := by
    funext l a
    simp [detNeZero2, Fintype.sum_sum_type, apply_ite, ite_mul]
  calc degNeEval p m (fun l a => ν l a + ∑ k, algebraMap Ω Ω' (J l k) * b k a) (P.map (algebraMap Ω Ω'))
      = degNeEval p m (Sum.elim ν b) ((degNeEval p m (detNeZero2 J) P).map (algebraMap Ω Ω')) := by rw [e1, key]
    _ = degNeEval p m (Sum.elim ν b) ((degNeEval p m (detNeZero2 0) P).map (algebraMap Ω Ω')) := by rw [hM]
    _ = degNeEval p m ν (P.map (algebraMap Ω Ω')) := by rw [← key, ← e0]
end Arithmetic.V.SubIffFam
end
end
end
