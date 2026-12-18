import Conjectures.Goldbach.AlreadFieldsDiscriminant.WordMatrices2
import Conjectures.Goldbach.AlreadFieldsDiscriminant.UnipotentAveraging
import Conjectures.Goldbach.AlreadFieldsDiscriminant.RankDimensionComparison
import Conjectures.Goldbach.AlreadFieldsDiscriminant.Ultralimits

/-!
数域 abc 不等式，判别式项与次数项的分离。
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
移植至 4.36.0，沿用有理数证明中的公共结构，改写记号和实例，并补充中文说明。
原文件位于 Arithmetic/project-13/src 下，各节前的编号对应原路径。
-/

/- P.M05596 -/
/- 控制素数集上剩余映射的累计误差。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
/-- 从局部读出数据构造塔并验证逐层估计。 -/
def towerFromSubRead {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {D : DigMod W} {n : ℕ} {η l : ℝ}
    (T : SubRead D n η l) (h : WinOK p η l) : TowerConstsAux W n l η where
  G := T.G
  q := T.q
  f := T.f
  valEqZero21 E _ := T.valEqZero21 E
  eqvReflMat := T.eqvReflMat
  hLe_15 j hj := T.diffHj j j le_rfl hj
  hLe_22 j hj E hE := by simpa using T.mul30 j hj (-1) E hE
  zMod_24 j hj E E' _ _ := T.zMod_24 j hj E E'
  diffHj := T.lamGt2
  hPowEqMul j hj E hE := ⟨(T.matEqMul2 j hj E hE).2, SrcSrc.hELeRfl T (by linarith [h.seven_le]) hj hE⟩
  zModGt2 j hj α hα := by
    simpa only [SrcSrc.toNNRealId4 _ _ hα.1] using (T.zModGt2 j hj _ (Real.toNNReal_le_one.2 hα.2)).1
  zModGt_5 j hj α hα := by
    simpa only [SrcSrc.toNNRealId4 _ _ hα.1] using (T.zModGt2 j hj _ (Real.toNNReal_le_one.2 hα.2)).2.1
  toNNRealEqPow _ hj _ hα _ hE := SrcSrc.toNNRealEqPow T hj h hα hE
  hLt2 := T.hLt2
  diagonalLePow := T.diagonalLePow
  hLamBd := T.hLamBd
  eqvInd := T.eqvInd
  valuationLeOne_2 := T.eqvEqv
  hPowEqLog := T.hPowEqLog
  lam12 j hj E₁ E₂ hE := (T.spanGtIndicator j hj 1 le_rfl E₁ E₂ hE).2.2.2
  hSubDvd j hj _ _ _ _ hE hs := SrcSrc.OnePt.stepModEq (y := PPF.mul (hiEndNNReal η l) (T.G j)) (T.hLt3 j hj) hE hs
  toNNRealSubm4 _ hj _ hr _ _ hE := SrcSrc.toNNRealSubm4 T hj hE h.seven_le hr
  hLamGt j hj ρ hρ E hE := ⟨(T.toNNRealLePow j hj ρ hρ).1.isCentered E hE, (T.toNNRealLePow j hj ρ hρ).2 E hE⟩
  lam13 j hj ϱ hLamBd3 E E' hE := by
    have line : isHomMap E E' p = fun ω => E ω + p * E' ω := funext fun ω => by rw [isHomMap, Int.cast_natCast]
    exact line ▸ T.submoduleZMod_38 j hj _ ϱ (Real.toNNReal_le_iff_le_coe.2 hLamBd3) E E' hE
  toNNRealDist _ hj _ _ s _ _ _ hk hc hα hα₁ hE := SrcSrc.toNNRealDist T hj hE hk hc h hα hα₁ s
  distLeMul6 _ hj _ _ s _ _ hk hc hE := SrcSrc.distLeMul6 T hj hE hk hc s
end APF.ResGeo
end
end

/- P.M35359 -/
/- 控制素数集上剩余映射的累计误差。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
open Classical in
/-- 要求所需的b₀存在。 -/
def resAtTop {A : AGG} (d : ArakDeg A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), ExpSr (p := p) (A.res p) n η Λ → Prop) : Prop :=
  ∀ (n C₀ : ℕ) (C₁ : ℝ), 10 ≤ C₀ → ∃ b₀ : ℕ, ∀ b ≥ b₀, ∃ C : ℕ, ∀ᶠ J : ℝ in atTop,
    ∀ Λ : Finset ℝ, (∀ l ∈ Λ, Real.log J ^ b / 2 ≤ l ∧ l ≤ Real.log J ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hiEnd ((Real.log J)⁻¹ ^ 2) l ≤ lo ((Real.log J)⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        ExpSr (p := p) (A.res p) n ((Real.log J)⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').SmMod2 ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : MSS → ℤ), C * Real.log J ≤ z → z ≤ C₁ * J → MesUnif J z L →
        ∃ (y : A.M.F) (suppLeLog : Finset ℕ), A.IsFinGenerated y ∧ y.mom1 = 0 ∧
          y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * lo ((Real.log J)⁻¹ ^ 2) l * winMass ((Real.log J)⁻¹ ^ 2) * z +
            Real.log J ^ C ∧
          (suppLeLog.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ suppLeLog → ∀ (E : MSS → ZMod ((p : ℕ) ^ n)) (I : Finset MAI), LocU E →
            SampPart.IsSuppOn (Setoid.ker E) I → SampPart.IsSuppOn (Setoid.ker L) I →
            sz3 I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.reduceFil p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
              2 * (Real.log J)⁻¹ ^ 5
end APF.ResGeo
end
end

/- P.M13140 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal
namespace APF.Ultralimits.DepthAsymptotics
open ResGeo (coordIdx coordVar)
open OfDiscreteIco
variable {κ σ : Type} [Fintype κ] [Fintype σ] {Q : κ → σ → ℕ}
/-- 由整数约束推出所需的F存在。 -/
theorem flatLeCard (hQ : ∀ b α, 2 ≤ Q b α) (hc : ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α) (Q b' α))
    (idx : κ × σ ↪ ℕ) :
    ∃ F : MSS → σ → ℤ, Loc F ∧ (prodMes.map F = Measure.pi fun α => mesAux6 (∏ b, Q b α : ℕ)) ∧
      ∀ b α, ∀ ω ω' : MSS, ω (coordIdx (Q b α) (idx (b, α))) = ω' (coordIdx (Q b α) (idx (b, α))) →
        F ω α ≡ F ω' α [ZMOD Q b α] := by
  classical
  have : ∀ b α, NeZero (Q b α) := fun b α => ⟨by have := hQ b α; omega⟩
  have : ∀ α, NeZero (∏ b, Q b α) := fun α => ⟨Finset.prod_ne_zero_iff.2 fun b _ => NeZero.ne _⟩
  let evalLeN := fun α => ZMod.prodEquivPi (fun b => Q b α) (hc α)
  let comapFiniteIndex : (Σ _ : σ, κ) ↪ ℕ := ⟨fun p => idx (p.2, p.1), by
    rintro ⟨α, b⟩ ⟨α', b'⟩ h
    obtain ⟨rfl, rfl⟩ : b = b' ∧ α = α' := Prod.ext_iff.1 (idx.injective h)
    rfl⟩
  have hE := (coordGt3 (fun p : Σ _ : σ, κ => Q p.2 p.1) (fun p => hQ _ _) comapFiniteIndex).comp (ResGeo.uniqueSymmApply
    ((Equiv.piCurry fun α (b : κ) => ZMod (Q b α)).trans (Equiv.piCongrRight fun α => (evalLeN α).symm.toEquiv)))
  refine ⟨_, hE.1.comp fun x α => ((x α).val : ℤ), mes16 hE, fun b α ω ω' h => ?_⟩
  have hrootsAux_9 : ∀ x, (((ZMod.val x : ℕ) : ℤ) : ZMod (Q b α)) = evalLeN α x b := fun x => by
    rw [Int.cast_natCast, ZMod.natCast_val]
    exact ((ZMod.prodEquivPi_apply (fun b => Q b α) _ x b).trans (ZMod.castHom_apply _)).symm
  have key : ∀ ω : MSS, ((((evalLeN α).symm fun b => coordVar (Q b α) (idx (b, α)) ω).val : ℤ) : ZMod (Q b α)) =
      coordVar (Q b α) (idx (b, α)) ω := fun ω => by
    have := congrFun ((evalLeN α).apply_symm_apply fun b => coordVar (Q b α) (idx (b, α)) ω) b
    exact (hrootsAux_9 _).trans this
  refine (ZMod.intCast_eq_intCast_iff _ _ _).1 ((key ω).trans (Eq.trans ?_ (key ω').symm))
  simp only [coordVar, h]
/-- 用反证法证明所需的g存在。 -/
theorem exetaleChart {Z : σ → MSS → ℤ} (l : ∀ α, Loc (Z α)) (hQ : ∀ b α, 2 ≤ Q b α)
    (hc : ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α) (Q b' α)) (idx : κ × σ ↪ ℕ) :
    ∃ g : APF.Ultralimits.sgEquiv, ∀ b α, ∀ h : APF.Ultralimits.sgEquiv,
      (∀ ω, (g⁻¹ * h * g : APF.Ultralimits.sgEquiv).1 ω (coordIdx (Q b α) (idx (b, α))) = ω (coordIdx (Q b α) (idx (b, α)))) →
      prodMes.real {ω | ¬ Z α ω ≡ moveVar h (Z α) ω [ZMOD Q b α]} ≤
        2 * fderivEqAdd (prodMes.map fun ω α => Z α ω % (∏ b, Q b α : ℕ)) (Measure.pi fun α => mesAux6 (∏ b, Q b α : ℕ)) := by
  obtain ⟨F, lF, hF, hres⟩ := flatLeCard hQ hc idx
  have locAux_68 : Loc fun ω α => Z α ω % (∏ b, Q b α : ℕ) := (ResGeo.Loc.prodSubms l).comp fun x α => x α % (∏ b, Q b α : ℕ)
  obtain ⟨g, hg⟩ := realBd2 lF locAux_68
  rw [hF, absMesEq] at hg
  refine ⟨g, fun b α h hh => ?_⟩
  set suppLeLog : MSS → Prop := fun ω => moveVar g F ω ≠ fun α => Z α ω % (∏ b, Q b α : ℕ) with hUnivGtGood
  have hLocEq_21 : Loc suppLeLog := ((lF.locA g).evalEqZero locAux_68).comp fun v => v.1 ≠ v.2
  have hgood : ∀ ω, ¬ suppLeLog ω → F (g.1.symm ω) α ≡ Z α ω [ZMOD Q b α] := fun ω hω => by
    rw [show F (g.1.symm ω) α = _ from congrFun (not_not.1 hω) α]
    exact (Int.mod_modEq _ _).of_dvd
      (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem (fun b => Q b α) (Finset.mem_univ b)))
  have hsub : {ω | ¬ Z α ω ≡ moveVar h (Z α) ω [ZMOD Q b α]} ⊆ {ω | suppLeLog ω} ∪ {ω | moveVar h suppLeLog ω} := fun ω hω => by
    by_contra hcon
    obtain ⟨h₁, h₂⟩ := not_or.1 hcon
    refine hω ((hgood ω h₁).symm.trans ((hres b α _ _ ?_).trans (hgood _ h₂)))
    rw [← hh (g.1.symm (h.1.symm ω))]
    simp [Equiv.Perm.inv_def]
  have homMove : prodMes.real {ω | moveVar h suppLeLog ω} = prodMes.real {ω | suppLeLog ω} := ResGeo.locE2 h hLocEq_21
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [homMove, two_mul]
  exact add_le_add hg hg
/-- 由定义得所需的H存在。 -/
theorem projectiveVarietiesMemReal {R : UFTopUnif} {Z : σ → smVarieties} (l : ∀ α i, Loc (Z α i)) (Q : κ → σ → ℕ → ℕ)
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), (∀ b α, 2 ≤ Q b α i) ∧
      ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α i) (Q b' α i))
    (hu : R.MeasureUniformOnCond_3 Z fun α i => ∏ b, Q b α i) :
    ∃ H : κ → Set ProjVarsAux, UFTopUnif.ProjectiveVarietiesPairwiseCond H ∧ ∀ b, ∀ g ∈ H b, ∀ α, R.RealZMODCond (Q b α) (Z α) (g • Z α) := by
  classical
  obtain ⟨idx⟩ := nonempty_embedding_nat (κ × σ)
  let I : κ → ℕ → Finset MAI := fun b i => Finset.univ.image fun α => coordIdx (Q b α i) (idx (b, α))
  choose! g hg using fun i (hi : (∀ b α, 2 ≤ Q b α i) ∧
      ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α i) (Q b' α i)) =>
    exetaleChart (Q := fun b α => Q b α i) (fun α => l α i) hi.1 hi.2 idx
  refine ⟨_, ⟨g, I, fun i b b' hb => ?_, fun _ => rfl⟩, fun b h hh α => ?_⟩
  · refine Finset.disjoint_left.2 fun m hm hm' => ?_
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨α', -, e⟩ := Finset.mem_image.1 hm'
    exact hb (congrArg Prod.fst (idx.injective (congrArg Prod.snd e))).symm
  · refine (UFTopUnif.FilterRealCond.algMapA6 hu 2).mono' (Eventually.of_forall fun _ => measureReal_nonneg)
      (hQ.mono fun i hi => ?_)
    exact hg i hi b α (h i) fun ω => hh i ω _ (Finset.mem_image_of_mem _ (Finset.mem_univ α))
end APF.Ultralimits.DepthAsymptotics
end

/- P.M36651 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.AsymptoticsIsLittleOLogIdAtTop
open UFTopUnif
variable {R : UFTopUnif}
/-- 由comp推出Tendsto。 -/
theorem tendstoGtLog_16 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendstoFilter
/-- 清分母后证明Tendsto。 -/
theorem tendstoGtLog_18 (s k : ℝ) :
    Tendsto (fun i => (s * R.J i + k * Real.log (R.J i)) / R.J i) (R.U : Filter ℕ) (𝓝 s) := by
  have h := (tendstoGtLog_16 (R := R).const_mul k).const_add s
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [IdxDiscrete.valuePos_18] with i hJA
  field_simp
variable {A B : smVarieties} {x y : ℕ → ℝ}
end APF.Ultralimits.AsymptoticsIsLittleOLogIdAtTop
end

/- P.M21092 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology
open scoped NNReal BigOperators
namespace APF.Ultralimits
/-- 沿滤子验证R.MesUnif。 -/
theorem UFTopUnif.LocMeasureCond_2.monoOfForall {R : UFTopUnif} {σ : Type} [Fintype σ] {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) {α γ : σ}
    (hNeA : α ≠ γ) {u : unifOnA}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (z γ i) ≤ Real.exp (z α i)) :
    R.MesUnif (Z α + u • Z γ) (z α) := by
  refine (UFTopUnif.addGt_9 (h.addGtLog α) (V := Z ∘ fun _ : Unit => γ) (fun _ => h.1 γ) (h.measureGtMono α _ fun _ => hNeA.symm)
    (fun i v => u i * v ()) ⟨1, ?_⟩).1
  refine UFTopUnif.FilterRealCond.mono' (h.addGtLog γ).finEqRk (.of_forall fun _ => MeasureTheory.measureReal_nonneg) ?_
  filter_upwards [hu, UFTopUnif.tendstoFilter.eventually_gt_atTop 0] with i hi hJA
  refine MeasureTheory.measureReal_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq, ← not_le] at hω ⊢
  refine fun small => hω ?_
  rw [Int.cast_mul, abs_mul, one_mul, le_div_iff₀' hJA, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_left small (by positivity)).trans hi
namespace LocalGeometry
variable {R : UFTopUnif} (W : LocalGeometry R) {𝔭 : valSr} {σ τ : Type} [Fintype σ] [Fintype τ] {Z Z' : σ → smVarieties}
/-- 要求和式的上界。 -/
def HZCond (𝔭 : valSr) (x z : W.X) : Prop := ∀ p, W.limTop 𝔭 x p + W.limTop 𝔭 z p ≤ W.limTop 𝔭 ((APF.Ultralimits.MetricCone.box (x) (z))) p
/-- 由多项式不等式推出W.contEqFderiv的上界。 -/
theorem powBoundAux_572 (hWeightedHomogeneousComponent : 𝔭.SrLam R) {x z : W.X} {ς : ℝ≥0} (renaming10 : 0 < ς) (h : W.HZCond 𝔭 x (ς • z)) :
    W.contEqFderiv 𝔭 z x ≤ ς * (radius z ^ 2 / 2) := by
  have col := h (W.ν 𝔭 x)
  have self := W.powEq_77 hWeightedHomogeneousComponent 1 x
  have evalBd := W.lamLeDist hWeightedHomogeneousComponent ((APF.Ultralimits.MetricCone.box (x) (ς • z))) (W.ν 𝔭 x) (W.ν 𝔭 0)
  have norm := MetricCone.hMatrixEq x (ς • z)
  rw [one_smul, NNReal.coe_one, one_mul] at self
  rw [W.valueEqZero_54 _ _ hWeightedHomogeneousComponent, W.hDistEq_3 _ _ hWeightedHomogeneousComponent] at evalBd
  rw [← MetricCone.powEqRk, ← MetricCone.powEqRk, ← MetricCone.powEqRk, MetricCone.val3, MetricCone.matrixEq_90] at norm
  rw [W.natAbsEqMul _ _ _ _ hWeightedHomogeneousComponent, self] at col
  refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 renaming10)
  rw [contEqFderiv]
  nlinarith [sq_nonneg (radius ((APF.Ultralimits.MetricCone.box (x) (ς • z))) - radius x)]
/-- 由limTop推出W.HZCond。 -/
theorem continuousContinuousId (hWeightedHomogeneousComponent : 𝔭.SrLam R) (hZImpl : GradedFam R Z) {T : Set (σ × Fin R.n → ℝ≥0)} (hT : Dense T)
    (h : ∀ a ∈ T, ∀ b ∈ T, W.HZCond 𝔭 (W.K Z a) (W.K Z b)) (a b) : W.HZCond 𝔭 (W.K Z a) (W.K Z b) := fun p => by
  have limTop : Continuous fun x => W.limTop 𝔭 x p := (W.contGt3 hWeightedHomogeneousComponent).comp (continuous_id.prodMk continuous_const)
  have fst := (W.continuousAux_12 hZImpl).comp (continuous_fst (Y := σ × Fin R.n → ℝ≥0))
  have snd := (W.continuousAux_12 hZImpl).comp (continuous_snd (X := σ × Fin R.n → ℝ≥0))
  refine closure_minimal ?_
    (isClosed_le ((limTop.comp fst).add (limTop.comp snd)) (limTop.comp (MetricCone.contGt.comp (fst.prodMk snd))))
    (hT.prod hT (a, b))
  exact fun c hc => h c.1 hc.1 c.2 hc.2 p
/-- 改写后证明Set.range。 -/
theorem rangeAux_36 (hWeightedHomogeneousComponent : 𝔭.SrLam R) (hZImpl : GradedFam R Z) (h : ∀ a b, W.HZCond 𝔭 (W.K Z a) (W.K Z b)) :
    W.ScalarColumnImageDepCond 𝔭 (Set.range (W.K Z)) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  refine le_antisymm ?_ (W.valueNonneg_101 hWeightedHomogeneousComponent _ _)
  have lim : Tendsto (fun ς : ℝ≥0 => (ς : ℝ) * (radius (W.K Z b) ^ 2 / 2)) (𝓝[>] 0) (𝓝 0) :=
    ((NNReal.continuous_coe.mul continuous_const).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun ς renaming10 => W.powBoundAux_572 hWeightedHomogeneousComponent renaming10 ?_)
  rw [← W.combEqFamEq hZImpl]
  exact h _ _
/-- 改写后证明Set.range。 -/
theorem rangeAux_61 (hWeightedHomogeneousComponent : 𝔭.SrLam R) {g : ProjVarsAux} (hg : ∀ a, g • W.K Z a = W.K Z' a)
    (h : W.ScalarColumnImageDepCond 𝔭 (Set.range (W.K Z))) : W.ScalarColumnImageDepCond 𝔭 (Set.range (W.K Z')) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [← hg, ← hg, W.subgroupEquivMatrixEqEq hWeightedHomogeneousComponent]
  exact h _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
/-- 化简后证明Set.range。 -/
theorem rangeAux_37 (hZImpl : GradedFam R Z) (e : τ ≃ σ) (h : W.ScalarColumnImageDepCond 𝔭 (Set.range (W.K Z))) :
    W.ScalarColumnImageDepCond 𝔭 (Set.range (W.K (Z ∘ e))) := by
  have sub : Set.range (W.K (Z ∘ e)) ⊆ Set.range (W.K Z) := by
    rintro _ ⟨a, rfl⟩
    exact ⟨fun p => a (e.symm p.1, p.2), by simpa using (W.toEmbeddingAbsurdGt hZImpl e fun p => a (e.symm p.1, p.2)).symm⟩
  exact fun x hx z hz => h x (sub hx) z (sub hz)
/-- 由hg推出Set.range。 -/
theorem rangeAux_48 (hWeightedHomogeneousComponent : 𝔭.SrLam R) {z} (hZImpl : R.LocMeasureCond_2 Z z) (hZ' : R.LocMeasureCond_2 Z' z)
    (h : W.ScalarColumnImageDepCond 𝔭 (Set.range (W.K Z))) : W.ScalarColumnImageDepCond 𝔭 (Set.range (W.K Z')) := by
  obtain ⟨g, hg⟩ := W.fderivE hZImpl.1 hZ'.1 (hZImpl.monoNonneg hZ')
  exact W.rangeAux_61 hWeightedHomogeneousComponent (hg (fun α _ v => v α) fun α => ⟨_, hZImpl.addGtLog α⟩) h
/-- 逐点验证GradedFam。 -/
theorem famAux_22 {Z : Fin 2 → smVarieties} {z} (hZImpl : R.LocMeasureCond_2 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) : GradedFam R ![Z 0 + Z 1, Z 0] := by
  have size : R.MesUnif (Z 0 + (1 : unifOnA) • Z 1) (z 0) := hZImpl.monoOfForall zero_ne_one (by simpa using hz)
  have mvPDvdEval := (GradedFam.famAux_2 hZImpl).mvPDvdEval (α := 1) (γ := 0) one_ne_zero (β := 1) (χ := 1) (UFTopUnif.cGt 1)
    (.of_forall fun _ => one_ne_zero) ⟨z 0, by rwa [add_comm, one_smul _ (Z 0)]⟩
  convert mvPDvdEval.comp (Equiv.swap 0 1).toEmbedding using 1
  funext α
  fin_cases α <;> simp [add_comm]
/-- 逐点验证Set.range。 -/
theorem rangeAux_46 (hWeightedHomogeneousComponent : 𝔭.SrLam R) {Z Z' : Fin 2 → smVarieties} {z} (hZImpl : R.LocMeasureCond_2 Z z) (hZ' : R.LocMeasureCond_2 Z' z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i))
    (h : W.ScalarColumnImageDepCond 𝔭 (Set.range (W.K ![Z 0 + Z 1, Z 0]))) : W.ScalarColumnImageDepCond 𝔭 (Set.range (W.K ![Z' 0 + Z' 1, Z' 0])) := by
  obtain ⟨g, hg⟩ := W.fderivE hZImpl.1 hZ'.1 (hZImpl.monoNonneg hZ')
  have form : ∀ Y : Fin 2 → smVarieties, (fun γ i ω => ![fun _ v => v 0 + v 1, fun _ (v : Fin 2 → ℤ) => v 0] γ i
      fun α => Y α i ω) = ![Y 0 + Y 1, Y 0] := fun Y => by
    funext γ
    fin_cases γ <;> rfl
  have move := hg ![fun _ v => v 0 + v 1, fun _ v => v 0] (by
    simpa only [fun γ => congrFun (form Z) γ] using (famAux_22 hZImpl hz).1)
  rw [form, form] at move
  exact W.rangeAux_61 hWeightedHomogeneousComponent move h
section Step
variable [DecidableEq σ] [DecidableEq τ] {α γ : σ} {u : unifOnA}
/-- 要求和式恒等式。 -/
def UpdateCond_3 (𝔭 : valSr) (u : unifOnA) (Z : σ → smVarieties) (α γ : σ) : Prop :=
  ∀ a, SubMem (fun j => a (α, j)) (fun j => a (γ, j)) →
    W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)
/-- 化简后证明GradedFam。 -/
theorem GradedFam.famUpdate (hZImpl : GradedFam R Z) (hNeA : α ≠ γ) (hs : ∃ y, R.MesUnif (Z α + u • Z γ) y) :
    GradedFam R (Function.update Z α (Z α + u • Z γ)) := by
  simpa only [one_smul] using hZImpl.mvPDvdEval hNeA (β := 1) (χ := u) (UFTopUnif.cGt 1) (.of_forall fun _ => one_ne_zero)
    (by simpa only [one_smul] using hs)
omit [DecidableEq σ] in
/-- 改写后证明radius恒等式。 -/
theorem sqEqSqDistNonnegEq (hZImpl : GradedFam R Z) (hZ' : GradedFam R Z') (a) : radius (W.K Z' a) = radius (W.K Z a) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricCone.powEqRk, MetricCone.powEqRk, W.matrixEqMin hZImpl, W.matrixEqMin hZ']
/-- 由ha推出W.UpdateCond_3。 -/
theorem updateCond_3 (hWeightedHomogeneousComponent : 𝔭.SrLam R) (hZImpl : GradedFam R Z) (hNeA : α ≠ γ) (hs : ∃ y, R.MesUnif (Z α + u • Z γ) y)
    {T : Set (σ × Fin R.n → ℝ≥0)} (hT : {a | SubMem (fun j => a (α, j)) fun j => a (γ, j)} ⊆ closure T)
    (h : ∀ a ∈ T, W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)) :
    W.UpdateCond_3 𝔭 u Z α γ := fun _ ha => by
  have ν : Continuous (W.ν 𝔭) := (LipschitzWith.mk_one fun x y => W.hDistBound 𝔭 x y hWeightedHomogeneousComponent).continuous
  refine closure_minimal ?_
    (isClosed_eq (ν.comp (W.continuousAux_12 (hZImpl.famUpdate hNeA hs))) (ν.comp (W.continuousAux_12 hZImpl))) (hT ha)
  exact fun a ha => h a ha
/-- 改写后证明W.UpdateCond_3。 -/
theorem updateCond (hZImpl : GradedFam R Z) (e : τ ≃ σ) {α γ : τ} (hNeA : α ≠ γ)
    (hs : ∃ y, R.MesUnif (Z (e α) + u • Z (e γ)) y) (h : W.UpdateCond_3 𝔭 u Z (e α) (e γ)) :
    W.UpdateCond_3 𝔭 u (Z ∘ e) α γ := fun a ha => by
  have step := h (fun p => a (e.symm p.1, p.2)) (by simpa using ha)
  rw [← W.toEmbeddingAbsurdGt hZImpl e, ← W.toEmbeddingAbsurdGt (hZImpl.famUpdate (e.injective.ne hNeA) hs) e,
    Function.update_comp_eq_of_injective _ e.injective] at step
  simpa using step
/-- 分情形证明W.UpdateCond_3。 -/
theorem updateCond_2 (hWeightedHomogeneousComponent : 𝔭.SrLam R) {z} (hZImpl : R.LocMeasureCond_2 Z z) (hZ' : R.LocMeasureCond_2 Z' z) (hNeA : α ≠ γ)
    (hs : ∃ y, R.MesUnif (Z α + u • Z γ) y) (h : W.UpdateCond_3 𝔭 u Z α γ) : W.UpdateCond_3 𝔭 u Z' α γ := fun a ha => by
  obtain ⟨g, hg⟩ := W.fderivE hZImpl.1 hZ'.1 (hZImpl.monoNonneg hZ')
  have form : ∀ Y : σ → smVarieties, (fun δ i ω => (fun δ i (v : σ → ℤ) => if δ = α then v α + u i * v γ else v δ) δ i
      fun β => Y β i ω) = Function.update Y α (Y α + u • Y γ) := fun Y => by
    funext δ i ω
    by_cases hδ : δ = α <;> simp [hδ]
  have move := hg (fun δ i v => if δ = α then v α + u i * v γ else v δ) (by
    simpa only [← form Z] using ((GradedFam.famAux_2 hZImpl).famUpdate hNeA hs).1) a
  have statement_eq_proof_type : g • W.K Z a = W.K Z' a := hg (fun δ _ v => v δ) (fun δ => ⟨_, hZImpl.addGtLog δ⟩) a
  rw [form, form] at move
  rw [← move, ← statement_eq_proof_type, W.subgroupEquiv_5 _ _ _ hWeightedHomogeneousComponent, W.subgroupEquiv_5 _ _ _ hWeightedHomogeneousComponent, h a ha]
end Step
/-- 由多项式不等式推出幂的上界。 -/
theorem powBoundAux_276 (hWeightedHomogeneousComponent : 𝔭.SrLam R) {z₀ logDetEqMax x₀ xs c : W.X} {e : ℝ} (hn : radius logDetEqMax = radius z₀) (hx : radius x₀ ≤ radius z₀)
    (h₀ : dist x₀ z₀ ≤ e) (hs : dist xs logDetEqMax ≤ e) (hc : dist z₀ c ≤ e) (hcnAux : radius c ≤ radius z₀)
    (h : radius x₀ ^ 2 - dist c x₀ * radius x₀ ≤ W.limTop 𝔭 xs (W.ν 𝔭 c)) :
    radius z₀ ^ 2 - 6 * e * radius z₀ ≤ W.limTop 𝔭 logDetEqMax (W.ν 𝔭 z₀) := by
  have he : 0 ≤ e := dist_nonneg.trans hc
  have hz : 0 ≤ radius z₀ := dist_nonneg
  have low : radius z₀ - e ≤ radius x₀ := by
    linarith [dist_triangle_left z₀ 0 x₀]
  have opTgt : dist c x₀ * radius x₀ ≤ 2 * e * radius z₀ :=
    mul_le_mul (by linarith [dist_triangle_left c x₀ z₀, dist_comm x₀ z₀]) hx dist_nonneg (by positivity)
  have hHZ_2 := W.subLeDist_12 hWeightedHomogeneousComponent xs logDetEqMax (W.ν 𝔭 c)
  have point := W.lamLeDist hWeightedHomogeneousComponent logDetEqMax (W.ν 𝔭 c) (W.ν 𝔭 z₀)
  rw [W.hDistEq_3 _ _ hWeightedHomogeneousComponent] at hHZ_2
  rw [hn] at point
  have e₁ : dist xs logDetEqMax * radius c ≤ e * radius z₀ := mul_le_mul hs hcnAux dist_nonneg he
  have e₂ : radius z₀ * dist (W.ν 𝔭 c) (W.ν 𝔭 z₀) ≤ radius z₀ * e :=
    mul_le_mul_of_nonneg_left ((W.hDistBound 𝔭 c z₀ hWeightedHomogeneousComponent).trans ((dist_comm c z₀).trans_le hc)) hz
  nlinarith [sq_nonneg (radius x₀ - radius z₀), mul_le_mul_of_nonneg_left low hz]
end LocalGeometry
end APF.Ultralimits
end

/- P.M01521 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology
namespace APF.Ultralimits
namespace UFTopUnif
variable {R : UFTopUnif} {Q Q' : (ℕ → ℕ) → Prop}
/-- 要求所需的A存在。 -/
def FilterCond (R : UFTopUnif) (Q : (ℕ → ℕ) → Prop) : Prop :=
  ∃ A ∈ R.algMapGt, ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), (i, P i) ∈ A) → Q P
namespace FilterCond
/-- 由h.imp推出R.FilterCond。 -/
theorem mono (h : R.FilterCond Q) (imp : ∀ P, Q P → Q' P) : R.FilterCond Q' :=
  h.imp fun _ hA => ⟨hA.1, fun P hP => imp P (hA.2 P hP)⟩
/-- 由hA推出R.FilterCond等条件同时成立。 -/
theorem depGt (h : R.FilterCond Q) (h' : R.FilterCond Q') : R.FilterCond fun P => Q P ∧ Q' P := by
  obtain ⟨A, hA, h⟩ := h
  obtain ⟨A', hA', h'⟩ := h'
  exact ⟨A ∩ A', inter_mem hA hA', fun P hP => ⟨h P (hP.mono fun _ => And.left), h' P (hP.mono fun _ => And.right)⟩⟩
/-- 由Set.univ推出R.FilterCond。 -/
theorem filterH (h : ∀ P, Q P) : R.FilterCond Q := ⟨Set.univ, univ_mem, fun P _ => h P⟩
/-- 分情形证明该结论。 -/
theorem instMaxAux {p : Prop} (h : p → R.FilterCond Q) : R.FilterCond fun P => p → Q P := by
  by_cases hp : p
  · exact (h hp).mono fun _ hQ _ => hQ
  · exact filterH fun _ hp' => absurd hp' hp
/-- 沿滤子验证R.FilterCond。 -/
theorem all {ι : Type*} [Countable ι] {Q : ι → (ℕ → ℕ) → Prop} (h : ∀ t, R.FilterCond (Q t)) :
    R.FilterCond fun P => ∀ t, Q t P := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact filterH fun _ => isEmptyElim
  obtain ⟨item, gEqInl⟩ := exists_surjective_nat ι
  choose A hA hQ using h
  obtain ⟨𝒢, -, algMapGt, sub⟩ := R.filterMembership_3 (fun m => A (item m)) fun m => hA _
  refine ⟨_, algMapGt, fun P hP t => ?_⟩
  obtain ⟨m, rfl⟩ := gEqInl t
  refine hQ _ P ?_
  filter_upwards [hP, sub m] with i hi hm using hm _ hi
/-- 由hs.to_subtype推出属于给定集合。 -/
theorem tailGt {ι : Type*} {s : Set ι} (hs : s.Countable) {Q : ι → (ℕ → ℕ) → Prop} (h : ∀ t ∈ s, R.FilterCond (Q t)) :
    R.FilterCond fun P => ∀ t ∈ s, Q t P :=
  have := hs.to_subtype
  (all fun t : s => h t t.2).mono fun _ hP t ht => hP ⟨t, ht⟩
/-- 沿滤子验证所需的ℕ存在。 -/
theorem jLeRk (h : R.FilterCond Q) : ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.subA i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.algMapGt ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) → Q P := by
  obtain ⟨A, hA, hQ⟩ := h
  obtain ⟨𝒢, subA, algMapGt, sub⟩ := R.filterMembership_3 (fun _ => A) fun _ => hA
  refine ⟨𝒢, subA, algMapGt, fun P hP => hQ P ?_⟩
  filter_upwards [hP, sub 0] with i hi hm using hm _ hi
end FilterCond
/-- 用外延性验证所需的ℕ存在。 -/
theorem primesEq {q : ℕ × Nat.Primes → Prop} (h : ∀ᶠ p in R.filterPrimes, q p) : R.FilterCond fun P =>
    ∃ ℓ : ℕ → Nat.Primes, ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i ∧ q (i, ℓ i) := by
  refine ⟨_, (R.filterPrimesIffPrime.1 h).and R.aMembershipEventuallyMem, fun P hP => ?_⟩
  have pick : ∀ i, ∃ ℓ : Nat.Primes, (P i).Prime → P i = ℓ := fun i =>
    if hp : (P i).Prime then ⟨⟨P i, hp⟩, fun _ => rfl⟩ else ⟨⟨2, Nat.prime_two⟩, fun h => absurd h hp⟩
  choose ℓ hℓ using pick
  refine ⟨ℓ, ?_⟩
  filter_upwards [hP, tendstoFilter.eventually_ge_atTop 1] with i hi hJA
  have prime : (P i).Prime := (R.prLePow hi.2 hJA).1
  exact ⟨hℓ i prime, (Subtype.ext (hℓ i prime) : ⟨P i, prime⟩ = ℓ i) ▸ hi.1 prime⟩
/-- 验证属于R.subA。 -/
theorem filterCondGtFilter : R.FilterCond fun P => ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i := ⟨_, R.aMembershipEventuallyMem, fun _ h => h⟩
/-- 由线性关系推出valSr.fin。 -/
theorem finAux_4 {P : ℕ → ℕ} (h : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) : (valSr.fin P).SrLam R := by
  have hJA := tendstoFilter (R := R).eventually_ge_atTop 1
  refine ⟨?_, ⟨11, ?_⟩, fun _ e => by cases e⟩
  · filter_upwards [h, hJA] with i hi hJA using (R.prLePow hi hJA).1.two_le
  · filter_upwards [h, hJA] with i hi hJA
    have e : R.J i + 1 ≤ Real.exp (R.J i) := Real.add_one_le_exp _
    simp only [valSr.u, coeffEqSupp, Int.cast_natCast, Nat.abs_cast]
    calc (P i : ℝ) ≤ 2 * R.J i ^ 10 := (R.prLePow hi hJA).2.2.1
      _ ≤ Real.exp (R.J i) * Real.exp (R.J i) ^ 10 := by gcongr <;> linarith
      _ = Real.exp (11 * R.J i) := by
        rw [← pow_succ', ← Real.exp_nat_mul]
        norm_num
/-- 由mono推出R.FilterCond。 -/
theorem filterCondGtFin : R.FilterCond fun P => (valSr.fin P).SrLam R := filterCondGtFilter.mono fun _ => finAux_4
end UFTopUnif
end APF.Ultralimits
end

/- P.M94441 -/
/- 分析整数随机变量在平移和取模下的分布。 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits
/-- 要求LocMes。 -/
def SubmCond_46 : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → sm16) (z : σ → ℝ) (π : ℝ),
  LocMes Z z π → ∀ e : τ ↪ σ, LocMes (Z ∘ e) (z ∘ e) π
/-- 要求SizedCore。 -/
def SubmSizedCond_3 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → sm16) (z : σ → ℝ) (π : ℝ),
  LocMes Z z π → ∀ α, SizedCore (Z α) (z α) π
/-- 要求LocMes。 -/
def SubmSubgroupEquivCond_9 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → sm16) (z : σ → ℝ) (π : ℝ),
  LocMes Z z π → ∀ g : APF.Ultralimits.sgEquiv, LocMes (submAux_21 g Z) z π
/-- 要求LocMes。 -/
def SubmLocCond_6 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → sm16) (z : σ → ℝ) (π π' : ℝ),
  LocMes Z z π → (∀ α, Loc (Z' α)) → saMvP Z Z' π' → LocMes Z' z (π + π')
/-- 要求saMvP。 -/
def SubmCond_30 : Prop := ∀ {σ τ : Type} [Fintype σ] (Z Z' : σ → sm16) (π : ℝ), saMvP Z Z' π →
  ∀ f : τ → (σ → ℤ) → ℤ, saMvP (fun β ω => f β fun α => Z α ω) (fun β ω => f β fun α => Z' α ω) π
/-- 要求指数的上界。 -/
def SubmSizedCond_2 : Prop := ∀ (X : sm16) (x π : ℝ), SizedCore X x π →
    eventProb (fun ω => Real.exp x < |(X ω : ℝ)|) ≤ π
/-- 要求LocMes。 -/
def SubmDependsOnCond_2 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (z : σ → ℝ) (π : ℝ),
    LocMes Z z π →
  ∀ (α : σ) (f : (σ → ℤ) → ℤ), DependsOn f ({α}ᶜ : Set σ) → ∀ N : ℝ,
    (∀ v : σ → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) → |(f v : ℝ)| ≤ N) →
    LocMes (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) z (π + 2 * N / Real.exp (z α))
/-- 要求所需的V存在。 -/
def SubmDisjointCond : Prop := ∀ {τ : Type} [Fintype τ] (I : Finset MAI) (w : τ → ℝ),
  ∃ (V : τ → sm16) (I' : Finset MAI), Disjoint I I' ∧ DependsMes V w I'
/-- 要求LocMes。 -/
def SubmDisjointCond_2 : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → sm16) (z : σ → ℝ) (π π' : ℝ)
  (V Y : τ → sm16) (w N : τ → ℝ) (I I' : Finset MAI),
  DependsMes V w I' → Disjoint I I' → (∀ β, DependsOn (Y β) (I : Set MAI)) →
      (∀ α, DependsOn (Z α) (I : Set MAI)) →
  LocMes Z z π → (∀ β, 0 ≤ N β) → eventProb (fun ω => ∃ β, N β < |(Y β ω : ℝ)|) ≤ π' →
  LocMes (Sum.elim Z fun β ω => V β ω + Y β ω) (Sum.elim z w) (π + π' + ∑ β, 2 * N β / Real.exp (w β))
/-- 要求所需的g存在。 -/
def SubmDependsOnCond_4 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → sm16) (I : Finset MAI) (π : ℝ),
  (∀ α, DependsOn (Z α) (I : Set MAI)) → (∀ α, DependsOn (Z' α) (I : Set MAI)) →
      fderivEqAdd (castGtNeSec Z) (castGtNeSec Z') ≤ π →
  ∃ g : APF.Ultralimits.sgEquiv, Renaming g.1 I ∧ saMvP (submAux_21 g Z) Z' π
/-- 要求所需的g存在。 -/
def SubmLocCond_5 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → sm16) (π : ℝ),
  (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → fderivEqAdd (castGtNeSec Z) (castGtNeSec Z') ≤ π → ∃ g : APF.Ultralimits.sgEquiv, saMvP (submAux_21 g Z) Z' π
/-- 要求所需的g存在。 -/
def SubmSizedCond : Prop := ∀ (X : sm16) (x π : ℝ), SizedCore X x π → 0 ≤ x →
  ∃ g : APF.Ultralimits.sgEquiv, eventProb (fun ω => moveVar g (ResGeo.sm60 x 0) ω ≠ X ω) ≤ π
/-- 要求MesEquiv。 -/
def SubmExpCond : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → sm16) (z : σ → ℝ) (π : ℝ), LocMes Z z π →
  ∀ Q : σ → ℕ, (∀ α, 1 ≤ Q α) → MesEquiv Z Q (π + ∑ α, if Q α =
      1 then 0 else 2 * (Q α : ℝ) / Real.exp (z α))
/-- 要求所需的E存在。 -/
def NeZeroSubmCond_6 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16)
    (π : ℝ),
  (∀ α, Loc (Z α)) → MesEquiv Z (fun _ => q) π → ∃ E, ZModCond q Z E π
/-- 要求所需的E存在。 -/
def NeZeroSubmCond_12 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16)
    (I K : Finset MAI) (π : ℝ),
  (∀ α, DependsOn (Z α) (I : Set MAI)) → MesEquiv Z (fun _ => q) π →
  ∃ (E : σ → MSS → ZMod q) (I' : Finset MAI), Disjoint K I' ∧
      (∀ α, DependsOn (E α) ((I : Set MAI) ∪ I')) ∧ ZModCond q Z E π
/-- 要求ZModCond。 -/
def NeZeroSubmCond_4 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z Z' : σ → sm16)
    (E : σ → MSS → ZMod q)
  (p π : ℝ), ZModCond q Z E p → saMvP Z Z' π → ZModCond q Z' E (p + π)
/-- 要求ZModCond。 -/
def NeZeroSubmCond_7 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16)
    (E : σ → MSS → ZMod q) (p : ℝ),
  ZModCond q Z E p → (∀ α, Loc (Z α)) → ∀ g : APF.Ultralimits.sgEquiv, ZModCond q (submAux_21 g Z) (fun α => moveVar g (E α)) p
/-- 要求ZModCond。 -/
def NeZeroSubmCond_8 : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (q : ℕ)
    [NeZero q]
  (Z : σ → sm16) (E : σ → MSS → ZMod q) (p : ℝ) (Y : τ → sm16) (Φ : (σ → ZMod q) →+ (τ → ZMod q)),
  ZModCond q Z E p → Function.Surjective Φ →
      (∀ ω, Φ (fun α => (Z α ω : ZMod q)) = fun β => (Y β ω : ZMod q)) →
  ZModCond q Y (fun β ω => Φ (fun α => E α ω) β) p
/-- 要求ZModCond。 -/
def NeZeroSubmCond_5 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16)
    (E : σ → MSS → ZMod q) (p : ℝ)
  (α γ : σ) (β χ : ℤ), ZModCond q Z E p → α ≠ γ → IsUnit (β : ZMod q) →
  ZModCond q (sm42 Z α γ β χ) (Function.update E α fun ω =>
      (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) p
/-- 要求所需的E存在。 -/
def NeZeroSubmCond_10 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16)
    (E' : σ → MSS → ZMod q) (p : ℝ)
  (α γ : σ) (β χ : ℤ), α ≠ γ → IsUnit (β : ZMod q) → ZModCond q (sm42 Z α γ β χ) E' p →
  ∃ E, ZModCond q Z E p ∧ E' = Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω
/-- 要求差的上界。 -/
def NeZeroSubmCond_9 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16)
    (E E' : σ → MSS → ZMod q)
  (p p' : ℝ), ZModCond q Z E p → ZModCond q Z E' p' → p + p' ≤ 1 / 2 → ∀ α,
  ResGeo.H (fun ω => E α ω - E' α ω) ≤ Real.binEntropy (p + p') + (p + p') * Real.log q
/-- 要求saMvP。 -/
def SubmCond_29 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → sm16) (π : ℝ), saMvP Z Z' π → saMvP Z' Z π
/-- 要求saMvP。 -/
def ZSubmCond : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' Z'' : σ → sm16) (π π' : ℝ), saMvP Z Z' π →
    saMvP Z' Z'' π' → saMvP Z Z'' (π + π')
/-- 要求ZModCond。 -/
def NeZeroSubmCond_2 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16)
    (E : σ → MSS → ZMod q) (p p' : ℝ),
  ZModCond q Z E p → p ≤ p' → ZModCond q Z E p'
/-- 要求ZModCond。 -/
def NeZeroSubmCond_11 : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (q : ℕ)
    [NeZero q]
  (Z : σ → sm16) (E : σ → MSS → ZMod q) (p : ℝ), ZModCond q Z E p → ∀ e : τ ↪ σ,
      ZModCond q (Z ∘ e) (E ∘ e) p
/-- 要求saMvP。 -/
def SubmSubgroupEquivCond_8 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → sm16) (π : ℝ) (g : APF.Ultralimits.sgEquiv),
  (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → saMvP Z Z' π → saMvP (submAux_21 g Z) (submAux_21 g Z') π
/-- 要求乘积恒等式。 -/
def SubgroupEquivSubmCond_2 : Prop := ∀ {σ : Type} (g g' : sgEquiv) (Z : σ → sm16), submAux_21 (g * g') Z = submAux_21 g (submAux_21 g' Z)
/-- 要求LocMes。 -/
def SubmCond_55 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → sm16) (z : σ → ℝ) (π π' : ℝ), LocMes Z z π →
    π ≤ π' → LocMes Z z π'
/-- 要求LocMes。 -/
def SubmExpCond_3 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (z : σ → ℝ) (π : ℝ),
    LocMes Z z π →
  ∀ (α γ : σ), α ≠ γ → ∀ χ : ℤ, LocMes (sm42 Z α γ 1 χ) z (π + 2 * |(χ : ℝ)| * Real.exp (z γ - z α))
/-- 要求所需的g存在。 -/
def SubmSubgroupEquivCond_5 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → sm16) (z : σ → ℝ) (π π' : ℝ),
  LocMes Z z π → LocMes Z' z π' → ∃ g : APF.Ultralimits.sgEquiv, saMvP (submAux_21 g Z) Z' (π + π')
/-- 要求SubmCond_46等条件同时成立。 -/
def SubmCondZSubm : Prop :=
  SubmCond_46 ∧ SubmSizedCond_3 ∧ SubmSubgroupEquivCond_9 ∧ SubmLocCond_6 ∧ SubmCond_30 ∧ SubmSizedCond_2 ∧ SubmDependsOnCond_2 ∧ SubmDisjointCond ∧
      SubmDisjointCond_2 ∧ SubmSubgroupEquivCond_8 ∧ SubgroupEquivSubmCond_2 ∧
  SubmDependsOnCond_4 ∧ SubmLocCond_5 ∧ SubmSizedCond ∧ SubmExpCond ∧ NeZeroSubmCond_6 ∧ NeZeroSubmCond_12 ∧ NeZeroSubmCond_4 ∧ NeZeroSubmCond_7 ∧ NeZeroSubmCond_8 ∧
      NeZeroSubmCond_5 ∧
  NeZeroSubmCond_10 ∧ NeZeroSubmCond_9 ∧ SubmCond_29 ∧ ZSubmCond ∧ NeZeroSubmCond_2 ∧ NeZeroSubmCond_11 ∧ SubmCond_55 ∧ SubmExpCond_3 ∧ SubmSubgroupEquivCond_5
end Arithmetic.E
end
end

/- P.M51753 -/
/- 分析整数随机变量在平移和取模下的分布。 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E
/-- 改写后证明IsProbabilityMeasure。 -/
theorem isProbabilityMeasureAux_2 {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {g : α → β} (hg : Measurable g) :
    IsProbabilityMeasure (μ.map g) :=
  ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
/-- 由msGt2推出IsProbabilityMeasure。 -/
theorem isProbMeasAux3 {σ : Type} [Fintype σ] {Z : σ → sm16} (l : ∀ α, Loc (Z α)) :
    IsProbabilityMeasure (castGtNeSec Z) :=
  isProbabilityMeasureAux_2 (msGt2 l)
/-- 改写后证明SubmCond_46。 -/
theorem unfoldMeasure : SubmCond_46 := by
  intro σ τ _ _ Z z π h e
  refine ⟨fun b => h.1 (e b), ?_⟩
  have hl := msGt2 h.1
  have h1 : castGtNeSec (Z ∘ e) = (castGtNeSec Z).map (fun x b => x (e b)) := by
    unfold castGtNeSec
    rw [Measure.map_map Measurable.of_discrete hl]
    rfl
  have h2 : (Measure.pi fun b => mes4 ((z ∘ e) b)) =
      (Measure.pi fun α => mes4 (z α)).map (fun x b => x (e b)) :=
    (mes11 (fun α => mes4 (z α)) e).symm
  rw [h1, h2]
  have := isProbMeasAux3 h.1
  exact (ciSupLeApplyLe _ _ _).trans h.2
/-- 改写后证明SubmSizedCond_3。 -/
theorem unfoldMeasure_2 : SubmSizedCond_3 := by
  intro σ _ Z z π h α
  refine ⟨h.1 α, ?_⟩
  have hl := msGt2 h.1
  have h1 : prodMes.map (Z α) = (castGtNeSec Z).map (fun x => x α) := by
    unfold castGtNeSec
    rw [Measure.map_map Measurable.of_discrete hl]
    rfl
  have h2 : mes4 (z α) = (Measure.pi fun α => mes4 (z α)).map (fun x => x α) :=
    ((measurePreserving_eval (fun α => mes4 (z α)) α).map_eq).symm
  rw [h1, h2]
  have := isProbMeasAux3 h.1
  exact (ciSupLeApplyLe _ _ _).trans h.2
/-- 改写后证明该结论。 -/
theorem locSubm : SubmSubgroupEquivCond_9 := by
  intro σ _ Z z π h g
  refine ⟨fun α => (h.1 α).locA g, ?_⟩
  have e : castGtNeSec (submAux_21 g Z) = castGtNeSec Z := by
    have h' := Measure.map_map (μ := prodMes) (msGt2 h.1) (msSm g⁻¹)
    rw [mesEqInfPiEq] at h'
    exact h'.symm
  rw [e]
  exact h.2
/-- 用反证法证明SubmLocCond_6。 -/
theorem locProductSubms : SubmLocCond_6 := by
  intro σ _ Z Z' z π π' h l' hoff
  refine ⟨l', ?_⟩
  have := isProbMeasAux3 h.1
  have := isProbMeasAux3 l'
  have h1 : fderivEqAdd (castGtNeSec Z') (castGtNeSec Z) ≤ π' := by
    refine (realBd3 (ResGeo.Loc.prodSubms l') (ResGeo.Loc.prodSubms h.1)).trans (le_trans ?_ hoff)
    refine measureReal_mono (fun ω hω => ?_)
    by_contra hc
    simp only [Set.mem_setOf_eq, not_exists, not_not] at hc
    exact hω (funext fun α => (hc α).symm)
  have h2 := addBd17 (castGtNeSec Z') (castGtNeSec Z) (Measure.pi fun α => mes4 (z α))
  linarith [h.2]
end Arithmetic.E.inrE
end
end

/- P.M33282 -/
/- 分析整数随机变量在平移和取模下的分布。 -/
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits APF.Ultralimits.IdxDiscrete
/-- 逐点验证DependsOn。 -/
theorem dependsOnGtUniv {ρ : Type} {Z : ρ → sm16} {I : Finset MAI}
    (h : ∀ α, DependsOn (Z α) (I : Set MAI)) :
    DependsOn (fun ω α => Z α ω) (I : Set MAI) := by
  intro x y hxy
  exact funext fun α => h α hxy
/-- 由indepFunA推出prodMes.map恒等式。 -/
theorem prodEq_52 {Γ Δ : Type} [MeasurableSpace Γ] [MeasurableSpace Δ]
    [DiscreteMeasurableSpace Γ]
    [DiscreteMeasurableSpace Δ] [Countable Γ] [Countable Δ] {f : MSS → Γ} {g : MSS → Δ}
    {I I' : Finset MAI}
    (hf : DependsOn f (I : Set MAI)) (hg : DependsOn g (I' : Set MAI)) (hd : Disjoint I I') :
    prodMes.map (fun ω => (f ω, g ω)) = (prodMes.map f).prod (prodMes.map g) :=
  (indepFunA (APF.ResGeo.indepA hf hg hd)).map_prod_eq_prod_map_map
    (msA ⟨I, hf⟩).aemeasurable (msA ⟨I', hg⟩).aemeasurable
/-- 借助单调性证明和式的上界。 -/
theorem measureLeExp_8 {σ τ : Type} [Fintype σ] [Fintype τ] (IsIntegralSubgroupCond : MSS → σ → ℤ)
    (PosDefCond FinrankCondition : MSS → τ → ℤ) (w N : τ → ℝ)
    (locAux_68 : Loc IsIntegralSubgroupCond) (natural2 : Loc PosDefCond) (locFinrankCondition : Loc FinrankCondition) (hN : ∀ β, 0 ≤ N β)
    (hind : prodMes.map (fun ω => (FinrankCondition ω, (IsIntegralSubgroupCond ω, PosDefCond ω))) =
      (Measure.pi fun β => mes4 (w β)).prod (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω))) :
    fderivEqAdd (prodMes.map fun ω => (FinrankCondition ω + PosDefCond ω, (IsIntegralSubgroupCond ω, PosDefCond ω)))
             ((Measure.pi fun β => mes4 (w β)).prod (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω))) ≤
      (∑ β, 2 * N β / Real.exp (w β)) + prodMes.real {ω | ∃ β, N β < |(PosDefCond ω β : ℝ)|} := by
  have submoduleSubfield_3 : Loc fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω) := locAux_68.evalEqZero natural2
  have hLocEqSubmSubfield : Loc fun ω => (FinrankCondition ω, (IsIntegralSubgroupCond ω, PosDefCond ω)) := locFinrankCondition.evalEqZero submoduleSubfield_3
  have hm : (prodMes.map fun ω => (FinrankCondition ω + PosDefCond ω, (IsIntegralSubgroupCond ω, PosDefCond ω))) =
      ((Measure.pi fun β => mes4 (w β)).prod (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω))).map
        (fun c => (c.1 + c.2.2, c.2)) := by
    rw [← hind, Measure.map_map Measurable.of_discrete (msA hLocEqSubmSubfield)]
    rfl
  have hUnivGtGood : (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω)).real {v | ∃ β, N β < |(v.2 β : ℝ)|} =
      prodMes.real {ω | ∃ β, N β < |(PosDefCond ω β : ℝ)|} := by
    rw [map_measureReal_apply (msA submoduleSubfield_3) MeasurableSet.of_discrete]
    rfl
  rw [hm, ← hUnivGtGood]
  refine prodLeReal (Measure.pi fun β => mes4 (w β)) (Measure.pi fun β => mes4 (w β))
    (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω)) (fun v x => x + v.2) {v | ∃ β, N β < |(v.2 β : ℝ)|}
    (Finset.sum_nonneg fun β _ => by have := hN β; positivity) fun v hvAux => ?_
  have hv' : ∀ β, |(v.2 β : ℝ)| ≤ N β := fun β => not_lt.1 fun h => hvAux ⟨β, h⟩
  have e : (Measure.pi fun β => mes4 (w β)).map (fun x => x + v.2) =
      Measure.pi fun β => (mes4 (w β)).map (· + v.2 β) := by
    rw [← Measure.pi_map_pi (f := fun β (x : ℤ) => x + v.2 β) fun _ =>
        Measurable.of_discrete.aemeasurable]
    rfl
  rw [e]
  refine (mesLeSum _ _).trans (Finset.sum_le_sum fun β _ => (mesLeExp2 (w β) (v.2 β)).trans ?_)
  gcongr
  exact hv' β
/-- 逐点验证和式的上界。 -/
theorem elimLeExp_2 {σ τ : Type} [Fintype σ] [Fintype τ] (IsIntegralSubgroupCond : MSS → σ → ℤ)
    (PosDefCond FinrankCondition : MSS → τ → ℤ) (z : σ → ℝ)
    (w N : τ → ℝ) (π π' : ℝ) (locAux_68 : Loc IsIntegralSubgroupCond) (natural2 : Loc PosDefCond) (locFinrankCondition : Loc FinrankCondition) (hN : ∀ β, 0 ≤ N β)
    (hind : prodMes.map (fun ω => (FinrankCondition ω, (IsIntegralSubgroupCond ω, PosDefCond ω))) =
      (Measure.pi fun β => mes4 (w β)).prod (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω)))
    (hc : fderivEqAdd (prodMes.map IsIntegralSubgroupCond) (Measure.pi fun α => mes4 (z α)) ≤ π)
    (hUnivGtGood : prodMes.real {ω | ∃ β, N β < |(PosDefCond ω β : ℝ)|} ≤ π') :
    fderivEqAdd (prodMes.map fun ω i => Sum.elim (IsIntegralSubgroupCond ω) (FinrankCondition ω + PosDefCond ω) i)
             (Measure.pi fun i => mes4 (Sum.elim z w i)) ≤
      π + π' + ∑ β, 2 * N β / Real.exp (w β) := by
  have submoduleSubfield_3 : Loc fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω) := locAux_68.evalEqZero natural2
  have liftAux_8 : Loc fun ω => (FinrankCondition ω + PosDefCond ω, (IsIntegralSubgroupCond ω, PosDefCond ω)) :=
      (locFinrankCondition.evalEqZero submoduleSubfield_3).comp fun c => (c.1 + c.2.2, c.2)
  set P := Measure.pi fun β => mes4 (w β) with hP
  set g : (τ → ℤ) × ((σ → ℤ) × (τ → ℤ)) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.2.1 c.1 with hg
  set h : (σ → ℤ) × (τ → ℤ) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.1 c.2 with hh
  have h1 := measureLeExp_8 IsIntegralSubgroupCond PosDefCond FinrankCondition w N locAux_68 natural2 locFinrankCondition hN hind
  have h2 := ciSupLeApplyLe (prodMes.map fun ω => (FinrankCondition ω + PosDefCond ω, (IsIntegralSubgroupCond ω, PosDefCond ω)))
      (P.prod (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω))) g
  have e1 : (prodMes.map fun ω => (FinrankCondition ω + PosDefCond ω, (IsIntegralSubgroupCond ω, PosDefCond ω))).map g =
      prodMes.map fun ω i => Sum.elim (IsIntegralSubgroupCond ω) (FinrankCondition ω + PosDefCond ω) i := by
    rw [Measure.map_map Measurable.of_discrete (msA liftAux_8)]
    rfl
  have e2 : (P.prod (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω))).map g = ((prodMes.map IsIntegralSubgroupCond).prod P).map h := by
    calc (P.prod (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω))).map g
        = ((P.prod (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω))).map Prod.swap).map
            (fun c : ((σ → ℤ) × (τ → ℤ)) × (τ → ℤ) => Sum.elim c.1.1 c.2) := by
          rw [Measure.map_map Measurable.of_discrete measurable_swap]
          rfl
      _ = ((prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω)).prod P).map
            (fun c : ((σ → ℤ) × (τ → ℤ)) × (τ → ℤ) => Sum.elim c.1.1 c.2) := by
          rw [Measure.prod_swap]
      _ = (((prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω)).prod P).map (Prod.map Prod.fst id)).map h := by
          rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
          rfl
      _ = (((prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω)).map Prod.fst).prod (P.map id)).map h := by
          rw [Measure.map_prod_map _ _ Measurable.of_discrete measurable_id]
      _ = ((prodMes.map IsIntegralSubgroupCond).prod P).map h := by
          rw [Measure.map_id, Measure.map_map measurable_fst (msA submoduleSubfield_3)]
          rfl
  have e3A : Measure.pi (fun i => mes4 (Sum.elim z w i)) =
      ((Measure.pi fun α => mes4 (z α)).prod P).map h := by
    rw [hh, hP, ArHeights6.mesId15]
    congr 1
    funext i
    cases i <;> rfl
  have h3 := ciSupLeApplyLe ((prodMes.map IsIntegralSubgroupCond).prod P) ((Measure.pi fun α => mes4 (z α)).prod P) h
  have h4 := prodLeAdd (prodMes.map IsIntegralSubgroupCond) (Measure.pi fun α => mes4 (z α)) P P
  rw [valEqZero39, add_zero] at h4
  rw [e1, e2] at h2
  rw [e3A]
  have h5 := addBd17 (prodMes.map fun ω i => Sum.elim (IsIntegralSubgroupCond ω) (FinrankCondition ω + PosDefCond ω) i)
      (((prodMes.map IsIntegralSubgroupCond).prod P).map h)
    (((Measure.pi fun α => mes4 (z α)).prod P).map h)
  linarith
/-- 逐点验证SubmDisjointCond_2。 -/
theorem derivationDetLaw : SubmDisjointCond_2 := by
  intro σ τ _ _ Z z π π' V Y w N I I' hV hd hY hZImpl hc hN hUnivGtGood
  have der3 := dependsOnGtUniv hZImpl
  have detLaw := dependsOnGtUniv hY
  have mvPolyAux_44 := dependsOnGtUniv hV.1
  have dA : DependsOn (fun ω => ((fun α => Z α ω), fun β => Y β ω)) (I : Set MAI) := by
    intro x y hxy
    exact Prod.ext (der3 hxy) (detLaw hxy)
  have hind := prodEq_52 mvPolyAux_44 dA hd.symm
  have hVl : (prodMes.map fun ω β => V β ω) = Measure.pi fun β => mes4 (w β) := hV.2
  rw [hVl] at hind
  refine ⟨?_, ?_⟩
  · rintro (α | β)
    · exact hc.1 α
    · exact (ResGeo.Loc.evalEqZero ⟨I', hV.1 β⟩ ⟨I, hY β⟩).comp fun c => c.1 + c.2
  · have e : castGtNeSec (Sum.elim Z fun β ω => V β ω + Y β ω) =
        prodMes.map fun ω i => Sum.elim (fun α => Z α ω) ((fun β => V β ω) + fun β => Y β ω) i := by
      unfold castGtNeSec
      congr 1
      funext ω i
      cases i <;> rfl
    rw [e]
    exact elimLeExp_2 (fun ω α => Z α ω) (fun ω β => Y β ω) (fun ω β => V β ω) z w N π π'
        ⟨I, der3⟩ ⟨I, detLaw⟩
      ⟨I', mvPolyAux_44⟩ hN hind hc.2 hUnivGtGood
end Arithmetic.E.inrE
end
end

/- P.M46824 -/
/- 分析整数随机变量在平移和取模下的分布。 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E
namespace SubmZModCond_19
variable {σ : Type} [Fintype σ] [DecidableEq σ]
/-- 由Function.update构造updateAux_8。 -/
def updateAux_8 (α : σ) (f : (σ → ℤ) → ℤ) (v : σ → ℤ) : σ → ℤ := Function.update v α (v α + f v)
/-- 逐点定义zMod_72。 -/
def zMod_72 (α : σ) (x : σ → ℤ) : ℤ × ({b // b ≠ α} → ℤ) := (x α, fun b => x b)
/-- 按条件分段定义zMod41。 -/
def zMod41 (α : σ) (c : ℤ × ({b // b ≠ α} → ℤ)) : σ → ℤ :=
  fun β => if hβ : β = α then c.1 else c.2 ⟨β, hβ⟩
/-- 由c.1构造zMod_9。 -/
def zMod_9 (α : σ) (f : (σ → ℤ) → ℤ) (c : ℤ × ({b // b ≠ α} → ℤ)) : ℤ × ({b // b ≠ α} → ℤ) :=
  (c.1 + f (zMod41 α (0, c.2)), c.2)
/-- 分情形证明zMod41恒等式。 -/
theorem zModEqX_7 (α : σ) (x : σ → ℤ) : zMod41 α (zMod_72 α x) = x := by
  funext β
  by_cases hβ : β = α
  · subst hβ
    simp [zMod41, zMod_72]
  · simp [zMod41, zMod_72, hβ]
/-- 逐点验证zMod_72恒等式。 -/
theorem updateEqZMod (α : σ) (f : (σ → ℤ) → ℤ) (hf : DependsOn f ({α}ᶜ : Set σ)) (x : σ → ℤ) :
    zMod_72 α (updateAux_8 α f x) = zMod_9 α f (zMod_72 α x) := by
  refine Prod.ext ?_ ?_
  · show updateAux_8 α f x α = x α + f (zMod41 α (0, fun b => x b))
    rw [updateAux_8, Function.update_self]
    congr 1
    refine hf fun i hi => ?_
    have hi' : i ≠ α := by simpa using hi
    simp [zMod41, hi']
  · funext b
    show updateAux_8 α f x b = x b
    rw [updateAux_8, Function.update_of_ne b.2]
/-- 逐点验证fderivEqAdd的上界。 -/
theorem haveIIsProbabilityMeasureLe (α : σ) (μ ν : Measure (σ → ℤ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    fderivEqAdd μ ν ≤ fderivEqAdd (μ.map (zMod_72 α)) (ν.map (zMod_72 α)) := by
  haveI : IsProbabilityMeasure (μ.map (zMod_72 α)) :=
      isProbabilityMeasureAux_2 Measurable.of_discrete
  haveI : IsProbabilityMeasure (ν.map (zMod_72 α)) :=
      isProbabilityMeasureAux_2 Measurable.of_discrete
  have h := ciSupLeApplyLe (μ.map (zMod_72 α)) (ν.map (zMod_72 α)) (zMod41 α)
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h
  have e : zMod41 α ∘ zMod_72 α = id := funext fun x => zModEqX_7 α x
  rwa [e, Measure.map_id, Measure.map_id] at h
/-- 改写后证明Measure.pi恒等式。 -/
theorem measureEq_38 (z : σ → ℝ) (α : σ) :
    (Measure.pi fun β => mes4 (z β)).map (zMod_72 α) =
      (mes4 (z α)).prod (Measure.pi fun b : {b // b ≠ α} => mes4 (z b)) := by
  have h := ArHeights6.mes18 (fun β => mes4 (z β)) α
      (Subtype.val : {b // b ≠ α} → σ) fun b => b.2
  have h1 : (Measure.pi fun β => mes4 (z β)).map (fun x => x α) = mes4 (z α) :=
    (measurePreserving_eval (fun β => mes4 (z β)) α).map_eq
  have h2 : (Measure.pi fun β => mes4 (z β)).map (fun x (b : {b // b ≠ α}) => x b) =
      Measure.pi fun b : {b // b ≠ α} => mes4 (z b) :=
    ArHeights6.mes11 (fun β => mes4 (z β)) (Function.Embedding.subtype _)
  rw [h1, h2] at h
  exact h
/-- 用外延性验证指数为零。 -/
theorem measureEqZero_3 {τ : Type} [Fintype τ] (w : τ → ℝ) :
    (Measure.pi fun b => mes4 (w b)).real {v | ∃ b, Real.exp (w b) < |(v b : ℝ)|} = 0 := by
  have e : {v : τ → ℤ | ∃ b, Real.exp (w b) < |(v b : ℝ)|} =
      ⋃ b, Function.eval b ⁻¹' {x : ℤ | Real.exp (w b) < |(x : ℝ)|} := by
    ext v
    simp
  rw [measureReal_def, e, measure_iUnion_null fun b =>
    Measure.pi_eval_preimage_null (μ := fun b => mes4 (w b)) (ArHeights6.mesEqZero2 (w b))]
  simp
end SubmZModCond_19
open SubmZModCond_19
/-- 分情形证明SubmDependsOnCond_2。 -/
theorem inlInrAbsNonneg : SubmDependsOnCond_2 := by
  intro σ _ _ Z z π h α f hf N hN
  have hl := msGt2 h.1
  have inlInr : 0 ≤ N := (abs_nonneg _).trans (hN 0 fun β => by simp [(Real.exp_pos _).le])
  refine ⟨fun β => ?_, ?_⟩
  · by_cases hβ : β = α
    · rw [hβ, Function.update_self]
      exact (ResGeo.Loc.prodSubms h.1).comp fun v : σ → ℤ => v α + f v
    · rw [Function.update_of_ne hβ]
      exact h.1 β
  have hPowEqMatrix : castGtNeSec (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) =
      (castGtNeSec Z).map (updateAux_8 α f) := by
    unfold castGtNeSec
    rw [Measure.map_map Measurable.of_discrete hl]
    congr 1
    funext ω β
    by_cases hβ : β = α
    · subst hβ
      simp [updateAux_8]
    · simp [updateAux_8, Function.update_of_ne hβ]
  haveI : IsProbabilityMeasure (castGtNeSec Z) := isProbabilityMeasureAux_2 hl
  haveI : IsProbabilityMeasure ((castGtNeSec Z).map (updateAux_8 α f)) :=
    isProbabilityMeasureAux_2 Measurable.of_discrete
  haveI : IsProbabilityMeasure ((Measure.pi fun β => mes4 (z β)).map (updateAux_8 α f)) :=
    isProbabilityMeasureAux_2 Measurable.of_discrete
  rw [hPowEqMatrix]
  have h1 : fderivEqAdd ((castGtNeSec Z).map (updateAux_8 α f)) ((Measure.pi fun β => mes4 (z β)).map (updateAux_8 α f)) ≤ π :=
    (ciSupLeApplyLe _ _ _).trans h.2
  have h2 : fderivEqAdd ((Measure.pi fun β => mes4 (z β)).map (updateAux_8 α f))
      (Measure.pi fun β => mes4 (z β)) ≤
      2 * N / Real.exp (z α) := by
    refine (haveIIsProbabilityMeasureLe α _ _).trans ?_
    have e : ((Measure.pi fun β => mes4 (z β)).map (updateAux_8 α f)).map (zMod_72 α) =
        ((Measure.pi fun β => mes4 (z β)).map (zMod_72 α)).map (zMod_9 α f) := by
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      congr 1
      exact funext (updateEqZMod α f hf)
    rw [e, measureEq_38]
    have hb : (Measure.pi fun b : {b // b ≠ α} => mes4 (z b)).real
        {w | ∃ b : {b // b ≠ α}, Real.exp (z b) < |(w b : ℝ)|} = 0 :=
            measureEqZero_3 _
    have hs := prodLeReal (mes4 (z α)) (mes4 (z α))
        (Measure.pi fun b : {b // b ≠ α} => mes4 (z b))
      (fun w x => x + f (zMod41 α (0, w))) {w | ∃ b : {b // b ≠ α}, Real.exp (z b) < |(w b : ℝ)|}
      (ε := 2 * N / Real.exp (z α)) (div_nonneg (by linarith) (Real.exp_pos _).le) (by
        intro w hw
        have hw' : ∀ b : {b // b ≠ α}, |(w b : ℝ)| ≤ Real.exp (z b) :=
            fun b => not_lt.1 fun hb => hw ⟨b, hb⟩
        have hfw := hN (zMod41 α (0, w)) fun β => by
          by_cases hβ : β = α
          · subst hβ
            simp [zMod41, (Real.exp_pos _).le]
          · simpa [zMod41, hβ] using hw' ⟨β, hβ⟩
        refine (mesLeExp2 (z α) (f (zMod41 α (0, w)))).trans ?_
        gcongr)
    rw [hb, add_zero] at hs
    exact hs
  exact (addBd17 _ _ _).trans (add_le_add h1 h2)
end Arithmetic.E.inrE
end
end

/- P.M48256 -/
/- 分析整数随机变量在平移和取模下的分布。 -/
section
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits
/-- 由prodMes.real推出eventProb的上界。 -/
theorem addBound_33 (A B : MSS → Prop) : eventProb (fun ω => A ω ∨ B ω) ≤ eventProb A + eventProb B := by
  show prodMes.real {ω | A ω ∨ B ω} ≤ prodMes.real {ω | A ω} + prodMes.real {ω | B ω}
  exact (measureReal_mono (fun ω h => h : {ω | A ω ∨ B ω} ⊆ {ω | A ω} ∪ {ω | B ω})).trans
    (measureReal_union_le _ _)
/-- 分情形证明NeZeroSubmCond_4。 -/
theorem zModAddBound : NeZeroSubmCond_4 := by
  intro σ _ _ q _ Z Z' E p π h hZImpl
  refine ⟨h.1, ?_⟩
  refine (IdxDiscrete.mesSmLe (B := fun ω => (∃ α, E α ω ≠ (Z α ω : ZMod q)) ∨ ∃ α,
      Z α ω ≠ Z' α ω)
    fun ω hω => ?_).trans ((addBound_33 _ _).trans (add_le_add h.2 hZImpl))
  obtain ⟨α, hα⟩ := hω
  by_cases hz : Z α ω = Z' α ω
  · exact Or.inl ⟨α, by rw [hz]; exact hα⟩
  · exact Or.inr ⟨α, hz⟩
/-- 由hl推出NeZeroSubmCond_7。 -/
theorem locZMod_2 : NeZeroSubmCond_7 := by
  intro σ _ _ q _ Z E p h hl g
  have hA : Loc fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) :=
    (h.1.1.evalEqZero (ResGeo.Loc.prodSubms hl)).comp
      (fun x : (σ → ZMod q) × (σ → ℤ) => ∃ α, x.1 α ≠ (x.2 α : ZMod q))
  exact ⟨h.1.locA g, (ResGeo.locE2 g hA).le.trans h.2⟩
/-- 用反证法证明NeZeroSubmCond_8。 -/
theorem zModCongrF : NeZeroSubmCond_8 := by
  intro σ τ _ _ _ _ q _ Z E p Y Φ h hs hZImpl
  refine ⟨h.1.comp (ResGeo.cardEqSubtype Φ hs), ?_⟩
  refine (IdxDiscrete.mesSmLe fun ω hω => ?_).trans h.2
  by_contra hcon
  have e : (fun α => E α ω) = fun α => (Z α ω : ZMod q) :=
    funext fun α => by_contra fun hNeA => hcon ⟨α, hNeA⟩
  obtain ⟨β, hβ⟩ := hω
  exact hβ (congrFun ((congrArg Φ e).trans (hZImpl ω)) β)
/-- 分情形证明NeZeroSubmCond_5。 -/
theorem polynomialZMod_2 : NeZeroSubmCond_5 := by
  intro σ _ _ q _ Z E p α γ β χ h hNeA hu
  have hZImpl : ∀ ω, IdxDiscrete.poly8 α γ (β : ZMod q) (χ : ZMod q) (fun δ => (Z δ ω : ZMod q)) =
      fun δ => (sm42 Z α γ β χ δ ω : ZMod q) := by
    intro ω
    funext δ
    by_cases hδ : δ = α
    · subst hδ
      simp [IdxDiscrete.poly8, sm42]
    · simp [IdxDiscrete.poly8, sm42, Function.update_apply, hδ]
  have H := zModCongrF q Z E p (sm42 Z α γ β χ) _ h (IdxDiscrete.surjPoly hNeA hu _) hZImpl
  have hE : (Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) =
      fun δ ω => IdxDiscrete.poly8 α γ (β : ZMod q) (χ : ZMod q) (fun δ' => E δ' ω) δ := by
    funext δ ω
    by_cases hδ : δ = α
    · subst hδ
      simp [IdxDiscrete.poly8]
    · simp [IdxDiscrete.poly8, Function.update_apply, hδ]
  rw [hE]
  exact H
/-- 分情形证明NeZeroSubmCond_10。 -/
theorem hbExistsRightInv_2 : NeZeroSubmCond_10 := by
  intro σ _ _ q _ Z E' p α γ β χ hNeA hu h
  obtain ⟨b', hb'⟩ := hu.exists_right_inv
  have hIsUnitEqIsUnitIffExistsInv : IsUnit b' := isUnit_iff_exists_inv.2 ⟨(β : ZMod q), by rw [mul_comm]; exact hb'⟩
  have hZImpl : ∀ ω, IdxDiscrete.poly8 α γ b' (-(b' * (χ : ZMod q)))
      (fun δ => (sm42 Z α γ β χ δ ω : ZMod q)) =
      fun δ => (Z δ ω : ZMod q) := by
    intro ω
    funext δ
    by_cases hδ : δ = α
    · subst hδ
      simp [IdxDiscrete.poly8, sm42, Function.update_apply, hNeA.symm]
      linear_combination (Z δ ω : ZMod q) * hb'
    · simp [IdxDiscrete.poly8, sm42, Function.update_apply, hδ]
  refine ⟨fun δ ω => IdxDiscrete.poly8 α γ b' (-(b' * (χ : ZMod q))) (fun δ' => E' δ' ω) δ,
    zModCongrF q (sm42 Z α γ β χ) E' p Z _ h (IdxDiscrete.surjPoly hNeA hIsUnitEqIsUnitIffExistsInv _) hZImpl, ?_⟩
  funext δ ω
  by_cases hδ : δ = α
  · subst hδ
    simp [IdxDiscrete.poly8, Function.update_apply, hNeA.symm]
    linear_combination ((χ : ZMod q) * E' γ ω - E' δ ω) * hb'
  · simp [IdxDiscrete.poly8, Function.update_apply, hδ]
/-- 逐点验证NeZeroSubmCond_11。 -/
theorem zModAddMonoidHom_3 : NeZeroSubmCond_11 := by
  intro σ τ _ _ _ _ q _ Z E p h e
  let Φ : (σ → ZMod q) →+ (τ → ZMod q) := AddMonoidHom.mk' (fun x => x ∘ e) fun _ _ => rfl
  have hs : Function.Surjective Φ := fun y =>
    ⟨Function.extend e y 0, funext fun t => e.injective.extend_apply y 0 t⟩
  exact zModCongrF q Z E p (Z ∘ e) Φ h hs fun ω => rfl
end Arithmetic.E.inrE
end
end

/- P.M22894 -/
/- 分析整数随机变量在平移和取模下的分布。 -/
section
open MeasureTheory
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits
/-- 由π'推出SubmCond_55。 -/
theorem submCond_36 : SubmCond_55 := by
  intro σ _ Z z π π' h le
  exact ⟨h.1, h.2.trans le⟩
/-- 整理多项式得SubmExpCond_3。 -/
theorem keyMemComplSingletonIff_2 (haddAux : SubmDependsOnCond_2) : SubmExpCond_3 := by
  intro σ _ _ Z z π h α γ hNeA χ
  have key := haddAux Z z π h α (fun v => χ * v γ)
    (fun x y hxy => by simp only [hxy γ (Set.mem_compl_singleton_iff.mpr hNeA.symm)])
    (|(χ : ℝ)| * Real.exp (z γ)) (fun v hvAux => by
      push_cast
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hvAux γ) (abs_nonneg _))
  have e1 : sm42 Z α γ 1 χ = Function.update Z α fun ω => Z α ω + (fun v : σ → ℤ => χ * v γ) fun β =>
      Z β ω := by
    simp [sm42]
  rw [e1, show π + 2 * |(χ : ℝ)| * Real.exp (z γ - z α) =
      π + 2 * (|(χ : ℝ)| * Real.exp (z γ)) / Real.exp (z α) by
    rw [Real.exp_sub]; ring]
  exact key
/-- 由定义得该结论。 -/
theorem arithAux_260 : SubgroupEquivSubmCond_2 := by
  intro σ g g' Z
  rfl
/-- 由h1推出SubmCondZSubm。 -/
theorem arithSubmCond (h1 : SubmCond_46) (h2 : SubmSizedCond_3) (h3 : SubmSubgroupEquivCond_9) (h4 : SubmLocCond_6) (h5 : SubmCond_30)
    (h6Aux : SubmSizedCond_2)
    (h7 : SubmDependsOnCond_2) (h8Aux : SubmDisjointCond) (h9Aux : SubmDisjointCond_2) (h10Aux : SubmSubgroupEquivCond_8) (h11Core : SubmDependsOnCond_4)
    (h12 : SubmLocCond_5)
    (h13 : SubmSizedCond) (depCond_6 : SubmExpCond) (dep131 : NeZeroSubmCond_6) (exp148 : NeZeroSubmCond_12) (depAux_132 : NeZeroSubmCond_4)
    (memComplSingletonIff_4 : NeZeroSubmCond_7)
    (memComplSingletonIff_6 : NeZeroSubmCond_8) (memComplSingletonIff : NeZeroSubmCond_5) (h21 : NeZeroSubmCond_10) (memComplSingletonIff_2 : NeZeroSubmCond_9) (h23 : SubmCond_29) (zModCastHom_3 : ZSubmCond)
    (memComplSingletonIff_5 : NeZeroSubmCond_2)
    (memComplSingletonIff_7 : NeZeroSubmCond_11) (memComplSingletonIff_3 : SubmSubgroupEquivCond_5) : SubmCondZSubm :=
  ⟨h1, h2, h3, h4, h5, h6Aux, h7, h8Aux, h9Aux, h10Aux, arithAux_260, h11Core, h12, h13, depCond_6, dep131, exp148, depAux_132, memComplSingletonIff_4,
      memComplSingletonIff_6, memComplSingletonIff, h21, memComplSingletonIff_2, h23, zModCastHom_3,
    memComplSingletonIff_5, memComplSingletonIff_7, submCond_36, keyMemComplSingletonIff_2 h7, memComplSingletonIff_3⟩
end Arithmetic.E
end
end

/- P.M27668 -/
/- 分析整数随机变量在平移和取模下的分布。 -/
section
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits APF.Ultralimits.IdxDiscrete Arithmetic.E
/-- 由hl推出NeZeroSubmCond_6。 -/
theorem arithElimInr_3 : NeZeroSubmCond_6 := by
  intro σ _ _ q _ Z π hl hR
  obtain ⟨E, hU, hp⟩ := APF.Ultralimits.IdxDiscrete.zLeMes (q := q) hl
  exact ⟨E, hU, hp.trans hR⟩
/-- 逐点验证NeZeroSubmCond_12。 -/
theorem zModDependsOn : NeZeroSubmCond_12 := by
  intro σ _ _ q _ Z I K π hZImpl hR
  obtain ⟨E₀, J, hd, dist12, hJA⟩ := APF.ResGeo.finsuppE (σ → ZMod q) (I ∪ K)
  have hDependsOnEq_3 : DependsOn E₀ ((I ∪ J : Finset MAI) : Set MAI) :=
    (APF.ResGeo.ExpDep.dependsOn2 hJA).mono (by simp)
  have hZc : DependsOn (fun ω α => (Z α ω : ZMod q)) ((I ∪ J : Finset MAI) : Set MAI) := by
    intro ω ω' e
    funext α
    exact congrArg (fun z : ℤ => (z : ZMod q)) (hZImpl α fun i hi => e i (by simp [hi]))
  have l : ∀ α, Loc (Z α) := fun α => ⟨I, hZImpl α⟩
  have mulMemToSubm : Loc fun ω α => Z α ω % (q : ℤ) := (APF.ResGeo.Loc.prodSubms l).comp fun x α => x α % (q : ℤ)
  have lv : Loc fun ω α => ((E₀ ω α).val : ℤ) := dist12.1.comp fun x α => ((x α).val : ℤ)
  obtain ⟨g, hg, hgp⟩ := APF.ResGeo.renamingBd hDependsOnEq_3 hZc
    (ε := fderivEqAdd (prodMes.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => mesAux6 q)) fun A => by
      rw [← mes16 dist12, absMesEq]
      have h := (abs_sub_le_iff.1 (realBd (prodMes.map fun ω α => ((E₀ ω α).val : ℤ))
        (prodMes.map fun ω α => Z α ω % (q : ℤ)) {c | (fun α => (c α : ZMod q)) ∈ A})).1
      rw [map_measureReal_apply (msA lv) MeasurableSet.of_discrete,
        map_measureReal_apply (msA mulMemToSubm) MeasurableSet.of_discrete] at h
      simpa [eventProb] using h
  have hvAux := APF.ResGeo.ExpDep.dependsOn5 hg hDependsOnEq_3
  refine ⟨fun α ω => moveVar g E₀ ω α, J,
    Finset.disjoint_left.2 fun a ha haJ =>
        Finset.disjoint_left.1 hd (Finset.mem_union_right _ ha) haJ,
    fun α ω ω' e => congrFun (hvAux fun i hi => e i (by simpa using hi)) α,
    dist12.locA g, (mesSmLe fun ω hω => Function.ne_iff.2 hω).trans (hgp.trans hR)⟩
end Arithmetic.E.inrE
end
end

/- P.M05779 -/
/- 分析整数随机变量在平移和取模下的分布。 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E
open Classical in
/-- 分情形证明prodMes.map恒等式。 -/
theorem measureEq_28 {τ : Type} [Fintype τ] {w : τ → ℝ}
    {E : MSS → ∀ β, ArHeights6.box (w β)}
    (hE : APF.ResGeo.LocU E) :
    prodMes.map (fun ω β => (E ω β : ℤ)) = Measure.pi fun β => mes4 (w β) := by
  have hm : Measurable fun ω β => (E ω β : ℤ) := msA (hE.1.comp fun x β => (x β : ℤ))
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply hm MeasurableSet.of_discrete, Measure.pi_singleton]
  simp only [ArHeights6.mesEqBox]
  by_cases hx : ∀ β, x β ∈ ArHeights6.box (w β)
  · have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = {ω | E ω = fun β => ⟨x β, hx β⟩} := by
      ext ω
      simp [funext_iff, Subtype.ext_iff]
    have h : prodMes.real {ω | E ω = fun β => ⟨x β, hx β⟩} = _ := hE.2 _
    rw [e, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top fun β _ => by
      simp [hx β, Finset.ne_empty_of_mem (hx β)]), ← measureReal_def, h]
    simp [hx, ENNReal.toReal_prod]
  · obtain ⟨β, hβ⟩ := not_forall.1 hx
    have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hβ (congrFun hω β ▸ (E ω β).2)
    rw [e, measure_empty, Finset.prod_eq_zero (Finset.mem_univ β) (by simp [hβ])]
open Classical in
/-- 由Nonempty推出SubmDisjointCond。 -/
theorem boxMeasureEq : SubmDisjointCond := by
  intro τ _ I w
  have : Nonempty (∀ β, ArHeights6.box (w β)) := ⟨fun β => ⟨0, ArHeights6.zeroBox _⟩⟩
  obtain ⟨E, J, hd, hE, hDepPos_3⟩ := APF.ResGeo.InjNat.exSmDisjoint (∀ β, ArHeights6.box (w β)) I
  refine ⟨fun β ω => (E ω β : ℤ), J, hd, fun β => ?_, measureEq_28 hE⟩
  intro ω ω' h
  exact congrArg (fun e => ((e β : ArHeights6.box (w β)) : ℤ)) (hDepPos_3 h)
end Arithmetic.E.inrE
end
end

/- P.M67283 -/
/- 分析整数随机变量在平移和取模下的分布。 -/
section
open MeasureTheory
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E
/-- 用反证法证明NeZeroSubmCond_9。 -/
theorem hELoc : NeZeroSubmCond_9 := by
  intro σ _ _ q _ Z E E' p p' hE hEImpl hpp α
  have h1 : ResGeo.Loc (E α) := ResGeo.Loc.comp hE.1.1 (fun v => v α)
  have h2 : ResGeo.Loc (E' α) := ResGeo.Loc.comp hEImpl.1.1 (fun v => v α)
  have hloc : ResGeo.Loc (fun ω => E α ω - E' α ω) := (h1.evalEqZero h2).comp (fun x => x.1 - x.2)
  have binBd := ResGeo.binBd2 hloc 0
  rw [ZMod.card] at binBd
  set r := ResGeo.eventProb (fun ω => E α ω - E' α ω ≠ 0) with aevalCoeff_6
  have hr0 : 0 ≤ r := measureReal_nonneg
  have hr : r ≤ p + p' := by
    have hsub : {ω | E α ω - E' α ω ≠ 0} ⊆
        {ω | ∃ β, E β ω ≠ (Z β ω : ZMod q)} ∪ {ω | ∃ β, E' β ω ≠ (Z β ω : ZMod q)} := by
      intro ω hω
      by_contra hn
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at hn
      exact hω (by rw [hn.1 α, hn.2 α, sub_self])
    calc r ≤ ResGeo.prodMes.real ({ω | ∃ β, E β ω ≠ (Z β ω : ZMod q)} ∪
          {ω | ∃ β, E' β ω ≠ (Z β ω : ZMod q)}) :=
          measureReal_mono hsub
      _ ≤ ResGeo.eventProb (fun ω => ∃ β, E β ω ≠ (Z β ω : ZMod q)) +
          ResGeo.eventProb (fun ω => ∃ β, E' β ω ≠ (Z β ω : ZMod q)) := measureReal_union_le _ _
      _ ≤ p + p' := add_le_add hE.2 hEImpl.2
  have submDep_17 : Real.binEntropy r ≤ Real.binEntropy (p + p') :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hr0, by linarith [show (2:ℝ)⁻¹ = 1 / 2 by norm_num]⟩
      ⟨hr0.trans hr, by linarith [show (2:ℝ)⁻¹ = 1 / 2 by norm_num]⟩ hr
  have diffExp : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have hmul : r * Real.log q ≤ (p + p') * Real.log q := mul_le_mul_of_nonneg_right hr diffExp
  linarith
end Arithmetic.E.inrE
end
end

/- P.M48325 -/
/- 分析整数随机变量在平移和取模下的分布。 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E
/-- 用反证法证明SubmCond_30。 -/
theorem unfoldLeTrans : SubmCond_30 := by
  intro σ τ _ Z Z' π h f
  unfold saMvP at h ⊢
  refine le_trans (IdxDiscrete.mesSmLe fun ω hω => ?_) h
  obtain ⟨β, hβ⟩ := hω
  by_contra hc
  push_neg at hc
  exact hβ (congrArg (f β) (funext hc))
/-- 改写后证明SubmSizedCond_2。 -/
theorem keyMeasure : SubmSizedCond_2 := by
  intro X x π h
  obtain ⟨hl, ht⟩ := h
  have key := realBd (prodMes.map X) (mes4 x) {y : ℤ | Real.exp x < |(y : ℝ)|}
  rw [map_measureReal_apply (msA hl) MeasurableSet.of_discrete,
      measureReal_def (mes4 _),
    ArHeights6.mesEqZero2, ENNReal.toReal_zero, sub_zero] at key
  exact ((le_abs_self _).trans key).trans ht
/-- 由Z'推出SubmCond_29。 -/
theorem unfoldLeTrans_2 : SubmCond_29 := by
  intro σ _ Z Z' π h
  unfold saMvP at h ⊢
  refine le_trans (IdxDiscrete.mesSmLe fun ω hω => ?_) h
  obtain ⟨α, hα⟩ := hω
  exact ⟨α, Ne.symm hα⟩
/-- 分情形证明ZSubmCond。 -/
theorem zUnfold : ZSubmCond := by
  intro σ _ Z Z' Z'' π π' h h'
  unfold saMvP at h h' ⊢
  refine le_trans ?_ (add_le_add h h')
  refine le_trans (IdxDiscrete.mesSmLe
      (B := fun ω => (∃ α, Z α ω ≠ Z' α ω) ∨ ∃ α, Z' α ω ≠ Z'' α ω)
    fun ω hω => ?_) ?_
  · obtain ⟨α, hα⟩ := hω
    by_cases h1 : Z α ω = Z' α ω
    · exact Or.inr ⟨α, h1 ▸ hα⟩
    · exact Or.inl ⟨α, h1⟩
  · exact measureReal_union_le (μ := prodMes) {ω | ∃ α, Z α ω ≠ Z' α ω} {ω | ∃ α, Z' α ω ≠ Z'' α ω}
/-- 由p'推出NeZeroSubmCond_2。 -/
theorem arithElimInr_2 : NeZeroSubmCond_2 := by
  intro σ _ _ q _ Z E p p' h hp
  exact ⟨h.1, h.2.trans hp⟩
end Arithmetic.E.inrE
end
end

/- P.M85853 -/
/- 分析整数随机变量在平移和取模下的分布。 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E
/-- 由g.1.symm构造submAux_313。 -/
def submAux_313 (g : sgEquiv) : MSS ≃ᵐ MSS where
  toEquiv := g.1.symm
  measurable_toFun := msSm g⁻¹
  measurable_invFun := msSm g
/-- 改写后证明该结论。 -/
theorem submReal : SubmSubgroupEquivCond_8 := by
  intro σ _ Z Z' π g _ _ h
  have hP : prodMes.map (submAux_313 g) = prodMes := mesEqInfPiEq g⁻¹
  have hs : {ω | ∃ α, submAux_21 g Z α ω ≠ submAux_21 g Z' α ω} =
      (submAux_313 g) ⁻¹' {ω | ∃ α, Z α ω ≠ Z' α ω} := rfl
  have he : prodMes.real ((submAux_313 g) ⁻¹' {ω | ∃ α, Z α ω ≠ Z' α ω}) =
      prodMes.real {ω | ∃ α, Z α ω ≠ Z' α ω} := by
    simp only [Measure.real]
    rw [← (submAux_313 g).map_apply, hP]
  unfold saMvP eventProb at h ⊢
  rw [hs, he]
  exact h
end Arithmetic.E.inrE
end
end

/- P.M77414 -/
/- 分析整数随机变量在平移和取模下的分布。 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E
/-- 化简后证明SubmExpCond。 -/
theorem unfoldHQ : SubmExpCond := by
  intro σ _ Z z π h Q hQ
  obtain ⟨hl, ht⟩ := h
  unfold MesEquiv
  have hQ' : ∀ α, (1 : ℤ) ≤ (Q α : ℤ) := fun α => by exact_mod_cast hQ α
  refine (IdxDiscrete.mesBd2 hl (fun α => (Q α : ℤ)) hQ'
      (Measure.pi fun α => mes4 (z α))).trans ?_
  refine add_le_add ht ((measBd z Q hQ).trans (Finset.sum_le_sum fun α _ => ?_))
  split_ifs with h1
  · simp only [h1, Nat.cast_one, mes14, valEqZero39, le_refl]
  · exact mesLeExp (z α) (hQ α)
end Arithmetic.E.inrE
end
end

/- P.M66229 -/
/- 控制素数集上剩余映射的累计误差。 -/
section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.BddDeg
/-- 沿滤子验证对数的上界。 -/
theorem logLePow_6 (k : ℕ) {s : ℝ} (hs : 0 < s) : ∀ᶠ J : ℝ in atTop, Real.log J ^ k ≤ J ^ s := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop k hs).eventuallyLE, eventually_ge_atTop 0] with J h h₀
  rw [Real.rpow_natCast, Real.norm_of_nonneg (Real.rpow_nonneg h₀ s)] at h
  exact (le_abs_self _).trans h
/-- 验证Tendsto。 -/
theorem tendstoGtLog_17 (k : ℕ) : Tendsto (fun J : ℝ => Real.log J ^ k / J) atTop (𝓝 0) :=
  Real.isLittleO_pow_log_id_atTop.tendsto_div_nhds_zero
/-- 验证Tendsto。 -/
theorem tendstoGtLog_14 : Tendsto (fun J : ℝ => (Real.log J)⁻¹) atTop (𝓝 0) :=
  Real.tendsto_log_atTop.inv_tendsto_atTop
/-- 由pow推出Tendsto。 -/
theorem tendstoSubringMembership : Tendsto srMem atTop (𝓝 0) := by
  have := tendstoGtLog_14.pow 2
  rwa [zero_pow two_ne_zero] at this
variable {b : ℕ} {J : ℝ}
/-- 由hb推出Tendsto。 -/
theorem tendstoGtLog_6 (hb : b ≠ 0) : Tendsto (fun J : ℝ => Real.log J ^ b) atTop atTop :=
  (tendsto_pow_atTop hb).comp Real.tendsto_log_atTop
/-- 由线性关系推出lePrimes的上界。 -/
theorem oneLePowLogBoundLe (h : 3 ≤ Real.log J) : (1 : ℝ) ≤ lePrimes b J := (one_le_pow₀ (by linarith)).trans logBd17
/-- 由多项式不等式推出lePrimes的上界。 -/
theorem logBound_87 (h : 3 ≤ Real.log J) : lePrimes b J ≤ Real.log J ^ (b + 1) := by
  have one : 1 ≤ Real.log J ^ b := one_le_pow₀ (by linarith)
  have := Nat.ceil_lt_add_one (zero_le_one.trans one)
  rw [pow_succ]
  nlinarith
/-- 沿滤子验证Tendsto。 -/
theorem tendstoGtAtTop_51 (hb : b ≠ 0) (m : ℕ) {f : ℝ → ℝ} {κ : ℝ}
    (h : ∀ᶠ J in atTop, |f J - κ * (Real.log J ^ b) ^ m| ≤ 3 * srMem J * (Real.log J ^ b) ^ m) :
    Tendsto (fun J => f J / (lePrimes b J : ℝ) ^ m) atTop (𝓝 κ) := by
  have pos := (tendstoGtLog_6 hb).eventually_gt_atTop 0
  have first : Tendsto (fun J => f J / (Real.log J ^ b) ^ m) atTop (𝓝 κ) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
      (by simpa only [mul_zero] using tendstoSubringMembership.const_mul 3))
    filter_upwards [h, pos] with J hJA h₀
    rwa [Real.dist_eq, div_sub' (by positivity), abs_div, abs_of_pos (pow_pos h₀ m), div_le_iff₀ (by positivity),
      mul_comm _ κ]
  have second := (tendsto_nat_ceil_div_atTop.comp (tendstoGtLog_6 hb)).pow m
  have := first.div second (by simp)
  rw [one_pow, div_one] at this
  refine this.congr' (pos.mono fun J h₀ => ?_)
  simp only [Pi.div_apply, Function.comp, div_pow]
  exact div_div_div_cancel_right₀ (by positivity) _ _
end APF.Ultralimits.BddDeg
end
end

/- P.M18668 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRight
variable {R : UFTopUnif} (S : IndepH R)
/-- 由comp推出S.lam的上界。 -/
theorem lamStrictBd : ∀ᶠ i in (R.U : Filter ℕ), (0 : ℝ) < S.lam i :=
  ((tendsto_natCast_atTop_atTop.comp S.tendstoGtLam_2).mono_left R.hU).eventually_gt_atTop 0
/-- 借助单调性证明Tendsto。 -/
theorem tendstoGtLam_31 : Tendsto (fun i => (S.lam i : ℝ) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have pow := (tendsto_rpow_neg_atTop (y := 19 / 20) (by norm_num)).comp (UFTopUnif.tendstoFilter (R := R))
  refine squeeze_zero' ?_ ?_ pow
  · filter_upwards [UFTopUnif.tendstoFilter.eventually_gt_atTop 0] with i hi using by positivity
  · filter_upwards [UFTopUnif.tendstoFilter.eventually_gt_atTop 0, S.lamLeExp.filter_mono R.hU] with i hi h
    rw [Function.comp, show -(19 / 20 : ℝ) = 1 / 20 - 1 by norm_num, Real.rpow_sub_one hi.ne']
    gcongr
variable {S} {ρ : ℕ → ℕ} {c : ℝ}
/-- 沿滤子验证所需的q存在。 -/
theorem tendstoGtLam_28 (h : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ c * S.lam i) :
    ∃ q, Tendsto (fun i => (ρ i : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 q) := by
  refine ⟨_, tendstoTendstoGt R.U (C := c) ?_⟩
  filter_upwards [h, lamStrictBd S] with i h hl
  rwa [abs_of_nonneg (by positivity), div_le_iff₀ hl]
/-- 沿滤子验证Tendsto。 -/
theorem tendstoGtLog_22 (h : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ c * S.lam i) :
    Tendsto (fun i => Real.log (ρ i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have lim := (tendstoGtLam_31 S).const_mul c
  rw [mul_zero] at lim
  refine squeeze_zero' ?_ ?_ lim
  · filter_upwards [UFTopUnif.tendstoFilter.eventually_gt_atTop 0] with i hi
    exact div_nonneg (Real.log_natCast_nonneg _) hi.le
  · filter_upwards [UFTopUnif.tendstoFilter.eventually_gt_atTop 0, h] with i hi h
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((Real.log_le_self (Nat.cast_nonneg _)).trans h) hi.le
/-- 借助单调性证明Tendsto。 -/
theorem tendstoGtLam_16 (C : ℝ) (k H : ℕ) (h : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ c * S.lam i) :
    Tendsto (fun i => log7 C k (ρ i) H / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 0) := by
  obtain ⟨q, hq⟩ := tendstoGtLam_28 h
  have log : Tendsto (fun i => Real.log (2 * k * ρ i : ℕ) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    tendstoGtLog_22 (S := S) (c := 2 * k * c) (h.mono fun i hi => by push_cast; rw [mul_assoc _ c]; gcongr)
  have const : Tendsto (fun i => Real.log (2 * H) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop UFTopUnif.tendstoFilter
  have lim := (((hq.pow 2).mul const).const_mul (C * k ^ 3)).add (((hq.pow 2).mul log).const_mul (C * k ^ 2))
  simp only [mul_zero, add_zero] at lim
  refine lim.congr fun i => ?_
  rw [log7]
  push_cast
  ring
/-- 由线性关系推出乘积的上界。 -/
theorem lamBd12 (S : IndepH R) (a : ℝ≥0) :
    ∀ᶠ i in (R.U : Filter ℕ), ((⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) ≤ (a + 1) * S.lam i := by
  filter_upwards [lamStrictBd S] with i hl
  have one : (1 : ℝ) ≤ S.lam i := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.1 hl)
  have := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  linarith
end APF.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRight
end
end

/- P.M57678 -/
/- 分析整数随机变量在平移和取模下的分布。 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E
/-- 改写后证明moveVar的等价刻画。 -/
private theorem locIffSubm {σ : Type} (g : APF.Ultralimits.sgEquiv) (Z Z' : σ → sm16) (ω : MSS) :
    (moveVar g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω) ↔ ∃ α, submAux_21 g Z α ω ≠ Z' α ω := by
  rw [Ne, funext_iff, not_forall]
  rfl
/-- 用外延性验证saMvP。 -/
private theorem submAux_483 {σ : Type} [Fintype σ] (g : APF.Ultralimits.sgEquiv) (Z Z' : σ → sm16) (π : ℝ)
    (h : prodMes.real {ω | moveVar g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} ≤ π) : saMvP (submAux_21 g Z) Z' π := by
  unfold saMvP eventProb
  have e : {ω | ∃ α, submAux_21 g Z α ω ≠ Z' α ω} = {ω | moveVar g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} :=
    Set.ext fun ω => (locIffSubm g Z Z' ω).symm
  rw [e]
  exact h
/-- 逐点验证SubmDependsOnCond_4。 -/
theorem hZDependsOn : SubmDependsOnCond_4 := by
  intro σ _ Z Z' I π hZImpl hZ' hπ
  have d : DependsOn (fun ω α => Z α ω) (I : Set MAI) := fun ω ω' e => funext fun α => hZImpl α e
  have d' : DependsOn (fun ω α => Z' α ω) (I : Set MAI) := fun ω ω' e => funext fun α => hZ' α e
  have m := msA (⟨I, d⟩ : Loc fun ω α => Z α ω)
  have m' := msA (⟨I, d'⟩ : Loc fun ω α => Z' α ω)
  haveI : IsProbabilityMeasure (castGtNeSec Z) := isProbabilityMeasureAux_2 m
  haveI : IsProbabilityMeasure (castGtNeSec Z') := isProbabilityMeasureAux_2 m'
  obtain ⟨g, hg, hoff⟩ := ResGeo.renamingBd d d' (ε := π) fun A => by
    have := realBd (castGtNeSec Z) (castGtNeSec Z') A
    unfold castGtNeSec at this
    rw [map_measureReal_apply m MeasurableSet.of_discrete,
      map_measureReal_apply m' MeasurableSet.of_discrete] at this
    exact (le_abs_self _).trans (this.trans hπ)
  exact ⟨g, hg, submAux_483 g Z Z' π hoff⟩
/-- 由Z'推出SubmLocCond_5。 -/
theorem hZLoc_2 : SubmLocCond_5 := by
  intro σ _ Z Z' π hZImpl hZ' hπ
  obtain ⟨g, hg⟩ := realBd2 (ResGeo.Loc.prodSubms hZImpl) (ResGeo.Loc.prodSubms hZ')
  exact ⟨g, submAux_483 g Z Z' π (hg.trans hπ)⟩
/-- 改写后证明该结论。 -/
theorem hZLoc : SubmSubgroupEquivCond_5 := by
  intro σ _ Z Z' z π π' hZImpl hZ'
  have m := msA (ResGeo.Loc.prodSubms hZImpl.1)
  have m' := msA (ResGeo.Loc.prodSubms hZ'.1)
  haveI : IsProbabilityMeasure (castGtNeSec Z) := isProbabilityMeasureAux_2 m
  haveI : IsProbabilityMeasure (castGtNeSec Z') := isProbabilityMeasureAux_2 m'
  have ht : fderivEqAdd (castGtNeSec Z) (castGtNeSec Z') ≤ π + π' := by
    refine (addBd17 (castGtNeSec Z) (Measure.pi fun α => mes4 (z α)) (castGtNeSec Z')).trans ?_
    rw [absMesEq (Measure.pi fun α => mes4 (z α)) (castGtNeSec Z')]
    exact add_le_add hZImpl.2 hZ'.2
  exact hZLoc_2 Z Z' (π + π') hZImpl.1 hZ'.1 ht
/-- 由线性关系推出SubmSizedCond。 -/
theorem analyticAtLoc_2 : SubmSizedCond := by
  intro X x π hX hx
  have analyticAtA := BddDeg.loc9 x
  have m0 := msA analyticAtA
  have gMemIdeal := msA hX.1
  haveI : IsProbabilityMeasure (prodMes.map (ResGeo.sm60 x 0)) :=
      isProbabilityMeasureAux_2 m0
  haveI : IsProbabilityMeasure (prodMes.map X) := isProbabilityMeasureAux_2 gMemIdeal
  obtain ⟨g, hg⟩ := realBd2 analyticAtA hX.1
  refine ⟨g, ?_⟩
  have ht : fderivEqAdd (prodMes.map (ResGeo.sm60 x 0)) (prodMes.map X) ≤ π := by
    refine (addBd17 _ (mes4 x) _).trans ?_
    rw [absMesEq (mes4 x) (prodMes.map X)]
    linarith [BddDeg.mesNonpos hx, hX.2]
  exact hg.trans ht
end Arithmetic.E.inrE
end
end

/- P.M77512 -/
/- 分析整数随机变量在平移和取模下的分布。 -/
section
namespace Arithmetic.E
/-- 由arithSubmCond推出SubmCondZSubm。 -/
theorem arithElimInr : SubmCondZSubm :=
  arithSubmCond Arithmetic.E.inrE.unfoldMeasure
    Arithmetic.E.inrE.unfoldMeasure_2
    Arithmetic.E.inrE.locSubm
    Arithmetic.E.inrE.locProductSubms
    Arithmetic.E.inrE.unfoldLeTrans
    Arithmetic.E.inrE.keyMeasure
    Arithmetic.E.inrE.inlInrAbsNonneg
    Arithmetic.E.inrE.boxMeasureEq
    Arithmetic.E.inrE.derivationDetLaw
    Arithmetic.E.inrE.submReal
    Arithmetic.E.inrE.hZDependsOn
    Arithmetic.E.inrE.hZLoc_2
    Arithmetic.E.inrE.analyticAtLoc_2
    Arithmetic.E.inrE.unfoldHQ
    Arithmetic.E.inrE.arithElimInr_3
    Arithmetic.E.inrE.zModDependsOn
    Arithmetic.E.inrE.zModAddBound
    Arithmetic.E.inrE.locZMod_2
    Arithmetic.E.inrE.zModCongrF
    Arithmetic.E.inrE.polynomialZMod_2
    Arithmetic.E.inrE.hbExistsRightInv_2
    Arithmetic.E.inrE.hELoc
    Arithmetic.E.inrE.unfoldLeTrans_2
    Arithmetic.E.inrE.zUnfold
    Arithmetic.E.inrE.arithElimInr_2
    Arithmetic.E.inrE.zModAddMonoidHom_3
    Arithmetic.E.inrE.hZLoc
end Arithmetic.E
end
