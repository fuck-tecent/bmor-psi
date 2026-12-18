import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesAbc
import Conjectures.Goldbach.AlreadFieldsGeneral.BinaryFormAbc3
import Conjectures.Goldbach.AlreadFieldsGeneral.BinaryFormAbc3Part2
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives
import Conjectures.Goldbach.AlreadFieldsGeneral.NullSpaceVanishing
import Conjectures.Goldbach.AlreadFieldsGeneral.UltralimitSequences3
import Conjectures.Goldbach.AlreadFieldsGeneral.WittAuxiliaryPolynomials7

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

/- P.M52570 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
section
noncomputable section
namespace Arithmetic.E.BoundCond
/-- 要求E1Core等条件同时成立。 -/
def LieSubringCond_4 : Prop :=
  E1Core ∧ EuPl ∧ SubDegCond ∧ uniformPointsIffValRing ∧ lieAux ∧ PrimesLogCond ∧ AlgebraicNumbersIsCMCond ∧ R1A ∧ R2Core ∧ sr28 ∧ NumberFieldMvPolyCond_2 ∧ cardOnePt ∧ GsDist ∧ subringAux_45
/-- 由hvAux推出该结论。 -/
theorem resAux_14 : SubringSublatticeSubCond_2 := fun h A P y w v e r b hvAux hr hl hd =>
    h _ (A.reduceFil P y) w v e r b hvAux hr hl hd
/-- 由w1A推出LieSubringCond_4。 -/
theorem expPeriodRes (e1 : E1Core) (e2 : EuPl) (i1A : SubDegCond) (w1A : StabSubringCond) (mk : lieAux) (isHomogeneousEqSum : PrimesLogCond) (prodEqMul : LieSubringCond)
    (r1 : R1A)
    (r2 : CoefficientNormFamCond) (oneLtValuation : NumberFieldMvPolyCond_2) (fldNorm : cardOnePt) (evalEqOne : SubringSublatticeSubCond) : LieSubringCond_4 :=
  have w := w1A i1A
  have n := evalEqOne oneLtValuation fldNorm
  have m := prodEqMul mk i1A w
  have r := r2 r1
  ⟨e1, e2, i1A, w, mk, isHomogeneousEqSum, m, r1, r, expPeriod r m, oneLtValuation, fldNorm, n, resAux_14 n⟩
end Arithmetic.E.BoundCond
end
end
end

/- P.M03897 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
noncomputable section
namespace Arithmetic.E.BoundCond
/-- 由expPeriodRes推出LieSubringCond_4。 -/
theorem hUSupAtomDeg : LieSubringCond_4 :=
  expPeriodRes unfoldLogRel logRelSumAddDistrib hUSup atomDeg
      logMulPos_2
    logMulPos nonposMulBound boundRedBound atomRed
        leTotalAbsSubComm
    lawSqrt lawSqrt_2
end Arithmetic.E.BoundCond
end
end

/- P.M73812 -/
/- 控制素数集上剩余映射的累计误差。 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.LeIffPrimes
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA
end Arithmetic.E.LeIffPrimes
end
end

/- P.M74154 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits NumberField Arithmetic.E Arithmetic.E.AtomRulesTh
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
section Values
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : ResGeo.ResGG p} {n : ℕ} (ξ : SubmZModCarrier W n) (Z : A → MSS → ZMod (p ^ n)) (w : G.mat2 dep → A → WittField p) (σ : ℝ)
/-- 由Matrix.of构造subAux_29。 -/
def subAux_29 (x : G.DepTight dep (ι → WittField p)) : W.M.Sub Unit :=
  (ξ Z (Matrix.of (G.rkE dep x.y w)) (G.wt dep x.s x.t)).step (x.β * σ)
/-- 逐点定义subAux_57。 -/
def subAux_57 (s : UFRep) {V : Type} (y : V → ι → WittField p) (x : sm6 (IhCases ι V)) : W.M.Sub Unit :=
  (x.accCard fun a => G.UFRep.S dep s (G.ptA y a)).eval (subAux_29 ξ Z w σ)
/-- 由RLat.rel构造relDep_2。 -/
def relDep_2 (s : UFRep) : ℝ :=
  RLat.rel ((G.UFRep.M dep s (V := ι → WittField p)).eval (subAux_29 ξ Z w σ))
    ((G.UFRep.psIdl dep s (V := ι → WittField p)).eval (subAux_29 ξ Z w σ))
end Values
/-- 要求所需的s存在。 -/
def DepCardCond_3 (D : ℕ → ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) →
    Fintype.card ι ≤ k → n ≤ k → ∃ s : UFRep, s.A ≤ D k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ D k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (ζ : BotCases W n) (ξ : SubmZModCarrier W n) (σ : ℝ) (l : ℝ≥0)
      {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n)) (w : G.mat2 dep → A → WittField p) {V : Type}
      (y : V → ι → WittField p), FibreTransport ζ ξ (σ ^ 2) l → LocU (fun ω α => Z α ω) → OrthonormalCond (Matrix.of w) → D k ≤ σ →
      σ ^ 3 ≤ p → 1 ≤ D k * relDep_2 ξ Z w σ s ∧ ∀ x x' : sm6 (IhCases ι V), x.ForAllA (IhCases.SrLam k) → x'.ForAllA (IhCases.SrLam k) →
        saMvP2 x + saMvP2 x' ≤ k →
        |RLat.rel (subAux_57 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
            (subAux_57 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
          relDep_2 ξ Z w σ s * evalSubmSubfield p dep (s.N * σ) y x x'| ≤ 1 / k * relDep_2 ξ Z w σ s
/-- 要求所需的q存在。 -/
def NormFinrankPrimeCond (F : Type) [Field F] [NumberField F] (T : FinRules) (s : UFRep) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : 𝓞 F, M ≠ 0 → normFinrank M ≤ m * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, AdmLogSmallMachineData T Q J q M y e →
    ∃ L : RelativeAr T s m (fun v l => normFinrank (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
      ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : ResGeo.ResGG p) (ζ : BotCases W T.n) (ξ : SubmZModCarrier W T.n) (σ : ℝ)
        (l : ℝ≥0) (τ : 𝓞 F →+* WittField p) (A : Type) (_ : Fintype A) (_ : DecidableEq A) (Z : A → MSS → ZMod (p ^ T.n))
        (w : G.mat2 T.dep → A → WittField p), p ≠ q ∧ IsUnit (τ M) ∧ FibreTransport ζ ξ (σ ^ 2) l ∧ LocU (fun ω α => Z α ω) ∧
        OrthonormalCond (Matrix.of w) ∧ (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
        ∀ y' : T.V → T.ι → WittField p, (∀ v l, (q : WittField p) ^ e v l * y' v l = τ (y v l)) →
          ∀ x ∈ unifEqRoot T s, |RLat.val (x.eval L.val) -
            RLat.val ((x.map (G.DepTight.map fun v : Pt T => y' v.1)).eval (subAux_29 ξ Z w σ))| ≤
              saMvP2 x * (1 / (1200 * (m : ℝ) ^ 6))
/-- 要求NormFinrankPrimeCond。 -/
def NumberFieldOrderReductionCond_8 (P : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : FinRules) (s : UFRep) (m : ℕ) (J : ℝ), OrderHypotheses T s m → RulesCond T →
    sizeMvPoly (P m) F ≤ J → NormFinrankPrimeCond F T s m (P m) J
/-- 要求constantMCore。 -/
def AbcAt3 : Prop := ∀ D P : ℕ → ℕ, DepCardCond_3 D → NumberFieldOrderReductionCond_8 P → NumberFieldRulesCondCond (constantMCore D P)
open Classical in
/-- 要求所需的ResGeo.ExpSr存在。 -/
def PrimeNeZeroCond_61 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), 0 < n → 0 < η → η < 1 / 4 →
    (∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) → (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → ResGeo.hiEnd η l ≤ ResGeo.lo η l') → 7 ≤ p →
    ∃ 𝒥 : ResGeo.ExpSr W n η Λ, (𝒥.SmMod2 ∧ LamCond_5 𝒥) ∧ ∀ l : Λ, ∃ S : ResGeo.DenseD W n l η,
      ∀ (j : Fin n) E, LocU E →
        𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.evalEqZero2 (S.T.G (j + 1) E)
/-- 要求所需的S存在。 -/
def MaxLogCond_3 : Prop :=
  ∀ {A : AGG} (d : ArakDeg A) (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n → 10 ^ 6 * ((ExpBd 2000 n : ℝ) + 1) ^ 3 ≤ t →
    t ^ maxSubm 2000 n ≤ J → Real.log J ≤ t → (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) → 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 →
    ∃ S : PrimesPmin d n, PowSqLe S (rootsAux_2 2000 n) J t ∧ ContainsSpecialLinearCore n (rootsAux_2 2000 n) (maxAux_13 2000 n) S.c₀ J t ∧ S.sizes = 𝔖 ∧ S.c₀ = 2000 ∧
      ∃ ξ : ∀ P : Nat.Primes, SubmZModCarrier (p := P) (A.res P) n, ∀ P ∈ S.W, FibreTransport (S.ζ' P) (ξ P) S.κ' S.lam
/-- 要求MaxLogCond_3。 -/
def ArithAllDegreesFormCond_78 : Prop := PrimeNeZeroCond_61 → MaxLogCond_3
end Arithmetic.AllDegreesForm
end
end

/- P.M51641 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits Arithmetic.E.AtomRulesTh
open APF.PPM (sm6 UFRep)
variable {T : FinRules} {p : ℕ} [Fact p.Prime] {W : ResGeo.ResGG p} {A : Type} [Fintype A]
/-- 逐点验证subAux_57恒等式。 -/
theorem evalEq_255 (ξ : SubmZModCarrier W T.n) (Z : A → MSS → ZMod (p ^ T.n))
    (w : G.mat2 T.dep → A → WittField p) (σ : ℝ) (s : UFRep) (Y : T.V → T.ι → WittField p) (hY : Y T.o = 0)
    (b : Bool) (x : sm6 (IhCases T.ι T.V)) :
    subAux_57 ξ Z w σ s Y x =
      ((up T s b x).map (G.DepTight.map fun v : Pt T => Y v.1)).eval (subAux_29 ξ Z w σ) := by
  have hf : (fun v : Pt T => Y v.1) 0 = 0 := hY
  unfold subAux_57 up
  rw [accCardEq_4]
  congr 2
  funext a
  exact (depEq_43 s (fun v : Pt T => Y v.1) hf (fun v => ((v, b) : Pt T)) a).symm
end Arithmetic.AllDegreesForm
end

/- P.M62180 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits Arithmetic.E Arithmetic.E.AtomRulesTh
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
variable {T : FinRules} {s : UFRep} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} {p : ℕ}
  [Fact p.Prime] {W : ResGeo.ResGG p} {A : Type} [Fintype A]
/-- 改写后证明差的上界。 -/
theorem rulesAux_8 (L : RelativeAr T s m dp w ε) (hH : OrderHypotheses T s m) (hε : 0 ≤ ε)
    (hw : 35 * m ^ 3 ≤ w) (ξ : SubmZModCarrier W T.n) (Z : A → MSS → ZMod (p ^ T.n))
    (wr : G.mat2 T.dep → A → WittField p) (σ : ℝ) (Y : T.V → T.ι → WittField p) (hY : Y T.o = 0)
    (evalAux_33 : ∀ x ∈ unifEqRoot T s, |RLat.val (x.eval L.val) -
      RLat.val ((x.map (G.DepTight.map fun v : Pt T => Y v.1)).eval (subAux_29 ξ Z wr σ))| ≤
        saMvP2 x * ε) :
    ∀ r ∈ T.rules,
      |RLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) -
          RLat.rel (subAux_57 ξ Z wr σ s Y r.S) (subAux_57 ξ Z wr σ s Y (r.K T.o))| ≤
        2 * (w * ε) ∧
      ∀ f ∈ r.pl, |RLat.rel (L.ev T true r.S) (L.ev T false f.P) -
          RLat.rel (subAux_57 ξ Z wr σ s Y r.S) (subAux_57 ξ Z wr σ s Y f.P)| ≤ 2 * (w * ε) ∧
        |RLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))) -
          RLat.rel (subAux_57 ξ Z wr σ s Y r.S)
            (subAux_57 ξ Z wr σ s Y (.atom (.t r.z {f.ϖ} r.θ)))| ≤ 2 * (w * ε) := by
  obtain ⟨hsize, -, hOneBound_44⟩ := WinWt.rulesForAllData cardDep relativeInequalityAtDistCond hokRelativeInequalityAt ruleUnfold WinWt.ruleForAllData T s m hH
  have htLeRk : ∀ x ∈ unifEqRoot T s, (saMvP2 x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast (hsize x hx).2.trans hw) hε
  have key : ∀ (b b' : Bool) (u u' : sm6 (IhCases T.ι T.V)), up T s b u ∈ unifEqRoot T s →
      (up T s b u ⊓ up T s b' u') ∈ unifEqRoot T s →
      |RLat.rel (L.ev T b u) (L.ev T b' u') -
          RLat.rel (subAux_57 ξ Z wr σ s Y u) (subAux_57 ξ Z wr σ s Y u')| ≤ 2 * (w * ε) := by
    intro b b' u u' h₁ h₂
    rw [evalEq_255 ξ Z wr σ s Y hY b u, evalEq_255 ξ Z wr σ s Y hY b' u']
    exact (relAbsSub _ _ _ _ (w * ε) (w * ε) ((evalAux_33 _ h₁).trans (htLeRk _ h₁))
      ((evalAux_33 _ h₂).trans (htLeRk _ h₂))).trans_eq (two_mul _).symm
  intro r hr
  obtain ⟨hS, hK, hplAux⟩ := hOneBound_44 r hr
  exact ⟨key _ _ _ _ hS hK, fun f hf => ⟨key _ _ _ _ hS (hplAux f hf).1, key _ _ _ _ hS (hplAux f hf).2⟩⟩
end Arithmetic.AllDegreesForm
end

/- P.M03919 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits Arithmetic.E Arithmetic.E.AtomRulesTh
open APF.PPM (UFRep)
open APF.PPM.WittGeo (saMvP2)
variable {T : FinRules} {s : UFRep} {m : ℕ} {dp : T.V → T.ι → ℝ} {p : ℕ} [Fact p.Prime]
  {W : ResGeo.ResGG p} {A : Type} [Fintype A]
/-- 由hε推出E.RulesSumCond。 -/
theorem relGt_4 (L : RelativeAr T s m dp (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)))
    (hH : OrderHypotheses T s m) (hdpCore : ∀ r ∈ T.rules, ∀ f ∈ r.pl, 0 ≤ dp r.z f.ϖ ∧ dp r.z f.ϖ ≤ 1)
    (ξ : SubmZModCarrier W T.n) (Z : A → MSS → ZMod (p ^ T.n)) (wr : G.mat2 T.dep → A → WittField p) (σ : ℝ)
    (Y : T.V → T.ι → WittField p) (hY : Y T.o = 0)
    (evalAux_33 : ∀ x ∈ unifEqRoot T s, |RLat.val (x.eval L.val) -
      RLat.val ((x.map (G.DepTight.map fun v : Pt T => Y v.1)).eval (subAux_29 ξ Z wr σ))| ≤
        saMvP2 x * (1 / (1200 * (m : ℝ) ^ 6))) :
    E.RulesSumCond T (fun x x' => RLat.rel (subAux_57 ξ Z wr σ s Y x) (subAux_57 ξ Z wr σ s Y x'))
      dp (1 / m) := by
  have hε : (0 : ℝ) ≤ (1 / (1200 * (m : ℝ) ^ 6)) := by positivity
  have hw : 14 * m ^ 3 ≤ 35 * m ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
  have hIntegrableOnEqBy := WinWt.hxSubm WinWt.atomSup
  have hOneEq_19 := eqZeroOrPosAbsurd_2 hIntegrableOnEqBy depAux_43 hokRelativeInequalityAt relativeInequalityAtDistCond cardDep ruleUnfold WinWt.ruleForAllData
  have hPl := unfoldAtom hIntegrableOnEqBy hOneEq_19 relativeInequalityAtDistCond hokRelativeInequalityAt cardDep ruleUnfold WinWt.ruleForAllData WinWt.atomMemMap
  have hR := leRflValuePos hPl WinWt.atomSup relativeInequalityAtDistCond hokRelativeInequalityAt cardDep WinWt.submEvalEq
    WinWt.univDep ruleUnfold WinWt.ruleForAllData WinWt.atomMemMap
  have hrd := rulesAux_8 L hH hε le_rfl ξ Z wr σ Y hY evalAux_33
  obtain ⟨-, -, hk⟩ := hH.wf.card
  intro r hr
  have hrule := hR T s m dp _ _ L hH hε hw r hr
  obtain ⟨-, -, -, hValueNonneg_24, hKBound_4, hlen, hplAux⟩ := WinWt.ruleForAllData T hH.wf T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ dp r.z f.ϖ * f.g ∧ dp r.z f.ϖ * f.g ≤ T.k := by
    intro f hf
    obtain ⟨hd0Aux, hd1Core⟩ := hdpCore r hr f hf
    obtain ⟨hg0, hgk, -⟩ := hplAux f hf
    exact ⟨mul_nonneg hd0Aux hg0, (mul_le_mul hd1Core hgk hg0 zero_le_one).trans_eq (one_mul _)⟩
  obtain ⟨hC0Aux, hC⟩ :=
    sumCond r.pl (fun f => dp r.z f.ϖ * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨hr1, hr2Aux⟩ := hrd r hr
  have ht := sumCond_3 r.pl (fun f => dp r.z f.ϖ * f.g)
    (fun f => RLat.rel (L.ev T true r.S) (L.ev T false f.P))
    (fun f => RLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => RLat.rel (subAux_57 ξ Z wr σ s Y r.S) (subAux_57 ξ Z wr σ s Y f.P))
    (fun f => RLat.rel (subAux_57 ξ Z wr σ s Y r.S)
      (subAux_57 ξ Z wr σ s Y (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (RLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o)))
    (RLat.rel (subAux_57 ξ Z wr σ s Y r.S) (subAux_57 ξ Z wr σ s Y (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity)
    (fun f hf => (hc f hf).1) hr1 hr2Aux hrule
  exact ht.trans (add_le_add le_rfl (leTransPushNeg T.k m _ r.γ s.N hk hH.k hH.subsetAdjoinInlMem hC0Aux hC hValueNonneg_24 hKBound_4))
end Arithmetic.AllDegreesForm
end

/- P.M26685 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open scoped NNReal BigOperators
open APF APF.Ultralimits NumberField Arithmetic.E Arithmetic.E.AtomRulesTh
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
/-- 要求所需的ResGeo.ExpSr存在。 -/
def PrimeNeZeroCond_68 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), 0 < n → 0 < η → η < 1 / 4 →
    (∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) → (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → ResGeo.hiEnd η l ≤ ResGeo.lo η l') → 7 ≤ p →
    ∃ 𝒥 : ResGeo.ExpSr W n η Λ, (𝒥.SmMod2 ∧ LamCond_5 𝒥) ∧ ∀ l : Λ, ∃ S : ResGeo.DenseD W n l η,
      E.DnsEstimates.Coeff2 S ∧ ∀ (j : Fin n) E, LocU E →
        𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.evalEqZero2 (S.T.G (j + 1) E)
/-- 要求所需的S存在。 -/
def MaxLogCond_4 : Prop :=
  ∀ {A : AGG} (d : ArakDeg A) (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n → 10 ^ 6 * ((ExpBd 2000 n : ℝ) + 1) ^ 3 ≤ t →
    t ^ (E.WidthExpThry.max5 n * 530) ≤ J → 5 * (2 * Real.log J + 4) ^ n ≤ √t →
    (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) → 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 →
    ∃ S : PrimesPmin d n, PowSqLe S (E.WidthExpThry.max5 n) J t ∧ ContainsSpecialLinearCore n (E.WidthExpThry.max5 n) (E.WidthExpThry.max5 n * 530) S.c₀ J t ∧
      S.sizes = 𝔖 ∧ S.c₀ = 2000 ∧
      ∃ ξ : ∀ P : Nat.Primes, SubmZModCarrier (p := P) (A.res P) n, ∀ P ∈ S.W, FibreTransport (S.ζ' P) (ξ P) S.κ' S.lam
/-- 要求MaxLogCond_4。 -/
def ArithAllDegreesFormCond_91 : Prop := PrimeNeZeroCond_68 → MaxLogCond_4
end Arithmetic.AllDegreesForm
end
end

/- P.M60356 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
variable {p : ℕ} [Fact p.Prime]
/-- 由PFC构造subfieldAux_7。 -/
def subfieldAux_7 (D : ℕ) (t : PFC p) : PFC p := (iterateFrobeniusEquiv (PFC p) p D).symm t
/-- 由Units.map构造adjoinRoot。 -/
def adjoinRoot (D : ℕ) (t : (PFC p)ˣ) : (PFC p)ˣ :=
  Units.map (iterateFrobeniusEquiv (PFC p) p D).symm.toMonoidHom t
/-- 要求所需的c存在。 -/
def AtTopCond_2 (p : ℕ) {L : Type} [CRL L] (x : ℕ → L2F L) (y : L2F L) : Prop :=
  ∃ c : ℝ, ∀ᶠ D in atTop, SuccH (x D) y (c / (p : ℝ) ^ D)
/-- 取该量为ℕ →₀ WittField p。 -/
abbrev IsUnitRealZMODCondCarrier (p : ℕ) [Fact p.Prime] : Type := ℕ →₀ WittField p
/-- 要求所需的l存在。 -/
def IsUnitRealZMODCondCarrier.IsUnitRealZMODCondCond (v : IsUnitRealZMODCondCarrier p) : Prop := ∃ l, IsUnit (v l)
/-- 要求WittField。 -/
def IsUnitRealZMODCondCarrier.RealZMODCond (n : ℕ) (v v' : IsUnitRealZMODCondCarrier p) : Prop := ∀ l, (p : WittField p) ^ n ∣ v l - v' l
/-- 逐点定义mvPolyAux_30。 -/
def mvPolyAux_30 {m : ℕ} (a : VecPow p m) : IsUnitRealZMODCondCarrier p := a.mapRange (fun x => (x.val : WittField p)) (by simp)
/-- 逐点定义sumMvPoly。 -/
def sumMvPoly {m : ℕ} (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p) : IsUnitRealZMODCondCarrier p :=
  v.sum fun l x => x • mvPolyAux_30 (g.1 (bVec l))
/-- 逐点定义wittVectorTeichmuller。 -/
def wittVectorTeichmuller {m : ℕ} (u : List (VecPow p m × PFC p)) : IsUnitRealZMODCondCarrier p :=
  (u.map fun l => WittVector.teichmuller p l.2 • mvPolyAux_30 l.1).sum
/-- 逐点定义submSubfieldSubfield。 -/
def submSubfieldSubfield {m : ℕ} (D : ℕ) (u : List (VecPow p m × PFC p)) : List (VecPow p m × PFC p) :=
  u.map fun l => (l.1, subfieldAux_7 D l.2)
section Abstract
variable {m : ℕ} {Ω : FMS.{0} (PFC p)} {κ : ℝ} (X : SFModules m Ω κ)
/-- 要求所需的c存在。 -/
def SubmSubfieldSubfieldCond_2 : Prop := ∀ u u' : List (VecPow p m × PFC p), (∀ l ∈ u, l.1 0 = 0) →
    (∀ l ∈ u', l.1 0 = 0) →
  (wittVectorTeichmuller u).RealZMODCond (m + 1) (wittVectorTeichmuller u') →
  ∃ c : ℝ, ∀ᶠ D in atTop, SuccH (X.rkEqSm D (submSubfieldSubfield D u)) (X.rkEqSm D (submSubfieldSubfield D u')) (c / (p : ℝ) ^ D)
/-- 要求所需的c存在。 -/
def SubmSubfieldSubfieldCond_3 : Prop := ∀ u : List (VecPow p m × PFC p), ∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D,
  SuccH (X.rkEqSm D (submSubfieldSubfield D u)) (X.rkEqSm D' (submSubfieldSubfield D' u)) (c / (p : ℝ) ^ D)
/-- 汇集pt、word等数据。 -/
structure WordSubmSubfieldSubfieldRule where
  pt : IsUnitRealZMODCondCarrier p → Ω.F
  word : ∀ (u : List (VecPow p m × PFC p)) w, (∀ l ∈ u, l.1 0 = 0) → (wittVectorTeichmuller u).RealZMODCond (m + 1) w →
    AtTopCond_2 p (fun D => X.rkEqSm D (submSubfieldSubfield D u)) (pt w)
  move : ∀ (g : stabPow p m) (w : IsUnitRealZMODCondCarrier p), w 0 = 0 → g.1 (bVec 0) = bVec 0 → valStrictBd g (hyp 1 0) = hyp 1 0 →
    X.a g • pt w = pt (sumMvPoly g w)
  smLeSum : ∀ a (t : (PFC p)ˣ) (w : IsUnitRealZMODCondCarrier p), a ≠ 0 → w 0 = 0 →
    AtTopCond_2 p (fun D => sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • pt w)
      (pt (w.update a (WittVector.teichmuller p (t : PFC p) * w a)))
/-- 汇集line、congr等数据。 -/
structure LineRealZMODCondIntRuleData extends WordSubmSubfieldSubfieldRule X where
  line : IsUnitRealZMODCondCarrier p → ℕ → Ω.F
  congr : ∀ (v v' : IsUnitRealZMODCondCarrier p) j, v 0 = 0 → v' 0 = 0 → v.IsUnitRealZMODCondCond → j ≤ m + 1 →
      v.RealZMODCond (m + 1) v' →
    line v j = line v' j
  int : ∀ (a : VecPow p m) j, a 0 = 0 → SgRk a → j ≤ m + 1 → line (mvPolyAux_30 a) j = X.ζ (isHomMap a j)
  hSubmSubfieldEq : ∀ (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p) j, v 0 = 0 → v.IsUnitRealZMODCondCond → j ≤ m + 1 →
      g.1 (bVec 0) = bVec 0 →
    valStrictBd g (hyp 1 0) = hyp 1 0 → X.a g • line v j = line (sumMvPoly g v) j
  hJLeAdd : ∀ a (t : (PFC p)ˣ) (v : IsUnitRealZMODCondCarrier p) j, a ≠ 0 → v 0 = 0 → v.IsUnitRealZMODCondCond → j ≤ m + 1 →
    AtTopCond_2 p (fun D => sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • line v j)
      (line (v.update a (WittVector.teichmuller p (t : PFC p) * v a)) j)
  swap : ∀ (g : stabPow p m) (i : ℕ) (v : IsUnitRealZMODCondCarrier p) j, v 0 = 0 → v i = 0 → v.IsUnitRealZMODCondCond → j ≤ m + 1 →
    (∀ l, g.1 (bVec l) = bVec (Equiv.swap 0 i l)) → X.a g • line v j = line v j
  overLine : ∀ (v : IsUnitRealZMODCondCarrier p) j, v 0 = 0 → v.IsUnitRealZMODCondCond → j ≤ m + 1 →
      X.Over {N | RkH 1 0 N} (line v j)
  val_sup_add_val_inf : ∀ (v : IsUnitRealZMODCondCarrier p) j, v 0 = 0 → v.IsUnitRealZMODCondCond → j ≤ m + 1 →
    (APF.RMA.box (((APF.RMA.box (line v j) (X.ζ (isHomMap (bVec 0) (m + 1 - j)))))) (X.ζ (eval2 (bVec 0)))) =
        (APF.RMA.box (pt ((p : WittField p) ^ (m + 1 - j) • v)) (X.ζ (eval2 (bVec 0))))
end Abstract
/-- 要求该结论。 -/
def PrimeSubfieldCond_6 (Q : ∀ {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : FMS.{0} (PFC p)} {κ : ℝ}, SFModules m Ω κ →
    Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FMS.{0} (PFC p)) (κ : ℝ) (X : SFModules m Ω κ), p ≠ 2 → Q X
/-- 要求in等条件同时成立。 -/
def PrimeSubfieldCond_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : FMS.{0} (PFC p)) (x : ℕ → M.F),
  ((∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D, SuccH (x D) (x D') (c / (p : ℝ) ^ D)) → ∃ y, AtTopCond_2 p x y) ∧
  (∀ y y', AtTopCond_2 p x y → AtTopCond_2 p x y' → y = y') ∧
  ∀ (y y' : M.F) (c : ℝ), M.mass = 1 → 0 ≤ c → SuccH y y' c → dist y y' ≤ c
/-- 要求WittField等条件同时成立。 -/
def PrimeMatrixCond_8 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (A : Type) [Fintype A]
    [DecidableEq A]
  (Q : Matrix A A (WittField p) → Prop), (∀ a b (c : ℤ), a ≠ b →
      Q (Matrix.transvection a b (c : WittField p))) →
  (∀ a (t : (PFC p)ˣ), Q (Matrix.diagonal
      (Function.update 1 a (WittVector.teichmuller p (t : PFC p))))) → Q 1 →
  (∀ g h, Q g → Q h → Q (g * h)) → (∀ g h, (∀ a b, (p : WittField p) ^ n ∣ g a b - h a b) → Q g → Q h) →
  (∀ a b (x : WittField p), a ≠ b → Q (Matrix.transvection a b x)) ∧ ∀ g, g.det = 1 → Q g
/-- 要求所需的i存在。 -/
def PrimeMatrixCond_7 : Prop := ∀ (p : ℕ) [Fact p.Prime] (A σ : Type) [Fintype A] [DecidableEq A]
    [Fintype σ]
  (w : Matrix σ A (WittField p)), OrthonormalCond w → ∃ (i : σ ↪ A) (g : Matrix (Option A) (Option A) (WittField p)),
      g.det = 1 ∧
    ∀ α, g (some (i α)) none = 0 ∧ ∀ l, g (some (i α)) (some l) = w α l
/-- 要求Nonempty。 -/
def ArithAllDegreesFormCond_15 : Prop := PrimeSubfieldCond_2 → PrimeSubfieldCond_6 fun X => SubmSubfieldSubfieldCond_2 X → SubmSubfieldSubfieldCond_3 X →
    Nonempty (WordSubmSubfieldSubfieldRule X)
/-- 要求Nonempty。 -/
def ArithAllDegreesFormCond_17 : Prop := PrimeSubfieldCond_2 → PrimeMatrixCond_8 → PrimeMatrixCond_7 →
  PrimeSubfieldCond_6 fun X => Nonempty (WordSubmSubfieldSubfieldRule X) → Nonempty (LineRealZMODCondIntRuleData X)
section Rule
variable [NeZero p] {W : ResGG p} {n : ℕ}
/-- 按条件分段定义matrixAux_90。 -/
def matrixAux_90 {A σ : Type} [DecidableEq A] (l : A) (t : (PFC p)ˣ) (w : Matrix σ A (WittField p)) :
    Matrix σ A (WittField p) :=
  Matrix.of fun α k => if k = l then WittVector.teichmuller p (t : PFC p) * w α k else w α k
/-- 要求N.DifferentiableIcc等条件同时成立。 -/
def MatrixSubfieldCond (ζ : BotCases W n) (ξ : SubmZModCarrier W n) {A : Type} [Fintype A] [DecidableEq A]
    (Z : A → MSS → ZMod (p ^ n))
    (l : A) (N : MatMod W.M) : Prop :=
  (∀ a, N.DifferentiableIcc (ζ Z a)) ∧ ∀ {σ : Type} [Fintype σ] (w : Matrix σ A (WittField p)) a (t : (PFC p)ˣ),
      OrthonormalCond w →
    AtTopCond_2 p (fun D => sgSub (N.tor p D (adjoinRoot D t)) • ξ Z w a) (ξ Z (matrixAux_90 l t w) a)
/-- 汇集base、pull等数据。 -/
structure BaseSubmZModRuleData (ζ : BotCases W n) (ξ : SubmZModCarrier W n) : Prop where
  base : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ n)) a,
      LocU (fun ω α => E α ω) →
    ξ E 1 a = ζ E a
  pull : ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype σ]
    (Z : A' → MSS → ZMod (p ^ n)) (L : Matrix A A' ℤ) (w : Matrix σ A (WittField p)) a,
        LocU (fun ω α => Z α ω) →
    LocU (fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) → OrthonormalCond w →
    ξ (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) w a =
        ξ Z (w * L.map (Int.cast : ℤ → WittField p)) a
  zMod_5 : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ n))
      (w : Matrix σ A (WittField p)) a
    (g : sgEquiv), LocU (fun ω α => Z α ω) → OrthonormalCond w → g • ξ Z w a = ξ (fun α => moveVar g (Z α)) w a
  congr : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ n))
      (w w' : Matrix σ A (WittField p)) a,
    LocU (fun ω α => Z α ω) → OrthonormalCond w → (∀ α l, (p : WittField p) ^ n ∣ w α l - w' α l) → ξ Z w a =
        ξ Z w' a
  smLeSum : ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n)) (l : A),
      LocU (fun ω α => Z α ω) →
    ∃ N, MatrixSubfieldCond ζ ξ Z l N
  indepFunGt : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (Z Z' : A → MSS → ZMod (p ^ n)),
    LocU (fun ω α => Z α ω) → LocU (fun ω α => Z' α ω) → ∃ V : B → MSS → ZMod (p ^ n),
      LocU (fun ω α => Sum.elim Z V α ω) ∧ LocU (fun ω α => Sum.elim Z' V α ω) ∧
      ∀ b, ∃ N, MatrixSubfieldCond ζ ξ (Sum.elim Z V) (.inr b) N ∧
          MatrixSubfieldCond ζ ξ (Sum.elim Z' V) (.inr b) N
  mvPDvdEval : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ n)) a (α γ : σ) (i : ℕ)
      (χ : ZMod (p ^ n)),
    α ≠ γ → LocU (fun ω α => E α ω) → (∀ k, subMemL (fun j => a (α, j)) (k + i) ≤
        subMemL (fun j => a (γ, j)) k) →
    ζ (Function.update E α fun ω => E α ω + (p : ZMod (p ^ n)) ^ i * χ * E γ ω) a = ζ E a
end Rule
section CoordinateSystem
variable [NeZero p] {W : ResGG p} {D : DigMod W} (S : PrSys D) (U : Set ℝ) (lam : ℝ≥0) (m : ℕ)
/-- 要求BaseSubmZModRuleData等条件同时成立。 -/
def GamZModCond (ξ : SubmZModCarrier W (m + 1)) : Prop :=
  BaseSubmZModRuleData (S.gramEqDet (gam U) (m + 1)) ξ ∧
      ∀ (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] [DecidableEq A] (i : A ↪ ℕ) (l : A)
    (c : A → ZMod (p ^ (m + 1))), c l = 1 →
    ∃ N, MatrixSubfieldCond (S.gramEqDet (gam U) (m + 1)) ξ
        (Function.update (fun k => isHomE ι (bVec (i k) : VecPow p m)) l
            (isHomE ι (∑ k, c k • bVec (i k) : VecPow p m))) l N ∧
      N.up = S.wittLow (gam U) lam ι (eval2 (∑ k, c k • bVec (i k) : VecPow p m)) ∧ N.degEv =
          S.wittLow (gam U) lam ι (hyp (1 : stabPow p m) (i l))
/-- 要求GamZModCond等条件同时成立。 -/
def LamGamCond (ξ : SubmZModCarrier W (m + 1)) : Prop :=
  GamZModCond S U lam m ξ ∧ BaseSubmZModBotData (S.gramEqDet (gam U) (m + 1)) ξ (wtInner p (gam U) (gam U))
/-- 要求和式恒等式。 -/
def LamSubmCond_2 (ok : ∀ {A : Type}, (A → WittField p) → Prop) : Prop :=
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : SubmZModCarrier W (m + 1)) (finIdx : SubmZModCarrier W (o + 1)),
      LamGamCond S U lam m ξ →
    LamGamCond S U lam o finIdx → ∀ {A : Type} [Fintype A] [DecidableEq A]
        (Z : A → MSS → ZMod (p ^ (m + 1)))
      (w : Matrix Unit A (WittField p)), LocU (fun ω α => Z α ω) → OrthonormalCond w → ok (w ()) →
      finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
               ξ Z w (Pi.single ((), ⟨o, ho⟩) 1)
/-- 要求所需的a存在。 -/
def DerivationMatrixPosValuationData {A : Type} (w : A → WittField p) : Prop := ∃ (a b : A) (c : ℕ) (t : PFC p), a ≠ b ∧ w a = 1 ∧
  w b = (p : WittField p) ^ c * WittVector.teichmuller p t ∧ ∀ k, k ≠ a → k ≠ b → w k = 0
end CoordinateSystem
/-- 要求lam。 -/
def PrimeNeZeroCond_3 (Q : ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {D : DigMod W}, PrSys D →
    Set ℝ → ℝ≥0 → ℕ → Prop) :
    Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) [W.IsDense] (D : DigMod W) (S : PrSys D)
      (U : Set ℝ) (lam : ℝ≥0) (m : ℕ),
    IsOpen U → U ⊆ windowRange p → SrLam p (gam U) lam → Q S U lam m
/-- 要求isHomA恒等式。 -/
def LamSubfieldCond : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_3 fun {p} _ _ {W} _ S U lam m =>
  ∀ (ι : ℕ ↪ ℕ) (Ω : FMS.{0} (PFC p)) (κ : ℝ) (X : SFModules m Ω κ) (φ : Ω.toSMS.Hom W.M.toSMS)
      (hφ : FMS.SubAppH φ)
    (Λ : LineRealZMODCondIntRuleData X) (h : APF.Ultralimits.sgEquiv) (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p) (j : ℕ),
    (∀ N, ModulesH N → isHomA hφ (X.ζ N) = S.wittLow (gam U) lam ι N) → v 0 = 0 → v.IsUnitRealZMODCondCond → j ≤ m + 1 →
        g.1 (bVec 0) = bVec 0 →
    valStrictBd g (hyp 1 0) = hyp 1 0 → (∀ l, v l ≠ 0 → moveVar h (isHomE ι (bVec l : VecPow p m)) = isHomE ι (g.1 (bVec l))) →
    h • isHomA hφ (Λ.line v j) = isHomA hφ (Λ.line (sumMvPoly g v) j)
/-- 要求所需的ξ存在。 -/
def LamCond_4 : Prop := PrimeSubfieldCond_2 → LamSubfieldCond →
    (PrimeSubfieldCond_6 fun X => Nonempty (LineRealZMODCondIntRuleData X)) →
  PrimeNeZeroCond_3 fun S U lam m => ∃ ξ, GamZModCond S U lam m ξ
/-- 要求该结论。 -/
def PrimeNeZeroCond_5 (Q : ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n : ℕ}, BotCases W n →
    SubmZModCarrier W n → ℝ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (n : ℕ) (ζ : BotCases W n) (ξ : SubmZModCarrier W n)
      (κ : ℝ), 0 < n → p ≠ 2 →
    ValMvP ζ κ → BaseSubmZModRuleData ζ ξ → Q ζ ξ κ
/-- 要求PrimeNeZeroCond_5。 -/
def LamCond_3 : Prop := PrimeMatrixCond_8 → PrimeMatrixCond_7 → PrimeNeZeroCond_5 fun _ ξ _ =>
    SubmZModCond_4 ξ
/-- 要求BaseSubmZModBotData。 -/
def LamCond_2 : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_5 fun ζ ξ κ => SubmZModCond_4 ξ → BaseSubmZModBotData ζ ξ κ
/-- 要求SubmZModCond_21。 -/
def LamCond_9 : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_5 fun ζ ξ κ => BaseSubmZModBotData ζ ξ κ → ∀ κ₁ l,
    SmOnePt ζ κ κ₁ l → SubmZModCond_21 ξ l
/-- 要求PrimeNeZeroCond_3。 -/
def LamCond_8 : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_3 fun S U lam m => LamSubmCond_2 S U lam m DerivationMatrixPosValuationData
/-- 要求LamSubmCond_2。 -/
def LamGamCond_4 : Prop := PrimeNeZeroCond_3 fun S U lam m => LamSubmCond_2 S U lam m DerivationMatrixPosValuationData →
    LamSubmCond_2 S U lam m fun _ => True
/-- 要求SubmZModCond_8。 -/
def LamGamCond_2 : Prop := PrimeNeZeroCond_3 fun {p} _ _ _ _ S U lam m =>
    (∀ o, ∃ finIdx, LamGamCond S U lam o finIdx) →
  (LamSubmCond_2 S U lam m fun _ => True) → ∀ ξ, LamGamCond S U lam m ξ →
    SubmZModCond_8 (S.gramEqDet (gam U) (m + 1)) ξ (wtInner p (gam U) (gam U))
/-- 要求SubmZModCond_15。 -/
def PrimeNeZeroCond_28 : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_5 fun ζ ξ κ => SubmZModCond_4 ξ → BaseSubmZModBotData ζ ξ κ →
    SubmZModCond_8 ζ ξ κ →
  SubmZModCond_15 ξ κ
/-- 要求SubmZModCond_25。 -/
def PrimeNeZeroCond_50 : Prop := PrimeNeZeroCond_5 fun ζ ξ κ => BaseSubmZModBotData ζ ξ κ → SubmZModCond_15 ξ κ → SubmZModCond_25 ξ κ
/-- 要求BaseSubmZModRuleData等条件同时成立。 -/
def PrimeNeZeroCond_63 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (c : Core W) (n : ℕ)
    (ζ : BotCases c.W' n)
  (ξ : SubmZModCarrier c.W' n) (κ : ℝ), (BaseSubmZModRuleData ζ ξ → BaseSubmZModRuleData (backA c ζ) fun Z w a =>
      c.evalEqZero2 (ξ Z w a)) ∧
    (SubmZModCond_8 ζ ξ κ → SubmZModCond_8 (backA c ζ) (fun Z w a => c.evalEqZero2 (ξ Z w a)) κ)
/-- 要求所需的ξ存在。 -/
def PrimeNeZeroCond_72 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (c : Core W)
    (D : DigMod c.W') (S : PrSys D)
  (U : Set ℝ) (lam : ℝ≥0) (m : ℕ), IsOpen U → U ⊆ windowRange p → SrLam p (gam U) lam →
    ∃ ξ, FibreTransport (backA c (S.gramEqDet (gam U) (m + 1))) ξ (wtInner p (gam U) (gam U)) lam
/-- 要求PrimeNeZeroCond_68。 -/
def ArithAllDegreesFormCond_71 : Prop := PrimeNeZeroCond_72 → PrimeNeZeroCond_68
/-- 由整数约束推出PrimeNeZeroCond_72。 -/
theorem lamOdd_2 (lim : PrimeSubfieldCond_2) (unifEqRoot : PrimeMatrixCond_8) (frame : PrimeMatrixCond_7)
    (congr : PrimeSubfieldCond_6 fun X => SubmSubfieldSubfieldCond_2 X) (rangeBd2 : PrimeSubfieldCond_6 fun X => SubmSubfieldSubfieldCond_3 X)
    (orbit : ArithAllDegreesFormCond_15)
    (line : ArithAllDegreesFormCond_17) (suppAlg : LamSubfieldCond) (rule : LamCond_4) (transport : LamCond_3)
    (bGt : LamCond_2)
    (modulus : LamCond_9) (leaf : LamCond_8) (cardIffValuationEq : LamGamCond_4) (action : LamGamCond_2)
    (evalEqMap : PrimeNeZeroCond_28)
    (fibre : PrimeNeZeroCond_50) (inc : PrimeNeZeroCond_63) : PrimeNeZeroCond_72 := by
  intro p _ _ W c D S U lam m hU hI ok
  have odd : p ≠ 2 := by have := S.seven_le; omega
  have lines : PrimeSubfieldCond_6 fun X => Nonempty (LineRealZMODCondIntRuleData X) := fun p _ m Ω κ X h =>
    line lim unifEqRoot frame p m Ω κ X h (orbit lim p m Ω κ X h (congr p m Ω κ X h)
        (rangeBd2 p m Ω κ X h))
  have full : ∀ o, ∃ ξ, LamGamCond S U lam o ξ := fun o => by
    obtain ⟨ξ, hξ⟩ := rule lim suppAlg lines p c.W' D S U lam o hU hI ok
    have ex := S.exact hU hI ok (o + 1)
    exact ⟨ξ, hξ, bGt lim p _ _ _ ξ _ o.succ_pos odd ex hξ.1
        (transport unifEqRoot frame p _ _ _ ξ _ o.succ_pos odd ex hξ.1)⟩
  obtain ⟨ξ, hξ⟩ := full m
  have act : SubmZModCond_8 (S.gramEqDet (gam U) (m + 1)) ξ (wtInner p (gam U) (gam U)) :=
    action p c.W' D S U lam m hU hI ok full
      (cardIffValuationEq p c.W' D S U lam m hU hI ok (leaf lim p c.W' D S U lam m hU hI ok)) ξ hξ
  have ex := (S.exact hU hI ok (m + 1)).evalEqZero2 c
  have rule' := (inc p W c _ _ ξ (wtInner p (gam U) (gam U))).1 hξ.1.1
  have act' : SubmZModCond_8 _ (fun Z w a => c.evalEqZero2 (ξ Z w a)) _ := (inc p W c _ _ ξ _).2 act
  have tr : SubmZModCond_4 fun Z w a => c.evalEqZero2 (ξ Z w a) :=
      transport unifEqRoot frame p _ _ _ _ _ m.succ_pos odd ex rule'
  have fr := bGt lim p _ _ _ _ _ m.succ_pos odd ex rule' tr
  have isUnitComap : SubmZModCond_15 (fun Z w a => c.evalEqZero2 (ξ Z w a)) _ :=
      evalEqMap lim p _ _ _ _ _ m.succ_pos odd ex rule' tr fr act'
  exact ⟨_, ex, fr, modulus lim p _ _ _ _ _ m.succ_pos odd ex rule' fr _ _
      (smulGram c (S.lam3 ok.pf ok.le)), isUnitComap,
    fibre p _ _ _ _ _ m.succ_pos odd ex rule' fr isUnitComap, tr, act'⟩
end Arithmetic.AllDegreesForm
end
end

/- P.M71539 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.FramesCore
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ}
/-- 要求和式恒等式。 -/
def SubmZModCond_11 (ξ : SubmZModCarrier W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ n))
      (w : Matrix σ A (WittField p)) a b,
    LocU (fun ω α => Z α ω) → OrthonormalCond w → ξ Z w (a + b) = (APF.RMA.box (ξ Z w a) (ξ Z w b))
/-- 要求两项恒等式。 -/
def SubmZModCond_12 (ξ : SubmZModCarrier W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ n))
      (w : Matrix σ A (WittField p))
    (t : ℝ≥0) a, LocU (fun ω α => Z α ω) → OrthonormalCond w → ξ Z w (t • a) = t • ξ Z w a
/-- 要求cPair恒等式。 -/
def SubmZModCond_13 (ξ : SubmZModCarrier W n) (κ : ℝ) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → MSS → ZMod (p ^ n))
    (w : Matrix σ A (WittField p)) a b, LocU (fun ω α => Z α ω) → OrthonormalCond w →
    cPair (ξ Z w a) (ξ Z w b) = ∑ x, ∑ y, (a x : ℝ) * Ultralimits.cardEqT σ n κ x y * b y
/-- 要求w.submatrix恒等式。 -/
def SubmZModCond_17 (ξ : SubmZModCarrier W n) : Prop :=
  ∀ {A σ τ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [Fintype τ] (Z : A → MSS → ZMod (p ^ n))
    (w : Matrix σ A (WittField p)) (i : τ ↪ σ) a, LocU (fun ω α => Z α ω) → OrthonormalCond w →
        (∀ q, q.1 ∉ Set.range i → a q = 0) →
    ξ Z w a = ξ Z (w.submatrix i id) fun q => a (i q.1, q.2)
/-- 要求SubEqCases。 -/
def SmMod7 (ξ : SubmZModCarrier W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ n))
      (w : Matrix σ A (WittField p)) a,
    LocU (fun ω α => Z α ω) → OrthonormalCond w → SubEqCases (ξ Z w a)
/-- 要求乘积恒等式。 -/
def SubmZModCond_10 (ξ : SubmZModCarrier W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MSS → ZMod (p ^ n))
      (w : Matrix σ A (WittField p)) a
    (u : σ → WittField p), LocU (fun ω α => Z α ω) → OrthonormalCond w → (∀ α, IsUnit (u α)) →
    ξ Z (Matrix.of fun α l => u α * w α l) a = ξ Z w a
/-- 要求幂恒等式。 -/
def SubmZModCond_19 (ξ : SubmZModCarrier W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → MSS → ZMod (p ^ n))
    (w : Matrix σ A (WittField p)) a (α γ : σ) (i : ℕ) (χ : WittField p), α ≠ γ → LocU (fun ω α => Z α ω) →
        OrthonormalCond w →
    (∀ m, subMemL (fun j => a (α, j)) (m + i) ≤ subMemL (fun j => a (γ, j)) m) →
    ξ Z (w.updateRow α (w α + ((p : WittField p) ^ i * χ) • w γ)) a = ξ Z w a
/-- 要求距离的上界。 -/
def SubmZModCond_20 (ξ : SubmZModCarrier W n) (l : ℝ≥0) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z Z' : A → MSS → ZMod (p ^ n))
      (v : Matrix Unit A (WittField p)) (j : Fin n),
    LocU (fun ω α => Z α ω) → LocU (fun ω α => Z' α ω) → OrthonormalCond v →
    dist (ξ Z v (Pi.single ((), j) 1)) (ξ Z' v (Pi.single ((), j) 1)) ≤
      4 * (l * n) * ∑ α, √(ResGeo.H fun ω => Z α ω - Z' α ω)
/-- 按条件分段定义matrixAux_184。 -/
def matrixAux_184 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (l : A) (c : ℕ)
    (t : ResGeo.PFC p) :
    Matrix Unit (A ⊕ B) (WittField p) :=
  Matrix.of fun _ x => if x = Sum.inr b then 1 else if x =
      Sum.inl l then (p : WittField p) ^ c * WittVector.teichmuller p t else 0
/-- 要求IsUnit等条件同时成立。 -/
def MatAlg (ξ : SubmZModCarrier W n) {B : Type} [Fintype B] [DecidableEq B]
    (g : Matrix B B (WittField p)) : Prop :=
  IsUnit g.det ∧ ∀ (Z : B → MSS → ZMod (p ^ n)) {I : Type} {τ : I → Type} [∀ i, Fintype (τ i)]
      [Finite I]
    (L : ∀ i, Matrix (τ i) B (WittField p)) (a : ∀ i, τ i × Fin n → ℝ≥0), LocU (fun ω α => Z α ω) →
        (∀ i, OrthonormalCond (L i)) →
    ∃ E : B → MSS → ZMod (p ^ n), LocU (fun ω α => E α ω) ∧ ∀ ε > 0,
      ∃ (Φ Ψ : W.M.toSMS.Hom W.M.toSMS) (hΦ : FMS.SubAppH Φ) (hΨ : FMS.SubAppH Ψ),
        (∀ y, isHomA hΦ (isHomA hΨ y) = y) ∧ ∀ i,
            SuccH (isHomA hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε
end Arithmetic.AllDegreesForm.FibreTransport.FramesCore
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.FramesCore
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)
/-- 要求PrimeNeZeroCond_5等条件同时成立。 -/
def MatrixCond_24 : Prop := PrimeNeZeroCond_5 fun _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B],
  MatAlg ξ (1 : Matrix B B (WittField _)) ∧ ∀ g h : Matrix B B (WittField _), MatAlg ξ g → MatAlg ξ h →
      MatAlg ξ (g * h)
/-- 要求MatAlg。 -/
def MatrixCond_21 : Prop := PrimeNeZeroCond_5 fun {p} _ _ {_} {n} _ ξ _ =>
    ∀ {B : Type} [Fintype B] [DecidableEq B]
  (g h : Matrix B B (WittField p)), (∀ a b, (p : WittField p) ^ n ∣ g a b - h a b) → MatAlg ξ g → MatAlg ξ h
/-- 要求MatAlg。 -/
def MatrixTransvectionCond : Prop := PrimeNeZeroCond_5 fun {p} _ _ _ _ _ ξ _ =>
    ∀ {B : Type} [Fintype B] [DecidableEq B]
  (a b : B) (c : ℤ), a ≠ b → MatAlg ξ (Matrix.transvection a b (c : WittField p))
/-- 要求PrimeNeZeroCond_5。 -/
def SubfieldMatrixCond : Prop := PrimeNeZeroCond_5 fun {p} _ _ _ _ _ ξ _ =>
    ∀ {B : Type} [Fintype B] [DecidableEq B]
  (a : B) (t : (ResGeo.PFC p)ˣ), MatAlg ξ
      (Matrix.diagonal (Function.update 1 a (WittVector.teichmuller p (t : ResGeo.PFC p))))
/-- 要求SubmZModCond_4。 -/
def MatrixDetCond_9 : Prop := PrimeMatrixCond_7 → PrimeNeZeroCond_5 fun {p} _ _ _ _ _ ξ _ =>
  (∀ {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (WittField p)), g.det = 1 → MatAlg ξ g) →
      SubmZModCond_4 ξ
end Arithmetic.AllDegreesForm.FibreTransport.FramesCore
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.FramesCore
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)
/-- 要求SubmZModCond_11等条件同时成立。 -/
def ArithAllDegreesFormCond_11 : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_5 fun _ ξ _ => SubmZModCond_4 ξ → SubmZModCond_11 ξ ∧ SubmZModCond_12 ξ
/-- 要求SubmZModCond_13。 -/
def ArithAllDegreesFormCond_10 : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_5 fun _ ξ κ => SubmZModCond_4 ξ → SubmZModCond_13 ξ κ
/-- 要求SubmZModCond_17。 -/
def ArithAllDegreesFormCond_2 : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_5 fun _ ξ _ => SubmZModCond_4 ξ → SubmZModCond_17 ξ
/-- 要求SmMod7。 -/
def SystemLeadCond_2 : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_5 fun _ ξ _ => SubmZModCond_4 ξ → SmMod7 ξ
/-- 要求乘积恒等式。 -/
def MatrixIsUnitCond : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_5 fun {p} _ _ _ {n} ζ ξ _ => SubmZModCond_4 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (WittField p)) (a : σ × Fin n → ℝ≥0),
      IsUnit M.det →
    (∀ E : σ → MSS → ZMod (p ^ n), LocU (fun ω α => E α ω) → ξ E M a = ζ E a) →
    ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n)) (w : Matrix σ A (WittField p)),
      LocU (fun ω α => Z α ω) → OrthonormalCond w → ξ Z (M * w) a = ξ Z w a
/-- 要求Matrix.diagonal恒等式。 -/
def SubmZModCond_6 : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_5 fun {p} _ _ _ {n} ζ ξ _ => SubmZModCond_4 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ n)) a
      (t : σ → (ResGeo.PFC p)ˣ),
    LocU (fun ω α => E α ω) → ξ E (Matrix.diagonal fun α =>
        WittVector.teichmuller p (t α : ResGeo.PFC p)) a = ζ E a
/-- 要求Matrix.diagonal恒等式。 -/
def SubmZModCond_18 : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_5 fun {p} _ _ _ {n} ζ ξ _ => SubmZModCond_4 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ n)) a (u : σ → WittField p),
    LocU (fun ω α => E α ω) → (∀ α, (p : WittField p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a
/-- 要求SubmZModCond_10。 -/
def ArithAllDegreesFormCond_3 : Prop := PrimeSubfieldCond_2 → MatrixIsUnitCond → SubmZModCond_6 → SubmZModCond_18 →
  PrimeNeZeroCond_5 fun _ ξ _ => SubmZModCond_4 ξ → SubmZModCond_10 ξ
/-- 要求幂恒等式。 -/
def SubmZModCond_9 : Prop := PrimeSubfieldCond_2 → PrimeNeZeroCond_5 fun {p} _ _ _ {n} ζ ξ _ => SubmZModCond_4 ξ →
    SubmZModCond_10 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod (p ^ n)) a (α γ : σ) (i : ℕ)
      (χ : WittField p), α ≠ γ →
    LocU (fun ω α => E α ω) → (∀ m, subMemL (fun j => a (α, j)) (m + i) ≤ subMemL (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (WittField p)).updateRow α (Pi.single α (1 : WittField p) + ((p : WittField p) ^ i * χ) •
        (Pi.single γ (1 : WittField p) : σ → WittField p))) a = ζ E a
/-- 要求SubmZModCond_19。 -/
def ArithAllDegreesFormCond_4 : Prop := PrimeSubfieldCond_2 → MatrixIsUnitCond → SubmZModCond_9 → PrimeNeZeroCond_5 fun _ ξ _ =>
    SubmZModCond_4 ξ → SubmZModCond_10 ξ →
  SubmZModCond_19 ξ
end Arithmetic.AllDegreesForm.FibreTransport.FramesCore
end
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.FramesCore
open Arithmetic.AllDegreesForm
/-- 由unifEqRoot推出LamCond_3。 -/
theorem frameRule (mul : MatrixCond_24) (congr : MatrixCond_21) (fderivEqAdd : MatrixTransvectionCond)
    (sc : SubfieldMatrixCond)
    (fin : MatrixDetCond_9) : LamCond_3 := by
  intro unifEqRoot frame p _ _ W n ζ ξ κ hn hp ex rule
  refine fin frame p W n ζ ξ κ hn hp ex rule ?_
  intro B _ _ g hg
  have hm := mul p W n ζ ξ κ hn hp ex rule (B := B)
  exact (unifEqRoot p n B (fun g => MatAlg ξ g) (fun a b c hab => fderivEqAdd p W n ζ ξ κ hn hp ex rule a b c hab)
    (fun a t => sc p W n ζ ξ κ hn hp ex rule a t) hm.1 hm.2
    (fun g h hgh hg => congr p W n ζ ξ κ hn hp ex rule g h hgh hg)).2 g hg
/-- 由lim推出LamCond_2。 -/
theorem limRule (gramAux_6 : ArithAllDegreesFormCond_11) (gram : ArithAllDegreesFormCond_10) (sub : ArithAllDegreesFormCond_2) (normal : SystemLeadCond_2)
    (gramAux_8 : MatrixIsUnitCond)
    (lamVec : SubmZModCond_6) (one : SubmZModCond_18) (unit : ArithAllDegreesFormCond_3) (gramAux_7 : SubmZModCond_9)
    (mvPDvdEval : ArithAllDegreesFormCond_4) :
    LamCond_2 := by
  intro lim p _ _ W n ζ ξ κ hn hp ex rule tr
  have u : SubmZModCond_10 ξ := unit lim gramAux_8 lamVec one p W n ζ ξ κ hn hp ex rule tr
  have as : SubmZModCond_11 ξ ∧ SubmZModCond_12 ξ := gramAux_6 lim p W n ζ ξ κ hn hp ex rule tr
  exact ⟨rule.base, rule.pull, rule.zMod_5, as.1, as.2, gram lim p W n ζ ξ κ hn hp ex rule tr,
    sub lim p W n ζ ξ κ hn hp ex rule tr, normal lim p W n ζ ξ κ hn hp ex rule tr, u,
    mvPDvdEval lim gramAux_8 gramAux_7 p W n ζ ξ κ hn hp ex rule tr u⟩
end Arithmetic.AllDegreesForm.FibreTransport.FramesCore
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.FramesCore
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)
namespace MatrixCond_24
variable {p : ℕ} [Fact p.Prime] {W : ResGeo.ResGG p} {n : ℕ}
/-- 用外延性验证OrthonormalCond。 -/
theorem wittVectorConstantCoeff_2 {σ B : Type} [Fintype B] [DecidableEq B] {L : Matrix σ B (WittField p)}
    {g : Matrix B B (WittField p)}
    (hL : OrthonormalCond L) (hg : IsUnit g.det) : OrthonormalCond (L * g) := by
  set r : WittField p →+* ResGeo.PFC p := WittVector.constantCoeff with hr
  have hu : IsUnit (g.map r) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simpa [RingHom.map_det] using hg.map r
  have hinj : LinearMap.ker (Matrix.vecMulLinear (g.map r)) = ⊥ :=
    LinearMap.ker_eq_bot.2 (Matrix.vecMul_injective_of_isUnit hu)
  have key := hL.map' _ hinj
  unfold OrthonormalCond
  convert key using 1
  ext α l
  simp only [Matrix.mul_apply, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct,
      Function.comp_apply, Matrix.map_apply]
  simp only [hr, ← WittVector.constantCoeff_apply, map_sum, map_mul]
/-- 逐点验证isHomA恒等式。 -/
theorem isHomogeneousEqX (x : W.M.F) : isHomA (FMS.SubAppH.idA W.M) x = x := L2F.ext (funext fun _ => rfl)
/-- 逐点验证isHomA恒等式。 -/
theorem isHomogeneousEq_2 {φ ψ : W.M.toSMS.Hom W.M.toSMS} (hφ : FMS.SubAppH φ) (hψ : FMS.SubAppH ψ)
    (x : W.M.F) :
    isHomA (hφ.comp hψ) x = isHomA hψ (isHomA hφ x) := L2F.ext (funext fun _ => rfl)
/-- 由x.anti推出SuccH。 -/
theorem antiSubLeSelf (x : W.M.F) {c : ℝ} (hc : 0 ≤ c) : SuccH x x c :=
  ⟨fun _ => x.anti (sub_le_self _ hc), fun _ => x.anti (sub_le_self _ hc)⟩
/-- 整理多项式得SuccH。 -/
theorem valStrictBd3 {x y z : W.M.F} {c c' : ℝ} (h : SuccH x y c) (h' : SuccH y z c') :
    SuccH x z (c + c') :=
  ⟨fun a => (h.1 a).trans ((h'.1 (a - c)).trans_eq (congrArg z.step (by ring))),
    fun a => (h'.2 a).trans ((h.2 (a - c')).trans_eq (congrArg x.step (by ring)))⟩
/-- 改写后证明MatAlg。 -/
theorem matrixAux_225 (ξ : SubmZModCarrier W n) {B : Type} [Fintype B] [DecidableEq B] :
    MatAlg ξ (1 : Matrix B B (WittField p)) := by
  refine ⟨by simp, fun Z I τ _ _ L a hZImpl _ => ⟨Z, hZImpl, fun ε hε => ?_⟩⟩
  refine ⟨SMS.Hom.idA _, SMS.Hom.idA _, FMS.SubAppH.idA W.M, FMS.SubAppH.idA W.M,
      fun y => by rw [isHomogeneousEqX, isHomogeneousEqX],
    fun i => ?_⟩
  rw [isHomogeneousEqX, Matrix.mul_one]
  exact antiSubLeSelf _ hε.le
/-- 改写后证明MatAlg。 -/
theorem rAux (ξ : SubmZModCarrier W n) {B : Type} [Fintype B] [DecidableEq B]
    {g h : Matrix B B (WittField p)}
    (hg : MatAlg ξ g) (hh : MatAlg ξ h) : MatAlg ξ (g * h) := by
  refine ⟨by rw [Matrix.det_mul]; exact hg.1.mul hh.1, fun Z I τ _ _ L a hZImpl hL => ?_⟩
  obtain ⟨optionAux_2, idealSpan_49, closedBallMembership⟩ := hh.2 Z (fun i => L i * g) a hZImpl (fun i => wittVectorConstantCoeff_2 (hL i) hg.1)
  obtain ⟨AevalCond_6, natural39, valRingAux_2⟩ := hg.2 optionAux_2 L a idealSpan_49 hL
  refine ⟨AevalCond_6, natural39, fun ε hε => ?_⟩
  obtain ⟨hHalfPos_2, hHalfPos_4, hHomogEq_2, hcommAux, hHalfPos_3, hRat⟩ := closedBallMembership (ε / 2) (half_pos hε)
  obtain ⟨hValRingHalfPos_2, hSAAux, quotAux_5, hValRingHalfPos, hValRingHalfPos_3, hValRingHalfPos_4⟩ := valRingAux_2 (ε / 2) (half_pos hε)
  refine ⟨hHalfPos_2.comp hValRingHalfPos_2, hSAAux.comp hHalfPos_4, quotAux_5.comp hHomogEq_2, hcommAux.comp hValRingHalfPos, fun y => ?_, fun i => ?_⟩
  · rw [isHomogeneousEq_2 hcommAux hValRingHalfPos, isHomogeneousEq_2 quotAux_5 hHomogEq_2, hValRingHalfPos_3, hHalfPos_3]
  · have step := valStrictBd3 ((PPM.isHomIff hHomogEq_2).2 (hValRingHalfPos_4 i)) (hRat i)
    rw [add_halves, ← isHomogeneousEq_2 quotAux_5 hHomogEq_2, Matrix.mul_assoc] at step
    exact step
end MatrixCond_24
/-- 由matrixAux_225推出MatrixCond_24。 -/
theorem matrixCond_21 : MatrixCond_24 := by
  intro p _ _ W n ζ ξ κ _ _ _ _ B _ _
  exact ⟨MatrixCond_24.matrixAux_225 ξ, fun _ _ hg hh => MatrixCond_24.rAux ξ hg hh⟩
end Arithmetic.AllDegreesForm.FibreTransport.FramesCore
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.FramesCore
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
open APF.PPM (SubEqCases SuccH isHomA)
namespace MatrixCond_21
variable {p : ℕ} [Fact p.Prime]
/-- 改写后证明constantCoeff恒等式。 -/
theorem wittVectorEq_68 {n : ℕ} (hn : 0 < n) {x y : WittField p}
    (hxy : (p : WittField p) ^ n ∣ x - y) :
    WittVector.constantCoeff x = WittVector.constantCoeff y := by
  obtain ⟨c, hc⟩ := hxy
  have hp : WittVector.constantCoeff (p : WittField p) = 0 := by
    rw [map_natCast]; exact CharP.cast_eq_zero _ p
  have h := congrArg (WittVector.constantCoeff (p := p) (R := ResGeo.PFC p)) hc
  rw [map_sub, map_mul, map_pow, hp, zero_pow hn.ne', zero_mul] at h
  exact sub_eq_zero.mp h
/-- 用外延性验证g.map恒等式。 -/
theorem wittVectorEq_80 {B : Type} {n : ℕ} (hn : 0 < n) {g h : Matrix B B (WittField p)}
    (hgh : ∀ a b, (p : WittField p) ^ n ∣ g a b - h a b) :
    g.map WittVector.constantCoeff = h.map WittVector.constantCoeff :=
  Matrix.ext fun a b => wittVectorEq_68 hn (hgh a b)
/-- 改写后证明constantCoeff恒等式。 -/
theorem wittVectorEq_22 {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (WittField p)) :
    WittVector.constantCoeff g.det = (g.map WittVector.constantCoeff).det := by
  rw [RingHom.map_det]; rfl
/-- 逐点验证OrthonormalCond。 -/
theorem wittVectorConstantCoeff_2 {B σ : Type} [Fintype B] [DecidableEq B] {L : Matrix σ B (WittField p)}
    {g : Matrix B B (WittField p)}
    (hL : OrthonormalCond L) (hg : IsUnit g.det) : OrthonormalCond (L * g) := by
  set g' := g.map (WittVector.constantCoeff (p := p) (R := ResGeo.PFC p))
  have hg' : IsUnit g' := by
    rw [Matrix.isUnit_iff_isUnit_det, ← wittVectorEq_22]; exact hg.map _
  have hrows : (fun α l => ((L * g) α l).coeff 0) =
      fun α => Matrix.vecMulLinear g' (fun l => (L α l).coeff 0) := by
    funext α l
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.mul_apply, g',
        Matrix.map_apply,
      ← WittVector.constantCoeff_apply, map_sum, map_mul]
  unfold OrthonormalCond
  rw [hrows]
  refine LinearIndependent.map' hL _ (LinearMap.ker_eq_bot.mpr ?_)
  exact Matrix.vecMul_injective_iff_isUnit.mpr hg'
/-- 改写后证明WittField。 -/
theorem powDvdMul_3 {B σ : Type} [Fintype B] {n : ℕ} (L : Matrix σ B (WittField p))
    {g h : Matrix B B (WittField p)}
    (hgh : ∀ a b, (p : WittField p) ^ n ∣ g a b - h a b) (α : σ) (l : B) :
    (p : WittField p) ^ n ∣ (L * g) α l - (L * h) α l := by
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun k _ => by rw [← mul_sub]; exact dvd_mul_of_dvd_right (hgh k l) _
end MatrixCond_21
open MatrixCond_21 in
/-- 改写后证明MatrixCond_21。 -/
theorem wittVectorIsUnitOfCoeffZeroNeZero : MatrixCond_21 := by
  intro p _ _ W n ζ ξ κ hn _ _ hξ B _ _ g h hgh hg
  obtain ⟨hdetAux, homMove⟩ := hg
  refine ⟨?_, fun Z I τ _ _ L a hZImpl hL => ?_⟩
  · refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    rw [← WittVector.constantCoeff_apply, wittVectorEq_22, ← wittVectorEq_80 hn hgh,
        ← wittVectorEq_22]
    exact (hdetAux.map WittVector.constantCoeff).ne_zero
  · obtain ⟨E, hE, valuationAlgebraMap_5⟩ := homMove Z L a hZImpl hL
    refine ⟨E, hE, fun ε hε => ?_⟩
    obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, hpts⟩ := valuationAlgebraMap_5 ε hε
    refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun i => ?_⟩
    have hc := hξ.congr Z (L i * g) (L i * h) (a i) hZImpl (wittVectorConstantCoeff_2 (hL i) hdetAux)
        (powDvdMul_3 (L i) hgh)
    have hi : SuccH (isHomA hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε := hpts i
    rw [hc] at hi
    exact hi
end Arithmetic.AllDegreesForm.FibreTransport.FramesCore
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.FramesCore
open APF APF.ResGeo Arithmetic.AllDegreesForm
/-- 用外延性验证Matrix.transvection恒等式。 -/
private theorem matrixEq_504 {B R : Type} [Fintype B] [DecidableEq B] [CommRing R]
    (a b : B) (c : ℤ) :
    (Matrix.transvection a b c).map (Int.cast : ℤ → R) = Matrix.transvection a b (c : R) := by
  ext i j
  simp only [Matrix.transvection, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply]
  split_ifs <;> simp
/-- 由Matrix.transvection构造toFunMatrix。 -/
private def toFunMatrix {B R : Type} [Fintype B] [DecidableEq B] [CommRing R] {a b : B}
    (hab : a ≠ b) (c : R) :
    (B → R) ≃ (B → R) where
  toFun v := (Matrix.transvection a b c).mulVec v
  invFun v := (Matrix.transvection a b (-c)).mulVec v
  left_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.transvection_mul_transvection_same a b hab, neg_add_cancel,
      Matrix.transvection_zero, Matrix.one_mulVec]
  right_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.transvection_mul_transvection_same a b hab, add_neg_cancel,
      Matrix.transvection_zero, Matrix.one_mulVec]
/-- 逐点验证该结论。 -/
theorem matrixDetTransvectionOfNe : MatrixTransvectionCond := by
  intro p _ _ W n ζ ξ κ _ _ _ hξ B _ _ a b c hab
  refine ⟨by rw [Matrix.det_transvection_of_ne a b hab]; exact isUnit_one, ?_⟩
  intro Z I τ _ _ L x hZImpl hL
  have hE : LocU (fun ω α => ∑ β, ((Matrix.transvection a b c : Matrix B B ℤ) α β : ZMod (p ^ n)) *
      Z β ω) := by
    have key : (fun ω α => ∑ β, ((Matrix.transvection a b c : Matrix B B ℤ) α β : ZMod (p ^ n)) *
        Z β ω) =
        fun ω => toFunMatrix hab (c : ZMod (p ^ n)) fun α => Z α ω := by
      funext ω α
      show _ = (Matrix.transvection a b (c : ZMod (p ^ n))).mulVec _ α
      rw [← matrixEq_504]
      rfl
    rw [key]
    exact ExpDep.smIndep hZImpl _
  have hidAux : ∀ y, PPM.isHomA (FMS.SubAppH.idA W.M) y = y := fun y => rfl
  refine ⟨_, hE, fun ε hε => ⟨SMS.Hom.idA _, SMS.Hom.idA _, FMS.SubAppH.idA _, FMS.SubAppH.idA _,
    fun y => by rw [hidAux, hidAux], fun i => ?_⟩⟩
  have hp := hξ.pull Z _ (L i) (x i) hZImpl hE (hL i)
  rw [matrixEq_504] at hp
  rw [hidAux]
  convert PPM.SuccH.reflA (ξ Z (L i * Matrix.transvection a b (c : WittField p)) (x i)) hε.le using 2
end Arithmetic.AllDegreesForm.FibreTransport.FramesCore
end
end
end

/- P.M31360 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open Arithmetic.AllDegreesForm
/-- 要求PrimeSubfieldCond_6。 -/
def ArithAllDegreesFormCond_9 : Prop := PrimeSubfieldCond_6 fun X => SubmSubfieldSubfieldCond_2 X
/-- 要求PrimeSubfieldCond_6。 -/
def ArithAllDegreesFormCond_41 : Prop := PrimeSubfieldCond_6 fun X => SubmSubfieldSubfieldCond_3 X
end Arithmetic.AllDegreesForm.FibreTransport
end
end

/- P.M33362 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
section
open Filter Topology
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.PPM
namespace PrimeSubfieldCond_2
variable {L : Type} [CRL L]
/-- 由L2F.distLeMul4推出距离的上界。 -/
theorem distBd35 {x y : L2F L} {δ : ℝ} (hδ : 0 ≤ δ) (h : SuccH x y δ) : dist x y ≤
    δ * √(totalRank L) :=
  L2F.distLeMul4 hδ (fun a => h.1 a) fun a => h.2 a
/-- 用外延性验证IsClosed。 -/
theorem isClosedAux_8 (x : L2F L) (δ : ℝ) : IsClosed {z : L2F L | SuccH x z δ} := by
  have eq : {z : L2F L | SuccH x z δ} = {z | x.shift (-δ) ≤ z} ∩ {z | z ≤ x.shift δ} := by
    ext z
    refine ⟨fun h => ⟨fun a => ?_, fun a => h.2 a⟩, fun h => ⟨fun a => ?_, fun a => h.2 a⟩⟩
    · simpa only [L2F.natAbsEqStep, sub_neg_eq_add, add_sub_cancel_right] using h.1 (a + δ)
    · simpa only [L2F.natAbsEqStep, sub_neg_eq_add, sub_add_cancel] using h.1 (a - δ)
  rw [eq]
  exact (L2F.clBd.preimage (continuous_const.prodMk continuous_id)).inter
    (L2F.clBd.preimage (continuous_id.prodMk continuous_const))
/-- 由div_atTop推出Tendsto。 -/
theorem tendstoPeriodic (p : ℕ) [Fact p.Prime] (C : ℝ) :
    Tendsto (fun D : ℕ => C / (p : ℝ) ^ D) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
      (by exact_mod_cast (Fact.out : p.Prime).one_lt))
/-- 沿滤子验证y'恒等式。 -/
theorem xEqY_2 (p : ℕ) [Fact p.Prime] {y y' : L2F L} {c : ℝ}
    (h : ∀ᶠ D in atTop, SuccH y y' (c / (p : ℝ) ^ D)) : y = y' := by
  have lim := (tendstoPeriodic p |c|).mul_const √(totalRank L)
  rw [zero_mul] at lim
  refine dist_le_zero.1 (ge_of_tendsto lim ?_)
  filter_upwards [h] with D hD
  have pos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
  exact distBd35 (div_nonneg (abs_nonneg c) pos.le)
    (hD.mono (div_le_div_of_nonneg_right (le_abs_self c) pos.le))
end PrimeSubfieldCond_2
open PrimeSubfieldCond_2 in
/-- 沿滤子验证PrimeSubfieldCond_2。 -/
theorem hyPos : PrimeSubfieldCond_2 := by
  intro p _ M x
  refine ⟨fun ⟨c, hc⟩ => ?_, fun y y' ⟨c, hy⟩ ⟨c', hy'⟩ => ?_, fun y y' c hm hc h => ?_⟩
  · have pos : ∀ D : ℕ, (0 : ℝ) < (p : ℝ) ^ D :=
        fun D => pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
    have rangeBd2 : CauchySeq x := by
      refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
      obtain ⟨D, hD, small⟩ := (hc.and ((tendstoPeriodic p |c|).mul_const √(totalRank (M.Sub Unit))
        |>.eventually (gt_mem_nhds (by rwa [zero_mul])))).exists
      refine ⟨D, fun D' hD' => ?_⟩
      rw [dist_comm]
      exact (distBd35 (div_nonneg (abs_nonneg c) (pos D).le)
        ((hD D' hD').mono (div_le_div_of_nonneg_right (le_abs_self c) (pos D).le))).trans_lt small
    have := L2F.completeSpace (L := M.Sub Unit)
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete rangeBd2
    refine ⟨y, c, ?_⟩
    filter_upwards [hc] with D hD
    exact (isClosedAux_8 (x D) _).mem_of_tendsto hy ((eventually_ge_atTop D).mono hD)
  · refine xEqY_2 p (c := c + c') ?_
    filter_upwards [hy, hy'] with D hD hD'
    simpa only [add_div] using hD.symm.trans hD'
  · have bound := distBd35 hc h
    rwa [show totalRank (M.Sub Unit) = 1 from hm, Real.sqrt_one, mul_one] at bound
end Arithmetic.AllDegreesForm
end
end
noncomputable section
namespace Arithmetic.AllDegreesForm
namespace PrimeMatrixCond_7
open APF.ResGeo (PFC)
variable {p : ℕ} [Fact p.Prime]
/-- 化简后证明所需的i存在。 -/
theorem linearIndependentEqCoeff {A σ : Type} [Fintype A] (w : Matrix σ A (WittField p)) (hw : OrthonormalCond w) :
    ∃ (i : σ ↪ A) (v : A → A → PFC p), LinearIndependent (PFC p) v ∧ ∀ α l, v (i α) l =
        (w α l).coeff 0 := by
  let r : σ → A → PFC p := fun α l => (w α l).coeff 0
  have hr : LinearIndependent (PFC p) r := hw
  have hs : LinearIndepOn (PFC p) id (Set.range r) :=
      (linearIndepOn_id_range_iff hr.injective).mpr hr
  let B := Module.Basis.extend hs
  let e := B.indexEquiv (Pi.basisFun (PFC p) A)
  let j : σ ↪ hs.extend (Set.subset_univ _) :=
    ⟨fun α => ⟨r α, hs.subset_extend _ (Set.mem_range_self α)⟩, fun a b h =>
        hr.injective (congrArg Subtype.val h)⟩
  refine ⟨j.trans e.toEmbedding, fun a => (e.symm a : A → PFC p), ?_, fun α l => ?_⟩
  · have hB := B.linearIndependent.comp e.symm e.symm.injective
    rwa [Module.Basis.coe_extend] at hB
  · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    rfl
/-- 用外延性验证IsUnit。 -/
theorem isUnitDet_11 {A : Type} [Fintype A] [DecidableEq A] (h : Matrix A A (WittField p))
    (v : A → A → PFC p)
    (hvAux : LinearIndependent (PFC p) v) (hh : ∀ a l, (h a l).coeff 0 = v a l) : IsUnit h.det := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have hmapAux : (WittVector.constantCoeff : WittField p →+* PFC p).mapMatrix h = Matrix.of v := by
    ext a l
    simp [WittVector.constantCoeff_apply, hh]
  have hdetAux : h.det.coeff 0 = (Matrix.of v).det := by
    rw [← hmapAux, ← RingHom.map_det, WittVector.constantCoeff_apply]
  rw [hdetAux]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp hvAux)).ne_zero
/-- 用外延性验证Matrix.det为一。 -/
theorem matrixEqOne_50 {A : Type} [Fintype A] [DecidableEq A] (h : Matrix A A (WittField p))
    (hu : IsUnit h.det) :
    Matrix.det (fun x y : Option A => Option.elim x (Option.elim y (↑hu.unit⁻¹ : WittField p) fun _ => 0)
      fun a => Option.elim y 0 (h a)) = 1 := by
  set g : Matrix (Option A) (Option A) (WittField p) := fun x y =>
    Option.elim x (Option.elim y (↑hu.unit⁻¹ : WittField p) fun _ => 0) fun a => Option.elim y 0 (h a)
  let e := Equiv.optionEquivSumPUnit.{0} A
  have hb : Matrix.reindex e e g = Matrix.fromBlocks h 0 0
      (Matrix.of fun _ _ => (↑hu.unit⁻¹ : WittField p)) := by
    refine Matrix.ext fun x y => ?_
    rcases x with a | _ <;> rcases y with l | _ <;> rfl
  rw [← Matrix.det_reindex_self e, hb, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_unique (Matrix.of fun _ _ => (↑hu.unit⁻¹ : WittField p))]
  exact hu.mul_val_inv
end PrimeMatrixCond_7
open PrimeMatrixCond_7 in
/-- 分情形证明PrimeMatrixCond_7。 -/
theorem matrixWittVector_3 : PrimeMatrixCond_7 := by
  intro p _ A σ _ _ _ w hw
  classical
  obtain ⟨i, v, hvAux, hvw⟩ := linearIndependentEqCoeff w hw
  let h : Matrix A A (WittField p) := fun a l =>
    if hx : ∃ α, i α = a then w hx.choose l else WittVector.teichmuller p (v a l)
  have mulLeAdd : ∀ α l, h (i α) l = w α l := by
    intro α l
    simp only [h]
    split_ifs with hx
    · rw [i.injective hx.choose_spec]
    · exact absurd ⟨α, rfl⟩ hx
  have hres : ∀ a l, (h a l).coeff 0 = v a l := by
    intro a l
    by_cases hx : ∃ α, i α = a
    · obtain ⟨α, rfl⟩ := hx
      rw [mulLeAdd, hvw]
    · simp [h, hx]
  have hu := isUnitDet_11 h v hvAux hres
  exact ⟨i, _, matrixEqOne_50 h hu, fun α => ⟨rfl, fun l => mulLeAdd α l⟩⟩
end Arithmetic.AllDegreesForm
end
section
open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open Arithmetic.AllDegreesForm APF APF.RMA APF.PPM APF.PPM.SFModules
open APF.ResGeo (PFC VecPow)
variable {p : ℕ} [Fact p.Prime]
/-- 改写后证明幂恒等式。 -/
private theorem subfieldEq_11 (D e : ℕ) (t : PFC p) : subfieldAux_7 (D + e) t ^ p ^ e =
    subfieldAux_7 D t := by
  apply (iterateFrobeniusEquiv (PFC p) p D).injective
  conv_rhs => rw [subfieldAux_7, RingEquiv.apply_symm_apply,
    ← (iterateFrobeniusEquiv (PFC p) p (D + e)).apply_symm_apply t]
  simp only [subfieldAux_7, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← pow_mul, ← pow_add,
      (add_comm) e D]
/-- 清分母后证明系数恒等式。 -/
private theorem powEq_206 (D e : ℕ) (a : ℝ) :
    coeffMs p (D + e) (a + 1 / (p : ℝ) ^ D) = coeffMs p (D + e) a + ((p ^ e : ℕ) : ℤ) := by
  have hq : (p : ℝ) ^ D ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  unfold coeffMs
  rw [← Int.floor_add_natCast]
  congr 1
  rw [pow_add]
  push_cast
  field_simp
/-- 要求所需的φ存在。 -/
private def ArithAllDegreesFormCond_85 {K : Type} [Field K] {M : FMS.{0} K} (N : MatMod M) (p D : ℕ)
    (u : (mvMat M)ˣ) : Prop :=
  ∃ φ : ℝ → Kˣ, MsCell φ ∧ PderivGt p D φ ∧ u.1 = N.instMulIdCard fun a => (φ a : K)
section Periodic
variable {K : Type} [Field K] {M : FMS.{0} K} {N : MatMod M} {D : ℕ}
omit [Fact p.Prime] in
/-- 逐点验证该结论。 -/
private theorem ArithAllDegreesFormCond_85.fderivE {u : (mvMat M)ˣ} (h : ArithAllDegreesFormCond_85 N p D u) :
    ArithAllDegreesFormCond_85 N p D u⁻¹ := by
  obtain ⟨φ, hs, hper, hu⟩ := h
  refine ⟨fun a => (φ a)⁻¹, hs.map _, fun a => by simp only [hper a],
      Units.inv_eq_of_mul_eq_one_right ?_⟩
  beta_reduce
  rw [hu, MatMod.instMulIdCard, MatMod.instMulIdCard, ← addIdL (hs.map Units.val) (hs.map fun x : Kˣ => ((x⁻¹ : Kˣ) : K)),
    ← addEqOne (C := N.framePre)]
  congr 1
  funext a
  simp
omit [Fact p.Prime] in
/-- 改写后证明SuccH。 -/
private theorem ArithAllDegreesFormCond_85.opTgt {u : (mvMat M)ˣ} (h : ArithAllDegreesFormCond_85 N p D u) {c : ℝ} {y : M.F}
    (hy : N.TorH p D c y) :
    SuccH (sgSub u • y) y (c / (p : ℝ) ^ D) := by
  obtain ⟨φ, hs, hper, hu⟩ := h
  obtain ⟨ψ, hs', hLogEmbeddingEq, hu'⟩ := ArithAllDegreesFormCond_85.fderivE ⟨φ, hs, hper, hu⟩
  refine sgSubIff.2 ⟨?_, ?_⟩
  · rw [hu]
    exact hy _ (hs.map _) fun a => by simp only [hper a]
  · rw [hu']
    exact hy _ (hs'.map _) fun a => by simp only [hLogEmbeddingEq a]
end Periodic
section DyadSample
variable {m : ℕ} {Ω : FMS.{0} (PFC p)} {κ : ℝ} (X : SFModules m Ω κ)
/-- 逐点验证X.nlA。 -/
private theorem torAux_6 (D e : ℕ) (s : (PFC p)ˣ) :
    ArithAllDegreesFormCond_85 (X.nlA 0) p D (((X.nlA 0).tor p D (s ^ p ^ e))⁻¹ * (X.nlA 0).tor p (D + e) s) := by
  refine ⟨fun a => s ^ (coeffMs p (D + e) a - ((p ^ e : ℕ) : ℤ) * coeffMs p D a),
    ((MsCell.coeffFinsupp (measurable_id.mul_const _).floor).map₂
        (MsCell.coeffFinsupp (measurable_id.mul_const _).floor)
      fun k k' : ℤ => s ^ (k - ((p ^ e : ℕ) : ℤ) * k')), fun a => ?_, ?_⟩
  · have h0 := powEq_206 (p := p) D 0 a
    rw [add_zero, pow_zero, Nat.cast_one] at h0
    simp only
    rw [powEq_206, h0]
    congr 1
    ring
  · rw [Units.val_mul, ← map_inv, MatMod.torEqPow, MatMod.torEqPow, MatMod.instMulIdCard, MatMod.instMulIdCard, ← addIdL]
    · congr 1
      funext a
      simp only [Pi.mul_apply]
      rw [← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val, ← Units.val_mul]
      congr 1
      rw [inv_zpow', ← zpow_natCast, ← zpow_mul, ← zpow_add]
      congr 1
      push_cast
      ring
    · exact (MsCell.coeffFinsupp (measurable_id.mul_const _).floor).map _
    · exact (MsCell.coeffFinsupp (measurable_id.mul_const _).floor).map _
/-- 分情形证明所需的u存在。 -/
private theorem gamEqSubgroupSub (D e : ℕ) (w : VecPow p m) (t : PFC p) : ∃ u : (mvMat Ω)ˣ,
    ArithAllDegreesFormCond_85 (X.nlA 0) p D u ∧
    X.gam 0 w (D + e) (subfieldAux_7 (D + e) t) =
        sgSub u⁻¹ * X.gam 0 w D (subfieldAux_7 D t) * sgSub u := by
  by_cases ht : subfieldAux_7 (D + e) t = 0
  · have ht' : subfieldAux_7 D t = 0 := by rw [← subfieldEq_11 D e, ht,
                                          zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    refine ⟨1, ⟨fun _ => 1, MsCell.const _, fun _ => rfl, ?_⟩, ?_⟩
    · simp only [Units.val_one]
      exact (addEqOne (C := (X.nlA 0).framePre)).symm
    · rw [ht, ht', gamEqOne, gamEqOne, inv_one, map_one, one_mul, one_mul]
  · set s := Units.mk0 _ ht
    have hr : subfieldAux_7 D t ≠ 0 := by
      rw [← subfieldEq_11 D e]
      exact pow_ne_zero _ ht
    have hrs : Units.mk0 _ hr = s ^ p ^ e := Units.ext (by simp [s, subfieldEq_11])
    refine ⟨_, torAux_6 X D e s, ?_⟩
    simp only [SFModules.gam, ht, hr, ↓reduceDIte, hrs, map_mul, map_inv]
    group
    rfl
/-- 化简后证明X.rkEqSm恒等式。 -/
private theorem gamEq_30 (D : ℕ) (l : VecPow p m × PFC p) (u : List (VecPow p m × PFC p)) :
    X.rkEqSm D (submSubfieldSubfield D (l :: u)) = X.gam 0 l.1 D (subfieldAux_7 D l.2) • X.rkEqSm D (submSubfieldSubfield D u) := by
  simp only [rkEqSm, subA6, submSubfieldSubfield, List.map_cons, List.prod_cons, mul_smul]
/-- 化简后证明所需的c存在。 -/
private theorem existsAtTop_3 (u : List (VecPow p m × PFC p)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, (X.nlA 0).TorH p D c (X.rkEqSm D (submSubfieldSubfield D u)) := by
  obtain ⟨c, hc⟩ := X.valBd38 (u.map fun l => (l.1, fun k : ℕ => subfieldAux_7 k l.2))
  refine ⟨c, hc.mono fun D hD => ?_⟩
  have e : X.valBd13 (u.map fun l => (l.1, fun k : ℕ => subfieldAux_7 k l.2)) D D =
      X.rkEqSm D (submSubfieldSubfield D u) := by
    simp only [valBd13, submSubfldSubfld2.at, submSubfieldSubfield, List.map_map]
    rfl
  exact e ▸ hD D
/-- 用归纳法证明该结论。 -/
private theorem nilEventually_2 : SubmSubfieldSubfieldCond_3 X := by
  intro u
  induction u with
  | nil =>
    refine ⟨0, Eventually.of_forall fun D D' _ => ?_⟩
    rw [zero_div]
    exact SuccH.reflA _ le_rfl
  | cons l u ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨c₁, h₁⟩ := existsAtTop_3 X u
    obtain ⟨c₂, h₂⟩ := existsAtTop_3 X (l :: u)
    refine ⟨c₂ + 3 * (c₁ + 3 * C), ?_⟩
    filter_upwards [hC, h₁, h₂] with D hC h₁ h₂ D' hD'
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hD'
    obtain ⟨v, hvAux, hg⟩ := gamEqSubgroupSub X D e l.1 l.2
    rw [gamEq_30] at h₂ ⊢
    rw [gamEq_30, hg, mul_smul, mul_smul]
    have hxy := hC (D + e) hD'
    have n₁ := (hvAux.opTgt (h₁.opTgt hxy)).trans hxy.symm
    have n₃ : SuccH (X.gam 0 l.1 D (subfieldAux_7 D l.2) • sgSub v • X.rkEqSm (D + e) (submSubfieldSubfield (D + e) u))
        (X.gam 0 l.1 D (subfieldAux_7 D l.2) • X.rkEqSm D (submSubfieldSubfield D u)) ((c₁ + 3 * C) / (p : ℝ) ^ D) :=
      (n₁.smul _).mono (le_of_eq (by ring))
    have n₄ := hvAux.fderivE.opTgt (h₂.opTgt n₃.symm)
    exact (n₃.symm.trans n₄.symm).mono (le_of_eq (by ring))
end DyadSample
/-- 由nilEventually_2推出该结论。 -/
theorem nilEventually : ArithAllDegreesFormCond_41 := fun _ _ _ _ _ X _ => nilEventually_2 X
end Arithmetic.AllDegreesForm.FibreTransport
end
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC)
/-- 要求所需的t存在。 -/
def PrimeSubfieldCond_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (x : WittField p), ∃ t : ℕ → PFC p,
  (p : WittField p) ^ n ∣ x - ∑ c ∈ Finset.range n, (p : WittField p) ^ c * WittVector.teichmuller p (t c)
end Arithmetic.AllDegreesForm.FibreTransport
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open APF.PPM
open APF.ResGeo (PFC)
/-- 用外延性验证PrimeSubfieldCond_4。 -/
theorem succWittVector : PrimeSubfieldCond_4 := by
  intro p _ n x
  cases n with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ n =>
    have h := WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff x n
    refine ⟨fun i => ((frobeniusEquiv _ p).symm ^ i) (x.coeff i), ?_⟩
    convert h using 3
    · ext; simp
    · exact mul_comm _ _
end Arithmetic.AllDegreesForm.FibreTransport
end
end

/- P.M14970 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
/-- 要求S.wittLow恒等式。 -/
def PrimeNeZeroCond_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) [W.IsDense] (D : DigMod W)
    (S : PrSys D)
  (U : Set ℝ) (lam : ℝ≥0) (m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ), IsOpen U → U ⊆ windowRange p → SrLam p (gam U) lam →
    S.wittLow (gam U) lam ι (hyp (1 : stabPow p m) l) =
        (APF.RMA.box (S.co (gam U) lam (m + 1) (isHomE ι (bVec l : VecPow p m))) (lam • ResGeo.negFil W {elimBind p m ι l})) ∧
      ResGeo.RenamingDisjoint {elimBind p m ι l} (S.wittLow (gam U) lam ι (hyp (1 : stabPow p m) l))
/-- 要求MatrixSubfieldCond。 -/
def PrimeNeZeroCond_7 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (n : ℕ)
    (ζ : BotCases W n)
  (ξ : SubmZModCarrier W n) {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n)) (l : A)
  (N : MatMod W.M) (h : sgEquiv),
    LocU (fun ω α => Z α ω) → (∀ a, h • ζ Z a = ζ (fun α => moveVar h (Z α)) a) →
    (∀ {σ : Type} [Fintype σ] (w : Matrix σ A (WittField p)) a, OrthonormalCond w →
      h • ξ Z w a = ξ (fun α => moveVar h (Z α)) w a) →
    MatrixSubfieldCond ζ ξ Z l N → MatrixSubfieldCond ζ ξ (fun α => moveVar h (Z α)) l (MatMod.map (W.rank_act h) N)
end Arithmetic.AllDegreesForm.FibreTransport
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport
open Arithmetic.AllDegreesForm APF APF.Ultralimits RMA APF.PPM
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)
/-- 分情形证明OrthonormalCond。 -/
private theorem subfieldToFun {p : ℕ} [Fact p.Prime] [NeZero p] {A σ : Type}
    [DecidableEq A] (l : A)
    (t : (PFC p)ˣ) {w : Matrix σ A (WittField p)} (hw : OrthonormalCond w) : OrthonormalCond (matrixAux_90 l t w) := by
  let f : (A → PFC p) →ₗ[PFC p] (A → PFC p) :=
    { toFun := fun v k => if k = l then (t : PFC p) * v k else v k
      map_add' := fun v v' => funext fun k => by simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c v => funext fun k => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have ker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.2 fun v v' e => funext fun k => by
    have algMap6 := congrFun e k
    by_cases hk : k = l
    · subst hk
      simpa [f] using algMap6
    · simpa [f, hk] using algMap6
  have mvPIffEval : (fun α k => (matrixAux_90 l t w α k).coeff 0) = f ∘ fun α k => (w α k).coeff 0 := by
    funext α k
    by_cases hk : k = l
    · subst hk
      simp [f, matrixAux_90, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    · simp [f, matrixAux_90, hk]
  unfold OrthonormalCond
  rw [mvPIffEval]
  exact hw.map' f ker
/-- 改写后证明SuccH。 -/
private theorem torAux_3 {p : ℕ} [Fact p.Prime] [NeZero p] (W : ResGG p) (h : APF.Ultralimits.sgEquiv)
    (N : MatMod W.M) (D : ℕ)
    (t : (PFC p)ˣ) {x y : W.M.F} {c : ℝ} (hxy : SuccH (sgSub (N.tor p D t) • x) y c) :
    SuccH (sgSub ((MatMod.map (W.rank_act h) N).tor p D t) • (h • x)) (h • y) c := by
  have hk : FMS.SubAppH (W.act.hom h) := W.rank_act h
  change SuccH (sgSub ((MatMod.map hk N).tor p D t) • isHomA hk x) (isHomA hk y) c
  rw [← MatMod.unitsEqTor N hk, ← isHomEqSgSub hk, isHomIff hk]
  exact hxy
/-- 改写后证明PrimeNeZeroCond_7。 -/
theorem comapBoundTor : PrimeNeZeroCond_7 := by
  intro p _ _ W n ζ ξ A _ _ Z l N h _ hζ hξ ⟨comapBdL, tor⟩
  refine ⟨fun a => ?_, fun w a t hw => ?_⟩
  · have hk : FMS.SubAppH (W.act.hom h) := W.rank_act h
    show (MatMod.map hk N).DifferentiableIcc (ζ (fun α => moveVar h (Z α)) a)
    rw [← hζ a]
    exact FMS.cone4 _ (hk Unit) N.topA (comapBdL a)
  · obtain ⟨c, hc⟩ := tor w a t hw
    refine ⟨c, hc.mono fun D hD => ?_⟩
    have exMatFull := torAux_3 W h N D (adjoinRoot D t) hD
    rw [hξ w a hw, hξ (matrixAux_90 l t w) a (subfieldToFun l t hw)] at exMatFull
    exact exMatFull
end Arithmetic.AllDegreesForm.FibreTransport
end
end
end

/- P.M84916 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : FMS.{0} (PFC p)} {κ : ℝ} {X : SFModules m Ω κ}
/-- 要求X.Over等条件同时成立。 -/
def OverAevalEqCond (O : WordSubmSubfieldSubfieldRule X) (v : IsUnitRealZMODCondCarrier p) (j : ℕ) (y : Ω.F) : Prop :=
  X.Over {N | RkH 1 0 N} y ∧
    (APF.RMA.box (((APF.RMA.box (y) (X.ζ (isHomMap (bVec 0) (m + 1 - j)))))) (X.ζ (eval2 (bVec 0)))) =
        (APF.RMA.box (O.pt ((p : WittField p) ^ (m + 1 - j) • v)) (X.ζ (eval2 (bVec 0))))
/-- 要求g.1恒等式。 -/
def EquivSwapCond (g : stabPow p m) (i : ℕ) : Prop := ∀ l, g.1 (bVec l) = bVec (Equiv.swap 0 i l)
end Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
end
end
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)
/-- 要求两项恒等式。 -/
def ArithAllDegreesFormCond_33 : Prop := ∀ (L : Type) [CRL L] (x y : L2F L), SuccH x y 0 → x = y
/-- 要求SuccH。 -/
def PrimeSubfieldCond_17 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FMS.{0} (PFC p)) (κ : ℝ)
    (X : SFModules m Ω κ) (x y : Ω.F) (k : ℕ) (c : ℝ),
  k ≤ m + 1 → X.Over {N | RkH 1 0 N} x → X.Over {N | RkH 1 0 N} y →
  SuccH ((APF.RMA.box (((APF.RMA.box (x) (X.ζ (isHomMap (bVec 0) k))))) (X.ζ (eval2 (bVec 0)))))
      ((APF.RMA.box (((APF.RMA.box (y) (X.ζ (isHomMap (bVec 0) k))))) (X.ζ (eval2 (bVec 0))))) c → SuccH x y c
/-- 要求X.Over。 -/
def PrimeSubfieldCond_15 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FMS.{0} (PFC p)) (κ : ℝ)
    (X : SFModules m Ω κ) (𝒩 : Set (sr5 p m)) (x : ℕ → Ω.F) (y : Ω.F),
  (∀ D, X.Over 𝒩 (x D)) → AtTopCond_2 p x y → X.Over 𝒩 y
/-- 要求所需的u存在。 -/
def PrimeSubmSubfieldCond_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (w : IsUnitRealZMODCondCarrier p), w 0 = 0 →
  ∃ u : List (VecPow p m × PFC p), (∀ l ∈ u, l.1 0 = 0) ∧ (wittVectorTeichmuller u).RealZMODCond (m + 1) w
/-- 要求O.pt恒等式。 -/
def PrimeSubfieldCond_12 : Prop := PrimeSubfieldCond_2 → PrimeSubmSubfieldCond_2 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ)
    (Ω : FMS.{0} (PFC p)) (κ : ℝ) (X : SFModules m Ω κ) (O : WordSubmSubfieldSubfieldRule X) (w w' : IsUnitRealZMODCondCarrier p),
  w 0 = 0 → w' 0 = 0 → w.RealZMODCond (m + 1) w' → O.pt w = O.pt w'
/-- 要求OverAevalEqCond。 -/
def PrimeSubfieldCond_7 : Prop := PrimeSubfieldCond_2 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FMS.{0} (PFC p)) (κ : ℝ)
    (X : SFModules m Ω κ) (O : WordSubmSubfieldSubfieldRule X) (a : VecPow p m) (j : ℕ),
  a 0 = 0 → SgRk a → j ≤ m + 1 → OverAevalEqCond O (mvPolyAux_30 a) j (X.ζ (isHomMap a j))
/-- 要求OverAevalEqCond。 -/
def PrimeSubfieldCond_11 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FMS.{0} (PFC p)) (κ : ℝ)
    (X : SFModules m Ω κ) (O : WordSubmSubfieldSubfieldRule X) (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p) (j : ℕ) (y : Ω.F),
  v 0 = 0 → g.1 (bVec 0) = bVec 0 → valStrictBd g (hyp 1 0) = hyp 1 0 → OverAevalEqCond O v j y →
      OverAevalEqCond O (sumMvPoly g v) j (X.a g • y)
/-- 要求所需的y'存在。 -/
def PrimeSubfieldCond_13 : Prop := PrimeSubfieldCond_2 → PrimeSubfieldCond_17 → PrimeSubfieldCond_15 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ)
    (Ω : FMS.{0} (PFC p)) (κ : ℝ) (X : SFModules m Ω κ) (O : WordSubmSubfieldSubfieldRule X) (a : ℕ) (t : (PFC p)ˣ)
  (v : IsUnitRealZMODCondCarrier p) (j : ℕ) (y : Ω.F), a ≠ 0 → v 0 = 0 → j ≤ m + 1 → OverAevalEqCond O v j y →
  ∃ y', OverAevalEqCond O (v.update a (WittVector.teichmuller p (t : PFC p) * v a)) j y' ∧
    AtTopCond_2 p (fun D => sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • y) y'
/-- 要求X.a恒等式。 -/
def PrimeSubfieldCond_14 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FMS.{0} (PFC p)) (κ : ℝ)
    (X : SFModules m Ω κ) (g : stabPow p m) (i : ℕ) (a : VecPow p m) (j : ℕ),
  a 0 = 0 → a i = 0 → EquivSwapCond g i → X.a g • X.ζ (isHomMap a j) = X.ζ (isHomMap a j)
/-- 要求乘积恒等式。 -/
def PrimeSubgroupZModCond : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (g s : stabPow p m) (i : ℕ), EquivSwapCond s i →
    g.1 (bVec 0) = bVec 0 →
  g.1 (bVec i) = bVec i → valStrictBd g (hyp 1 0) = hyp 1 0 → valStrictBd g (hyp 1 i) = hyp 1 i → s * g = g * s
/-- 要求X.a恒等式。 -/
def PrimeSubfieldCond_10 : Prop := PrimeSubfieldCond_2 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FMS.{0} (PFC p)) (κ : ℝ)
    (X : SFModules m Ω κ) (s : stabPow p m) (i a : ℕ) (t : (PFC p)ˣ) (y y' : Ω.F),
  EquivSwapCond s i → a ≠ 0 → a ≠ i → X.a s • y = y →
  AtTopCond_2 p (fun D => sgSub ((X.nlA a).tor p D (adjoinRoot D t)) • y) y' → X.a s • y' = y'
/-- 要求属于给定集合。 -/
def PrimeSubmSubfieldCond : Prop := PrimeMatrixCond_8 → PrimeMatrixCond_7 →
    ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (F : Finset ℕ)
  (C : Set (IsUnitRealZMODCondCarrier p)),
  (∀ a : VecPow p m, SgRk a → (∀ f ∈ F, a f = 0) → mvPolyAux_30 a ∈ C) →
  (∀ v v' : IsUnitRealZMODCondCarrier p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) → v.RealZMODCond (m + 1) v' →
      v' ∈ C) →
  (∀ (g : stabPow p m) (v : IsUnitRealZMODCondCarrier p), v ∈ C → (∀ f ∈ F, v f = 0) →
    (∀ f ∈ F, g.1 (bVec f) = bVec f ∧ valStrictBd g (hyp 1 f) = hyp 1 f) → sumMvPoly g v ∈ C) →
  (∀ (a : ℕ) (t : (PFC p)ˣ) (v : IsUnitRealZMODCondCarrier p), v ∈ C → (∀ f ∈ F, v f = 0) → a ∉ F →
    v.update a (WittVector.teichmuller p (t : PFC p) * v a) ∈ C) →
  ∀ v : IsUnitRealZMODCondCarrier p, v.IsUnitRealZMODCondCond → (∀ f ∈ F, v f = 0) → v ∈ C
end Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
end
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
/-- 要求该结论。 -/
def ArithAllDegreesFormCond_16 : Prop := PrimeSubfieldCond_4 → PrimeSubmSubfieldCond_2
end Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
/-- 改写后证明两项为零。 -/
private theorem valueEqZero_360 {v : IsUnitRealZMODCondCarrier p} {l : ℕ} (c : WittField p) (h : v l = 0) :
    (c • v) l = 0 := by
  rw [Finsupp.smul_apply, h, smul_zero]
/-- 改写后证明RealZMODCond。 -/
private theorem realZMODCond_3 {v v' : IsUnitRealZMODCondCarrier p} {n : ℕ} (c : WittField p) (h : v.RealZMODCond n v') :
    (c • v).RealZMODCond n (c • v') :=
  fun l => by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
    exact Dvd.dvd.mul_left (h l) c
/-- 用反证法证明和式为零。 -/
private theorem supportEqZero (v : IsUnitRealZMODCondCarrier p) : v (v.support.sup id + 1) = 0 := by
  by_contra h
  exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h))
/-- 改写后证明该结论。 -/
theorem limUniq (digits : PrimeSubfieldCond_4) (zero : ArithAllDegreesFormCond_33) (cancel : PrimeSubfieldCond_17)
    (cancelAux_2 : PrimeSubfieldCond_15)
    (unifEqRoot : ArithAllDegreesFormCond_16) (existsIsAlgebraicFieldIntermediate : PrimeSubfieldCond_12) (base : PrimeSubfieldCond_7) (move : PrimeSubfieldCond_11) (smLeSum : PrimeSubfieldCond_13)
    (spanBoundGt : PrimeSubfieldCond_14) (cancelAux : PrimeSubgroupZModCond) (rangeIoc : PrimeSubfieldCond_10) (relationGt : PrimeSubmSubfieldCond) :
        ArithAllDegreesFormCond_17 := by
  intro lim vAddRingChar traceEqZero p _ m Ω κ X _ ⟨O⟩
  have uniq : ∀ v j y y', OverAevalEqCond O v j y → OverAevalEqCond O v j y' → y = y' := fun v j y y' hy hy' =>
    zero _ y y' (cancel p m Ω κ X y y' (m + 1 - j) 0 (Nat.sub_le _ _) hy.1 hy'.1
      (by rw [hy.2, hy'.2]; exact SuccH.reflA _ le_rfl))
  let line : IsUnitRealZMODCondCarrier p → ℕ → Ω.F := fun v j => @Classical.epsilon Ω.F ⟨0⟩ (OverAevalEqCond O v j)
  have update5 : ∀ {v j y}, OverAevalEqCond O v j y → line v j = y := fun {v j y} hy =>
    uniq v j _ y (@Classical.epsilon_spec Ω.F (OverAevalEqCond O v j) ⟨y, hy⟩) hy
  have hRealZMODCond : ∀ v v' j, v 0 = 0 → v' 0 = 0 → v.RealZMODCond (m + 1) v' →
      O.pt ((p : WittField p) ^ (m + 1 - j) • v) = O.pt ((p : WittField p) ^ (m + 1 - j) • v') :=
          fun v v' j h0 h0Aux hc =>
    existsIsAlgebraicFieldIntermediate lim (unifEqRoot digits) p m Ω κ X O _ _ (valueEqZero_360 _ h0) (valueEqZero_360 _ h0Aux)
            (realZMODCond_3 _ hc)
  let C : ℕ → Set (IsUnitRealZMODCondCarrier p) := fun i =>
      {v | v 0 = 0 → v i = 0 → ∀ j ≤ m + 1, ∃ y, OverAevalEqCond O v j y ∧
    ∀ s : stabPow p m, EquivSwapCond s i → X.a s • y = y}
  have hGrpOverEq_9 : ∀ i (v : IsUnitRealZMODCondCarrier p), v.IsUnitRealZMODCondCond → v 0 = 0 → v i = 0 → v ∈ C i := by
    intro i v hu h0 hi
    have sf4 : (0 : ℕ) ∈ ({0, i} : Finset ℕ) := by simp
    have AddSubgroupEncardCond : i ∈ ({0, i} : Finset ℕ) := by simp
    refine relationGt vAddRingChar traceEqZero p m {0, i} (C i) ?_ ?_ ?_ ?_ v hu ?_
    · intro a ha hF _ _ j hj
      exact ⟨X.ζ (isHomMap a j), base lim p m Ω κ X O a j (hF 0 sf4) ha hj,
        fun s hs => spanBoundGt p m Ω κ X s i a j (hF 0 sf4) (hF i AddSubgroupEncardCond) hs⟩
    · intro v v' hvAux hFAux_2 hHBEq_2 hc _ _ j hj
      obtain ⟨y, hy, hs⟩ := hvAux (hFAux_2 0 sf4) (hFAux_2 i AddSubgroupEncardCond) j hj
      exact ⟨y, ⟨hy.1, by rw [hy.2, hRealZMODCond v v' j (hFAux_2 0 sf4) (hHBEq_2 0 sf4) hc]⟩, hs⟩
    · intro g v hvAux hFAux_2 hg _ _ j hj
      obtain ⟨y, hy, hs⟩ := hvAux (hFAux_2 0 sf4) (hFAux_2 i AddSubgroupEncardCond) j hj
      refine ⟨X.a g • y, move p m Ω κ X O g v j y (hFAux_2 0 sf4) (hg 0 sf4).1 (hg 0 sf4).2 hy,
          fun s hs' => ?_⟩
      rw [← mul_smul, ← map_mul, cancelAux p m g s i hs' (hg 0 sf4).1 (hg i AddSubgroupEncardCond).1 (hg 0 sf4).2 (hg i AddSubgroupEncardCond).2,
          map_mul,
        mul_smul, hs s hs']
    · intro a t v hvAux hFAux_2 ha _ _ j hj
      obtain ⟨y, hy, hs⟩ := hvAux (hFAux_2 0 sf4) (hFAux_2 i AddSubgroupEncardCond) j hj
      have ha0 : a ≠ 0 := fun e => ha (e ▸ sf4)
      have hai : a ≠ i := fun e => ha (e ▸ AddSubgroupEncardCond)
      obtain ⟨y', hy', ht⟩ := smLeSum lim cancel cancelAux_2 p m Ω κ X O a t v j y ha0 (hFAux_2 0 sf4) hj hy
      exact ⟨y', hy', fun s hs' => rangeIoc lim p m Ω κ X s i a t y y' hs' ha0 hai (hs s hs') ht⟩
    · intro f hf
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact h0
      · rw [Finset.mem_singleton.1 hf]; exact hi
  have good : ∀ v j, v 0 = 0 → v.IsUnitRealZMODCondCond → j ≤ m + 1 → OverAevalEqCond O v j (line v j) := by
    intro v j h0 hu hj
    obtain ⟨y, hy, -⟩ := hGrpOverEq_9 _ v hu h0 (supportEqZero v) h0 (supportEqZero v) j hj
    rw [update5 hy]
    exact hy
  refine ⟨{
    toWordSubmSubfieldSubfieldRule := O
    line := line
    congr := ?_
    int := ?_
    hSubmSubfieldEq := ?_
    hJLeAdd := ?_
    swap := ?_
    overLine := ?_
    val_sup_add_val_inf := ?_ }⟩
  · intro v v' j h0 h0Aux hu hj hc
    have hg := good v j h0 hu hj
    exact (update5 (y := line v j) ⟨hg.1, by rw [hg.2, hRealZMODCond v v' j h0 h0Aux hc]⟩).symm
  · intro a j h0 ha hj
    exact update5 (base lim p m Ω κ X O a j h0 ha hj)
  · intro g v j h0 hu hj hg0 hgh
    exact (update5 (move p m Ω κ X O g v j _ h0 hg0 hgh (good v j h0 hu hj))).symm
  · intro a t v j ha h0 hu hj
    obtain ⟨y', hy', ht⟩ := smLeSum lim cancel cancelAux_2 p m Ω κ X O a t v j _ ha h0 hj
        (good v j h0 hu hj)
    rw [update5 hy']
    exact ht
  · intro g i v j h0 hi hu hj hg
    obtain ⟨y, hy, hs⟩ := hGrpOverEq_9 i v hu h0 hi h0 hi j hj
    rw [update5 hy]
    exact hs g hg
  · intro v j h0 hu hj
    exact (good v j h0 hu hj).1
  · intro v j h0 hu hj
    exact (good v j h0 hu hj).2
end Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
open APF APF.PPM
/-- 用外延性验证该结论。 -/
theorem subZeroLeAntisymm : ArithAllDegreesFormCond_33 := by
  intro L _ x y h
  obtain ⟨hxy, hyx⟩ := h
  refine L2F.ext (funext fun a => ?_)
  have h₁ := hxy a
  have h₂ := hyx a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂
end Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec)
namespace PrimeSubfieldCond_17
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : FMS.{0} (PFC p)} {κ : ℝ} {X : SFModules m Ω κ}
/-- 改写后证明ConstStmt。 -/
theorem finsuppSingle_24 {N : sr5 p m} (h : RkH 1 0 N) : ConstStmt (Finsupp.single 0 1) N := by
  rcases h with ⟨-, le⟩ | ⟨-, mem⟩
  · simpa using SpanEqEqSelf.finsuppSingle8 (N' := ⊥) le bot_le 1
  · have line : eval2 (bVec 0) ≤ N := (Submodule.span_singleton_le_iff_mem _ _).2 mem
    have split : N = hyp 1 0 ⊓ N ⊔ eval2 (bVec 0) := by
      rw [sup_comm, ← sup_inf_assoc_of_le _ line,
          (SpanEqEqSelf.isComplEval (p := p) (m := m) 0).sup_eq_top,
        top_inf_eq]
    rw [split]
    exact SpanEqEqSelf.finsuppSingle8 inf_le_left le_rfl 1
/-- 用外延性验证X.nlA。 -/
theorem comapBoundSubmSystem {x : Ω.F} (hx : X.Over {N | RkH 1 0 N} x) : (X.nlA 0).DifferentiableIcc x := by
  have comapBdL := hx Ω (SMS.Hom.idA Ω.toSMS) (FMS.SubAppH.idA Ω) (X.nlA 0) fun N hN =>
    X.powBd24 hN.inlInr11 (finsuppSingle_24 hN)
  have statement_eq_proof_type : isHomA (FMS.SubAppH.idA Ω) x = x := L2F.ext rfl
  rwa [statement_eq_proof_type] at comapBdL
/-- 改写后证明X.nlA。 -/
theorem evalDistinctBotLe_2 (k : ℕ) : (X.nlA 0).DifferentiableIcc (X.ζ (isHomMap (bVec 0) k)) := by
  have evalNe2 := SpanEqEqSelf.finsuppSingle8 (p := p) (m := m) (N := ⊥) bot_le
      (SpanEqEqSelf.evalIdBd2 (bVec 0) k) 1
  rw [bot_sup_eq] at evalNe2
  exact X.powBd24 (.inl (smSingleton _ _)) evalNe2
end PrimeSubfieldCond_17
open PrimeSubfieldCond_17 in
/-- 改写后证明PrimeSubfieldCond_17。 -/
theorem aevalEqTop : PrimeSubfieldCond_17 := by
  intro p _ m Ω κ X x y k c hk hx hy h
  have hz : L2F.IsOpp (X.ζ (eval2 (bVec 0))) (X.nlA 0).degEv := X.aevalId2L 0 ▸ (X.nlA 0).topA
  have topAux_12 := (X.nlA 0).topA.stepA (comapBoundSubmSystem hx) (evalDistinctBotLe_2 k)
  have topAux_13 := (X.nlA 0).topA.stepA (comapBoundSubmSystem hy) (evalDistinctBotLe_2 k)
  rw [X.aevalId2L 0] at topAux_12 topAux_13
  have opTgt := h.equivEqZero hz topAux_12 topAux_13
  have sup : (⊥ : sr5 p m) ⊔ isHomMap (ResGeo.column 1 0) k = isHomMap (bVec 0) k := bot_sup_eq _
  rw [← sup] at opTgt
  have hSubmEq_29 := SFModules.hNTop (g := 1) (l := 0) hk Submodule.fg_bot bot_le hx hy opTgt
  simpa [X.bGt.bot, boxEqTop] using hSubmEq_29
end Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
end
section
open Filter Topology
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
open APF APF.PPM Arithmetic.AllDegreesForm
variable {K : Type} [Field K] {M : FMS.{0} K}
/-- 由comapBdL推出n.MsSetCell。 -/
private theorem comapBoundCellIff (n : MatMod M) {ι : Type} (S : ι → M.Sub Unit)
    (h : ∀ i, n.MsSetCell (S i)) :
    n.MsSetCell (⨅ i, S i) := by
  obtain ⟨C, -, -, comapBdL⟩ := n.cellIff
  refine (comapBdL _).1 (msStab fun E _ => ?_)
  refine le_iInf fun i => (SMS.Sub.monotoneLLe _ (iInf_le S i)).trans ?_
  exact stab11 ((comapBdL (S i)).2 (h i)) _
/-- 由线性关系推出w.step恒等式。 -/
private theorem stepEq_57 {L : Type} [CRL L] (z : ℕ → L2F L) (w : L2F L) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) (opTgt : ∀ D, SuccH (z D) w (e D)) (a : ℝ) :
    w.step a = ⨅ D, (z D).step (a - e D) := by
  refine le_antisymm (le_iInf fun D => (opTgt D).2 a) ?_
  rw [w.left a]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨D, hD⟩ := (he.eventually (gt_mem_nhds (half_pos (sub_pos.2 (Set.mem_Iio.1 hb))))).exists
  refine (iInf_le _ D).trans (((opTgt D).1 (a - e D)).trans (w.anti ?_))
  linarith
/-- 改写后证明n.DifferentiableIcc。 -/
private theorem limEventuallyAtTop {p : ℕ} (hp : 1 < p) (n : MatMod M) {z : ℕ → M.F} {w : M.F}
    (hz : ∀ D, n.DifferentiableIcc (z D)) (lim : AtTopCond_2 p z w) : n.DifferentiableIcc w := by
  obtain ⟨c, hc⟩ := lim
  obtain ⟨D₀, hFacE⟩ := eventually_atTop.1 hc
  have pos : (1 : ℝ) < p := by exact_mod_cast hp
  have he : Tendsto (fun D : ℕ => |c| / (p : ℝ) ^ (D + D₀)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt pos).comp
        (tendsto_add_atTop_nat D₀))
  have opTgt : ∀ D, SuccH (z (D + D₀)) w (|c| / (p : ℝ) ^ (D + D₀)) := fun D =>
    (hFacE _ (Nat.le_add_left D₀ D)).mono (div_le_div_of_nonneg_right (le_abs_self c) (by positivity))
  intro a
  rw [stepEq_57 (fun D => z (D + D₀)) w _ he opTgt a]
  exact comapBoundCellIff n _ fun D => hz (D + D₀) _
/-- 由hx推出PrimeSubfieldCond_15。 -/
theorem limOut : PrimeSubfieldCond_15 := by
  intro p _ m Ω κ X 𝒩 x y hx lim M Φ h n hn
  obtain ⟨c, hc⟩ := lim
  exact limEventuallyAtTop (Fact.out : p.Prime).one_lt n (fun D => hx D M Φ h n hn)
    ⟨c, hc.mono fun D hD => (isHomIff h).2 hD⟩
end Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
end
end
noncomputable section
namespace Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
open APF APF.PPM Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.FibreTransport
open APF.ResGeo (PFC VecPow bVec)
namespace ArithAllDegreesFormCond_16
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
/-- 化简后证明和式恒等式。 -/
theorem addEq_118 (u v : List (VecPow p m × PFC p)) : wittVectorTeichmuller (u ++ v) = wittVectorTeichmuller u + wittVectorTeichmuller v := by
  simp [wittVectorTeichmuller, List.map_append, List.sum_append]
/-- 用归纳法证明L.flatMap恒等式。 -/
theorem flatMapEqSum {ι : Type} (L : List ι) (f : ι → List (VecPow p m × PFC p)) :
    wittVectorTeichmuller (L.flatMap f) = (L.map fun i => wittVectorTeichmuller (f i)).sum := by
  induction L with
  | nil => simp [wittVectorTeichmuller]
  | cons a L ih => simp [List.flatMap_cons, addEq_118, ih]
/-- 改写后证明幂恒等式。 -/
theorem mvPolyEqFinsupp (l c : ℕ) (hc : c < m + 1) :
    mvPolyAux_30 (Finsupp.single l ((p : ZMod (p ^ (m + 1))) ^ c) : VecPow p m) =
        Finsupp.single l ((p : WittField p) ^ c) := by
  have hlt : p ^ c < p ^ (m + 1) := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hc
  unfold mvPolyAux_30
  rw [Finsupp.mapRange_single, ← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.cast_pow]
/-- 逐点定义submSubfieldSubfield_3。 -/
def submSubfieldSubfield_3 (l : ℕ) (t : ℕ → PFC p) (n : ℕ) : List (VecPow p m × PFC p) :=
  (List.range n).map fun c => (Finsupp.single l ((p : ZMod (p ^ (m + 1))) ^ c), t c)
/-- 用归纳法证明和式恒等式。 -/
theorem finsuppSingle_11 (l : ℕ) (t : ℕ → PFC p) (n : ℕ) (hn : n ≤ m + 1) :
    wittVectorTeichmuller (submSubfieldSubfield_3 (m := m) l t n) =
      Finsupp.single l (∑ c ∈ Finset.range n,
          (p : WittField p) ^ c * WittVector.teichmuller p (t c)) := by
  induction n with
  | zero => simp [submSubfieldSubfield_3, wittVectorTeichmuller]
  | succ n ih =>
    have hlast := mvPolyEqFinsupp (p := p) (m := m) l n (by omega)
    rw [submSubfieldSubfield_3, List.range_succ, List.map_append, addEq_118, ← submSubfieldSubfield_3, ih (by omega),
      Finset.sum_range_succ, Finsupp.single_add]
    simp only [wittVectorTeichmuller, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hlast, Finsupp.smul_single, smul_eq_mul, mul_comm]
end ArithAllDegreesFormCond_16
open ArithAllDegreesFormCond_16 in
/-- 改写后证明该结论。 -/
theorem supportToList_2 : ArithAllDegreesFormCond_16 := by
  intro hD p _ m w hw0
  choose t ht using fun l => hD p (m + 1) (w l)
  refine ⟨w.support.toList.flatMap fun l => submSubfieldSubfield_3 l (t l) (m + 1), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, Finset.mem_toList, Finsupp.mem_support_iff, submSubfieldSubfield_3,
        List.mem_map,
      List.mem_range] at hx
    obtain ⟨l, hl, c, -, rfl⟩ := hx
    have hAlgNeZero : l ≠ 0 := fun h => hl (h ▸ hw0)
    simp [hAlgNeZero]
  · intro l
    rw [flatMapEqSum, Finset.sum_map_toList w.support fun i =>
        wittVectorTeichmuller (submSubfieldSubfield_3 (m := m) i (t i) (m + 1))]
    simp only [finsuppSingle_11 _ _ _ le_rfl, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with h
    · rw [← neg_sub]; exact (dvd_neg).2 (ht l)
    · simp [Finsupp.notMem_support_iff.1 h]
end Arithmetic.AllDegreesForm.FibreTransport.IsAlgZero
end
end

/- P.M64945 -/
/- 借助坐标重排研究随机变量的独立性。 -/
section
namespace Arithmetic.E.UnivFilterH
open Arithmetic.E.InlH
/-- 要求该结论。 -/
def ArithCond_106 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmSubgroupEquivCond_4
/-- 要求该结论。 -/
def ArithCond_113 : Prop := SubmCondZSubm → MaxCondCardCondCond → MetricSpaceMulActionCond
/-- 要求该结论。 -/
def ArithCond_85 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubgroupEquivDisjointCond
/-- 要求该结论。 -/
def ArithCond_108 : Prop := SubmCondZSubm → MaxCondCardCondCond → HeightTransferSubmCond → SubmSubgroupEquivCond_4 → MetricSpaceMulActionCond → SubgroupEquivDisjointCond →
    SubgroupEquivCardCond
/-- 要求ArithCond_81。 -/
def SubmCondCond_15 : Prop := SubmCondZSubm → MaxCondCardCondCond → ArithCond_81
/-- 要求SubgroupEquivCond。 -/
def SubmCondCond_16 : Prop := SubmCondZSubm → MaxCondCardCondCond → HeightTransferSubmCond → SubgroupEquivCardCond → SubgroupEquivCond
/-- 要求NeZeroSubmCond_3。 -/
def SubmCondCond_23 : Prop := SubmCondZSubm → MaxCondCardCondCond → NeZeroSubmCond_3
/-- 要求该结论。 -/
def SubmCondCond_21 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmSubgroupEquivCond_7
/-- 要求SubmPrimesCond_5。 -/
def SubmCondCond_7 : Prop := SubmCondZSubm → MaxCondCardCondCond → HeightTransferSubmCond → SubmPrimesCond_5
/-- 要求SubmCond_42。 -/
def SubmCondCond_8 : Prop := SubmCondZSubm → MaxCondCardCondCond → HeightTransferSubmCond → SubmCond_42
/-- 要求SubmCond_26。 -/
def SubmCondCond_11 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmCond_26
/-- 要求SubmDistCond。 -/
def SubmCondCond_12 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmDistCond
/-- 要求SubmCond_24。 -/
def SubmCondCond_27 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmCond_24
/-- 要求该结论。 -/
def ArithCond_92 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmLipschitzWithCond
end Arithmetic.E.UnivFilterH
end

/- P.M34584 -/
/- 借助坐标重排研究随机变量的独立性。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UnivFilterH.WinWt.TranscendentalEval
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.UnivFilterH
/-- 改写后证明APF.RMA.box恒等式。 -/
theorem negAddRevEq_3 {L : Type*} [CRL L] (u v : L2F L) : (APF.RMA.box (u.negShift) (v.negShift)) = ((APF.RMA.box (u) (v))).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2, RMA.boxMidEqL,
    L2F.natAbsE, L2F.addE, neg_add_rev]
/-- 由hx推出DependsOn。 -/
theorem dependsOnAux_10 {Γ : Type} {E : MSS → Γ} {J J' : Finset MAI} (h : DependsOn E (J : Set MAI))
    (hJA : J ⊆ J') :
    DependsOn E (J' : Set MAI) :=
  fun _ _ hx => h fun i hi => hx i (Finset.mem_coe.2 (hJA (Finset.mem_coe.1 hi)))
/-- 用归纳法证明所需的N存在。 -/
theorem val6 {ι : Type} (W : Finset ι) (q : ι → Finset MAI → Prop)
    (mono : ∀ i J J', J ⊆ J' → q i J → q i J') (h : ∀ i ∈ W, ∃ J, q i J) :
    ∃ N : Finset MAI, ∀ i ∈ W, q i N := by
  classical
  induction W using Finset.induction_on with
  | empty => exact ⟨∅, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | @insert a s ha ih =>
    obtain ⟨N, hN⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨J, hJA⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨N ∪ J, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact mono _ _ _ Finset.subset_union_right hJA
    · exact mono _ _ _ Finset.subset_union_left (hN i hi)
/-- 由多项式不等式推出乘积的上界。 -/
theorem xLeSqrt_3 {X r D δ : ℝ} (hClosedBallMembership : 0 ≤ X) (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hD0 : 0 ≤ D)
    (hX2 : X ^ 2 = 4 * r ^ 2 - D ^ 2) (hD : Real.sqrt 2 * r - δ ≤ D) : X ≤ Real.sqrt 2 * r + δ := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsr : (Real.sqrt 2 * r) ^ 2 = 2 * r ^ 2 := by rw [mul_pow, hs]
  have hB : 0 ≤ Real.sqrt 2 * r + δ := by positivity
  have hsq : X ^ 2 ≤ (Real.sqrt 2 * r + δ) ^ 2 := by
    rcases le_total δ (Real.sqrt 2 * r) with hc | hc
    · have h2 : (Real.sqrt 2 * r - δ) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith) hD 2
      nlinarith [sq_nonneg δ, mul_nonneg (mul_nonneg hs0 hr) hδ]
    · have hAddNeZero : 2 * r ≤ Real.sqrt 2 * r + δ := by nlinarith [mul_nonneg (sub_nonneg.2 hs1) hr]
      have h4 : (2 * r) ^ 2 ≤ (Real.sqrt 2 * r + δ)     ^ 2 := pow_le_pow_left₀ (by positivity) hAddNeZero 2
      nlinarith [sq_nonneg D]
  exact (pow_le_pow_iff_left₀ hClosedBallMembership hB two_ne_zero).1 hsq
/-- 由线性关系推出幂恒等式。 -/
theorem powEqDist {A : AGG} (g : APF.Ultralimits.sgEquiv) (y : A.M.F) :
    radius ((APF.RMA.box (y) (g • y))).negShift ^ 2 = 4 * radius y.negShift ^ 2 - dist y (g • y) ^ 2 := by
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  have hnm : radius (g • y).negShift = radius y.negShift := CastSeparable.isoEqEq3 g y
  have spanUniv_33 : (g • y).mom1 = y.mom1 := GsGeo.sgMatEq A.toGsGeo g y
  have e1 := RMA.powEqMat y.negShift (g • y).negShift
  have e2 := RMA.intIoi y.negShift (g • y).negShift
  have e3A : dist y (g • y) ^ 2 = dist y.negShift (g • y).negShift ^ 2 := by
    rw [L2F.distE12 hm y (g • y), spanUniv_33]; ring
  rw [← negAddRevEq_3]
  rw [hnm] at e1 e2
  linarith
/-- 用反证法证明该结论。 -/
theorem heightTransferHlocMon (hR : HeightTransferSubmCond) (hX : SubmSubgroupEquivCond_4) (hD : MetricSpaceMulActionCond) (hF : SubgroupEquivDisjointCond) : SubgroupEquivCardCond := by
  classical
  have hT : HtTransferA := hR.2.2.2.1
  have hlocMon : SubgroupEquivSupportMonomial := hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro A d n S I y e m finrankLog_3 withTopAux_4 he hAddLeFoldl
  obtain ⟨onePtD, cAux_3, hDy⟩ := id finrankLog_3
  have transferAux_4 : ∀ g : APF.Ultralimits.sgEquiv, S.SmH (g • y) := fun g => by
    obtain ⟨a, b, c⟩ := hlocMon d y S.ratFuncSubmodule g onePtD cAux_3
    exact (show A.IsFinGenerated (g • y) ∧ BinFm.IntStep (g • y) S.ratFuncSubmodule ∧ d.D (g • y) ≤
        S.TrdegOverCondition from ⟨a, b, c.le.trans hDy⟩)
  have htrAux : 0 ≤ S.algIndepEqZero := Real.sqrt_nonneg _
  have algMap147 : ∀ (P : Nat.Primes) (k : APF.Ultralimits.sgEquiv), A.reduceFil P (k • y) = k • A.reduceFil P y :=
      fun P k => A.res5 P k y
  obtain ⟨B1A, hB1, h1⟩ := withTopAux_4
  obtain ⟨N₀, hN₀⟩ := val6 S.W (fun P J => P ∉ B1A → ∃ (Γ : Type) (E : MSS → Γ) (w : (A.res P).M.F),
      DependsOn E (J : Set MAI) ∧ Indep E (ResGeo.smSz I) ∧ (∀ h : APF.Ultralimits.sgEquiv, moveVar h E = E → h • w = w) ∧
      dist (A.reduceFil P y) w ≤ e)
    (fun P J J' hJA hq hP => by
      obtain ⟨Γ, E, w, hE, hrestA⟩ := hq hP
      exact ⟨Γ, E, w, dependsOnAux_10 hE hJA, hrestA⟩)
    (fun P hP => by
      by_cases logHt8 : P ∈ B1A
      · exact ⟨∅, fun h => absurd logHt8 h⟩
      · obtain ⟨Γ, E, w, overIndep_2, hfix, hdist⟩ := h1 P hP logHt8
        obtain ⟨J, hJA⟩ := overIndep_2.1
        exact ⟨J, fun _ => ⟨Γ, E, w, hJA, overIndep_2, hfix, hdist⟩⟩)
  have hN : ∀ P ∈ S.W, P ∉ B1A → ∃ (Γ : Type) (E : MSS → Γ) (w : (A.res P).M.F),
      DependsOn E ((I ∪ N₀ : Finset MAI) : Set MAI) ∧ Indep E (ResGeo.smSz I) ∧
      (∀ h : APF.Ultralimits.sgEquiv, moveVar h E = E → h • w = w) ∧ dist (A.reduceFil P y) w ≤ e := fun P hP logHt8 => by
    obtain ⟨Γ, E, w, hE, hrestA⟩ := hN₀ P hP logHt8
    exact ⟨Γ, E, w, dependsOnAux_10 hE Finset.subset_union_right, hrestA⟩
  obtain ⟨g, K', hK', hEx⟩ := ResGeo.exDisjoint ((I ∪ N₀) \ I) (I ∪ (I ∪ N₀))
  have hd1Core : Disjoint I ((I ∪ N₀) \ I ∪ K') := Finset.disjoint_left.2 fun x hxI hx => by
    rcases Finset.mem_union.1 hx with h | h
    · exact (Finset.mem_sdiff.1 h).2 hxI
    · exact Finset.disjoint_left.1 hK' h (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))
  have hd2Core : Disjoint K' ((I ∪ N₀) \ I) :=
    Finset.disjoint_left.2 fun x hx hx' =>
        Finset.disjoint_left.1 hK' hx (Finset.mem_union_left _ hx')
  have hsub1Core : I ∪ N₀ ⊆ I ∪ ((I ∪ N₀) \ I) := fun x hx => by
    simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
  have oneInfty2 : DisjointRenamingCond I g := by
    unfold DisjointRenamingCond; exact ⟨(I ∪ N₀) \ I ∪ K', hd1Core, (ResGeo.EquivPermH.renaming hEx).1⟩
  obtain ⟨g', N', hNN', hfarAux, homMove⟩ := hF y onePtD (I ∪ N₀)
  obtain ⟨MatrixDetCond, frameAux_3, h3⟩ := hT S y (g' • y) finrankLog_3 (transferAux_4 g')
  obtain ⟨P, hPW, logHt8⟩ : ∃ P ∈ S.W, P ∉ B1A ∪ MatrixDetCond := by
    by_contra hno
    push_neg at hno
    have hc1 := Finset.card_le_card (show S.W ⊆ B1A ∪ MatrixDetCond from fun P hP => hno P hP)
    have hc2Core := Finset.card_union_le B1A MatrixDetCond
    have hc : (S.W.card : ℝ) ≤ B1A.card + MatrixDetCond.card := by exact_mod_cast hc1.trans hc2Core
    have h0 : (0 : ℝ) ≤ MatrixDetCond.card := Nat.cast_nonneg _
    linarith
  rw [Finset.mem_union, not_or] at logHt8
  obtain ⟨Γ, E, w, primesAux_23, overIndep_2, hfix, hdist⟩ := hN P hPW logHt8.1
  obtain ⟨-, -, lamAux_82, -⟩ := h3 P hPW logHt8.2
  rw [algMap147 P g'] at lamAux_82
  have hGDivisibility := hX E I ((I ∪ N₀) \ I) K' g hd1Core hd2Core (dependsOnAux_10 primesAux_23 hsub1Core) hEx overIndep_2
  have hIndepEqHNN : Indep (moveVar g' E) E := ResGeo.indepA (homMove E primesAux_23) primesAux_23 hNN'.symm
  have heq := hD E w g g' hfix hGDivisibility.1 hIndepEqHNN
  have hlip : dist (A.reduceFil P y) (A.reduceFil P (g • y)) ≤ dist y (g • y) := by
    simpa using (A.distBd3 P).dist_le_mul y (g • y)
  rw [algMap147 P g] at hlip
  have a1 := dist_triangle4 w (A.reduceFil P y) (g • A.reduceFil P y) (g • w)
  have a2 := dist_triangle4 (A.reduceFil P y) w (g' • w) (g' • A.reduceFil P y)
  have b1A := dist_smul g (A.reduceFil P y) w
  have b2A := dist_smul g' w (A.reduceFil P y)
  have b3A := dist_comm w (A.reduceFil P y)
  have hd' : Real.sqrt 2 * radius y.negShift ≤ dist y (g' • y) := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hB : 0 ≤ Real.sqrt 2 * radius y.negShift := mul_nonneg (Real.sqrt_nonneg _) (RMA.valNN _)
    refine (pow_le_pow_iff_left₀ hB dist_nonneg two_ne_zero).1 ?_
    rw [hfarAux, mul_pow, hs]
  have hchain : Real.sqrt 2 * radius y.negShift - (4 * e + S.algIndepEqZero) ≤ dist y (g • y) := by linarith
  have hnorm : radius ((APF.RMA.box (y) (g • y))).negShift ≤ Real.sqrt 2 * radius y.negShift + (4 * e + S.algIndepEqZero) :=
    xLeSqrt_3 (RMA.valNN _) (RMA.valNN _) (by linarith) dist_nonneg
        (powEqDist g y) hchain
  obtain ⟨B2Core, hB2, h2⟩ := hT S y (g • y) finrankLog_3 (transferAux_4 g)
  refine ⟨g, oneInfty2, hnorm, ?_⟩
  unfold SmBd2 PrimesPmin.EvalGtNcard
  refine ⟨B1A ∪ B2Core, ?_, fun Q hQ hQLeB => ?_⟩
  · have hc := Finset.card_union_le B1A B2Core
    have hc' : ((B1A ∪ B2Core).card : ℝ) ≤ B1A.card + B2Core.card := by exact_mod_cast hc
    linarith
  · rw [Finset.mem_union, not_or] at hQLeB
    obtain ⟨Γ, E, w, primesAux_23, overIndep_2, hfix, hdist⟩ := hN Q hQ hQLeB.1
    obtain ⟨-, h2b, -, -⟩ := h2 Q hQ hQLeB.2
    rw [algMap147 Q g] at h2b
    have hGDivisibility := hX E I ((I ∪ N₀) \ I) K' g hd1Core hd2Core (dependsOnAux_10 primesAux_23 hsub1Core) hEx overIndep_2
    refine ⟨Γ × Γ, ResGeo.pairV (moveVar g E) E, (APF.RMA.box (w) (g • w)), hGDivisibility.2, fun h hh => ?_, ?_⟩
    · have hA : moveVar h (moveVar g E) = moveVar g E := congrArg (fun F : MSS → Γ × Γ => fun ω => (F ω).1) hh
      have hB : moveVar h E = E := congrArg (fun F : MSS → Γ × Γ => fun ω => (F ω).2) hh
      have hw : h • w = w := hfix h hB
      have hEvalEqZero : h • g • w = g • w := by
        have hc := hfix (g⁻¹ * h * g) (by
          show moveVar g⁻¹ (moveVar h (moveVar g E)) = E
          rw [hA]; exact funext fun ω => congrArg E (g.1.symm_apply_apply ω))
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at hc
        exact hc
      calc h • ((APF.RMA.box (w) (g • w))) = (APF.RMA.box (h • w) (h • (g • w))) := GsGeo.sgAbsEq2 (A.res Q) h w (g • w)
        _ = (APF.RMA.box (w) (g • w)) := by rw [hw, hEvalEqZero]
    · have prodMulDistribHprod := RMA.distBd (A.reduceFil Q y) (g • A.reduceFil Q y) w (g • w)
      have b1A := dist_smul g (A.reduceFil Q y) w
      have triA := dist_triangle (A.reduceFil Q ((APF.RMA.box (y) (g • y)))) ((APF.RMA.box (A.reduceFil Q y) (g • A.reduceFil Q y))) ((APF.RMA.box (w) (g • w)))
      linarith
/-- 由hR推出ArithCond_108。 -/
theorem arithFilter_3 : ArithCond_108 := fun _ _ hR hX hD hF => heightTransferHlocMon hR hX hD hF
end Arithmetic.E.UnivFilterH.WinWt.TranscendentalEval
end
end

/- P.M99027 -/
/- 借助坐标重排研究随机变量的独立性。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.UnivFilterH.WinWt.Indep
open APF APF.ResGeo Arithmetic.E.UnivFilterH
/-- 按条件分段定义elimBound_3。 -/
def elimBound_3 (I : Finset MAI) (t : (n : I) → Fin (CoordAlph.size (n : MAI))) (ω : MSS) : MSS :=
  fun n => if h : n ∈ I then t ⟨n, h⟩ else ω n
/-- 逐点验证elimBound_3恒等式。 -/
theorem elimBoundEq_20 (I : Finset MAI) (ω : MSS) : elimBound_3 I (smSz I ω) ω = ω :=
  funext fun n => by
    unfold elimBound_3
    split_ifs with h
    · rfl
    · rfl
/-- 由elimBoundEq_20推出elimBound_3恒等式。 -/
theorem elimBoundEq_19 {I : Finset MAI} {t : (n : I) → Fin (CoordAlph.size (n : MAI))} {ω : MSS}
    (h : smSz I ω = t) :
    elimBound_3 I t ω = ω := h ▸ elimBoundEq_20 I ω
/-- 由定义得DependsOn。 -/
theorem dependsOnGtElimBound {Γ : Type} {E : MSS → Γ} {I K : Finset MAI}
    (hE : DependsOn E ((I ∪ K : Finset MAI) : Set MAI))
    (t : (n : I) → Fin (CoordAlph.size (n : MAI))) :
    DependsOn (fun ω => E (elimBound_3 I t ω)) (K : Set MAI) := by
  intro ω ω' e
  apply hE
  intro n hn
  unfold elimBound_3
  split_ifs with h
  · rfl
  · exact e n ((Finset.mem_union.1 (Finset.mem_coe.1 hn)).resolve_left h)
/-- 由ExpDep.valPos22推出eventProb为正。 -/
theorem submSizePos (I : Finset MAI) (t : (n : I) → Fin (CoordAlph.size (n : MAI))) :
    0 < eventProb (fun ω => smSz I ω = t) :=
  ExpDep.valPos22 ((ExpDep.locSmSz I).comp (· = t)) (ω := extendZero I t)
      (ExpDep.smSzEqX I t)
/-- 改写后证明该结论。 -/
theorem disjointMonoRight : SubmSubgroupEquivCond_4 := by
  intro Γ E I K K' g hDisjointEqDisjointUnionRight hKInclusion hDepPos_3 hex hind
  classical
  have hIK : Disjoint I K := hDisjointEqDisjointUnionRight.mono_right Finset.subset_union_left
  have hGDivisibility : moveVar g (smSz I) = smSz I :=
    ResGeo.Renaming.zId2 (ResGeo.EquivPermH.renaming hex).1 hDisjointEqDisjointUnionRight.symm
        (ExpDep.dependsSz I)
  have hB : ∀ (b : Γ) (t : (n : I) → Fin (CoordAlph.size (n : MAI))),
      DependsOn (fun ω => E (elimBound_3 I t ω) = b) (K : Set MAI) := fun b t =>
    ExpDep.dependsOn3 (dependsOnGtElimBound hDepPos_3 t) (ExpDep.dependsGt _ (· = b))
  have integralClosureAdjoin : ∀ (a : Γ) (t : (n : I) → Fin (CoordAlph.size (n : MAI))),
      DependsOn (moveVar g fun ω => E (elimBound_3 I t ω) = a) (K' : Set MAI) := fun a t => by
    have := ResGeo.EquivPermH.dependsOn4 hex (J := ∅) (Finset.disjoint_empty_left _)
      (Z := fun ω => E (elimBound_3 I t ω) = a) (by rw [Finset.empty_union]; exact hB a t)
    rw [Finset.empty_union] at this
    exact this
  have algebraicClosureAux_18 : ∀ t : (n : I) → Fin (CoordAlph.size (n : MAI)),
      DependsOn (fun ω => smSz I ω = t) (I : Set MAI) := fun t =>
    ExpDep.dependsOn3 (ExpDep.dependsSz I)
        (ExpDep.dependsGt _ (· = t))
  have pB : ∀ (b : Γ) (t : (n : I) → Fin (CoordAlph.size (n : MAI))),
      eventProb (fun ω => E (elimBound_3 I t ω) = b) = eventProb (fun ω => E ω = b) := fun b t => by
    have h1 : eventProb (fun ω => E ω = b ∧ smSz I ω = t) =
        eventProb (fun ω => E ω = b) * eventProb (fun ω => smSz I ω = t) :=
      hind.2.2 b t
    have h2 : eventProb (fun ω => E ω = b ∧ smSz I ω = t) =
        eventProb (fun ω => smSz I ω = t) * eventProb (fun ω => E (elimBound_3 I t ω) = b) := by
      rw [← ExpDep.mul115 (algebraicClosureAux_18 t) (hB b t) hIK]
      exact ExpDep.propextSmEq fun ω => ⟨fun ⟨e, x⟩ => ⟨x, by rw [elimBoundEq_19 x]; exact e⟩,
        fun ⟨x, e⟩ => ⟨by rw [elimBoundEq_19 x] at e; exact e, x⟩⟩
    exact mul_left_cancel₀ (submSizePos I t).ne' (h2.symm.trans (h1.trans (mul_comm _ _)))
  have triple : ∀ (a b : Γ) (t : (n : I) → Fin (CoordAlph.size (n : MAI))),
      eventProb (fun ω => smSz I ω = t ∧ (moveVar g E ω = a ∧ E ω = b)) =
        eventProb (fun ω => smSz I ω = t) * (eventProb (fun ω => E ω = a) * eventProb (fun ω => E ω = b)) :=
                 fun a b t => by
    have hDependsOnEqLoc : DependsOn (fun ω => E (elimBound_3 I t ω) = b ∧ moveVar g (fun ω => E (elimBound_3 I t ω) = a) ω)
        ((K ∪ K' : Finset MAI) : Set MAI) := fun ω ω' e =>
      congrArg₂ And (hB b t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_left _ hn)))
        (integralClosureAdjoin a t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_right _ hn)))
    have e1 : eventProb (fun ω => smSz I ω = t ∧ (moveVar g E ω = a ∧ E ω = b)) =
        eventProb (fun ω => smSz I ω = t ∧ (E (elimBound_3 I t ω) = b ∧ moveVar g (fun ω => E (elimBound_3 I t ω) = a) ω)) := by
      refine ExpDep.propextSmEq fun ω => and_congr_right fun x => ?_
      have x' : smSz I (g.1.symm ω) = t := (congrFun hGDivisibility ω).trans x
      have s1 : (moveVar g E ω = a) ↔ moveVar g (fun ω => E (elimBound_3 I t ω) = a) ω := by
        show E (g.1.symm ω) = a ↔ E (elimBound_3 I t (g.1.symm ω)) = a
        rw [elimBoundEq_19 x']
      rw [s1, elimBoundEq_19 x, and_comm]
    rw [e1, ExpDep.mul115 (algebraicClosureAux_18 t) hDependsOnEqLoc hDisjointEqDisjointUnionRight,
      ExpDep.mul115 (hB b t) (integralClosureAdjoin a t) hKInclusion.symm,
      locE2 g ⟨K, hB a t⟩, pB a t, pB b t, mul_comm (eventProb fun ω => E ω = b)]
  have hLoc : ∀ a b : Γ, Loc (fun ω => moveVar g E ω = a ∧ E ω = b) := fun a b =>
    ((hind.1.locA g).evalEqZero hind.1).comp fun x => x.1 = a ∧ x.2 = b
  have valLtOne7 : ∀ a b : Γ, eventProb (fun ω => moveVar g E ω = a ∧ E ω = b) =
      eventProb (fun ω => E ω = a) * eventProb (fun ω => E ω = b) := fun a b => by
    rw [← ExpDep.sum27 (ExpDep.locSmSz I) (hLoc a b)
        (s := Finset.univ) fun _ _ => Finset.mem_univ _,
      Finset.sum_congr rfl fun t _ => triple a b t, ← Finset.sum_mul,
      ExpDep.iccEqW (ExpDep.locSmSz I) fun _ => Finset.mem_univ _, one_mul]
  have sr22 : ∀ a : Γ, eventProb (fun ω => moveVar g E ω = a) = eventProb (fun ω => E ω = a) := fun a =>
    locE2 g (hind.1.comp (· = a))
  refine ⟨⟨hind.1.locA g, hind.1, fun a b => by rw [valLtOne7, sr22]⟩,
    (hind.1.locA g).evalEqZero hind.1, ExpDep.locSmSz I, fun c t => ?_⟩
  obtain ⟨a, b⟩ := c
  have e2 : eventProb (fun ω => ResGeo.pairV (moveVar g E) E ω = (a, b) ∧ smSz I ω = t) =
      eventProb (fun ω => smSz I ω = t ∧ (moveVar g E ω = a ∧ E ω = b)) :=
    ExpDep.propextSmEq fun ω => by rw [Prod.ext_iff, and_comm]
  have e3A : eventProb (fun ω => ResGeo.pairV (moveVar g E) E ω = (a, b)) =
      eventProb (fun ω => moveVar g E ω = a ∧ E ω = b) :=
    ExpDep.propextSmEq fun ω => Prod.ext_iff
  rw [e2, e3A, triple, valLtOne7, mul_comm]
/-- 逐点验证该结论。 -/
theorem locAux_39 : MetricSpaceMulActionCond := by
  intro X _ _ _ Γ E w g g' hfix h1 h2
  have l : SameLaw (moveVar g E) (moveVar g' E) := fun c =>
    (ExpDep.locA6 h1.2.1 g c).trans (ExpDep.locA6 h1.2.1 g' c).symm
  obtain ⟨γ, hSubMemIdeal_2, vecMulVecAux⟩ := ExpDep.residualEqLog (h1.1.evalEqZero h1.2.1) (h2.1.evalEqZero h2.2.1)
    (ExpDep.extIffHE h1 h2 l fun _ => rfl)
  have hw : γ • w = w := hfix γ vecMulVecAux
  have hk : moveVar (g'⁻¹ * γ * g) E = E := by
    funext ω
    have := congrFun hSubMemIdeal_2 (g'.1 ω)
    show E (g.1.symm (γ.1.symm (g'.1 ω))) = E ω
    refine this.trans ?_
    show E (g'.1.symm (g'.1 ω)) = E ω
    rw [Equiv.symm_apply_apply]
  have hk' : (g'⁻¹ * γ * g) • w = w := hfix _ hk
  have hCardLeG_3 : γ • (g • w) = g' • w := by
    have := congrArg (g' • ·) hk'
    simpa [mul_smul] using this
  calc dist w (g • w) = dist (γ • w) (γ • (g • w)) := (dist_smul γ w (g • w)).symm
    _ = dist w (g' • w) := by rw [hw, hCardLeG_3]
/-- 验证ArithCond_106。 -/
theorem arithCond_31 : ArithCond_106 := fun _ _ => disjointMonoRight
/-- 由locAux_39推出ArithCond_113。 -/
theorem locAux_31 : ArithCond_113 := fun _ _ => locAux_39
end Arithmetic.E.UnivFilterH.WinWt.Indep
end
end

/- P.M11860 -/
/- 借助坐标重排研究随机变量的独立性。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UnivFilterH.WinWt.MatAlg
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.UnivFilterH
/-- 用反证法证明L2F.mapRank恒等式。 -/
theorem pushNegEq {L L' : Type*} [CRL L] [CRL L'] (f : L →o L') (hvAux) (ht : f ⊤ = ⊤)
    {φ : ℝ → ℝ} (h : L2F.PrimesPmin φ) (hc : Continuous φ) (x : L2F L) :
    L2F.mapRank f hvAux ht (L2F.comp φ h x) = L2F.comp φ h (L2F.mapRank f hvAux ht x) := by
  refine L2F.ext (funext fun a => ?_)
  rw [L2F.stepE2]
  by_cases h1 : ∀ b, a ≤ φ b
  · rw [L2F.IntAemeasurable.stepEqTop4 h _ h1, L2F.IntAemeasurable.stepEqTop4 h _ h1, ht]
  by_cases h2 : ∀ b, φ b < a
  · rw [L2F.IntAemeasurable.stepEqBot4 h _ h2,
        L2F.IntAemeasurable.stepEqBot4 h _ h2,
      L2F.bot2 f hvAux]
  push_neg at h1 h2
  obtain ⟨b0A, hb0Aux⟩ := h1
  obtain ⟨b1A, hb1⟩ := h2
  have hbdd : BddBelow {b | a ≤ φ b} := ⟨b0A, fun b hb => by
    by_contra hlt
    push_neg at hlt
    exact absurd ((show a ≤ φ b from hb).trans (h.mono hlt.le)) (not_le.2 hb0Aux)⟩
  have hNeA : ({b | a ≤ φ b} : Set ℝ).Nonempty := ⟨b1A, hb1⟩
  have hclAux : IsClosed {b | a ≤ φ b} := isClosed_le continuous_const hc
  have hmem : a ≤ φ (sInf {b | a ≤ φ b}) := hclAux.csInf_mem hNeA hbdd
  have hiff : ∀ b, a ≤ φ b ↔ sInf {b | a ≤ φ b} ≤ b := fun b =>
    ⟨fun hb => csInf_le hbdd hb, fun hb => hmem.trans (h.mono hb)⟩
  rw [L2F.IntAemeasurable.step21 h _ hiff, L2F.IntAemeasurable.step21 h _ hiff]
  all_goals exact rfl
/-- 逐点验证SubmCondCond_7。 -/
theorem hBCard : SubmCondCond_7 := by
  intro hV _ _ A d n S σ _ _ τ _ _ F Z w y e p m m' Φ hT hw hM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := hV
  obtain ⟨B, hB, hT⟩ := hT
  obtain ⟨B', hB', hM⟩ := hM
  refine ⟨B ∪ B', ?_, fun P hP logHt8 E hE => ?_⟩
  · calc ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ m + m' := add_le_add hB hB'
  · rw [Finset.mem_union, not_or] at logHt8
    obtain ⟨hs, hc⟩ := hM P hP logHt8.2
    have hEImpl := hH _ F E p Z (Φ P) hE hs hc
    refine ⟨w P fun β ω => Φ P (fun α => E α ω) β, fun g hg => ?_, hT P hP logHt8.1 _ hEImpl⟩
    rw [hw P hP _ g hEImpl.1]
    congr 1
    funext β ω
    show Φ P (fun α => E α (g.1.symm ω)) β = Φ P (fun α => E α ω) β
    exact congrArg (fun v => Φ P v β) (funext fun α => congrFun (hg α) ω)
/-- 由线性关系推出SubmCondCond_8。 -/
theorem hyHB : SubmCondCond_8 := by
  intro _ _ hR A d n S σ _ _ F y y' e e' p m m' h h' hy hy'
  obtain ⟨-, -, -, hT, -⟩ := hR
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  refine ⟨B ∪ B' ∪ C, ?_, fun P hP logHt8 E hE => ?_⟩
  · have h1 := Finset.card_union_le (B ∪ B') C
    have h2 := Finset.card_union_le B B'
    have h3 : ((B ∪ B' ∪ C).card : ℝ) ≤ (B.card : ℝ) + B'.card + C.card := by
      exact_mod_cast (h1.trans (by omega))
    linarith
  · simp only [Finset.mem_union, not_or] at logHt8
    obtain ⟨⟨hP1, hP2⟩, hdimLe⟩ := logHt8
    obtain ⟨u, hu, d1⟩ := hw P hP hP1 E hE
    obtain ⟨u', hu', d2⟩ := hw' P hP hP2 E hE
    refine ⟨(APF.RMA.box (u) (u')), fun g hg => ?_, ?_⟩
    · show (A.res P).actFil g ((APF.RMA.box (u) (u'))) = (APF.RMA.box (u) (u'))
      rw [GsGeo.sgAbsEq2]
      exact congrArg₂ (fun v w : (A.res P).M.F => APF.RMA.box v w) (hu g hg) (hu' g hg)
    · have t := (hc P hP hdimLe).2.1
      have powInj := APF.RMA.distBd (A.reduceFil P y) (A.reduceFil P y') u u'
      have triA := dist_triangle (A.reduceFil P ((APF.RMA.box (y) (y')))) ((APF.RMA.box (A.reduceFil P y) (A.reduceFil P y'))) ((APF.RMA.box (u) (u')))
      linarith
/-- 改写后证明SubmCondCond_11。 -/
theorem resAux_12 : SubmCondCond_11 := by
  intro _ _ A d n S σ _ _ F y e p m ξ h
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  obtain ⟨u, hu, d1⟩ := hw P hP logHt8 E hE
  refine ⟨ξ • u, fun g hg => ?_, ?_⟩
  · show (A.res P).actFil g (ξ • u) = ξ • u
    rw [GsGeo.sgAbsEq]
    exact congrArg (ξ • ·) (hu g hg)
  · rw [AGG.resE, APF.RMA.distE]
    exact mul_le_mul_of_nonneg_left d1 ξ.coe_nonneg
/-- 由线性关系推出SubmCondCond_12。 -/
theorem evalBoundDist : SubmCondCond_12 := by
  intro _ _ A d n S σ _ _ F y y' e e' p m h hd
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  obtain ⟨u, hu, d1⟩ := hw P hP logHt8 E hE
  refine ⟨u, hu, ?_⟩
  have evalBd : dist (A.reduceFil P y') (A.reduceFil P y) ≤ dist y' y := by
    simpa using (APF.AGG.distBd3 (A := A) P).dist_le_mul y' y
  have triA := dist_triangle (A.reduceFil P y') (A.reduceFil P y) u
  linarith
/-- 改写后证明ArithCond_92。 -/
theorem resAct : ArithCond_92 := by
  intro _ _ A d n S σ _ _ F y e p m φ hφ hL h
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  obtain ⟨u, hu, d1⟩ := hw P hP logHt8 E hE
  refine ⟨L2F.comp φ hφ u, fun g hg => ?_, ?_⟩
  · have e0 := pushNegEq (⟨((A.res P).act.hom g).app Unit, OrderHomClass.mono _⟩ :
        (A.res P).M.Sub Unit →o (A.res P).M.Sub Unit) ((A.res P).rank_act g Unit)
        (((A.res P).act.hom g).app Unit).map_top' hφ hL.continuous u
    exact e0.trans (congrArg (L2F.comp φ hφ) (hu g hg))
  · have e1 : A.reduceFil P (L2F.comp φ hφ y) = L2F.comp φ hφ (A.reduceFil P y) :=
      pushNegEq (A.red P (ι := Unit)) (A.rank_red P) (A.redEqTop2 P) hφ hL.continuous y
    rw [e1]
    refine ((L2F.lipschitzWith4 hφ hL).dist_le_mul _ _).trans ?_
    rw [NNReal.coe_one, one_mul]
    exact d1
end Arithmetic.E.UnivFilterH.WinWt.MatAlg
end
end
