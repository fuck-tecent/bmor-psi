import Conjectures.Goldbach.AlreadFieldsGeneral.GeneralPosition
import Conjectures.Goldbach.AlreadFieldsGeneral.TowerStepDistances
import Conjectures.Goldbach.AlreadFieldsGeneral.UltralimitSequences2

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

/- P.M44363 -/
/- 研究数域上的高度与对数根基之间的关系。 -/
section
namespace Arithmetic.E
open modularCard
/-- 取constantMCore为P (2 * k * D (20 * k ^ 4))。 -/
def constantMCore (D P : ℕ → ℕ) (k : ℕ) : ℕ := P (2 * k * D (20 * k ^ 4))
/-- 用幂运算定义constantHCore。 -/
def constantHCore (F : ℕ → ℕ) (k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (1000 * k ^ 8) + 1)) ^ 2
end Arithmetic.E
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits MvPolynomial modularCard
open APF.PPM (sm6 UFRep)
/-- 要求所需的s存在。 -/
def DepCardCond_2 (F : ℕ → ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) →
    Fintype.card ι ≤ k → n ≤ k → ∃ s : UFRep, s.A ≤ F k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ F k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (ζ : BotCases W n) (σ : ℝ)
      (E : G.mat2 dep → ResGeo.MSS → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
      PPM.ValMvP ζ (σ ^ 2) → ResGeo.LocU (fun ω α => E α ω) → F k ≤ σ → σ ^ 3 ≤ p →
      1 ≤ F k * G.relDep s ζ E σ ∧ ∀ x x' : sm6 (IhCases ι V), x.ForAllA (IhCases.SrLam k) → x'.ForAllA (IhCases.SrLam k) →
        PPM.WittGeo.saMvP2 x + PPM.WittGeo.saMvP2 x' ≤ k →
        |RLat.rel (G.sub4 s ζ E σ y x) (G.sub4 s ζ E σ y x') - G.relDep s ζ E σ * comapA p dep (s.N * σ) y x x'| ≤
          1 / k * G.relDep s ζ E σ
/-- 要求所需的F存在。 -/
def ComputableMonotoneCond_3 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ Monotone F ∧ DepCardCond_2 F
/-- 要求乘积的上界。 -/
def RulesSumCond (T : FinRules) (len : sm6 (IhCases T.ι T.V) → sm6 (IhCases T.ι T.V) → ℝ) (dp : T.V → T.ι → ℝ) (e : ℝ) : Prop :=
  ∀ r ∈ T.rules, ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K T.o) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g * (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + e
end Arithmetic.E
end
end

/- P.M47063 -/
/- 研究数域上的高度与对数根基之间的关系。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.PPM.WCP MvPolynomial NumberField modularCard
open APF.PPM (sm6 finrankAux)
/-- 取WittField为WittVector p (ResGeo.PFC p)。 -/
abbrev WittField (p : ℕ) [Fact p.Prime] : Type := WittVector p (ResGeo.PFC p)
/-- 由比值定义normFinrank。 -/
def normFinrank {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ :=
  intHt (Algebra.norm ℤ x) / Module.finrank ℚ F
/-- 要求ρ.totalDegree的上界。 -/
def TotalDegreeCoeffCond {F : Type} [Field F] [NumberField F] {ι : Type} (k Q : ℕ) (J : ℝ)
    (ρ : MvPolynomial ι (𝓞 F)) : Prop :=
  ρ.totalDegree ≤ k ∧ ∀ a, Q * localHeight (ρ.coeff a) ≤ J
/-- 逐点定义submSubfield_6。 -/
def submSubfield_6 (p : ℕ) [Fact p.Prime] {ι κ : Type} (n k : ℕ) (ρ : κ → MvPolynomial ι (WittField p))
    (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) : ℕ → Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : ι => n) :=
  null (φ := Unit) p (ResGeo.PFC p) n k
    (fun i => eval₂ (WittVector.map C) (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ i)) τ γ
    fun j _ => grpOver p _ _ (X (u j)) ^ g j
/-- 要求ev为零。 -/
def SubmSubfieldSubfieldCond (p : ℕ) [Fact p.Prime] {ι κ : Type} (n s k : ℕ) (z : ι → WittField p)
    (ρ : κ → MvPolynomial ι (WittField p))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ G ∈ submSubfield_6 p n k ρ u g τ γ s, ev (ResGeo.PFC p) (fun _ : ι => n) z G = 0
section Calculus
variable (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ]
  (n s k Q : ℕ) (J : ℝ)
/-- 要求所需的p存在。 -/
def MvPolyEvalCond_30 (ok : 𝓞 F → Prop) : Prop :=
  ∀ (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ)
      (M : 𝓞 F),
    (∀ l, localHeight (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) → (∀ i, TotalDegreeCoeffCond k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ ok (z (u j)) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (normFinrank (z (u j)) / J)) →
    M ≠ 0 → normFinrank M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* WittField p), IsUnit (σ M) ∧ k < p ∧
      SubmSubfieldSubfieldCond p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (ρ i)) u g τ γ
/-- 要求MvPolyEvalCond_30非零。 -/
def ArithAllDegreesFormCond_6 : Prop := MvPolyEvalCond_30 F ι κ n s k Q J fun u => u ≠ 0
/-- 要求共轭绝对值的上界。 -/
def HouseCond : Prop := MvPolyEvalCond_30 F ι κ n s k Q J fun u => ∀ φ : F →+* ℂ, house (u : F) ≤ 3 * ‖φ u‖
/-- 要求所需的q存在。 -/
def NormFinrankPrimeCond_2 : Prop :=
  ∀ (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F),
      (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ normFinrank (w j) ≤ J / 4 ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤
        g j * (normFinrank (w j) / J)) →
    M ≠ 0 → normFinrank M ≤ k * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)),
      (∀ l, e l * Real.log q ≤ τ l * J ∧ Q * (localHeight (y l) - e l * Real.log q) ≤ J) →
      (∀ i, TotalDegreeCoeffCond k Q J (ρ i) ∧ aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0) →
      (∀ j < s, y (pl j) = w j) →
      ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* WittField p), p ≠ q ∧ IsUnit (σ M) ∧ k < p ∧
        ∀ z : ι → WittField p, (∀ l, (q : WittField p) ^ e l * z l = σ (y l)) →
          SubmSubfieldSubfieldCond p n s k z (fun i => MvPolynomial.map σ (ρ i)) pl g τ γ
end Calculus
section Mirror
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
  (y : V → ι → WittField p)
/-- 定义submSubfield_13的取值规则。 -/
def submSubfield_13 : IhCases ι V → Submodule (ResGeo.PFC p) (DualCarrier p dep (ResGeo.PFC p) N)
  | .t z T θ => natEqPoly p dep _ N (smDep4 dep _ (y z) (valLtOne2 T) (θ * N))
  | .c ω γ => natEqPoly p dep _ N (smDep6 p dep _ (fun l => (ω l : ℝ)) (γ * N))
/-- 由比值定义evalSubmSubfield。 -/
def evalSubmSubfield (x x' : sm6 (IhCases ι V)) : ℝ :=
  finrankAux (x.eval (submSubfield_13 p dep N y)) (x'.eval (submSubfield_13 p dep N y)) /
    Module.finrank (ResGeo.PFC p) (DualCarrier p dep (ResGeo.PFC p) N)
end Mirror
section Machine
variable {F : Type} [Field F] [NumberField F] (T : FinRules)
/-- 汇集zero、adm等数据。 -/
structure AdmLogSmallMachineData (Q : ℕ) (J : ℝ) (q : ℕ) (M : 𝓞 F) (y : T.V → T.ι → 𝓞 F) (e : T.V → T.ι → ℕ) :
    Prop where
  zero : y T.o = 0
  adm : ∀ v l, e v l * Real.log q ≤ (T.τ l - 1 / T.k) * J ∧
      Q * (localHeight (y v l) - e v l * Real.log q) ≤ J
  small : ∀ v ∈ T.small, e v = 0
  wt : ∀ r ∈ T.rules, ∀ l, r.ω l = T.τ l ∨ r.ω l = 0 ∧ y r.z l = 0
  mvPIffVal : ∀ r ∈ T.rules, ∀ f ∈ r.pl, y r.z f.ϖ ∣ M ∧ 2 * normFinrank (y r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) * J
variable (F) in
/-- 要求所需的q存在。 -/
def NormFinrankPrimeCond_3 (Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : 𝓞 F, M ≠ 0 → normFinrank M ≤ T.k * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, AdmLogSmallMachineData T Q J q M y e → ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* WittField p) (N : ℝ),
      p ≠ q ∧ IsUnit (σ M) ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
      ∀ y' : T.V → T.ι → WittField p,
        (∀ v l, (q : WittField p) ^ e v l * y' v l =
            (WittVector.frobenius)^[T.n - T.dep l] (σ (y v l))) →
        E.RulesSumCond T (evalSubmSubfield p T.dep N y') (fun v l => normFinrank (y v l) / J) (1 / T.k)
end Machine
/-- 要求r.pl.length至多为一。 -/
def RulesCond (T : FinRules) : Prop := ∀ r ∈ T.rules, r.pl.length ≤ 1
/-- 要求T.k。 -/
def NumberFieldRulesCondCond (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : FinRules) (J : ℝ), T.ArBd → RulesCond T →
      (∀ l, T.τ l ≤ 1) →
    sizeMvPoly (B T.k) F ≤ J → NormFinrankPrimeCond_3 F T (B T.k) J
end Arithmetic.AllDegreesForm
namespace Arithmetic.AllDegreesForm
/-- 用幂运算定义arithAllDegreesForm_9。 -/
def arithAllDegreesForm_9 (B : ℕ → ℕ) (k : ℕ) : ℕ := 100 * k ^ 2 * (B (8 * k ^ 2) + 1)
end Arithmetic.AllDegreesForm
end
end

/- P.M09725 -/
/- 研究数域上的高度与对数根基之间的关系。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.PPM.WCP MvPolynomial NumberField modularCard Module
open APF.PPM.RadicalEqProdPrimeFactorsRadical (ex)
/-- 取该量为Fin 10 ⊕ Fin (r ^ 2 + 1)。 -/
abbrev ArithAllDegreesFormCarrier (r : ℕ) : Type := Fin 10 ⊕ Fin (r ^ 2 + 1)
/-- 以乘积定义mvPolyAux_33。 -/
def mvPolyAux_33 {R : Type} [CommRing R] (r K : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R) :
    Fin 5 → MvPolynomial (ArithAllDegreesFormCarrier r) R :=
  ![C (s₀ ^ r) * rename ![.inl 0, .inl 1] G - X (.inl 2) ^ r * X (.inl 3),
    C n₀ * rename ![.inl 0, .inl 1] G - (∏ j, X (.inr j) ^ ex r j) * X (.inl 6),
    X (.inl 4) * X (.inl 2) + X (.inl 5) * X (.inl 7) - C s₀,
    X (.inl 7) - X (.inl 0) ^ K * ∏ j, X (.inr j) ^ (ex r j - 1),
    X (.inl 8) * X (.inl 0) + X (.inl 9) * X (.inl 1) - C M]
/-- 由aeval构造mvPolyAux_46。 -/
def mvPolyAux_46 {R : Type} [CommRing R] (j : ℕ) (G : MvPolynomial (Fin 2) R) :
    MvPolynomial (Fin 2) R :=
  aeval ![X 0 - C (j : R) * X 1, X 1] G
/-- 汇集rel、lead等数据。 -/
structure NumberFieldMvPolyRelInlData {F : Type} [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
    (h N A o : ℝ)
    (z : ArithAllDegreesFormCarrier r → 𝓞 F) (s₀ n₀ M : 𝓞 F) : Prop where
  rel : ∀ i, eval z (mvPolyAux_33 r K G s₀ n₀ M i) = 0
  lead : eval ![0, 1] G ≠ 0
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ z (.inl 0) ≠ 0 ∧ z (.inl 7) ≠ 0
  castNonnegDivNonneg : r * localHeight s₀ ≤ o ∧ localHeight n₀ ≤ o ∧ localHeight M ≤ o ∧ ∀ i, localHeight (G.coeff i) ≤ o
  range : 0 ≤ A ∧ A ≤ q * h + o
  point : localHeight (z (.inl 0)) ≤ h + o ∧ localHeight (z (.inl 1)) ≤ h + o ∧ h - o ≤ normFinrank (z (.inl 0))
  unit : r * localHeight (z (.inl 2)) ≤ q * h - A + o ∧ localHeight (z (.inl 3)) ≤ A + o
  mvP4 : K * (h - o) + ((1 - 2 / r) * A - N - o) ≤ normFinrank (z (.inl 7))
  all : ∀ l, localHeight (z l) ≤ (K + q + 1) * (h + o)
/-- 取对数定义logFinrank_7。 -/
def logFinrank_7 (q r : ℕ) (F : Type) [Field F] [NumberField F] (H : ℝ) : ℝ :=
  100 * ((q : ℝ) + r) ^ 5 * (H + (1 + Real.log (finrank ℚ F) + logRootDiscriminant F))
/-- 要求所需的j存在。 -/
def NumberFieldMvPolyCond_14 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ)
      (a b : 𝓞 F), 2 ≤ r →
    G.IsHomogeneous q → 0 ≤ H → (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) → b ≠ 0 →
        eval ![a, b] G ≠ 0 →
    logFinrank_7 q r F H ≤ AbcStatement.ht ((a : F) / b) →
    ∃ (j : ℕ) (A : ℝ) (z : ArithAllDegreesFormCarrier r → 𝓞 F) (s₀ n₀ M : 𝓞 F),
      NumberFieldMvPolyRelInlData q r K (mvPolyAux_46 j G) (AbcStatement.ht ((a : F) / b)) (truncatedRadical q G a b) A
          (logFinrank_7 q r F H) z s₀ n₀ M
end Arithmetic.AllDegreesForm
end
end

/- P.M37643 -/
/- 研究数域上的高度与对数根基之间的关系。 -/
section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
/-- 要求r.S.ForAllA等条件同时成立。 -/
def ArithRulesCond : Prop := ∀ (T : Arithmetic.FinRules), T.ArBd → ∀ k' : ℕ, T.k ≤ k' → ∀ r ∈ T.rules,
  r.S.ForAllA (Arithmetic.IhCases.SrLam k') ∧ (r.K T.o).ForAllA (Arithmetic.IhCases.SrLam k') ∧ saMvP2 (r.K T.o) ≤ T.k ∧
  0 ≤ r.γ ∧ r.γ ≤ T.k ∧ r.pl.length ≤ T.k ∧
  ∀ f ∈ r.pl, 0 ≤ f.g ∧ f.g ≤ T.k ∧ f.P.ForAllA (Arithmetic.IhCases.SrLam k') ∧ saMvP2 f.P ≤ T.k ∧
    (sm6.atom (Arithmetic.IhCases.t r.z {f.ϖ} r.θ) : sm6 (Arithmetic.IhCases T.ι T.V)).ForAllA (Arithmetic.IhCases.SrLam k')
/-- 要求乘积的上界。 -/
def SumCond_2 : Prop := ∀ {α : Type} (pl : List α) (c a b a' b' : α → ℝ) (γ R D l₀ η e : ℝ),
  0 < l₀ → 0 ≤ η → (∀ f ∈ pl, 0 ≤ c f) → |R - l₀ * D| ≤ η * l₀ →
  (∀ f ∈ pl, |a f - l₀ * a' f| ≤ η * l₀ ∧ |b f - l₀ * b' f| ≤ η * l₀) →
  ((pl.map c).sum - γ) * R ≤ (pl.map fun f => c f * (a f + b f)).sum + e →
  ((pl.map c).sum - γ) * D ≤ (pl.map fun f => c f * (a' f + b' f)).sum +
    ((|(pl.map c).sum - γ| + 2 * (pl.map c).sum) * η + e / l₀)
/-- 要求乘积非负。 -/
def SumCond : Prop := ∀ {α : Type} (pl : List α) (c : α → ℝ) (k : ℕ) (b : ℝ),
  pl.length ≤ k → 0 ≤ b → (∀ f ∈ pl, 0 ≤ c f ∧ c f ≤ b) → 0 ≤ (pl.map c).sum ∧ (pl.map c).sum ≤ k * b
/-- 要求幂的上界。 -/
def ArithCond_181 : Prop := ∀ (k F m : ℕ) (C γ l₀ : ℝ), 1 ≤ k → m = 2 * k * F → 1 ≤ F * l₀ → 0 ≤ C → C ≤ k * (3 * k) →
  0 ≤ γ → γ ≤ k → (|C - γ| + 2 * C) * (1 / ((20 * k ^ 4 : ℕ) : ℝ)) + 1 / (m : ℝ) / l₀ ≤ 1 / (k : ℝ)
/-- 要求和式的上界。 -/
def ArithCond_141 : Prop := ∀ (k F m : ℕ) (A spanList : ℝ), 1 ≤ k → m = 2 * k * F → A ≤ F → spanList ≤ 1 → 1 ≤ F * spanList →
  k + 1 ≤ 20 * k ^ 4 ∧ k ≤ m ∧ A ≤ m ∧ 1 ≤ (m : ℝ) * spanList
/-- 要求幂的上界。 -/
def ArithCond_182 : Prop := ∀ (k F m p : ℕ) (spanList σ : ℝ), 1 ≤ k → m = 2 * k * F → 1 ≤ F * spanList → spanList ≤ 1 → (m : ℝ) ≤ σ →
  σ ^ 3 ≤ p → (k : ℝ) ≤ spanList * σ ∧ (spanList * σ) ^ 3 ≤ p ∧ k < p ∧ (F : ℝ) ≤ σ
end Arithmetic.E.AtomRulesTh
end

/- P.M71588 -/
/- 估计曲线消元中出现的系数和范数。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.IsPoslyHomog
open APF MvPolynomial
/-- 由Unit构造ArithCarrier。 -/
abbrev ArithCarrier (ι φ : Type) (s : ℕ) : Type := ι ⊕ (Unit ⊕ (Fin s × φ) × Fin 4)
/-- 取ArithCarrier_3为κ ⊕ (Fin s × φ) × Fin 2。 -/
abbrev ArithCarrier_3 (κ φ : Type) (s : ℕ) : Type := κ ⊕ (Fin s × φ) × Fin 2
section
variable {ι κ φ : Type} {s : ℕ}
/-- 取evalIff5为Sum.inr (Sum.inl ())。 -/
def evalIff5 : ArithCarrier ι φ s := Sum.inr (Sum.inl ())
/-- 取inrAux为Sum.inr (Sum.inr ((j, f), a))。 -/
def inrAux (j : Fin s) (f : φ) (a : Fin 4) : ArithCarrier ι φ s := Sum.inr (Sum.inr ((j, f), a))
/-- 取mvPolySupport为4 * (n + 1) * k ^ 2。 -/
def mvPolySupport (n k : ℕ) : ℕ := 4 * (n + 1) * k ^ 2
/-- 用幂运算定义mvPolySupport_3。 -/
def mvPolySupport_3 (k : ℕ) : ℝ := 1 / (40 * (k : ℝ) ^ 6)
/-- 取trEqMul为1000 * k ^ 8。 -/
def trEqMul (k : ℕ) : ℕ := 1000 * k ^ 8
/-- 取mvPolySupport_2为4 * k。 -/
def mvPolySupport_2 (k : ℕ) : ℕ := 4 * k
/-- 由mvPolySupport构造zilberHeights。 -/
def zilberHeights (n k : ℕ) (τ : ι → ℝ) (l : ι) : ℕ := ⌈(mvPolySupport n k : ℝ) * τ l⌉₊
/-- 逐点定义supportSup。 -/
def supportSup (w : ι → ℕ) (U : MvPolynomial ι ℤ) : ℕ := U.support.sup fun a => Finsupp.weight w a
/-- 以求和定义hom。 -/
def hom (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) : MvPolynomial (ArithCarrier ι φ s) ℤ :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a + Finsupp.single (evalIff5 : ArithCarrier ι φ s)
      (E - Finsupp.weight w a))
    (U.coeff a)
/-- 由比值定义subgroupAux_14。 -/
def subgroupAux_14 (n k : ℕ) : ℝ := (1 / (mvPolySupport n k : ℝ) + mvPolySupport_3 k) / mvPolySupport_2 k
/-- 定义inlSubgroup的取值规则。 -/
def inlSubgroup (n k : ℕ) (τ : ι → ℝ) (u : ℕ → φ → MvPolynomial ι ℤ) : ArithCarrier ι φ s → ℝ
  | Sum.inl l => zilberHeights n k τ l * subgroupAux_14 n k
  | Sum.inr (Sum.inl _) => subgroupAux_14 n k
  | Sum.inr (Sum.inr ((j, f), a)) => (![1 / (4 * (mvPolySupport_2 k : ℝ)), supportSup (zilberHeights n k τ) (u j f) * subgroupAux_14 n k,
      (1 / 4 + mvPolySupport_3 k) / mvPolySupport_2 k, (1 / (mvPolySupport n k : ℝ) + 2 * mvPolySupport_3 k) / mvPolySupport_2 k] : Fin 4 → ℝ) a
/-- 由比值定义inrAevalIff_2。 -/
def inrAevalIff_2 (k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℝ := (γ j + 1 / (2 * (k : ℝ))) / mvPolySupport_2 k
/-- 按条件分段定义inrAevalIff。 -/
def inrAevalIff (s : ℕ) (j : ℕ) (f : φ) : ArithCarrier ι φ s := if h : j < s then inrAux ⟨j, h⟩ f 0 else evalIff5
/-- 取对数定义logMvPoly。 -/
def logMvPoly (n k q : ℕ) (J : ℝ) : ℕ := ⌈J / ((mvPolySupport n k : ℝ) * Real.log q)⌉₊
/-- 定义mvPolyAux_53的取值规则。 -/
def mvPolyAux_53 (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    ArithCarrier_3 κ φ s → MvPolynomial (ArithCarrier ι φ s) ℤ
  | Sum.inl i => hom (zilberHeights n k τ) (supportSup (zilberHeights n k τ) (ρ i)) (ρ i)
  | Sum.inr ((j, f), a) => (![hom (zilberHeights n k τ) (supportSup (zilberHeights n k τ) (u j f)) (u j f) - X (inrAux j f 0) * X
                             (inrAux j f 1),
      X (inrAux j f 2) * X evalIff5 + X (inrAux j f 3) * X (inrAux j f 0) - 1] : Fin 2 → MvPolynomial (ArithCarrier ι φ s) ℤ) a
end
end Arithmetic.E.IsPoslyHomog
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.IsPoslyHomog
open APF MvPolynomial
/-- 要求基数的上界。 -/
def CardCond_43 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  Fintype.card (ArithCarrier ι φ s) ≤ trEqMul k ∧ Fintype.card (ArithCarrier_3 κ φ s) ≤ trEqMul k ∧ Fintype.card φ ≤ trEqMul k ∧ n ≤
      trEqMul k ∧ s ≤ trEqMul k ∧
    k < trEqMul k ∧ 1 ≤ k
end Arithmetic.E.IsPoslyHomog
end
end
namespace Arithmetic.E.IsPoslyHomog
/-- 由多项式不等式推出CardCond_43。 -/
theorem cardCond : CardCond_43 := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk
  have hk : 1 ≤ k := by omega
  have pointsAux_14 : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h12 : k ≤ k ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left k hk
  have hCardEqMulLeMulLeft : s * Fintype.card φ ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul hsk hφ
  simp only [trEqMul, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hk⟩ <;> nlinarith
end Arithmetic.E.IsPoslyHomog
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.IsPoslyHomog
open APF MvPolynomial
namespace CardMvPolyCond_3
/-- 化简后证明mvPolySupport恒等式。 -/
theorem powEq_111 (n k : ℕ) : (mvPolySupport n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [mvPolySupport]
/-- 由多项式不等式推出zilberHeights的上界。 -/
theorem powLeRightLeTransLe {ι : Type} (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) : zilberHeights n k τ l ≤
    (n + 1) * k ^ 2 := by
  unfold zilberHeights
  rw [Nat.ceil_le, powEq_111]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith
end CardMvPolyCond_3
end Arithmetic.E.IsPoslyHomog
end
end
end

/- P.M49103 -/
/- 估计曲线消元中出现的系数和范数。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 finrankAux)
section valEqZero23
/-- 用幂运算定义eCCore。 -/
def eCCore (k : ℕ) : ℝ := 1 / (12 * (k : ℝ) ^ 2)
/-- 取mvPolyGt为(k : ℝ) ^ 2 + k。 -/
def mvPolyGt (k : ℕ) : ℝ := (k : ℝ) ^ 2 + k
/-- 按条件分段定义mvPolyBound。 -/
def mvPolyBound (k s j : ℕ) : ℝ := if j = 0 then 0 else 1 / (4 * mvPolyGt k) * (eCCore k / (k : ℝ) ^ 2) ^ (s - j)
/-- 用幂运算定义intermediateFieldAux_2。 -/
def intermediateFieldAux_2 (k s : ℕ) : ℝ := mvPolyBound k s 1 * eCCore k / (20 * (k : ℝ) ^ 2)
/-- 定义intermediateFieldIoc的取值规则。 -/
def intermediateFieldIoc (k s j : ℕ) : ℝ := (1 + 2 * ((s - j : ℕ) : ℝ)) * intermediateFieldAux_2 k s
/-- 以求和定义intermediateFieldIoc_2。 -/
def intermediateFieldIoc_2 (k s j : ℕ) : ℝ := intermediateFieldAux_2 k s + mvPolyGt k * ∑ i ∈ Finset.Ioc j s, mvPolyBound k s i
/-- 取max6为⌊mvPolyBound k s j * N⌋₊。 -/
def max6 (k s j : ℕ) (N : ℝ) : ℕ := ⌊mvPolyBound k s j * N⌋₊
/-- 由mvPolyBound构造maxAux_7。 -/
def maxAux_7 (k s j G : ℕ) : ℝ := G * (mvPolyBound k s j - 2 * mvPolyBound k s (j - 1) - 4 * intermediateFieldAux_2 k s) - 4 * intermediateFieldAux_2 k s
/-- 取maxIntermediateField为max 0 (maxAux_7 k s j G)。 -/
def maxIntermediateField (k s j G : ℕ) : ℝ := max 0 (maxAux_7 k s j G)
/-- 由mvPolyBound构造该量。 -/
def intermediateFieldAux_14 (k s j : ℕ) (γ' : ℝ) : ℝ := mvPolyBound k s j * γ' + intermediateFieldIoc k s j + intermediateFieldAux_2 k s
/-- 由比值定义intermediateFieldAux_7。 -/
def intermediateFieldAux_7 (k s : ℕ) : ℕ := ⌈(k : ℝ) / intermediateFieldAux_2 k s⌉₊
/-- 由arTuple2构造gBCore。 -/
def gBCore (d n k s : ℕ) : ℕ := arTuple2 d n (intermediateFieldAux_7 k s)
/-- 用幂运算定义arithConstantTuple。 -/
def arithConstantTuple (k s j : ℕ) : ℝ := ((k : ℝ) ^ 2 / (3 * eCCore k) + 2) ^ (j + 1) / (mvPolyBound k s 1 * eCCore k)
end valEqZero23
/-- 取trEnd为gBCore (Fintype.card ι) n k s。 -/
def trEnd (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := gBCore (Fintype.card ι) n k s
/-- 由Fin构造sgA。 -/
abbrev sgA (ι κ φ : Type) (s : ℕ) : Type := ι ⊕ κ ⊕ (Fin s × φ) ⊕ (Fin s × ι) ⊕ Unit
/-- 给出DecidableEq的实例。 -/
noncomputable instance (priority := high) decAux_2 (ι κ φ : Type) (s : ℕ) : DecidableEq (sgA ι κ φ s) :=
    Classical.decEq _
/-- 由Unit构造elim6。 -/
abbrev elim6 (ι : Type) (s B : ℕ) : Type := Unit ⊕ Fin s ⊕ (Fin s × (ι → Fin (B + 1)))
section subgroupElim_2
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
/-- 定义subgroupAux_11的取值规则。 -/
def subgroupAux_11 : sgA ι κ φ s → ℕ
  | .inr (.inr (.inl _)) => 1
  | _ => n
variable {ι κ φ s k}
variable (κ)
open Classical in
/-- 逐点定义subgroupAux_10。 -/
def subgroupAux_10 (i : Fin s) : Finset (sgA ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inr (.inr (.inl (j, _)))) => j ≤ i
    | _ => True
open Classical in
/-- 逐点定义subgroupAux_29。 -/
def subgroupAux_29 : Finset (sgA ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inl _) => True
    | .inr (.inr (.inr (.inr _))) => True
    | _ => False
variable {κ}
variable (κ)
/-- 由atom构造submSubgroup_2。 -/
def submSubgroup_2 (i : Fin s) : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k))) :=
  .atom (.t (.inr (.inl i)) (subgroupAux_10 κ i) (intermediateFieldAux_2 k s))
/-- 由atom构造natAddZeta。 -/
def natAddZeta : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k))) := .atom (.t (.inl ()) (subgroupAux_29 κ) (intermediateFieldAux_2 k s))
variable (ι φ s k)
end subgroupElim_2
section valBd9
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
open Classical in
/-- 定义该量的取值规则。 -/
def eisensteinSeriesUpperHalfPlane (n : ℕ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => z m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => eval z (u j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then z m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => (g m : ℤ)
    | .inr (.inl c) => eval (fun m => (g m : ℤ)) (ρ c)
    | .inr (.inr (.inl (j, f))) => eval (fun m => (g m : ℤ)) (u j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then (g m : ℤ) else 0
    | .inr (.inr (.inr (.inr _))) => 0
/-- 取elimInrSubgroup为⟨(.inl v.1.1, v.1.2), v.2⟩。 -/
def elimInrSubgroup (n : ℕ) (v : inrE (fun _ : ι => n)) : inrE (subgroupAux_11 ι κ φ n s) := ⟨(.inl v.1.1, v.1.2), v.2⟩
/-- 由rename构造supId。 -/
def supId (p : ℕ) [Fact p.Prime] (n : ℕ) :
    psIdl (ResGeo.PFC p) (fun _ : ι => n) →ₐ[ResGeo.PFC p] psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s) :=
  rename (elimInrSubgroup (κ := κ) (φ := φ) (s := s) n)
end valBd9
end Arithmetic.ConstTuple
end
end

/- P.M54017 -/
/- 估计曲线消元中出现的系数和范数。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.ContainsSpecialLinearNumberField
section Pow
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] {S S' W Z : Submodule K A}
/-- 用归纳法证明并的上界。 -/
theorem powBoundAux_246 (h : S ≤ W) (h' : S' ≤ W) (a b : ℕ) : (S ⊔ S') ^ (a + b) ≤
    S ^ a * W ^ b ⊔ S' ^ b * W ^ a := by
  have hW : S ⊔ S' ≤ W := sup_le h h'
  induction a generalizing b with
  | zero =>
    rw [zero_add, pow_zero, one_mul]
    exact le_sup_of_le_left (pow_le_pow_left' hW b)
  | succ a iha =>
    induction b with
    | zero =>
      rw [add_zero, pow_zero S', one_mul]
      exact le_sup_of_le_right (pow_le_pow_left' hW _)
    | succ b ihb =>
      rw [← add_assoc, pow_succ', Submodule.sup_mul]
      refine sup_le ?_ ?_
      · rw [show a + 1 + b = a + (b + 1) by omega]
        refine (mul_le_mul' le_rfl (iha (b + 1))).trans ?_
        rw [Submodule.mul_sup]
        refine sup_le_sup (le_of_eq (by ring)) ((mul_le_mul' h le_rfl).trans (le_of_eq (by ring)))
      · refine (mul_le_mul' le_rfl ihb).trans ?_
        rw [Submodule.mul_sup]
        refine sup_le_sup ((mul_le_mul' h' le_rfl).trans (le_of_eq (by ring))) (le_of_eq (by ring))
/-- 用归纳法证明属于给定集合。 -/
theorem prodMemPow {m : ℕ} {P : Fin m → A} (h : ∀ a, P a ∈ S) : ∏ a, P a ∈ S ^ m := by
  induction m with
  | zero => simp [Submodule.one_le.1 le_rfl]
  | succ m ih =>
    rw [Fin.prod_univ_succ, pow_succ']
    exact Submodule.mul_mem_mul (h 0) (ih fun a => h _)
/-- 用归纳法证明幂的上界。 -/
theorem powLeZ {m : ℕ} (h : ∀ P : Fin m → A, (∀ a, P a ∈ S) → ∏ a, P a ∈ Z) :
    S ^ m ≤ Z := by
  induction m generalizing Z with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using h (fun _ => 0) fun a => a.elim0
  | succ m ih =>
    rw [pow_succ', Submodule.mul_le]
    intro x hx y hy
    refine ih (Z := Z.comap (LinearMap.mulLeft K x)) (fun P hP => ?_) hy
    have := h (Fin.cons x P) (Fin.cases hx hP)
    rwa [Fin.prod_univ_succ] at this
end Pow
section Num
variable {k s : ℕ} (hk : 1 ≤ k)
include hk
/-- 由Nat.cast_pos.2推出mvPolyGt为正。 -/
theorem valuePos_40 : 0 < mvPolyGt k := by
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk
  unfold mvPolyGt; positivity
/-- 由多项式不等式推出幂为正。 -/
theorem mat3 : 0 < eCCore k / (k : ℝ) ^ 2 ∧ eCCore k / (k : ℝ) ^ 2 ≤ 1 / 12 := by
  have h : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ h
  unfold eCCore
  refine ⟨by positivity, ?_⟩
  rw [div_div]
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
/-- 改写后证明和式为正。 -/
theorem valuePos_24 (j : ℕ) : 0 < mvPolyBound k s (j + 1) := by
  have := valuePos_40 hk
  have := (mat3 hk).1
  rw [mvPolyBound, if_neg (Nat.succ_ne_zero j)]
  positivity
/-- 由线性关系推出乘积的上界。 -/
theorem mulLeAdd_8 {j : ℕ} (hj : j < s) : 12 * mvPolyBound k s j ≤ mvPolyBound k s (j + 1) := by
  cases j with
  | zero => rw [mvPolyBound, if_pos rfl, mul_zero]; exact (valuePos_24 hk 0).le
  | succ j =>
    have e : mvPolyBound k s (j + 1) = mvPolyBound k s (j + 1 + 1) * (eCCore k / (k : ℝ) ^ 2) := by
      rw [mvPolyBound, mvPolyBound, if_neg (Nat.succ_ne_zero _), if_neg (Nat.succ_ne_zero _),
        show s - (j + 1) = s - (j + 1 + 1) + 1 by omega, pow_succ, mul_assoc]
    have := mul_le_mul_of_nonneg_left (mat3 hk).2 (valuePos_24 (s := s) hk (j + 1)).le
    linarith
/-- 用归纳法证明属于Finset.range。 -/
theorem rangeLeMul {j : ℕ} (hj : j ≤ s) : ∑ i ∈ Finset.range j, mvPolyBound k s (i + 1) ≤ 2 * mvPolyBound k s j := by
  induction j with
  | zero => simp [mvPolyBound]
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := mulLeAdd_8 hk (show j < s by omega)
    have h3 := valuePos_24 (s := s) hk j
    rw [Finset.sum_range_succ]
    linarith
/-- 清分母后证明乘积的上界。 -/
theorem mulBoundAux_25 (j : ℕ) : mvPolyGt k * mvPolyBound k s j ≤ 1 / 4 := by
  have hq := valuePos_40 hk
  rw [mvPolyBound]
  split_ifs
  · norm_num
  · have h1 : (eCCore k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 :=
        pow_le_one₀ (mat3 hk).1.le (by linarith [(mat3 hk).2])
    have e : mvPolyGt k * (1 / (4 * mvPolyGt k) * (eCCore k / (k : ℝ) ^ 2) ^ (s - j)) =
        1 / 4 * (eCCore k / (k : ℝ) ^ 2) ^ (s - j) := by
      field_simp
    rw [e]
    linarith
/-- 整理多项式得幂恒等式。 -/
theorem inrEq_2 : intermediateFieldAux_2 k s = mvPolyBound k s 1 * (eCCore k / (k : ℝ) ^ 2) / 20 := by
  rw [intermediateFieldAux_2]; ring
/-- 改写后证明该量为正。 -/
theorem intermediateFieldPos : 0 < intermediateFieldAux_2 k s := by
  have := valuePos_24 (s := s) hk 0
  have := (mat3 hk).1
  rw [inrEq_2 hk]; positivity
/-- 用归纳法证明乘积的上界。 -/
theorem lamBound_18 {j : ℕ} (hj : j < s) : 240 * intermediateFieldAux_2 k s ≤ mvPolyBound k s (j + 1) := by
  induction j with
  | zero =>
    have := mul_le_mul_of_nonneg_left (mat3 hk).2 (valuePos_24 (s := s) hk 0).le
    rw [inrEq_2 hk]
    linarith
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := mulLeAdd_8 hk hj
    have h3 := valuePos_24 (s := s) hk j
    linarith
omit hk in
/-- 用外延性验证乘积恒等式。 -/
theorem addEq_93 {j : ℕ} (hj : j < s) : intermediateFieldIoc_2 k s j = intermediateFieldIoc_2 k s (j + 1) + mvPolyGt k * mvPolyBound k s (j + 1) := by
  have e : Finset.Ioc j s = insert (j + 1) (Finset.Ioc (j + 1) s) := by
    ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [intermediateFieldIoc_2, intermediateFieldIoc_2, e, Finset.sum_insert (by simp)]
  ring
/-- 用归纳法证明大小关系。 -/
theorem leInductionBaseLe {i j : ℕ} (h : i ≤ j) (hj : j ≤ s) : intermediateFieldIoc_2 k s j ≤ intermediateFieldIoc_2 k s i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have := addEq_93 (k := k) (show j < s by omega)
    have := mul_pos (valuePos_40 hk) (valuePos_24 (s := s) hk j)
    linarith [ih (by omega)]
/-- 由多项式不等式推出商的上界。 -/
theorem sqrtBound_5 (hs : 0 < s) {j : ℕ} (hj : j ≤ s) : intermediateFieldIoc_2 k s j ≤ 2 / 3 := by
  refine (leInductionBaseLe hk (Nat.zero_le j) hj).trans ?_
  have e : ∑ i ∈ Finset.Ioc 0 s, mvPolyBound k s i = ∑ i ∈ Finset.range s, mvPolyBound k s (i + 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (mvPolyBound k s) 0 s 1]
    rfl
  have h1 := mul_le_mul_of_nonneg_left (rangeLeMul hk (le_refl s)) (valuePos_40 hk).le
  have h2 := mulBoundAux_25 (s := s) hk s
  have h3 := lamBound_18 hk hs
  have h4 := mulBoundAux_25 (s := s) hk (0 + 1)
  have h5 : 1 ≤ mvPolyGt k := by
    have h : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
    unfold mvPolyGt; nlinarith
  have h6Aux := le_mul_of_one_le_left (valuePos_24 (s := s) hk 0).le h5
  rw [intermediateFieldIoc_2, e]
  linarith
/-- 由线性关系推出乘积的上界。 -/
theorem intermediateFieldBound_4 {i j : ℕ} (h : i < j) (hj : j ≤ s) : intermediateFieldIoc k s j + 2 * intermediateFieldAux_2 k s ≤ intermediateFieldIoc k s i := by
  have h1 : ((s - j : ℕ) : ℝ) + 1 ≤ (s - i : ℕ) := by
    exact_mod_cast (show s - j + 1 ≤ s - i by omega)
  have := mul_le_mul_of_nonneg_right h1 (intermediateFieldPos (s := s) hk).le
  unfold intermediateFieldIoc
  linarith
end Num
end Arithmetic.ConstTuple.ContainsSpecialLinearNumberField
end
end

/- P.M09190 -/
/- 估计数域上用消失条件构造的格表达式。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF APF.PPM.WCP MvPolynomial NumberField modularCard
/-- 取该量为ι ⊕ Fin s ⊕ Fin s。 -/
abbrev ArithAllDegreesFormCarrier_2 (ι : Type) (s : ℕ) : Type := ι ⊕ Fin s ⊕ Fin s
/-- 取该量为κ ⊕ Fin s。 -/
abbrev ArithAllDegreesFormCarrier_3 (κ : Type) (s : ℕ) : Type := κ ⊕ Fin s
variable {R : Type} [CommRing R] {ι κ : Type} {s : ℕ}
/-- 取elimAux_25为Sum.elim z (Sum.elim U V)。 -/
def elimAux_25 (z : ι → R) (U V : Fin s → R) : ArithAllDegreesFormCarrier_2 ι s → R := Sum.elim z (Sum.elim U V)
/-- 逐点定义mvPolyAux_129。 -/
def mvPolyAux_129 (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) (m : Fin s → R) : ArithAllDegreesFormCarrier_3 κ s →
    MvPolynomial (ArithAllDegreesFormCarrier_2 ι s) R :=
  Sum.elim (fun i => rename Sum.inl (ρ i))
    fun j => C (m j) * X (Sum.inl (u j)) - X (Sum.inr (Sum.inl j)) * X (Sum.inr (Sum.inr j))
/-- 按条件分段定义inrInl_11。 -/
def inrInl_11 (u : ℕ → ι) (s : ℕ) : ℕ → ArithAllDegreesFormCarrier_2 ι s := fun j =>
  if h : j < s then Sum.inr (Sum.inl ⟨j, h⟩) else Sum.inl (u j)
/-- 逐点定义elimAux_28。 -/
def elimAux_28 (τ : ι → ℝ) : ArithAllDegreesFormCarrier_2 ι s → ℝ := Sum.elim (fun l => τ l / 2) fun _ => 1 / 4
/-- 取arithAllDegreesForm_12为8 * k ^ 2。 -/
def arithAllDegreesForm_12 (k : ℕ) : ℕ := 8 * k ^ 2
/-- 用指数函数定义finrankExp_3。 -/
def finrankExp_3 (F : Type) [Field F] [NumberField F] : ℝ :=
  2 * (Module.finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F)
/-- 要求维数的上界。 -/
def InfinitePlaceFinrankExpCond {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ) : Prop :=
  ∀ w : InfinitePlace F, finrankExp_3 F * c ≤ w (x : F) ∧ w (x : F) ≤ 3 * finrankExp_3 F * c
/-- 逐点定义renameElimInr。 -/
def renameElimInr (K : Type) [CommRing K] (n : ℕ) {ι ι' : Type} (f : ι → ι') :
    psIdl K (fun _ : ι => n) →ₐ[K] psIdl K (fun _ : ι' => n) :=
  rename fun v : inrE (fun _ : ι => n) => (⟨(f v.1.1, v.1.2), v.2⟩ : inrE (fun _ : ι' => n))
end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
end
end
section
open scoped NNReal BigOperators nonZeroDivisors
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF MvPolynomial NumberField modularCard
/-- 要求所需的u存在。 -/
def NumberFieldFractionalIdealCond_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F)
      (N : InfinitePlace F → ℝ), I ≠ 0 →
    (∀ w, 0 < N w) → ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult →
    ∃ u ∈ I, ∀ w : InfinitePlace F, finrankExp_3 F * N w ≤ w u ∧ w u ≤ 3 * finrankExp_3 F * N w
/-- 要求所需的v存在。 -/
def NumberFieldExpCond_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (u : 𝓞 F), u ≠ 0 →
    ∃ v : 𝓞 F, v ≠ 0 ∧ InfinitePlaceFinrankExpCond (u * v) (Real.exp (normFinrank u))
/-- 要求house等条件同时成立。 -/
def NumberFieldHouseCond_6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ), 1 ≤ finrankExp_3 F * c →
      InfinitePlaceFinrankExpCond x c →
    (∀ φ : F →+* ℂ, house (x : F) ≤ 3 * ‖φ x‖) ∧ house (x : F) ≤ 3 * finrankExp_3 F * c ∧
    Real.log (finrankExp_3 F * c) ≤ normFinrank x ∧ normFinrank x ≤ Real.log (3 * finrankExp_3 F * c)
/-- 要求所需的U存在。 -/
def NumberFieldHouseCond_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (u : 𝓞 F), u ≠ 0 → ∃ U V M : 𝓞 F,
    M * u = U * V ∧ M ≠ 0 ∧ (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ normFinrank u ≤ normFinrank U ∧
    localHeight U ≤ localHeight u + Real.log (9 * finrankExp_3 F) ∧ localHeight V ≤ localHeight u + Real.log (9 * finrankExp_3 F) ∧
    localHeight M ≤ Real.log (9 * finrankExp_3 F ^ 2) ∧ normFinrank M ≤ Real.log (9 * finrankExp_3 F ^ 2)
end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF APF.PPM.WCP MvPolynomial
/-- 要求null的上界。 -/
def PrimeCond_18 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν ν' κ κ' φ : Type) (n k k' s : ℕ)
    (ψ : psIdl K (fun _ : ν => n) →ₐ[K] psIdl K (fun _ : ν' => n)) (r : Pt p κ (psIdl K fun _ : ν => n))
    (r' : Pt p κ' (psIdl K fun _ : ν' => n)) (τ : ν → ℝ) (τ' : ν' → ℝ) (γ γ' : ℕ → ℝ)
    (U : ℕ → φ → psIdl K fun _ : ν => n) (U' : ℕ → φ → psIdl K fun _ : ν' => n),
    (smDep p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤ smDep p (fun _ : ν' => n) K 1 k' →
    (∀ j < s, (smDep p (fun _ : ν => n) K 1 k ⊓ smDep p (fun _ : ν => n) K τ (γ j)).map ψ.toLinearMap ≤
      smDep p (fun _ : ν' => n) K 1 k' ⊓ smDep p (fun _ : ν' => n) K τ' (γ' j)) →
    (sm15 p K n k r).map ψ.toLinearMap ≤ sm15 p K n k' r' →
    (∀ j < s, ∀ f, Submodule.span K {ψ (U j f)} * (smDep p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤
      (Submodule.span K {U' j f} ⊔ sm15 p K n k' r') * smDep p (fun _ : ν' => n) K 1 k') →
    (null p K n k r τ γ U s).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' s
/-- 要求smDep的上界。 -/
def PrimeSubmDepCond_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' : Type) (n : ℕ) (f : ι → ι') (ω : ι → ℝ)
      (ω' : ι' → ℝ)
    (c γ : ℝ), 0 ≤ c → (∀ l, ω' (f l) = c * ω l) →
    (smDep p (fun _ : ι => n) K ω γ).map (renameElimInr K n f).toLinearMap ≤
        smDep p (fun _ : ι' => n) K ω' (c * γ) ∧
    (smDep3 p (fun _ : ι => n) K ω γ).map (renameElimInr K n f).toLinearMap ≤
        smDep3 p (fun _ : ι' => n) K ω' (c * γ)
/-- 要求ev恒等式。 -/
def PrimeCond_12 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (S : Type) [CommRing S] [Algebra K S]
      (ι ι' : Type) (n : ℕ)
    (f : ι → ι') (z : Pt p ι' S) (G : psIdl K fun _ : ι => n),
    ev K (fun _ : ι' => n) z (renameElimInr K n f G) = ev K (fun _ : ι => n) (fun l => z (f l)) G
/-- 要求renameElimInr恒等式。 -/
def PrimeGrpOverCond : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' : Type) (n : ℕ) (f : ι → ι') (l : ι),
    renameElimInr K n f (grpOver p (fun _ : ι => n) K (X l)) = grpOver p (fun _ : ι' => n) K (X (f l))
/-- 要求eval₂恒等式。 -/
def PrimeMvPolyCond_11 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι ι' : Type) (n : ℕ) (f : ι → ι') (P : MvPolynomial ι (WittField p)),
    eval₂ (WittVector.map C) (aevalId p (fun _ : ι' => n) (ResGeo.PFC p)) (rename f P) =
      WittVector.map (renameElimInr (ResGeo.PFC p) n f).toRingHom
        (eval₂ (WittVector.map C) (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) P)
/-- 要求sm15的上界。 -/
def PrimeWittVectorCond_16 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' κ κ' : Type) (n k k' : ℕ) (f : ι → ι')
      (e : κ → κ')
    (r : Pt p κ (psIdl K fun _ : ι => n)) (r' : Pt p κ' (psIdl K fun _ : ι' => n)), k ≤ k' →
    (∀ i, r' (e i) = WittVector.map (renameElimInr K n f).toRingHom (r i)) →
    (sm15 p K n k r).map (renameElimInr K n f).toLinearMap ≤ sm15 p K n k' r'
/-- 要求幂的上界。 -/
def PrimeSubfieldCond_18 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ν κ : Type) (n k k' g : ℕ)
      (r : Pt p κ (psIdl (ResGeo.PFC p) fun _ : ν => n)) (i : κ)
    (m : WittField p) (a b c : ν), 0 < n → IsUnit m → g ≤ k → 3 * k ≤ k' →
    r i = eval₂ (WittVector.map C) (aevalId p (fun _ : ν => n) (ResGeo.PFC p))
        (C m * X a - X b * X c) →
    Submodule.span (ResGeo.PFC p) {grpOver p (fun _ : ν => n) (ResGeo.PFC p) (X a) ^ g} *
        smDep p (fun _ : ν => n) (ResGeo.PFC p) 1 k ≤
      (Submodule.span (ResGeo.PFC p) {grpOver p (fun _ : ν => n) (ResGeo.PFC p) (X b) ^ g} ⊔
        sm15 p (ResGeo.PFC p) n k' r) * smDep p (fun _ : ν => n) (ResGeo.PFC p) 1 k'
/-- 要求该结论。 -/
def PrimeMvPolyCond_20 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι κ : Type) (n s k k' : ℕ) (z : ι → WittField p)
      (ρ : κ → MvPolynomial ι (WittField p))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (U V m : Fin s → WittField p),
    0 < n → 3 * k ≤ k' → (∀ j, IsUnit (m j)) → (∀ j < s, g j ≤ k) →
    SubmSubfieldSubfieldCond p n s k' (elimAux_25 z U V) (mvPolyAux_129 ρ u m) (inrInl_11 u s) g (elimAux_28 τ)
        (fun j => γ j / 2) →
    SubmSubfieldSubfieldCond p n s k z ρ u g τ γ
end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF MvPolynomial NumberField modularCard
/-- 要求localHeight的上界。 -/
def NumberFieldLogCond_12 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι)
      (τ : ι → ℝ)
    (U V : Fin s → 𝓞 F), 0 < J → Real.log (9 * finrankExp_3 F) ≤ J / 4 →
    (∀ l, localHeight (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, localHeight (U j) ≤ localHeight (z (u j)) + Real.log (9 * finrankExp_3 F) ∧
      localHeight (V j) ≤ localHeight (z (u j)) + Real.log (9 * finrankExp_3 F)) →
    ∀ l, localHeight (elimAux_25 z U V l) ≤ elimAux_28 τ l * (2 * J) ∧ elimAux_28 τ l ≤ 1 / 4
/-- 要求TotalDegreeCoeffCond等条件同时成立。 -/
def NumberFieldMvPolyCond_57 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (s k Q Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (U V m : Fin s → 𝓞 F), 1 ≤ k → Q' ≤ Q → 0 < J →
    (∀ i, TotalDegreeCoeffCond k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j : Fin s, m j * z (u j) = U j * V j ∧ (Q' : ℝ) * localHeight (m j) ≤ 2 * J) →
    ∀ i, TotalDegreeCoeffCond (arithAllDegreesForm_12 k) Q' (2 * J) (mvPolyAux_129 ρ u m i) ∧ eval (elimAux_25 z U V) (mvPolyAux_129 ρ u m i) = 0
/-- 要求house等条件同时成立。 -/
def NumberFieldLogCond_11 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s k : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι)
      (g : ℕ → ℕ)
    (γ : ℕ → ℝ) (M : 𝓞 F) (U V m : Fin s → 𝓞 F), 1 ≤ k → s ≤ k → 0 < J →
    k * Real.log (9 * finrankExp_3 F ^ 2) ≤ J →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (normFinrank (z (u j)) / J)) →
    M ≠ 0 → normFinrank M ≤ k * J →
    (∀ j : Fin s, m j ≠ 0 ∧ (∀ φ : F →+* ℂ, house (U j : F) ≤ 3 * ‖φ (U j)‖) ∧
      normFinrank (z (u j)) ≤ normFinrank (U j) ∧ normFinrank (m j) ≤ Real.log (9 * finrankExp_3 F ^ 2)) →
    (∀ j < s, g j ≤ arithAllDegreesForm_12 k ∧
      (∀ φ : F →+* ℂ, house ((elimAux_25 z U V (inrInl_11 u s j) : 𝓞 F) : F) ≤
        3 * ‖φ ((elimAux_25 z U V (inrInl_11 u s j) : 𝓞 F) : F)‖) ∧
      0 ≤ γ j / 2 ∧ γ j / 2 + 1 / (arithAllDegreesForm_12 k : ℝ) ≤
          g j * (normFinrank (elimAux_25 z U V (inrInl_11 u s j)) / (2 * J))) ∧
    M * ∏ j, m j ≠ 0 ∧ normFinrank (M * ∏ j, m j) ≤ (arithAllDegreesForm_12 k : ℝ) * (2 * J)
end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
end
end
section
open scoped NNReal BigOperators nonZeroDivisors
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF NumberField modularCard
namespace MemSpanSingletonSpanSingletonEq
/-- 由hd推出维数为正。 -/
lemma valuePos_53 (F : Type) [Field F] [NumberField F] : 0 < finrankExp_3 F := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  unfold finrankExp_3
  positivity
/-- 改写后证明绝对范数的上界。 -/
lemma fractionalIdealLeInfinitePlace {F : Type} [Field F] [NumberField F] (u : 𝓞 F) :
    ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ (u : F)) : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, Real.exp (normFinrank u) ^ w.mult := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  rw [FractionalIdeal.absNorm_span_singleton, Finset.prod_pow_eq_pow_sum, ← Real.exp_nat_mul,
    InfinitePlace.sum_mult_eq, normFinrank, mul_div_cancel₀ _ hd.ne', intHt,
    Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _)), ← Algebra.coe_norm_int]
  push_cast
  exact le_max_right _ _
end MemSpanSingletonSpanSingletonEq
/-- 整理多项式得NumberFieldExpCond_5。 -/
theorem fractionalIdealSpanSingleton : ∀ (_ : NumberFieldFractionalIdealCond_5), NumberFieldExpCond_5 := by
  intro h F _ _ u hu
  have huF : (u : F) ≠ 0 := by exact_mod_cast hu
  obtain ⟨x, hx, hxw⟩ := h F (FractionalIdeal.spanSingleton (𝓞 F)⁰ (u : F))
      (fun _ => Real.exp (normFinrank u))
    (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]) (fun _ => Real.exp_pos _)
        (MemSpanSingletonSpanSingletonEq.fractionalIdealLeInfinitePlace u)
  obtain ⟨v, rfl⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mp hx
  have hcast : ((u * v : 𝓞 F) : F) = v • (u : F) := by
    rw [Algebra.smul_def]; push_cast; ring
  refine ⟨v, ?_, fun w => by rw [hcast]; exact hxw w⟩
  rintro rfl
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have h1 := (hxw w).1
  rw [zero_smul, map_zero] at h1
  exact absurd h1 (not_le.mpr (mul_pos (MemSpanSingletonSpanSingletonEq.valuePos_53 F) (Real.exp_pos _)))
end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open NumberField
/-- 改写后证明共轭绝对值的上界。 -/
private lemma houseLeB {F : Type} [Field F] [NumberField F] (y : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ φ : F →+* ℂ, ‖φ y‖ ≤ B) : house y ≤ B := by
  rw [house_eq_sup']
  have : Finset.univ.sup' Finset.univ_nonempty (fun φ : F →+* ℂ => ‖φ y‖₊) ≤ ⟨B, hB⟩ :=
    Finset.sup'_le _ _ fun φ _ => (NNReal.coe_le_coe (r₂ := ⟨B, hB⟩)).mp (h φ)
  exact_mod_cast this
/-- 改写后证明Algebra.norm恒等式。 -/
private lemma normInfinitePlace {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
  push_cast
  rfl
/-- 由线性关系推出维数的上界。 -/
private lemma finrankLeNorm_4 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ)
    (hc : 1 ≤ finrankExp_3 F * c)
    (hx : InfinitePlaceFinrankExpCond x c) :
    (finrankExp_3 F * c) ^ Module.finrank ℚ F ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| ∧
      |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ (3 * finrankExp_3 F * c) ^ Module.finrank ℚ F := by
  rw [normInfinitePlace, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_pow_eq_pow_sum]
  refine ⟨Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => ?_,
    Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => ?_⟩
  · exact pow_le_pow_left₀ (by linarith) (hx w).1 _
  · exact pow_le_pow_left₀ (by positivity) (hx w).2 _
/-- 由线性关系推出该结论。 -/
theorem hconjInfinitePlace : NumberFieldHouseCond_6 := by
  intro F _ _ x c hc hx
  have hB : (0 : ℝ) ≤ 3 * finrankExp_3 F * c := by linarith
  have hconj : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ 3 * finrankExp_3 F * c := fun φ => by
    rw [← InfinitePlace.apply]
    exact (hx _).2
  have logMax_18 : house (x : F) ≤ 3 * finrankExp_3 F * c := houseLeB _ hB hconj
  obtain ⟨hlo, hhi⟩ := finrankLeNorm_4 x c hc hx
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hN1 : 1 ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := le_trans (one_le_pow₀ hc) hlo
  have hlpAux : Arithmetic.intHt (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    simp only [Arithmetic.intHt, max_eq_right hN1]
  refine ⟨fun φ => ?_, logMax_18, ?_, ?_⟩
  · refine logMax_18.trans ?_
    have := (hx (InfinitePlace.mk φ)).1
    rw [InfinitePlace.apply] at this
    linarith
  · rw [Arithmetic.AllDegreesForm.normFinrank, hlpAux, le_div_iff₀ hd, mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hlo
  · rw [Arithmetic.AllDegreesForm.normFinrank, hlpAux, div_le_iff₀ hd, mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hhi
end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
end
end
section
open NumberField Module
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
namespace AffineOpensIdealSheafData
/-- 整理多项式得对数恒等式。 -/
theorem logEq_44 (F : Type) [Field F] [NumberField F] :
    Real.log (finrankExp_3 F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + logRootDiscriminant F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold finrankExp_3
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_exp]
  push_cast
  ring
/-- 由hd推出维数为正。 -/
theorem valuePos_53 (F : Type) [Field F] [NumberField F] : 0 < finrankExp_3 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold finrankExp_3
  positivity
end AffineOpensIdealSheafData
end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF APF.PPM.WCP MvPolynomial
/-- 用归纳法证明PrimeCond_18。 -/
theorem keyNull : PrimeCond_18 := by
  intro p _ K _ ν ν' κ κ' φ n k k' s ψ r r' τ τ' γ γ' U U' hD hB h0 hU
  have key : ∀ j, j ≤ s →
      (null p K n k r τ γ U j).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' j := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [null]
    | succ j ih =>
      intro hj
      have hjs : j < s := hj
      have ih' := ih (Nat.le_of_succ_le hj)
      rw [null, null, Submodule.map_sup]
      refine sup_le_sup ih' ?_
      refine (Submodule.map_inf_le _).trans (inf_le_inf (hB j hjs) ?_)
      refine le_iInf fun f => (Submodule.map_mono (iInf_le _ f)).trans ?_
      rw [Submodule.map_mul, Submodule.map_sup, Submodule.map_sup, Submodule.sup_mul,
          Submodule.sup_mul]
      refine sup_le (sup_le ?_ ?_) ?_
      · rw [Submodule.map_span, Set.image_singleton, AlgHom.toLinearMap_apply]
        have hA := hU j hjs f
        have hS : Submodule.span K {U' j f} ⊔ sm15 p K n k' r' ≤
            Submodule.span K {U' j f} ⊔ sm15 p K n k' r' ⊔ null p K n k' r' τ' γ' U' j :=
                le_sup_left
        exact hA.trans (mul_le_mul' hS le_rfl)
      · exact (mul_le_mul' h0 hD).trans (mul_le_mul' (le_sup_right.trans le_sup_left) le_rfl)
      · exact (mul_le_mul' ih' hD).trans (mul_le_mul' le_sup_right le_rfl)
  exact key s le_rfl
end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
end
end
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF APF.PPM.WCP MvPolynomial
/-- 由定义得PrimeCond_12。 -/
theorem aevalRename : PrimeCond_12 := by
  intro p _ K _ S _ _ ι ι' n f z G
  exact (aeval_rename _ _ G).trans rfl
end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
end
end

/- P.M33370 -/
/- 估计数域上用消失条件构造的格表达式。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF NumberField modularCard
namespace IdealBirationalCond
variable {F : Type} [Field F] [NumberField F]
/-- 由多项式不等式推出维数的上界。 -/
theorem finrankFinrankPosLe_2 : 2 ≤ finrankExp_3 F := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hr : 0 ≤ logRootDiscriminant F :=
    div_nonneg (Real.log_nonneg hD) (by positivity)
  have he : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp hr
  unfold finrankExp_3
  nlinarith [one_le_pow₀ (n := 2) hd]
/-- 由div_nonneg推出秩非负。 -/
theorem logNonneg_3 (x : 𝓞 F) : 0 ≤ normFinrank x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (by positivity)
/-- 改写后证明Algebra.norm非零。 -/
theorem normNeZero_2 {x : 𝓞 F} (hx : x ≠ 0) : Algebra.norm ℤ x ≠ 0 := by
  intro h
  have h' : Algebra.norm ℚ (x : F) = 0 := by
    rw [← Algebra.coe_norm_int, h, Int.cast_zero]
  exact hx (by simpa using (Algebra.norm_eq_zero_iff (R := ℚ)).mp h')
/-- 改写后证明intHt恒等式。 -/
theorem normEqInfinitePlace {x : 𝓞 F} (hx : x ≠ 0) :
    intHt (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  unfold intHt
  rw [max_eq_right]
  exact_mod_cast Int.one_le_abs (normNeZero_2 hx)
/-- 改写后证明秩恒等式。 -/
theorem mulEqAdd_7 {a b : 𝓞 F} (ha : a ≠ 0) (hb : b ≠ 0) :
    normFinrank (a * b) = normFinrank a + normFinrank b := by
  unfold normFinrank
  rw [normEqInfinitePlace (mul_ne_zero ha hb), normEqInfinitePlace ha, normEqInfinitePlace hb, ← add_div, map_mul,
      Int.cast_mul,
    abs_mul, Real.log_mul]
  · exact abs_ne_zero.mpr (by exact_mod_cast normNeZero_2 ha)
  · exact abs_ne_zero.mpr (by exact_mod_cast normNeZero_2 hb)
/-- 逐步推得Algebra.norm的上界。 -/
theorem normLeHouse_2 (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖Algebra.norm ℚ (x : F)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
  rw [hN]
  calc ‖Algebra.norm ℚ (x : F)‖ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        norm_norm_le_norm_mul_house_pow _ σ
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        mul_le_mul_of_nonneg_right (norm_embedding_le_house _ σ) (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]
/-- 逐步推得秩的上界。 -/
theorem finrankFinrankPosLe (x : 𝓞 F) : normFinrank x ≤ localHeight x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold normFinrank intHt localHeight
  rw [div_le_iff₀ hd]
  have hle : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ max 1 (house (x : F)) ^ Module.finrank ℚ F :=
    max_le (one_le_pow₀ (le_max_left _ _))
      ((normLeHouse_2 x).trans (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _))
  calc Real.log (max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)|)
      ≤ Real.log (max 1 (house (x : F)) ^ Module.finrank ℚ F) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hle
    _ = Real.log (max 1 (house (x : F))) * Module.finrank ℚ F := by
        rw [Real.log_pow, mul_comm]
/-- 改写后证明共轭绝对值的上界。 -/
theorem houseBound (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _
/-- 改写后证明共轭绝对值的上界。 -/
theorem houseLeB {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _
/-- 由Real.log_le_log推出localHeight的上界。 -/
theorem logBound_21 {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : house (x : F) ≤ B) : localHeight x ≤
    Real.log B :=
  Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB h)
/-- 改写后证明对数恒等式。 -/
theorem logEq_79 {c : ℝ} (hc : 0 < c) (t : ℝ) : Real.log (c * Real.exp t) = Real.log c + t := by
  rw [Real.log_mul hc.ne' (Real.exp_pos t).ne', Real.log_exp]
end IdealBirationalCond
open IdealBirationalCond in
/-- 由多项式不等式推出该结论。 -/
theorem expOneLeExp (h₁ : NumberFieldExpCond_5) (h₂ : NumberFieldHouseCond_6) : NumberFieldHouseCond_5 := by
  intro F _ _ u hu
  obtain ⟨v, hvAux, hU⟩ := h₁ F u hu
  obtain ⟨V, hV, hM⟩ := h₁ F v hvAux
  have hμ : 2 ≤ finrankExp_3 F := finrankFinrankPosLe_2
  have hcu : 1 ≤ Real.exp (normFinrank u) := Real.one_le_exp (logNonneg_3 u)
  have hcvCore : 1 ≤ Real.exp (normFinrank v) := Real.one_le_exp (logNonneg_3 v)
  obtain ⟨hUbCore, hMem_28, hLogEqBy_26, hArtinLSeriesEq_5⟩ := h₂ F (u * v) _ (by nlinarith) hU
  obtain ⟨-, hValuePos_36, -, hFlipCondBound⟩ := h₂ F (v * V) _ (by nlinarith) hM
  have hμ0 : 0 < finrankExp_3 F := by linarith
  have hOneEq_14 : normFinrank v ≤ Real.log (3 * finrankExp_3 F) := by
    have := hArtinLSeriesEq_5
    rw [mulEqAdd_7 hu hvAux, logEq_79 (by positivity)] at this
    linarith
  have hExpEqBy_62 : Real.exp (normFinrank v) ≤ 3 * finrankExp_3 F := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 3 * finrankExp_3 F)]
    exact Real.exp_le_exp.mpr hOneEq_14
  have hPowEqPowSucc_5 : 3 * finrankExp_3 F * Real.exp (normFinrank v) ≤ 9 * finrankExp_3 F ^ 2 := by nlinarith
  have diffExp : Real.log (3 * finrankExp_3 F) ≤ Real.log (9 * finrankExp_3 F) :=
    Real.log_le_log (by positivity) (by linarith)
  refine ⟨u * v, V, v * V, by ring, mul_ne_zero hvAux hV, hUbCore, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [logEq_79 hμ0] at hLogEqBy_26
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ finrankExp_3 F)
    linarith
  ·
    have h := logBound_21 (by nlinarith) hMem_28
    rw [logEq_79 (by positivity)] at h
    linarith [finrankFinrankPosLe u]
  ·
    set m := max 1 (house (u : F)) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hMulEqBy_8 : ∀ w : InfinitePlace F, w (V : F) ≤ 9 * finrankExp_3 F * m := by
      intro w
      have hIccMembership := (hU w).1
      have hInlEq_3 := (hM w).2
      have hwu : w (u : F) ≤ m := (houseBound w _).trans (le_max_right _ _)
      have hwv : 0 ≤ w (v : F) := AbsoluteValue.nonneg _ _
      have hwV : 0 ≤ w (V : F) := AbsoluteValue.nonneg _ _
      push_cast at hIccMembership hInlEq_3
      rw [map_mul] at hIccMembership hInlEq_3
      have h1 : finrankExp_3 F ≤ m * w (v : F) := by nlinarith [mul_le_mul_of_nonneg_right hwu hwv]
      have h2 : finrankExp_3 F * w (V : F) ≤ finrankExp_3 F * (9 * finrankExp_3 F * m) := by
        nlinarith [mul_le_mul_of_nonneg_right h1 hwV]
      exact le_of_mul_le_mul_left h2 hμ0
    have h := logBound_21 (by nlinarith) (IdealBirationalCond.houseLeB hMulEqBy_8)
    rw [Real.log_mul (by positivity) (by positivity)] at h
    exact h.trans_eq (add_comm _ _)
  · exact logBound_21 (by nlinarith) (hValuePos_36.trans hPowEqPowSucc_5)
  · exact hFlipCondBound.trans (Real.log_le_log (by positivity) hPowEqPowSucc_5)
end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF APF.PPM.WCP MvPolynomial
/-- 整理多项式得idlEqP恒等式。 -/
private lemma finsupp5 (p : ℕ) {ι ι' : Type} (n : ℕ) (f : ι → ι') (ω : ι → ℝ)
    (ω' : ι' → ℝ) (c : ℝ)
    (hω : ∀ l, ω' (f l) = c * ω l) (e : inrE (fun _ : ι => n) → inrE (fun _ : ι' => n))
    (he : ∀ v, (e v).1 = (f v.1.1, v.1.2)) (a : ProjH fun _ : ι => n) :
    idlEqP p ω' (a.mapDomain e) = c * idlEqP p ω a := by
  unfold idlEqP
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (fun _ => by simp)
    (fun _ _ _ => by simp [add_smul]), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun v _ => ?_
  simp only [natBd, he, hω, nsmul_eq_mul]
  ring
/-- 由ha推出所需的a存在。 -/
private lemma bEqDom {σ τ K : Type} [CommRing K] (e : σ → τ) (G : MvPolynomial σ K)
    {d : τ →₀ ℕ} (hd : d ∈ (rename e G).support) : ∃ a ∈ G.support, a.mapDomain e = d := by
  obtain ⟨a, ha, hG⟩ := coeff_rename_ne_zero e G d (mem_support_iff.1 hd)
  exact ⟨a, mem_support_iff.2 hG, ha⟩
/-- 由定义得PrimeSubmDepCond_2。 -/
theorem memRestrictSupportIffFinsupp : PrimeSubmDepCond_2 := by
  intro p _ K _ ι ι' n f ω ω' c γ hc hω
  constructor
  · rintro _ ⟨G, hG, rfl⟩
    refine (mem_restrictSupport_iff K).2 fun d hd => ?_
    obtain ⟨a, ha, rfl⟩ := bEqDom _ G hd
    have h : idlEqP p ω a ≤ γ := (mem_restrictSupport_iff K).1 hG ha
    refine (finsupp5 p n f ω ω' c hω _ ?_ a).trans_le (mul_le_mul_of_nonneg_left h hc)
    exact fun _ => rfl
  · rintro _ ⟨G, hG, rfl⟩
    refine (mem_restrictSupport_iff K).2 fun d hd => ?_
    obtain ⟨a, ha, rfl⟩ := bEqDom _ G hd
    have h : γ ≤ idlEqP p ω a := (mem_restrictSupport_iff K).1 hG ha
    refine (mul_le_mul_of_nonneg_left h hc).trans_eq (finsupp5 p n f ω ω' c hω _ ?_ a).symm
    exact fun _ => rfl
end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
end
end
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF APF.PPM.WCP MvPolynomial
namespace RenameXCoeffMk
/-- 化简后证明系数恒等式。 -/
theorem aevalEqEq_73 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ)
    (f : ι → ι')
    (l : ι) :
    renameElimInr K n f ((aevalId p (fun _ : ι => n) K l).coeff 0) =
        (aevalId p (fun _ : ι' => n) K (f l)).coeff 0 := by
  simp only [aevalId, WittVector.coeff_mk]
  split_ifs with h
  · exact rename_X _ _
  · exact map_zero _
end RenameXCoeffMk
/-- 改写后证明PrimeGrpOverCond。 -/
theorem grpOverAevalX : PrimeGrpOverCond := by
  intro p _ K _ ι ι' n f l
  rw [grpOver, grpOver, aeval_X, aeval_X, map_pow, RenameXCoeffMk.aevalEqEq_73]
end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
end
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF APF.PPM.WCP MvPolynomial
namespace RenameCRenameX
/-- 用外延性验证WittVector.map恒等式。 -/
theorem wittEqEval2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι')
    (l : ι) :
    WittVector.map (renameElimInr K n f).toRingHom (aevalId p (fun _ : ι => n) K l) =
        aevalId p (fun _ : ι' => n) K (f l) := by
  refine WittVector.ext fun j => ?_
  simp only [WittVector.map_coeff, aevalId, WittVector.coeff_mk]
  split_ifs with h
  · simp only [renameElimInr, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact rename_X _ _
  · simp
/-- 用外延性验证WittVector.map恒等式。 -/
theorem wittVectorEq_12 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι')
    (a : WittVector p K) :
    WittVector.map (renameElimInr K n f).toRingHom (WittVector.map (C : K →+* psIdl K fun _ : ι => n) a) =
      WittVector.map (C : K →+* psIdl K fun _ : ι' => n) a := by
  refine WittVector.ext fun j => ?_
  simp [WittVector.map_coeff, renameElimInr]
end RenameCRenameX
/-- 用归纳法证明PrimeMvPolyCond_11。 -/
theorem mvPolyInductionOn_2 : PrimeMvPolyCond_11 := by
  intro p _ ι ι' n f P
  induction P using MvPolynomial.induction_on with
  | C a => simp only [rename_C, eval₂_C, RenameCRenameX.wittVectorEq_12]
  | add P Q hP hQ => simp only [map_add, eval₂_add, hP, hQ]
  | mul_X P l hP => simp only [map_mul, rename_X, eval₂_mul, eval₂_X, hP, RenameCRenameX.wittEqEval2]
end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF APF.PPM.WCP MvPolynomial
namespace PrimeWittVectorCond_16
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι ι' κ κ' : Type} {n : ℕ}
/-- 改写后证明ev恒等式。 -/
theorem sfE {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (ψ : S →ₐ[K] S')
    (r : Pt p κ S) (G : psIdl K fun _ : κ => n) :
    ψ (ev K (fun _ : κ => n) r G) = ev K (fun _ : κ => n)
        (fun i => WittVector.map ψ.toRingHom (r i)) G := by
  simp only [ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1
/-- 逐点验证renameElimInr恒等式。 -/
theorem subfieldEqWittVectorGt (h₂ : PrimeCond_12) (f : ι → ι') (e : κ → κ') (r : Pt p κ (psIdl K fun _ : ι => n))
    (r' : Pt p κ' (psIdl K fun _ : ι' => n))
    (hr : ∀ i, r' (e i) = WittVector.map (renameElimInr K n f).toRingHom (r i))
    (G : psIdl K fun _ : κ => n) :
    renameElimInr K n f (ev K (fun _ : κ => n) r G) = ev K (fun _ : κ' => n) r' (renameElimInr K n e G) := by
  rw [h₂ p K (psIdl K fun _ : ι' => n) κ κ' n e r' G, sfE]
  have hreCore : (fun i => r' (e i)) = fun i => WittVector.map (renameElimInr K n f).toRingHom (r i) := funext hr
  rw [hreCore]
end PrimeWittVectorCond_16
open PrimeWittVectorCond_16 in
/-- 改写后证明该结论。 -/
theorem zeroLeOneOneMul (h₁ : PrimeSubmDepCond_2) (h₂ : PrimeCond_12) : PrimeWittVectorCond_16 := by
  intro p _ K _ ι ι' κ κ' n k k' f e r r' hk hr
  rintro _ ⟨x, ⟨G, hG, rfl⟩, rfl⟩
  obtain ⟨logSc, hLe⟩ := hG
  refine ⟨renameElimInr K n e G, ⟨?_, ?_⟩, (subfieldEqWittVectorGt h₂ f e r r' hr G).symm⟩
  · have h := (h₁ p K κ κ' n e 1 1 1 1 zero_le_one fun _ => (one_mul _).symm).2 ⟨G, logSc, rfl⟩
    rwa [one_mul] at h
  · have h := (h₁ p K κ κ' n e 1 1 1 k zero_le_one fun _ => (one_mul _).symm).1 ⟨G, hLe, rfl⟩
    rw [one_mul] at h
    have hmono : smDep p (fun _ : κ' => n) K 1 (k : ℝ) ≤ smDep p (fun _ : κ' => n) K 1 (k' : ℝ) := by
      unfold smDep
      exact restrictSupport_mono K fun a (ha : idlEqP p 1 a ≤ (k : ℝ)) =>
          ha.trans (by exact_mod_cast hk)
    exact hmono h
end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
end
end
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF APF.PPM.WCP MvPolynomial
namespace PrimeSubfieldCond_18
section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
omit [Fact p.Prime] in
/-- 改写后证明idlEqP恒等式。 -/
theorem mulEq_641 {v : inrE dep} {k : ℕ} {a : ProjH dep} (ha : a ∈ ((X v ^ k : psIdl K dep)).support) :
    idlEqP p 1 a = k * natBd p v := by
  classical
  rw [X_pow_eq_monomial] at ha
  have := support_monomial_subset ha
  rw [Finset.mem_singleton] at this
  subst this
  simp [idlEqP, Finsupp.weight_apply, Finsupp.sum_single_index]
/-- 由depIffSupp.2推出属于smDep。 -/
theorem depBound {γ γ' : ℝ} (h : γ ≤ γ') {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K 1 γ) :
    Q ∈ smDep p dep K 1 γ' :=
  depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
/-- 取bottomCore为⟨(l, 0), hn⟩。 -/
def bottomCore {n : ℕ} (hn : 0 < n) (l : ι) : inrE fun _ : ι => n := ⟨(l, 0), hn⟩
/-- 清分母后证明幂为一。 -/
theorem bottomEqOne {n : ℕ} (hn : 0 < n) (l : ι) :
    ((p ^ (n - 1) : ℕ) : ℝ) * natBd p (bottomCore hn l) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
    rw [← pow_succ]; congr 1; omega
  simp only [natBd, bottomCore, Nat.cast_pow, hpn, zero_add, pow_one]
  field_simp
/-- 改写后证明idlEqP恒等式。 -/
theorem tEq_17 {n : ℕ} (hn : 0 < n) (l : ι) (t : ℕ) {a : ProjH fun _ : ι => n}
    (ha : a ∈ ((X (bottomCore hn l) ^ (p ^ (n - 1) * t) : psIdl K fun _ : ι => n)).support) :
        idlEqP p 1 a = t := by
  rw [mulEq_641 ha, Nat.cast_mul, mul_comm ((p ^ (n - 1) : ℕ) : ℝ), mul_assoc, bottomEqOne, mul_one]
/-- 改写后证明属于smDep。 -/
theorem bottomMemSubmDep {n : ℕ} (hn : 0 < n) (l : ι) :
    (X (bottomCore hn l) ^ p ^ (n - 1) : psIdl K fun _ : ι => n) ∈ smDep p (fun _ : ι => n) K 1 1 := by
  refine depIffSupp.2 fun a ha => ?_
  rw [← mul_one (p ^ (n - 1))] at ha
  rw [tEq_17 hn l 1 ha, Nat.cast_one]
end degrees
variable {p : ℕ} [Fact p.Prime] {ν κ : Type} {n : ℕ}
/-- 化简后证明grpOver恒等式。 -/
theorem depEq_4 (hn : 0 < n) (l : ν) :
    grpOver p (fun _ : ν => n) (ResGeo.PFC p) (X l) = X (bottomCore hn l) ^ p ^ (n - 1) := by
  simp [grpOver, aevalId, bottomCore, hn]
/-- 化简后证明系数恒等式。 -/
theorem evalEqCoeff_8 (hn : 0 < n) (m : WittField p) (a b c : ν) :
    (eval₂ (WittVector.map C) (aevalId p (fun _ : ν => n) (ResGeo.PFC p))
        (C m * X a - X b * X c)).coeff 0 =
      C (m.coeff 0) * X (bottomCore hn a) - X (bottomCore hn b) * X (bottomCore hn c) := by
  change WittVector.constantCoeff _ = _
  simp only [eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, map_sub, map_mul]
  simp [WittVector.map_coeff, aevalId, bottomCore, hn]
/-- 改写后证明属于smDep。 -/
theorem sfDep {γ : ℝ} (N : ℕ) {Q : psIdl (ResGeo.PFC p) fun _ : ν => n}
    (hQ : Q ∈ smDep p (fun _ : ν => n) (ResGeo.PFC p) 1 γ) :
    (N : psIdl (ResGeo.PFC p) fun _ : ν => n) * Q ∈ smDep p (fun _ : ν => n) (ResGeo.PFC p) 1 γ := by
  rw [← nsmul_eq_mul]
  exact nsmul_mem hQ N
/-- 改写后证明属于sm15。 -/
theorem coeffMemSubfield (hn : 0 < n) (r : Pt p κ (psIdl (ResGeo.PFC p) fun _ : ν => n)) (i : κ)
    {t k' : ℕ}
    (ht : 1 ≤ t) (mulEq_19 : t ≤ k') : ((r i).coeff 0 ^ p ^ (n - 1)) ^ t ∈ sm15 p
        (ResGeo.PFC p) n k' r := by
  rw [← pow_mul, sm15]
  refine ⟨X (bottomCore hn i) ^ (p ^ (n - 1) * t),
      ⟨depIffSupp3.2 fun a ha => ?_, depIffSupp.2 fun a ha => ?_⟩, ?_⟩
  · rw [tEq_17 hn i t ha]; exact_mod_cast ht
  · rw [tEq_17 hn i t ha]; exact_mod_cast mulEq_19
  · change ev (ResGeo.PFC p) (fun _ : κ => n) r (X (bottomCore hn i) ^ _) = _
    rw [map_pow, ev, aeval_X]
    rfl
end PrimeSubfieldCond_18
open PrimeSubfieldCond_18 in
/-- 由线性关系推出PrimeSubfieldCond_18。 -/
theorem depEqCoeff : PrimeSubfieldCond_18 := by
  intro p _ ν κ n k k' g r i m a b c hn hm hgk hk hr
  rw [depEq_4 hn a, depEq_4 hn b]
  have hR : (r i).coeff 0 = C (m.coeff 0) * X (bottomCore hn a) - X (bottomCore hn b) * X
      (bottomCore hn c) := by
    rw [hr, evalEqCoeff_8 hn]
  have hm0 : m.coeff 0 ≠ 0 := (hm.map WittVector.constantCoeff).ne_zero
  have hc0 : m.coeff 0 ^ p ^ (n - 1) ≠ 0 := pow_ne_zero _ hm0
  have isIntegralAux_184 : (r i).coeff 0 ^ p ^ (n - 1) =
      C (m.coeff 0 ^ p ^ (n - 1)) * X (bottomCore hn a) ^ p ^ (n - 1) -
      X (bottomCore hn b) ^ p ^ (n - 1) * X (bottomCore hn c) ^ p ^ (n - 1) := by
    rw [hR, sub_pow_char_pow, mul_pow, mul_pow, map_pow]
  have hA : X (bottomCore hn a) ^ p ^ (n - 1) = C (m.coeff 0 ^ p ^ (n - 1))⁻¹ *
      ((r i).coeff 0 ^ p ^ (n - 1) + X (bottomCore hn b) ^ p ^ (n - 1) * X
          (bottomCore hn c) ^ p ^ (n - 1)) := by
    rw [isIntegralAux_184, sub_add_cancel, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc0, C_1, one_mul]
  rw [Submodule.mul_le]
  intro x hx y hy
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [smul_mul_assoc]
  refine Submodule.smul_mem _ s ?_
  rw [hA, mul_pow, ← map_pow, mul_assoc, ← smul_eq_C_mul, add_pow, Finset.sum_mul]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun t ht => ?_)
  have eqnCutSubIff : t ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
  have hb := bottomMemSubmDep (p := p) (K := ResGeo.PFC p) hn b
  have hc := bottomMemSubmDep (p := p) (K := ResGeo.PFC p) hn c
  rcases Nat.eq_zero_or_pos t with rfl | ht0Aux
  · rw [pow_zero, one_mul, Nat.sub_zero, mul_pow, show ∀ u v w z :
        psIdl (ResGeo.PFC p) (fun _ : ν => n),
      u * v * w * z = u * (w * v * z) from fun u v w z => by ring]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
    refine depBound ?_ (mulDep (sfDep _ (powDep hc g)) hy)
    have : g + k ≤ k' := by omega
    have : ((g + k : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
    push_cast at this
    linarith
  · rw [show ∀ u v w z : psIdl (ResGeo.PFC p) (fun _ : ν => n),
      u * v * w * z = u * (w * v * z) from fun u v w z => by ring]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_right
        (coeffMemSubfield hn r i ht0Aux (k' := k') (by omega))) ?_
    refine depBound ?_ (mulDep (sfDep _ (powDep (mulDep hb hc) (g - t))) hy)
    have : (g - t) * 2 + k ≤ k' := by omega
    have : (((g - t) * 2 + k : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
    push_cast [Nat.cast_sub eqnCutSubIff] at this ⊢
    linarith
end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
end
end

/- P.M67495 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.AsymptoticsIsLittleOLogIdAtTop
open UFTopUnif
variable {R : UFTopUnif} {a b c : ℕ → ℕ}
variable {r : ℕ} {𝔭 𝔮 : valSr} {u v w : ℕ → ℕ}
/-- 沿滤子验证finInf的上界。 -/
theorem multiplicityBound (hWeightedHomogeneousComponent : 𝔭.SrLam R) : ∀ᶠ i in (R.U : Filter ℕ), (𝔭.finInf i : ℝ) ≤ 𝔭.u i := by
  filter_upwards [hWeightedHomogeneousComponent.1] with i hu
  cases 𝔭 with
  | fin u => simp [valSr.finInf, valSr.u]
  | inf u => simpa [valSr.finInf] using one_le_two.trans hu
variable (W : DistGtValRingFilterDepth R a b c)
end APF.Ultralimits.AsymptoticsIsLittleOLogIdAtTop
end

/- P.M27372 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.AsymptoticsMeasureRealNonneg
open UFTopUnif
variable {R : UFTopUnif}
/-- 沿滤子验证大小关系。 -/
theorem xLeY_5 {x y : ℝ} (K : ℝ) (h : ∀ ε : ℝ≥0, 0 < ε → ε ≤ 1 → x ≤ y + ε * K) : x ≤ y := by
  have lim : Tendsto (fun ε : ℝ≥0 => y + ε * K) (𝓝[>] 0) (𝓝 y) :=
    ((by fun_prop : Continuous fun ε : ℝ≥0 => y + ε * K).tendsto' 0 y (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)] with ε pos le
  exact h ε pos le
/-- 沿滤子验证大小关系。 -/
theorem filterAux_36 {f g : ℕ → ℝ} {s t : ℝ} (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (hg : Tendsto (fun i => g i / R.J i) (R.U : Filter ℕ) (𝓝 t)) (h : s < t) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ g i := by
  filter_upwards [hf.eventually_lt hg h, IdxDiscrete.valuePos_18] with i hi hJA
  exact ((div_lt_div_iff_of_pos_right hJA).1 hi).le
/-- 由tEq_2推出R.FilterLogCond。 -/
theorem filterIsLittleOPowLogIdAtTop {f : ℕ → ℝ} {s : ℝ} (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (h0 : 0 < s) (h2 : s < 2) : R.FilterLogCond f :=
  (tEq_2 (filterAux_36 ((Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp tendstoFilter)
    hf h0) h2 hf).1
/-- 由线性关系推出R.BelowA。 -/
theorem belowGtExp {Y : smVarieties} (hY : R.MatDer Y) {f : ℕ → ℝ} {s : ℝ}
    (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s)) (h0 : 0 < s) :
    R.BelowA Y fun i => Real.exp (f i) / R.J i := by
  refine FilterRealCond.mono' (hY (s / 2) (half_pos h0)) (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [filterAux_36 (AsymptoticsIsLittleOLogIdAtTop.tendstoGtLog_18 (s / 2) 1) hf (half_lt_self h0), IdxDiscrete.valuePos_18] with i hi hJA
  refine measureReal_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq] at hω ⊢
  refine lt_of_le_of_lt ?_ hω
  rw [le_div_iff₀ hJA, ← Real.exp_log hJA, ← Real.exp_add, Real.exp_log hJA]
  exact Real.exp_le_exp.2 (by linarith)
/-- 化简后证明R.MesUnif。 -/
theorem indMono {Z Y : smVarieties} {z} (hZImpl : R.MesUnif Z z) (hz : 0 < R.logLeRk2 z) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i))))
    (hb : R.MatDer Y) : R.MesUnif (Z + Y) z := by
  have ind : R.ProdRealCond Z fun _ : Unit => Y := by
    refine hi.mono (fun _ => valNonneg27 _ _) fun i => ?_
    have := ciSupLeApplyLe (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i)))
      (Prod.map id fun y (_ : Unit) => y)
    rwa [Measure.map_map Measurable.of_discrete ((msA (hZImpl.1 () i)).prodMk (msA (hY i))),
      ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
      Measure.map_map Measurable.of_discrete (msA (hY i))] at this
  refine (addGt_9 hZImpl (fun _ => hY) ind (fun _ y => y ()) ⟨1, ?_⟩).1
  simpa only [one_mul] using belowGtExp hb (hZImpl.2.1 ()).tendstoGtTop5 hz
/-- 由多项式不等式推出所需的u存在。 -/
theorem valEqS {s : ℝ} (hs : 0 < s) : ∃ u, (valSr.inf u).SrLam R ∧ (valSr.inf u).depth R = s := by
  let u : ℕ → ℕ := fun i => ⌈Real.exp (s * R.J i)⌉₊
  have low : ∀ i, Real.exp (s * R.J i) ≤ u i := fun i => Nat.le_ceil _
  have up : ∀ᶠ i in (R.U : Filter ℕ), (u i : ℝ) ≤ Real.exp (s * R.J i + 1 * Real.log (R.J i)) := by
    filter_upwards [tendstoFilter.eventually_ge_atTop 2] with i hJA
    have one : 1 ≤ Real.exp (s * R.J i) := Real.one_le_exp (by positivity)
    have ceil : (u i : ℝ) < Real.exp (s * R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    rw [one_mul, Real.exp_add, Real.exp_log (by positivity)]
    nlinarith
  have depth : (valSr.inf u).depth R = s := by
    refine UFTopUnif.limsupReal
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' (AsymptoticsIsLittleOLogIdAtTop.tendstoGtLog_18 s 0) (AsymptoticsIsLittleOLogIdAtTop.tendstoGtLog_18 s 1) ?_ ?_)
    · filter_upwards [IdxDiscrete.valuePos_18] with i hJA
      refine div_le_div_of_nonneg_right ?_ hJA.le
      rw [zero_mul, add_zero]
      exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le (low i))).2 (low i)
    · filter_upwards [up, IdxDiscrete.valuePos_18] with i hi hJA
      exact div_le_div_of_nonneg_right ((Real.log_le_iff_le_exp ((Real.exp_pos _).trans_le (low i))).2 hi) hJA.le
  refine ⟨u, ⟨?_, ⟨s + 1, ?_⟩, fun _ _ => depth ▸ hs⟩, depth⟩
  · filter_upwards [IdxDiscrete.valuePos_18] with i hJA
    exact Nat.lt_ceil.2 (by simpa using mul_pos hs hJA)
  · filter_upwards [up, IdxDiscrete.valuePos_18] with i hi hJA
    rw [Int.cast_natCast, Nat.abs_cast]
    refine hi.trans (Real.exp_le_exp.2 ?_)
    linarith [Real.log_le_self hJA.le]
/-- 取对数定义zModGtSub。 -/
noncomputable def zModGtSub (R : UFTopUnif) (𝔭 : valSr) (z : ℕ → ℝ) (α : ℕ) (i : ℕ) : ℝ :=
  z i - α * (Real.log (𝔭.u i) + 5 * Real.log (R.J i))
variable {𝔭 : valSr} {z : ℕ → ℝ}
/-- 逐点验证zModGtSub恒等式。 -/
theorem zEq_31 : zModGtSub R 𝔭 z 0 = z := by
  funext i
  simp [zModGtSub]
/-- 化简后证明Tendsto。 -/
private theorem tendstoGtLog2 (hWeightedHomogeneousComponent : 𝔭.SrLam R) (k : ℝ) : Tendsto
    (fun i => (Real.log (𝔭.u i) + k * Real.log (R.J i)) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) := by
  simpa only [add_div, mul_div_assoc, mul_zero, add_zero, valSr.depth] using
    hWeightedHomogeneousComponent.2.1.filterGtLog.1.add (AsymptoticsIsLittleOLogIdAtTop.tendstoGtLog_16.const_mul k)
/-- 化简后证明Tendsto。 -/
theorem tendstoGtFilter_2 (hWeightedHomogeneousComponent : 𝔭.SrLam R) (hz : R.FilterLogCond z) (α : ℕ) :
    Tendsto (fun i => zModGtSub R 𝔭 z α i / R.J i) (R.U : Filter ℕ) (𝓝 (R.logLeRk2 z - α * 𝔭.depth R)) := by
  simpa only [zModGtSub, sub_div, mul_div_assoc] using hz.tendstoGtTop5.sub ((tendstoGtLog2 hWeightedHomogeneousComponent 5).const_mul (α : ℝ))
variable {a b c : ℕ → ℕ} (W : DistGtValRingFilterDepth R a b c)
/-- 由线性关系推出DepLamCond。 -/
theorem univA (hn : 0 < R.n) (hWeightedHomogeneousComponent : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) (hz : R.FilterLogCond z) {ρ : ℕ}
    (hρ : (ρ + 1) * 𝔭.depth R < R.logLeRk2 z) : W.toLocalGeometry.DepLamCond 𝔭 Set.univ ρ (zModGtSub R 𝔭 z) := by
  have above : ∀ α ≤ ρ, 𝔭.depth R < R.logLeRk2 z - α * 𝔭.depth R := fun α hα => by
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hα) hd.le
    linarith
  have size : ∀ α ≤ ρ, R.FilterLogCond (zModGtSub R 𝔭 z α) := fun α hα =>
    filterIsLittleOPowLogIdAtTop (tendstoGtFilter_2 hWeightedHomogeneousComponent hz α) (hd.trans (above α hα))
      ((sub_le_self _ (by positivity)).trans_lt hz.valueNonneg_55.2)
  refine ⟨fun α hα => ⟨trivial, size α hα⟩, fun α hα => ⟨?_, ?_⟩⟩
  · refine W.univAux_8 hn hWeightedHomogeneousComponent hd (size α hα.le) (size _ hα) ?_ (Eventually.of_forall fun i => le_of_eq ?_)
    · simpa only [one_mul] using filterAux_36 (tendstoGtLog2 hWeightedHomogeneousComponent 1) (tendstoGtFilter_2 hWeightedHomogeneousComponent hz _) (above (α + 1) hα)
    · simp only [zModGtSub]
      push_cast
      ring
  · filter_upwards [AsymptoticsIsLittleOLogIdAtTop.multiplicityBound hWeightedHomogeneousComponent, hWeightedHomogeneousComponent.1, tendstoFilter.eventually_ge_atTop 1] with i hm hu hJA
    have e : zModGtSub R 𝔭 z α i = Real.log (R.J i ^ 5 * 𝔭.u i) + zModGtSub R 𝔭 z (α + 1) i := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      simp only [zModGtSub]
      push_cast
      ring
    rw [e, Real.exp_add, Real.exp_log (by positivity)]
    calc R.J i * 𝔭.finInf i * _ ≤ R.J i * 𝔭.u i * _ := by gcongr
      _ ≤ _ := by
        gcongr
        exact le_self_pow₀ hJA (by norm_num)
end APF.Ultralimits.AsymptoticsMeasureRealNonneg
end

/- P.M01155 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
namespace DistGtValRingFilterDepth
variable {R : UFTopUnif} {a b c : ℕ → ℕ} (W : DistGtValRingFilterDepth R a b c) {σ : Type} [Fintype σ]
/-- 由线性关系推出所需的τ存在。 -/
theorem boundLeMvPoly {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.logLeRk2 (z α))
    {ε : ℝ} (hε : 0 < ε) : ∃ τ : W.toLocalGeometry.CharZeroInj, τ.bound ≤ ε ∧
      ∀ x, cPair x (W.K Z (elimAux_19 o t)) - ε * radius x ≤ τ.mvP4 x := by
  set M := radius (W.K Z (elimAux_19 o t))
  have hM : 0 ≤ M := dist_nonneg
  obtain ⟨v, hvAux, hv₁, hv₂⟩ := DepthAsymptotics.powPos_3 M (5 * (M + 2 * (ε / 4))) (half_pos hε)
  obtain ⟨τ, count, hValBd, mvP4⟩ := DepthAsymptotics.tNeZMod W h o ht (e := ε / 4) (by positivity) hvAux
  refine ⟨τ, ?_, fun x => le_trans ?_ (mvP4 x)⟩
  · calc τ.bound = 5 * (M + 2 * (ε / 4)) * ((τ.m : ℝ) ^ (3 / 4 : ℝ) * v) := by
          rw [LocalGeometry.CharZeroInj.bound, hValBd]
          ring
      _ ≤ 5 * (M + 2 * (ε / 4)) * v ^ (1 / 4 : ℝ) := by
          gcongr 5 * _ * ?_
          exact DepthAsymptotics.powBoundAux_174 τ.m.cast_nonneg hvAux count
      _ ≤ ε := by linarith
  · gcongr
    linarith
/-- 由线性关系推出cPair的上界。 -/
theorem distNonnegLeOfForallPosLeAddLe {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.logLeRk2 (z α))
    (x : W.X) : cPair x (W.K Z (elimAux_19 o t)) ≤ W.D x := by
  have hx : 0 ≤ radius x := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨τ, bound, mvP4⟩ := W.boundLeMvPoly h o ht (ε := δ / (2 * radius x + 1)) (by positivity)
  have small : δ / (2 * radius x + 1) * (2 * radius x) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    linarith
  linarith [W.hMvPolyLeBound τ x, mvP4 x, mul_le_mul_of_nonneg_right bound hx]
end DistGtValRingFilterDepth
end APF.Ultralimits
end

/- P.M16581 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.PPM.FramesWeights
open Ultralimits Ultralimits.UFTopUnif
section Frames
variable {n : ℕ}
/-- 逐点验证column恒等式。 -/
theorem zEq_14 (Z : mat2 n → smVarieties) : column (0 : Pt unifOnA) Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [column]
/-- 定义该量的取值规则。 -/
def isTranscendenceBasisElim_2 (s : Finset (InrD n)) (y : Pt unifOnA) (Z : mat2 n → smVarieties) : mat2 n → smVarieties
  | (β, false) => if β ∈ s then Z (β, false) + y β.submatId • Z (β, true) else Z (β, false)
  | (β, true) => Z (β, true)
/-- 逐点验证两项恒等式。 -/
theorem emptyEqZ (y : Pt unifOnA) (Z : mat2 n → smVarieties) : isTranscendenceBasisElim_2 ∅ y Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [isTranscendenceBasisElim_2]
/-- 逐点验证Finset.univ恒等式。 -/
theorem univEqFinrankEq_2 (y : Pt unifOnA) (Z : mat2 n → smVarieties) : isTranscendenceBasisElim_2 Finset.univ y Z = column y Z := by
  funext ⟨β, b⟩
  cases b <;> simp [isTranscendenceBasisElim_2, column]
/-- 分情形证明insert恒等式。 -/
theorem insertEq_6 {s : Finset (InrD n)} {β : InrD n} (hβ : β ∉ s) (y : Pt unifOnA) (Z : mat2 n → smVarieties) :
    isTranscendenceBasisElim_2 (insert β s) y Z = MeasureRealNonnegMeasureRealMono.mvPDvdEval (β, false) (β, true) (y β.submatId) (isTranscendenceBasisElim_2 s y Z) := by
  funext ⟨γ, b⟩
  cases b
  · by_cases hγ : γ = β
    · simp [isTranscendenceBasisElim_2, MeasureRealNonnegMeasureRealMono.mvPDvdEval, hγ, hβ]
    · simp [isTranscendenceBasisElim_2, MeasureRealNonnegMeasureRealMono.mvPDvdEval, hγ]
  · simp [isTranscendenceBasisElim_2, MeasureRealNonnegMeasureRealMono.mvPDvdEval]
/-- 用归纳法证明column。 -/
theorem finrankEqDep_3 {P : (mat2 n → smVarieties) → Prop} {y : Pt unifOnA} {Z : mat2 n → smVarieties} (base : P Z)
    (step : ∀ V β, P V → P (MeasureRealNonnegMeasureRealMono.mvPDvdEval (β, false) (β, true) (y β.submatId) V)) : P (column y Z) := by
  rw [← univEqFinrankEq_2]
  induction (Finset.univ : Finset (InrD n)) using Finset.induction_on with
  | empty => rwa [emptyEqZ]
  | insert β s hβ ih => exact insertEq_6 hβ y Z ▸ step _ β ih
/-- 组合各分量定义matrixAux_388。 -/
def matrixAux_388 {A : Type} [CommRing A] (y : Pt A) : (mat2 n → A) →+ (mat2 n → A) where
  toFun := column y
  map_zero' := by
    funext ⟨β, b⟩
    cases b <;> simp [column]
  map_add' v w := by
    funext ⟨β, b⟩
    cases b
    · simp only [column, Pi.add_apply, smul_eq_mul]
      ring
    · rfl
/-- 逐点验证Function.Surjective。 -/
theorem surjectiveDep {A : Type} [CommRing A] (y : Pt A) : Function.Surjective (matrixAux_388 (n := n) y) := fun v =>
  ⟨column (-y) v, by
    funext ⟨β, b⟩
    cases b <;> simp [matrixAux_388, column]⟩
end Frames
section Weights
variable {n : ℕ}
/-- 化简后证明β.submatId恒等式。 -/
theorem iffCastSuccLtLast {β : InrD n} : β.submatId = 6 ↔ β = none := by
  rcases β with _ | ⟨l, j⟩
  · simp [InrD.submatId]
  · simpa [InrD.submatId] using (Fin.castSucc_lt_last l).ne
/-- 由exacts推出β.matDep的上界。 -/
theorem nBd2 (hn : 0 < n) (β : InrD n) : β.matDep < n := by
  rcases β with _ | ⟨l, j⟩
  exacts [hn, j.2]
/-- 取valIdL为⟨β.matDep, nBd2 hn β⟩。 -/
def valIdL (hn : 0 < n) (β : InrD n) : Fin n := ⟨β.matDep, nBd2 hn β⟩
/-- 按条件分段定义comapEqVal。 -/
def comapEqVal (s t : InrD n → ℝ≥0) (α : mat2 n) : ℝ≥0 := if α.2 then t α.1 else s α.1
/-- 逐点验证wt恒等式。 -/
theorem depAux_40 (hn : 0 < n) (s t : InrD n → ℝ≥0) : wt s t = elimAux_19 (fun α => valIdL hn α.1) (comapEqVal s t) := by
  funext q
  simp [wt, elimAux_19, elim7, valIdL, comapEqVal, Fin.ext_iff]
/-- 化简后证明wt恒等式。 -/
theorem depEqElim (hn : 0 < n) (s t : InrD n → ℝ≥0) (β : InrD n) (j : Fin n) :
    wt s t ((β, false), j) = elim7 (valIdL hn β) (s β) j := by
  simp [depAux_40 hn, elimAux_19, comapEqVal]
/-- 化简后证明wt恒等式。 -/
theorem depEqElim_2 (hn : 0 < n) (s t : InrD n → ℝ≥0) (β : InrD n) (j : Fin n) :
    wt s t ((β, true), j) = elim7 (valIdL hn β) (t β) j := by
  simp [depAux_40 hn, elimAux_19, comapEqVal]
/-- 逐点验证和式恒等式。 -/
theorem depAux_22 (s s' t t' : InrD n → ℝ≥0) : wt (s + s') (t + t') = wt s t + wt s' t' := by
  funext q
  simp only [wt, Pi.add_apply]
  split_ifs <;> simp
/-- 逐点验证wt恒等式。 -/
theorem depAux_36 (ξ : ℝ≥0) (s t : InrD n → ℝ≥0) : wt (ξ • s) (ξ • t) = ξ • wt s t := by
  funext q
  simp only [wt, Pi.smul_apply]
  split_ifs <;> simp
/-- 逐点验证wt恒等式。 -/
theorem depAux_38 (hn : 0 < n) {s t : InrD n → ℝ≥0} : wt s t = 0 ↔ s = 0 ∧ t = 0 := by
  refine ⟨fun h => ⟨funext fun β => ?_, funext fun β => ?_⟩, ?_⟩
  · simpa [depEqElim hn, elim7] using congrFun h ((β, false), valIdL hn β)
  · simpa [depEqElim_2 hn, elim7] using congrFun h ((β, true), valIdL hn β)
  · rintro ⟨rfl, rfl⟩
    funext q
    simp [wt]
/-- 分情形证明wt恒等式。 -/
theorem elimEq_20 (hn : 0 < n) {s : InrD n → ℝ≥0} (hs : ∀ β, s β = if InrD.submatId β = 6 then 1 else 0) :
    wt s 0 = fun p => if p.1 = (none, false) then elim7 (valIdL hn none) 1 p.2 else 0 := by
  funext ⟨⟨β, b⟩, j⟩
  cases b
  · by_cases hβ : β = none <;> simp [depEqElim hn, hs, iffCastSuccLtLast, hβ, elim7]
  · simp [wt]
end Weights
/-- 逐点验证两项为零。 -/
theorem aEqZero_7 {R : UFTopUnif} (W : LocalGeometry R) {σ : Type} [Fintype σ] {Z : σ → smVarieties} (h : LocalGeometry.GradedFam R Z)
    {a : σ × Fin R.n → ℝ≥0} (e : W.K Z a = 0) : a = 0 := by
  have sum := W.matrixEqMin h a a
  rw [e, MetricCone.matrixEqZero_37, eq_comm] at sum
  have κ := W.hValuePos_7
  funext ⟨α, j⟩
  have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 sum α (Finset.mem_univ _)
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h₁ j (Finset.mem_univ _)
  have h₃ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h₂ j (Finset.mem_univ _)
  have h₄ := (mul_eq_zero.1 h₃).resolve_right (by positivity)
  simpa using h₄
variable {R : UFTopUnif}
/-- 由comp推出Tendsto。 -/
theorem tendstoGtLog_26 : Tendsto (fun i => R.logA17 i / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp tendstoFilter
/-- 沿滤子验证Tendsto。 -/
theorem tendstoGtFilter_4 (t : ℝ) : Tendsto (fun i => t * R.J i / R.J i) (R.U : Filter ℕ) (𝓝 t) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendstoFilter.eventually_gt_atTop 0] with i hJA
  rw [mul_div_cancel_right₀ _ hJA.ne']
/-- 由tEq_2推出R.FilterLogCond等条件同时成立。 -/
theorem logEqZero : R.FilterLogCond R.logA17 ∧ R.logLeRk2 R.logA17 = 0 :=
  tEq_2 (Eventually.of_forall fun _ => le_rfl) two_pos tendstoGtLog_26
/-- 沿滤子验证R.FilterLogCond等条件同时成立。 -/
theorem mulEqT {t : ℝ} (h0 : 0 < t) (h2 : t < 2) :
    R.FilterLogCond (fun i => t * R.J i) ∧ R.logLeRk2 (fun i => t * R.J i) = t := by
  refine tEq_2 ?_ h2 (tendstoGtFilter_4 t)
  filter_upwards [tendstoGtLog_26.eventually_le_const h0, tendstoFilter.eventually_gt_atTop 0] with i hi hJA
  rwa [div_le_iff₀ hJA] at hi
/-- 改写后证明Tendsto。 -/
theorem tendstoGtLog_4 {u : unifOnA} (h : R.FilterExp2 u) : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.logLeRk2 fun i => Real.log (max 1 |(u i : ℝ)|))) := by
  have e : ∀ i, Real.log (max 1 |(u i : ℝ)|) = Real.log ((u i).natAbs : ℕ) := fun i => by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rcases (u i).natAbs.eq_zero_or_pos with h0 | h0
    · simp [h0]
    · rw [max_eq_right (by exact_mod_cast h0)]
  simp only [e]
  obtain ⟨C, hC⟩ := h
  exact (FilterExp2.filterGtLog ⟨C, hC.mono fun i hi => by simpa using hi⟩).1
/-- 由div_atTop推出Tendsto。 -/
theorem tendstoGtLog_5 (c : ℤ) :
    Tendsto (fun i => Real.log (max 1 |(c : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendstoFilter
/-- 借助单调性证明指数的上界。 -/
theorem expBound_21 {u : unifOnA} {r t : ℝ}
    (h : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 r)) (ht : r < t) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (R.logA17 i) ≤ Real.exp (t * R.J i) := by
  have lim := (OfDiscreteIco.tendstoGtLog_8.add h).add tendstoGtLog_26
  rw [zero_add, add_zero] at lim
  filter_upwards [lim.eventually_le_const ht, tendstoFilter.eventually_gt_atTop 0] with i hi hJA
  rw [← add_div, ← add_div, div_le_iff₀ hJA] at hi
  refine le_trans ?_ (Real.exp_le_exp.2 hi)
  rw [Real.exp_add, Real.exp_add, Real.exp_log hJA, Real.exp_log (one_pos.trans_le (le_max_left _ _))]
  gcongr
  exact le_max_right _ _
/-- 沿滤子验证R.MatDer。 -/
theorem filterUpwardsExpBound {X : smVarieties} (h : R.MesUnif X R.logA17) (c : ℤ) : R.MatDer ((c : unifOnA) • X) := fun ε hε => by
  refine MeasureRealNonnegMeasureRealMono.belowAux_2 h.finEqRk _ ?_
  filter_upwards [expBound_21 (u := c) (tendstoGtLog_5 c) hε, tendstoFilter.eventually_ge_atTop 1] with i hi hJA
  refine le_trans ?_ hi
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) hJA
/-- 由expGt_4推出R.FilterRealCond。 -/
theorem prodGt_11 {σ : Type} [Fintype σ] {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) {α γ : σ} (hNeA : γ ≠ α)
    (u : unifOnA) : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z α i ω, (u • Z γ) i ω))
      ((prodMes.map (Z α i)).prod (prodMes.map ((u • Z γ) i))) :=
  ProbabilityMeasurableId.expGt_4 (V := fun _ : Unit => u • Z γ) (h.1 α) (fun _ i => (h.1 γ i).comp (u i * ·))
    ((h.measureGtMono α (fun _ : Unit => γ) fun _ => hNeA).comp (h.1 α) (fun _ => h.1 γ) fun _ i x => u i * x ()) ()
end APF.PPM.FramesWeights
end

/- P.M60476 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
namespace LocalGeometry
variable {R : UFTopUnif} (W : LocalGeometry R) {σ : Type} [Fintype σ] {𝔭 : valSr}
/-- 由线性关系推出W.limTop的上界。 -/
theorem Top.logLeRk3 {W : LocalGeometry R} (hWeightedHomogeneousComponent : 𝔭.SrLam R) (hd : 𝔭.depth R = 1) {w Θ : W.X} (hw : W.Top 𝔭 w)
    (hD : W.D Θ = 0) (hi : 0 ≤ cPair w Θ) (x : W.X) : W.limTop 𝔭 x (W.ν 𝔭 ((APF.Ultralimits.MetricCone.box (w) (Θ)))) ≤ W.D x + cPair x Θ := by
  have upper : ∀ y, W.limTop 𝔭 y (W.ν 𝔭 ((APF.Ultralimits.MetricCone.box (w) (Θ)))) - W.D y ≤ radius y * radius Θ := fun y => by
    have opTgt : dist (W.ν 𝔭 ((APF.Ultralimits.MetricCone.box (w) (Θ)))) (W.ν 𝔭 w) ≤ radius Θ := by
      rw [dist_comm]
      exact (W.hDistBound 𝔭 _ _ hWeightedHomogeneousComponent).trans (MetricCone.distBound_71 w Θ)
    linarith [W.lamLeDist hWeightedHomogeneousComponent y (W.ν 𝔭 ((APF.Ultralimits.MetricCone.box (w) (Θ)))) (W.ν 𝔭 w), hw y,
      mul_le_mul_of_nonneg_left opTgt (dist_nonneg : 0 ≤ radius y)]
  have lower : radius Θ ^ 2 ≤ W.limTop 𝔭 Θ (W.ν 𝔭 ((APF.Ultralimits.MetricCone.box (w) (Θ)))) := by
    linarith [MetricCone.powEqRk Θ, MetricCone.hMatrixBound_8 Θ w Θ, W.matrixBound_9 𝔭 Θ ((APF.Ultralimits.MetricCone.box (w) (Θ))) hWeightedHomogeneousComponent, MetricCone.matE w Θ]
  refine AsymptoticsMeasureRealNonneg.xLeY_5 (radius x ^ 2 / 2) fun ς pos _ => ?_
  have col := W.col (fun _ : Unit => 𝔭) (fun _ => W.ν 𝔭 ((APF.Ultralimits.MetricCone.box (w) (Θ)))) Θ (ς • x) (fun _ => hWeightedHomogeneousComponent) Subsingleton.pairwise
  simp only [Fintype.sum_unique, hd, one_mul, hD, W.natAbsEqMul2, W.natAbsEqMul 𝔭 ς x _ hWeightedHomogeneousComponent] at col
  have box : radius ((APF.Ultralimits.MetricCone.box (Θ) (ς • x))) ^ 2 = radius Θ ^ 2 + ς ^ 2 * radius x ^ 2 + 2 * (ς * cPair x Θ) := by
    rw [MetricCone.powEqRk, MetricCone.hMatrixEq, ← MetricCone.powEqRk, ← MetricCone.powEqRk, MetricCone.val3, MetricCone.matrixEq_90,
      mul_pow, MetricCone.matE]
  refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 pos)
  linarith [upper ((APF.Ultralimits.MetricCone.box (Θ) (ς • x))), sq_nonneg (radius ((APF.Ultralimits.MetricCone.box (Θ) (ς • x))) - radius Θ)]
/-- 整理多项式得距离恒等式。 -/
private theorem distEqMul_7 (hWeightedHomogeneousComponent : 𝔭.SrLam R) {Z : σ → smVarieties} (h : GradedFam R Z) (hc : W.ScalarColumnImageDepCond 𝔭 (Set.range (W.K Z))) (a b)
    {s t : ℝ≥0} (hst : s ≤ t) :
    dist (W.ν 𝔭 (W.K Z (a + s • b))) (W.ν 𝔭 (W.K Z (a + t • b))) = (t - s) * radius (W.K Z b) := by
  have nonneg : 0 ≤ ((t : ℝ) - s) * radius (W.K Z b) := mul_nonneg (sub_nonneg.2 hst) dist_nonneg
  rw [W.distEq_95 hWeightedHomogeneousComponent hc ⟨_, rfl⟩ ⟨_, rfl⟩, ← sq_eq_sq₀ dist_nonneg nonneg, mul_pow, MetricCone.powEqRk, W.distEqMin h, W.matrixEqMin h]
  simp only [Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
/-- 清分母后证明W.SmMat3。 -/
theorem matrixPos_3 (hWeightedHomogeneousComponent : 𝔭.SrLam R) {Z : σ → smVarieties} (h : GradedFam R Z) (hc : W.ScalarColumnImageDepCond 𝔭 (Set.range (W.K Z))) (a b) :
    W.SmMat3 𝔭 (W.K Z a) (W.K Z b) := by
  intro x
  refine AsymptoticsMeasureRealNonneg.xLeY_5 (W.limTop 𝔭 x (W.ν 𝔭 (W.K Z a)) - cPair x (W.K Z a)) fun ε pos le => ?_
  have mem : (ε : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨ε.coe_nonneg, le⟩
  have ne : (ε : ℝ) ≠ 0 := (NNReal.coe_pos.2 pos).ne'
  have fueterPolyaConjectureStatement := W.distEqMul_7 hWeightedHomogeneousComponent h hc a b (zero_le (a := ε⁻¹))
  have first := W.distEqMul_7 hWeightedHomogeneousComponent h hc a b zero_le_one
  have second := W.distEqMul_7 hWeightedHomogeneousComponent h hc a b ((one_le_inv₀ pos).2 le)
  have geodesicPt := CAT0.pId mem (first.trans (by rw [fueterPolyaConjectureStatement]; push_cast; field_simp; ring)).le
    (second.trans (by rw [fueterPolyaConjectureStatement]; push_cast; field_simp; ring)).le
  have parAux_4 := W.distZero 𝔭 x hWeightedHomogeneousComponent (W.ν 𝔭 (W.K Z (a + (0 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b))) ε mem
  rw [← geodesicPt, zero_smul, add_zero, one_smul, W.addEq_24 h a b] at parAux_4
  have signE : cPair x (W.K Z a) + (ε : ℝ)⁻¹ * cPair x (W.K Z b) ≤ W.limTop 𝔭 x (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b))) := by
    refine le_trans ?_ (W.matrixBound_9 𝔭 x _ hWeightedHomogeneousComponent)
    rw [W.addEq_24 h, W.combEqFamEq h, ← NNReal.coe_inv, ← MetricCone.matrixEq_90]
    exact MetricCone.hMatrixBound_8 _ _ _
  have hMvPEqLeTrans := mul_le_mul_of_nonneg_left signE ε.coe_nonneg
  rw [mul_add, mul_inv_cancel_left₀ ne] at hMvPEqLeTrans
  linarith
end LocalGeometry
namespace DistGtValRingFilterDepth
variable {R : UFTopUnif} {a b c : ℕ → ℕ} (W : DistGtValRingFilterDepth R a b c) {σ : Type} [Fintype σ] {𝔭 : valSr}
/-- 整理多项式得W.D恒等式。 -/
theorem matrixEq_245 (hn : 0 < R.n) {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    (ht : ∀ α, (t α : ℝ) = R.logLeRk2 (z α)) {w : σ × Fin R.n → ℝ≥0} (hw : ∀ α j, o α < j → w (α, j) = 0 ∨ t α = 0) :
    W.D (W.K Z w) = cPair (W.K Z w) (W.K Z (elimAux_19 o t)) := by
  rw [W.sumEq_75 hn h, W.toLocalGeometry.matrixEqMin (.famAux_2 h)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [eNNRealLeMetric, Finset.sum_mul, ← ht]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (o α) (fun j' _ hj' => by simp [elimAux_19, elim7, hj']) (by simp)]
  simp only [elimAux_19, elim7, ite_true]
  rcases le_or_gt j (o α) with hj | hj
  · rw [min_eq_left (Fin.le_def.1 hj)]
    ring
  · rcases hw α j hj with e | e <;> simp [e]
/-- 由线性关系推出Top。 -/
theorem topAux_21 (hn : 0 < R.n) (hWeightedHomogeneousComponent : 𝔭.SrLam R) (hd : 𝔭.depth R = 1) {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z)
    (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ (t α : ℝ) = R.logLeRk2 (z α)) :
    W.toLocalGeometry.Top 𝔭 (W.K Z (elimAux_19 o t)) := by
  intro x
  have height := W.matrixEq_245 hn h o (fun α => (ht α).2) (w := elimAux_19 o t) fun α j hj => by simp [elimAux_19, elim7, hj.ne']
  set w := W.K Z (elimAux_19 o t) with hw
  have polyMvP2 : ∀ ς : ℝ≥0, W.D w + W.D (ς • x) - W.D ((APF.Ultralimits.MetricCone.box (w) (ς • x))) ≤ ς * (W.D x - cPair x w) := fun ς => by
    have low := W.distNonnegLeOfForallPosLeAddLe h o (fun α => ⟨(ht α).1, (ht α).2.le⟩) ((APF.Ultralimits.MetricCone.box (w) (ς • x)))
    have add := MetricCone.hMatrixBound_8 w w (ς • x)
    rw [MetricCone.matrixEq_90, MetricCone.matE w x, MetricCone.matE w ((APF.Ultralimits.MetricCone.box (w) (ς • x)))] at add
    rw [W.natAbsEqMul2, height]
    linarith
  have bound := W.toLocalGeometry.depthLeD (fun _ : Unit => 𝔭) (fun _ => hWeightedHomogeneousComponent) Subsingleton.pairwise w x _
    (Eventually.of_forall polyMvP2) fun _ => 1
  rw [Fintype.sum_unique, one_smul, hd, one_mul, LocalGeometry.contEqFderiv, MetricCone.matE w x] at bound
  linarith
/-- 由线性关系推出距离的上界。 -/
private theorem distLeMul_78 (hn : 0 < R.n) (hWeightedHomogeneousComponent : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) (o : Fin R.n) {Z Y : smVarieties} {z}
    (hZImpl : R.MesUnif Z z) {ρ : ℕ} (hρ : (ρ + 1) * 𝔭.depth R < R.logLeRk2 z) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i))))
    (hb : R.MatDer Y) :
    dist (W.ν 𝔭 (W.toLocalGeometry.elimAux_26 o ρ Z)) (W.ν 𝔭 (W.toLocalGeometry.elimAux_26 o ρ (Z + (𝔭.finInf ^ ρ) • Y))) ≤
      4 * (o : ℕ) * √W.toLocalGeometry.z2A :=
  W.toLocalGeometry.distLeMul_23 hWeightedHomogeneousComponent (W.univAux_4 hn hWeightedHomogeneousComponent hd) (AsymptoticsMeasureRealNonneg.univA W hn hWeightedHomogeneousComponent hd (hZImpl.2.1 ()) hρ) (AsymptoticsMeasureRealNonneg.zEq_31.symm ▸ hZImpl) hY hi
    (AsymptoticsMeasureRealNonneg.belowGtExp hb (AsymptoticsMeasureRealNonneg.tendstoGtFilter_2 hWeightedHomogeneousComponent (hZImpl.2.1 ()) ρ) (by linarith))
/-- 由线性关系推出距离的上界。 -/
private theorem distLeAdd_43 (hn : 0 < R.n) {u : ℕ → ℕ} (hu : (valSr.inf u).SrLam R) {r : ℝ≥0}
    (hd : r * (valSr.inf u).depth R = 1) (o : Fin R.n) {Z Y : smVarieties} {z} (hZImpl : R.MesUnif Z z)
    (hZ' : R.MesUnif (Z + Y) z) {t : ℝ≥0} (htzCore : t ≤ R.logLeRk2 z) (hrtCore : 2 ≤ r * t) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i))))
    (hb : R.MatDer Y) :
    dist (W.ν (.inf u) (r • W.toLocalGeometry.elimAux_26 o t (Z + Y))) (W.ν (.inf u) (r • W.toLocalGeometry.elimAux_26 o t Z)) ≤
      (4 * (o : ℕ) + 6) * √W.toLocalGeometry.z2A := by
  have pos := hu.2.2 u rfl
  obtain ⟨ρ, hρ⟩ := Nat.exists_eq_add_of_le' (Nat.le_floor (n := 2) (a := (r * t : ℝ)) (by exact_mod_cast hrtCore))
  have low : (ρ : ℝ) + 2 ≤ r * t := by exact_mod_cast hρ ▸ Nat.floor_le (by positivity : (0 : ℝ) ≤ r * t)
  have up : (r : ℝ) * t < ρ + 3 := by
    have := Nat.lt_floor_add_one (r * t : ℝ)
    rw [hρ] at this
    push_cast at this
    linarith
  have depth : (ρ + 1) * (valSr.inf u).depth R < R.logLeRk2 z := by
    calc (ρ + 1) * (valSr.inf u).depth R < r * t * (valSr.inf u).depth R := by gcongr; linarith
      _ = t := by rw [mul_right_comm, hd, one_mul]
      _ ≤ R.logLeRk2 z := htzCore
  have step := W.distLeMul_78 hn hu pos o hZImpl depth hY hi hb
  rw [valSr.finInf, one_pow, one_smul] at step
  have opTgt : ∀ {X}, R.MesUnif X z → dist (W.ν (.inf u) (r • W.toLocalGeometry.elimAux_26 o t X))
      (W.ν (.inf u) (W.toLocalGeometry.elimAux_26 o ρ X)) ≤ 3 * √W.toLocalGeometry.z2A := fun {X} hX => by
    refine (W.hDistBound _ _ _ hu).trans ?_
    rw [← W.toLocalGeometry.mulEq_332 hX, ← mul_one (r * t), ← mul_one (ρ : ℝ≥0), W.toLocalGeometry.mulEq_332 hX,
      W.toLocalGeometry.mulEq_332 hX ρ, MetricCone.distEq_41]
    refine mul_le_mul (abs_le.2 ⟨?_, ?_⟩) (by simpa using W.toLocalGeometry.mulBoundAux_40 hX 1) dist_nonneg (by norm_num) <;>
      push_cast <;> linarith
  have sum := dist_triangle4_right (W.ν (.inf u) (r • W.toLocalGeometry.elimAux_26 o t (Z + Y)))
    (W.ν (.inf u) (r • W.toLocalGeometry.elimAux_26 o t Z)) (W.ν (.inf u) (W.toLocalGeometry.elimAux_26 o ρ (Z + Y)))
    (W.ν (.inf u) (W.toLocalGeometry.elimAux_26 o ρ Z))
  rw [dist_comm] at step
  linarith [opTgt hZImpl, opTgt hZ']
/-- 清分母后证明和式恒等式。 -/
theorem infEq_2 (hn : 0 < R.n) (hs : W.toLocalGeometry.UFRep) {u : ℕ → ℕ} (hu : (valSr.inf u).SrLam R)
    (hd : (valSr.inf u).depth R = 1) (o : Fin R.n) {Z Y : smVarieties} {z} (hZImpl : R.MesUnif Z z) {t : ℝ≥0} (ht : 0 < t)
    (htzCore : t ≤ R.logLeRk2 z) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i))))
    (hb : R.MatDer Y) :
    W.ν (.inf u) (W.toLocalGeometry.elimAux_26 o t (Z + Y)) = W.ν (.inf u) (W.toLocalGeometry.elimAux_26 o t Z) := by
  have ht' : (0 : ℝ) < t := ht
  have hZ' := AsymptoticsMeasureRealNonneg.indMono hZImpl (ht'.trans_le htzCore) hY hi hb
  have norm : radius (W.toLocalGeometry.elimAux_26 o t (Z + Y)) = radius (W.toLocalGeometry.elimAux_26 o t Z) := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, W.toLocalGeometry.powEq_73 hZ', W.toLocalGeometry.powEq_73 hZImpl]
  refine W.toLocalGeometry.distLeAntisymmEq hu norm ?_
  rw [← norm]
  set x := W.toLocalGeometry.elimAux_26 o t (Z + Y) with hx
  set C := (4 * (o : ℕ) + 6) * √W.toLocalGeometry.z2A with hC
  refine AsymptoticsMeasureRealNonneg.xLeY_5 (t / 2 * (radius x * C)) fun ε pos le => ?_
  have pos' : (0 : ℝ) < ε := pos
  obtain ⟨v, hvAux, natBd⟩ := AsymptoticsMeasureRealNonneg.valEqS (R := R) (s := ε * t / 2) (by positivity)
  set r : ℝ≥0 := 2 / (ε * t) with hr
  have inv : r * (valSr.inf v).depth R = 1 := by
    rw [natBd, hr]
    push_cast
    field_simp
  have largeAux : 2 ≤ r * t := by
    rw [hr, div_mul_eq_mul_div, mul_div_mul_right _ _ ht.ne', le_div_iff₀ pos]
    exact mul_le_of_le_one_right zero_le_two le
  have opTgt := W.distLeAdd_43 hn hvAux inv o hZImpl hZ' htzCore largeAux hY hi hb
  have evalBd := W.toLocalGeometry.lamLeDist hvAux x (W.ν _ (r • x)) (W.ν _ (r • W.toLocalGeometry.elimAux_26 o t Z))
  rw [W.toLocalGeometry.powEq_77 hvAux] at evalBd
  have low : r * radius x ^ 2 - radius x * C ≤ W.limTop _ x (W.ν (.inf v) (r • W.toLocalGeometry.elimAux_26 o t Z)) := by
    linarith [mul_le_mul_of_nonneg_left opTgt (dist_nonneg : 0 ≤ radius x)]
  have scale := hs v u r 1 x (W.toLocalGeometry.elimAux_26 o t Z) hvAux hu (by rw [inv, hd, mul_one, NNReal.coe_one])
  have optionEquivLeftNeAeval := mul_le_mul_of_nonneg_left low (hvAux.2.2 v rfl).le
  rw [scale, hd, one_mul, one_smul, mul_sub, ← mul_assoc, mul_comm _ (r : ℝ), inv, natBd] at optionEquivLeftNeAeval
  linarith
/-- 由线性关系推出系数恒等式。 -/
theorem finEq_3 {u : ℕ → ℕ} (hu : (valSr.fin u).SrLam R) (hd : 0 < (valSr.fin u).depth R) {o : Fin R.n} (ho : (o : ℕ) = 0)
    {Z Y : smVarieties} {z} (hZImpl : R.MesUnif Z z) (hz : 2 * (valSr.fin u).depth R < R.logLeRk2 z) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i))))
    (hb : R.MatDer Y) :
    W.ν (.fin u) (W.toLocalGeometry.elimAux_26 o 1 (Z + coeffEqSupp u • Y)) = W.ν (.fin u) (W.toLocalGeometry.elimAux_26 o 1 Z) := by
  have step := W.distLeMul_78 o.pos hu hd o hZImpl (ρ := 1) (by push_cast; linarith) hY hi hb
  rw [ho, valSr.finInf, pow_one, Nat.cast_one, Nat.cast_zero, mul_zero, zero_mul] at step
  exact (dist_le_zero.1 step).symm
end DistGtValRingFilterDepth
end APF.Ultralimits
end

/- P.M87873 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
variable {M : FMS.{0} ℚ} {a c : ℕ}
/-- 改写后证明RMA.radius的上界。 -/
private theorem lowPowBoundLe (hM : M.mass = 1) {z : M.F} {ρ : ℕ} (h : BinFm.IntStep z ρ) : RMA.radius z ≤ ρ := by
  obtain ⟨-, low, high⟩ := suppMonomialIff.2 h
  have sq := L2F.powBd60 low high
  rw [show APF.totalRank (M.Sub Unit) = 1 from hM, mul_one] at sq
  exact (pow_le_pow_iff_left₀ (valNN z) (Nat.cast_nonneg ρ) two_ne_zero).1 sq
/-- 由det构造castEqV。 -/
def castEqV (ha : 0 < a) (hac : a < c) (z : Fin 4 → M.F) (ρ : Fin 4 → ℕ) (h : ∀ v, BinFm.IntStep (z v) (ρ v)) :
    BinFm.Data M 4 where
  g := ![!![1, 0; 0, 1], !![-1, 1; 1, 0], !![0, 1; 1, 0], !![(c : ℚ), -(a : ℚ); 0, 1]]
  det v := by fin_cases v <;> simp [Matrix.det_fin_two, (ha.trans hac).ne']
  pairwise_point_ne v w h := by
    fin_cases v <;> fin_cases w <;> simp [ha.ne', hac.ne, hac.ne', (ha.trans hac).ne', @eq_comm ℚ 0] at h ⊢
  z := z
  R := ρ
  int := h
variable (ha : 0 < a) (hac : a < c)
/-- 逐点验证castEqV恒等式。 -/
theorem finCasesGt_3 (z : Fin 4 → M.F) (ρ h) : (fun v => (castEqV ha hac z ρ h).g v 0) =
    ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]] := by
  funext v
  fin_cases v <;> rfl
/-- 化简后证明castEqV。 -/
theorem finCasesSupportMonomial (z : Fin 4 → M.F) (ρ h) : (castEqV ha hac z ρ h).saMvP (1, -1) := by
  refine ⟨by simp, fun v => ?_⟩
  have : (0 : ℚ) < c + a := by positivity
  fin_cases v <;> simp [BinFm.Data.degNeEval, castEqV, this.ne']
/-- 逐点验证RMA.radius的上界。 -/
theorem onePointBound (hM : M.mass = 1) {z₀ z₁ existsEqNegOfNatSmul y : M.F} (ρ) (h : ∀ v, BinFm.IntStep (![z₀, z₁, existsEqNegOfNatSmul, y] v) (ρ v)) :
    RMA.radius ((castEqV ha hac _ ρ h).rHBd (1, -1)) ≤
      RMA.radius (suppMonomialD3 hM (onePt2 ℚ) ![z₀, z₁, existsEqNegOfNatSmul] (0, 1)) + RMA.radius y := by
  have p0 : ((1, -1) : ℚ × ℚ) ≠ 0 := by simp
  have rangeInt : ∀ v : Fin 3, BinFm.IntStep (![z₀, z₁, existsEqNegOfNatSmul] v) (ρ v.castSucc) := fun v => by
    fin_cases v
    exacts [h 0, h 1, h 2]
  have rev3 : ∀ v, BinFm.IntStep (![z₀, z₁, existsEqNegOfNatSmul, 0] v) (ρ v) := fun v => by
    fin_cases v
    exacts [h 0, h 1, h 2, BinFm.IntStep.aevalIff.mono (Nat.zero_le _)]
  obtain ⟨D, hg, hz, -⟩ := equivFinE (injectiveOnePoint (K := ℚ)) rangeInt
  have drop : (castEqV ha hac _ ρ rev3).saturatedFil.fiber (1, -1) = D.saturatedFil.fiber (1, -1) := by
    have e := BinFm.natAbs4 D (castEqV ha hac _ ρ rev3) Fin.castSuccEmb 0 (fun v => ?_) (fun v => ?_) (fun w hw => ?_)
      (1, -1) 1 one_ne_zero
    · simpa using e
    · refine ⟨![1, -1, 1] v, funext fun j => ?_⟩
      rw [hg]
      fin_cases v <;> fin_cases j <;> simp [castEqV, onePt2, BinFm.toZeroMat]
    · rw [hz]
      fin_cases v <;> simp [castEqV]
    · fin_cases w
      exacts [absurd ⟨0, rfl⟩ hw, absurd ⟨1, rfl⟩ hw, absurd ⟨2, rfl⟩ hw, rfl]
  have three : RMA.radius (D.saturatedFil.fiber (1, -1)) = RMA.radius (suppMonomialD3 hM (onePt2 ℚ) ![z₀, z₁, existsEqNegOfNatSmul] (0, 1)) := by
    have e : suppMonomialD3 hM (onePt2 ℚ) D.z (1, -1) = D.saturatedFil.fiber (1, -1) := suppMonomialEq hM D _ (fun v => ⟨1, by rw [hg, one_smul]⟩) p0
    rw [← e, hz]
    exact dataEqHsEq hM injectiveOnePoint (fun v => ⟨_, rangeInt v⟩) p0 (by simp)
  have evalBd := BinFm.distBd11 (castEqV ha hac _ ρ h) (castEqV ha hac _ ρ rev3) rfl (1, -1) p0
  rw [drop, BinFm.Data.stepVarEq _ (finCasesSupportMonomial ha hac _ ρ h)] at evalBd
  have sum : ∑ v, dist (![z₀, z₁, existsEqNegOfNatSmul, y] v) (![z₀, z₁, existsEqNegOfNatSmul, 0] v) = RMA.radius y := by
    simp [Fin.sum_univ_four, RMA.radius]
  rw [← three, add_comm, ← sum]
  exact (dist_triangle _ _ _).trans (add_le_add_left evalBd _)
/-- 化简后证明BinFm.IntStep。 -/
theorem supportMonomial_32 (z : Fin 4 → M.F) (ρ h) :
    BinFm.IntStep ((castEqV ha hac z ρ h).rHBd (1, -1)) (∑ v, ρ v) :=
  BinFm.Data.stepVarEq _ (finCasesSupportMonomial ha hac z ρ h) ▸ (castEqV ha hac z ρ h).oneInfty (by simp)
/-- 由线性关系推出所需的h'存在。 -/
theorem supportMonomialLeSupp {A : AGG} {d : ArakDeg A} {C : ℝ} (hubAux : d.SuppMonomialH C) {a b c : ℕ}
    (h : 0 < a ∧ a ≤ b ∧ a + b = c ∧ Nat.Coprime a b) {z₀ z₁ existsEqNegOfNatSmul y : A.M.F} {ρ₀ ρ₁ : ℕ} (hOneBound_25 : 1 ≤ ρ₀) (hSizeLePow : 1 ≤ ρ₁)
    (fin : ∀ v, A.IsFinGenerated (![z₀, z₁, existsEqNegOfNatSmul, y] v)) (int : ∀ v, BinFm.IntStep (![z₀, z₁, existsEqNegOfNatSmul, y] v) (![ρ₀, ρ₀, ρ₀, ρ₁] v))
    (ν : AGG.CharZeroInj A) : ∃ h' : A.M.F, A.IsFinGenerated h' ∧ BinFm.IntStep h' (3 * ρ₀ + ρ₁) ∧
      RMA.radius h'.negShift ≤ (3 * ρ₀ + ρ₁ : ℕ) ∧ ((∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)) →
      -d.suppLog ν y + A.mvP4 a y z₀ + A.mvP4 b y z₁ + A.mvP4 c y existsEqNegOfNatSmul + d.logBd16 y z₀ ρ₁ ρ₀ (c / a) ≤
        Real.log c * (RMA.radius y.negShift * (RMA.radius (suppMonomialD3 A.mass (onePt2 ℚ) ![z₀, z₁, existsEqNegOfNatSmul] (0, 1)) + RMA.radius y) +
          9 * ρ₁ ^ 2) + (d.suppLog ν z₀ + d.suppLog ν z₁ + d.suppLog ν existsEqNegOfNatSmul) - d.suppLog ν h' +
          C * (3 * ρ₀ + ρ₁ : ℕ) ^ 3 * Real.log (2 * (3 * ρ₀ + ρ₁ : ℕ))) := by
  obtain ⟨ha, hab, hc, isRelBind⟩ := h
  have hac : a < c := by omega
  have range : ∑ v, ![ρ₀, ρ₀, ρ₀, ρ₁] v = 3 * ρ₀ + ρ₁ := by simp [Fin.sum_univ_four]; ring
  have lab := range ▸ supportMonomial_32 ha hac _ _ int
  have negShift := L2F.rBd2 (L := A.M.Sub Unit) A.mass ((castEqV ha hac _ _ int).rHBd (1, -1))
  refine ⟨_, AGG.imSubset _ fin _, lab, negShift.trans (lowPowBoundLe A.mass lab), fun hν => ?_⟩
  have ub := hubAux a b c (castEqV ha hac _ _ int) ρ₀ ρ₁ ν ha hab hc isRelBind hOneBound_25 hSizeLePow fin rfl (finCasesGt_3 ha hac _ _ int) hν
  rw [show (castEqV ha hac _ _ int).sumR = 3 * ρ₀ + ρ₁ from range] at ub
  have norm := mul_le_mul_of_nonneg_left (negShift.trans (onePointBound ha hac A.mass _ int))
    (mul_nonneg (Real.log_natCast_nonneg c) (valNN y.negShift))
  refine ub.trans ?_
  change _ * RMA.radius y.negShift * _ + _ + (d.suppLog ν z₀ + d.suppLog ν z₁ + d.suppLog ν existsEqNegOfNatSmul) - _ + _ ≤ _
  linarith
end APF.Ultralimits
end
end

/- P.M07202 -/
/- 估计本原元与范数形式所需的参数。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open Ultralimits FramesWeights
/-- 定义zMembership_2的取值规则。 -/
def zMembership_2 (R : UFTopUnif) (τ : Fin 7 → ℝ≥0) : mat2 R.n → ℕ → ℝ
  | (β, false) => fun i => τ β.submatId * R.J i
  | (_, true) => R.logA17
variable {R : UFTopUnif} {τ : Fin 7 → ℝ≥0} {Z : mat2 R.n → smVarieties} {y : Pt unifOnA}
/-- 由exacts推出R.FilterLogCond等条件同时成立。 -/
private theorem depEq_51 (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (α : mat2 R.n) :
    R.FilterLogCond (zMembership_2 R τ α) ∧ R.logLeRk2 (zMembership_2 R τ α) = comapEqVal (fun β => τ β.submatId) 0 α := by
  obtain ⟨β, _ | _⟩ := α
  exacts [mulEqT (hτ β.submatId).1 (hτ β.submatId).2, logEqZero]
/-- 由hZImpl推出所需的Z存在。 -/
theorem existsMatrixDep (R : UFTopUnif) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) : ∃ Z, R.LocMeasureCond_2 Z (zMembership_2 R τ) := by
  obtain ⟨Z, hZImpl, -⟩ := UFTopUnif.elimGt_3 (Z := fun e : Empty => e.elim) (fun e => e.elim)
    fun α => (depEq_51 hτ α).1
  exact ⟨Z, hZImpl⟩
/-- 由UFTopUnif.cGt推出IntLog。 -/
theorem transLtGt (hτ : ∀ l, 0 < τ l) (y : Pt ℤ) : IntLog R τ fun l => (y l : unifOnA) := by
  refine fun l => ⟨UFTopUnif.cGt _, ?_⟩
  exact (UFTopUnif.limsupReal (tendstoGtLog_5 (y l))).trans_lt (hτ l)
/-- 由transLtGt推出IntLog。 -/
theorem depthAux_9 (hτ : ∀ l, 0 < τ l) : IntLog R τ 0 := transLtGt hτ 0
/-- 化简后证明R.LocMeasureCond_2。 -/
private theorem depAux_69 (hy : IntLog R τ y) {V : mat2 R.n → smVarieties} (h : R.LocMeasureCond_2 V (zMembership_2 R τ)) (β : InrD R.n) :
    R.LocMeasureCond_2 (MeasureRealNonnegMeasureRealMono.mvPDvdEval (β, false) (β, true) (y β.submatId) V) (zMembership_2 R τ) :=
  MeasureRealNonnegMeasureRealMono.updateAux h (by simp) (expBound_21 (tendstoGtLog_4 (hy β.submatId).1) (hy β.submatId).2)
/-- 由finrankEqDep_3推出R.LocMeasureCond_2。 -/
theorem finrankEqDep_2 (h : R.LocMeasureCond_2 Z (zMembership_2 R τ)) (hy : IntLog R τ y) : R.LocMeasureCond_2 (column y Z) (zMembership_2 R τ) :=
  finrankEqDep_3 (P := fun V => R.LocMeasureCond_2 V (zMembership_2 R τ)) h fun _ β hV => depAux_69 hy hV β
/-- 逐点验证R.FilterPrimesPrimes。 -/
theorem finrankEqGt_2 {E} (h : R.FilterPrimesPrimes Z E) : R.FilterPrimesPrimes (column y Z) fun p => column (rkBd p.1 ((p.2 : ℕ) ^ R.n) y) (E p) := by
  have := IdxDiscrete.fEqValueNonnegGt h (Z' := column y Z) (fun p => matrixAux_388 (rkBd p.1 ((p.2 : ℕ) ^ R.n) y))
    (Eventually.of_forall fun _ => surjectiveDep _) fun p ω => by
      funext ⟨β, b⟩
      cases b <;> simp [matrixAux_388, column, rkBd]
  convert this using 1
  funext p ⟨β, b⟩ ω
  cases b <;> rfl
variable {a b c : ℕ → ℕ} (W : DistGtValRingFilterDepth R a b c)
/-- 取该量为W.K (column y Z) (wt s t)。 -/
def existsFiniteDimensionalFinrank (Z : mat2 R.n → smVarieties) (y : Pt unifOnA) (s t : InrD R.n → ℝ≥0) : W.X := W.K (column y Z) (wt s t)
/-- 逐点定义submatrixEq_2。 -/
def submatrixEq_2 (τ : Fin 7 → ℝ≥0) (Z : mat2 R.n → smVarieties) (y : Pt unifOnA) : W.X := existsFiniteDimensionalFinrank W Z y (fun β => τ β.submatId) 0
variable {W} (hn : 0 < R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (h : R.LocMeasureCond_2 Z (zMembership_2 R τ)) (hy : IntLog R τ y)
include hn hτ h
section
include hy
/-- 改写后证明秩恒等式。 -/
theorem depEq_26 (s s' t t' : InrD R.n → ℝ≥0) : existsFiniteDimensionalFinrank W Z y (s + s') (t + t') = (APF.Ultralimits.MetricCone.box (existsFiniteDimensionalFinrank W Z y s t) (existsFiniteDimensionalFinrank W Z y s' t')) := by
  rw [existsFiniteDimensionalFinrank, depAux_22, W.toLocalGeometry.addEq_24 (.famAux_2 (finrankEqDep_2 h hy)), existsFiniteDimensionalFinrank, existsFiniteDimensionalFinrank]
/-- 改写后证明秩恒等式。 -/
theorem depEq_24 (ξ : ℝ≥0) (s t : InrD R.n → ℝ≥0) : existsFiniteDimensionalFinrank W Z y (ξ • s) (ξ • t) = ξ • existsFiniteDimensionalFinrank W Z y s t := by
  rw [existsFiniteDimensionalFinrank, depAux_36, W.toLocalGeometry.combEqFamEq (.famAux_2 (finrankEqDep_2 h hy)), existsFiniteDimensionalFinrank]
/-- 改写后证明秩恒等式。 -/
theorem depIff_2 {s t : InrD R.n → ℝ≥0} : existsFiniteDimensionalFinrank W Z y s t = 0 ↔ s = 0 ∧ t = 0 := by
  rw [← depAux_38 hn]
  refine ⟨aEqZero_7 W.toLocalGeometry (.famAux_2 (finrankEqDep_2 h hy)), fun e => ?_⟩
  rw [existsFiniteDimensionalFinrank, e, W.toLocalGeometry.valueEqZero_197 (.famAux_2 (finrankEqDep_2 h hy))]
/-- 改写后证明秩恒等式。 -/
theorem depEq_20 {s t : InrD R.n → ℝ≥0} (hst : ∀ β, s β ≤ t β ∨ y β.submatId = 0) : existsFiniteDimensionalFinrank W Z y s t = existsFiniteDimensionalFinrank W Z 0 s t := by
  rw [existsFiniteDimensionalFinrank, existsFiniteDimensionalFinrank, zEq_14]
  refine (finrankEqDep_3 (P := fun V => R.LocMeasureCond_2 V (zMembership_2 R τ) ∧ W.K V (wt s t) = W.K Z (wt s t)) ⟨h, rfl⟩
    fun V β ⟨hV, e⟩ => ⟨depAux_69 hy hV β, ?_⟩).2
  rw [← e, MeasureRealNonnegMeasureRealMono.mvPDvdEval]
  rcases hst β with le | zero
  · have size := (depAux_69 hy hV β).addGtLog (β, false)
    rw [MeasureRealNonnegMeasureRealMono.mvPDvdEval, Function.update_self] at size
    have := W.updateEq_2 V (β, false) (β, true) 1 (y β.submatId) (wt s t) (by simp) (LocalGeometry.GradedFam.famAux_2 hV).1 hV.cardCompTendsto
      (UFTopUnif.cGt 1) (hy β.submatId).1 (by simp) ⟨_, by rwa [one_smul]⟩ fun l => by
        simpa only [depEqElim hn, depEqElim_2 hn] using exactsLeRflLe_2 _ le l
    rwa [one_smul] at this
  · rw [zero, zero_smul, add_zero, Function.update_eq_self]
/-- 改写后证明秩恒等式。 -/
theorem depEq_21 (s t : InrD R.n → ℝ≥0) : W.D (existsFiniteDimensionalFinrank W Z y s t) = cPair (existsFiniteDimensionalFinrank W Z y s t) (submatrixEq_2 W τ Z y) := by
  rw [submatrixEq_2, existsFiniteDimensionalFinrank, existsFiniteDimensionalFinrank, depAux_40 hn (fun β => τ β.submatId) 0]
  refine W.matrixEq_245 hn (finrankEqDep_2 h hy) _ (fun α => (depEq_51 hτ α).2.symm) fun α j hj => .inl ?_
  rw [depAux_40 hn]
  exact ite_eq_right hj.ne'
/-- 改写后证明秩为零。 -/
theorem depEqZero_5 (s t : InrD R.n → ℝ≥0) : cPair (existsFiniteDimensionalFinrank W Z y s 0) (existsFiniteDimensionalFinrank W Z y 0 t) = 0 := by
  rw [existsFiniteDimensionalFinrank, existsFiniteDimensionalFinrank, W.toLocalGeometry.matrixEqMin (.famAux_2 (finrankEqDep_2 h hy))]
  refine Finset.sum_eq_zero fun ⟨β, b⟩ _ => ?_
  cases b <;> simp [wt]
/-- 改写后证明Top。 -/
theorem topDep {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) (hd : 𝔭.depth R = 1) : W.toLocalGeometry.Top 𝔭 (submatrixEq_2 W τ Z y) := by
  let e : InrD R.n ↪ mat2 R.n := ⟨fun β => (β, false), fun _ _ e => congrArg Prod.fst e⟩
  have evalEqZero_3 := LocalGeometry.GradedFam.famAux_2 (finrankEqDep_2 h hy)
  have off : ∀ p, p.1 ∉ Set.range e → wt (fun β => τ β.submatId) 0 p = 0 := by
    rintro ⟨⟨β, _ | _⟩, j⟩ hp
    · exact absurd ⟨β, rfl⟩ hp
    · simp [wt]
  rw [submatrixEq_2, existsFiniteDimensionalFinrank, W.locLamGt _ e _ evalEqZero_3.1 evalEqZero_3.2 off, depAux_40 hn]
  exact W.topAux_21 hn hWeightedHomogeneousComponent hd ((finrankEqDep_2 h hy).comp e) (valIdL hn) (t := fun β => τ β.submatId)
    fun β => ⟨(hτ β.submatId).1, (depEq_51 hτ (β, false)).2.symm⟩
omit hτ in
/-- 由matrixPos_3推出SmMat3。 -/
theorem depAux_44 {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) (s s' t t' : InrD R.n → ℝ≥0) :
    W.toLocalGeometry.SmMat3 𝔭 (existsFiniteDimensionalFinrank W Z y s t) (existsFiniteDimensionalFinrank W Z y s' t') :=
  W.toLocalGeometry.matrixPos_3 hWeightedHomogeneousComponent (.famAux_2 (finrankEqDep_2 h hy))
    (W.univAux_4 hn hWeightedHomogeneousComponent hd _ _ (finrankEqDep_2 h hy) fun _ => trivial) _ _
/-- 改写后证明秩恒等式。 -/
theorem finEq_2 {u : ℕ → ℕ} (hu : (valSr.fin u).SrLam R) (hd : 0 < (valSr.fin u).depth R)
    (h2 : 2 * (valSr.fin u).depth R < τ 6) (e : y 6 = coeffEqSupp u) {s : InrD R.n → ℝ≥0}
    (hs : ∀ β, s β = if InrD.submatId β = 6 then 1 else 0) :
    W.ν (.fin u) (existsFiniteDimensionalFinrank W Z y s 0) = W.ν (.fin u) (existsFiniteDimensionalFinrank W Z 0 s 0) := by
  have small : R.MatDer (Z (none, true)) := by simpa using filterUpwardsExpBound (h.addGtLog (none, true)) 1
  have indep := prodGt_11 h (α := (none, false)) (γ := (none, true)) (by simp) 1
  rw [one_smul] at indep
  have := W.finEq_3 hu hd (o := valIdL hn none) rfl (h.addGtLog (none, false))
    (h2.trans_eq (depEq_51 hτ (none, false)).2.symm) (h.1 (none, true)) indep small
  rw [existsFiniteDimensionalFinrank, existsFiniteDimensionalFinrank, zEq_14, elimEq_20 hn hs, W.toLocalGeometry.iteEqRightIteEqLeftGt (.famAux_2 (finrankEqDep_2 h hy)),
    W.toLocalGeometry.iteEqRightIteEqLeftGt (.famAux_2 h)]
  rw [← e] at this
  exact this
end
/-- 改写后证明W.ν恒等式。 -/
theorem infEq_5 (hs : W.toLocalGeometry.UFRep) {u : ℕ → ℕ} (hu : (valSr.inf u).SrLam R) (hd : (valSr.inf u).depth R = 1)
    (y : Pt ℤ) : W.ν (.inf u) (submatrixEq_2 W τ Z fun l => (y l : unifOnA)) = W.ν (.inf u) (submatrixEq_2 W τ Z 0) := by
  have hy := transLtGt (R := R) (fun l => (hτ l).1) y
  rw [submatrixEq_2, submatrixEq_2, existsFiniteDimensionalFinrank, existsFiniteDimensionalFinrank, zEq_14]
  set w := wt (fun β : InrD R.n => τ β.submatId) 0 with hw
  refine (finrankEqDep_3 (P := fun V => R.LocMeasureCond_2 V (zMembership_2 R τ) ∧ W.ν (.inf u) (W.K V w) = W.ν (.inf u) (W.K Z w))
    ⟨h, rfl⟩ fun V β ⟨hV, e⟩ => ⟨depAux_69 hy hV β, ?_⟩).2
  have one := W.infEq_2 hn hs hu hd (valIdL hn β) (hV.addGtLog (β, false)) (hτ β.submatId).1
    (depEq_51 hτ (β, false)).2.ge (fun i => (hV.1 (β, true) i).comp (y β.submatId * ·))
    (prodGt_11 hV (γ := (β, true)) (by simp) (y β.submatId)) (filterUpwardsExpBound (hV.addGtLog (β, true)) _)
  have all := W.toLocalGeometry.distLePow_8 hu (W.univAux_4 hn hu (hd ▸ one_pos)) (fun _ => trivial) (β, false) hV
    (depAux_69 hy hV β) w (depEqElim hn _ _ β) (dist_eq_zero.2 one.symm).le
  rw [← e, eq_comm, MeasureRealNonnegMeasureRealMono.mvPDvdEval]
  simpa using all
end APF.PPM
end
end

/- P.M61670 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open APF APF.Ultralimits
open APF.PPM.FramesWeights (tendstoGtLog_4 tendstoGtLog_5 expBound_21 logEqZero
  mulEqT
  prodGt_11 filterUpwardsExpBound)
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
/-- 定义matrixDep_10的取值规则。 -/
def matrixDep_10 (R : UFTopUnif) (τ : ι → ℝ≥0) : mat2 dep → ℕ → ℝ
  | (β, false) => fun i => τ (InrD.submatId β) * R.J i
  | (_, true) => R.logA17
variable {dep} {R : UFTopUnif} {τ : ι → ℝ≥0} {Z : mat2 dep → smVarieties} {y : ι → unifOnA}
variable {a b c : ℕ → ℕ} (W : DistGtValRingFilterDepth R a b c)
variable {W} (hn : 0 < R.n) (hd : ∀ l, dep l ≤ R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2)
  (h : R.LocMeasureCond_2 Z (matrixDep_10 dep R τ))
  (hy : NatAbsMin R τ y)
include hn hd hτ h
end Arithmetic.G
end
end
