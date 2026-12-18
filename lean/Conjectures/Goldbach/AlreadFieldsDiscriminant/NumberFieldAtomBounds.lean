import Conjectures.Goldbach.AlreadFieldsDiscriminant.Ultralimits2
import Conjectures.Goldbach.AlreadFieldsDiscriminant.GeneralPosition
import Conjectures.Goldbach.AlreadFieldsDiscriminant.RandomIntegerVariables2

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

/- P.M22662 -/
/- 控制素数集上剩余映射的累计误差。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
omit [Fact p.Prime] [NeZero p] in
/-- 由多项式不等式推出所需的c存在。 -/
theorem addLeCard_6 {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (hNeA : α ≠ γ) (a : σ × Fin n → ℝ≥0)
    (ha : SubMem (fun j => a (α, j)) fun j => a (γ, j)) (k : ℕ) : ∃ c : ℝ,
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (η : ℝ) (Λ : Finset ℝ) (𝒥 : ResGeo.ExpSr W n η Λ) (l : ℝ),
      𝒥.SmMod2 → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ ResGeo.hiEnd η x ≤ l) → 2 * k + 8 ≤ p →
      Ar5 (limNe 𝒥) (∑ x ∈ Λ, ResGeo.lo η x ^ 2 * ResGeo.winMass η) α γ a k
        (η * (n * ∑ x ∈ Λ, ResGeo.lo η x ^ 2 * ResGeo.winMass η) + c * (Λ.card + 1) ^ 2 * l ^ 2 / p) := by
  obtain ⟨b, c, hc, hb, hENNRealGt, parts⟩ := CombToNNRealThry.cardBdE3 hNeA ha
  refine ⟨2 * n * k * (2 + 2 * n + n * ∑ q, a q), fun p _ _ W η Λ 𝒥 l hK hη existsCongr hl hp E N β χ s hE hN hβ hs => ?_⟩
  have dep : ∀ (l : Λ) m, subMemL (fun j => CombToNNRealThry.cardBd η Λ a (α, l, j)) (m + 1) ≤
      subMemL (fun j => CombToNNRealThry.cardBd η Λ a (γ, l, j)) m := fun l m => by
    rw [CombToNNRealThry.subMem5, CombToNNRealThry.subMem5]
    exact mul_le_mul_left (ha m).2.2 _
  have label : ∀ v, limNe 𝒥 (Function.update E α fun ω => E α ω + N v * E γ ω) a =
      𝒥.comb (CombToNNRealThry.evNIdl E α γ (zMod32 (N v))) (CombToNNRealThry.cardBd η Λ a) := fun v => by
    obtain ⟨χ', h⟩ := CombToNNRealThry.zMod34 (N v)
    simpa only [one_mul, CombToNNRealThry.expEqPoly] using CombToNNRealThry.comb3 hE hNeA 𝒥 isUnit_one h dep
  obtain ⟨χ', hχ⟩ := CombToNNRealThry.exliftA hs
  simp only [label]
  rw [CombToNNRealThry.expEqPoly, CombToNNRealThry.expEqPoly, CombToNNRealThry.comb3 hE hNeA 𝒥 hβ hχ dep, CombToNNRealThry.comb4 𝒥 hE, hENNRealGt,
    CombToNNRealThry.evalIdEqUniv hN fun t => 𝒥.comb (CombToNNRealThry.evNIdl E α γ t) (CombToNNRealThry.cardBd η Λ a)]
  have card : (Finset.univ.map ⟨_, hN⟩).card = k := by simp
  have main := CombToNNRealThry.sumEqCard 𝒥 hE hNeA hK hη existsCongr hl (b := CombToNNRealThry.cardBd η Λ b)
    (fun l m => by simp only [CombToNNRealThry.completionE, CombToNNRealThry.subMem5, hb, sub_self]) hc (parts η Λ) (card.symm ▸ hp) s
  have size := (CombToNNRealThry.sumBd29 (Finset.univ.map ⟨_, hN⟩) _ s).trans (Finset.sum_le_card_nsmul _ _ _ fun t _ =>
    CombToNNRealThry.combLeCard 𝒥 (CombToNNRealThry.zInfty hE hNeA t) hη existsCongr hl a)
  rw [card] at main size
  refine le_trans ?_ main
  have hκ : 0 ≤ ∑ x ∈ Λ, ResGeo.lo η x ^ 2 * ResGeo.winMass η :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (CombToNNRealThry.valNonneg31 hη existsCongr)
  have hsum : (∑ j, c j : ℝ) ≤ n := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (c j : ℝ)) 1 fun j _ => hc j
  have err := CombToNNRealThry.numNonneg (n := n) (k := k) (S := ∑ q, a q) (p := p) (by positivity)
    (CombToNNRealThry.cardNonneg hη existsCongr hl) (size.trans_eq (nsmul_eq_mul _ _))
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hsum (mul_nonneg hη.le hκ)]
end APF.Ultralimits
end
end

/- P.M36861 -/
/- 控制素数集上剩余映射的累计误差。 -/
section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.BddDeg
open UFTopUnif
variable {A : AGG} {d : ArakDeg A} {R : UFTopUnif} {b C : ℕ} {Λ : ℝ → Finset ℝ}
  {ζ : ℝ → ∀ P : Nat.Primes, BotCases (p := P) (A.res P) R.n} {κ : ℝ}
/-- 由eventually推出R.J。 -/
theorem filter3 {q : ℝ → Prop} (h : ∀ᶠ J in atTop, q J) : ∀ᶠ i in (R.U : Filter ℕ), q (R.J i) := tendstoFilter.eventually h
/-- 沿滤子验证幂的上界。 -/
theorem powBoundAux_316 :
    ∀ᶠ p in R.filterPrimes, R.J p.1 ^ 10 ≤ ((p.2 : ℕ) : ℝ) ∧ ((p.2 : ℕ) : ℝ) ≤ 2 * R.J p.1 ^ 10 := by
  rw [R.filterPrimesIffPrime]
  filter_upwards [R.aMembershipEventuallyMem, R.tendstoFilter_4.eventually (filter3 (eventually_ge_atTop 1))] with p h hJA _
  exact ⟨(R.prLePow h hJA).2.1, (R.prLePow h hJA).2.2.1⟩
/-- 沿滤子验证R.J的上界。 -/
theorem filterPrimes_6 : ∀ᶠ p in R.filterPrimes, R.J p.1 ≤ ((p.2 : ℕ) : ℝ) := by
  filter_upwards [powBoundAux_316, R.tendstoFilterPrimes.eventually (filter3 (eventually_ge_atTop 1))] with p h hJA
  exact (le_self_pow₀ hJA (by norm_num)).trans h.1
/-- 沿滤子验证SmOnePt。 -/
theorem filterPrimesSubringMembership (hT : ∀ᶠ J in atTop, PrimesResErr d b C J (Λ J) (ζ J)) : ∀ᶠ p in R.filterPrimes,
    SmOnePt (ζ (R.J p.1) p.2) (zilberHeights (R.J p.1) (Λ (R.J p.1))) (srMem3 (R.J p.1) (Λ (R.J p.1))) (lePrimes b (R.J p.1)) := by
  filter_upwards [powBoundAux_316, R.tendstoFilterPrimes.eventually (filter3 hT)] with p window h
  obtain ⟨𝒥, hζ, -⟩ := h.matNeZero
  have := sumMem5 (𝒥 p.2 window.1 window.2) (lePrimes b (R.J p.1)) (valNonneg19 h.largeAux)
    fun x hx => ⟨(h.mem x hx).1, (h.mem x hx).2.trans logBd17⟩
  rwa [← (hζ p.2 window.1 window.2).2] at this
/-- 由多项式不等式推出基数的上界。 -/
theorem subringMembershipLePow (hT : ∀ᶠ J in atTop, PrimesResErr d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => zilberHeights J (Λ J) / (lePrimes b J : ℝ) ^ 2) atTop (𝓝 κ)) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in atTop, ∀ P : ℝ, J ≤ P → srMem J * (R.n * zilberHeights J (Λ J)) + c * ((Λ J).card + 1) ^ 2 * (lePrimes b J : ℝ) ^ 2 / P ≤
      ε * (lePrimes b J : ℝ) ^ 2 := by
  have small := (tendstoSubringMembership.mul (hκ.const_mul (R.n : ℝ))).add ((tendstoGtLog_17 6).const_mul |c|)
  rw [zero_mul, mul_zero, add_zero] at small
  filter_upwards [hT, small.eventually_le_const hε, eventually_gt_atTop 0] with J h le hJA P hP
  have lam := oneLePowLogBoundLe (b := b) h.largeAux
  have ht := h.largeAux
  have card : ((Λ J).card + 1 : ℝ) ≤ Real.log J ^ 3 := by nlinarith [h.card]
  have second : c * ((Λ J).card + 1) ^ 2 / P ≤ |c| * (Real.log J ^ 6 / J) := by
    rw [mul_div_assoc, show 6 = 3 * 2 from rfl, pow_mul]
    refine (mul_le_mul_of_nonneg_right (le_abs_self c) (div_nonneg (sq_nonneg _) (hJA.le.trans hP))).trans ?_
    gcongr
  rw [← div_le_iff₀ (by positivity), add_div, mul_div_assoc, mul_div_assoc, div_right_comm,
    mul_div_cancel_right₀ _ (by positivity)]
  linarith
/-- 沿滤子验证Ar5。 -/
theorem filterPrimes_5 (hT : ∀ᶠ J in atTop, PrimesResErr d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => zilberHeights J (Λ J) / (lePrimes b J : ℝ) ^ 2) atTop (𝓝 κ))
    {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n → ℝ≥0} (k : ℕ) {ε : ℝ} (hNeA : α ≠ γ)
    (ha : SubMem (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) : ∀ᶠ p in R.filterPrimes,
      Ar5 (ζ (R.J p.1) p.2) (zilberHeights (R.J p.1) (Λ (R.J p.1))) α γ a k (ε * (lePrimes b (R.J p.1) : ℝ) ^ 2) := by
  obtain ⟨c, hc⟩ := addLeCard_6 hNeA a ha k
  filter_upwards [powBoundAux_316, filterPrimes_6, R.tendstoFilterPrimes.eventually (filter3 (hT.and ((subringMembershipLePow hT hκ c hε).and
    (eventually_ge_atTop ((2 * k + 8 : ℕ) : ℝ)))))] with p window hP ⟨h, err, hk⟩
  obtain ⟨𝒥, hζ, -⟩ := h.matNeZero
  have main := hc p.2 _ _ _ (𝒥 p.2 window.1 window.2) (lePrimes b (R.J p.1)) (hζ _ _ _).1 (valNonneg19 h.largeAux).1
    (valNonneg19 h.largeAux).2 (fun x hx => ⟨(h.mem x hx).1, (h.mem x hx).2.trans logBd17⟩) (Nat.cast_le.1 (hk.trans hP))
  rw [← (hζ p.2 window.1 window.2).2] at main
  intro E N β χ s hE hN hβ hs
  exact le_trans (sub_le_sub_left (err _ hP) _) (main E N β χ s hE hN hβ hs)
/-- 由线性关系推出所需的E存在。 -/
theorem zModLePow_3 {z : ℕ → ℝ} (hz : R.FilterLogCond z) :
    ∃ E : ∀ p : ℕ × Nat.Primes, Unit → MSS → ZMod ((p.2 : ℕ) ^ R.n), (∀ p, LocU fun ω α => E p α ω) ∧
      ∀ᶠ p in R.filterPrimes, (eventProb fun ω => ∃ α, E p α ω ≠ (ResGeo.sm60 (z p.1) 0 ω : ZMod _)) ≤ (R.J p.1)⁻¹ ^ 4 := by
  choose E valE2 hE using fun p : ℕ × Nat.Primes => zLeExp (z p.1) ((p.2 : ℕ) ^ R.n)
  refine ⟨E, valE2, ?_⟩
  have power : ∀ᶠ p in R.filterPrimes, R.J p.1 * (((p.2 : ℕ) ^ (R.n + 1) : ℕ) : ℝ) ≤ Real.exp (R.logA17 p.1) :=
    IdxDiscrete.powLeExp_9 (R := { R with n := R.n + 1 })
  filter_upwards [power, powBoundAux_316, R.tendstoFilterPrimes.eventually (hz.1.and (hz.valNonneg3.and
    (filter3 (eventually_ge_atTop 2))))] with p hp window ⟨low, h₀, hJA⟩
  refine (hE p h₀).trans ?_
  have four : R.J p.1 ^ 4 ≤ (p.2 : ℕ) := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans window.1
  rw [inv_pow, div_le_iff₀ (Real.exp_pos _), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (hp.trans (Real.exp_le_exp.2 low))
  push_cast
  rw [pow_succ _ R.n, mul_assoc]
  gcongr
/-- 沿滤子验证lePrimes恒等式。 -/
theorem fEq_30 {ι : Type} {l : Filter ι} {J f : ι → ℝ} (hJA : Tendsto J l atTop)
    (h : ∀ᶠ x in l, |f x| ≤ 10 * (Real.log (J x))⁻¹ * Real.log (J x) ^ b) :
    f =o[l] fun x => (lePrimes b (J x) : ℝ) := by
  refine .of_bound fun ε hε => ?_
  have small := (tendstoGtLog_14.comp hJA).const_mul 10
  rw [mul_zero] at small
  filter_upwards [h, small.eventually_le_const hε, hJA.eventually_ge_atTop 1] with x hx le one
  rw [Real.norm_natCast]
  exact hx.trans (mul_le_mul le logBd17 (pow_nonneg (Real.log_nonneg one) b) hε.le)
/-- 由线性关系推出幂的上界。 -/
theorem powBoundAux_789 {t : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) : t ^ 2 ≤ t⁻¹ * t ^ b := by
  rw [← div_eq_inv_mul, le_div_iff₀ (by linarith), ← pow_succ]
  exact pow_le_pow_right₀ (by linarith) hb
/-- 清分母后证明幂的上界。 -/
theorem powBoundAux_856 {t e : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) (he : e ≤ 1) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √e) ≤ 10 * t⁻¹ * t ^ b := by
  have t₀ : 0 < t := by linarith
  have root : t ^ 2 * √e ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 he) (sq_nonneg t)
  have inv : t ^ 2 * t⁻¹ ^ 5 ≤ t⁻¹ := by
    rw [show t ^ 2 * t⁻¹ ^ 5 = t⁻¹ ^ 3 by field_simp]
    exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
  linarith [powBoundAux_789 ht hb, mul_le_mul_of_nonneg_right inv (pow_pos t₀ b).le]
section Lift
variable {c : ℝ} {j : Fin R.n} {z : ℕ → ℝ} {L : smVarieties} {y : ℕ → A.M.F} {suppLeLog : ℕ → Finset ℕ} {err : ℕ → Nat.Primes → ℝ}
/-- 分情形证明所需的f存在。 -/
theorem matE54 {ι β : Type*} {l : Filter ι} {p q : ι → β → Prop} (elimEtaleLam : ∀ i, ∃ x, p i x)
    (h : ∀ᶠ i in l, ∃ x, p i x ∧ q i x) : ∃ f : ι → β, (∀ i, p i (f i)) ∧ ∀ᶠ i in l, q i (f i) := by
  have all : ∀ i, ∃ x, p i x ∧ ((∃ x, p i x ∧ q i x) → q i x) := fun i => by
    by_cases good : ∃ x, p i x ∧ q i x
    · exact good.imp fun _ hx => ⟨hx.1, fun _ => hx.2⟩
    · exact (elimEtaleLam i).imp fun _ hx => ⟨hx, fun h => absurd h good⟩
  choose f hp hq using all
  exact ⟨f, hp, h.mono hq⟩
/-- 由线性关系推出所需的y存在。 -/
theorem existsErrPrimes (hA : d.NumMap c) (hT : ∀ᶠ J in atTop, PrimesResErr d b C J (Λ J) (ζ J)) (hz : R.FilterLogCond z)
    (j : Fin R.n) : ∃ (y : ℕ → A.M.F) (suppLeLog : ℕ → Finset ℕ) (err : ℕ → Nat.Primes → ℝ),
      (∀ i, A.IsFinGenerated (y i) ∧ BinFm.IntStep (y i) ⌊Real.log (R.J i) ^ (b + 5)⌋₊) ∧ ∀ᶠ i in (R.U : Filter ℕ),
        PrimesSmErr d c b C (R.J i) (zilberHeights (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i) (ResGeo.sm60 (z i) 0) (y i) (suppLeLog i)
          (err i) := by
  obtain ⟨c', hc', high⟩ := hz.2
  obtain ⟨f, hf⟩ := matE54 (l := (R.U : Filter ℕ))
    (p := fun i (x : A.M.F × Finset ℕ × (Nat.Primes → ℝ)) => A.IsFinGenerated x.1 ∧ BinFm.IntStep x.1 ⌊Real.log (R.J i) ^ (b + 5)⌋₊)
    (q := fun i x => PrimesSmErr d c b C (R.J i) (zilberHeights (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i) (ResGeo.sm60 (z i) 0)
      x.1 x.2.1 x.2.2) (fun _ => ⟨(0, ∅, 0), .aevalIff, BinFm.IntStep.aevalIff.lam2 (Nat.zero_le _)⟩) (by
    filter_upwards [filter3 hT, hz.1, high, hz.valNonneg3, filter3 (eventually_ge_atTop 0),
      filter3 (Real.tendsto_log_atTop.eventually_ge_atTop C)] with i h low high h₀ hJA hC
    have above : C * Real.log (R.J i) ≤ z i := by
      rw [logA17, sq] at low
      exact (mul_le_mul_of_nonneg_right hC (by linarith [h.largeAux])).trans low
    obtain ⟨y, suppLeLog, err, hy⟩ := h.exErrLog hA j above
      (high.trans (mul_le_mul_of_nonneg_right hc'.le hJA)) (ResGeo.sm83 hJA h₀ 0)
    exact ⟨(y, suppLeLog, err), hy⟩)
  exact ⟨fun i => (f i).1, fun i => (f i).2.1, fun i => (f i).2.2, hf⟩
/-- 清分母后证明所需的g存在。 -/
theorem exceptionalLeHt (hc : 0 ≤ c) (hκ : Tendsto (fun J => zilberHeights J (Λ J) / (lePrimes b J : ℝ) ^ 2) atTop (𝓝 κ))
    (hz : R.FilterLogCond z) (h : ∀ᶠ i in (R.U : Filter ℕ), PrimesSmErr d c b C (R.J i) (zilberHeights (R.J i) (Λ (R.J i))) (ζ (R.J i)) j
      (z i) (L i) (y i) (suppLeLog i) (err i)) :
    ∃ g : ℕ → ℝ, Tendsto g (R.U : Filter ℕ) (𝓝 ((j + 1) * κ * R.logLeRk2 z)) ∧ ∀ᶠ i in (R.U : Filter ℕ),
      ∀ T : Finset Nat.Primes,
        d.D (y i) + ∑ P ∈ T, err i P * Real.log P ≤ g i * ((lePrimes b (R.J i) : ℝ) ^ 2 * R.J i) := by
  have factor : Tendsto (fun J : ℝ => 1 + 3 / √(Real.log J)) atTop (𝓝 (1 + 0)) :=
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)).const_add 1
  have main := (((factor.mul_const ((j : ℕ) + 1 : ℝ)).mul hκ).comp R.tendstoFilter).mul hz.tendstoGtTop5
  have powLeAdd := (((tendstoGtLog_17 (2 + b + C)).const_mul 2).add
    ((tendstoGtLog_17 (2 + (b + 5) * 2)).const_mul (4 * c))).comp R.tendstoFilter
  have both := main.add powLeAdd
  simp only [add_zero, mul_zero, one_mul] at both
  refine ⟨_, both, ?_⟩
  filter_upwards [h, filter3 (Real.tendsto_log_atTop.eventually_ge_atTop 3), filter3 (eventually_gt_atTop 0)]
    with i hi ht hJA T
  refine (hi.height T).trans ?_
  have lam := oneLePowLogBoundLe (b := b) ht
  simp only [Function.comp]
  set t := Real.log (R.J i)
  set l : ℝ := (lePrimes b (R.J i) : ℝ)
  have sumSm2 : 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) ≤
      2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) * l ^ 2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ lam)
  refine (add_le_add le_rfl sumSm2).trans_eq ?_
  field_simp
  ring
/-- 清分母后证明距离恒等式。 -/
theorem distEq_20 (hb : 3 ≤ b) (h : ∀ᶠ i in (R.U : Filter ℕ), PrimesSmErr d c b C (R.J i) (zilberHeights (R.J i) (Λ (R.J i)))
      (ζ (R.J i)) j (z i) (L i) (y i) (suppLeLog i) (err i))
    (polyMvP2 : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤ R.J i ^ 4)
    {E : ∀ p : ℕ × Nat.Primes, Unit → MSS → ZMod ((p.2 : ℕ) ^ R.n)} (valE2 : ∀ p, LocU fun ω α => E p α ω)
    (hat : ∀ᶠ p in R.filterPrimes, (eventProb fun ω => ∃ α, E p α ω ≠ (L p.1 ω : ZMod _)) ≤ (R.J p.1)⁻¹ ^ 4) :
    (fun p => dist (A.reduceFil p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.filterPrimes]
      fun p => (lePrimes b (R.J p.1) : ℝ) := by
  have share : Tendsto (fun i => 2 * (Real.log (R.J i))⁻¹ ^ 3) (R.U : Filter ℕ) (𝓝 0) := by
    simpa only [zero_pow three_ne_zero, mul_zero, Function.comp] using
      ((tendstoGtLog_14.comp R.tendstoFilter).pow 3).const_mul 2
  have good : ∀ᶠ p in R.filterPrimes, (p.2 : ℕ) ∉ suppLeLog p.1 :=
    R.filterPrimesIffPrime.2 ((R.tendstoIffSqueezeZeroNotMem suppLeLog _ share (h.mono fun i hi => hi.hCardLeLog)).mono fun _ hp _ => hp)
  refine fEq_30 (R.tendstoFilter.comp R.tendstoFilterPrimes) ?_
  filter_upwards [good, hat, powBoundAux_316, R.powBoundAux_58 err (h.mono fun i hi => hi.valueNonneg_13) polyMvP2,
    R.tendstoFilterPrimes.eventually (h.and (filter3 ((Real.tendsto_log_atTop.eventually_ge_atTop 3).and
      ((logLePow_6 (b + 5) one_pos).and (eventually_ge_atTop 8)))))]
    with p good hat window small ⟨sum, ht, range, hJA⟩
  rw [abs_of_nonneg dist_nonneg]
  refine (sum.red p.2 window.1 window.2 good _ (valE2 p) hat).trans (powBoundAux_856 ht hb ?_)
  rw [Real.rpow_one] at range
  calc 8 * Real.log (R.J p.1) ^ (b + 5) * err p.1 p.2 ≤ R.J p.1 * R.J p.1 * (1 / R.J p.1 ^ 2) := by
        have := sum.valueNonneg_13 p.2
        gcongr
    _ = 1 := by field_simp
/-- 由线性关系推出所需的L存在。 -/
theorem exliftA (hA : d.NumMap c) (hb : 3 ≤ b) (hT : ∀ᶠ J in atTop, PrimesResErr d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => zilberHeights J (Λ J) / (lePrimes b J : ℝ) ^ 2) atTop (𝓝 κ)) (hz : R.FilterLogCond z) (j : Fin R.n) :
    ∃ (L : smVarieties) (y : ℕ → A.M.F) (E : _), R.MesUnif L z ∧ IntLog d R (fun i => lePrimes b (R.J i)) y ∧
      ultralimit R.U (fun i => d.D (y i) / ((lePrimes b (R.J i) : ℝ) ^ 2 * R.J i)) ≤ (j + 1) * κ * R.logLeRk2 z ∧
      R.FilterPrimesPrimes (fun _ : Unit => L) E ∧
      (fun p => dist (A.reduceFil p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.filterPrimes]
        fun p => (lePrimes b (R.J p.1) : ℝ) := by
  have largeAux := filter3 (R := R) (Real.tendsto_log_atTop.eventually_ge_atTop 3)
  obtain ⟨y, suppLeLog, err, fin, sum⟩ := existsErrPrimes hA hT hz j
  obtain ⟨g, lim, bound⟩ := exceptionalLeHt hA.nonneg hκ hz sum
  set K := (j + 1) * κ * R.logLeRk2 z + 1
  have hK := lim.eventually_le_const (lt_add_one _)
  have pos : ∀ᶠ i in (R.U : Filter ℕ), 0 < (lePrimes b (R.J i) : ℝ) ^ 2 * R.J i := by
    filter_upwards [largeAux, filter3 (eventually_gt_atTop 0)] with i ht hJA
    exact mul_pos (pow_pos (one_pos.trans_le (oneLePowLogBoundLe ht)) 2) hJA
  have height : ∀ᶠ i in (R.U : Filter ℕ), d.D (y i) / ((lePrimes b (R.J i) : ℝ) ^ 2 * R.J i) ≤ g i := by
    filter_upwards [bound, pos] with i hi h₀
    simpa only [div_le_iff₀ h₀, Finset.sum_empty, add_zero] using hi ∅
  have hPowEqBy_674 : ∀ᶠ i in (R.U : Filter ℕ), |d.D (y i) / ((lePrimes b (R.J i) : ℝ) ^ 2 * R.J i)| ≤ K := by
    filter_upwards [height, hK, pos] with i hi le h₀
    exact (abs_of_nonneg (div_nonneg (d.valNonneg4 (fin i).1) h₀.le)).trans_le (hi.trans le)
  have polyMvP2 : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤ R.J i ^ 4 := by
    filter_upwards [bound, hK, pos, largeAux, filter3 (eventually_ge_atTop K), filter3 (eventually_ge_atTop 1),
      filter3 (logLePow_6 ((b + 1) * 2) one_pos)] with i hi le h₀ ht h₁ hJA lam T
    rw [Real.rpow_one, pow_mul] at lam
    have sq : (lePrimes b (R.J i) : ℝ) ^ 2 ≤ R.J i := (pow_le_pow_left₀ (Nat.cast_nonneg _) (logBound_87 ht) 2).trans lam
    calc ∑ P ∈ T, err i P * Real.log P ≤ g i * ((lePrimes b (R.J i) : ℝ) ^ 2 * R.J i) := by
          linarith [hi T, d.valNonneg4 (fin i).1]
      _ ≤ R.J i * (R.J i * R.J i) := by
          gcongr
          exact le.trans h₁
      _ = R.J i ^ 3 := by ring
      _ ≤ R.J i ^ 4 := pow_le_pow_right₀ hJA (by norm_num)
  obtain ⟨E, valE2, hat⟩ := zModLePow_3 hz
  refine ⟨fun i => ResGeo.sm60 (z i) 0, y, E, ?_, ⟨fun i => (fin i).1, ⟨_, fun i => (fin i).2, ?_⟩, ?_, ?_⟩,
    le_of_tendsto_of_tendsto (tendstoTendstoGt R.U hPowEqBy_674) lim height, ⟨.of_forall valE2, ?_⟩,
    distEq_20 hb sum polyMvP2 valE2 hat⟩
  · exact monoValueNonneg_4 (fun i => loc9 _) hz
      (zeroGt.mono' (.of_forall fun _ => valNonneg27 _ _) (hz.valNonneg3.mono fun _ => mesNonpos))
  · refine .of_bound' ?_
    filter_upwards [largeAux, filter3 (logLePow_6 (b + 5) (by norm_num : (0 : ℝ) < 1 / 10))] with i ht le
    rw [Real.norm_natCast]
    exact (Nat.floor_le (by positivity)).trans (le.trans (le_abs_self _))
  · refine fEq_30 R.tendstoFilter ?_
    filter_upwards [sum, largeAux] with i hi ht
    linarith [hi.mean, powBoundAux_789 ht hb, sq_nonneg (Real.log (R.J i))]
  · refine .of_bound K ?_
    filter_upwards [hPowEqBy_674, pos] with i hi h₀
    rwa [abs_div, div_le_iff₀ (abs_pos.2 h₀.ne')] at hi
  · refine IdxDiscrete.fEq_5 (isBigO_refl _ _) (fun _ => IdxDiscrete.valNonneg6 _) ?_
    filter_upwards [hat, R.tendstoFilterPrimes.eventually (filter3 (eventually_ge_atTop 1))] with p hp hJA
    rw [one_div]
    exact hp.trans (pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ hJA) (by norm_num))
end Lift
end APF.Ultralimits.BddDeg
end
end

/- P.M95714 -/
/- 控制素数集上剩余映射的累计误差。 -/
section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.SideWindows
open Ultralimits RMA
/-- 化简后证明eNNRealLeMetric恒等式。 -/
theorem matEqRange (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) : Ultralimits.eNNRealLeMetric n κ a = Ultralimits.eNNRealLeMetric n 1 a * κ := by
  simp only [Ultralimits.eNNRealLeMetric, Finset.sum_mul, mul_one]
section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
/-- 整理多项式得幂恒等式。 -/
theorem zetaEqMul {ζ : BotCases W n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : SmOnePt ζ κ κ₁ l) {E : σ → MSS → ZMod (p ^ n)}
    (hE : LocU fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    radius (ζ E a) ^ 2 = (∑ x, ∑ y, (a x : ℝ) * cardEqT σ n 1 x y * a y) * κ := by
  rw [← matEqPow, h.gram E a a hE]
  simp only [Finset.sum_mul, IsBigAsymptotics.ofApplyEqRange σ n κ]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
/-- 由多项式不等式推出Ar5。 -/
theorem addGt_67 {ζ ζ' : BotCases W n} {κ κ' e δ r : ℝ} {α γ : σ} (hNeA : α ≠ γ) {a : σ × Fin n → ℝ≥0} {k : ℕ}
    (opTgt : ∀ E : σ → MSS → ZMod (p ^ n), (LocU fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ δ)
    (size : ∀ E : σ → MSS → ZMod (p ^ n), (LocU fun ω α => E α ω) → radius (ζ E a) ≤ r)
    (h : Ar5 ζ κ α γ a k e) :
    Ar5 ζ' κ' α γ a k (e + (Ultralimits.eNNRealLeMetric n 1 (fun j => a (α, j)) - Ultralimits.eNNRealLeMetric n 1 fun j => a (γ, j)) * (κ - κ') +
      2 * k * (δ * (2 * r + δ))) := by
  intro E N β χ s hE hN hβ hs
  have main := h E N β χ s hE hN hβ hs
  have label : ∀ v, LocU fun ω δ => Function.update E α (fun ω => E α ω + N v * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using CombToNNRealThry.updateGt hE hNeA isUnit_one (N v)
  have test := CombToNNRealThry.updateGt hE hNeA hβ χ
  have inj : Function.Injective fun v => oneCl (zMod32 (N v)) := CombToNNRealThry.injGtMod.comp hN
  have hδ : 0 ≤ δ := dist_nonneg.trans (opTgt E hE)
  have hr : 0 ≤ r := (valNN _).trans (size E hE)
  have logGt_2 : ∀ E : σ → MSS → ZMod (p ^ n), (LocU fun ω α => E α ω) → radius (ζ' E a) ≤ radius (ζ E a) + δ :=
    fun E hE => (dist_triangle _ (ζ E a) _).trans (by linarith [opTgt E hE, show dist (ζ E a) 0 = radius (ζ E a) from rfl])
  obtain ⟨evalBd, bound⟩ := distBd22 p inj (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a)
    (fun v => ζ' (Function.update E α fun ω => E α ω + N v * E γ ω) a) (oneCl s)
  have hEvalBoundEq := evalBd.trans (Finset.sum_le_card_nsmul _ _ δ fun v _ => (dist_comm _ _).trans_le (opTgt _ (label v)))
  have bound' := bound.trans (Finset.sum_le_card_nsmul _ _ r fun v _ => size _ (label v))
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hEvalBoundEq bound'
  set h := evalE7 p (fun v => oneCl (zMod32 (N v))) (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a) (oneCl s)
  set h' := evalE7 p (fun v => oneCl (zMod32 (N v))) (fun v => ζ' (Function.update E α fun ω => E α ω + N v * E γ ω) a) (oneCl s)
  set w := ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  set w' := ζ' (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  have first : cPair h w - cPair h w' ≤ k * r * δ := (matLeDist h w w').trans
    (mul_le_mul bound' (dist_comm w w' ▸ opTgt _ test) dist_nonneg (by positivity))
  have second : cPair w' h - cPair w' h' ≤ (r + δ) * (k * δ) := (matLeDist w' h h').trans
    (mul_le_mul ((logGt_2 _ test).trans (by linarith [size _ test])) hEvalBoundEq dist_nonneg (by positivity))
  have square : radius (ζ' E a) ^ 2 ≤ radius (ζ E a) ^ 2 + δ * (2 * r + δ) := by
    have := pow_le_pow_left₀ (valNN _) (logGt_2 E hE) 2
    nlinarith [mul_le_mul_of_nonneg_left (size E hE) hδ]
  rw [matE w' h, matE w' h'] at second
  rw [matEqRange n κ, matEqRange n κ] at main
  rw [matEqRange n κ', matEqRange n κ']
  nlinarith [mul_le_mul_of_nonneg_left square (Nat.cast_nonneg (α := ℝ) k)]
end Prime
variable {R : UFTopUnif} (S : IndepH R) {ζ : ∀ p : ℕ × Nat.Primes, BotCases (p := p.2) (S.A.res p.2) R.n}
/-- 要求距离的上界。 -/
abbrev resFilterPrimes (ζ : ∀ p : ℕ × Nat.Primes, BotCases (p := p.2) (S.A.res p.2) R.n) : Prop :=
  ∀ ε > 0, ∀ᶠ p in R.filterPrimes, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → MSS → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), LocU (fun ω α => E α ω) →
    dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1
/-- 沿滤子验证所需的c存在。 -/
theorem lamBound_41 {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ × Fin R.n → ℝ≥0) : ∃ c : ℝ, ∀ᶠ p in R.filterPrimes,
    ∀ E : σ → MSS → ZMod ((p.2 : ℕ) ^ R.n), (LocU fun ω α => E α ω) → radius (S.ζ p E a) ≤ c * S.lam p.1 := by
  set g := ∑ x, ∑ y, (a x : ℝ) * cardEqT σ R.n 1 x y * a y
  refine ⟨√(g * S.κ + 1), ?_⟩
  filter_upwards [((S.hTendstoGtLam.comp R.tendstoFilterPrimes).const_mul g).eventually_le_const (lt_add_one _), S.lam3,
    IsBigAsymptotics.lamStrictBd (S := S)] with p hp hζ pos E hE
  rw [Function.comp_apply, ← mul_div_assoc, ← zetaEqMul hζ hE, ← div_pow] at hp
  exact (div_le_iff₀ pos).1 (Real.le_sqrt_of_sq_le hp)
variable {S}
/-- 由多项式不等式推出Ar5。 -/
theorem filterPrimesLam {mvPolynomialIff : ℕ → ℝ} (lim : Tendsto (fun i => mvPolynomialIff i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (opTgt : resFilterPrimes S ζ) {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n → ℝ≥0} (k : ℕ) {ε : ℝ}
    (hNeA : α ≠ γ) (ha : SubMem (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) :
    ∀ᶠ p in R.filterPrimes, Ar5 (ζ p) (mvPolynomialIff p.1) α γ a k (ε * (S.lam p.1 : ℝ) ^ 2) := by
  obtain ⟨c, size⟩ := lamBound_41 S a
  set t := ∑ q, (a q : ℝ)
  set m := Ultralimits.eNNRealLeMetric R.n 1 (fun j => a (α, j)) - Ultralimits.eNNRealLeMetric R.n 1 fun j => a (γ, j)
  have analyticAtEqEval : 0 < ε / 3 := by positivity
  have cont : Tendsto (fun x : ℝ => 2 * k * (x * t * (2 * c + x * t))) (𝓝[>] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun x : ℝ => 2 * k * (x * t * (2 * c + x * t))).tendsto' 0 _ (by simp)).mono_left
      nhdsWithin_le_nhds
  obtain ⟨x, small, hx⟩ := ((cont.eventually_le_const analyticAtEqEval).and self_mem_nhdsWithin).exists
  have logA := ((S.hTendstoGtLam.sub lim).const_mul m).comp R.tendstoFilterPrimes
  rw [sub_self, mul_zero] at logA
  filter_upwards [S.rangeAux_3 α γ a k _ hNeA ha analyticAtEqEval, opTgt x hx, size, logA.eventually_le_const analyticAtEqEval, IsBigAsymptotics.lamStrictBd (S := S)]
    with p toLexE opTgt size logA pos E N β χ s hE hN hβ hs
  refine le_trans (sub_le_sub_left ?_ _) (addGt_67 hNeA (fun E => opTgt E a) size toLexE E N β χ s hE hN hβ hs)
  rw [Function.comp_apply, ← sub_div, ← mul_div_assoc, div_le_iff₀ (by positivity)] at logA
  nlinarith [mul_le_mul_of_nonneg_right small (sq_nonneg (S.lam p.1 : ℝ))]
/-- 沿滤子验证距离恒等式。 -/
theorem distEqFilterPrimes_2 (opTgt : resFilterPrimes S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → MSS → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.filterPrimes, LocU fun ω α => E p α ω) (j : Fin R.n) :
    (fun p => dist (ζ p (E p) (Pi.single ((), j) 1)) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.filterPrimes]
      fun p => (S.lam p.1 : ℝ) := by
  refine .of_bound fun ε hε => ?_
  filter_upwards [opTgt ε hε, hE] with p opTgt hE
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast]
  refine (opTgt (E p) _ hE).trans_eq ?_
  rw [← NNReal.coe_sum, Finset.sum_pi_single']
  simp
/-- 由trans_isLittleO推出距离恒等式。 -/
theorem distEqFilterPrimes (opTgt : resFilterPrimes S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → MSS → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.filterPrimes, LocU fun ω α => E p α ω) {j : Fin R.n} {w : ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F}
    (red : (fun p => dist (w p) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ)) :
    (fun p => dist (w p) (ζ p (E p) (Pi.single ((), j) 1))) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ) :=
  IsBigO.trans_isLittleO (.of_bound' (.of_forall fun _ => (Real.norm_of_nonneg dist_nonneg).trans_le
    ((dist_triangle_right _ _ _).trans (le_abs_self _)))) (red.add (distEqFilterPrimes_2 opTgt hE j))
end APF.PPM.SideWindows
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
