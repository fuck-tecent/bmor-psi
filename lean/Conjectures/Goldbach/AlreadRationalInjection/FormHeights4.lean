import Conjectures.Goldbach.AlreadRationalInjection.FormHeights
import Conjectures.Goldbach.AlreadRationalInjection.IdealNormBounds
import Conjectures.Goldbach.AlreadRationalInjection.AbcStatementSettings

/-!
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
从 Arithmetic/project-03/src 移植到 4.36.0，沿用可读版命名及已验证的基础结构。
每节编号给出原路径。重组依赖、更改名称与局部实例、展开记号并补充中文说明。
用原子格表达式的秩描述维特点的一般位置。对齐次线性式的高度求界，并控制例外子空间。限制标量，将数域中的数据转回有理数。
-/

/- P.M55831 -/
/- 研究高度估计所需的辅助条件。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
variable {F : Type} [Field F]
/-- 计算元素对 (1, β) 的局部上确界，只需取两个实数的最大值。 -/
theorem maxEq_33 (f : F → ℝ) (β : F) :
    ⨆ i : Fin (1 + 1), f ((Fin.cons 1 ![β] : Fin (1 + 1) → F) i) = max (f 1) (f β) := by
  have hb : BddAbove (Set.range fun i : Fin (1 + 1) => f ((Fin.cons 1 ![β] : Fin (1 + 1) → F) i)) :=
    (Set.finite_range _).bddAbove
  apply le_antisymm
  · refine ciSup_le fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      simp
  · refine max_le ?_ ?_
    · simpa using le_ciSup hb 0
    · simpa using le_ciSup hb 1
/-- 按绝对值是否超过一分情况，在幂上界中保留一份原来的因子。 -/
theorem powLeMax_34 {a : ℝ} (ha : 0 ≤ a) {m : ℕ} (hm : m ≠ 0) :
    a ^ m ≤ max 1 a ^ m * a := by
  rcases le_total a 1 with h | h
  · rw [max_eq_left h, one_pow, one_mul]
    exact pow_le_of_le_one ha h hm
  · rw [max_eq_right h]
    exact le_mul_of_one_le_right (pow_nonneg ha m) h
/-- 在积公式中单独提出给定嵌入的绝对值，借其余各处的局部上界得到下界。 -/
theorem consInfinitePlace : NumFieldExpCond_8 := by
  classical
  intro F _ _ σ β hβ
  set x : Fin (1 + 1) → F := Fin.cons 1 ![β]
  set w₀ : InfinitePlace F := InfinitePlace.mk σ
  have ha : w₀ β = ‖σ β‖ := InfinitePlace.apply σ β
  have frobLim : ∀ w : InfinitePlace F, infiniteNorm w x = max 1 (w β) := fun w => by
    have h := maxEq_33 (fun y => w y) β
    rw [show w 1 = 1 by simp] at h
    exact h
  have onePtD : ∀ v : FinitePlace F, finiteNorm v x = max 1 (v β) := fun v => by
    have h := maxEq_33 (fun y => v y) β
    rw [show v 1 = 1 by simp] at h
    exact h
  have hfin : ∏ᶠ v : FinitePlace F, v β ≤ ∏ᶠ v : FinitePlace F, finiteNorm v x := by
    simp_rw [onePtD]
    refine finprod_le_finprod₀ (FinitePlace.hasFiniteMulSupport hβ) (fun v => by positivity) ?_
      (fun v => le_max_right _ _)
    refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport hβ) fun v hvAux => ?_
    simp only [Function.mem_mulSupport] at hvAux ⊢
    intro h
    exact hvAux (by rw [h, max_self])
  have hinf : ∏ w : InfinitePlace F, w β ^ w.mult ≤
      (∏ w : InfinitePlace F, infiniteNorm w x ^ w.mult) * ‖σ β‖ := by
    simp_rw [frobLim]
    rw [← Finset.mul_prod_erase Finset.univ (fun w : InfinitePlace F => w β ^ w.mult)
        (Finset.mem_univ w₀),
      ← Finset.mul_prod_erase Finset.univ (fun w : InfinitePlace F => max 1 (w β) ^ w.mult)
        (Finset.mem_univ w₀)]
    have h1 : w₀ β ^ w₀.mult ≤ max 1 (w₀ β) ^ w₀.mult * ‖σ β‖ := by
      rw [← ha]
      exact powLeMax_34 (by positivity) InfinitePlace.mult_ne_zero
    have h2 : ∏ w ∈ Finset.univ.erase w₀, w β ^ w.mult ≤
        ∏ w ∈ Finset.univ.erase w₀, max 1 (w β) ^ w.mult :=
      Finset.prod_le_prod₀ (fun w _ => by positivity)
        (fun w _ => pow_le_pow_left₀ (by positivity) (le_max_right _ _) _)
    calc w₀ β ^ w₀.mult * ∏ w ∈ Finset.univ.erase w₀, w β ^ w.mult
        ≤ (max 1 (w₀ β) ^ w₀.mult * ‖σ β‖) * ∏ w ∈ Finset.univ.erase w₀, max 1 (w β) ^ w.mult :=
          mul_le_mul h1 h2 (Finset.prod_nonneg fun w _ => by positivity) (by positivity)
      _ = max 1 (w₀ β) ^ w₀.mult * (∏ w ∈ Finset.univ.erase w₀, max 1 (w β) ^ w.mult) *
            ‖σ β‖ := by ring
  have key : 1 ≤ relativeLogHeight x * ‖σ β‖ := by
    rw [← prod_abs_eq_one hβ]
    have hB : 0 ≤ ∏ᶠ v : FinitePlace F, v β := finprod_nonneg fun v => by positivity
    have hA' : 0 ≤ (∏ w : InfinitePlace F, infiniteNorm w x ^ w.mult) * ‖σ β‖ := by
      simp_rw [frobLim]; positivity
    calc (∏ w : InfinitePlace F, w β ^ w.mult) * ∏ᶠ v : FinitePlace F, v β
        ≤ ((∏ w : InfinitePlace F, infiniteNorm w x ^ w.mult) * ‖σ β‖) * ∏ᶠ v : FinitePlace F, finiteNorm v x :=
          mul_le_mul hinf hfin hB hA'
      _ = relativeLogHeight x * ‖σ β‖ := by rw [relativeLogHeight]; ring
  have hR : 0 < relativeLogHeight x := by
    by_contra h
    push Not at h
    nlinarith [norm_nonneg (σ β)]
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hh : (Module.finrank ℚ F : ℝ) * formHeight ![β] = Real.log (relativeLogHeight x) := by
    rw [formHeight, affHt]
    field_simp
    rfl
  rw [hh, Real.exp_neg, Real.exp_log hR]
  exact (inv_le_iff_one_le_mul₀' hR).mpr key
end Arithmetic.Roth.Subspace
end
end

/- P.M99558 -/
/- 用原子格表达式的秩描述维特点的一般位置。 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open APF APF.Ultralimits
open APF.PPM (sm6 mat7 UFRep)
/-- 要求所需的s存在。 -/
def DepSubmodCond (X : mat7) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ) {V : Type}
    (𝒲 : List (sm6 (IhCases ι V) × sm6 (IhCases ι V))) (η : ℝ),
    Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) → (∀ q ∈ 𝒲, q.1.ForAllA (IhCases.SrLam k) ∧ q.2.ForAllA (IhCases.SrLam k)) → 0 < η →
    ∃ (s : UFRep) (v₀ σ₀ : ℝ), 0 < v₀ ∧ ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p)
      (ζ : Ultralimits.BotCases W n) (σ : ℝ) (E : mat2 dep → ResGeo.MSS → ZMod (p ^ n)) (y : V → ι → ℤ),
      X p W n ζ (σ ^ 2) → ResGeo.LocU (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
      v₀ ≤ relDep s ζ E σ ∧ ∀ q ∈ 𝒲,
        |RLat.rel (sub4 s ζ E σ y q.1) (sub4 s ζ E σ y q.2) - relDep s ζ E σ * comapA p dep (s.N * σ) y q.1 q.2|
          ≤ η * relDep s ζ E σ
/-- 要求Nonempty。 -/
def DepMatrixCond_7 (X : mat7) : Prop :=
  ∀ (R : UFTopUnif) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0), Nonempty ι →
    (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l ∧ τ l < 2) → Nonempty (MatrixDepTightData dep X R τ)
/-- 要求DepMatrixCond_7。 -/
def ArithCond_154 (X : mat7) : Prop := (∀ R : UFTopUnif, 0 < R.n → Nonempty (PPM.FSF X R)) → DepMatrixCond_7 X
/-- 要求所需的s存在。 -/
def DepSubmodCond_2 (X : mat7) : Prop :=
  ∀ (R : UFTopUnif) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0) (W : MatrixDepTightData dep X R τ) (k : ℕ)
    {V : Type} (Y : V → ι → unifOnA) (𝒲 : List (sm6 (IhCases ι V) × sm6 (IhCases ι V))) (η : ℝ),
    Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l) → (∀ v, NatAbsMin R τ (Y v)) →
    (∀ q ∈ 𝒲, q.1.ForAllA (IhCases.SrLam k) ∧ q.2.ForAllA (IhCases.SrLam k)) → 0 < η →
    ∃ s : UFRep, ∀ᶠ p in R.filterPrimes, ∃ ℓ > 0, ∀ q ∈ 𝒲,
      |RLat.rel (W.eval s Y q.1) (W.eval s Y q.2) - ℓ * comapA (p.2 : ℕ) dep (s.N * W.σ p) (fun v l => Y v l p.1) q.1 q.2|
        ≤ η * ℓ
/-- 要求DepSubmodCond_2。 -/
def ArithCond_145 (X : mat7) : Prop := DepSubmodCond X → DepSubmodCond_2 X
/-- 逐点定义toNatAux_3。 -/
def toNatAux_3 {ι V : Type} (Y : V → ι → unifOnA) (z : V) (ϖ : ι) : ℕ → ℕ := fun i => (Y z ϖ i).toNat
/-- 要求求值的上界。 -/
def DepSmallCond (X : mat7) : Prop :=
  ∀ (R : UFTopUnif) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0) (W : MatrixDepTightData dep X R τ) (s : UFRep)
    (k : ℕ) {V : Type} (Y : V → ι → unifOnA) (o : V) (small : Set V) (r : SmRules ι V),
    Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l ∧ τ l < 2) →
    (∀ v, NatAbsMin R τ (Y v)) → Y o = 0 → (∀ v ∈ small, LogMaxCond R (Y v)) →
    r.S.ForAllA (IhCases.SrLam k) → (r.K o).ForAllA (fun a => a.SrLam k ∧ a.saA small) →
    (∀ l, r.ω l = τ l ∨ r.ω l = 0 ∧ Y r.z l = 0) →
    (∀ f ∈ r.pl, dep f.ϖ = 1 ∧ 0 ≤ f.g ∧ (∀ i, 0 < Y r.z f.ϖ i) ∧ (valSr.fin (toNatAux_3 Y r.z f.ϖ)).SrLam R ∧
      0 < (valSr.fin (toNatAux_3 Y r.z f.ϖ)).depth R ∧ 2 * (valSr.fin (toNatAux_3 Y r.z f.ϖ)).depth R < τ f.ϖ) →
    r.pl.Pairwise (fun f f' => (valSr.fin (toNatAux_3 Y r.z f.ϖ)).LinearIndependentCond_2 R (.fin (toNatAux_3 Y r.z f'.ϖ))) →
    ((r.pl.map fun f => (valSr.fin (toNatAux_3 Y r.z f.ϖ)).depth R * f.g).sum - r.γ) *
        RLat.rel (W.eval s Y r.S) (W.eval s Y (r.K o)) ≤
      (r.pl.map fun f => (valSr.fin (toNatAux_3 Y r.z f.ϖ)).depth R * f.g *
        (RLat.rel (W.eval s Y r.S) (W.eval s Y f.P) +
          RLat.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {f.ϖ} r.θ))))).sum
/-- 要求所需的p存在。 -/
def PrimeValCond (T : FinRules) (J : ℝ) (y : T.V → T.ι → ℤ) (M : ℤ) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ M ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
    T.RulesSumCond_2 p N y fun v l => intHt (y v l) / J
/-- 要求所需的i存在。 -/
def ValCond_31 (T : FinRules) : Prop :=
  ∀ (J : ℕ → ℝ) (y : ℕ → T.V → T.ι → ℤ) (M : ℕ → ℤ),
    (∀ i : ℕ, (i : ℝ) ≤ J i ∧ T.Val i (J i) (y i) ∧ M i ≠ 0 ∧ intHt (M i) ≤ T.k * J i) → ∃ i, PrimeValCond T (J i) (y i) (M i)
/-- 要求ValCond_31。 -/
def ValCondCond_2 (X : mat7) : Prop := DepMatrixCond_7 X → DepSubmodCond_2 X → DepSmallCond X → ∀ T : FinRules, T.ArBd → ValCond_31 T
end Arithmetic.G
end
end

/- P.M60705 -/
/- 用原子格表达式的秩描述维特点的一般位置。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open APF APF.Ultralimits
open APF.PPM (sm6 mat7 UFRep)
open APF.PPM.WittGeo (CardSubMemH SrCan BindD distLeAdd WittDualLift fIff evalEqZero3 eval3 forAllDataGtPair volumeEq atTopAux_4 depSurj saMvP2 atomSupEq
  oneBd17)
/-- 由多项式不等式推出所需的σ₁存在。 -/
private theorem largeAux {ρ a : ℝ} : ∃ σ₁ : ℝ, ∀ σ, σ₁ ≤ σ → ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  refine ⟨max 2 (|ρ + a| + 2), fun σ h => ?_⟩
  have h₂ : 2 ≤ σ := (le_max_left _ _).trans h
  have h₃ : ρ + a + 2 ≤ σ := by linarith [le_abs_self (ρ + a), (le_max_right _ _).trans h]
  have h₄ : σ ^ 2 ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith
section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : Ultralimits.BotCases W n} {κ : ℝ}
  {E : mat2 dep → ResGeo.MSS → ZMod (p ^ n)} (d : CardSubMemH ζ κ (fIff dep) E) {P : BindD}
/-- 由线性关系推出所需的D存在。 -/
private theorem equivFinE (ok : P.SrLam (fIff dep) κ) (hCutEqMin : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : distLeAdd d.midMem P D), Nonempty (WittDualLift p (dep := dep) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.exAtTop hp
  obtain ⟨D, hD, hD'⟩ := (hc.and (atTopAux_4 d.midMem ok c)).exists
  obtain ⟨m⟩ := hD' hD
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left ok.ε_pos).1 (lt_of_lt_of_le (by norm_num) ok.facBd)
  have hN : 0 < P.N := (mul_pos_iff_of_pos_left ok.ε_pos).1 (ok.variableChangeEq ▸ hΔ)
  exact ⟨D, m, depSurj (dep := dep) m.a.rep (fun I β => m.evRange hCutEqMin I β) (by linarith [ok.hMulBound_2])⟩
variable (ok : P.SrLam (fIff dep) κ) (hCutEqMin : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : distLeAdd d.midMem P D}
  (h : WittDualLift p (dep := dep) m.a.T D P.N)
/-- 改写后证明depAux_50。 -/
private theorem depGtZMod (hB : DepNeZeroDep) (hDepPos_3 : ∀ l, 0 < dep l ∧ dep l ≤ n) {s : UFRep} {σ : ℝ}
    (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N) {k : ℕ} {V : Type} (y : V → ι → ℤ)
    (a : IhCases ι V) (ha : a.SrLam k) :
    (depAux_50 d ok hCutEqMin h).Pair ((UFRep.S dep s (ptA (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (prodGt2 ζ E σ))
      (Arithmetic.submodSubfield_11 p dep P.N y a) := by
  cases a with
  | t z T θ =>
    obtain ⟨l, hl⟩ := ha.1
    refine .inl ⟨fun l => (((y z l : ℤ) : ZMod (p ^ n)).val : ℤ), T, θ * P.N,
      ⟨⟨(l, 0), (hDepPos_3 l).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩, hB.depE7 d ⟨⟨(l, 0), (hDepPos_3 l).1⟩⟩ hA hN hΔ _ T θ, ?_⟩
    change PPM.WCP.natEqPoly p dep _ P.N _ = PPM.WCP.natEqPoly p dep _ P.N _
    rw [hB.depE15 (n := n) (fun l => (hDepPos_3 l).2)]
  | c ω γ =>
    obtain ⟨l, hl⟩ := ha.2.1
    exact .inr ⟨ω, γ * P.N, ha.1, ⟨⟨(l, 0), (hDepPos_3 l).1⟩, hl⟩, hB.valMap d ⟨⟨(l, 0), (hDepPos_3 l).1⟩⟩ hA hN hΔ ω γ, rfl⟩
end Prime
/-- 由多项式不等式推出DepSubmodCond。 -/
theorem depHne (hB : DepNeZeroDep) : DepSubmodCond PPM.matrixAux_219 := by
  intro ι _ _ dep n k V 𝒲 η _hne hDepPos_3 hok hη
  have hne' : Nonempty (InrD dep) := ⟨⟨(_hne.some, 0), (hDepPos_3 _hne.some).1⟩⟩
  obtain ⟨C, ε₀, hC, hε₀, H⟩ := forAllDataGtPair dep
  set kw : ℝ := (𝒲.map fun q => ((saMvP2 q.1 : ℝ) + saMvP2 q.2)).sum with complexAux_8
  have hk₀ : ∀ x ∈ 𝒲.map fun q => ((saMvP2 q.1 : ℝ) + saMvP2 q.2), 0 ≤ x := by
    intro x hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    positivity
  have hAddLeB : ∀ q ∈ 𝒲, ((saMvP2 q.1 : ℝ) + saMvP2 q.2) ≤ kw := fun q hq =>
    List.single_le_sum hk₀ _ (List.mem_map_of_mem hq)
  have hk₁ : 0 ≤ kw := List.sum_nonneg hk₀
  set b : ℝ := (Fintype.card (PPM.WCP.inrE dep) : ℝ) with hb
  have hb₀ : 0 ≤ b := Nat.cast_nonneg _
  set ε := min ε₀ (min (1 / (100 * (b + 1))) (η / (C * kw + 1))) with hε
  have εpos : 0 < ε := by positivity
  have comapAlgebraMap_12 : 100 * (b + 1) * ε ≤ 1 := by
    have : ε ≤ 1 / (100 * (b + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have hMulEqBy_88 : C * kw * ε ≤ η := by
    have : ε ≤ η / (C * kw + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨A, ρ, v₀, σ₀, hA, hvAux, par⟩ := volumeEq (fIff dep) εpos comapAlgebraMap_12
  obtain ⟨σ₁, hPowEq_12⟩ := largeAux (ρ := ρ) (a := ε * (ε / A))
  refine ⟨⟨A, ε, hA, εpos⟩, v₀ / 2, max σ₀ σ₁, by positivity, ?_⟩
  intro p _ _ W ζ σ E y ex valE2 hσ hp
  obtain ⟨P, InrGtCond, EmptyCarrier, subringAux_36, hEmptyCarrierSubring, ok, intE⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := hPowEq_12 σ ((le_max_right _ _).trans hσ)
  have hMulEq_53 : P.Δ = ε * P.N := hEmptyCarrierSubring ▸ ok.variableChangeEq
  have hCutEqMin : P.R + P.Δ + 3 ≤ p := by
    rw [subringAux_36, hMulEq_53, EmptyCarrier, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  have ex' : PPM.ValMvP ζ (σ ^ 2) := ex
  have lt : ∀ β : PPM.WCP.inrE dep, fIff dep β < n := fun β => lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2
  obtain ⟨fromBlocksE⟩ := ex'.blocks (fIff dep) E lt valE2
  let d : CardSubMemH ζ (σ ^ 2) (fIff dep) E := ⟨ex', lt, valE2, fromBlocksE⟩
  obtain ⟨D, m, ⟨h⟩⟩ := equivFinE d ok hCutEqMin hp2
  let S := depAux_50 d ok hCutEqMin h
  have analyticAtA : relDep ⟨A, ε, hA, εpos⟩ ζ E σ = S.X.analyticAtA S.P :=
    congrArg₂ RLat.rel (hB.dep25 d hne' InrGtCond) (hB.dep24 d hne' InrGtCond EmptyCarrier hMulEq_53)
  refine ⟨?_, fun q hq => ?_⟩
  · have opTgt := (abs_le.1 S.analyticAtLeCard).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [hEmptyCarrierSubring]; nlinarith
    have pos : 0 ≤ P.r * volume.real (PPM.WittGeo.coeffCond (PPM.WCP.inrE dep) P.N) := hvAux.le.trans intE
    rw [analyticAtA]
    change -(10 * b * P.ε * (P.r * volume.real (PPM.WittGeo.coeffCond _ P.N))) ≤
      S.X.analyticAtA S.P - P.r * volume.real (PPM.WittGeo.coeffCond _ P.N) at opTgt
    nlinarith
  · have pr := depGtZMod d ok hCutEqMin h hB hDepPos_3 (s := ⟨A, ε, hA, εpos⟩) InrGtCond EmptyCarrier hMulEq_53 (k := k) y
    have key := H S (hEmptyCarrierSubring.le.trans (min_le_left _ _)) (IhCases ι V)
      (fun a => (UFRep.S dep ⟨A, ε, hA, εpos⟩ (ptA (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (prodGt2 ζ E σ))
      (Arithmetic.submodSubfield_11 p dep P.N y) q.1 q.2
      ((hok q hq).1.mono fun a ha => pr a ha) ((hok q hq).2.mono fun a ha => pr a ha)
    have hPosEq_4 : UFRep.N ⟨A, ε, hA, εpos⟩ * σ = P.N := EmptyCarrier.symm
    simp only [sub4, PPM.sm6.evalId8]
    rw [hPosEq_4, analyticAtA]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.analyticAtPos.le)
    change C * _ * P.ε ≤ η
    rw [hEmptyCarrierSubring]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hAddLeB q hq) hC) εpos.le).trans hMulEqBy_88
end Arithmetic.G
end
end

/- P.M08399 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Height
variable {K : Type} [Field K] [NumberField K]
/-- 改写后证明relativeLogHeight恒等式。 -/
private theorem relativeLogHeightEqHeight_2 {n : ℕ} {x : Fin n → K} (hx : x ≠ 0) :
    relativeLogHeight x = mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl
/-- 改写后证明affHt恒等式。 -/
private theorem affineHeightEqHeight {n : ℕ} {x : Fin n → K} (hx : x ≠ 0) :
    affHt x = logHeight x / (Module.finrank ℚ K : ℝ) := by
  rw [affHt, relativeLogHeightEqHeight_2 hx, logHeight_eq_log_mulHeight]
/-- 改写后证明formHeight恒等式。 -/
private theorem formHeightEqLogHeight (a : K) :
    formHeight ![a] = logHeight₁ a / (Module.finrank ℚ K : ℝ) := by
  have hNeA : (![1, a] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  change affHt ![1, a] = _
  rw [affineHeightEqHeight hNeA, logHeight₁_eq_logHeight, logHeight_swap]
/-- 由finrank_pos推出维数的上界。 -/
private theorem finrankStrictBound_3 : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
  exact_mod_cast Module.finrank_pos
/-- 改写后证明绝对范数的上界。 -/
private theorem idealBound_30 (v : FinitePlace K) {x : K} (h : 1 < v x) :
    (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ v x := by
  rw [← FinitePlace.norm_embedding_eq v x] at h ⊢
  set y := FinitePlace.embedding v.maximalIdeal x
  have hy : Valued.v y ≠ 0 := by
    intro h0
    have : ‖y‖ = 0 := by rw [FinitePlace.norm_def, h0]; simp
    rw [this] at h
    exact absurd h (by norm_num)
  have key : (Ideal.absNorm v.maximalIdeal.asIdeal : NNReal) ≤
      WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v.maximalIdeal) (Valued.v y) := by
    rw [WithZeroMulInt.toNNReal_neg_apply _ hy]
    conv_lhs => rw [← zpow_one (Ideal.absNorm v.maximalIdeal.asIdeal : NNReal)]
    apply zpow_le_zpow_right₀ (HeightOneSpectrum.one_lt_absNorm_nnreal v.maximalIdeal).le
    rw [← WithZero.toAdd_unzero_eq_log hy]
    simpa [← Int.sub_one_lt_iff, sub_self, ← toAdd_one, Multiplicative.toAdd_lt,
      WithZero.lt_unzero_iff] using Valued.toNormedField.one_lt_norm_iff.1 h
  rw [FinitePlace.norm_def]
  exact_mod_cast key
/-- 由线性关系推出和式的上界。 -/
private theorem finitePlaceLeLogHeight (x : K) :
    ∑ᶠ v : FinitePlace K, Real.posLog (v x) ≤ logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have : 0 ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v x) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  linarith
/-- 由线性关系推出对数的上界。 -/
private theorem logLeMax_2 (v : FinitePlace K) {a : K} (ha : a ≠ 0) :
    (if v a ≠ 1 then Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) ≤
      Real.posLog (v a) + Real.posLog (v a⁻¹) := by
  have h0 : 0 ≤ Real.posLog (v a) := Real.posLog_nonneg
  have h0Aux : 0 ≤ Real.posLog (v a⁻¹) := Real.posLog_nonneg
  have hN : (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    have := HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    exact_mod_cast (Nat.zero_lt_one.trans this)
  split_ifs with h1
  · have hpos : 0 < v a := FinitePlace.pos_iff.2 ha
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · have hinv : 1 < v a⁻¹ := by rw [map_inv₀]; exact one_lt_inv₀ hpos |>.2 hlt
      have hle := Real.log_le_log hN (idealBound_30 v hinv)
      have e : Real.posLog (v a⁻¹) = Real.log (v a⁻¹) :=
        Real.posLog_eq_log (by rw [abs_of_pos (by linarith)]; exact hinv.le)
      rw [← e] at hle
      linarith
    · have hle := Real.log_le_log hN (idealBound_30 v hgt)
      have e : Real.posLog (v a) = Real.log (v a) :=
        Real.posLog_eq_log (by rw [abs_of_pos hpos]; exact hgt.le)
      rw [← e] at hle
      linarith
  · linarith
/-- 用反证法证明对数的上界。 -/
private theorem finitePlaceLeFormHeight {a : K} (ha : a ≠ 0) :
    (∑ᶠ v : FinitePlace K, if v a ≠ 1 then
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) / (Module.finrank ℚ K : ℝ) ≤
      2 * formHeight ![a] := by
  have hS : (Function.mulSupport fun v : FinitePlace K => v a).Finite :=
    FinitePlace.hasFiniteMulSupport ha
  have hf : Function.HasFiniteSupport fun v : FinitePlace K =>
      (if v a ≠ 1 then Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) := by
    refine hS.subset fun v hvAux => ?_
    by_contra h
    exact hvAux (by simp only [Function.mem_mulSupport, ne_eq, not_not] at h; simp [h])
  have hg1 : Function.HasFiniteSupport fun v : FinitePlace K => Real.posLog (v a) := by
    refine hS.subset fun v hvAux => ?_
    by_contra h
    exact hvAux (by simp only [Function.mem_mulSupport, ne_eq, not_not] at h; simp [h])
  have hg2 : Function.HasFiniteSupport fun v : FinitePlace K => Real.posLog (v a⁻¹) := by
    refine hS.subset fun v hvAux => ?_
    by_contra h
    exact hvAux (by simp only [Function.mem_mulSupport, ne_eq, not_not] at h; simp [map_inv₀, h])
  have hsum : (∑ᶠ v : FinitePlace K, if v a ≠ 1 then
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) ≤
      ∑ᶠ v : FinitePlace K, (Real.posLog (v a) + Real.posLog (v a⁻¹)) :=
    finsum_le_finsum hf (hg1.add hg2) fun v => logLeMax_2 v ha
  rw [finsum_add_distrib hg1 hg2] at hsum
  have h1 := finitePlaceLeLogHeight a
  have h2 := finitePlaceLeLogHeight a⁻¹
  rw [logHeight₁_inv] at h2
  rw [formHeightEqLogHeight, div_le_iff₀ finrankStrictBound_3]
  have hd := finrankStrictBound_3 (K := K)
  rw [show 2 * (logHeight₁ a / (Module.finrank ℚ K : ℝ)) * (Module.finrank ℚ K : ℝ) =
    2 * logHeight₁ a by field_simp]
  linarith
/-- 用外延性验证该结论。 -/
theorem addDivDivLeDivOfNonnegRight_2 : NumFieldFormHeightCond_3 := by
  intro K _ _
  have hd := finrankStrictBound_3 (K := K)
  refine ⟨fun a b => ?_, fun a i _ => ?_, fun a b => ?_, fun n x i j hj => ?_,
    fun a ha => finitePlaceLeFormHeight ha⟩
  · rw [formHeightEqLogHeight, formHeightEqLogHeight, formHeightEqLogHeight, ← add_div]
    exact div_le_div_of_nonneg_right (logHeight₁_mul_le a b) hd.le
  · rw [formHeightEqLogHeight, formHeightEqLogHeight, logHeight₁_zpow, mul_div_assoc]
    congr 1
    rw [Nat.cast_natAbs, Int.cast_abs]
  · rw [formHeightEqLogHeight, formHeightEqLogHeight, formHeightEqLogHeight]
    have h := logHeight₁_add_le a b
    rw [NumberField.totalWeight_eq_finrank] at h
    rw [div_le_iff₀ hd]
    have e : (logHeight₁ a / (Module.finrank ℚ K : ℝ) + logHeight₁ b / (Module.finrank ℚ K : ℝ) +
        Real.log 2) * (Module.finrank ℚ K : ℝ) =
        (Module.finrank ℚ K : ℝ) * Real.log 2 + logHeight₁ a + logHeight₁ b := by
      field_simp
      ring
    rw [e]
    exact h
  · have hx : x ≠ 0 := fun h => hj (by rw [h]; rfl)
    have hc : (![x i, x j] : Fin 2 → K) = x ∘ ![i, j] := by
      ext k
      fin_cases k <;> rfl
    rw [formHeightEqLogHeight, logHeight₁_div_eq_logHeight, hc, affineHeightEqHeight hx]
    exact div_le_div_of_nonneg_right (logHeight_comp_le _ _) hd.le
end Arithmetic.Roth.Subspace
end
end

/- P.M72944 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
/-- 分情形证明ManyTermAbcWith。 -/
theorem computableCond_5 {A : ℕ → ℕ → ℕ → ℕ} (hS : ComputableCond_6 A) (hSP : NumFieldUnivCondCond)
    (hT : NumFieldUnivCondCond_2) (h0 : NumFieldSuccCond) (hunitAux_7 : NumFieldFinitePlaceCond_8) : ManyTermAbcWith (kappa40 A) := by
  intro n d t hn K _ _ hd x hsum hValLeOne
  obtain ⟨T, infinitePlaceAux_42, submoduleZMod_2, hfr, hN1, hAddBound_28⟩ := hSP K n hn x hsum hValLeOne
  obtain ⟨hTorsionPointsEq, hContDiffEq⟩ := hT K n (by omega) x hsum hValLeOne
  obtain ⟨_, hD0, hDiscr_5, _⟩ := hunitAux_7 K n 0 (fun _ => 0) T
  have hDPos : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hDiscr_3 : 0 ≤ logRadical x := by rw [← hN1]; positivity
  have hH0 : listHeightLog (succAux (K := K) n) = 1 + Real.log |(discr K : ℝ)| := h0 K n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hLogEqLogNonneg_41 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hLogLeAdd_2 : Real.log n ≤ n := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hcast : (kappa40 A n d t : ℝ) = (A n d ((t + 1) * (n.choose 2 + 1)) : ℝ) + 2 * n * n := by
    simp only [kappa40]; push_cast; ring
  rw [hcast, ← hN1]
  set t' : ℕ := (t + 1) * (n.choose 2 + 1) with ht'
  have ha0 : (0 : ℝ) ≤ (A n d t' : ℝ) := Nat.cast_nonneg _
  have hLogEq_161 : (1 : ℝ) ≤ 1 + Real.log |(discr K : ℝ)| := by linarith
  have hb0Aux : (0 : ℝ) ≤ (n.choose 2 : ℝ) := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have inlInr : 0 ≤ Real.log (idealAbsNorm T) / (Module.finrank ℚ K : ℝ) := by positivity
  have hnn : (n : ℝ) * n ≤ (n : ℝ) * n * (1 + Real.log |(discr K : ℝ)|) :=
    le_mul_of_one_le_right (by positivity) hLogEq_161
  have naturalAux_40 : (n : ℝ) * Real.log n ≤ (n : ℝ) * n := mul_le_mul_of_nonneg_left hLogLeAdd_2 (by positivity)
  have hright : 0 ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) * (Real.log (idealAbsNorm T) / (Module.finrank ℚ K : ℝ)) :=
    by positivity
  have haHImpl : 0 ≤ (A n d t' : ℝ) * (1 + Real.log |(discr K : ℝ)|) := by positivity
  have hLogEq_179 : (0 : ℝ) ≤ n * Real.log n := by positivity
  by_cases hbig : (A n d t' : ℝ) * listHeightLog (succAux (K := K) n) < affHt (fun j : Fin n => x j.succ)
  · have key := hS n d t' hn K hd x hsum hValLeOne hbig T infinitePlaceAux_42 submoduleZMod_2 hfr
    have he'0 : (0 : ℝ) ≤ 1 / ((t' : ℝ) + 1) := by positivity
    have hmono : ((n : ℝ) + 1 / ((t' : ℝ) + 1)) * affHt (fun j : Fin n => x j.succ) ≤
        ((n : ℝ) + 1 / ((t' : ℝ) + 1)) * affHt x := mul_le_mul_of_nonneg_left hTorsionPointsEq (by positivity)
    have hstepA : ((n : ℝ) + 1) * affHt x - n * Real.log n ≤ ((n : ℝ) + 1 / ((t' : ℝ) + 1)) * affHt x +
        (n.choose 2 : ℝ) * (Real.log (idealAbsNorm T) / (Module.finrank ℚ K : ℝ)) := by linarith
    have hByEq_33 : (1 : ℝ) ≤ t' := by
      have : 1 ≤ t' := by rw [ht']; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      exact_mod_cast this
    have hinv : ((t' : ℝ) + 1) * (1 / ((t' : ℝ) + 1)) = 1 := by field_simp
    have hAffineHeightEq : ((t' : ℝ) + 1) * (1 / ((t' : ℝ) + 1)) * affHt x = affHt x := by rw [hinv, one_mul]
    have hmul := mul_le_mul_of_nonneg_left hstepA (by positivity : (0 : ℝ) ≤ (t' : ℝ) + 1)
    have hmainA : (t' : ℝ) * affHt x ≤ ((t' : ℝ) + 1) * ((n.choose 2 : ℝ) *
        (Real.log (idealAbsNorm T) / (Module.finrank ℚ K : ℝ))) + ((t' : ℝ) + 1) * (n * Real.log n) := by
      linarith
    have hte : (t' : ℝ) * (1 / ((t : ℝ) + 1)) = (n.choose 2 : ℝ) + 1 := by
      rw [ht']; push_cast; field_simp
    have hb1 : ((t' : ℝ) + 1) * (n.choose 2 : ℝ) ≤ (t' : ℝ) * ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) := by
      linarith
    have h1 := mul_le_mul_of_nonneg_right hb1 inlInr
    have h3 := mul_le_mul_of_nonneg_right hByEq_33 hLogEq_179
    have hfin : (t' : ℝ) * affHt x ≤ (t' : ℝ) * (((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) *
        (Real.log (idealAbsNorm T) / (Module.finrank ℚ K : ℝ)) + 2 * (n * Real.log n)) := by
      linarith
    have hh' : affHt x ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) *
        (Real.log (idealAbsNorm T) / (Module.finrank ℚ K : ℝ)) + 2 * (n * Real.log n) :=
      le_of_mul_le_mul_left hfin (by linarith)
    have : ((A n d t' : ℝ) + 2 * n * n) * (1 + Real.log |(discr K : ℝ)|) =
        (A n d t' : ℝ) * (1 + Real.log |(discr K : ℝ)|) + 2 * ((n : ℝ) * n * (1 + Real.log |(discr K : ℝ)|)) := by
      ring
    linarith
  · push_neg at hbig
    rw [hH0] at hbig
    have hn2 : (n : ℝ) ≤ n * n := le_mul_of_one_le_right (by positivity) hn1
    have : ((A n d t' : ℝ) + 2 * n * n) * (1 + Real.log |(discr K : ℝ)|) =
        (A n d t' : ℝ) * (1 + Real.log |(discr K : ℝ)|) + 2 * ((n : ℝ) * n * (1 + Real.log |(discr K : ℝ)|)) := by
      ring
    linarith
end Arithmetic.Roth.Subspace
end
end

/- P.M38684 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
/-- 改写后证明上确界恒等式。 -/
private theorem mEq_57 {ι : Type} [Finite ι] {g : ι → ℝ} {M : ℝ} (hle : ∀ i, g i ≤ M)
    (i₀ : ι) (h : g i₀ = M) : ⨆ i, g i = M := by
  haveI : Nonempty ι := ⟨i₀⟩
  refine le_antisymm (ciSup_le hle) ?_
  rw [← h]
  exact Finite.le_ciSup_of_le i₀ le_rfl
variable {K : Type} [Field K]
/-- 逐步推得上确界恒等式。 -/
private theorem maxEq_114 (f : K → ℝ) (k : ℕ) (α : K) (h1 : f 1 = 1)
    (hp : ∀ j : ℕ, f (α ^ j) = f α ^ j) (h0 : 0 ≤ f α) :
    ⨆ i : Fin (k + 1 + 1), f ((Fin.cons 1 (arithmeticRoth_66 k α) : Fin (k + 1 + 1) → K) i) = max (f α) 1 ^ k := by
  have hM : 1 ≤ max (f α) 1 := le_max_right _ _
  have hle : ∀ i : Fin (k + 1 + 1), f ((Fin.cons 1 (arithmeticRoth_66 k α) : Fin (k + 1 + 1) → K) i) ≤ max (f α) 1 ^ k := by
    intro i
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, h1]
      exact one_le_pow₀ hM
    | succ j =>
      rw [Fin.cons_succ]
      show f (α ^ (j : ℕ)) ≤ _
      rw [hp]
      calc f α ^ (j : ℕ) ≤ max (f α) 1 ^ (j : ℕ) := pow_le_pow_left₀ h0 (le_max_left _ _) _
        _ ≤ max (f α) 1 ^ k := pow_le_pow_right₀ hM (Nat.lt_succ_iff.mp j.isLt)
  rcases le_total (f α) 1 with hα | hα
  · refine mEq_57 hle 0 ?_
    rw [Fin.cons_zero, h1, max_eq_right hα, one_pow]
  · refine mEq_57 hle (Fin.last k).succ ?_
    rw [Fin.cons_succ]
    show f (α ^ ((Fin.last k : Fin (k + 1)) : ℕ)) = _
    rw [Fin.val_last, hp, max_eq_left hα]
/-- 改写后证明上确界恒等式。 -/
private theorem maxEq_225 (f : K → ℝ) (α : K) (h1 : f 1 = 1) :
    ⨆ i : Fin (1 + 1), f ((Fin.cons 1 ![α] : Fin (1 + 1) → K) i) = max (f α) 1 := by
  have hle : ∀ i : Fin (1 + 1), f ((Fin.cons 1 ![α] : Fin (1 + 1) → K) i) ≤ max (f α) 1 := by
    intro i
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, h1]
      exact le_max_right _ _
    | succ j =>
      rw [Fin.cons_succ, Subsingleton.elim j 0]
      exact le_max_left _ _
  rcases le_total (f α) 1 with hα | hα
  · refine mEq_57 hle 0 ?_
    rw [Fin.cons_zero, h1, max_eq_right hα]
  · refine mEq_57 hle (0 : Fin 1).succ ?_
    rw [Fin.cons_succ, max_eq_left hα]
    rfl
/-- 化简后证明FinitePlace。 -/
private theorem nonarchAbsValMax [NumberField K] (α : K) :
    (fun v : FinitePlace K => max (v α) 1).HasFiniteMulSupport := by
  rcases eq_or_ne α 0 with h0 | h0
  · simp only [h0, map_zero, max_eq_right (zero_le_one : (0 : ℝ) ≤ 1)]
    exact Function.hasFiniteMulSupport_one
  · exact (FinitePlace.hasFiniteMulSupport h0).max Function.hasFiniteMulSupport_one
/-- 整理多项式得和式恒等式。 -/
theorem relativeLogHeightCons_7 [NumberField K] (k : ℕ) (α : K) :
    relativeLogHeight (Fin.cons 1 (arithmeticRoth_66 k α) : Fin (k + 1 + 1) → K) = relativeLogHeight (Fin.cons 1 ![α] : Fin (1 + 1) → K) ^ k := by
  have hI : ∀ w : InfinitePlace K,
      infiniteNorm w (Fin.cons 1 (arithmeticRoth_66 k α) : Fin (k + 1 + 1) → K) = max (w α) 1 ^ k := fun w =>
    maxEq_114 w k α (map_one w) (map_pow w α) (apply_nonneg w α)
  have hI1 : ∀ w : InfinitePlace K, infiniteNorm w (Fin.cons 1 ![α] : Fin (1 + 1) → K) = max (w α) 1 := fun w =>
    maxEq_225 w α (map_one w)
  have hF : ∀ v : FinitePlace K,
      finiteNorm v (Fin.cons 1 (arithmeticRoth_66 k α) : Fin (k + 1 + 1) → K) = max (v α) 1 ^ k := fun v =>
    maxEq_114 v k α (map_one v) (map_pow v α) (apply_nonneg v α)
  have hF1Aux : ∀ v : FinitePlace K, finiteNorm v (Fin.cons 1 ![α] : Fin (1 + 1) → K) = max (v α) 1 := fun v =>
    maxEq_225 v α (map_one v)
  unfold relativeLogHeight
  simp only [hI, hI1, hF, hF1Aux]
  rw [mul_pow, finprod_pow (nonarchAbsValMax α), ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun w _ => ?_
  ring
/-- 整理多项式得formHeight恒等式。 -/
theorem formHeightEq_5 [NumberField K] (k : ℕ) (α : K) : formHeight (arithmeticRoth_66 k α) = k * formHeight ![α] := by
  unfold formHeight affHt
  rw [relativeLogHeightCons_7, Real.log_pow]
  ring
/-- 由formHeightEq_5推出该结论。 -/
theorem arithmeticRoth_95 : NumFieldFormHeightCond_11 := fun _ _ _ k α => (formHeightEq_5 k α).le
end Arithmetic.Roth.Subspace
end
end

/- P.M23802 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
variable {F : Type} [Field F] [NumberField F]
/-- 清分母后证明指数恒等式。 -/
theorem expFinrank_2 {n : ℕ} (α : Fin n → F) :
    Real.exp ((Module.finrank ℚ F : ℝ) * formHeight α) = relativeLogHeight (Fin.cons 1 α : Fin (n + 1) → F) := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hR : 0 < relativeLogHeight (Fin.cons 1 α : Fin (n + 1) → F) := zero_lt_one.trans_le (relativeLogHeightCons α)
  have hh : (Module.finrank ℚ F : ℝ) * formHeight α = Real.log (relativeLogHeight (Fin.cons 1 α : Fin (n + 1) → F)) := by
    rw [formHeight, affHt]
    field_simp
  rw [hh, Real.exp_log hR]
/-- 改写后证明和式的上界。 -/
theorem relativeLogHeightCons_5 (σ : F →+* ℝ) {n : ℕ} (α : Fin n → F) (i : Fin n) :
    |σ (α i)| ≤ relativeLogHeight (Fin.cons 1 α : Fin (n + 1) → F) := by
  classical
  set x : Fin (n + 1) → F := Fin.cons 1 α with hx
  set w₀ : InfinitePlace F := InfinitePlace.mk (Complex.ofRealHom.comp σ)
  have ha : w₀ (α i) = |σ (α i)| := by
    rw [InfinitePlace.apply]
    simp
  have h1 : w₀ (α i) ≤ infiniteNorm w₀ x := by
    unfold infiniteNorm
    exact le_ciSup_of_le (Set.finite_range fun k => w₀ (x k)).bddAbove i.succ
      (by rw [hx, Fin.cons_succ])
  have h2 : infiniteNorm w₀ x ≤ infiniteNorm w₀ x ^ w₀.mult :=
    le_self_pow₀ (infiniteNormCons w₀ α) InfinitePlace.mult_ne_zero
  have h3 : infiniteNorm w₀ x ^ w₀.mult ≤ ∏ w : InfinitePlace F, infiniteNorm w x ^ w.mult := by
    rw [← Finset.mul_prod_erase Finset.univ (fun w : InfinitePlace F => infiniteNorm w x ^ w.mult)
      (Finset.mem_univ w₀)]
    exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans (infiniteNormCons w₀ α)) _)
      (Finset.one_le_prod₀ fun w _ => one_le_pow₀ (infiniteNormCons w α))
  have h4 : ∏ w : InfinitePlace F, infiniteNorm w x ^ w.mult ≤ relativeLogHeight x := by
    unfold relativeLogHeight
    exact le_mul_of_one_le_right
      (Finset.prod_nonneg fun w _ => pow_nonneg (zero_le_one.trans (infiniteNormCons w α)) _)
      (one_le_finprod fun v => finiteNormCons v α)
  rw [← ha]
  exact h1.trans (h2.trans (h3.trans h4))
/-- 由线性关系推出round的上界。 -/
theorem roundLeAdd (r : ℝ) : |(round r : ℝ)| ≤ |r| + 1 / 2 := by
  have h1 := abs_sub_abs_le_abs_sub (round r : ℝ) r
  have h2 := abs_sub_round r
  rw [abs_sub_comm] at h1
  linarith
/-- 由多项式不等式推出该结论。 -/
theorem expFinrank : NumFieldConsRoundCond := by
  intro F _ _ n α σ q hq
  have hE : Real.exp ((Module.finrank ℚ F : ℝ) * formHeight α) = relativeLogHeight (Fin.cons 1 α : Fin (n + 1) → F) :=
    expFinrank_2 α
  have hE1 : 1 ≤ Real.exp ((Module.finrank ℚ F : ℝ) * formHeight α) := by
    rw [hE]; exact relativeLogHeightCons α
  have hq1Aux : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
  unfold arithmeticRoth_4
  refine ciSup_le fun k => ?_
  refine Fin.cases ?_ (fun i => ?_) k
  · simp only [consRound, Fin.cons_zero]
    nlinarith
  · simp only [consRound, Fin.cons_succ]
    have h1 := roundLeAdd ((q : ℝ) * σ (α i))
    have h2 : |σ (α i)| ≤ Real.exp ((Module.finrank ℚ F : ℝ) * formHeight α) := by
      rw [hE]; exact relativeLogHeightCons_5 σ α i
    rw [abs_mul] at h1
    have h3 : |(q : ℝ)| * |σ (α i)| ≤ |(q : ℝ)| * Real.exp ((Module.finrank ℚ F : ℝ) * formHeight α) :=
      mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    nlinarith
end Arithmetic.Roth.Subspace
end
end

/- P.M86584 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open Polynomial
/-- 整理多项式得范数的上界。 -/
private theorem evalLeNatDegree_10 (q : ℂ[X]) (a : ℂ) :
    ‖q.eval a‖ ≤ (1 + ‖a‖) ^ q.natDegree * q.mahlerMeasure := by
  rw [eval_eq_sum_range]
  calc ‖∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * a ^ i‖
      ≤ ∑ i ∈ Finset.range (q.natDegree + 1), ‖q.coeff i * a ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (q.natDegree + 1),
          ((q.natDegree.choose i : ℝ) * q.mahlerMeasure) * ‖a‖ ^ i := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_right (norm_coeff_le_choose_mul_mahlerMeasure i q) (by positivity)
    _ = (1 + ‖a‖) ^ q.natDegree * q.mahlerMeasure := by
        rw [add_comm 1 ‖a‖, add_pow, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [one_pow, mul_one]
        ring
/-- 由线性关系推出PolyNatDegreeCond_17。 -/
theorem polynomialAeval_4 : PolyNatDegreeCond_17 := by
  intro k P hk a β hβ
  have he : ∀ x : ℂ, Polynomial.aeval x P = (P.map (Int.castRingHom ℂ)).eval x := fun x => by
    rw [aeval_def, eval_map, algebraMap_int_eq]
  rw [he] at hβ ⊢
  set p := P.map (Int.castRingHom ℂ) with hp
  set q := p /ₘ (X - C β) with hq
  have hfac : (X - C β) * q = p := mul_divByMonic_eq_iff_isRoot.mpr hβ
  have htRank : p.eval a = (a - β) * q.eval a := by
    rw [← hfac, eval_mul, eval_sub, eval_X, eval_C]
  have hM : q.mahlerMeasure ≤ p.mahlerMeasure := by
    rw [← hfac, mahlerMeasure_mul, mahlerMeasure_X_sub_C]
    exact le_mul_of_one_le_left (mahlerMeasure_nonneg _) (le_max_left _ _)
  have hdegAux : q.natDegree ≤ k := by
    rw [hq, natDegree_divByMonic p (monic_X_sub_C β)]
    exact (Nat.sub_le _ _).trans (natDegree_map_le.trans hk)
  have h1 := le_max_left 1 ‖a‖
  have h2 := le_max_right 1 ‖a‖
  have hpowA : (1 + ‖a‖) ^ q.natDegree ≤ (2 * max 1 ‖a‖) ^ k :=
    (pow_le_pow_left₀ (by positivity) (by linarith) _).trans (pow_le_pow_right₀ (by linarith) hdegAux)
  rw [htRank, norm_mul]
  calc ‖a - β‖ * ‖q.eval a‖ ≤ ‖a - β‖ * ((1 + ‖a‖) ^ q.natDegree * q.mahlerMeasure) :=
        mul_le_mul_of_nonneg_left (evalLeNatDegree_10 q a) (norm_nonneg _)
    _ ≤ ‖a - β‖ * ((2 * max 1 ‖a‖) ^ k * p.mahlerMeasure) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hpowA hM (mahlerMeasure_nonneg _) (by positivity))
          (norm_nonneg _)
    _ = ‖a - β‖ * 2 ^ k * max 1 ‖a‖ ^ k * p.mahlerMeasure := by
        rw [mul_pow]
        ring
end Arithmetic.Roth.Subspace
end
end

/- P.M02406 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
variable {K : Type} [Field K] [NumberField K]
/-- 化简后证明succAux恒等式。 -/
private theorem unfoldAux_12 (n : ℕ) (r : Fin (n + 1)) (j : Fin n) :
    succAux (K := K) n r j = 0 ∨ succAux (K := K) n r j = 1 := by
  unfold succAux
  split_ifs <;> simp
/-- 化简后证明和式为一。 -/
private theorem oneEq_176 (w : InfinitePlace K) {m : ℕ} (y : Fin m → K)
    (hy : ∀ j, y j = 0 ∨ y j = 1) : infiniteNorm w (Fin.cons 1 y : Fin (m + 1) → K) = 1 := by
  unfold infiniteNorm
  refine le_antisymm (ciSup_le fun i => ?_)
    (Finite.le_ciSup_of_le (f := fun i => w ((Fin.cons 1 y : Fin (m + 1) → K) i)) 0 (by simp))
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · rcases hy k with h | h <;> simp [h]
/-- 化简后证明和式为一。 -/
private theorem oneEq_175 (v : FinitePlace K) {m : ℕ} (y : Fin m → K)
    (hy : ∀ j, y j = 0 ∨ y j = 1) : finiteNorm v (Fin.cons 1 y : Fin (m + 1) → K) = 1 := by
  unfold finiteNorm
  refine le_antisymm (ciSup_le fun i => ?_)
    (Finite.le_ciSup_of_le (f := fun i => v ((Fin.cons 1 y : Fin (m + 1) → K) i)) 0 (by simp))
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · rcases hy k with h | h <;> simp [h]
/-- 化简后证明formHeight为零。 -/
private theorem formHeightAux_7 (n : ℕ) (r : Fin (n + 1)) : formHeight (succAux (K := K) n r) = 0 := by
  unfold formHeight affHt relativeLogHeight
  simp [oneEq_176 _ _ (unfoldAux_12 (K := K) n r),
    oneEq_175 _ _ (unfoldAux_12 (K := K) n r)]
/-- 计算标准线性式组的高度，逐一消去局部上确界。 -/
theorem listHeightUnfold : NumFieldSuccCond := by
  intro K _ _ n
  have h : listHeight (succAux (K := K) n) = 0 := by
    unfold listHeight
    simp [formHeightAux_7]
  unfold listHeightLog
  rw [h, add_zero]
end Arithmetic.Roth.Subspace
end
end

/- P.M55587 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
/-- 用反证法证明CardCond_42。 -/
theorem cardCond_49 : CardCond_42 := by
  intro K _ k y hsum hy
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hy (funext h)
  let P : Finset (Fin k) → Prop := fun I => I.Nonempty ∧ (∀ i ∈ I, y i ≠ 0) ∧ ∑ i ∈ I, y i = 0
  have h₀ : P (Finset.univ.filter fun i => y i ≠ 0) := by
    refine ⟨⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩,
      fun i hi => (Finset.mem_filter.mp hi).2, ?_⟩
    rw [Finset.sum_filter_ne_zero]
    exact hsum
  obtain ⟨I, hI, hminAux⟩ := Finset.exists_min_image (Finset.univ.filter P) Finset.card
    ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀⟩⟩
  obtain ⟨hIneImpl, hMemPowerset, hInfinitePlaceBound⟩ := (Finset.mem_filter.mp hI).2
  refine ⟨I, ?_, hMemPowerset, hInfinitePlaceBound, ?_⟩
  · by_contra h
    obtain ⟨i, rfl⟩ : ∃ i, I = {i} := Finset.card_eq_one.mp (by have := hIneImpl.card_pos; omega)
    rw [Finset.sum_singleton] at hInfinitePlaceBound
    exact hMemPowerset i (Finset.mem_singleton_self i) hInfinitePlaceBound
  · intro J hJA hJne hNatDegreeEq_19
    have hJP : P J := ⟨hJne, fun i hi => hMemPowerset i (hJA.subset hi), hNatDegreeEq_19⟩
    have h₁ := hminAux J (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJP⟩)
    have h₂ := Finset.card_lt_card hJA
    omega
end Arithmetic.Roth.Subspace
end
end

/- P.M29651 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open Polynomial
/-- 改写后证明系数的上界。 -/
private theorem coeffLeCastRingHom {k : ℕ} {P : ℤ[X]} (hk : P.natDegree ≤ k)
    (j : ℕ) : |(P.coeff j : ℝ)| ≤ 2 ^ k * (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  have h1 := norm_coeff_le_choose_mul_mahlerMeasure j (P.map (Int.castRingHom ℂ))
  rw [coeff_map, eq_intCast, Complex.norm_intCast] at h1
  have h2 : (((P.map (Int.castRingHom ℂ)).natDegree.choose j : ℕ) : ℝ) ≤ 2 ^ k := by
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by norm_num) (natDegree_map_le.trans hk))
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (mahlerMeasure_nonneg _))
/-- 由hP推出PolyNatDegreeCond_13。 -/
theorem oneLeMahlerMeasureOfNeZeroUnfold : PolyNatDegreeCond_13 := by
  intro k P hP hk
  refine ⟨one_le_mahlerMeasure_of_ne_zero hP, ?_⟩
  unfold arithmeticRoth_4 formCoeffs
  exact ciSup_le fun j => coeffLeCastRingHom hk j
end Arithmetic.Roth.Subspace
end
end

/- P.M68786 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
/-- 改写后证明PolyNatDegreeCond_11。 -/
theorem polynomialAevalEqSumRange : PolyNatDegreeCond_11 := by
  intro F _ σ k α P hP
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hP),
    ← Fin.sum_univ_eq_sum_range (fun i => P.coeff i • σ α ^ i) (k + 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [arithmeticRoth_66, formCoeffs, map_pow, zsmul_eq_mul, mul_comm]
end Arithmetic.Roth.Subspace
end
end

/- P.M82843 -/
/- 对齐次线性式的高度求界，并控制例外子空间。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
/-- 改写后证明两项恒等式。 -/
theorem infinitePlaceNormEmbeddingEqEq_3 (w : InfinitePlace ℚ) (k : ℤ) : w (k : ℚ) = |(k : ℝ)| := by
  rw [← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast]
/-- 改写后证明和式为一。 -/
theorem infinitePlaceEqOne_2 : ∑ v : InfinitePlace ℚ, v.mult = 1 := by
  rw [InfinitePlace.sum_mult_eq, Module.finrank_self]
/-- 由整数约束推出w.mult为一。 -/
theorem multEqOne_2 (w : InfinitePlace ℚ) : w.mult = 1 := by
  have hle : w.mult ≤ ∑ v : InfinitePlace ℚ, v.mult :=
    Finset.single_le_sum (fun v _ => Nat.zero_le v.mult) (Finset.mem_univ w)
  have hpos : 0 < w.mult := w.mult_pos
  rw [infinitePlaceEqOne_2] at hle
  omega
/-- 化简后证明基数为一。 -/
theorem cardEqOne : Fintype.card (InfinitePlace ℚ) = 1 := by
  have hs := infinitePlaceEqOne_2
  simp only [multEqOne_2, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one] at hs
  exact hs
/-- 改写后证明Nonempty。 -/
theorem infinitePlaceAux_31 : Nonempty (InfinitePlace ℚ) :=
  Fintype.card_pos_iff.mp (by rw [cardEqOne]; exact Nat.one_pos)
/-- 改写后证明至多为一。 -/
theorem oneBound_154 (v : FinitePlace ℚ) (k : ℤ) : v (k : ℚ) ≤ 1 := by
  have h := FinitePlace.norm_le_one ℚ v.maximalIdeal (k : 𝓞 ℚ)
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]
  simpa using h
/-- 改写后证明两项为一。 -/
theorem oneEq_277 (v : FinitePlace ℚ) : v (1 : ℚ) = 1 := by
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply, map_one, norm_one]
/-- 化简后证明finiteNorm为一。 -/
theorem finiteNormEqOne_3 {n : ℕ} (v : FinitePlace ℚ) (z : Fin n → ℤ) (i₀ : Fin n)
    (h1 : z i₀ = 1) : finiteNorm v (fun i => (z i : ℚ)) = 1 := by
  have : Nonempty (Fin n) := ⟨i₀⟩
  apply le_antisymm
  · exact ciSup_le fun i => oneBound_154 v (z i)
  · have h := le_ciSup (Set.finite_range fun i => v (z i : ℚ)).bddAbove i₀
    simp only [h1, Int.cast_one, oneEq_277] at h
    exact h
/-- 化简后证明infiniteNorm恒等式。 -/
theorem infiniteNormEq_2 {n : ℕ} (w : InfinitePlace ℚ) (z : Fin n → ℤ) :
    infiniteNorm w (fun i => (z i : ℚ)) = arithmeticRoth_4 z := by
  unfold infiniteNorm arithmeticRoth_4
  simp only [infinitePlaceNormEmbeddingEqEq_3]
/-- 改写后证明relativeLogHeight恒等式。 -/
theorem relativeLogHeightEq_3 {n : ℕ} (z : Fin n → ℤ) (i₀ : Fin n) (h1 : z i₀ = 1) :
    relativeLogHeight (fun i => (z i : ℚ)) = arithmeticRoth_4 z := by
  have hw : ∀ w : InfinitePlace ℚ, infiniteNorm w (fun i => (z i : ℚ)) ^ w.mult = arithmeticRoth_4 z := fun w => by
    rw [multEqOne_2, pow_one, infiniteNormEq_2]
  unfold relativeLogHeight
  rw [finprod_congr fun v => finiteNormEqOne_3 v z i₀ h1, finprod_one, mul_one,
    Finset.prod_congr rfl fun w _ => hw w, Finset.prod_const, Finset.card_univ,
    cardEqOne, pow_one]
/-- 改写后证明affHt恒等式。 -/
theorem affineHeightEqLog_2 {n : ℕ} (z : Fin n → ℤ) (i₀ : Fin n) (h1 : z i₀ = 1) :
    affHt (fun i => (z i : ℚ)) = Real.log (arithmeticRoth_4 z) := by
  unfold affHt
  rw [relativeLogHeightEq_3 z i₀ h1, Module.finrank_self, Nat.cast_one, div_one]
/-- 改写后证明arithmeticRoth_4恒等式。 -/
theorem mEq_42 {n : ℕ} (z : Fin n → ℤ) (M : ℝ) (j : Fin n) (hj : |(z j : ℝ)| = M)
    (h : ∀ i, |(z i : ℝ)| ≤ M) : arithmeticRoth_4 z = M := by
  have : Nonempty (Fin n) := ⟨j⟩
  apply le_antisymm (ciSup_le h)
  rw [← hj]
  exact le_ciSup (Set.finite_range fun i => |(z i : ℝ)|).bddAbove j
/-- 有理数域的判别式等于一，所以其绝对值的对数为零。 -/
theorem logEqZero_11 : Real.log |(discr ℚ : ℝ)| = 0 := by
  rw [NumberField.discr_rat]; simp
/-- 由线性关系推出所需的N存在。 -/
theorem oneLeLog_36 (B : ℝ) : ∃ N : ℕ, 1 ≤ N ∧ B < Real.log N := by
  refine ⟨⌈Real.exp B⌉₊ + 1, by omega, ?_⟩
  have h : Real.exp B < ((⌈Real.exp B⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.le_ceil (Real.exp B)]
  have := Real.log_lt_log (Real.exp_pos B) h
  rwa [Real.log_exp] at this
/-- 逐点定义singleAux_40。 -/
def singleAux_40 : Fin 3 → Fin 3 → ℚ := fun r => Pi.single r 1
/-- 化简后证明singleAux_40恒等式。 -/
theorem singleEq_127 (r : Fin 3) (x : Fin 3 → ℚ) : singleAux_40 r ⬝ᵥ x = x r := by
  simp [singleAux_40, dotProduct, Pi.single_apply]
/-- 逐点验证LinearIndependent。 -/
theorem linearIndependentSingle : LinearIndependent ℚ singleAux_40 := by
  convert (Pi.basisFun ℚ (Fin 3)).linearIndependent using 1
  funext r
  simp [singleAux_40]
/-- 化简后证明Frames。 -/
theorem framesGt :
    Frames singleAux_40 (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) :=
  ⟨fun _ => linearIndependentSingle, fun v hvAux => by simp at hvAux⟩
/-- 分情形证明formHeight为零。 -/
theorem formHeightEqZero_2 (r : Fin 3) : formHeight (singleAux_40 r) = 0 := by
  have e : (Fin.cons 1 (singleAux_40 r) : Fin (3 + 1) → ℚ) =
      fun i => (((Fin.cons (1 : ℤ) (Pi.single r (1 : ℤ)) : Fin (3 + 1) → ℤ) i : ℤ) : ℚ) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · by_cases h : j = r <;> simp [singleAux_40, h]
  have hb : ∀ i, |(((Fin.cons (1 : ℤ) (Pi.single r (1 : ℤ)) : Fin (3 + 1) → ℤ) i : ℤ) : ℝ)| ≤ 1 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · by_cases h : j = r <;> simp [h]
  unfold formHeight
  rw [e, affineHeightEqLog_2 _ 0 (by simp), mEq_42 _ 1 0 (by simp) hb, Real.log_one]
/-- 化简后证明listHeight为零。 -/
theorem listHeightEqZero : listHeight singleAux_40 = 0 := by
  unfold listHeight
  simp [formHeightEqZero_2]
/-- 改写后证明prodMemF为一。 -/
theorem singleEqOne_6 : prodMemF singleAux_40 (∅ : Finset (FinitePlace ℚ)) = 1 := by
  unfold prodMemF idealAbsNorm
  rw [listHeightEqZero, logEqZero_11, Finset.prod_empty, Real.log_one]
  norm_num
/-- 改写后证明listHeightLog_2为一。 -/
theorem singleEqOne_7 : listHeightLog_2 singleAux_40 = 1 := by
  unfold listHeightLog_2
  rw [listHeightEqZero, logEqZero_11]
  norm_num
/-- 改写后证明lhs为零。 -/
theorem lhsEqZero (x : Fin 3 → ℚ) (hx : x 2 = 0) :
    lhs singleAux_40 (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) x = 0 := by
  obtain ⟨w⟩ := infinitePlaceAux_31
  have h0 : w (0 : ℚ) = 0 := by simp
  unfold lhs
  rw [Finset.prod_empty, mul_one]
  refine Finset.prod_eq_zero (Finset.mem_univ w) (Finset.prod_eq_zero (Finset.mem_univ 2) ?_)
  simp only [id, singleEq_127, hx, multEqOne_2, pow_one]
  rw [h0, zero_div]
/-- 取arithmeticRoth_114为![1, N, 0]。 -/
def arithmeticRoth_114 (N : ℕ) : Fin 3 → ℤ := ![1, N, 0]
/-- 取arithmeticRoth_109为![0, 0, 1]。 -/
def arithmeticRoth_109 : Fin 3 → ℤ := ![0, 0, 1]
/-- 定义arithmeticRoth_103的取值规则。 -/
def arithmeticRoth_103 (N : ℕ) : Fin 3 → ℤ := ![1, N, -((N : ℤ) + 1)]
/-- 化简后证明arithmeticRoth_4恒等式。 -/
theorem nEq_49 (N : ℕ) (hN : 1 ≤ N) : arithmeticRoth_4 (arithmeticRoth_114 N) = N := by
  refine mEq_42 _ _ 1 (by simp [arithmeticRoth_114]) fun i => ?_
  fin_cases i <;> simp [arithmeticRoth_114, hN]
/-- 化简后证明arithmeticRoth_4为一。 -/
theorem oneEq_376 : arithmeticRoth_4 arithmeticRoth_109 = 1 := by
  refine mEq_42 _ _ 2 (by simp [arithmeticRoth_109]) fun i => ?_
  fin_cases i <;> simp [arithmeticRoth_109]
/-- 改写后证明arithmeticRoth_4恒等式。 -/
theorem addEq_662 (N : ℕ) : arithmeticRoth_4 (arithmeticRoth_103 N) = (N : ℝ) + 1 := by
  have h0 : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
  have hj : |((arithmeticRoth_103 N 2 : ℤ) : ℝ)| = (N : ℝ) + 1 := by
    show |(((-((N : ℤ) + 1)) : ℤ) : ℝ)| = _
    push_cast
    rw [abs_neg, abs_of_nonneg h0]
  refine mEq_42 _ _ 2 hj fun i => ?_
  fin_cases i
  · simp [arithmeticRoth_103]
  · simp [arithmeticRoth_103]
  · exact hj.le
/-- 改写后证明所需的x存在。 -/
theorem affineHeightDistinct_5 (t : ℕ) (B : ℝ) :
    ∃ x : Fin 3 → ℚ, x ≠ 0 ∧
      lhs singleAux_40 (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) x ≤
        relativeLogHeight x ^ (-(((3 : ℕ) : ℝ) + 1 / ((t : ℝ) + 1))) ∧
      B < affHt x ∧ ∃ y : Fin 3 → ℚ, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affHt y = 0 := by
  obtain ⟨N, hN, hB⟩ := oneLeLog_36 B
  refine ⟨fun i => (arithmeticRoth_114 N i : ℚ), ?_, ?_, ?_, fun i => (arithmeticRoth_109 i : ℚ), ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp [arithmeticRoth_114] at this
  · rw [lhsEqZero _ (by simp [arithmeticRoth_114]),
      relativeLogHeightEq_3 (arithmeticRoth_114 N) 0 (by simp [arithmeticRoth_114]), nEq_49 N hN]
    positivity
  · rwa [affineHeightEqLog_2 (arithmeticRoth_114 N) 0 (by simp [arithmeticRoth_114]), nEq_49 N hN]
  · intro h
    have := congrFun h 2
    simp [arithmeticRoth_109] at this
  · simp [dotProduct, Fin.sum_univ_three, arithmeticRoth_114, arithmeticRoth_109]
  · rw [affineHeightEqLog_2 arithmeticRoth_109 2 (by simp [arithmeticRoth_109]), oneEq_376, Real.log_one]
/-- 改写后证明维数恒等式。 -/
theorem affineHeightDistinct_4 (t A : ℕ) :
    Module.finrank ℚ ℚ = 1 ∧
      Frames singleAux_40 (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) ∧
      ∃ x : Fin 3 → ℚ, x ≠ 0 ∧
        lhs singleAux_40 (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) x ≤
          relativeLogHeight x ^ (-(((3 : ℕ) : ℝ) + 1 / ((t : ℝ) + 1))) ∧
        (A : ℝ) * prodMemF singleAux_40 (∅ : Finset (FinitePlace ℚ)) < affHt x ∧
        ∃ y : Fin 3 → ℚ, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧
          affHt y ≤ A * prodMemF singleAux_40 (∅ : Finset (FinitePlace ℚ)) := by
  obtain ⟨x, hx, hl, hB, y, hy, hxy, hy0⟩ :=
    affineHeightDistinct_5 t ((A : ℝ) * prodMemF singleAux_40 (∅ : Finset (FinitePlace ℚ)))
  refine ⟨Module.finrank_self ℚ, framesGt, x, hx, hl, hB, y, hy, hxy, ?_⟩
  rw [hy0, singleEqOne_6]
  positivity
/-- 改写后证明维数恒等式。 -/
theorem logDistinct_6 (t A : ℕ) :
    Module.finrank ℚ ℚ = 1 ∧ LinearIndependent ℚ (fun i : Fin 3 => singleAux_40 (id i)) ∧
      ∃ x : Fin 3 → ℤ, x ≠ 0 ∧
        ∏ i : Fin 3, ‖∑ j : Fin 3, (Rat.castHom ℂ) (singleAux_40 (id i) j) * (x j : ℂ)‖ ≤
          arithmeticRoth_4 x ^ (-(1 / ((t : ℝ) + 1))) ∧
        (A : ℝ) * listHeightLog_2 singleAux_40 < Real.log (arithmeticRoth_4 x) ∧
        ∃ y : Fin 3 → ℤ, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ Real.log (arithmeticRoth_4 y) ≤ A * listHeightLog_2 singleAux_40 := by
  obtain ⟨N, hN, hB⟩ := oneLeLog_36 ((A : ℝ) * listHeightLog_2 singleAux_40)
  refine ⟨Module.finrank_self ℚ, linearIndependentSingle, arithmeticRoth_114 N, ?_, ?_, ?_,
    arithmeticRoth_109, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp [arithmeticRoth_114] at this
  · rw [Finset.prod_eq_zero (Finset.mem_univ 2)
      (by simp [singleAux_40, Pi.single_apply, arithmeticRoth_114]),
      nEq_49 N hN]
    positivity
  · rwa [nEq_49 N hN]
  · intro h
    have := congrFun h 2
    simp [arithmeticRoth_109] at this
  · simp [dotProduct, Fin.sum_univ_three, arithmeticRoth_114, arithmeticRoth_109]
  · rw [oneEq_376, Real.log_one, singleEqOne_7]
    positivity
/-- 整理多项式得和式为零。 -/
theorem sumEqZero_44 (N : ℕ) : ∑ i : Fin 3, (arithmeticRoth_103 N i : ℚ) = 0 := by
  simp [Fin.sum_univ_three, arithmeticRoth_103]
  ring
/-- 分情形证明NoVanishingSubsum。 -/
theorem univCond_4 (N : ℕ) (hN : 1 ≤ N) :
    NoVanishingSubsum (n := 2) (fun i : Fin 3 => (arithmeticRoth_103 N i : ℚ)) := by
  have hN' : (1 : ℚ) ≤ N := by exact_mod_cast hN
  intro I hNeA huniv
  have e : ∑ i ∈ I, (arithmeticRoth_103 N i : ℚ) =
      ∑ i : Fin 3, if i ∈ I then (arithmeticRoth_103 N i : ℚ) else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [e, Fin.sum_univ_three]
  by_cases h0 : (0 : Fin 3) ∈ I <;> by_cases h1 : (1 : Fin 3) ∈ I <;>
    by_cases h2 : (2 : Fin 3) ∈ I
  · exact absurd (Finset.eq_univ_of_forall fun i => by fin_cases i <;> assumption) huniv
  all_goals first
    | (obtain ⟨i, hi⟩ := hNeA; fin_cases i <;> contradiction)
    | (simp only [h0, h1, h2, ite_true, ite_false]
       simp only [arithmeticRoth_103, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
         Matrix.cons_val_two, Matrix.tail_cons]
       push_cast
       intro h
       linarith)
/-- 由线性关系推出所需的x存在。 -/
theorem sumEqUnivCond (B : ℝ) :
    ∃ x : Fin 3 → ℚ, ∑ i, x i = 0 ∧ NoVanishingSubsum (n := 2) x ∧ B < affHt x := by
  obtain ⟨N, hN, hB⟩ := oneLeLog_36 B
  refine ⟨fun i => (arithmeticRoth_103 N i : ℚ), sumEqZero_44 N,
    univCond_4 N hN, ?_⟩
  rw [affineHeightEqLog_2 (arithmeticRoth_103 N) 0 (by simp [arithmeticRoth_103]), addEq_662 N]
  exact hB.trans (Real.log_lt_log (by exact_mod_cast hN) (by linarith))
/-- 逐点验证所需的c存在。 -/
theorem univDistinct_2 {n : ℕ} (y : Fin n → ℚ) (hy : y ≠ 0) :
    ∃ (c : ℚ) (z : Fin n → ℤ), c ≠ 0 ∧ Finset.univ.gcd z = 1 ∧ y = c • fun i => (z i : ℚ) := by
  classical
  have hD : (∏ j, ((y j).den : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => by exact_mod_cast (y j).den_ne_zero
  obtain ⟨w, hw⟩ : ∃ w : Fin n → ℤ, ∀ i, (w i : ℚ) = (∏ j, ((y j).den : ℚ)) * y i := by
    refine ⟨fun i => (y i).num * ∏ j ∈ Finset.univ.erase i, ((y j).den : ℤ), fun i => ?_⟩
    have hp : ((y i).den : ℚ) * ∏ j ∈ Finset.univ.erase i, ((y j).den : ℚ) =
        ∏ j, ((y j).den : ℚ) :=
      Finset.mul_prod_erase _ (fun j => ((y j).den : ℚ)) (Finset.mem_univ i)
    push_cast
    rw [← hp, ← Rat.mul_den_eq_num]
    ring
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
  have : Nonempty (Fin n) := ⟨i₀⟩
  obtain ⟨z, hz, hgcd⟩ := Finset.extract_gcd w Finset.univ_nonempty
  have hg : ((Finset.univ.gcd w : ℤ) : ℚ) ≠ 0 := by
    intro h0
    have h1 : w i₀ = 0 :=
      Finset.gcd_eq_zero_iff.mp (by exact_mod_cast h0) i₀ (Finset.mem_univ _)
    have h2 := hw i₀
    rw [h1, Int.cast_zero] at h2
    exact mul_ne_zero hD hi₀ h2.symm
  refine ⟨((Finset.univ.gcd w : ℤ) : ℚ) / ∏ j, ((y j).den : ℚ), z, div_ne_zero hg hD, hgcd, ?_⟩
  funext i
  have h1 := hw i
  rw [hz i (Finset.mem_univ i)] at h1
  push_cast at h1
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hD]
  linear_combination -h1
/-- 改写后证明relativeLogHeight恒等式。 -/
private theorem relativeLogHeightOfNonzero {K : Type} [Field K] [NumberField K] {n : ℕ} (x : Fin n → K)
    (hx : x ≠ 0) : relativeLogHeight x = Height.mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl
/-- 改写后证明affHt恒等式。 -/
theorem affineHeightEqLog_3 {n : ℕ} [Nonempty (Fin n)] (c : ℚ) (z : Fin n → ℤ) (hc : c ≠ 0)
    (hz : Finset.univ.gcd z = 1) :
    affHt (c • fun i => (z i : ℚ)) = Real.log (((⨆ i, |z i| : ℤ)) : ℝ) := by
  have hz0Aux : (fun i => (z i : ℚ)) ≠ 0 := by
    intro h
    apply one_ne_zero (α := ℤ)
    rw [← hz]
    refine Finset.gcd_eq_zero_iff.mpr fun i _ => ?_
    have := congrFun h i
    simpa using this
  unfold affHt
  rw [relativeLogHeightOfNonzero _ (smul_ne_zero hc hz0Aux), Height.mulHeight_smul_eq_mulHeight _ hc,
    Module.finrank_self, Nat.cast_one, div_one,
    show (fun i => (z i : ℚ)) = Int.cast ∘ z from rfl, Rat.mulHeight_eq_max_abs_of_gcd_eq_one hz]
/-- 取arithmeticRoth_120为![1, N, (N : ℤ) ^ 2]。 -/
def arithmeticRoth_120 (N : ℕ) : Fin 3 → ℤ := ![1, N, (N : ℤ) ^ 2]
/-- 由整数约束推出两项恒等式。 -/
theorem aEq_177 (N : ℕ) (hN : 1 ≤ N) (a b c : ℤ) (ha : |a| < N)
    (hb : |b| < N) (h : a + b * N + c * (N : ℤ) ^ 2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have inlInr : (N : ℤ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have ha0 : a = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-(b + c * N), by linear_combination h⟩ ha
  subst ha0
  have h' : b + c * N = 0 := by
    have h2 : (N : ℤ) * (b + c * N) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left inlInr
  have hb0Aux : b = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-c, by linear_combination h'⟩ hb
  subst hb0Aux
  refine ⟨rfl, rfl, ?_⟩
  have h3 : c * N = 0 := by linear_combination h'
  exact (mul_eq_zero.mp h3).resolve_right inlInr
/-- 改写后证明对数的上界。 -/
theorem logLeAffineHeight (N : ℕ) (hN : 1 ≤ N) (y : Fin 3 → ℚ) (hy : y ≠ 0)
    (hyx : y ⬝ᵥ (fun i => (arithmeticRoth_120 N i : ℚ)) = 0) : Real.log N ≤ affHt y := by
  obtain ⟨c, z, hc, hz, hyz⟩ := univDistinct_2 y hy
  subst hyz
  rw [affineHeightEqLog_3 c z hc hz]
  have hrel : z 0 + z 1 * N + z 2 * (N : ℤ) ^ 2 = 0 := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, arithmeticRoth_120,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons] at hyx
    push_cast at hyx
    have h1 : c * (((z 0 + z 1 * N + z 2 * (N : ℤ) ^ 2 : ℤ)) : ℚ) = 0 := by
      push_cast
      linear_combination hyx
    exact_mod_cast (mul_eq_zero.mp h1).resolve_left hc
  have hM : ∀ i, |z i| ≤ ⨆ j, |z j| := fun i =>
    le_ciSup (Set.finite_range fun j => |z j|).bddAbove i
  have hNM : (N : ℤ) ≤ ⨆ j, |z j| := by
    refine not_lt.mp fun hlt => ?_
    obtain ⟨h0, h1, h2⟩ := aEq_177 N hN (z 0) (z 1) (z 2)
      ((hM 0).trans_lt hlt) ((hM 1).trans_lt hlt) hrel
    have h3 : Finset.univ.gcd z = 0 :=
      Finset.gcd_eq_zero_iff.mpr fun i _ => by fin_cases i <;> assumption
    rw [hz] at h3
    exact one_ne_zero h3
  exact Real.log_le_log (by exact_mod_cast hN) (by exact_mod_cast hNM)
/-- 由多项式不等式推出arithmeticRoth_4恒等式。 -/
theorem powEq_769 (N : ℕ) (hN : 1 ≤ N) : arithmeticRoth_4 (arithmeticRoth_120 N) = (N : ℝ) ^ 2 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hPowBd4 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hj : |((arithmeticRoth_120 N 2 : ℤ) : ℝ)| = (N : ℝ) ^ 2 := by
    show |((((N : ℤ) ^ 2) : ℤ) : ℝ)| = _
    push_cast
    exact abs_of_nonneg (by positivity)
  refine mEq_42 _ _ 2 hj fun i => ?_
  fin_cases i
  · show |(((1 : ℤ)) : ℝ)| ≤ _
    rw [Int.cast_one, abs_one]
    exact hN2
  · show |(((N : ℤ)) : ℝ)| ≤ _
    rw [Int.cast_natCast, Nat.abs_cast]
    exact hPowBd4
  · exact hj.le
/-- 改写后证明listHeightLog为一。 -/
theorem singleEqOne_3 : listHeightLog singleAux_40 = 1 := by
  unfold listHeightLog
  rw [listHeightEqZero, logEqZero_11]
  norm_num
/-- 由多项式不等式推出所需的x存在。 -/
theorem singleDistinct (A : ℕ) :
    ∃ x : Fin 3 → ℚ, x ≠ 0 ∧
      (∀ y : Fin 3 → ℚ, y ≠ 0 → affHt y ≤ A * listHeightLog singleAux_40 → y ⬝ᵥ x ≠ 0) ∧
      (A : ℝ) * listHeightLog singleAux_40 < affHt x := by
  obtain ⟨N, hN, hB⟩ := oneLeLog_36 ((A : ℝ) * listHeightLog singleAux_40)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨fun i => (arithmeticRoth_120 N i : ℚ), ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp [arithmeticRoth_120] at this
  · intro y hy hyA hyx
    have := logLeAffineHeight N hN y hy hyx
    linarith
  · rw [affineHeightEqLog_2 (arithmeticRoth_120 N) 0 (by simp [arithmeticRoth_120]), powEq_769 N hN]
    exact hB.trans_le (Real.log_le_log (by linarith) (by nlinarith))
end Arithmetic.Roth.Subspace
end
end

/- P.M37572 -/
/- 限制标量，将数域中的数据转回有理数。 -/
section
namespace Arithmetic.E.PosMatSubD
open Arithmetic Arithmetic.modularCard
/-- 由1推出PrimrecCond。 -/
theorem primrecUnpaired : PrimrecCond := Primrec₂.unpaired'.1 Nat.Primrec.pow
/-- 由hf推出该结论。 -/
theorem coeffEqPrimrec : PrimcodableComputableCond := fun _ _ _ _ hf hg =>
  ⟨coeffEq hf hg, coeffMemW hf hg, computableGtPow hf hg, Primrec.nat_max.to_comp.comp hf hg, Primrec.nat_sub.to_comp.comp hf hg⟩
/-- 用归纳法证明该结论。 -/
theorem keyRec : PrimcodableComputableCond_2 := by
  intro α _ f m n hf hm hn
  have key : ∀ (k a : ℕ), Nat.rec (motive := fun _ => ℕ) a (fun _ IH => f IH) k = f^[k] a := by
    intro k a
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ← ih]
  exact (Computable.nat_rec (h := fun _ p => f p.2) hm hn
    (hf.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun x => key _ _
/-- 用归纳法证明ComputableTowerCond。 -/
theorem keyTower : ComputableTowerCond := by
  have key : ∀ m n : ℕ, (fun y => 2 ^ y)^[m] n = tower m n := by
    intro m n
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl
  exact (keyRec (ℕ × ℕ) (fun y => 2 ^ y) Prod.fst Prod.snd (computableGtPow (computableGtC 2) Computable.id) Computable.fst
    Computable.snd).of_eq fun p => key _ _
end Arithmetic.E.PosMatSubD
end

/- P.M53298 -/
/- 研究高度估计所需的辅助条件。 -/
section
noncomputable section
namespace Arithmetic.V
open NumberField Height Module AbcStatement
/-- 把各导子作用于各项所得的对数导数排列为方阵，再取行列式。 -/
def matrixDet_2 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] (d : ι → Derivation ℚ K K) (u : ι → K) :
    K := (Matrix.of fun a i => d a (u i) / u i).det
/-- 汇集A、φ等数据。 -/
structure PtA (K F : Type) [Field K] [Field F] where
  A : Subring K
  φ : A →+* F
open Classical in
/-- 在点的定义环中按给定同态求值，其余元素的值规定为零。 -/
def PtA.val {K F : Type} [Field K] [Field F] (z : PtA K F) (y : K) : F := if h : y ∈ z.A then z.φ ⟨y, h⟩ else 0
open Classical in
/-- 在无穷处计入重数，在有限处按出现的非单位坐标扣除素理想范数的对数。 -/
def infinitePlaceMult {F B ι : Type} [Field F] [NumberField F] (j : B → F) (u : B → ι → F) (a : InfinitePlace F → B)
    (b : FinitePlace F → B) : ℝ :=
  ∑ v : InfinitePlace F, v.mult * Real.log (v (j (a v))) +
    ∑ᶠ w : FinitePlace F, (Real.log (w (j (b w))) -
      if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)
/-- 汇集K、κ等数据。 -/
structure FieldCharZeroCharZeroContractionData : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  κ : IntermediateField ℚ K
  contractionAux : κ.FG
  fg : (⊤ : IntermediateField κ K).FG
  s : ℕ
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  D : Fin s → Derivation ℚ K K
  vertical : ∀ i, ∀ x ∈ κ, D i x = 0
  dual : ∀ i j, D i (T j) = if i = j then 1 else 0
/-- 取CarrierProjection53298为T。 -/
private abbrev CarrierProjection53298 {T : Sort*} (_ : T) := T
/-- 给出field的实例。 -/
instance instFieldProjection53298Part1 : CarrierProjection53298 @FieldCharZeroCharZeroContractionData.field := @FieldCharZeroCharZeroContractionData.field
/-- 给出charZero的实例。 -/
instance instFieldProjection53298Part2 : CarrierProjection53298 @FieldCharZeroCharZeroContractionData.charZero := @FieldCharZeroCharZeroContractionData.charZero
/-- 要求所需的J₀存在。 -/
def ArithCond_64 : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ J₀ Q : ℕ, NumFieldFinrankCond_11 d ι κ n s k J₀ Q
/-- 要求所需的D存在。 -/
def DualCond_2 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K),
  IsTranscendenceBasis κ T →
    ∃ D : Fin s → Derivation ℚ K K, (∀ i, ∀ x ∈ κ, D i x = 0) ∧ ∀ i j, D i (T j) = if i = j then 1 else 0
/-- 要求所需的ψ存在。 -/
def CharZeroIntermediateFieldCond_11 : Prop := ∀ (X : FieldCharZeroCharZeroContractionData) (K₀ : Type) [Field K₀] [CharZero K₀],
  (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ) (evalEqPoly : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀))
  (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), (∀ a i, u a i ≠ 0) →
  (∀ a, matrixDet_2 evalEqPoly (u a) ≠ 0) →
    ∃ (ψ : X.K) (S G : Finset X.K) (N : ℕ), (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ ψ ∈ G ∧
      ∀ (F : Type) [Field F] (z : PtA X.K F), (∀ g ∈ G, g ∈ z.A) → z.val ψ ≠ 0 ∧
        ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ c ∈ S, w (z.val c) ≤ μ) → ∀ a, ∃ e : Fin X.s → Fin n,
          z.val (matrixDet_2 X.D (ι ∘ u a ∘ e)) ≠ 0 ∧
          w (z.val ψ * z.val (ι (matrixDet_2 evalEqPoly (u a)))) ≤ N * μ * w (z.val (matrixDet_2 X.D (ι ∘ u a ∘ e))) ∧
          (IsNonarchimedean w →
            w (z.val ψ * z.val (ι (matrixDet_2 evalEqPoly (u a)))) ≤ μ * w (z.val (matrixDet_2 X.D (ι ∘ u a ∘ e))))
/-- 要求所需的S存在。 -/
def MatFld (𝒟 : Set ℕ) : Prop := ∀ (X : FieldCharZeroCharZeroContractionData), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β i, ξ β i ≠ 0) → (∀ β, matrixDet_2 X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ,
      ∀ d ∈ 𝒟, ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (z : PtA X.K F) (J : ℝ), (∀ g ∈ G, g ∈ z.A) → 1 + Real.log |(discr F : ℝ)| ≤ ρ * J →
          (∀ y ∈ S, ht (z.val y) ≤ ρ * J) → (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
          δ * d * J ≤ infinitePlaceMult (fun β => z.val (matrixDet_2 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          ∃ H : MvPolynomial (Fin X.s) F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ c * J) ∧
            MvPolynomial.eval (fun i => z.val (X.T i)) H = 0
/-- 要求所需的G存在。 -/
def PairNumFieldCond_2 (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ (P : Pair) (B : Type) [Fintype B] (u : B → Fin P.n → P.K),
  (∀ β i, u β i ≠ 0) → (∀ β, P.matrixDet (u β) ≠ 0) → ∀ ε > (0 : ℝ),
    ∃ G : Finset P.K, ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ z : PtA P.K F, (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : P.K) ∈ z.A) → ∀ a b,
        infinitePlaceMult (fun β => z.val (P.matrixDet (u β))) (fun β i => z.val (u β i)) a b ≤
          ε * logHeight (fun i => z.val (P.x i)) + err C (Real.log |(discr F : ℝ)|)
/-- 要求所需的U存在。 -/
def PairCond_12 (𝒟 : Set ℕ) : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.AevalCondMatrixDetCond m k (f i)) →
  ∀ ε > 0, ∃ U : P.SubalgebraPairData f, ∀ d ∈ 𝒟, ∃ C : ℝ, P.NumFieldFinrankCond_43 m k U d ε fun L => C * (1 + L)
/-- 要求MatFld。 -/
def UnivDualCondCond : Prop := ArithCond_64 → ∀ d, MatFld {d}
/-- 要求MatFld。 -/
def UnivDualCondCond_2 : Prop := ArithCond_64 → MatFld Set.univ
/-- 要求PairNumFieldCond_2。 -/
def AbcRelativeFixedDegreeCond : Prop := DualCond_2 → CharZeroIntermediateFieldCond_11 → ∀ 𝒟, MatFld 𝒟 → PairNumFieldCond_2 𝒟 fun C L => C * (1 + L)
/-- 要求PairCond_12。 -/
def GermCond : Prop := ∀ 𝒟, (PairNumFieldCond_2 𝒟 fun C L => C * (1 + L)) → PairCond_12 𝒟
/-- 要求PairCond_3。 -/
def UniformCond_4 : Prop := (∀ d, PairNumFieldCond_2 {d} fun C L => L + C) → PairCond_3
/-- 要求IsCMCondCurvesCond。 -/
def UniformCond_15 : Prop := PairCond_2 → IsCMCondCurvesCond
/-- 要求MvPolyIsHomogCond_15。 -/
def UniformCond_13 : Prop := PairCond_2 → MvPolyIsHomogCond_15
/-- 要求该结论。 -/
def MonotoneCondExplicitCond : Prop := IsCMCondCurvesCond → NumFieldMvPolyCond_32
/-- 要求PairCond_2等条件同时成立。 -/
def UniformCond : Prop := (PairCond_2 → Uniform) ∧ (PairCond_3 → SharpInequalityAtCond)
/-- 由定义得PairCond_2。 -/
theorem dualContraction_3 (maxAux_9 : ArithCond_64) (dual : DualCond_2) (contraction : CharZeroIntermediateFieldCond_11) (gate : UnivDualCondCond)
    (algebraicIndependentGtIdeal : AbcRelativeFixedDegreeCond) (valuationCondIff : GermCond) : PairCond_2 := fun P m k N f hf d ε hε =>
  let ⟨U, hU⟩ := valuationCondIff _ (algebraicIndependentGtIdeal dual contraction _ (gate maxAux_9 d)) P m k N f hf ε hε
  let ⟨C, hC⟩ := hU d rfl
  ⟨U, C, hC⟩
/-- 由hf推出PairCond_4。 -/
theorem dualContraction_2 (maxAux_9 : ArithCond_64) (dual : DualCond_2) (contraction : CharZeroIntermediateFieldCond_11) (gate : UnivDualCondCond_2)
    (algebraicIndependentGtIdeal : AbcRelativeFixedDegreeCond) (valuationCondIff : GermCond) : PairCond_4 := fun P m k N f hf ε hε =>
  let ⟨U, hU⟩ := valuationCondIff _ (algebraicIndependentGtIdeal dual contraction _ (gate maxAux_9)) P m k N f hf ε hε
  ⟨U, fun d => hU d trivial⟩
end Arithmetic.V
end
end

/- P.M08593 -/
/- 研究高度估计所需的辅助条件。 -/
section
noncomputable section
namespace Arithmetic.V.RationalAbc
open NumberField Module AbcStatement Filter Matrix
/-- 汇集L、val等数据。 -/
structure UltrafilterNumFieldFieldCharData (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)] :
    Type 1 where
  L : Type
  [field : Field L]
  [charZero : CharZero L]
  val : ∀ i, L → F i
  val_one : ∀ᶠ i in U, val i 1 = 1
  val_add : ∀ x y, ∀ᶠ i in U, val i (x + y) = val i x + val i y
  val_mul : ∀ x y, ∀ᶠ i in U, val i (x * y) = val i x * val i y
  bounded : ∀ x, ∃ C : ℝ, ∀ᶠ i in U, ht (val i x) ≤ C * J i
  complete : ∀ (a : ∀ i, F i) (C : ℝ), (∀ᶠ i in U, ht (a i) ≤ C * J i) → ∃ x, ∀ᶠ i in U, val i x = a i
/-- 取CarrierProjection08593为T。 -/
private abbrev CarrierProjection08593 {T : Sort*} (_ : T) := T
/-- 给出field的实例。 -/
instance instFieldProjection08593Part1 : CarrierProjection08593 @UltrafilterNumFieldFieldCharData.field := @UltrafilterNumFieldFieldCharData.field
/-- 给出charZero的实例。 -/
instance instFieldProjection08593Part2 : CarrierProjection08593 @UltrafilterNumFieldFieldCharData.charZero := @UltrafilterNumFieldFieldCharData.charZero
/-- 要求ht的上界。 -/
def UltrafilterNumFieldFieldCharData.CharZeroH {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    (𝔸 : UltrafilterNumFieldFieldCharData U J F) (x : 𝔸.L) : Prop := ∀ ε > (0 : ℝ), ∀ᶠ i in U, ht (𝔸.val i x) ≤ ε * J i
/-- 用空选项表示实绝对值，用素数选项表示对应的 p 进绝对值。 -/
def elimPadicNorm (w : Option Nat.Primes) (x : ℚ) : ℝ := w.elim |(x : ℝ)| fun q => (padicNorm q x : ℚ)
/-- 汇集U、J等数据。 -/
structure UFZero : Type 1 where
  U : Ultrafilter ℕ
  J : ℕ → ℝ
  tendsto : Tendsto J U atTop
  𝔸 : UltrafilterNumFieldFieldCharData U J fun _ => ℚ
  E : ℕ → Finset Nat.Primes
  η : ℝ
  mass : ∀ᶠ i in U, ∑ q ∈ E i, Real.log (q : ℕ) ≤ η * J i
/-- 汇集K、ι等数据。 -/
structure FldZeroZero (𝒮 : UFZero) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  ι : K →+* 𝒮.𝔸.L
  κ : IntermediateField ℚ K
  mem_iff : ∀ x, x ∈ κ ↔ 𝒮.𝔸.CharZeroH (ι x)
  gEqInl : ∀ y, 𝒮.𝔸.CharZeroH y → ∃ x, ι x = y
  fg : (⊤ : IntermediateField κ K).FG
  s : ℕ
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  D : Fin s → Derivation ℚ K K
  vertical : ∀ i, ∀ x ∈ κ, D i x = 0
  dual : ∀ i j, D i (T j) = if i = j then 1 else 0
/-- 给出FldZeroZero.field的实例。 -/
instance instFieldProjection08593Part3 : CarrierProjection08593 @FldZeroZero.field := @FldZeroZero.field
/-- 给出FldZeroZero.charZero的实例。 -/
instance instFieldProjection08593Part4 : CarrierProjection08593 @FldZeroZero.charZero := @FldZeroZero.charZero
namespace FldZeroZero
variable {𝒮 : UFZero} (X : FldZeroZero 𝒮)
/-- 要求两项条件等条件同时成立。 -/
def CharZero2 (Φ : Finset X.K) : Prop :=
  (∀ f ∈ Φ, f ≠ 0) ∧ ∀ i, X.T i ∈ Φ ∧ 1 + X.T i ∈ Φ ∧ 1 + (X.T i)⁻¹ ∈ Φ
/-- 要求elimPadicNorm为一。 -/
def CharZero4 (i : ℕ) (w : Option Nat.Primes) (f : X.K) : Prop :=
  ∀ q, w = some q → q ∉ 𝒮.E i → elimPadicNorm w (𝒮.𝔸.val i (X.ι f)) = 1
/-- 逐点定义coeffEq_2。 -/
def coeffEq_2 {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (f : X.K) : Fin r → 𝒮.𝔸.L := fun a => X.ι (v a f / f)
/-- 用上确界定义matrixDet_6。 -/
def matrixDet_6 {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) (i : ℕ) (w : Option Nat.Primes) : ℝ :=
  ⨆ f : {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.CharZero4 i w (f k)},
    elimPadicNorm w (𝒮.𝔸.val i (Matrix.of fun a k => m (f.1 k) a).det)
/-- 以求和定义intE。 -/
def intE {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) : ℝ :=
  limsup (fun i => (∑ᶠ w, Real.log (X.matrixDet_6 Φ m i w)) / 𝒮.J i) 𝒮.U
/-- 要求elimPadicNorm的上界。 -/
def ElimExp {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) (a : Fin r) (μ : ℝ) : Prop :=
  ∀ᶠ i in 𝒮.U, ∀ w, ∀ f ∈ Φ, X.CharZero4 i w f →
    elimPadicNorm w (𝒮.𝔸.val i (m f a)) ≤ w.elim (Real.exp (μ * 𝒮.J i)) fun _ => 1
/-- 要求所需的e存在。 -/
def MatrixDetCond_6 {r : ℕ} (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K) (μ : ℝ) : Prop :=
  ∃ e : Matrix (Fin r) (Fin r) 𝒮.𝔸.L, e.det ≠ 0 ∧ ∀ a, X.ElimExp Φ (fun f => e *ᵥ X.coeffEq_2 v f) a μ
/-- 要求X.κ等条件同时成立。 -/
def LinearIndependentCond {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  (∀ a, ∀ x ∈ X.κ, v a x = 0) ∧ LinearIndependent X.K v
/-- 要求两项条件等条件同时成立。 -/
def SubmodSpanCond_7 {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  X.LinearIndependentCond v ∧ ∀ a b, ⁅v a, v b⁆ ∈ Submodule.span X.K (Set.range v)
/-- 由X.intE构造intCoeff。 -/
def intCoeff {r : ℕ} (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K) : ℝ :=
  X.intE Φ (X.coeffEq_2 X.D) - X.intE Φ (X.coeffEq_2 v)
/-- 要求所需的b存在。 -/
def AlgIndependentCond {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  ∃ (b : ℕ) (t : Fin b → X.K), b + r = X.s ∧ AlgebraicIndependent X.κ t ∧ ∀ a k, v a (t k) = 0
end FldZeroZero
/-- 要求Nonempty。 -/
def UltrafilterNumFieldCond : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)], Tendsto J U atTop → Nonempty (UltrafilterNumFieldFieldCharData U J F)
/-- 要求Finset等条件同时成立。 -/
def FieldRangeSubfieldCond : Prop := ∀ 𝒮 : UFZero, (∀ y : Finset 𝒮.𝔸.L, ∃ X : FldZeroZero 𝒮,
    X.ι.fieldRange = Subfield.closure ({x | 𝒮.𝔸.CharZeroH x} ∪ y)) ∧ ∀ X : FldZeroZero 𝒮, X.SubmodSpanCond_7 X.D
open Classical in
/-- 要求对数的上界。 -/
def PrimesLogCond_8 : Prop := ∀ (𝒮 : UFZero) (X : FldZeroZero 𝒮) (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β, matrixDet_2 X.D (ξ β) ≠ 0) → ∀ ε > (0 : ℝ), ∀ᶠ i in 𝒮.U, ∀ b : Option Nat.Primes → B,
    ∑ᶠ w, (Real.log (elimPadicNorm w (𝒮.𝔸.val i (X.ι (matrixDet_2 X.D (ξ (b w)))))) -
      w.elim 0 fun q => if ∃ k, elimPadicNorm w (𝒮.𝔸.val i (X.ι (ξ (b w) k))) ≠ 1 then Real.log (q : ℕ) else 0) ≤ ε * 𝒮.J i
/-- 要求X.intCoeff的上界。 -/
def DerivationCond_6 : Prop := ∀ (𝒮 : UFZero) (X : FldZeroZero 𝒮) (Φ Φ' : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.CharZero2 Φ → X.CharZero2 Φ' → Φ ⊆ Φ' → X.LinearIndependentCond v → X.intCoeff Φ v ≤ X.intCoeff Φ' v
/-- 要求X.AlgIndependentCond。 -/
def DerivationLamCond : Prop := ∀ (𝒮 : UFZero) (X : FldZeroZero 𝒮) (Φ : Finset X.K) (r : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (lam : ℝ), 0 < lam → X.CharZero2 Φ → X.SubmodSpanCond_7 v →
    (∀ Φ', X.CharZero2 Φ' → Φ ⊆ Φ' → X.MatrixDetCond_6 Φ' v (-lam)) → X.AlgIndependentCond v
/-- 要求X.intCoeff的上界。 -/
def DerivationCond_2 : Prop := ∀ (𝒮 : UFZero) (X : FldZeroZero 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.CharZero2 Φ → X.LinearIndependentCond v → X.AlgIndependentCond v → X.intCoeff Φ v ≤ 𝒮.η
/-- 要求X.MatrixDetCond_6。 -/
def CharZeroCond_6 : Prop := ∀ (𝒮 : UFZero) (X : FldZeroZero 𝒮) (Φ : Finset X.K), X.CharZero2 Φ →
  ∀ ε > (0 : ℝ), X.MatrixDetCond_6 Φ X.D (𝒮.η + ε)
/-- 要求PrimesLogCond_8。 -/
def DualCondCond_8 : Prop := DualCond_2 → MatFld {1} → PrimesLogCond_8
end Arithmetic.V.RationalAbc
end
end

/- P.M87300 -/
/- 研究高度估计所需的辅助条件。 -/
section
noncomputable section
namespace Arithmetic.V.RationalAbc.ContinuousDifferentiableAtCond
open NumberField Module AbcStatement Filter MvPolynomial
/-- 要求Field等条件同时成立。 -/
def NumMap : Prop := (∀ (F : Type) [Field F] [NumberField F], ht (0 : F) = 0 ∧ ht (1 : F) = 0 ∧ ∀ x y : F,
    0 ≤ ht x ∧ ht (x + y) ≤ ht x + ht y + 1 ∧ ht (x * y) ≤ ht x + ht y ∧ ht (-x) = ht x ∧ ht x⁻¹ = ht x) ∧
  ∀ q : ℚ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], ht (q : F) ≤ C
/-- 要求in等条件同时成立。 -/
def DerivationValCond : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (𝔸 : UltrafilterNumFieldFieldCharData U J F), (∀ q : ℚ, ∀ᶠ i in U, 𝔸.val i q = q) ∧ (∀ x, ∀ᶠ i in U, 𝔸.val i (-x) = -𝔸.val i x) ∧
    (∀ x, ∀ᶠ i in U, 𝔸.val i x⁻¹ = (𝔸.val i x)⁻¹) ∧ (∀ x, x ≠ 0 → ∀ᶠ i in U, 𝔸.val i x ≠ 0) ∧
    (∀ x y, (∀ᶠ i in U, 𝔸.val i x = 𝔸.val i y) → x = y) ∧
    (∀ (τ : Type) (t : Finset τ) (v : τ → 𝔸.L), ∀ᶠ i in U,
      𝔸.val i (∑ k ∈ t, v k) = ∑ k ∈ t, 𝔸.val i (v k) ∧ 𝔸.val i (∏ k ∈ t, v k) = ∏ k ∈ t, 𝔸.val i (v k)) ∧
    (∀ (τ : Type) (v : τ → 𝔸.L) (f : MvPolynomial τ ℤ), ∀ᶠ i in U,
      𝔸.val i (aeval v f) = aeval (fun k => 𝔸.val i (v k)) f) ∧
    ∀ (τ : Type) [Fintype τ] [DecidableEq τ] (M : Matrix τ τ 𝔸.L), ∀ᶠ i in U,
      𝔸.val i M.det = (M.map (𝔸.val i)).det
/-- 要求所需的κ存在。 -/
def UltrafilterNumFieldCond_4 : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (𝔸 : UltrafilterNumFieldFieldCharData U J F), Tendsto J U atTop → ∃ κ : IntermediateField ℚ 𝔸.L, ∀ x, x ∈ κ ↔ 𝔸.CharZeroH x
/-- 要求所需的z存在。 -/
def UltrafilterNumFieldCond_2 : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (𝔸 : UltrafilterNumFieldFieldCharData U J F) (K : Type) [Field K] (ι : K →+* 𝔸.L) (G : Finset K),
    ∀ᶠ i in U, ∃ z : PtA K (F i), ∀ g ∈ G, g ∈ z.A ∧ z.val g = 𝔸.val i (ι g)
/-- 要求所需的c存在。 -/
def UltrafilterNumFieldCond_5 : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (𝔸 : UltrafilterNumFieldFieldCharData U J F) (K : Type) [Field K] [CharZero K] (ι : K →+* 𝔸.L)
  (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K), Tendsto J U atTop → (∀ y, 𝔸.CharZeroH y → ∃ x ∈ κ, ι x = y) →
    AlgebraicIndependent κ T → ∀ e : ℕ, ∃ c > (0 : ℝ), ∀ᶠ i in U, ∀ H : MvPolynomial (Fin s) (F i),
      H.totalDegree ≤ e → (∀ α, ht (H.coeff α) ≤ c * J i) → eval (fun k => 𝔸.val i (ι (T k))) H = 0 → H = 0
/-- 要求所需的K存在。 -/
def CharZeroIntermediateFieldCond_50 : Prop := ∀ (L : Type) [Field L] [CharZero L] (κ : IntermediateField ℚ L) (y : Finset L),
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (ι : K →+* L) (κ' : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K),
    (∀ x, x ∈ κ' ↔ ι x ∈ κ) ∧ (⊤ : IntermediateField κ' K).FG ∧ IsTranscendenceBasis κ' T ∧
      ι.fieldRange = Subfield.closure ((κ : Set L) ∪ y)
/-- 要求和式恒等式。 -/
def CharZeroIntermediateFieldCond_6 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis κ T → DerivationCharZeroTheory.DetEqCond κ D T →
    ∀ E : Derivation ℚ K K, (∀ x ∈ κ, E x = 0) → E = ∑ j, E (T j) • D j
/-- 要求所需的K₀存在。 -/
def CharZeroIntermediateFieldCond_35 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K)
  (τ : Type) [Finite τ] (y : τ → K), IsTranscendenceBasis κ T →
    ∃ (K₀ : Type) (_ : Field K₀) (_ : CharZero K₀) (j : K₀ →+* K) (infPlace : IntermediateField ℚ K₀) (T₀ : Fin s → K₀)
      (y₀ : τ → K₀), infPlace.FG ∧ (⊤ : IntermediateField infPlace K₀).FG ∧ IsTranscendenceBasis infPlace T₀ ∧ j ∘ T₀ = T ∧ j ∘ y₀ = y ∧
        ∀ x ∈ infPlace, j x ∈ κ
/-- 要求D₀恒等式。 -/
def CharZeroInfinitePlaceCond : Prop := ∀ (K₀ K : Type) [Field K₀] [CharZero K₀] [Field K] [CharZero K] (j : K₀ →+* K)
  (infPlace : IntermediateField ℚ K₀) (κ : IntermediateField ℚ K) (s : ℕ) (T₀ : Fin s → K₀) (D₀ : Fin s → Derivation ℚ K₀ K₀)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis infPlace T₀ → (∀ x ∈ infPlace, j x ∈ κ) → DerivationCharZeroTheory.DetEqCond infPlace D₀ T₀ →
    DerivationCharZeroTheory.DetEqCond κ D (j ∘ T₀) → ∀ a x, j (D₀ a x) = D a (j x)
/-- 要求有理数的有限处与自然素数一一对应，同时保持理想范数和元素的局部绝对值。 -/
def FinitePlacePrimesCond : Prop := ∃ e : FinitePlace ℚ ≃ Nat.Primes, ∀ w : FinitePlace ℚ,
  Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧ ∀ x : ℚ, w x = elimPadicNorm (some (e w)) x
open Classical in
/-- 要求所需的a存在。 -/
def PrimesLogCond_11 : Prop := ∀ (B τ : Type) [Finite B] [Finite τ] (j : B → ℚ) (u : B → τ → ℚ), (∀ β k, u β k ≠ 0) →
  ∀ b : Option Nat.Primes → B, ∃ a b', infinitePlaceMult j u a b' = ∑ᶠ w, (Real.log (elimPadicNorm w (j (b w))) -
    w.elim 0 fun q => if ∃ k, elimPadicNorm w (u (b w) k) ≠ 1 then Real.log (q : ℕ) else 0)
/-- 要求该结论。 -/
def DualCondCond_9 : Prop := NumMap → UltrafilterNumFieldCond
/-- 要求该结论。 -/
def DualCondCond_16 : Prop := NumMap → DerivationValCond → UltrafilterNumFieldCond_4
/-- 要求该结论。 -/
def DualCondCond_14 : Prop := DerivationValCond → UltrafilterNumFieldCond_2
/-- 要求该结论。 -/
def DualCondCond_11 : Prop := DerivationValCond → UltrafilterNumFieldCond_5
/-- 要求两项条件等条件同时成立。 -/
def DualCondCond_2 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3 → CharZeroIntermediateFieldCond_6 ∧ CharZeroInfinitePlaceCond
/-- 要求该结论。 -/
def DualCondCond_12 : Prop := DualCond_2 → UltrafilterNumFieldCond_4 → CharZeroIntermediateFieldCond_50 → CharZeroIntermediateFieldCond_6 → FieldRangeSubfieldCond
/-- 要求PrimesLogCond_11。 -/
def ArithCond_243 : Prop := FinitePlacePrimesCond → PrimesLogCond_11
/-- 要求DualCondCond_8。 -/
def ArithCond_580 : Prop :=
  DerivationValCond → UltrafilterNumFieldCond_2 → UltrafilterNumFieldCond_5 → CharZeroIntermediateFieldCond_35 → CharZeroInfinitePlaceCond → PrimesLogCond_11 → DualCondCond_8
/-- 用外延性验证两项条件等条件同时成立。 -/
theorem ambientHeight (dual : DualCond_2) (ext : DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3) (height : NumMap) (value : DerivationValCond)
    (generated : CharZeroIntermediateFieldCond_50) (constants : CharZeroIntermediateFieldCond_35) (idealNeZero : FinitePlacePrimesCond) (ambientImpl : DualCondCond_9)
    (castNonnegDivNonneg : DualCondCond_16) (points : DualCondCond_14) (relation : DualCondCond_11) (expansionAux : DualCondCond_2)
    (fderivEq_2 : DualCondCond_12) (sum : ArithCond_243) (gate : ArithCond_580) :
    UltrafilterNumFieldCond ∧ FieldRangeSubfieldCond ∧ DualCondCond_8 :=
  ⟨ambientImpl height, fderivEq_2 dual (castNonnegDivNonneg height value) generated (expansionAux ext).1,
    gate value (points value) (relation value) constants (expansionAux ext).2 (sum idealNeZero)⟩
end Arithmetic.V.RationalAbc.ContinuousDifferentiableAtCond
end
end
