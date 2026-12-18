import Conjectures.Goldbach.AlreadSlopeTwo.GaussianLimits
import Conjectures.Goldbach.AlreadSlopeTwo.ScaleBounds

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

/-! 沿超滤子研究归一化随机变量的极限，比较概率分布和高度界。 沿超滤子缩放高斯几何，在极限中比较距离、表示和坐标条件。 在整数盒子的乘积概率空间中研究剪切、约化和坐标独立性。 -/

section -- P.M43777
open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.IdxDiscrete
open UFTopUnif
section Index
variable {σ : Type} [Fintype σ]
/-- 证明 eventProb A 非负。 -/ theorem valNonneg6 (A : MSS → Prop) : 0 ≤ eventProb A := measureReal_nonneg
variable [DecidableEq σ] {q : ℕ} [NeZero q]
/-- 用反证法证明与模整数环有关的存在性结论。 -/ theorem measureNeZMod {Z : σ → MSS → ℤ} (l : ∀ α, Loc (Z α)) {E : σ → MSS → ZMod q} (h : LocU fun ω α => E α ω) :
    fderivEqAdd (prodMes.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => mesAux6 q) ≤ eventProb fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) := by
  rw [← mes16 h]
  refine (realBd3 ((ResGeo.Loc.prodSubms l).comp fun x α => x α % (q : ℤ))
    (h.1.comp fun x α => ((x α).val : ℤ))).trans (measureReal_mono fun ω hω => ?_)
  by_contra hcon
  refine hω (funext fun α => ?_)
  have : E α ω = Z α ω := by_contra fun hNeA => hcon ⟨α, hNeA⟩
  simp only [Function.comp, this, ZMod.val_intCast]
end Index
section Hom
variable {σ τ K : Type} [CommRing K]
end Hom
variable {R : UFTopUnif} {σ τ : Type} [Fintype σ] [Fintype τ]
/-- 在给定条件下推出 p.2.Prime。 -/ theorem primeAux_13 : ∀ᶠ p in R.algMapGt, p.2.Prime := by
  filter_upwards [R.aMembershipEventuallyMem, R.tendstoFilter_4.eventually (tendstoFilter.eventually_ge_atTop 1)] with p h hJA
  exact (R.prLePow h hJA).1
/-- 化简后得到素数的等价条件。 -/ theorem primesIff_2 {f g : ℕ × ℕ → ℝ} :
    f =O[R.algMapGt] g ↔ (fun p : ℕ × Nat.Primes => f (p.1, p.2)) =O[R.filterPrimes] fun p => g (p.1, p.2) := by
  simp only [isBigO_iff, R.filterPrimesIffPrime]
  refine exists_congr fun c => ⟨fun h => h.mono fun p hp _ => hp, fun h => ?_⟩
  filter_upwards [h, primeAux_13] with p hp hP using hp hP
/-- 化简后得到素数的等价条件。 -/ theorem primesIff {Z : σ → smVarieties} : R.MeasureUniformOnCond_2 Z ↔
    (fun p : ℕ × Nat.Primes => fderivEqAdd (prodMes.map fun ω α => Z α p.1 ω % (((p.2 : ℕ) ^ R.n : ℕ) : ℤ))
      (Measure.pi fun _ => mesAux6 (((p.2 : ℕ) ^ R.n : ℕ) : ℤ))) =O[R.filterPrimes] fun p => 1 / R.J p.1 := by
  simp only [Nat.cast_pow]
  exact primesIff_2
/-- 给出 R.J p.1 * (((p.2 : ℕ) ^ R.n : ℕ) : ℝ) 的上界。 -/
theorem powLeExp_9 : ∀ᶠ p in R.filterPrimes, R.J p.1 * (((p.2 : ℕ) ^ R.n : ℕ) : ℝ) ≤ Real.exp (R.logA17 p.1) := by
  rw [R.filterPrimesIffPrime]
  have diffExp := (Real.tendsto_log_atTop.comp (tendstoFilter (R := R))).eventually_ge_atTop ((11 * R.n + 1 : ℕ) : ℝ)
  filter_upwards [R.aMembershipEventuallyMem, R.tendstoFilter_4.eventually (tendstoFilter.eventually_ge_atTop 2), R.tendstoFilter_4.eventually diffExp]
    with p h hJA hl _
  have hP := (R.prLePow h (by linarith)).2.2.1
  have hJ0Aux : 0 < R.J p.1 := by linarith
  have h11Aux : (p.2 : ℝ) ≤ R.J p.1 ^ 11 := by
    refine hP.trans ?_
    rw [pow_succ' _ 10]
    gcongr
  have hAlgNeZero : 0 ≤ Real.log (R.J p.1) := Real.log_nonneg (by linarith)
  calc R.J p.1 * ((p.2 ^ R.n : ℕ) : ℝ) ≤ R.J p.1 * (R.J p.1 ^ 11) ^ R.n := by
        push_cast
        gcongr
    _ = Real.exp (((11 * R.n + 1 : ℕ) : ℝ) * Real.log (R.J p.1)) := by
        rw [Real.exp_nat_mul, Real.exp_log hJ0Aux]
        ring
    _ ≤ Real.exp (R.logA17 p.1) := by
        rw [logA17, sq]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hl hAlgNeZero)
/-- 改写后证明 R.J i * Q i ≤ Real.exp (z i)。 -/
theorem mulLeExp_5 {z : ℕ → ℝ} (hz : R.FilterLogCond z) {Q : ℕ → ℕ} (h1 : ∀ i, 1 ≤ Q i) (hQ : R.FilterExp2 (coeffEqSupp Q))
    (h : R.logLeRk2 (fun i => Real.log (Q i)) < R.logLeRk2 z) : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Q i ≤ Real.exp (z i) := by
  have diffExp : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendstoFilter
  have h₁ := diffExp.add hQ.filterGtLog.1
  rw [zero_add] at h₁
  filter_upwards [h₁.eventually_lt hz.tendstoGtTop5 h, valuePos_18] with i hi hJA
  have hAevalGtElim : (0 : ℝ) < Q i := by exact_mod_cast h1 i
  rw [← add_div, div_lt_div_iff_of_pos_right hJA, ← Real.log_mul hJA.ne' hAevalGtElim.ne'] at hi
  exact ((Real.log_lt_iff_lt_exp (mul_pos hJA hAevalGtElim)).1 hi).le
/-- 改写后证明 (u p.1 : ZMod ((p.2 : ℕ) ^ R.n)) 的可逆性。 -/ theorem filterPrimesIsUnit {u : unifOnA} (hu : R.FilterExp2 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.filterPrimes, IsUnit (u p.1 : ZMod ((p.2 : ℕ) ^ R.n)) := by
  filter_upwards [R.filterPrimes_2 u hu h0] with p hp
  rw [ZMod.isUnit_intCast_iff_isCoprime]
  push_cast
  exact ((Nat.prime_iff_prime_int.1 p.2.2).coprime_iff_not_dvd.2 hp).pow_left
/-- 用反证法证明R.FilterPrimesPrimes的等式。 -/
theorem fEqValueNonnegGt [DecidableEq σ] [DecidableEq τ] {Z : σ → smVarieties} {E} (h : R.FilterPrimesPrimes Z E) {Z' : τ → smVarieties}
    (Φ : ∀ p : ℕ × Nat.Primes, (σ → ZMod ((p.2 : ℕ) ^ R.n)) →+ (τ → ZMod ((p.2 : ℕ) ^ R.n)))
    (hΦ : ∀ᶠ p in R.filterPrimes, Function.Surjective (Φ p))
    (hZImpl : ∀ p ω, Φ p (fun α => (Z α p.1 ω : ZMod _)) = fun β => (Z' β p.1 ω : ZMod _)) : R.FilterPrimesPrimes Z' fun p β ω => Φ p (fun α => E p α ω) β := by
  refine ⟨?_, fEq_5 h.2 (fun _ => valNonneg6 _) (Eventually.of_forall fun p => mesSmLe fun ω hω => ?_)⟩
  · filter_upwards [h.1, hΦ] with p hp hs using hp.comp (ResGeo.cardEqSubtype _ hs)
  · by_contra hcon
    have e : (fun α => E p α ω) = fun α => (Z α p.1 ω : ZMod _) := funext fun α => by_contra fun hNeA => hcon ⟨α, hNeA⟩
    obtain ⟨β, hβ⟩ := hω
    exact hβ (congrFun ((congrArg (Φ p) e).trans (hZImpl p ω)) β)
end APF.Ultralimits.IdxDiscrete
end

section -- P.M07047
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits
/-- 以 MSS → ℤ 定义此量。 -/ abbrev sm16 := MSS → ℤ
variable {σ τ : Type} [Fintype σ] [Fintype τ]
/-- 以 prodMes.map fun ω α => Z α ω 定义此量。 -/ def castGtNeSec (Z : σ → sm16) : Measure (σ → ℤ) := prodMes.map fun ω α => Z α ω
/-- 要求 (∀ α, Loc (Z α)) 等条件。 -/ def LocMes (Z : σ → sm16) (z : σ → ℝ) (π : ℝ) : Prop :=
  (∀ α, Loc (Z α)) ∧ fderivEqAdd (castGtNeSec Z) (Measure.pi fun α => mes4 (z α)) ≤ π
/-- 要求 Loc X 等条件。 -/ def Sized (X : sm16) (x π : ℝ) : Prop := Loc X ∧ fderivEqAdd (prodMes.map X) (mes4 x) ≤ π
/-- 要求以 π 为上界。 -/ def saMvP (Z Z' : σ → sm16) (π : ℝ) : Prop := eventProb (fun ω => ∃ α, Z α ω ≠ Z' α ω) ≤ π
/-- 要求以 π 为上界。 -/ def MesEquiv (Z : σ → sm16) (Q : σ → ℕ) (π : ℝ) : Prop :=
  fderivEqAdd (prodMes.map fun ω α => Z α ω % (Q α : ℤ)) (Measure.pi fun α => mesAux6 (Q α : ℤ)) ≤ π
/-- 以 fun α => moveVar g (Z α) 定义此量。 -/ def submodAux_21 (g : sgEquiv) (Z : σ → sm16) : σ → sm16 := fun α => moveVar g (Z α)
/-- 给出 sm42 的逐点定义。 -/ def sm42 [DecidableEq σ] (Z : σ → sm16) (α γ : σ) (β χ : ℤ) : σ → sm16 :=
  Function.update Z α fun ω => β * Z α ω + χ * Z γ ω
/-- 要求 (∀ β, DependsOn (V β) (I' : Set MAI)) 等条件。 -/ def DependsMes (V : τ → sm16) (w : τ → ℝ) (I' : Finset MAI) : Prop :=
  (∀ β, DependsOn (V β) (I' : Set MAI)) ∧ castGtNeSec V = Measure.pi fun β => mes4 (w β)
/-- 用指数函数定义 expNeZero_8。 -/ def expNeZero_8 (x y : ℝ) (u : ℕ) : ℝ := 2 * (Real.exp y / u + 1) / Real.exp x + 2 * u / Real.exp y + 2 / Real.exp x
/-- 要求 LocU (fun ω α => E α ω) 等条件。 -/ def ZMod2 [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16) (E : σ → MSS → ZMod q) (p : ℝ) : Prop :=
  LocU (fun ω α => E α ω) ∧ eventProb (fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤ p
end Arithmetic.E
end
end

section -- P.M61676
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
namespace UFTopUnif
open IdxDiscrete
variable {R : UFTopUnif} {σ τ : Type} [Fintype σ] [Fintype τ]
/-- 清除分母后证明和的等式。 -/ theorem addGt_9 {Z : smVarieties} {z} {V : τ → smVarieties} (h : R.MesUnif Z z) (l : ∀ β i, Loc (V β i)) (hi : R.ProdRealCond Z V)
    (f : ℕ → (τ → ℤ) → ℤ)
    (hb : ∃ C : ℝ, R.BelowA (fun i ω => f i fun β => V β i ω) fun i => C * Real.exp (z i) / R.J i) :
    R.MesUnif (fun i ω => Z i ω + f i fun β => V β i ω) z ∧ R.ProdRealCond (fun i ω => Z i ω + f i fun β => V β i ω) V := by
  obtain ⟨C, hb⟩ := hb
  obtain ⟨loc68, hz, -⟩ := locIff_2P1483.1 h
  have locFinrankCondition := fun i => ResGeo.Loc.prodSubms fun β => l β i
  refine MesProd.measureFEq ?_ (fun i => ((loc68 i).evalEqZero (locFinrankCondition i)).comp fun c => c.1 + f i c.2) l hz
  refine fEq_5 (IsBigO.add (fEqLocIff h hi) (IsBigO.add (mulOneDivIsBigOReflGt (2 * |C|)) hb)) (fun _ => valNonneg27 _ _) ?_
  filter_upwards [valuePos_18] with i hJA
  refine (measureBound_3 (loc68 i) (locFinrankCondition i) (z i) (f i) (C * Real.exp (z i) / R.J i)).trans (le_of_eq ?_)
  rw [abs_div, abs_mul, abs_of_pos hJA, abs_of_pos (Real.exp_pos _)]
  congr 2
  field_simp
/-- 分情况证明和的等式。 -/ theorem updateGt_3 [DecidableEq σ] {Z : σ → smVarieties} {z : σ → ℕ → ℝ} (h : R.LocMeasureCond_2 Z z) (α : σ)
    (f : ℕ → (σ → ℤ) → ℤ) (hf : ∀ i, DependsOn (f i) {α}ᶜ)
    (hb : ∃ C : ℝ, R.BelowA (fun i ω => f i fun β => Z β i ω) fun i => C * Real.exp (z α i) / R.J i) :
    R.LocMeasureCond_2 (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z ∧
      R.SameLaw Z (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) := by
  let e : {β // β ≠ α} ↪ σ := Function.Embedding.subtype _
  let g : ℕ → ({β // β ≠ α} → ℤ) → ℤ := fun i v => f i fun β => if hβ : β = α then 0 else v ⟨β, hβ⟩
  have hg : ∀ i ω, (g i fun β => (Z ∘ e) β i ω) = f i fun β => Z β i ω := fun i ω =>
    hf i fun β hβ => dite_eq_right hβ
  have h₁ := addGt_9 (h.addGtLog α) (V := Z ∘ e) (fun β i => h.1 _ i) (h.measureGtMono α e fun β => β.2) g
    (by simpa only [hg] using hb)
  simp only [hg] at h₁
  have h₂ := ((h.comp e).option h₁.1 h₁.2).comp (Equiv.optionSubtypeNe α).symm.toEmbedding
  have h₃ : R.LocMeasureCond_2 (Function.update Z α fun i ω => Z α i ω + f i fun β => Z β i ω) z := by
    convert h₂ using 1 <;> funext β <;> by_cases hβ : β = α
    · simp [hβ]
    · simp [hβ, e]
    · simp [hβ]
    · simp [hβ, e]
  exact ⟨h₃, h.monoNonneg h₃⟩
/-- 逐步推得 R.MesUnif (coeffEqSupp u • Z₁ + Z₀) z 等条件。 -/
theorem measureFEqFEq {Z₁ Z₀ : smVarieties} {z} {V : τ → smVarieties} (l₁ : ∀ i, Loc (Z₁ i)) (l₀ : ∀ i, Loc (Z₀ i)) (l : ∀ β i, Loc (V β i))
    (hz : R.FilterLogCond z) (u : ℕ → ℕ) (hu : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧ R.J i * u i ≤ Real.exp (z i))
    (h : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => ((Z₁ i ω, Z₀ i ω), fun β => V β i ω))
      (((mes4 (z i - Real.log (u i))).prod (ProbabilityTheory.uniformOn (Set.Ico (0 : ℤ) (u i)))).prod
        (prodMes.map fun ω β => V β i ω))) : R.MesUnif (coeffEqSupp u • Z₁ + Z₀) z ∧ R.ProdRealCond (coeffEqSupp u • Z₁ + Z₀) V := by
  refine MesProd.measureFEq ?_ (fun i => ((l₁ i).evalEqZero (l₀ i)).comp fun c => u i * c.1 + c.2) l hz
  refine fEq_5 (IsBigO.add h (expGt_6 (hu.mono fun _ h => h.2))) (fun _ => valNonneg27 _ _) ?_
  filter_upwards [hu] with i hu
  have := isProbabilityMeasureMeasure_2 (z i) hu.1
  exact (prodBound_5 ((l₁ i).evalEqZero (l₀ i)) (ResGeo.Loc.prodSubms fun β => l β i) _ _ fun c => (u i : ℤ) * c.1 + c.2).trans
    (add_le_add le_rfl (recombinedLawBound _ hu.1))
/-- 逐步推得R.subfieldAux_2的等式。 -/
theorem LocMeasureCond_2.detNeMap {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) : R.subfieldAux_2 Z fun α => R.logLeRk2 (z α) := by
  intro Q h1 hE hQ
  have hα : ∀ α, R.FilterRealCond fun i => fderivEqAdd ((mes4 (z α i)).map fun x => x % (Q α i : ℤ)) (mesAux6 (Q α i)) := fun α => by
    rcases hQ α with hQ | hQ
    · simp only [hQ, Pi.one_apply, Nat.cast_one, mes14, valEqZero39]
      exact isBigO_zero _ _
    · exact fEq_5 (expGt_6 (mulLeExp_5 (h.2.1 α) (h1 α) (hE α) hQ)) (fun _ => valNonneg27 _ _)
        (Eventually.of_forall fun i => mesLeExp _ (h1 α i))
  refine fEq_5 (IsBigO.add h.2.2 (IsBigO.sum (s := Finset.univ) fun α _ => hα α)) (fun _ => valNonneg27 _ _)
    (Eventually.of_forall fun i => ?_)
  exact (mesBd2 (fun α => h.1 α i) _ (fun α => by exact_mod_cast h1 α i) _).trans
    (add_le_add le_rfl ((measBd _ _ fun α => h1 α i).trans_eq (by rw [Finset.sum_apply])))
/-- 分情况证明 R.subfieldAux_2 (Z ∘ e) (t ∘ e)。 -/
theorem subfieldAux_2.comp {Z : σ → smVarieties} {t} (h : R.subfieldAux_2 Z t) (l : ∀ α i, Loc (Z α i)) (e : τ ↪ σ) : R.subfieldAux_2 (Z ∘ e) (t ∘ e) := by
  intro Q h1 hE hQ
  let Q' : σ → ℕ → ℕ := Function.extend e Q 1
  have hinAux : ∀ β, Q' (e β) = Q β := fun β => e.injective.extend_apply _ _ β
  have hcaseA : ∀ α, (∃ β, α = e β) ∨ Q' α = 1 := fun α => by
    by_cases hα : ∃ β, e β = α
    · exact Or.inl (hα.imp fun _ => Eq.symm)
    · exact Or.inr (Function.extend_apply' _ _ _ hα)
  have h1Impl : ∀ α i, 1 ≤ Q' α i := fun α i => by
    rcases hcaseA α with ⟨β, rfl⟩ | hα
    · rw [hinAux]
      exact h1 β i
    · simp [hα]
  have h' := h Q' h1Impl (fun α => ?_) fun α => ?_
  · refine fEq_5 h' (fun _ => valNonneg27 _ _) (Eventually.of_forall fun i => ?_)
    have := fun α => isProbMeasMeas (u := Q' α i) (by exact_mod_cast h1Impl α i)
    have hle := discreteSpaceLe ((ResGeo.Loc.prodSubms fun α => l α i).comp fun x α => x α % (Q' α i : ℤ)) (fun x β => x (e β))
      (Measure.pi fun α => mesAux6 (Q' α i))
    rw [mes11] at hle
    simpa only [Function.comp_def, hinAux] using hle
  · rcases hcaseA α with ⟨β, rfl⟩ | hα
    · rw [hinAux]
      exact hE β
    · rw [hα]
      exact cGt 1
  · rcases hcaseA α with ⟨β, rfl⟩ | hα
    · rw [hinAux]
      exact hQ β
    · exact Or.inl hα
/-- 选取 X₃ 使 R.LocMeasureCond_2 ![X₃, Y] ![x, y]。 -/
theorem existsRealZMODCond {X Y X₂ Y₂ : smVarieties} {x y} (h : R.LocMeasureCond_2 ![X, Y] ![x, y]) (h₂ : R.LocMeasureCond_2 ![X₂, Y₂] ![x, y])
    (Q : ℕ → ℕ) (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i)) (hX : R.RealZMODCond Q X X₂) :
    ∃ X₃, R.LocMeasureCond_2 ![X₃, Y] ![x, y] ∧ R.LocMeasureCond_2 ![X₃, Y₂] ![x, y] ∧ R.RealZMODCond Q X X₃ ∧ R.RealZMODCond Q X₃ X₂ := by
  have natural3 : ∀ i, Loc (X i) := h.1 0
  have natural2 : ∀ i, Loc (Y i) := h.1 1
  have hLocEq_29 : ∀ i, Loc (X₂ i) := h₂.1 0
  have hLocEq_62 : ∀ i, Loc (Y₂ i) := h₂.1 1
  have hx : R.FilterLogCond x := h.2.1 0
  have l : ∀ α i, Loc (![X, Y, X₂, Y₂] α i) := fun α => by fin_cases α <;> assumption
  obtain ⟨W, hW, hi⟩ := indepFunGt l hx
  have liftAux := (locIff_2P1483.1 hW).1
  have key : ∀ {A B : smVarieties}, R.LocMeasureCond_2 ![A, B] ![x, y] →
      (∀ i, ProbabilityTheory.IndepFun (W i) (fun ω => (A i ω, fun _ : Unit => B i ω)) prodMes) →
      R.LocMeasureCond_2 ![fun i ω => Q i * (W i ω / Q i) + A i ω % Q i, B] ![x, y] := fun {A B} hAB hind => by
    have hj : MesProd R A x fun _ : Unit => B := fEqLocIff (hAB.addGtLog 0) (hAB.measureGtMono 0 (fun _ => 1) (by simp))
    have hn := expGt_6 (hQ.mono fun _ h => h.2)
    have h₃ := measureFEqFEq (Z₁ := fun i ω => W i ω / Q i) (Z₀ := fun i ω => A i ω % Q i) (V := fun _ : Unit => B)
      (fun i => (liftAux i).comp (· / (Q i : ℤ))) (fun i => (hAB.1 0 i).comp (· % (Q i : ℤ))) (fun _ => hAB.1 1) hx Q hQ
      (fEq_5 (((locIff_2P1483.1 hW).2.2.add hn).add (IsBigO.add hj hn)) (fun _ => valNonneg27 _ _)
        (hQ.mono fun i hQ => prodLeMeasure (liftAux i) (hAB.1 0 i) ((hAB.1 1 i).comp fun b _ => b) (x i) hQ.1 (hind i)))
    exact optionFinCases_2 h₃.1 (hAB.addGtLog 1) h₃.2
  have c₁ := key h fun i => (hi i).comp (φ := id) (ψ := fun v : Fin 4 → ℤ => (v 0, fun _ : Unit => v 1))
    measurable_id Measurable.of_discrete
  have c₂ := key h₂ fun i => (hi i).comp (φ := id) (ψ := fun v : Fin 4 → ℤ => (v 2, fun _ : Unit => v 3))
    measurable_id Measurable.of_discrete
  have hmodAux : ∀ i ω, X i ω ≡ Q i * (W i ω / Q i) + X i ω % Q i [ZMOD Q i] := fun i ω => by simp [Int.ModEq]
  have l₃ : ∀ α i, Loc (![fun i ω => Q i * (W i ω / Q i) + X i ω % Q i, Y₂] α i) := fun α => by
    fin_cases α
    exacts [c₁.1 0, hLocEq_62]
  refine ⟨_, c₁, c₂.monoValueNonneg_2 l₃ (monoValueNonneg_3 c₂.1 l₃ fun α => ?_), ?_, ?_⟩
  · fin_cases α
    · refine fEq_5 hX (fun _ => measureReal_nonneg)
        (Eventually.of_forall fun i => measureReal_mono fun ω hω hc => hω ?_)
      exact congrArg (Q i * (W i ω / Q i) + ·) hc.symm
    · exact RealCond_2.reflA _
  · simp only [RealZMODCond, hmodAux, not_true, Set.ofPred_false, measureReal_empty]
    exact isBigO_zero _ _
  · exact fEq_5 hX (fun _ => measureReal_nonneg)
      (Eventually.of_forall fun i => measureReal_mono fun ω hω hc => hω ((hmodAux i ω).symm.trans hc))
section SubmodCond_2
variable [DecidableEq σ] [DecidableEq τ]
/-- 选取 E 使 R.FilterPrimesPrimes Z E。 -/
theorem zModLePow {Z : σ → smVarieties} (l : ∀ α i, Loc (Z α i)) (h : R.MeasureUniformOnCond_2 Z) : ∃ E, R.FilterPrimesPrimes Z E := by
  choose E hE hEImpl using fun p : ℕ × Nat.Primes =>
    zLeMes (q := (p.2 : ℕ) ^ R.n) (Z := fun α => Z α p.1) fun α => l α p.1
  exact ⟨E, Eventually.of_forall hE, fEq_5 (primesIff.1 h) (fun _ => valNonneg6 _) (Eventually.of_forall hEImpl)⟩
/-- 证明 R.MeasureUniformOnCond_2 Z。 -/
theorem FilterPrimesPrimes.primesIffFEq {Z : σ → smVarieties} {E} (h : R.FilterPrimesPrimes Z E) (l : ∀ α i, Loc (Z α i)) : R.MeasureUniformOnCond_2 Z :=
  primesIff.2 (fEq_5 h.2 (fun _ => valNonneg27 _ _) (h.1.mono fun p hp => measureNeZMod (fun α => l α p.1) hp))
/-- 证明R.FilterPrimesPrimes的等式。 -/
theorem FilterPrimesPrimes.comp {Z : σ → smVarieties} {E} (h : R.FilterPrimesPrimes Z E) (e : τ ↪ σ) : R.FilterPrimesPrimes (Z ∘ e) fun p => E p ∘ e :=
  fEqValueNonnegGt h (fun _ => AddMonoidHom.pi fun β => Pi.evalAddMonoidHom _ (e β))
    (Eventually.of_forall fun _ => e.injective.surjective_comp_right) fun _ _ => rfl
/-- 证明R.FilterPrimesPrimes的等式。 -/
theorem FilterPrimesPrimes.smul {Z : σ → smVarieties} {E} (h : R.FilterPrimesPrimes Z E) (l : ∀ α i, Loc (Z α i)) (g : ProjVarsAux) :
    R.FilterPrimesPrimes (fun α => g • Z α) fun p α => moveVar (g p.1) (E p α) := by
  refine ⟨h.1.mono fun p hp => hp.locA (g p.1), fEq_5 h.2 (fun _ => valNonneg6 _) (h.1.mono fun p hp => ?_)⟩
  exact (ResGeo.locE2 (g p.1) ((hp.1.evalEqZero (ResGeo.Loc.prodSubms fun α => l α p.1)).comp
    fun c => ∃ α, c.1 α ≠ (c.2 α : ZMod _))).le
/-- 分情况证明 R.FilterPrimesPrimes Z' E。 -/
theorem FilterPrimesPrimes.fEqIsBigO {Z Z' : σ → smVarieties} {E} (h : R.FilterPrimesPrimes Z E) (e : ∀ α, R.RealCond_2 (Z α) (Z' α)) : R.FilterPrimesPrimes Z' E := by
  refine ⟨h.1, fEq_5 (h.2.add (IsBigO.sum (s := Finset.univ) fun α _ => IsBigO.comp_tendsto (e α) R.tendstoFilterPrimes))
    (fun _ => valNonneg6 _) (Eventually.of_forall fun p => ?_)⟩
  have hsub : {ω | ∃ α, E p α ω ≠ (Z' α p.1 ω : ZMod _)} ⊆
      {ω | ∃ α, E p α ω ≠ (Z α p.1 ω : ZMod _)} ∪ ⋃ α, {ω | Z α p.1 ω ≠ Z' α p.1 ω} := by
    rintro ω ⟨α, hα⟩
    by_cases hZImpl : Z α p.1 ω = Z' α p.1 ω
    · exact Or.inl ⟨α, by rwa [hZImpl]⟩
    · exact Or.inr (Set.mem_iUnion.2 ⟨α, hZImpl⟩)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_))
  exact (measureReal_iUnion_fintype_le _).trans_eq (by rw [Finset.sum_apply]; rfl)
/-- 分情况证明模整数环的等式。 -/
theorem FilterPrimesPrimes.mvPDvdEval {Z : σ → smVarieties} {E} (h : R.FilterPrimesPrimes Z E) {α γ : σ} (hNeA : α ≠ γ) {β χ : unifOnA} (hβ : R.FilterExp2 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) : R.FilterPrimesPrimes (Function.update Z α (β • Z α + χ • Z γ)) fun p =>
      Function.update (E p) α fun ω => (β p.1 : ZMod _) * E p α ω + (χ p.1 : ZMod _) * E p γ ω := by
  have := fEqValueNonnegGt h (Z' := Function.update Z α (β • Z α + χ • Z γ))
    (fun p => poly8 α γ (β p.1 : ZMod _) (χ p.1 : ZMod _))
    ((filterPrimesIsUnit hβ h0).mono fun p hp => surjPoly hNeA hp _) fun p ω => by
      funext δ
      by_cases hδ : δ = α <;> simp [poly8, hδ]
  convert this using 1
  funext p δ ω
  by_cases hδ : δ = α
  · subst hδ
    simp [poly8]
  · simp [poly8, hδ]
end SubmodCond_2
/-- 逐步推得 R.MeasureUniformOnCond_2 Z。 -/
theorem LocMeasureCond_2.cardCompTendsto {Z : σ → smVarieties} {z : σ → ℕ → ℝ} (h : R.LocMeasureCond_2 Z z) : R.MeasureUniformOnCond_2 Z := by
  have hn := (h.2.2.add (mulOneDivIsBigOReflGt (Fintype.card σ * 2))).comp_tendsto R.tendstoFilterPrimes
  refine primesIff.2 (fEq_5 hn (fun _ => valNonneg27 _ _) ?_)
  filter_upwards [powLeExp_9, R.tendstoFilterPrimes.eventually (eventually_all.2 fun α => (h.2.1 α).1),
    R.tendstoFilterPrimes.eventually valuePos_18] with p hp hz hJA
  have h1 : 1 ≤ (p.2 : ℕ) ^ R.n := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  refine (mesBd2 (fun α => h.1 α p.1) _ (fun _ => by exact_mod_cast h1) _).trans
    (add_le_add le_rfl ((measBd _ _ fun _ => h1).trans ?_))
  rw [mul_div_assoc, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun α _ => (mesLeExp _ h1).trans ?_
  rw [div_le_div_iff₀ (Real.exp_pos _) hJA]
  linarith [Real.exp_le_exp.2 (hz α)]
/-- 证明 R.MeasureUniformOnCond_2 (Z ∘ e)。 -/
theorem MeasureUniformOnCond_2.comp {Z : σ → smVarieties} (h : R.MeasureUniformOnCond_2 Z) (l : ∀ α i, Loc (Z α i)) (e : τ ↪ σ) :
    R.MeasureUniformOnCond_2 (Z ∘ e) := by
  classical
  obtain ⟨E, hE⟩ := zModLePow l h
  exact (hE.comp e).primesIffFEq fun β => l (e β)
/-- 改写后证明 R.MeasureUniformOnCond_2 Z'。 -/
theorem MeasureUniformOnCond_2.monoValueNonneg_2 {Z Z' : σ → smVarieties} (h : R.MeasureUniformOnCond_2 Z) (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.SameLaw Z Z') : R.MeasureUniformOnCond_2 Z' := by
  refine primesIff.2 (fEq_5 ((IsBigO.comp_tendsto hl.symm R.tendstoFilterPrimes).add (primesIff.1 h))
    (fun _ => valNonneg27 _ _) (Eventually.of_forall fun p => ?_))
  have h1 : 1 ≤ (p.2 : ℕ) ^ R.n := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have := mesBd2 (fun α => l' α p.1) (fun _ => (((p.2 : ℕ) ^ R.n : ℕ) : ℤ)) (fun _ => by exact_mod_cast h1)
    (prodMes.map fun ω α => Z α p.1 ω)
  rwa [mesMapGt (ResGeo.Loc.prodSubms fun α => l α p.1)] at this
/-- 分情况证明关于和的断言。 -/
theorem MeasureUniformOnCond_2.mvPDvdEval [DecidableEq σ] {Z : σ → smVarieties} (h : R.MeasureUniformOnCond_2 Z) (l : ∀ α i, Loc (Z α i)) {α γ : σ}
    (hNeA : α ≠ γ) {β χ : unifOnA} (hβ : R.FilterExp2 β) (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) :
    R.MeasureUniformOnCond_2 (Function.update Z α (β • Z α + χ • Z γ)) := by
  obtain ⟨E, hE⟩ := zModLePow l h
  refine (hE.mvPDvdEval hNeA hβ h0).primesIffFEq fun δ i => ?_
  by_cases hδ : δ = α
  · rw [hδ, Function.update_self]
    exact ((l α i).evalEqZero (l γ i)).comp fun c => β i * c.1 + χ i * c.2
  · rw [Function.update_of_ne hδ]
    exact l δ i
end UFTopUnif
end APF.Ultralimits
end

section -- P.M91480
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal
namespace APF.Ultralimits.OfDiscreteIco
section General
variable {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] [DiscreteMeasurableSpace γ]
/-- 给出 fderivEqAdd (p.map fun x => g (f x)) r 的上界。 -/ theorem addBound_339 {p : Measure α} {q : Measure β} {r : Measure γ} [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure r] {f : α → β} {g : β → γ} {ε ε' : ℝ}
    (h : fderivEqAdd (p.map f) q ≤ ε) (h' : fderivEqAdd (q.map g) r ≤ ε') : fderivEqAdd (p.map fun x => g (f x)) r ≤ ε + ε' := by
  have h₁ := ciSupLeApplyLe (p.map f) q g
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h₁
  exact (addBd17 _ (q.map g) _).trans (add_le_add (h₁.trans h) h')
/-- 利用外延性证明 (uniformOn A).map f = uniformOn (f '' A)。 -/ theorem uniformOnEq {A : Set α} (hA : A.Finite) {f : α → β} (hf : Set.InjOn f A) :
    (uniformOn A).map f = uniformOn (f '' A) := by
  ext S hS
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    ← measureReal_def, map_measureReal_apply (Measurable.of_discrete) hS, unifEqNcard hA,
    unifEqNcard (hA.image f), ← Set.image_inter_preimage, (hf.mono Set.inter_subset_left).ncard_image, hf.ncard_image]
variable [Countable α] [Countable β] [Countable γ]
omit [Countable γ] in
/-- 以 fderivEqAdd (p.map f) p' 为上界。 -/ theorem prodBound_20 (p : Measure α) (p' : Measure γ) (q : Measure β) [IsProbabilityMeasure p]
    [IsProbabilityMeasure p'] [IsProbabilityMeasure q] (f : α → γ) : fderivEqAdd ((p.prod q).map (Prod.map f id)) (p'.prod q) ≤ fderivEqAdd (p.map f) p' := by
  rw [← Measure.map_prod_map _ _ Measurable.of_discrete measurable_id, Measure.map_id]
  simpa using prodLeAdd (p.map f) p' q q
/-- 以 fderivEqAdd (q.map f) q' 为上界。 -/ theorem prodBound_23 (p : Measure α) (q : Measure β) (q' : Measure γ) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure q'] (f : β → γ) : fderivEqAdd ((p.prod q).map (Prod.map id f)) (p.prod q') ≤ fderivEqAdd (q.map f) q' := by
  rw [← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id]
  simpa using prodLeAdd p p (q.map f) q'
/-- 利用外延性证明左端表达式等于 (p.prod r).prod q。 -/ theorem prodEq_83 (p : Measure α) (q : Measure β) (r : Measure γ) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure r] : (p.prod (q.prod r)).map (fun v => ((v.1, v.2.2), v.2.1)) = (p.prod r).prod q := by
  refine Measure.ext_of_singleton fun c => ?_
  have e : (fun v : α × β × γ => ((v.1, v.2.2), v.2.1)) ⁻¹' {c} = {c.1.1} ×ˢ {c.2} ×ˢ {c.1.2} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Prod.ext_iff]
    tauto
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, e, ← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton]
  simp only [Measure.prod_prod]
  ring
end General
/-- 改写后证明左端表达式等于 mesAux6 Q。 -/ theorem measureEq_44 {Q a : ℤ} (hQ : 1 ≤ Q) (ha : IsCoprime Q a) (m : ℤ) :
    (mesAux6 Q).map (fun r => (a * r + m) % Q) = mesAux6 Q := by
  have hAevalGtElim : 0 < Q := hQ
  have hinj : Set.InjOn (fun r => (a * r + m) % Q) (Set.Ico 0 Q) := fun r hr s hs h => by
    have h₁ : Q ∣ a * (s - r) := by
      have := Int.ModEq.dvd h
      rwa [add_sub_add_right_eq_sub, ← mul_sub] at this
    have h₂ : r ≡ s [ZMOD Q] := Int.modEq_iff_dvd.2 (ha.dvd_of_dvd_mul_left h₁)
    rwa [Int.ModEq, Int.emod_eq_of_lt hr.1 hr.2, Int.emod_eq_of_lt hs.1 hs.2] at h₂
  have hmaps : Set.MapsTo (fun r => (a * r + m) % Q) (Set.Ico 0 Q) (Set.Ico 0 Q) := fun r _ =>
    ⟨Int.emod_nonneg _ hAevalGtElim.ne', Int.emod_lt_of_pos _ hAevalGtElim⟩
  rw [mesAux6, uniformOnEq (Set.finite_Ico _ _) hinj, (((Set.finite_Ico _ _).injOn_iff_bijOn_of_mapsTo hmaps).1 hinj).image_eq]
/-- 逐点验证差的比较关系。 -/ theorem measureBound_4 (p : Measure ℤ) [IsProbabilityMeasure p] {Q : ℤ} (hQ : 1 ≤ Q) (m : ℤ) :
    fderivEqAdd (p.map fun x => (m - x) % Q) (mesAux6 Q) ≤ fderivEqAdd (p.map fun x => x % Q) (mesAux6 Q) := by
  have := isProbMeasMeas hQ
  have h := addBound_339 (p := p) (f := fun x => x % Q) le_rfl
    ((congrArg (fderivEqAdd · _) (measureEq_44 hQ (a := -1) isCoprime_one_right.neg_right m)).trans (valEqZero39 _)).le
  rw [add_zero] at h
  convert h using 3
  funext x
  rw [neg_one_mul, neg_add_eq_sub, Int.sub_emod_emod]
/-- 改写后证明和的比较关系。 -/ theorem prodLeMeasure_2 (p q : Measure ℤ) [IsProbabilityMeasure p] [IsProbabilityMeasure q] {Q Q' : ℤ} (hQ : 1 ≤ Q)
    (hQ' : 1 ≤ Q') (g : ℤ → ℤ) : fderivEqAdd ((p.prod q).map fun v => (v.1 % Q, (g v.1 - v.2) % Q')) ((mesAux6 Q).prod (mesAux6 Q')) ≤
      fderivEqAdd (p.map fun x => x % Q) (mesAux6 Q) + fderivEqAdd (q.map fun x => x % Q') (mesAux6 Q') := by
  have := isProbMeasMeas hQ
  have := isProbMeasMeas hQ'
  have h₀ : fderivEqAdd ((p.prod q).map Prod.swap) (q.prod p) ≤ 0 := by rw [Measure.prod_swap, valEqZero39]
  have h₁ := prodLeReal q (mesAux6 Q') p (fun v x => (g v - x) % Q') ∅ (valNonneg27 _ _)
    fun v _ => measureBound_4 q hQ' (g v)
  have h₂ : fderivEqAdd (((mesAux6 Q').prod p).map Prod.swap) (p.prod (mesAux6 Q')) ≤ 0 := by rw [Measure.prod_swap, valEqZero39]
  have h := addBound_339 (addBound_339 (addBound_339 h₀ h₁) h₂) (prodBound_20 p (mesAux6 Q) (mesAux6 Q') fun x => x % Q)
  rw [measureReal_empty, zero_add, add_zero, add_zero, add_comm] at h
  exact h
/-- 给出 |((a * v / c : ℤ) : ℝ)| 的上界。 -/ private theorem expHc {y : ℝ} {a c : ℕ} (hc : 1 ≤ c) {v : ℤ} (hvAux : |(v : ℝ)| ≤ Real.exp y) :
    |((a * v / c : ℤ) : ℝ)| ≤ a * Real.exp y / c + 1 := by
  have hc0 : (0 : ℤ) < c := by exact_mod_cast hc
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have h₁ : (c : ℝ) * (a * v / c : ℤ) + (a * v % c : ℤ) = a * v := by exact_mod_cast Int.mul_ediv_add_emod (a * v) c
  have h₂ : (0 : ℝ) ≤ (a * v % c : ℤ) := by exact_mod_cast Int.emod_nonneg _ hc0.ne'
  have h₃ : ((a * v % c : ℤ) : ℝ) ≤ c := by exact_mod_cast (Int.emod_lt_of_pos _ hc0).le
  have h₄ : |(a : ℝ) * v| ≤ a * Real.exp y := by
    rw [abs_mul, Nat.abs_cast]
    gcongr
  obtain ⟨h₅, h₆⟩ := abs_le.1 h₄
  rw [div_add_one hc'.ne', le_div_iff₀ hc', ← abs_of_pos hc', ← abs_mul, abs_of_pos hc', abs_le]
  constructor <;> linarith
/-- 逐点验证对数的比较关系。 -/ theorem measureLeExp_9 (x y : ℝ) {a c : ℕ} (hc : 1 ≤ c) (hac : Nat.Coprime a c) :
    fderivEqAdd (((mes4 x).prod (mes4 y)).map fun v => ((c : ℤ) * v.1 + a * v.2, v.2 / (c : ℤ)))
      ((mes4 (x + Real.log c)).prod (mes4 (y - Real.log c))) ≤
      2 * (a * Real.exp y / c + 1) / Real.exp x + 2 * c / Real.exp y + 2 * c / Real.exp (x + Real.log c) := by
  have hc1 : (1 : ℤ) ≤ c := by exact_mod_cast hc
  have := isProbMeasMeas hc1
  have h₁ := prodLeReal (mes4 x) (mes4 x) (mes4 y) (fun v t => t + a * v / (c : ℤ))
    {v | Real.exp y < |(v : ℝ)|} (ε := 2 * (a * Real.exp y / c + 1) / Real.exp x) (by positivity) fun v hvAux =>
      (mesLeExp2 x _).trans (by gcongr; exact expHc hc (not_lt.1 hvAux))
  rw [measureReal_def, ArHeights6.mesEqZero2, ENNReal.toReal_zero, add_zero] at h₁
  have h₂ := (prodBound_23 (mes4 x) (mes4 y) (mesAux10 y c) _).trans (mesLeExp4 y hc)
  have h₃ : fderivEqAdd (((mes4 x).prod (mesAux10 y c)).map (Prod.map id (Prod.map id fun r => (a * r + 0) % (c : ℤ))))
      ((mes4 x).prod (mesAux10 y c)) ≤ 0 := by
    refine (prodBound_23 _ _ _ _).trans ((prodBound_23 _ _ _ _).trans ?_)
    rw [measureEq_44 hc1 (Nat.isCoprime_iff_coprime.2 hac.symm), valEqZero39]
  have h₄ : fderivEqAdd (((mes4 x).prod (mesAux10 y c)).map fun v => ((v.1, v.2.2), v.2.1))
      ((mesAux10 (x + Real.log c) c).prod (mes4 (y - Real.log c))) ≤ 0 := by
    rw [prodEq_83, mesAux10, add_sub_cancel_right, valEqZero39]
  have h₅ := (prodBound_20 _ _ (mes4 (y - Real.log c)) _).trans (recombinedLawBound (x + Real.log c) hc)
  have h := addBound_339 (addBound_339 (addBound_339 (addBound_339 h₁ h₂) h₃) h₄) h₅
  rw [add_zero, add_zero] at h
  convert h using 3
  funext v
  have e := Int.mul_ediv_add_emod (a * v.2) c
  have e' : a * (v.2 % c) % (c : ℤ) = a * v.2 % c := (Int.mod_modEq v.2 c).mul_left a
  simp only [Prod.map, id, add_zero, e', Prod.mk.injEq, and_true]
  linarith
/-- 改写后证明对数的比较关系。 -/ theorem measureLeExp_7 (x y : ℝ) {a c : ℕ} (hc : 1 ≤ c) (hac : Nat.Coprime a c) :
    fderivEqAdd (((mes4 x).prod (mes4 y)).map fun v => (c : ℤ) * v.1 + a * v.2) (mes4 (x + Real.log c)) ≤
      2 * (a * Real.exp y / c + 1) / Real.exp x + 2 * c / Real.exp y + 2 * c / Real.exp (x + Real.log c) := by
  have h₁ : fderivEqAdd (((mes4 (x + Real.log c)).prod (mes4 (y - Real.log c))).map Prod.fst)
      (mes4 (x + Real.log c)) ≤ 0 := by rw [Measure.map_fst_prod, measure_univ, one_smul, valEqZero39]
  simpa only [add_zero] using addBound_339 (measureLeExp_9 x y hc hac) h₁
/-- 逐点验证对数的比较关系。 -/ theorem measureLeExp_5 (x y : ℝ) {u : ℕ} (hu : 1 ≤ u) {Q Q' : ℤ} (hQ : 1 ≤ Q) (hQ' : 1 ≤ Q') :
    fderivEqAdd (((mes4 x).prod (mes4 y)).map fun v => ((u * v.1 + v.2) % Q, v.1 % Q')) ((mesAux6 Q).prod (mesAux6 Q')) ≤
      (2 * ((1 : ℕ) * Real.exp y / u + 1) / Real.exp x + 2 * u / Real.exp y + 2 * u / Real.exp (x + Real.log u)) +
        (fderivEqAdd ((mes4 (x + Real.log u)).map fun t => t % Q) (mesAux6 Q) + fderivEqAdd ((mes4 (y - Real.log u)).map fun t => t % Q') (mesAux6 Q')) := by
  have := isProbMeasMeas hQ
  have := isProbMeasMeas hQ'
  have h := addBound_339 (measureLeExp_9 x y hu (Nat.coprime_one_left u)) (prodLeMeasure_2 _ _ hQ hQ' fun t => t / (u : ℤ))
  convert h using 3
  funext v
  have hu0 : (u : ℤ) ≠ 0 := by omega
  simp only [Nat.cast_one, one_mul]
  rw [add_comm (u * v.1), Int.add_mul_ediv_left _ _ hu0, add_sub_cancel_left]
section MaxCandidateOrderCond
variable {κ τ : Type} [Fintype κ] [Fintype τ]
/-- 给出 liE 的逐点定义。 -/ def liE (c : (κ → ℤ × ℤ) × (τ → ℤ)) : κ ⊕ κ ⊕ τ → ℤ :=
  Sum.elim (fun k => (c.1 k).1) (Sum.elim (fun k => (c.1 k).2) c.2)
/-- 利用外延性证明左端表达式等于 Measure.pi μ。 -/ theorem measureEq_34 (μ : κ ⊕ κ ⊕ τ → Measure ℤ) [∀ s, IsProbabilityMeasure (μ s)] :
    ((Measure.pi fun k => (μ (.inl k)).prod (μ (.inr (.inl k)))).prod (Measure.pi fun β => μ (.inr (.inr β)))).map
      liE = Measure.pi μ := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  have e : liE ⁻¹' Set.univ.pi s = (Set.univ.pi fun k => s (.inl k) ×ˢ s (.inr (.inl k))) ×ˢ Set.univ.pi fun β => s (.inr (.inr β)) := by
    ext c
    simp [liE, Sum.forall, forall_and, and_assoc]
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, e, Measure.prod_prod, Measure.pi_pi,
    Measure.pi_pi, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Measure.prod_prod, Finset.prod_mul_distrib, mul_assoc]
/-- 逐步推得和式的比较关系。 -/ theorem measureLeInl (μ ν : κ ⊕ κ ⊕ τ → Measure ℤ) [∀ s, IsProbabilityMeasure (μ s)] [∀ s, IsProbabilityMeasure (ν s)]
    (φ : κ → ℤ × ℤ → ℤ × ℤ) (ψ : τ → ℤ → ℤ) : fderivEqAdd ((Measure.pi μ).map fun v =>
             liE (fun k => φ k (v (.inl k), v (.inr (.inl k))), fun β => ψ β (v (.inr (.inr β))))) (Measure.pi ν) ≤
      ∑ k, fderivEqAdd (((μ (.inl k)).prod (μ (.inr (.inl k)))).map (φ k)) ((ν (.inl k)).prod (ν (.inr (.inl k)))) +
        ∑ β, fderivEqAdd ((μ (.inr (.inr β))).map (ψ β)) (ν (.inr (.inr β))) := by
  have h := ciSupLeApplyLe
    (((Measure.pi fun k => (μ (.inl k)).prod (μ (.inr (.inl k)))).prod (Measure.pi fun β => μ (.inr (.inr β)))).map
      (Prod.map (fun p k => φ k (p k)) fun w β => ψ β (w β)))
    ((Measure.pi fun k => (ν (.inl k)).prod (ν (.inr (.inl k)))).prod (Measure.pi fun β => ν (.inr (.inr β)))) liE
  rw [measureEq_34, Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h
  rw [← measureEq_34 μ, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  refine le_trans h ?_
  rw [← Measure.map_prod_map _ _ Measurable.of_discrete Measurable.of_discrete, Measure.pi_map_pi fun _ => Measurable.of_discrete.aemeasurable,
    Measure.pi_map_pi fun _ => Measurable.of_discrete.aemeasurable]
  exact (prodLeAdd _ _ _ _).trans (add_le_add (mesLeSum _ _) (mesLeSum _ _))
end MaxCandidateOrderCond
end APF.Ultralimits.OfDiscreteIco
end

section -- P.M38983
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.IsBigAsymptotics
variable {R : UFTopUnif}
/-- 选取 P 使 q (i, P)。 -/ theorem primeLtOne {q : ℕ × Nat.Primes → Prop} (h : ∀ᶠ p in R.filterPrimes, q p) :
    ∀ᶠ i in (R.U : Filter ℕ), ∃ P, q (i, P) := by
  by_contra none
  obtain ⟨p, hp, hp'⟩ := (h.and (R.tendstoFilterPrimes.eventually (Ultrafilter.eventually_not.2 none))).exists
  exact hp' ⟨p.2, hp⟩
/-- 证明关于FilterPrimesPrimes的断言。 -/ theorem subsingletonElimAux_3 {σ : Type} [Fintype σ] (d d' : DecidableEq σ) {Z : σ → smVarieties} {E}
    (h : @UFTopUnif.FilterPrimesPrimes R σ _ d Z E) : @UFTopUnif.FilterPrimesPrimes R σ _ d' Z E := Subsingleton.elim d d' ▸ h
/-- 逐步推得对数的等式。 -/ theorem tendstoGtLog_6 :
    Tendsto (fun p : ℕ × Nat.Primes => Real.log ((p.2 : ℕ) ^ R.n : ℕ) / R.J p.1) R.filterPrimes (𝓝 0) := by
  have hJA := UFTopUnif.tendstoFilter.comp R.tendstoFilterPrimes
  have sq := (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp hJA
  refine squeeze_zero' ?_ ?_ sq
  · filter_upwards [hJA.eventually_ge_atTop 0] with p hp using div_nonneg (Real.log_natCast_nonneg _) hp
  · filter_upwards [hJA.eventually_ge_atTop 1, IdxDiscrete.powLeExp_9 (R := R)] with p hp hle
    have pos : (0 : ℝ) < ((p.2 : ℕ) ^ R.n : ℕ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    refine div_le_div_of_nonneg_right ((Real.log_le_iff_le_exp pos).2 (le_trans ?_ hle)) (zero_le_one.trans hp)
    exact le_mul_of_one_le_left pos.le hp
/-- 化简后得到极限的等式。 -/ theorem tendstoGtTop18 {D : ∀ p : ℕ × Nat.Primes, MSS → ZMod ((p.2 : ℕ) ^ R.n)} (l : ∀ᶠ p in R.filterPrimes, Loc (D p))
    (h : (fun p => eventProb fun ω => D p ω ≠ 0) =O[R.filterPrimes] fun p => 1 / R.J p.1) : Tendsto (fun p => ResGeo.H (D p)) R.filterPrimes (𝓝 0) := by
  have small : Tendsto (fun p => eventProb fun ω => D p ω ≠ 0) R.filterPrimes (𝓝 0) :=
    h.trans_tendsto (tendsto_const_nhds.div_atTop (UFTopUnif.tendstoFilter.comp R.tendstoFilterPrimes))
  have binary := (Real.binEntropy_continuous.tendsto' 0 0 Real.binEntropy_zero).comp small
  have count : Tendsto (fun p => (eventProb fun ω => D p ω ≠ 0) * Real.log ((p.2 : ℕ) ^ R.n : ℕ)) R.filterPrimes (𝓝 0) :=
    (h.mul (isBigO_refl _ _)).trans_tendsto (tendstoGtLog_6.congr fun p => (one_div_mul_eq_div _ _).symm)
  refine squeeze_zero' (.of_forall fun p => ResGeo.valNonneg20 _) (l.mono fun p hp => ?_) (by simpa using binary.add count)
  simpa [ZMod.card] using ResGeo.binBd2 hp 0
/-- 用反证法证明极限的等式。 -/ theorem tendstoGtFilterPrimes {Z : Unit → smVarieties} {E E'} (h : R.FilterPrimesPrimes Z E) (h' : R.FilterPrimesPrimes Z E') :
    Tendsto (fun p => ResGeo.H fun ω => E p () ω - E' p () ω) R.filterPrimes (𝓝 0) := by
  refine tendstoGtTop18 ((h.1.and h'.1).mono fun p hp => (hp.1.1.evalEqZero hp.2.1).comp fun c => c.1 () - c.2 ()) ?_
  refine IdxDiscrete.fEq_5 (h.2.add h'.2) (fun _ => IdxDiscrete.valNonneg6 _) (.of_forall fun p => ?_)
  refine le_trans (measureReal_mono fun ω hω => ?_) (measureReal_union_le _ _)
  by_contra agree
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at agree
  exact hω (by rw [agree.1, agree.2, sub_self])
end APF.Ultralimits.IsBigAsymptotics
end

section -- P.M63356
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
/-- 求出 ∑ j : Fin n, (top n t j : ℝ) * f j 的等价表达式。 -/ theorem topEqMul_2 {n : ℕ} (hn : 0 < n) (t : ℝ≥0) (f : ℕ → ℝ) :
    ∑ j : Fin n, (top n t j : ℝ) * f j = t * f (n - 1) := by
  rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
  · rw [top, ite_eq_left (by simp only; omega)]
  · intro j _ hj
    rw [top, ite_eq_right fun h => hj (Fin.ext (by simp only; omega)), NNReal.coe_zero, zero_mul]
  · simp
/-- 求出 eNNRealLeMetric n κ (top n t) 的等价表达式。 -/ theorem topEqMul {n : ℕ} (κ : ℝ) (t : ℝ≥0) : eNNRealLeMetric n κ (top n t) = t * (n * κ) := by
  cases n with
  | zero => simp [eNNRealLeMetric]
  | succ m => simpa [eNNRealLeMetric, mul_assoc] using topEqMul_2 m.succ_pos t fun j => (j + 1) * κ
/-- 借助整数运算证明 subMemL a l = 0。 -/ theorem subMemEqZero2 {n l : ℕ} (a : Fin n → ℝ≥0) (h : n ≤ l) : subMemL a l = 0 :=
  Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)
/-- 逐步推得 subMemL (top n t) l ≤ t。 -/ theorem subMembershipLeT (n : ℕ) (t : ℝ≥0) (l : ℕ) : subMemL (top n t) l ≤ t := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [subMemL]
  · refine (Finset.sum_le_sum fun j _ => ite_le_sup _ _ _).trans (le_of_eq (NNReal.eq ?_))
    simpa using topEqMul_2 hn t fun _ => 1
/-- 分情况证明 wt n (i + 1) = wt n i + top n 1。 -/ theorem addEqTop (n i : ℕ) : wt n (i + 1) = wt n i + top n 1 := by
  funext j
  simp only [wt, top, Pi.add_apply]
  split_ifs <;> simp
/-- 逐步推得 SubMem (wt n (i + 1)) (wt n i)。 -/ theorem subMembershipAddLeAdd (n i : ℕ) : SubMem (wt n (i + 1)) (wt n i) := fun l => by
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
/-- 化简后得到和式的等式。 -/ theorem sumEqMin {σ : Type} [Fintype σ] [DecidableEq σ] (n : ℕ) (κ : ℝ) (f g : σ × Fin n → ℝ) :
    ∑ p, ∑ q, f p * cardEqT σ n κ p q * g q = ∑ α, ∑ j : Fin n, ∑ j' : Fin n, f (α, j) * g (α, j') * ((min (j : ℕ) j' + 1) * κ) := by
  simp only [Fintype.sum_prod_type, cardEqT, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_right_comm (f _)]
/-- 用归纳法证明左端表达式等于 m * (m + 1) * (2 * m + 1) / 6。 -/ theorem rangeEqAdd_8 (m : ℕ) : ∑ j ∈ Finset.range m, ∑ j' ∈ Finset.range m, ((min j j' : ℕ) + 1 : ℝ) =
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
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib (g := fun j => ((min j m : ℕ) + 1 : ℝ)), ih, row, min_comm m, min_self]
    push_cast
    ring
/-- 以 n ^ 3 / 3 为上界。 -/ theorem topLePow_2 (n i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((wt n i j : ℝ) - top n i j) * (wt n i j' - top n i j') * (min (j : ℕ) j' + 1) ≤ n ^ 3 / 3 := by
  cases n with
  | zero => simp
  | succ m =>
    have last : (wt (m + 1) i (Fin.last m) : ℝ) - top (m + 1) i (Fin.last m) = 0 := by simp [wt, top]
    have init : ∀ j : Fin m, (wt (m + 1) i j.castSucc : ℝ) - top (m + 1) i j.castSucc = 1 := fun j => by
      simp [wt, top, j.2.ne]
    simp only [Fin.sum_univ_castSucc, last, init, Fin.val_castSucc, mul_zero, zero_mul, add_zero, one_mul, Finset.sum_const_zero]
    have := rangeEqAdd_8 m
    simp only [Finset.sum_range] at this
    rw [this]
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    push_cast
    nlinarith [mul_nonneg hm hm]
namespace LimitGeometry
variable {R : UFTopUnif} (W : LimitGeometry R)
/-- 要求 (∀ α, ∃ z, R.MesUnif (Z α) z) 等条件。 -/
def FamA {σ : Type} [Fintype σ] (R : UFTopUnif) (Z : σ → smVarieties) : Prop := (∀ α, ∃ z, R.MesUnif (Z α) z) ∧ R.MeasureUniformOnCond_2 Z
variable {σ τ : Type} [Fintype σ] [Fintype τ] {Z : σ → smVarieties}
/-- 证明 FamA R Z。 -/ theorem FamA.famAux_2 {z} (h : R.LocMeasureCond_2 Z z) : FamA R Z := ⟨fun α => ⟨_, h.addGtLog α⟩, h.cardCompTendsto⟩
/-- 证明 Loc (Z α i)。 -/ theorem FamA.detLog (h : FamA R Z) (α i) : Loc (Z α i) := (h.1 α).elim fun _ hz => hz.1 () i
/-- 证明 FamA R (Z ∘ e)。 -/ theorem FamA.comp (h : FamA R Z) (e : τ ↪ σ) : FamA R (Z ∘ e) := ⟨fun β => h.1 (e β), h.2.comp h.detLog e⟩
/-- 分情况证明关于和的断言。 -/ theorem FamA.mvPDvdEval [DecidableEq σ] (h : FamA R Z) {α γ : σ} (hNeA : α ≠ γ) {β χ : unifOnA} (hβ : R.FilterExp2 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.MesUnif (β • Z α + χ • Z γ) z) : FamA R (Function.update Z α (β • Z α + χ • Z γ)) := by
  refine ⟨fun δ => ?_, h.2.mvPDvdEval h.detLog hNeA hβ h0⟩
  by_cases hδ : δ = α
  · rwa [hδ, Function.update_self]
  · rw [Function.update_of_ne hδ]
    exact h.1 δ
/-- 改写后证明 g • (0 : W.X) = 0。 -/ theorem valEqZero4 (g : ProjVarsAux) : g • (0 : W.X) = 0 := by
  rw [← MetricCone.zero_smul' (0 : W.X), W.projectiveVarieties_8, MetricCone.zero_smul', MetricCone.zero_smul']
/-- 改写后证明 dist (g • x) (g • y) = dist x y。 -/ theorem distEq_85 (g : ProjVarsAux) (x y : W.X) : dist (g • x) (g • y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricCone.distEqSm, MetricCone.distEqSm, W.mat11, W.mat11, W.mat11]
/-- 改写后证明 W.K Z 0 = 0。 -/ theorem valueEqZero_197 (h : FamA R Z) : W.K Z 0 = 0 := by
  classical
  obtain ⟨c, hc⟩ := W.combEq_2 Z h.1 h.2
  rw [← hc, c.combEqZero]
/-- 求出 W.K Z (a + b) 的等价表达式。 -/ theorem addEq_24 (h : FamA R Z) (a b) : W.K Z (a + b) = (APF.Ultralimits.MetricCone.box (W.K Z a) (W.K Z b)) := by
  classical
  obtain ⟨c, hc⟩ := W.combEq_2 Z h.1 h.2
  rw [← hc, c.add7]
/-- 改写后证明 W.K Z (t • a) = t • W.K Z a。 -/ theorem combEqFamEq (h : FamA R Z) (t : ℝ≥0) (a) : W.K Z (t • a) = t • W.K Z a := by
  classical
  obtain ⟨c, hc⟩ := W.combEq_2 Z h.1 h.2
  rw [← hc, c.spanEq]
/-- 求出 matA (W.K Z a) (W.K Z b) 的等价表达式。 -/ theorem matrixEqMin (h : FamA R Z) (a b) : matA (W.K Z a) (W.K Z b) =
    ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n, (a (α, j) : ℝ) * b (α, j') * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.combEq_2 Z h.1 h.2
  rw [← hc, c.matE95, sumEqMin]
/-- 求出 dist (W.K Z a) (W.K Z b) ^ 2 的等价表达式。 -/ theorem distEqMin (h : FamA R Z) (a b) : dist (W.K Z a) (W.K Z b) ^ 2 = ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n,
    ((a (α, j) : ℝ) - b (α, j)) * (a (α, j') - b (α, j')) * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.combEq_2 Z h.1 h.2
  rw [← hc, c.distEqSum, sumEqMin]
/-- 证明 (W.K Z) 的连续性。 -/ theorem continuousAux_12 (h : FamA R Z) : Continuous (W.K Z) := by
  classical
  obtain ⟨c, hc⟩ := W.combEq_2 Z h.1 h.2
  exact hc ▸ c.continuousComb
/-- 求出 W.K (Z ∘ e) (fun p => a (e p.1, p.2)) 的等价表达式。 -/
theorem toEmbeddingAbsurdGt (h : FamA R Z) (e : τ ≃ σ) (a) : W.K (Z ∘ e) (fun p => a (e p.1, p.2)) = W.K Z a :=
  (W.locLamGt Z e.toEmbedding a h.1 h.2 fun p hp => absurd (e.surjective p.1) hp).symm
/-- 用反证法证明 W.K Z a = W.K Z' a。 -/
theorem embeddingSubtypeEq {Z' : σ → smVarieties} (h : FamA R Z) (h' : FamA R Z') (a) (e : ∀ α, (∃ j, a (α, j) ≠ 0) → Z α = Z' α) : W.K Z a = W.K Z' a := by
  classical
  let i : {α // ∃ j, a (α, j) ≠ 0} ↪ σ := Function.Embedding.subtype _
  have off : ∀ p, p.1 ∉ Set.range i → a p = 0 := fun p hp => by
    by_contra hNeA
    exact hp ⟨⟨p.1, p.2, hNeA⟩, rfl⟩
  rw [W.locLamGt Z i a h.1 h.2 off, W.locLamGt Z' i a h'.1 h'.2 off]
  exact congrArg (W.K · _) (funext fun α => e α α.2)
/-- 逐点验证W.K的等式。 -/ theorem iteEqRightIteEqLeftGt [DecidableEq σ] (h : FamA R Z) (α : σ) (y : Fin R.n → ℝ≥0) :
    W.K Z (fun p => if p.1 = α then y p.2 else 0) = W.K (fun _ : Unit => Z α) fun p => y p.2 := by
  rw [W.locLamGt Z ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ _ h.1 h.2 fun p hp => ite_eq_right fun e => hp ⟨(), e.symm⟩]
  exact congrArg (W.K _) (funext fun p => ite_eq_left rfl)
/-- 求出 W.K ![X, Y] a 的等价表达式。 -/ theorem finCasesConvLhsGt {X Y : smVarieties} (h : FamA R ![X, Y]) (a : Fin 2 × Fin R.n → ℝ≥0) : W.K ![X, Y] a =
    (APF.Ultralimits.MetricCone.box (W.K (fun _ : Unit => X) (fun p => a (0, p.2))) (W.K (fun _ : Unit => Y) fun p => a (1, p.2))) := by
  have split : a = (fun p => if p.1 = 0 then a (0, p.2) else 0) + fun p => if p.1 = 1 then a (1, p.2) else 0 := by
    funext ⟨α, j⟩
    fin_cases α <;> simp
  conv_lhs => rw [split]
  rw [W.addEq_24 h, W.iteEqRightIteEqLeftGt h 0 fun j => a (0, j), W.iteEqRightIteEqLeftGt h 1 fun j => a (1, j)]
  rfl
/-- 逐点验证 W.ζ t X = t • W.ζ 1 X。 -/ theorem famFamEq {X z} (h : R.MesUnif X z) (t : ℝ≥0) : W.ζ t X = t • W.ζ 1 X := by
  rw [ζ, ζ, ← W.combEqFamEq (FamA.famAux_2 h)]
  refine congrArg (W.K _) (funext fun p => ?_)
  simp [top]
/-- 借助整数运算证明matA的等式。 -/ theorem matrixEq_218 (h : FamA R Z) (a) (α : σ) : matA (W.K Z a) (W.ζ 1 (Z α)) = eNNRealLeMetric R.n W.κ fun j => a (α, j) := by
  classical
  rw [ζ, ← W.iteEqRightIteEqLeftGt h α (top R.n 1), W.matrixEqMin h, Finset.sum_eq_single α (fun β _ hβ => by simp [hβ]) (by simp)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have last := topEqMul_2 j.pos 1 fun j' => ((min (j : ℕ) j' : ℕ) + 1) * W.κ
  rw [min_eq_left (by omega), NNReal.coe_one, one_mul] at last
  simp only [ite_true, mul_assoc, ← Finset.mul_sum, last]
/-- 逐步推得 idealEqLog (W.ζ t X) = t * √W.z2A。 -/ theorem mulEq_122 {X z} (h : R.MesUnif X z) (t : ℝ≥0) : idealEqLog (W.ζ t X) = t * √W.z2A := by
  have one : idealEqLog (W.ζ 1 X) ^ 2 = W.z2A := by
    rw [MetricCone.powEqRk]
    exact (W.matrixEq_218 (FamA.famAux_2 h) _ ()).trans ((topEqMul _ _).trans (one_mul _))
  rw [W.famFamEq h, MetricCone.val3, ← one, Real.sqrt_sq dist_nonneg]
/-- 给出 W.D (APF.Ultralimits.MetricCone.box x y) 的上界。 -/ theorem addBound_47 (x y : W.X) : W.D (APF.Ultralimits.MetricCone.box x y) ≤ W.D x + W.D y := by
  have := W.col (ι := Empty) (fun a => a.elim) (fun a => a.elim) x y (fun a => a.elim) fun a => a.elim
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at this
  linarith
/-- 改写后证明 W.D 0 = 0。 -/ theorem depEqOne : W.D 0 = 0 := by
  rw [← MetricCone.zero_smul' (0 : W.X), W.natAbsEqMul2, NNReal.coe_zero, zero_mul]
/-- 给出 W.D (W.K Z a) 的上界。 -/ theorem sumBound_48 {z : σ → ℕ → ℝ} (h : ∀ α, R.MesUnif (Z α) (z α)) (hi : R.MeasureUniformOnCond_2 Z) (a) :
    W.D (W.K Z a) ≤ ∑ α, eNNRealLeMetric R.n W.κ (fun j => a (α, j)) * R.logLeRk2 (z α) := by
  classical
  have hZImpl : FamA R Z := ⟨fun α => ⟨_, h α⟩, hi⟩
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
/-- 改写后证明与g有关的存在性结论。 -/ theorem fderivE {Z' : σ → smVarieties} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i)) (hl : R.SameLaw Z Z') :
    ∃ g : ProjVarsAux, ∀ {ρ : Type} [Fintype ρ] (f : ρ → ℕ → (σ → ℤ) → ℤ), (∀ γ, ∃ y, R.MesUnif (fun i ω => f γ i fun α => Z α i ω) y) → ∀ a,
      g • W.K (fun γ i ω => f γ i fun α => Z α i ω) a = W.K (fun γ i ω => f γ i fun α => Z' α i ω) a := by
  obtain ⟨g, hg⟩ := UFTopUnif.existsProjectiveVarietiesReal l l' hl
  refine ⟨g, fun f hf a => ?_⟩
  rw [W.impSmulGt _ g a hf]
  exact W.impLocEq _ _ a (fun γ => (hf γ).imp fun _ hy => hy.smul g)
    (fun γ i => (ResGeo.Loc.prodSubms fun α => l' α i).comp (f γ i)) fun γ => UFTopUnif.RealCond_2.comp hg (f γ)
end LimitGeometry
end APF.Ultralimits
end

section -- P.M21092
open Filter Topology
open scoped NNReal BigOperators
namespace APF.Ultralimits
/-- 逐步推得 R.MesUnif (Z α + u • Z γ) (z α)。 -/
theorem UFTopUnif.LocMeasureCond_2.monoOfForall {R : UFTopUnif} {σ : Type} [Fintype σ] {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) {α γ : σ}
    (hNeA : α ≠ γ) {u : unifOnA}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (z γ i) ≤ Real.exp (z α i)) : R.MesUnif (Z α + u • Z γ) (z α) := by
  refine (UFTopUnif.addGt_9 (h.addGtLog α) (V := Z ∘ fun _ : Unit => γ) (fun _ => h.1 γ) (h.measureGtMono α _ fun _ => hNeA.symm)
    (fun i v => u i * v ()) ⟨1, ?_⟩).1
  refine UFTopUnif.FilterRealCond.mono' (h.addGtLog γ).finEqRk (.of_forall fun _ => MeasureTheory.measureReal_nonneg) ?_
  filter_upwards [hu, UFTopUnif.tendstoFilter.eventually_gt_atTop 0] with i hi hJA
  refine MeasureTheory.measureReal_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq, ← not_le] at hω ⊢
  refine fun small => hω ?_
  rw [Int.cast_mul, abs_mul, one_mul, le_div_iff₀' hJA, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_left small (by positivity)).trans hi
namespace LimitGeometry
variable {R : UFTopUnif} (W : LimitGeometry R) {𝔭 : valSr} {σ τ : Type} [Fintype σ] [Fintype τ] {Z Z' : σ → smVarieties}
/-- 限制 W.limTop 𝔭 x p + W.limTop 𝔭 z p 的上界。 -/
def HZCond (𝔭 : valSr) (x z : W.X) : Prop := ∀ p, W.limTop 𝔭 x p + W.limTop 𝔭 z p ≤ W.limTop 𝔭 (APF.Ultralimits.MetricCone.box x z) p
/-- 给出 W.contEqFderiv 𝔭 z x 的上界。 -/
theorem powBoundAux_572 (hWeightedHomogComponent : 𝔭.SrLam R) {x z : W.X} {ς : ℝ≥0} (renaming10 : 0 < ς) (h : W.HZCond 𝔭 x (ς • z)) :
    W.contEqFderiv 𝔭 z x ≤ ς * (idealEqLog z ^ 2 / 2) := by
  have col := h (W.ν 𝔭 x)
  have self := W.powEq_77 hWeightedHomogComponent 1 x
  have evalBd := W.lamLeDist hWeightedHomogComponent (APF.Ultralimits.MetricCone.box x (ς • z)) (W.ν 𝔭 x) (W.ν 𝔭 0)
  have norm := MetricCone.hMatrixEq x (ς • z)
  rw [one_smul, NNReal.coe_one, one_mul] at self
  rw [W.valueEqZero_54 _ _ hWeightedHomogComponent, W.hDistEq_3 _ _ hWeightedHomogComponent] at evalBd
  rw [← MetricCone.powEqRk, ← MetricCone.powEqRk, ← MetricCone.powEqRk, MetricCone.val3, MetricCone.matrixEq_90] at norm
  rw [W.natAbsEqMul _ _ _ _ hWeightedHomogComponent, self] at col
  refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 renaming10)
  rw [contEqFderiv]
  nlinarith [sq_nonneg (idealEqLog (APF.Ultralimits.MetricCone.box x (ς • z)) - idealEqLog x)]
/-- 证明 W.HZCond 𝔭 (W.K Z a) (W.K Z b)。 -/
theorem continuousContinuousId (hWeightedHomogComponent : 𝔭.SrLam R) (hZImpl : FamA R Z) {T : Set (σ × Fin R.n → ℝ≥0)} (hT : Dense T)
    (h : ∀ a ∈ T, ∀ b ∈ T, W.HZCond 𝔭 (W.K Z a) (W.K Z b)) (a b) : W.HZCond 𝔭 (W.K Z a) (W.K Z b) := fun p => by
  have limTop : Continuous fun x => W.limTop 𝔭 x p := (W.contGt3 hWeightedHomogComponent).comp (continuous_id.prodMk continuous_const)
  have fst := (W.continuousAux_12 hZImpl).comp (continuous_fst (Y := σ × Fin R.n → ℝ≥0))
  have snd := (W.continuousAux_12 hZImpl).comp (continuous_snd (X := σ × Fin R.n → ℝ≥0))
  exact closure_minimal (s := T ×ˢ T) (fun ⦃c⦄ hc => h c.1 hc.1 c.2 hc.2 p)
    (isClosed_le ((limTop.comp fst).add (limTop.comp snd)) (limTop.comp (MetricCone.contGt.comp (fst.prodMk snd))))
    (hT.prod hT (a, b))
/-- 由双向不等式得到 W.RampProfiles 𝔭 (Set.range (W.K Z))。 -/
theorem rangeAux_36 (hWeightedHomogComponent : 𝔭.SrLam R) (hZImpl : FamA R Z) (h : ∀ a b, W.HZCond 𝔭 (W.K Z a) (W.K Z b)) :
    W.RampProfiles 𝔭 (Set.range (W.K Z)) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  refine le_antisymm ?_ (W.valueNonneg_101 hWeightedHomogComponent _ _)
  have lim : Tendsto (fun ς : ℝ≥0 => (ς : ℝ) * (idealEqLog (W.K Z b) ^ 2 / 2)) (𝓝[>] 0) (𝓝 0) :=
    ((NNReal.continuous_coe.mul continuous_const).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun ς renaming10 => W.powBoundAux_572 hWeightedHomogComponent renaming10 ?_)
  rw [← W.combEqFamEq hZImpl]
  exact h _ _
/-- 改写后证明 W.RampProfiles 𝔭 (Set.range (W.K Z'))。 -/ theorem rangeAux_61 (hWeightedHomogComponent : 𝔭.SrLam R) {g : ProjVarsAux} (hg : ∀ a, g • W.K Z a = W.K Z' a)
    (h : W.RampProfiles 𝔭 (Set.range (W.K Z))) : W.RampProfiles 𝔭 (Set.range (W.K Z')) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [← hg, ← hg, W.subgroupEquivMatrixEqEq hWeightedHomogComponent]
  exact h _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
/-- 化简后得到关于像集的断言。 -/ theorem rangeAux_37 (hZImpl : FamA R Z) (e : τ ≃ σ) (h : W.RampProfiles 𝔭 (Set.range (W.K Z))) :
    W.RampProfiles 𝔭 (Set.range (W.K (Z ∘ e))) := by
  have sub : Set.range (W.K (Z ∘ e)) ⊆ Set.range (W.K Z) := by
    rintro _ ⟨a, rfl⟩
    exact ⟨fun p => a (e.symm p.1, p.2), by simpa using (W.toEmbeddingAbsurdGt hZImpl e fun p => a (e.symm p.1, p.2)).symm⟩
  exact fun x hx z hz => h x (sub hx) z (sub hz)
/-- 证明 W.RampProfiles 𝔭 (Set.range (W.K Z'))。 -/
theorem rangeAux_48 (hWeightedHomogComponent : 𝔭.SrLam R) {z} (hZImpl : R.LocMeasureCond_2 Z z) (hZ' : R.LocMeasureCond_2 Z' z)
    (h : W.RampProfiles 𝔭 (Set.range (W.K Z))) : W.RampProfiles 𝔭 (Set.range (W.K Z')) := by
  obtain ⟨g, hg⟩ := W.fderivE hZImpl.1 hZ'.1 (hZImpl.monoNonneg hZ')
  exact W.rangeAux_61 hWeightedHomogComponent (hg (fun α _ v => v α) fun α => ⟨_, hZImpl.addGtLog α⟩) h
/-- 逐点验证 FamA R ![Z 0 + Z 1, Z 0]。 -/ theorem famAux_22 {Z : Fin 2 → smVarieties} {z} (hZImpl : R.LocMeasureCond_2 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) : FamA R ![Z 0 + Z 1, Z 0] := by
  have size : R.MesUnif (Z 0 + (1 : unifOnA) • Z 1) (z 0) := hZImpl.monoOfForall zero_ne_one (by simpa using hz)
  have mvPDvdEval := (FamA.famAux_2 hZImpl).mvPDvdEval (α := 1) (γ := 0) one_ne_zero (β := 1) (χ := 1) (UFTopUnif.cGt 1)
    (.of_forall fun _ => one_ne_zero) ⟨z 0, by rwa [add_comm, one_smul _ (Z 0)]⟩
  convert mvPDvdEval.comp (Equiv.swap 0 1).toEmbedding using 1
  funext α
  fin_cases α <;> simp [add_comm]
/-- 逐点验证关于像集的断言。 -/
theorem rangeAux_46 (hWeightedHomogComponent : 𝔭.SrLam R) {Z Z' : Fin 2 → smVarieties} {z} (hZImpl : R.LocMeasureCond_2 Z z) (hZ' : R.LocMeasureCond_2 Z' z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i))
    (h : W.RampProfiles 𝔭 (Set.range (W.K ![Z 0 + Z 1, Z 0]))) : W.RampProfiles 𝔭 (Set.range (W.K ![Z' 0 + Z' 1, Z' 0])) := by
  obtain ⟨g, hg⟩ := W.fderivE hZImpl.1 hZ'.1 (hZImpl.monoNonneg hZ')
  have form : ∀ Y : Fin 2 → smVarieties, (fun γ i ω => ![fun _ v => v 0 + v 1, fun _ (v : Fin 2 → ℤ) => v 0] γ i
      fun α => Y α i ω) = ![Y 0 + Y 1, Y 0] := fun Y => by
    funext γ
    fin_cases γ <;> rfl
  have move := hg ![fun _ v => v 0 + v 1, fun _ v => v 0] (by
    simpa only [fun γ => congrFun (form Z) γ] using (famAux_22 hZImpl hz).1)
  rw [form, form] at move
  exact W.rangeAux_61 hWeightedHomogComponent move h
section Step
variable [DecidableEq σ] [DecidableEq τ] {α γ : σ} {u : unifOnA}
/-- 要求左端表达式等于 W.ν 𝔭 (W.K Z a)。 -/ def UpdateCond_3 (𝔭 : valSr) (u : unifOnA) (Z : σ → smVarieties) (α γ : σ) : Prop :=
  ∀ a, SubMem (fun j => a (α, j)) (fun j => a (γ, j)) → W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)
/-- 化简后得到关于和的断言。 -/ theorem FamA.famUpdate (hZImpl : FamA R Z) (hNeA : α ≠ γ) (hs : ∃ y, R.MesUnif (Z α + u • Z γ) y) :
    FamA R (Function.update Z α (Z α + u • Z γ)) := by
  simpa only [one_smul] using hZImpl.mvPDvdEval hNeA (β := 1) (χ := u) (UFTopUnif.cGt 1) (.of_forall fun _ => one_ne_zero)
    (by simpa only [one_smul] using hs)
omit [DecidableEq σ] in
/-- 改写后证明 idealEqLog (W.K Z' a) = idealEqLog (W.K Z a)。 -/
theorem sqEqSqDistNonnegEq (hZImpl : FamA R Z) (hZ' : FamA R Z') (a) : idealEqLog (W.K Z' a) = idealEqLog (W.K Z a) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricCone.powEqRk, MetricCone.powEqRk, W.matrixEqMin hZImpl, W.matrixEqMin hZ']
/-- 证明 W.UpdateCond_3 𝔭 u Z α γ。 -/
theorem updateCond_3 (hWeightedHomogComponent : 𝔭.SrLam R) (hZImpl : FamA R Z) (hNeA : α ≠ γ) (hs : ∃ y, R.MesUnif (Z α + u • Z γ) y)
    {T : Set (σ × Fin R.n → ℝ≥0)} (hT : {a | SubMem (fun j => a (α, j)) fun j => a (γ, j)} ⊆ closure T)
    (h : ∀ a ∈ T, W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)) : W.UpdateCond_3 𝔭 u Z α γ := fun _ ha => by
  have ν : Continuous (W.ν 𝔭) := (LipschitzWith.mk_one fun x y => W.hDistBound 𝔭 x y hWeightedHomogComponent).continuous
  exact closure_minimal (s := T) (fun ⦃a⦄ ha => h a ha)
    (isClosed_eq (ν.comp (W.continuousAux_12 (hZImpl.famUpdate hNeA hs))) (ν.comp (W.continuousAux_12 hZImpl))) (hT ha)
/-- 改写后证明 W.UpdateCond_3 𝔭 u (Z ∘ e) α γ。 -/ theorem updateCond (hZImpl : FamA R Z) (e : τ ≃ σ) {α γ : τ} (hNeA : α ≠ γ)
    (hs : ∃ y, R.MesUnif (Z (e α) + u • Z (e γ)) y) (h : W.UpdateCond_3 𝔭 u Z (e α) (e γ)) : W.UpdateCond_3 𝔭 u (Z ∘ e) α γ := fun a ha => by
  have step := h (fun p => a (e.symm p.1, p.2)) (by simpa using ha)
  rw [← W.toEmbeddingAbsurdGt hZImpl e, ← W.toEmbeddingAbsurdGt (hZImpl.famUpdate (e.injective.ne hNeA) hs) e,
    Function.update_comp_eq_of_injective _ e.injective] at step
  simpa using step
/-- 分情况证明 W.UpdateCond_3 𝔭 u Z' α γ。 -/
theorem updateCond_2 (hWeightedHomogComponent : 𝔭.SrLam R) {z} (hZImpl : R.LocMeasureCond_2 Z z) (hZ' : R.LocMeasureCond_2 Z' z) (hNeA : α ≠ γ)
    (hs : ∃ y, R.MesUnif (Z α + u • Z γ) y) (h : W.UpdateCond_3 𝔭 u Z α γ) : W.UpdateCond_3 𝔭 u Z' α γ := fun a ha => by
  obtain ⟨g, hg⟩ := W.fderivE hZImpl.1 hZ'.1 (hZImpl.monoNonneg hZ')
  have form : ∀ Y : σ → smVarieties, (fun δ i ω => (fun δ i (v : σ → ℤ) => if δ = α then v α + u i * v γ else v δ) δ i
      fun β => Y β i ω) = Function.update Y α (Y α + u • Y γ) := fun Y => by
    funext δ i ω
    by_cases hδ : δ = α <;> simp [hδ]
  have move := hg (fun δ i v => if δ = α then v α + u i * v γ else v δ) (by
    simpa only [← form Z] using ((FamA.famAux_2 hZImpl).famUpdate hNeA hs).1) a
  have statement_eq_proof_type : g • W.K Z a = W.K Z' a := hg (fun δ _ v => v δ) (fun δ => ⟨_, hZImpl.addGtLog δ⟩) a
  rw [form, form] at move
  rw [← move, ← statement_eq_proof_type, W.subgroupEquiv_5 _ _ _ hWeightedHomogComponent, W.subgroupEquiv_5 _ _ _ hWeightedHomogComponent, h a ha]
end Step
/-- 以 W.limTop 𝔭 logDetEqMax (W.ν 𝔭 z₀) 为上界。 -/
theorem powBoundAux_276 (hWeightedHomogComponent : 𝔭.SrLam R) {z₀ logDetEqMax x₀ xs c : W.X} {e : ℝ} (hn : idealEqLog logDetEqMax = idealEqLog z₀) (hx : idealEqLog x₀ ≤ idealEqLog z₀)
    (h₀ : dist x₀ z₀ ≤ e) (hs : dist xs logDetEqMax ≤ e) (hc : dist z₀ c ≤ e) (hcnAux : idealEqLog c ≤ idealEqLog z₀)
    (h : idealEqLog x₀ ^ 2 - dist c x₀ * idealEqLog x₀ ≤ W.limTop 𝔭 xs (W.ν 𝔭 c)) :
    idealEqLog z₀ ^ 2 - 6 * e * idealEqLog z₀ ≤ W.limTop 𝔭 logDetEqMax (W.ν 𝔭 z₀) := by
  have he : 0 ≤ e := dist_nonneg.trans hc
  have hz : 0 ≤ idealEqLog z₀ := dist_nonneg
  have low : idealEqLog z₀ - e ≤ idealEqLog x₀ := by
    linarith [dist_triangle_left z₀ 0 x₀]
  have opTgt : dist c x₀ * idealEqLog x₀ ≤ 2 * e * idealEqLog z₀ :=
    mul_le_mul (by linarith [dist_triangle_left c x₀ z₀, dist_comm x₀ z₀]) hx dist_nonneg (by positivity)
  have hHZ_2 := W.subLeDist_12 hWeightedHomogComponent xs logDetEqMax (W.ν 𝔭 c)
  have point := W.lamLeDist hWeightedHomogComponent logDetEqMax (W.ν 𝔭 c) (W.ν 𝔭 z₀)
  rw [W.hDistEq_3 _ _ hWeightedHomogComponent] at hHZ_2
  rw [hn] at point
  have e₁ : dist xs logDetEqMax * idealEqLog c ≤ e * idealEqLog z₀ := mul_le_mul hs hcnAux dist_nonneg he
  have e₂ : idealEqLog z₀ * dist (W.ν 𝔭 c) (W.ν 𝔭 z₀) ≤ idealEqLog z₀ * e :=
    mul_le_mul_of_nonneg_left ((W.hDistBound 𝔭 c z₀ hWeightedHomogComponent).trans ((dist_comm c z₀).trans_le hc)) hz
  nlinarith [sq_nonneg (idealEqLog x₀ - idealEqLog z₀), mul_le_mul_of_nonneg_left low hz]
end LimitGeometry
end APF.Ultralimits
end

section -- P.M29879
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.MeasureRealNonnegMeasureRealMonoTheory
open UFTopUnif Function
variable {R : UFTopUnif} {σ : Type}
/-- 化简后得到 𝔭.finInf i 非负。 -/ theorem finInfNonneg (𝔭 : valSr) (i : ℕ) : 0 ≤ 𝔭.finInf i := by
  cases 𝔭 <;> simp [valSr.finInf]
/-- 改写后证明 R.BelowA (u • Y) N'。 -/ theorem belowAux_2 {Y : smVarieties} {N N' : ℕ → ℝ} (h : R.BelowA Y N) (u : unifOnA)
    (hu : ∀ᶠ i in (R.U : Filter ℕ), |(u i : ℝ)| * N i ≤ N' i) : R.BelowA (u • Y) N' := by
  refine FilterRealCond.mono' h (Eventually.of_forall fun _ => measureReal_nonneg)
    (hu.mono fun i hi => measureReal_mono fun ω hω => ?_)
  rw [Set.mem_ofPred_eq, mul127, Int.cast_mul, abs_mul] at hω
  exact lt_of_mul_lt_mul_left (hi.trans_lt hω) (abs_nonneg _)
/-- 以 update Z α (Z α + u • Z γ) 定义此量。 -/
def mvPDvdEval [DecidableEq σ] (α γ : σ) (u : unifOnA) (Z : σ → smVarieties) : σ → smVarieties := update Z α (Z α + u • Z γ)
section ValFilter
variable [DecidableEq σ] {α β γ : σ}
/-- 求出 mvPDvdEval α γ u (mvPDvdEval α γ (-u) Z) 的等价表达式。 -/
theorem zEq_43 (hNeA : α ≠ γ) (u : unifOnA) (Z : σ → smVarieties) : mvPDvdEval α γ u (mvPDvdEval α γ (-u) Z) = Z := by
  simp [mvPDvdEval, hNeA.symm]
/-- 分情况证明左端表达式等于 mvPDvdEval α γ (u * v) Z。 -/ theorem mulEq_710 (hαβ : α ≠ β) (hNeAux_8 : β ≠ γ) (hαγ : α ≠ γ) (u v : unifOnA) (Z : σ → smVarieties) :
    mvPDvdEval α β (-u) (mvPDvdEval β γ (-v) (mvPDvdEval α β u (mvPDvdEval β γ v Z))) = mvPDvdEval α γ (u * v) Z := by
  funext δ
  by_cases hα : δ = α
  · simp only [hα, mvPDvdEval, update_self, update_of_ne hαβ, update_of_ne hαβ.symm, update_of_ne hNeAux_8.symm, update_of_ne hαγ.symm]
    module
  · by_cases hβ : δ = β
    · simp only [hβ, mvPDvdEval, update_self, update_of_ne hαβ.symm, update_of_ne hNeAux_8.symm, update_of_ne hαγ.symm]
      module
    · simp only [mvPDvdEval, update_of_ne hα, update_of_ne hβ]
variable [Fintype σ]
/-- 用线性估计证明关于R.LocMeasureCond_2的断言。 -/ theorem updateAux {Z : σ → smVarieties} {s} (h : R.LocMeasureCond_2 Z s) (hNeA : α ≠ γ) {u : unifOnA}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (s γ i) ≤ Real.exp (s α i)) : R.LocMeasureCond_2 (mvPDvdEval α γ u Z) s := by
  refine (updateGt_3 h α (fun i x => u i * x γ) (fun i x y hxy => congrArg (u i * ·) (hxy γ hNeA.symm)) ⟨1, ?_⟩).1
  refine belowAux_2 (h.addGtLog γ).finEqRk u ?_
  filter_upwards [hu, IdxDiscrete.valuePos_18] with i hi hJA
  rw [le_div_iff₀ hJA]
  linarith
variable (W : LimitGeometry R) (𝔭 : valSr) (s : σ → ℕ → ℝ) (a : σ × Fin R.n → ℝ≥0)
/-- 要求 R.LocMeasureCond_2 (mvPDvdEval α γ u Z) s 等条件。 -/ def DifferentiableIcc (α γ : σ) (u : unifOnA) : Prop := ∀ Z : σ → smVarieties, R.LocMeasureCond_2 Z s →
  R.LocMeasureCond_2 (mvPDvdEval α γ u Z) s ∧ W.ν 𝔭 (W.K (mvPDvdEval α γ u Z) a) = W.ν 𝔭 (W.K Z a)
variable {W 𝔭 s a}
/-- 逐步推得 DifferentiableIcc W 𝔭 s a α γ (u * v)。 -/
theorem DifferentiableIcc.dualAux_20 (hαβ : α ≠ β) (hNeAux_8 : β ≠ γ) (hαγ : α ≠ γ) {u v : unifOnA} (hu : DifferentiableIcc W 𝔭 s a α β u)
    (hu' : DifferentiableIcc W 𝔭 s a α β (-u)) (hvAux : DifferentiableIcc W 𝔭 s a β γ v) (hv' : DifferentiableIcc W 𝔭 s a β γ (-v)) :
    DifferentiableIcc W 𝔭 s a α γ (u * v) := fun Z h => by
  obtain ⟨c₁, e₁⟩ := hvAux Z h
  obtain ⟨c₂, e₂⟩ := hu _ c₁
  obtain ⟨c₃, e₃⟩ := hv' _ c₂
  obtain ⟨c₄, e₄⟩ := hu' _ c₃
  rw [← mulEq_710 hαβ hNeAux_8 hαγ]
  exact ⟨c₄, e₄.trans (e₃.trans (e₂.trans e₁))⟩
/-- 改写后证明关于DifferentiableIcc的断言。 -/ theorem finInf_3 {𝔖} (hs : ∀ δ, s δ ∈ 𝔖) (hNeA : α ≠ γ) (hE : W.MatIsSymmCases 𝔭 𝔖 (s α) (s γ))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * 𝔭.finInf i * Real.exp (s γ i) ≤ Real.exp (s α i))
    (ha : SubMem (fun j => a (α, j)) fun j => a (γ, j)) : DifferentiableIcc W 𝔭 s a α γ 𝔭.finInf ∧ DifferentiableIcc W 𝔭 s a α γ (-𝔭.finInf) := by
  have habs : ∀ i, |(𝔭.finInf i : ℝ)| = 𝔭.finInf i := fun i => abs_of_nonneg (by exact_mod_cast finInfNonneg 𝔭 i)
  have step : ∀ Z, R.LocMeasureCond_2 Z s → W.ν 𝔭 (W.K (mvPDvdEval α γ 𝔭.finInf Z) a) = W.ν 𝔭 (W.K Z a) :=
    fun Z h => hE Z s α γ a hNeA h rfl rfl (fun δ _ _ => hs δ) ha
  refine ⟨fun Z h => ⟨updateAux h hNeA (by simpa only [habs] using hu), step Z h⟩, fun Z h => ?_⟩
  have h' : R.LocMeasureCond_2 (mvPDvdEval α γ (-𝔭.finInf) Z) s := updateAux h hNeA (by simpa only [Pi.neg_apply, Int.cast_neg, abs_neg, habs] using hu)
  exact ⟨h', by rw [← step _ h', zEq_43 hNeA]⟩
/-- 用归纳法证明关于乘方的断言。 -/ theorem finInf_2 {𝔖 r z} (hl : W.DepLamCond 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = wt R.n (r - k)) (k : ℕ) (hk : k < r) :
    DifferentiableIcc W 𝔭 s a (e 0) (e (k + 1)) (𝔭.finInf ^ (k + 1)) ∧ DifferentiableIcc W 𝔭 s a (e 0) (e (k + 1)) (-𝔭.finInf ^ (k + 1)) := by
  have step : ∀ k < r, DifferentiableIcc W 𝔭 s a (e k) (e (k + 1)) 𝔭.finInf ∧ DifferentiableIcc W 𝔭 s a (e k) (e (k + 1)) (-𝔭.finInf) := by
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
end ValFilter
/-- 给出 (𝔭.finInf i : ℝ) ^ k * Real.exp (z k i) 的上界。 -/
theorem finInfLeExp {W : LimitGeometry R} {𝔭 : valSr} {𝔖 r z} (hl : W.DepLamCond 𝔭 𝔖 r z) (k : ℕ) (hk : k ≤ r) :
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
end APF.Ultralimits.MeasureRealNonnegMeasureRealMonoTheory
end

section -- P.M07581
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
namespace LimitGeometry
open UFTopUnif MeasureRealNonnegMeasureRealMonoTheory L2
variable {R : UFTopUnif} (W : LimitGeometry R)
/-- 构造满足像集条件的 Γ。 -/ private theorem exetaleChart {σ : Type} [Fintype σ] {Z : σ → smVarieties} (h : FamA R Z) {m : ℕ} (a : σ × Fin R.n → ℝ≥0)
    (b : Fin m → σ × Fin R.n → ℝ≥0) : ∃ (Γ : Option (Fin m) → Option (Fin m) → ℝ) (c : CombAddEqMatrixCombData W.X _ Γ), Set.range c.comb ⊆ Set.range (W.K Z) ∧
      c.comb (Pi.single none 1) = W.K Z a ∧ ∀ l, c.comb (Pi.single (some l) 1) = W.K Z (b l) := by
  classical
  obtain ⟨c, hc⟩ := W.combEq_2 Z h.1 h.2
  obtain ⟨c', h₁, h₂⟩ := c.combEq fun o : Option (Fin m) => o.elim a b
  rw [← hc]
  exact ⟨_, c', Set.range_subset_iff.2 fun t => ⟨_, (h₁ t).symm⟩, h₂ none, fun l => h₂ (some l)⟩
/-- 逐步推得 dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e。 -/ theorem distLeE_2 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) (x x' : W.X) (e N : ℝ)
    (h : ∀ m : ℕ, ∃ (σ : Type) (_ : Fintype σ) (Z Z' : σ → smVarieties) (a a' : σ × Fin R.n → ℝ≥0)
      (b b' : Fin m → σ × Fin R.n → ℝ≥0), FamA R Z ∧ FamA R Z' ∧ W.RampProfiles 𝔭 (Set.range (W.K Z)) ∧
      W.RampProfiles 𝔭 (Set.range (W.K Z')) ∧ W.K Z a = x ∧ W.K Z' a' = x' ∧ (∀ l, W.K Z (b l) = W.K Z' (b' l)) ∧
      (∀ l, idealEqLog (W.K Z (b l)) ≤ N) ∧ Pairwise (fun l l' => matA (W.K Z (b l)) (W.K Z (b l')) = 0) ∧
      ∀ l, dist (W.ν 𝔭 (W.K Z (a + b l))) (W.ν 𝔭 (W.K Z' (a' + b' l))) ≤ e) : dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e := by
  refine W.distLeE_3 hWeightedHomogComponent x x' e N fun m => ?_
  obtain ⟨σ, _, Z, Z', a, a', b, b', hZImpl, hZ', hc, hc', rfl, rfl, hb, hN, ho, he⟩ := h m
  obtain ⟨Γ, c, s, ha, hy⟩ := W.exetaleChart hZImpl a b
  obtain ⟨Γ', c', s', ha', hy'⟩ := W.exetaleChart hZ' a' b'
  refine ⟨fun l => W.K Z (b l), _, _, hc, hc', hN, ho, ⟨Γ, Γ', c, c', s, s', ha, ha', fun l => ⟨hy l, (hy' l).trans (hb l).symm⟩⟩, fun l => ?_⟩
  have := he l
  rwa [W.addEq_24 hZImpl, W.addEq_24 hZ', ← hb] at this
/-- 以 wt n (![r, 0] p.1) p.2 定义此量。 -/ private def ofDiscreteAux (n r : ℕ) (p : Fin 2 × Fin n) : ℝ≥0 := wt n (![r, 0] p.1) p.2
/-- 以 R.n * √W.z2A 为上界。 -/ private theorem distLeMul_34 {X Y : smVarieties} {x y} (h : R.LocMeasureCond_2 ![X, Y] ![x, y]) (r : ℕ) :
    dist (W.K ![X, Y] (ofDiscreteAux R.n r)) (W.ζ r X) ≤ R.n * √W.z2A := by
  have hF := FamA.famAux_2 h
  have hζ : W.ζ r X = W.K ![X, Y] fun p => top R.n (![r, 0] p.1 : ℕ) p.2 := by
    refine (W.iteEqRightIteEqLeftGt hF 0 (top R.n r)).symm.trans (congrArg _ (funext fun ⟨α, j⟩ => ?_))
    fin_cases α <;> simp [top]
  have hκ := W.hValuePos_7.le
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [hζ, W.distEqMin hF, mul_pow, Real.sq_sqrt (by unfold z2A; positivity)]
  simp only [ofDiscreteAux, ← mul_assoc, ← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun α _ => topLePow_2 R.n _) hκ).trans ?_
  have : 0 ≤ (R.n : ℝ) ^ 3 * W.κ := by positivity
  rw [Fin.sum_univ_two, z2A]
  linarith
/-- 根据条件分段定义 finiteLevelIndex。 -/ private def finiteLevelIndex {m : ℕ} (r : ℕ) (l : Fin m) (k : ℕ) : Fin 2 ⊕ Fin m × Fin r :=
  if k = 0 then .inl 0 else if h : k < r then .inr (l, ⟨k, h⟩) else .inl 1
/-- 根据条件分段定义 elimAux_66。 -/ private def elimAux_66 (n r : ℕ) {m : ℕ} (l : Fin m) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim 0 fun q => if q.1 = l then wt n (r - q.2) p.2 else 0
/-- 给出 elimAux_56 的逐点定义。 -/ private def elimAux_56 (n r m : ℕ) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim (fun α => ofDiscreteAux n r (α, p.2)) 0
/-- 以 Sum.elim ![z 0, z r] fun q => z q.2 定义此量。 -/ private def sqrtBd (z : ℕ → ℕ → ℝ) (r m : ℕ) : Fin 2 ⊕ Fin m × Fin r → ℕ → ℝ :=
  Sum.elim ![z 0, z r] fun q => z q.2
/-- 证明 sqrtBd z r m δ ∈ 𝔖。 -/ private theorem sqrtBoundMembership {𝔭 : valSr} {𝔖 r z} (hl : W.DepLamCond 𝔭 𝔖 r z) (m : ℕ) : ∀ δ, sqrtBd z r m δ ∈ 𝔖 := by
  rintro (α | q)
  · fin_cases α
    exacts [(hl.1 0 r.zero_le).1, (hl.1 r le_rfl).1]
  · exact (hl.1 _ q.2.2.le).1
/-- 分情况证明关于乘方的断言。 -/ private theorem sqrtBoundElim {𝔭 : valSr} {𝔖 r z} (hr : 0 < r) (hl : W.DepLamCond 𝔭 𝔖 r z) {m : ℕ} (l : Fin m) :
    DifferentiableIcc W 𝔭 (sqrtBd z r m) (elimAux_56 R.n r m + elimAux_66 R.n r l) (.inl 0) (.inl 1) (𝔭.finInf ^ r) := by
  have h := finInf_2 (a := elimAux_56 R.n r m + elimAux_66 R.n r l) hl (W.sqrtBoundMembership hl m) (finiteLevelIndex r l) ?_ ?_ ?_
    (r - 1) (by omega)
  · rw [Nat.sub_add_cancel hr] at h
    simpa only [finiteLevelIndex, ite_true, hr.ne', ite_false, lt_irrefl, dite_false] using h.1
  · intro k k' hk hk'
    unfold finiteLevelIndex
    split_ifs <;> first | omega | simp [hk.ne]
  · intro k hk
    unfold finiteLevelIndex
    split_ifs with h₀ h₁
    · rw [h₀]
      rfl
    · rfl
    · rw [show k = r by omega]
      rfl
  · intro k hk
    funext j
    unfold finiteLevelIndex
    split_ifs with h₀ h₁
    · simp [elimAux_56, elimAux_66, ofDiscreteAux, h₀]
    · simp [elimAux_56, elimAux_66]
    · simp [elimAux_56, elimAux_66, ofDiscreteAux, show k = r by omega]
/-- 分情况证明和式的等式。 -/ private theorem elimEqMin_2 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → smVarieties} (h : FamA R Z) (l l' : Fin m) :
    matA (W.K Z (elimAux_66 R.n r l)) (W.K Z (elimAux_66 R.n r l')) = if l = l' then ∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (wt R.n (r - k) j : ℝ) * wt R.n (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.matrixEqMin h, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_eq_single l (fun l'' _ hNeA => by simp [elimAux_66, hNeA]) (by simp)]
  split_ifs with hl <;> simp [elimAux_66, hl]
/-- 求出 W.K Z (elimAux_56 R.n r m) 的等价表达式。 -/ private theorem elimEqInl_2 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → smVarieties} (h : FamA R Z) :
    W.K Z (elimAux_56 R.n r m) = W.K (Z ∘ .inl) (ofDiscreteAux R.n r) :=
  W.locLamGt Z Function.Embedding.inl _ h.1 h.2 (by rintro ⟨α | q, j⟩ hp <;> simp_all [elimAux_56])
/-- 逐点验证乘方的等式。 -/ private theorem finInfEq {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) {𝔖} (hc : W.RangeValSubringCond 𝔭 𝔖) {r z} (hr : 0 < r)
    (hl : W.DepLamCond 𝔭 𝔖 r z) {Z Y : smVarieties} (h : R.LocMeasureCond_2 ![Z, Y] ![z 0, z r]) : R.LocMeasureCond_2 ![Z + (𝔭.finInf ^ r) • Y, Y] ![z 0, z r] ∧
    W.ν 𝔭 (W.K ![Z, Y] (ofDiscreteAux R.n r)) = W.ν 𝔭 (W.K ![Z + (𝔭.finInf ^ r) • Y, Y] (ofDiscreteAux R.n r)) := by
  have exMatDiagonal : ∀ m : ℕ, ∃ V : Fin m × Fin r → smVarieties, R.LocMeasureCond_2 (Sum.elim ![Z, Y] V) (sqrtBd z r m) := fun m => by
    obtain ⟨V, -, -, hV⟩ := elimGt_3 h.1 (w := fun q : Fin m × Fin r => z q.2) fun q => (hl.1 _ q.2.2.le).2
    exact ⟨V, hV (fun α _ x => x α) _ h⟩
  have dualNum2 : ∀ {m : ℕ} (V : Fin m × Fin r → smVarieties),
      mvPDvdEval (.inl 0) (.inl 1) (𝔭.finInf ^ r) (Sum.elim ![Z, Y] V) ∘ .inl = ![Z + (𝔭.finInf ^ r) • Y, Y] := fun V => by
    funext α
    fin_cases α <;> rfl
  constructor
  · obtain ⟨V, hV⟩ := exMatDiagonal 1
    exact dualNum2 V ▸ (W.sqrtBoundElim hr hl 0 _ hV).1.comp Function.Embedding.inl
  refine dist_le_zero.1 (W.distLeE_2 hWeightedHomogComponent _ _ 0 √(∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
    (wt R.n (r - k) j : ℝ) * wt R.n (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨V, hV⟩ := exMatDiagonal (m + 1)
  have hV' := (W.sqrtBoundElim hr hl 0 _ hV).1
  have hF := FamA.famAux_2 hV
  have hF' := FamA.famAux_2 hV'
  refine ⟨_, inferInstance, _, _, elimAux_56 R.n r (m + 1), elimAux_56 R.n r (m + 1), fun l => elimAux_66 R.n r l.succ,
    fun l => elimAux_66 R.n r l.succ, hF, hF', hc _ _ hV (W.sqrtBoundMembership hl _), hc _ _ hV' (W.sqrtBoundMembership hl _),
    W.elimEqInl_2 hF, by rw [W.elimEqInl_2 hF', dualNum2], fun l => W.embeddingSubtypeEq hF hF' _ ?_, fun l => ?_, fun l l' hNeA => ?_, fun l => ?_⟩
  · rintro (α | q) ⟨j, hj⟩
    · exact absurd rfl hj
    · simp [mvPDvdEval]
  · refine Real.le_sqrt_of_sq_le ?_
    rw [MetricCone.powEqRk, W.elimEqMin_2 hF, ite_eq_left rfl]
  · exact (W.elimEqMin_2 hF _ _).trans (ite_eq_right fun e => hNeA (Fin.succ_injective _ e))
  · rw [(W.sqrtBoundElim hr hl l.succ _ hV).2, dist_self]
/-- 以 2 * R.n * √W.z2A 为上界。 -/
theorem distLeMul_54 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) {𝔖} (hc : W.RangeValSubringCond 𝔭 𝔖) {r z} (hr : 0 < r) (hl : W.DepLamCond 𝔭 𝔖 r z)
    {Z Y : smVarieties} (h : R.LocMeasureCond_2 ![Z, Y] ![z 0, z r]) : dist (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.finInf ^ r) • Y))) ≤ 2 * R.n * √W.z2A := by
  obtain ⟨h', e⟩ := W.finInfEq hWeightedHomogComponent hc hr hl h
  have d := (W.hDistBound 𝔭 _ _ hWeightedHomogComponent).trans (W.distLeMul_34 h r)
  have d' := (W.hDistBound 𝔭 _ _ hWeightedHomogComponent).trans (W.distLeMul_34 h' r)
  rw [← e] at d'
  linarith [dist_triangle_left (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.finInf ^ r) • Y)))
    (W.ν 𝔭 (W.K ![Z, Y] (ofDiscreteAux R.n r)))]
/-- 改写后证明 R.ProdRealCond Z fun _ : Unit => Y。 -/ private theorem yGt {Z Y : smVarieties} (hZImpl : ∀ i, Loc (Z i)) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i)))) :
    R.ProdRealCond Z fun _ : Unit => Y := by
  refine hi.mono (fun _ => valNonneg27 _ _) fun i => ?_
  have := ciSupLeApplyLe (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i)))
    (Prod.map id fun y (_ : Unit) => y)
  rwa [Measure.map_map Measurable.of_discrete ((msA (hZImpl i)).prodMk (msA (hY i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id, Measure.map_map Measurable.of_discrete (msA (hY i))] at this
/-- 逐点验证 R.LocMeasureCond_2 ![X, Y] ![x, y]。 -/ private theorem optionFinCases {X Y : smVarieties} {x y} (hX : R.MesUnif X x) (hY : R.MesUnif Y y)
    (h : R.ProdRealCond Y fun _ : Unit => X) : R.LocMeasureCond_2 ![X, Y] ![x, y] := by
  have := (LocMeasureCond_2.option hX hY h).comp ⟨![some (), none], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl
/-- 以 4 * R.n * √W.z2A 为上界。 -/
theorem distLeMul_29 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) {𝔖} (hc : W.RangeValSubringCond 𝔭 𝔖) {r z} (hl : W.DepLamCond 𝔭 𝔖 r z) {Z Y : smVarieties}
    (hZImpl : R.MesUnif Z (z 0)) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i))))
    (hb : R.BelowA Y fun i => Real.exp (z r i) / R.J i) : dist (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.finInf ^ r) • Y))) ≤ 4 * R.n * √W.z2A := by
  have small : R.BelowA ((𝔭.finInf ^ r) • Y) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine belowAux_2 hb _ ?_
    filter_upwards [finInfLeExp hl r le_rfl, IdxDiscrete.valuePos_18] with i h hJA
    rw [Pi.pow_apply, abs_of_nonneg (by exact_mod_cast pow_nonneg (finInfNonneg 𝔭 i) r), one_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) hJA.le
  have hZ' : R.MesUnif (Z + (𝔭.finInf ^ r) • Y) (z 0) :=
    (addGt_9 hZImpl (fun _ => hY) (yGt (hZImpl.1 ()) hY hi) (fun i y => (𝔭.finInf ^ r) i * y ()) ⟨1, small⟩).1
  rcases r.eq_zero_or_pos with rfl | hr
  · rw [W.famFamEq hZImpl, W.famFamEq hZ', Nat.cast_zero, MetricCone.zero_smul', MetricCone.zero_smul', dist_self]
    positivity
  have l : ∀ α i, Loc (![Z, Y] α i) := fun α => by
    fin_cases α
    exacts [hZImpl.1 (), hY]
  obtain ⟨T, hT, hind⟩ := indepFunGt l (hl.1 r le_rfl).2
  have hTi := zeroGtCongr (R := R) (hT.1 ()) l hind
  obtain ⟨hT', ncardAux_7⟩ := addGt_9 hT l hTi (fun _ x => x 1) ⟨1, by
    simp only [one_mul]
    exact hb⟩
  have c₁ : R.LocMeasureCond_2 ![Z, T + Y] ![z 0, z r] := optionFinCases hZImpl hT' (ncardAux_7.comp (hT'.1 ()) l fun _ _ x => x 0)
  have c₂ : R.LocMeasureCond_2 ![Z + (𝔭.finInf ^ r) • Y, T] ![z 0, z r] := optionFinCases hZ' hT (hTi.comp (hT.1 ()) l fun _ i x => x 0 + (𝔭.finInf ^ r) i * x 1)
  have d₁ := W.distLeMul_54 hWeightedHomogComponent hc hr hl c₁
  have d₂ := W.distLeMul_54 hWeightedHomogComponent hc hr hl c₂
  rw [smul_add, ← add_assoc, add_right_comm] at d₁
  linarith [dist_triangle_right (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.finInf ^ r) • Y)))
    (W.ν 𝔭 (W.ζ r (Z + (𝔭.finInf ^ r) • Y + (𝔭.finInf ^ r) • T)))]
end LimitGeometry
end APF.Ultralimits
end

section -- P.M61727
open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.ProbabilityTheoryMeasurableIdTheory
open UFTopUnif
variable {R : UFTopUnif} {τ : Type} [Fintype τ]
/-- 用反证法证明 R.BelowA (u • Y) N'。 -/ theorem belowAux_2 {Y : smVarieties} {N N' : ℕ → ℝ} (h : R.BelowA Y N) {u : unifOnA}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), |(u i : ℝ)| * N i ≤ N' i) : R.BelowA (u • Y) N' := by
  refine FilterRealCond.mono' h (Eventually.of_forall fun _ => measureReal_nonneg) (hu.mono fun i hi => ?_)
  refine measureReal_mono fun ω hω => ?_
  by_contra hle
  have hY : |(Y i ω : ℝ)| ≤ N i := not_lt.1 hle
  have hlt : N' i < |((u i * Y i ω : ℤ) : ℝ)| := hω
  rw [Int.cast_mul, abs_mul] at hlt
  exact absurd ((mul_le_mul_of_nonneg_left hY (abs_nonneg _)).trans hi) (not_le.2 hlt)
/-- 改写后证明R.FilterRealCond的等式。 -/ theorem expGt_4 {Z : smVarieties} {V : τ → smVarieties} (l : ∀ i, Loc (Z i)) (l' : ∀ β i, Loc (V β i)) (h : R.ProdRealCond Z V)
    (β : τ) : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, V β i ω)) ((prodMes.map (Z i)).prod (prodMes.map (V β i))) := by
  refine FilterRealCond.mono h (fun _ => valNonneg27 _ _) fun i => ?_
  have := ciSupLeApplyLe (prodMes.map fun ω => (Z i ω, fun α => V α i ω)) ((prodMes.map (Z i)).prod (prodMes.map fun ω α => V α i ω))
    (Prod.map id fun x => x β)
  rwa [Measure.map_map Measurable.of_discrete ((msA (l i)).prodMk (msGt2 (l' · i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id, Measure.map_map Measurable.of_discrete (msGt2 (l' · i))] at this
/-- 化简后得到 R.MesUnif (Z + u • V β) z 等条件。 -/ theorem addGtOneMul {Z : smVarieties} {z} {V : τ → smVarieties} (h : R.MesUnif Z z) (l : ∀ β i, Loc (V β i))
    (hi : R.ProdRealCond Z V) (u : unifOnA) (β : τ) (hb : R.BelowA (u • V β) fun i => Real.exp (z i) / R.J i) :
    R.MesUnif (Z + u • V β) z ∧ R.ProdRealCond (Z + u • V β) V := addGt_9 h l hi (fun i x => u i * x β) ⟨1, by simp only [one_mul]; exact hb⟩
/-- 证明 R.MesUnif Z' z。 -/ theorem measureRealNonneg_2 {Z Z' : smVarieties} {z} (h : R.MesUnif Z z) (l : ∀ i, Loc (Z' i)) (e : R.RealCond_2 Z Z') :
    R.MesUnif Z' z := LocMeasureCond_2.monoValueNonneg_2 h (fun _ => l) (monoValueNonneg_3 h.1 (fun _ => l) fun _ => e)
/-- 证明 R.RealCond_2 (V + Z) (V + Z')。 -/ theorem realCond_2 (V : smVarieties) {Z Z' : smVarieties} (e : R.RealCond_2 Z Z') : R.RealCond_2 (V + Z) (V + Z') :=
  FilterRealCond.mono e (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω hc => hω (congrArg (V i ω + ·) hc)
/-- 逐点验证 R.LocMeasureCond_2 ![Y, X] ![y, x]。 -/
theorem finCasesAux {X Y : smVarieties} {x y} (h : R.LocMeasureCond_2 ![X, Y] ![x, y]) : R.LocMeasureCond_2 ![Y, X] ![y, x] := by
  have := h.comp ⟨![1, 0], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl
/-- 证明 R.LocMeasureCond_2 ![Z, V β] ![z, v]。 -/ theorem measureRealNonneg {Z : smVarieties} {z} {V : τ → smVarieties} (h : R.MesUnif Z z) (l : ∀ β i, Loc (V β i))
    (hi : R.ProdRealCond Z V) (β : τ) {v} (hvAux : R.MesUnif (V β) v) : R.LocMeasureCond_2 ![Z, V β] ![z, v] :=
  IdxDiscrete.optionFinCases_2 h hvAux (hi.comp (h.1 ()) l fun _ _ x => x β)
/-- 给出 |((u ^ r) i : ℝ)| * Real.exp (z r i) 的上界。 -/ theorem finInfLeExp {u : unifOnA} (hu : ∀ i, 0 ≤ u i) {z : ℕ → ℕ → ℝ} {r : ℕ}
    (h : ∀ α < r, ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (z (α + 1) i) ≤ Real.exp (z α i)) :
    ∀ᶠ i in (R.U : Filter ℕ), |((u ^ r) i : ℝ)| * Real.exp (z r i) ≤ Real.exp (z 0 i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    filter_upwards [ih fun α hα => h α (by omega), h r r.lt_succ_self, tendstoFilter.eventually_ge_atTop 1]
      with i h₁ h₂ hJA
    have h0 : (0 : ℝ) ≤ u i := by exact_mod_cast hu i
    have h₃ : u i * Real.exp (z (r + 1) i) ≤ Real.exp (z r i) := by
      refine le_trans ?_ h₂
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) hJA
    rw [Pi.pow_apply, Int.cast_pow, abs_of_nonneg (by positivity)] at h₁ ⊢
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans h₁
/-- 化简后得到 𝔭.finInf i 非负。 -/ theorem finInfNonneg (𝔭 : valSr) (i : ℕ) : 0 ≤ 𝔭.finInf i := by
  cases 𝔭 <;> simp [valSr.finInf]
/-- 以 Real.log (2 * R.J i ^ 2 * R.P₀ i) 定义此量。 -/ noncomputable abbrev zModGtSub (R : UFTopUnif) (i : ℕ) : ℝ := Real.log (2 * R.J i ^ 2 * R.P₀ i)
/-- 逐步推得 (1 : ℝ) ≤ R.P₀ i。 -/ theorem oneLePowLeCeilLe {i : ℕ} (hJA : 1 ≤ R.J i) : (1 : ℝ) ≤ R.P₀ i := (one_le_pow₀ hJA).trans (Nat.le_ceil _)
/-- 用多项式估计证明 1 ≤ 2 * R.J i ^ 2 * R.P₀ i。 -/ theorem oneLePow_5 {i : ℕ} (hJA : 1 ≤ R.J i) : 1 ≤ 2 * R.J i ^ 2 * R.P₀ i :=
  one_le_mul_of_one_le_of_one_le (by nlinarith) (oneLePowLeCeilLe hJA)
/-- 求出 Real.exp (zModGtSub R i) 的等价表达式。 -/ theorem expEqPow_3 {i : ℕ} (hJA : 1 ≤ R.J i) : Real.exp (zModGtSub R i) = 2 * R.J i ^ 2 * R.P₀ i :=
  Real.exp_log (zero_lt_one.trans_le (oneLePow_5 hJA))
/-- 利用单调性证明极限的等式。 -/ theorem tendstoGtFilter_2 : Tendsto (fun i => zModGtSub R i / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have diffExp : Tendsto (fun i => 14 * (Real.log (R.J i) / R.J i)) (R.U : Filter ℕ) (𝓝 0) := by
    simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendstoFilter (R := R))).const_mul 14
  refine squeeze_zero' ?_ ?_ diffExp
  · filter_upwards [tendstoFilter.eventually_ge_atTop 1] with i hJA
    exact div_nonneg (Real.log_nonneg (oneLePow_5 hJA)) (zero_le_one.trans hJA)
  · filter_upwards [tendstoFilter.eventually_ge_atTop 2] with i hJA
    have hJ1 : 1 ≤ R.J i := one_le_two.trans hJA
    have hP : (R.P₀ i : ℝ) ≤ 2 * R.J i ^ 10 := by
      have := Nat.ceil_lt_add_one (zero_le_one.trans (one_le_pow₀ (n := 10) hJ1))
      have h1 := one_le_pow₀ (n := 10) hJ1
      rw [P₀]
      linarith
    have hle : 2 * R.J i ^ 2 * R.P₀ i ≤ R.J i ^ 14 :=
      calc 2 * R.J i ^ 2 * R.P₀ i ≤ R.J i * R.J i ^ 2 * (R.J i * R.J i ^ 10) := by
            gcongr
            exact hP.trans (by gcongr)
        _ = R.J i ^ 14 := by ring
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (zero_le_one.trans hJ1)
    refine (Real.log_le_log (zero_lt_one.trans_le (oneLePow_5 hJ1)) hle).trans_eq ?_
    rw [Real.log_pow]
    norm_num
/-- 逐步推得和的等式。 -/ theorem addGt_19 {z : ℕ → ℝ} (h : R.FilterLogCond z) (k : ℕ) : R.FilterLogCond fun i => z i + k * zModGtSub R i := by
  refine (tEq_2 ?_ h.valueNonneg_55.2 ?_).1
  · filter_upwards [h.1, tendstoFilter.eventually_ge_atTop 1] with i hi hJA
    exact hi.trans (le_add_of_nonneg_right (mul_nonneg k.cast_nonneg (Real.log_nonneg (oneLePow_5 hJA))))
  · simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using h.tendstoGtTop5.add (tendstoGtFilter_2.const_mul (k : ℝ))
variable {P : ℕ → ℕ}
/-- 利用单调性证明 (valSr.fin P).SrLam R。 -/ theorem finAux_4 (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) : (valSr.fin P).SrLam R := by
  refine ⟨?_, ⟨11, ?_⟩, fun u hu => by cases hu⟩
  · filter_upwards [hP, tendstoFilter.eventually_ge_atTop 1] with i hi hJA using (R.prLePow hi hJA).1.two_le
  · filter_upwards [hP, tendstoFilter.eventually_ge_atTop 2] with i hi hJA
    have hexpAux : R.J i ≤ Real.exp (R.J i) := by linarith [Real.add_one_le_exp (R.J i)]
    calc |((coeffEqSupp (valSr.fin P).u i : ℤ) : ℝ)| = P i := by simp [valSr.u]
      _ ≤ 2 * R.J i ^ 10 := (R.prLePow hi (one_le_two.trans     hJA)).2.2.1
      _ ≤ Real.exp (R.J i) * Real.exp (R.J i) ^ 10 := by        gcongr; exact hJA.trans hexpAux
      _ = Real.exp (11 * R.J i) := by rw [← pow_succ',          ← Real.exp_nat_mul]; norm_num
/-- 利用单调性证明 1 ≤ P i ^ r 等条件。 -/ theorem oneLeExp (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) {z : ℕ → ℝ} (hz : R.FilterLogCond z) (r : ℕ) :
    ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ P i ^ r ∧ R.J i * (P i ^ r : ℕ) ≤ Real.exp (z i) := by
  filter_upwards [hP, hz.1, tendstoFilter.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp tendstoFilter).eventually_ge_atTop ((11 * r + 1 : ℕ) : ℝ)] with i hi hz hJA diffExp
  obtain ⟨hprime, -, hupAux, -⟩ := R.prLePow hi (one_le_two.trans hJA)
  have hpos : 0 < R.J i := two_pos.trans_le hJA
  refine ⟨Nat.one_le_pow _ _ hprime.pos, ?_⟩
  calc R.J i * (P i ^ r : ℕ) = R.J i * (P i : ℝ) ^ r := by rw [Nat.cast_pow]
    _ ≤ R.J i * (R.J i * R.J i ^ 10) ^ r := by gcongr; exact hupAux.trans (by gcongr)
    _ = R.J i ^ (11 * r + 1) := by ring
    _ = Real.exp ((11 * r + 1 : ℕ) * Real.log (R.J i)) := by rw [Real.exp_nat_mul, Real.exp_log hpos]
    _ ≤ Real.exp (Real.log (R.J i) ^ 2) := by
      rw [sq]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right diffExp (Real.log_nonneg (one_le_two.trans hJA)))
    _ ≤ Real.exp (z i) := Real.exp_le_exp.2 hz
/-- 以 fun i ω => (X₂ i ω - X i ω) / Q i 定义此量。 -/ def adjIdeal (Q : ℕ → ℕ) (X X₂ : smVarieties) : smVarieties := fun i ω => (X₂ i ω - X i ω) / Q i
/-- 证明 Loc (adjIdeal Q X X₂ i)。 -/ theorem locAux_20 (Q : ℕ → ℕ) {X X₂ : smVarieties} (l : ∀ i, Loc (X i)) (l₂ : ∀ i, Loc (X₂ i)) (i : ℕ) :
    Loc (adjIdeal Q X X₂ i) := ((l i).evalEqZero (l₂ i)).comp fun c => (c.2 - c.1) / (Q i : ℤ)
/-- 改写后证明关于和的断言。 -/ theorem realCond {Q : ℕ → ℕ} {X X₂ : smVarieties} (h : R.RealZMODCond Q X X₂) : R.RealCond_2 X₂ (X + coeffEqSupp Q • adjIdeal Q X X₂) := by
  refine FilterRealCond.mono h (fun _ => measureReal_nonneg) fun i => measureReal_mono fun ω hω hc => hω ?_
  change X₂ i ω = X i ω + Q i * ((X₂ i ω - X i ω) / Q i)
  rw [Int.mul_ediv_cancel' hc.dvd, add_sub_cancel]
/-- 用反证法证明 R.BelowA (adjIdeal Q X X₂) N。 -/ theorem belowAux_6 (Q : ℕ → ℕ) {X X₂ : smVarieties} {z} (h : R.MesUnif X z) (h₂ : R.MesUnif X₂ z) {N : ℕ → ℝ}
    (hN : ∀ᶠ i in (R.U : Filter ℕ), 2 * Real.exp (z i) ≤ N i) : R.BelowA (adjIdeal Q X X₂) N := by
  refine FilterRealCond.mono' (FilterRealCond.add h.finEqRk h₂.finEqRk) (Eventually.of_forall fun _ => measureReal_nonneg)
    (hN.mono fun i hi => ?_)
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hc
  have hq : |(adjIdeal Q X X₂ i ω : ℝ)| ≤ |(X₂ i ω : ℝ) - X i ω| := by
    exact_mod_cast Int.abs_ediv_le_abs (X₂ i ω - X i ω) (Q i)
  have hlt : N i < |(adjIdeal Q X X₂ i ω : ℝ)| := hω
  linarith [abs_sub (X₂ i ω : ℝ) (X i ω), hc.1, hc.2]
end APF.Ultralimits.ProbabilityTheoryMeasurableIdTheory
end

section -- P.M79394
open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.ProbabilityTheoryMeasurableIdTheory
open UFTopUnif LimitGeometry
variable {R : UFTopUnif} (W : LimitGeometry R) {σ : Type} [Fintype σ]
/-- 以 if p.1 = α then top n t p.2 else 0 定义此量。 -/ def only [DecidableEq σ] (n : ℕ) (t : ℝ≥0) (α : σ) (p : σ × Fin n) : ℝ≥0 := if p.1 = α then top n t p.2 else 0
/-- 证明 W.K Z (only R.n t α) = W.ζ t (Z α)。 -/ theorem topEq [DecidableEq σ] {Z : σ → smVarieties} (h : FamA R Z) (t : ℝ≥0) (α : σ) :
    W.K Z (only R.n t α) = W.ζ t (Z α) := W.iteEqRightIteEqLeftGt h α (top R.n t)
/-- 证明 W.ζ t (Z α) ∈ Set.range (W.K Z)。 -/
theorem rangeMembership_6 {Z : σ → smVarieties} (h : FamA R Z) (t : ℝ≥0) (α : σ) : W.ζ t (Z α) ∈ Set.range (W.K Z) := by
  classical
  exact ⟨_, topEq W h t α⟩
/-- 分情况证明 matA (W.ζ s (Z α)) (W.ζ t (Z γ)) = 0。 -/ theorem matrixEqZero_50 {Z : σ → smVarieties} (h : FamA R Z) {α γ : σ} (hNeA : α ≠ γ) (s t : ℝ≥0) :
    matA (W.ζ s (Z α)) (W.ζ t (Z γ)) = 0 := by
  classical
  rw [← topEq W h, ← topEq W h, W.matrixEqMin h]
  refine Finset.sum_eq_zero fun δ _ => ?_
  by_cases hδ : δ = α
  · simp [only, hδ, hNeA]
  · simp [only, hδ]
/-- 求出 W.K ![X, Y] (fun p => top R.n t p.2) 的等价表达式。 -/ theorem topEq_23 {X Y : smVarieties} (h : FamA R ![X, Y]) (t : ℝ≥0) :
    W.K ![X, Y] (fun p => top R.n t p.2) = (APF.Ultralimits.MetricCone.box (W.ζ t X) (W.ζ t Y)) := W.finCasesConvLhsGt h _
/-- 逐点验证左端表达式等于 ![V + β • X, V]。 -/ theorem updateEqAdd (X V : smVarieties) (β : unifOnA) :
    Function.update ![X, V] 0 (β • ![X, V] 0 + (1 : unifOnA) • ![X, V] 1) = ![V + β • X, V] := by
  funext a
  fin_cases a
  · simp [add_comm]
  · simp
/-- 改写后证明 FamA R ![V + β • X, V]。 -/ theorem famAux_17 {X V : smVarieties} (h : FamA R ![X, V]) {β : unifOnA} (hβ : R.FilterExp2 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) {z} (hs : R.MesUnif (V + β • X) z) : FamA R ![V + β • X, V] := by
  rw [← updateEqAdd]
  exact h.mvPDvdEval zero_ne_one hβ h0 ⟨z, by simpa [add_comm] using hs⟩
/-- 改写后证明和的等式。 -/ theorem addEq_574 {X V : smVarieties} (h : FamA R ![X, V]) {β : unifOnA} (hβ : R.FilterExp2 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) {z} (hs : R.MesUnif (V + β • X) z) (t : ℝ≥0) :
    ((APF.Ultralimits.MetricCone.box (W.ζ t (V + β • X)) (W.ζ t V)) : W.X) = (APF.Ultralimits.MetricCone.box (W.ζ t X) (W.ζ t V)) := by
  rw [← topEq_23 W h, ← topEq_23 W (famAux_17 h hβ h0 hs), ← updateEqAdd]
  exact W.updateEq_2 _ 0 1 β 1 _ zero_ne_one h.1 h.2 hβ (cGt 1) h0 ⟨z, by simpa [add_comm] using hs⟩
    fun _ => le_rfl
/-- 求出 W.contEqFderiv 𝔭 (t • z) x 的等价表达式。 -/
theorem mulEq_847 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) (t : ℝ≥0) (z x : W.X) : W.contEqFderiv 𝔭 (t • z) x = t * W.contEqFderiv 𝔭 z x := by
  rw [contEqFderiv, contEqFderiv, W.natAbsEqMul _ _ _ _ hWeightedHomogComponent, MetricCone.matrixEq_90, mul_sub]
/-- 利用单调性证明距离的比较关系。 -/ theorem distLePow_3 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) {x' x'' ω : W.X} (h : matA x' ω ≤ matA x'' ω) {δ : ℝ}
    (hδ : dist (W.ν 𝔭 x') (W.ν 𝔭 x'') ≤ δ) :
    dist (W.ν 𝔭 (APF.Ultralimits.MetricCone.box x' ω)) (W.ν 𝔭 (APF.Ultralimits.MetricCone.box x'' ω)) ^ 2 ≤ 8 * δ * idealEqLog ω + 4 * δ ^ 2 + 8 * W.contEqFderiv 𝔭 ω x' := by
  refine (W.distBound_112 hWeightedHomogComponent x' x'' ω h).trans ?_
  gcongr
/-- 将 realAux_15、xAux_7 等组织成一组数据。 -/
structure ValSubringLocLocXData (R : UFTopUnif) (𝔭 : valSr) (r : ℕ) (z : ℕ → ℕ → ℝ) (X L Y : smVarieties) (realAux_2 lowOnePt : ℕ → ℝ) (β : unifOnA) : Prop where
  realAux_15 : R.MesUnif X realAux_2
  xAux_7 : R.MesUnif L lowOnePt
  locA4 : ∀ i, Loc (Y i)
  exp : R.FilterExp2 β
  ne : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0
  form : R.RealCond_2 L (β • X + (𝔭.finInf ^ r) • Y)
  below : R.BelowA Y fun i => Real.exp (z r i) / R.J i
  facBd : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |β i| * Real.exp (realAux_2 i) ≤ Real.exp (z 0 i)
variable {𝔭 : valSr} {𝔖 : Set (ℕ → ℝ)} {r : ℕ} {z : ℕ → ℕ → ℝ} {X L Y V : smVarieties} {realAux_2 lowOnePt : ℕ → ℝ} {β : unifOnA}
/-- 证明 Loc (![X, L, Y] α i)。 -/
theorem ValSubringLocLocXData.detLog (d : ValSubringLocLocXData R 𝔭 r z X L Y realAux_2 lowOnePt β) (α i) : Loc (![X, L, Y] α i) := by
  fin_cases α
  exacts [d.realAux_15.1 () i, d.xAux_7.1 () i, d.locA4 i]
/-- 用线性估计证明 R.MesUnif (V + β • X) (z 0) 等条件。 -/
theorem ValSubringLocLocXData.detLogBelow (d : ValSubringLocLocXData R 𝔭 r z X L Y realAux_2 lowOnePt β) (hV : R.MesUnif V (z 0))
    (hi : R.ProdRealCond V ![X, L, Y]) : R.MesUnif (V + β • X) (z 0) ∧ R.ProdRealCond (V + β • X) ![X, L, Y] := by
  refine addGtOneMul hV d.detLog hi β 0 (belowAux_2 d.realAux_15.finEqRk ?_)
  filter_upwards [d.facBd, IdxDiscrete.valuePos_18] with i hi hJA
  rw [le_div_iff₀ hJA]
  push_cast at hi
  linarith
/-- 改写后证明关于乘方的断言。 -/ theorem ValSubringLocLocXData.realCondFinInf (d : ValSubringLocLocXData R 𝔭 r z X L Y realAux_2 lowOnePt β) (V : smVarieties) :
    R.RealCond_2 (V + L) (V + β • X + (𝔭.finInf ^ r) • Y) := by
  rw [add_assoc]
  exact realCond_2 V d.form
/-- 改写后证明关于乘方的断言。 -/
theorem ValSubringLocLocXData.sizeBound_5 (d : ValSubringLocLocXData R 𝔭 r z X L Y realAux_2 lowOnePt β) (hl : W.DepLamCond 𝔭 𝔖 r z) (hV : R.MesUnif V (z 0))
    (hi : R.ProdRealCond V ![X, L, Y]) : R.MesUnif (V + β • X + (𝔭.finInf ^ r) • Y) (z 0) := by
  obtain ⟨hW, hi'⟩ := d.detLogBelow hV hi
  refine (addGtOneMul hW d.detLog hi' _ 2 (belowAux_2 d.below ?_)).1
  filter_upwards [finInfLeExp (finInfNonneg 𝔭) fun α hα => (hl.2 α hα).2, IdxDiscrete.valuePos_18] with i hi hJA
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hi hJA.le
/-- 逐步推得距离的比较关系。 -/
theorem ValSubringLocLocXData.polyE2 (d : ValSubringLocLocXData R 𝔭 r z X L Y realAux_2 lowOnePt β) (hWeightedHomogComponent : 𝔭.SrLam R) (hc : W.RangeValSubringCond 𝔭 𝔖)
    (hl : W.DepLamCond 𝔭 𝔖 r z) (hV : R.MesUnif V (z 0)) (hi : R.ProdRealCond V ![X, L, Y]) :
    dist (W.ν 𝔭 (APF.Ultralimits.MetricCone.box (W.ζ r X) (W.ζ r V))) (W.ν 𝔭 (APF.Ultralimits.MetricCone.box (W.ζ r L) (W.ζ r V))) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.z2A + 8 * r * W.contEqFderiv 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
  obtain ⟨hW, hi'⟩ := d.detLogBelow hV hi
  have hsum := d.sizeBound_5 W hl hV hi
  have hLocEqAdd : ∀ i, Loc ((V + L) i) := fun i => ((hV.1 () i).evalEqZero (d.xAux_7.1 () i)).comp fun c => c.1 + c.2
  have hVMemL : R.MesUnif (V + (1 : unifOnA) • L) (z 0) := by
    rw [one_smul]
    exact measureRealNonneg_2 hsum hLocEqAdd (d.realCondFinInf V).symm
  have h1 : ∀ᶠ i in (R.U : Filter ℕ), (1 : unifOnA) i ≠ 0 := Eventually.of_forall fun _ => one_ne_zero
  have xMembership_2 : FamA R ![X, V] := .famAux_2 (finCasesAux (measureRealNonneg hV d.detLog hi 0 d.realAux_15))
  have fL : FamA R ![L, V] := .famAux_2 (finCasesAux (measureRealNonneg hV d.detLog hi 1 d.xAux_7))
  have h5 := W.distLeMul_29 hWeightedHomogComponent hc hl hW d.locA4 (expGt_4 (hW.1 ()) d.detLog hi' 2) d.below
  have e : W.ζ r (V + β • X + (𝔭.finInf ^ r) • Y) = W.ζ r (V + (1 : unifOnA) • L) := by
    rw [one_smul]
    exact W.impLocEq _ _ _ (fun _ => ⟨_, hsum⟩) (fun _ => hLocEqAdd) fun _ => (d.realCondFinInf V).symm
  rw [e] at h5
  have p₁ : matA (W.ζ r (V + β • X)) (W.ζ r V) = 0 := matrixEqZero_50 W (famAux_17 xMembership_2 d.exp d.ne hW) zero_ne_one r r
  have p₂ : matA (W.ζ r (V + (1 : unifOnA) • L)) (W.ζ r V) = 0 := matrixEqZero_50 W (famAux_17 fL (cGt 1) h1 hVMemL) zero_ne_one r r
  have h4 := distLePow_3 W hWeightedHomogComponent (p₁.trans p₂.symm).le h5
  rw [addEq_574 W xMembership_2 d.exp d.ne hW, addEq_574 W fL (β := 1) (cGt 1) h1 hVMemL, W.mulEq_122 hV] at h4
  refine h4.trans_eq ?_
  have hz : √W.z2A ^ 2 = W.z2A := Real.sq_sqrt (mul_nonneg R.n.cast_nonneg W.hValuePos_7.le)
  rw [W.famFamEq hV r, mulEq_847 W hWeightedHomogComponent, NNReal.coe_natCast]
  linear_combination (32 * R.n * r + 64 * R.n ^ 2) * hz
/-- 改写后证明和的等式。 -/
theorem addEq_218 (hWeightedHomogComponent : 𝔭.SrLam R) {V' : smVarieties} {v} (h : R.LocMeasureCond_2 ![V, X] ![v, realAux_2]) (h' : R.LocMeasureCond_2 ![V', X] ![v, realAux_2])
    (hs : R.MesUnif (V + β • X) v) (t : ℝ≥0) : W.contEqFderiv 𝔭 (W.ζ 1 V') (W.ζ t (V' + β • X)) = W.contEqFderiv 𝔭 (W.ζ 1 V) (W.ζ t (V + β • X)) := by
  obtain ⟨g, hg⟩ := W.fderivE h.1 h'.1 (h.monoNonneg h')
  have e₁ : g • W.ζ 1 V = W.ζ 1 V' := hg (fun (_ : Unit) _ x => x 0) (fun _ => ⟨v, h.addGtLog 0⟩) _
  have e₂ : g • W.ζ t (V + β • X) = W.ζ t (V' + β • X) := hg (fun (_ : Unit) i x => x 0 + β i * x 1) (fun _ => ⟨v, hs⟩) _
  rw [← e₁, ← e₂, W.subgroupEquivMatrixEqEq hWeightedHomogComponent]
/-- 以 e 为上界。 -/ theorem distLeE_5 (hWeightedHomogComponent : 𝔭.SrLam R) (hc : W.RangeValSubringCond 𝔭 𝔖) (hX : R.MesUnif X realAux_2) (hL : R.MesUnif L lowOnePt)
    (hX' : realAux_2 ∈ 𝔖) (hL' : lowOnePt ∈ 𝔖) (hY : ∀ i, Loc (Y i)) {v} (hvAux : R.FilterLogCond v) (hv' : v ∈ 𝔖) (t : ℝ≥0) {e : ℝ}
    (h : ∀ V, R.MesUnif V v → R.ProdRealCond V ![X, L, Y] →
      dist (W.ν 𝔭 (APF.Ultralimits.MetricCone.box (W.ζ t X) (W.ζ t V))) (W.ν 𝔭 (APF.Ultralimits.MetricCone.box (W.ζ t L) (W.ζ t V))) ≤ e) :
    dist (W.ν 𝔭 (W.ζ t X)) (W.ν 𝔭 (W.ζ t L)) ≤ e := by
  have l : ∀ α i, Loc (![X, L, Y] α i) := fun α i => by
    fin_cases α
    exacts [hX.1 () i, hL.1 () i, hY i]
  refine W.distLeE_2 hWeightedHomogComponent _ _ e (t * √W.z2A) fun m => ?_
  obtain ⟨V, hV, hi, elimAux_171⟩ := elimGt_3 l (w := fun _ : Fin m => v) fun _ => hvAux
  have mvPBd4 : R.LocMeasureCond_2 (Sum.elim (fun _ : Unit => X) V) _ := elimAux_171 (fun _ _ x => x 0) _ hX
  have algMapA : R.LocMeasureCond_2 (Sum.elim (fun _ : Unit => L) V) _ := elimAux_171 (fun _ _ x => x 1) _ hL
  have xMembership_2 := FamA.famAux_2 mvPBd4
  have fL := FamA.famAux_2 algMapA
  refine ⟨Unit ⊕ Fin m, inferInstance, _, _, only R.n t (.inl ()), only R.n t (.inl ()),
    fun l => only R.n t (.inr l), fun l => only R.n t (.inr l), xMembership_2, fL,
    hc _ _ mvPBd4 (by rintro (_ | _) <;> assumption), hc _ _ algMapA (by rintro (_ | _) <;> assumption),
    topEq W xMembership_2 t _, topEq W fL t _, fun k => ?_, fun k => ?_, fun k k' hk => ?_, fun k => ?_⟩
  · rw [topEq W xMembership_2, topEq W fL]
    rfl
  · rw [topEq W xMembership_2]
    exact (W.mulEq_122 (hV.addGtLog k) t).le
  · simp only [topEq W xMembership_2]
    exact matrixEqZero_50 W xMembership_2 (Sum.inr_injective.ne hk) t t
  · rw [W.addEq_24 xMembership_2, W.addEq_24 fL, topEq W xMembership_2, topEq W xMembership_2, topEq W fL, topEq W fL]
    exact h (V k) (hV.addGtLog k) (zeroGtCongr (hV.1 k) l fun i =>
      (hi i).comp (measurable_pi_apply k) measurable_id)
end APF.Ultralimits.ProbabilityTheoryMeasurableIdTheory
end

section -- P.M64699
open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.OfDiscreteIco
open UFTopUnif IdxDiscrete
variable {R : UFTopUnif} {σ κ τ : Type} [Fintype σ] [Fintype κ] [Fintype τ]
/-- 证明对数的等式。 -/ theorem tendstoGtLog_8 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendstoFilter
/-- 证明 1 ≤ Real.log (R.J i)。 -/ theorem oneLeLog_13 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Real.log (R.J i) :=
  (Real.tendsto_log_atTop.comp tendstoFilter).eventually_ge_atTop 1
/-- 用多项式估计证明 R.J i ≤ Real.exp (z i)。 -/ theorem expBound_138 {z : ℕ → ℝ} (hz : R.FilterLogCond z) : ∀ᶠ i in (R.U : Filter ℕ), R.J i ≤ Real.exp (z i) := by
  filter_upwards [hz.1, oneLeLog_13, valuePos_18] with i h₁ h₂ hJA
  rw [← Real.log_le_iff_le_exp hJA]
  rw [logA17] at h₁
  nlinarith
/-- 利用单调性证明对数的等式。 -/ theorem expGt_4 {x y : ℕ → ℝ} {a c : ℕ → ℕ} (hx : R.FilterLogCond x) (h : ∀ᶠ i in (R.U : Filter ℕ),
    1 ≤ c i ∧ R.J i * c i ≤ Real.exp (y i) ∧ R.J i * (a i * Real.exp (y i)) ≤ c i * Real.exp (x i)) :
    R.FilterRealCond fun i => 2 * (a i * Real.exp (y i) / c i + 1) / Real.exp (x i) + 2 * c i / Real.exp (y i) + 2 * c i / Real.exp (x i + Real.log (c i)) := by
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
/-- 求出 (Measure.pi μ).map (fun v => (v α, v γ)) 的等价表达式。 -/
theorem measureEqProd_2 (μ : σ → Measure ℤ) [∀ α, IsProbabilityMeasure (μ α)] {α γ : σ} (hNeA : α ≠ γ) :
    (Measure.pi μ).map (fun v => (v α, v γ)) = (μ α).prod (μ γ) := by
  have h := (iIndepFun_pi (μ := μ) (X := fun _ x => x) fun _ => aemeasurable_id).indepFun hNeA
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply α).aemeasurable
    (measurable_pi_apply γ).aemeasurable).1 h, (measurePreserving_eval μ α).map_eq, (measurePreserving_eval μ γ).map_eq]
/-- 逐步推得对数的等式。 -/ theorem addGtLog_4 {Z : σ → smVarieties} {z : σ → ℕ → ℝ} (h : R.LocMeasureCond_2 Z z) {α γ : σ} (hNeA : α ≠ γ) {a c : ℕ → ℕ}
    (hac : ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (a i) (c i))
    (hc : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ c i ∧ R.J i * c i ≤ Real.exp (z γ i) ∧ R.J i * (a i * Real.exp (z γ i)) ≤ c i * Real.exp (z α i))
    (hs : R.FilterLogCond fun i => z α i + Real.log (c i)) : R.MesUnif (coeffEqSupp c • Z α + coeffEqSupp a • Z γ) fun i => z α i + Real.log (c i) := by
  refine monoValueNonneg_4 (fun i => ((h.1 α i).evalEqZero (h.1 γ i)).comp fun v => c i * v.1 + a i * v.2) hs ?_
  refine ((h.measureGt_2 fun i v => (c i : ℤ) * v α + a i * v γ).add (expGt_4 (h.2.1 α) hc)).mono'
    (Eventually.of_forall fun _ => valNonneg27 _ _) ?_
  filter_upwards [hac, hc] with i hac hc
  refine (addBd17 _ _ _).trans (add_le_add le_rfl ?_)
  have := measureLeExp_7 (z α i) (z γ i) hc.1 hac
  rwa [← measureEqProd_2 (fun α => mes4 (z α i)) hNeA, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    at this
/-- 改写后证明R.FilterRealCond的等式。 -/ theorem measureGt_3 {z : ℕ → ℝ} {t : ℝ} (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) {Q : ℕ → ℕ}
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
/-- 逐点验证和的等式。 -/ theorem subfieldGtElim_2 {X Y : κ → smVarieties} {W : τ → smVarieties} {x y : ℕ → ℝ} {w : τ → ℕ → ℝ} {u : ℕ → ℕ}
    (h : R.LocMeasureCond_2 (Sum.elim X (Sum.elim Y W)) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w)))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧ R.J i * u i ≤ Real.exp (y i) ∧ R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i)) {t t' : ℝ}
    (ht : Tendsto (fun i => (x i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t))
    (ht' : Tendsto (fun i => (y i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t')) :
    R.subfieldAux_2 (Sum.elim (fun k => coeffEqSupp u • X k + Y k) (Sum.elim X W))
      (Sum.elim (fun _ => t) (Sum.elim (fun _ => t') fun β => R.logLeRk2 (w β))) := by
  intro Q h1 hE hQ
  have h1Impl : ∀ s i, (1 : ℤ) ≤ Q s i := fun s i => by exact_mod_cast h1 s i
  let φ : ℕ → κ → ℤ × ℤ → ℤ × ℤ := fun i k v => ((u i * v.1 + v.2) % Q (.inl k) i, v.1 % Q (.inr (.inl k)) i)
  let ψ : ℕ → τ → ℤ → ℤ := fun i β v => v % Q (.inr (.inr β)) i
  have pair27 : ∀ k, R.FilterRealCond fun i => fderivEqAdd (((mes4 (x i)).prod (mes4 (y i))).map (φ i k))
      ((mesAux6 (Q (.inl k) i)).prod (mesAux6 (Q (.inr (.inl k)) i))) := fun k => by
    have hx : R.FilterLogCond x := h.2.1 (.inl k)
    refine ((expGt_4 (a := fun _ => 1) hx hu).add ((measureGt_3 ht (h1 (.inl k)) (hE _) (hQ _)).add
      (measureGt_3 ht' (h1 (.inr (.inl k))) (hE _) (hQ _)))).mono' (Eventually.of_forall fun _ => valNonneg27 _ _) ?_
    filter_upwards [hu] with i hu using measureLeExp_5 _ _ hu.1 (h1Impl _ _) (h1Impl _ _)
  have hW : ∀ β, R.FilterRealCond fun i => fderivEqAdd ((mes4 (w β i)).map (ψ i β)) (mesAux6 (Q (.inr (.inr β)) i)) := fun β =>
    have hw : R.FilterLogCond (w β) := h.2.1 (.inr (.inr β))
    measureGt_3 hw.tendstoGtTop5 (h1 _) (hE _) (hQ (.inr (.inr β)))
  have hmapAux := h.measureGt_2 fun i v =>
    liE (fun k => φ i k (v (.inl k), v (.inr (.inl k))), fun β => ψ i β (v (.inr (.inr β))))
  refine (hmapAux.add ((FilterRealCond.mprA pair27).add (FilterRealCond.mprA hW))).mono (fun _ => valNonneg27 _ _) fun i => ?_
  have := fun s => isProbMeasMeas (h1Impl s i)
  have hglue := measureLeInl (fun s => mes4 (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w) s i))
    (fun s => mesAux6 (Q s i)) (φ i) (ψ i)
  simp only [Sum.elim_inl, Sum.elim_inr] at hglue
  refine (addBd17 _ _ _).trans (add_le_add (le_of_eq ?_) hglue)
  refine congrArg (fun F => fderivEqAdd (prodMes.map F) _) (funext fun ω => funext fun s => ?_)
  rcases s with k | k | β <;> rfl
end APF.Ultralimits.OfDiscreteIco
end

section -- P.M94317
open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.ILeSqLe
open UFTopUnif IdxDiscrete
variable {R : UFTopUnif} {σ : Type} [Fintype σ] [DecidableEq σ]
/-- 给出 indepFunAux_2 的逐点定义。 -/ def indepFunAux_2 (Q : ℕ → ℕ) (T X : smVarieties) : smVarieties := fun i ω => Q i * (T i ω / Q i) + X i ω % Q i
/-- 证明 Loc (indepFunAux_2 Q T X i)。 -/ theorem locAux_45 (Q : ℕ → ℕ) {T X : smVarieties} (locAux_64 : ∀ i, Loc (T i)) (natural3 : ∀ i, Loc (X i)) (i : ℕ) :
    Loc (indepFunAux_2 Q T X i) := ((locAux_64 i).evalEqZero (natural3 i)).comp fun c => (Q i : ℤ) * (c.1 / Q i) + c.2 % Q i
/-- 化简后得到关于X的断言。 -/ theorem zMOD (Q : ℕ → ℕ) (T X : smVarieties) (i ω) : X i ω ≡ indepFunAux_2 Q T X i ω [ZMOD Q i] := by
  simp [indepFunAux_2, Int.ModEq]
/-- 逐步推得关于R.RealZMODCond的断言。 -/
theorem realZMODCond_8 {Q : ℕ → ℕ} {X X₂ : smVarieties} (h : R.RealZMODCond Q X₂ X) (T : smVarieties) : R.RealZMODCond Q X₂ (indepFunAux_2 Q T X) :=
  FilterRealCond.mono h (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω hc => hω (hc.trans (zMOD Q T X i ω))
/-- 证明关于R.RealCond_2的断言。 -/ theorem realCond_3 {Q : ℕ → ℕ} {X X₂ : smVarieties} (h : R.RealZMODCond Q X₂ X) (T : smVarieties) :
    R.RealCond_2 (indepFunAux_2 Q T X₂) (indepFunAux_2 Q T X) := FilterRealCond.mono h (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω hc => hω (congrArg (Q i * (T i ω / Q i) + ·) hc)
/-- 化简后得到 R.RealZMODCond Q X X。 -/ theorem realZMODCond_4 (Q : ℕ → ℕ) (X : smVarieties) : R.RealZMODCond Q X X := by
  simpa [RealZMODCond] using zeroGt
/-- 证明 R.RealZMODCond Q X₂ X。 -/ theorem realZMODCond {Q : ℕ → ℕ} {X X₂ : smVarieties} (h : R.RealZMODCond Q X X₂) : R.RealZMODCond Q X₂ X :=
  FilterRealCond.mono h (fun _ => measureReal_nonneg) fun _ => measureReal_mono fun _ hω hc => hω hc.symm
/-- 用反证法证明 R.RealZMODCond Q X Z。 -/
theorem realZMODCondV {Q : ℕ → ℕ} {X Y Z : smVarieties} (h : R.RealZMODCond Q X Y) (h' : R.RealZMODCond Q Y Z) : R.RealZMODCond Q X Z := by
  refine (FilterRealCond.add h h').mono (fun _ => measureReal_nonneg) fun i => ?_
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
  exact hω (hc.1.trans hc.2)
/-- 逐点验证 IndepFun f g' prodMes。 -/ theorem indepFunAux_3 {ι γ : Type} [Fintype ι] [MeasurableSpace γ] {f : MSS → ℤ} {g : MSS → ι → ℤ} {g' : MSS → γ}
    (h : IndepFun f g prodMes) (F : (ι → ℤ) → γ) (e : ∀ ω, g' ω = F (g ω)) : IndepFun f g' prodMes := by
  rw [show g' = F ∘ g from funext e]
  exact h.comp measurable_id Measurable.of_discrete
/-- 证明 R.MesUnif (indepFunAux_2 Q T X) x 等条件。 -/
theorem locExpGt {τ : Type} [Fintype τ] {X T : smVarieties} {x} {V : τ → smVarieties} (hX : R.MesUnif X x) (hT : R.MesUnif T x)
    (l : ∀ β i, Loc (V β i)) (indep41 : R.ProdRealCond X V) (hi : ∀ i, IndepFun (T i) (fun ω => (X i ω, fun β => V β i ω)) prodMes)
    {Q : ℕ → ℕ} (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i)) :
    R.MesUnif (indepFunAux_2 Q T X) x ∧ R.ProdRealCond (indepFunAux_2 Q T X) V := by
  have locAux_64 : ∀ i, Loc (T i) := hT.1 ()
  have natural3 : ∀ i, Loc (X i) := hX.1 ()
  have hj : MesProd R X x V := fEqLocIff hX indep41
  have hn := expGt_6 (hQ.mono fun _ h => h.2)
  exact measureFEqFEq (Z₁ := fun i ω => T i ω / Q i) (Z₀ := fun i ω => X i ω % Q i) (V := V)
    (fun i => (locAux_64 i).comp (· / (Q i : ℤ))) (fun i => (natural3 i).comp (· % (Q i : ℤ))) l (hX.2.1 ()) Q hQ
    (FilterRealCond.mono' ((hT.measureGt.add hn).add (FilterRealCond.add hj hn)) (Eventually.of_forall fun _ => valNonneg27 _ _)
      (hQ.mono fun i hQ => prodLeMeasure (locAux_64 i) (natural3 i) (ResGeo.Loc.prodSubms fun β => l β i) (x i) hQ.1 (hi i)))
/-- 分情况证明关于R.LocMeasureCond_2的断言。 -/ theorem updateAux_9 {A : σ → smVarieties} {z} (h : R.LocMeasureCond_2 A z) (α : σ) {X : smVarieties} (hX : R.MesUnif X (z α))
    (hi : R.ProdRealCond X fun β : {β // β ≠ α} => A β) : R.LocMeasureCond_2 (Function.update A α X) z := by
  have h₂ := ((h.comp (Function.Embedding.subtype (· ≠ α))).option hX hi).comp
    (Equiv.optionSubtypeNe α).symm.toEmbedding
  convert h₂ using 1 <;> funext β <;> by_cases hβ : β = α <;> simp [hβ]
/-- 证明关于R.LocMeasureCond_2的断言。 -/ theorem updateAux_10 {A : σ → smVarieties} {z} (h : R.LocMeasureCond_2 A z) (α : σ) {T : smVarieties} (hT : R.MesUnif T (z α))
    (hi : ∀ i, IndepFun (T i) (fun ω β => A β i ω) prodMes) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) : R.LocMeasureCond_2 (Function.update A α (indepFunAux_2 Q T (A α))) z := by
  have h₃ := locExpGt (V := fun β : {β // β ≠ α} => A β) (h.addGtLog α) hT (fun β => h.1 β)
    (h.measureGtMono α Subtype.val fun β => β.2)
    (fun i => indepFunAux_3 (hi i) (fun v => (v α, fun β : {β // β ≠ α} => v β)) fun _ => rfl) hQ
  exact updateAux_9 h α h₃.1 h₃.2
/-- 分情况证明关于R.LocMeasureCond_2的断言。 -/
theorem updateAux_11 {A : σ → smVarieties} {z} {α : σ} {X X' : smVarieties} (h : R.LocMeasureCond_2 (Function.update A α X) z)
    (l : ∀ i, Loc (X' i)) (e : R.RealCond_2 X X') : R.LocMeasureCond_2 (Function.update A α X') z := by
  have l' : ∀ β i, Loc (Function.update A α X' β i) := fun β => by
    by_cases hβ : β = α
    · rwa [hβ, Function.update_self]
    · simpa only [Function.update_of_ne hβ] using h.1 β
  refine h.monoValueNonneg_2 l' (monoValueNonneg_3 h.1 l' fun β => ?_)
  by_cases hβ : β = α
  · rwa [hβ, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hβ, Function.update_of_ne hβ]
    exact RealCond_2.reflA _
omit [Fintype σ] in
/-- 求出 s.piecewise (Function.update C α X) A 的等价表达式。 -/ theorem piecewiseEq {s : Finset σ} {α : σ} (hα : α ∉ s) (C A : σ → smVarieties) (X : smVarieties) :
    s.piecewise (Function.update C α X) A = s.piecewise C A :=
  s.piecewise_congr (fun _ hβ => Function.update_of_ne (ne_of_mem_of_not_mem hβ hα) _ _) fun _ _ => rfl
/-- 分情况证明s的包含关系。 -/ theorem insertPiecewise {A C : σ → smVarieties} {z} {t : Finset σ} {α : σ}
    (h : ∀ s ⊆ t, R.LocMeasureCond_2 (s.piecewise C A) z) {T : smVarieties} (hT : R.MesUnif T (z α))
    (hi : ∀ i, IndepFun (T i) (fun ω β => Sum.elim C A β i ω) prodMes) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) {X : smVarieties} (natural3 : ∀ i, Loc (X i))
    (hX : R.RealZMODCond Q (A α) X) : ∀ s ⊆ insert α t, R.LocMeasureCond_2 (s.piecewise (Function.update C α (indepFunAux_2 Q T X)) A) z := by
  intro s hs
  have hs' : s.erase α ⊆ t := Finset.subset_insert_iff.1 hs
  by_cases hAddEq_19 : α ∈ s
  · have out : α ∉ s.erase α := s.notMem_erase α
    have ind : ∀ i, IndepFun (T i) (fun ω β => (s.erase α).piecewise C A β i ω) prodMes := fun i => by
      refine indepFunAux_3 (hi i) (fun v => (s.erase α).piecewise (v ∘ .inl) (v ∘ .inr)) fun ω => funext fun β => ?_
      by_cases hβ : β ∈ s.erase α
      · simp only [Finset.piecewise_eq_of_mem _ _ _ hβ, Function.comp_apply, Sum.elim_inl]
      · simp only [Finset.piecewise_eq_of_notMem _ _ _ hβ, Function.comp_apply, Sum.elim_inr]
    have one := updateAux_10 (h _ hs') α hT ind hQ
    rw [Finset.piecewise_eq_of_notMem _ _ _ out] at one
    rw [← Finset.insert_erase hAddEq_19, Finset.piecewise_insert, Function.update_self, piecewiseEq out]
    exact updateAux_11 one (locAux_45 Q (hT.1 ()) natural3) (realCond_3 hX T)
  · rw [piecewiseEq hAddEq_19]
    exact h s (Finset.erase_eq_of_notMem hAddEq_19 ▸ hs')
/-- 用归纳法证明 smVarieties, (∀ α i, Loc (C α i)) 等条件。 -/
theorem locSubsetPiecewise {Z Z₂ : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (h₂ : R.LocMeasureCond_2 Z₂ z) (Q : σ → ℕ → ℕ)
    (hQ : ∀ α, ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q α i ∧ R.J i * Q α i ≤ Real.exp (z α i))
    (hc : ∀ α, R.RealZMODCond (Q α) (Z α) (Z₂ α)) (t : Finset σ) : ∃ C : σ → smVarieties, (∀ α i, Loc (C α i)) ∧ (∀ α, R.RealZMODCond (Q α) (Z α) (C α)) ∧
      (∀ s ⊆ t, R.LocMeasureCond_2 (s.piecewise C Z) z) ∧ ∀ s ⊆ t, R.LocMeasureCond_2 (s.piecewise C Z₂) z := by
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨Z, h.1, fun α => realZMODCond_4 _ _, fun s hs => ?_, fun s hs => ?_⟩ <;>
      rwa [Finset.subset_empty.1 hs, Finset.piecewise_empty]
  | insert α t hα ih =>
    obtain ⟨C, hLinearMapEqInfLeLeft, mvPolyBound, hZImpl, hZNotMemLattice⟩ := ih
    have l : ∀ β i, Loc (Sum.elim C (Sum.elim Z Z₂) β i) := by
      rintro (β | β | β)
      exacts [hLinearMapEqInfLeLeft β, h.1 β, h₂.1 β]
    obtain ⟨T, hT, hi⟩ := indepFunGt l (h.2.1 α)
    have ind : ∀ (e : σ → σ ⊕ σ) (i : ℕ), IndepFun (T i) (fun ω β => Sum.elim C (Sum.elim Z Z₂ ∘ e) β i ω) prodMes :=
      fun e i => indepFunAux_3 (hi i) (fun v β => v (β.map id e)) fun ω => funext fun β => by cases β <;> rfl
    refine ⟨Function.update C α (indepFunAux_2 (Q α) T (Z α)), fun β => ?_, fun β => ?_, insertPiecewise hZImpl hT (ind .inl) (hQ α) (h.1 α) (realZMODCond_4 _ _),
      insertPiecewise hZNotMemLattice hT (ind .inr) (hQ α) (h.1 α) (realZMODCond (hc α))⟩ <;> by_cases hβ : β = α
    · rw [hβ, Function.update_self]
      exact locAux_45 _ (hT.1 ()) (h.1 α)
    · rw [Function.update_of_ne hβ]
      exact hLinearMapEqInfLeLeft β
    · rw [hβ, Function.update_self]
      exact realZMODCond_8 (realZMODCond_4 _ _) T
    · rw [Function.update_of_ne hβ]
      exact mvPolyBound β
end APF.Ultralimits.ILeSqLe
end
