import Conjectures.Goldbach.AlreadFieldsGeneral.RankDimensionComparison
import Conjectures.Goldbach.AlreadFieldsGeneral.RingOfIntegersGenerators11
import Conjectures.Goldbach.AlreadFieldsGeneral.UnipotentAveraging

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

/- P.M07581 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
namespace LocalGeometry
open UFTopUnif MeasureRealNonnegMeasureRealMono L2
variable {R : UFTopUnif} (W : LocalGeometry R)
/-- 改写后证明所需的Γ存在。 -/
private theorem exetaleChart {σ : Type} [Fintype σ] {Z : σ → smVarieties} (h : GradedFam R Z) {m : ℕ} (a : σ × Fin R.n → ℝ≥0)
    (b : Fin m → σ × Fin R.n → ℝ≥0) :
    ∃ (Γ : Option (Fin m) → Option (Fin m) → ℝ) (c : CombAddEqMatrixCombData W.X _ Γ), Set.range c.comb ⊆ Set.range (W.K Z) ∧
      c.comb (Pi.single none 1) = W.K Z a ∧ ∀ l, c.comb (Pi.single (some l) 1) = W.K Z (b l) := by
  classical
  obtain ⟨c, hc⟩ := W.combEq_2 Z h.1 h.2
  obtain ⟨c', h₁, h₂⟩ := c.combEq fun o : Option (Fin m) => o.elim a b
  rw [← hc]
  exact ⟨_, c', Set.range_subset_iff.2 fun t => ⟨_, (h₁ t).symm⟩, h₂ none, fun l => h₂ (some l)⟩
/-- 由定义得距离的上界。 -/
theorem distLeE_2 {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) (x x' : W.X) (e N : ℝ)
    (h : ∀ m : ℕ, ∃ (σ : Type) (_ : Fintype σ) (Z Z' : σ → smVarieties) (a a' : σ × Fin R.n → ℝ≥0)
      (b b' : Fin m → σ × Fin R.n → ℝ≥0), GradedFam R Z ∧ GradedFam R Z' ∧ W.ScalarColumnImageDepCond 𝔭 (Set.range (W.K Z)) ∧
      W.ScalarColumnImageDepCond 𝔭 (Set.range (W.K Z')) ∧ W.K Z a = x ∧ W.K Z' a' = x' ∧ (∀ l, W.K Z (b l) = W.K Z' (b' l)) ∧
      (∀ l, radius (W.K Z (b l)) ≤ N) ∧ Pairwise (fun l l' => cPair (W.K Z (b l)) (W.K Z (b l')) = 0) ∧
      ∀ l, dist (W.ν 𝔭 (W.K Z (a + b l))) (W.ν 𝔭 (W.K Z' (a' + b' l))) ≤ e) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e := by
  refine W.distLeE_3 hWeightedHomogeneousComponent x x' e N fun m => ?_
  obtain ⟨σ, _, Z, Z', a, a', b, b', hZImpl, hZ', hc, hc', rfl, rfl, hb, hN, ho, he⟩ := h m
  obtain ⟨Γ, c, s, ha, hy⟩ := W.exetaleChart hZImpl a b
  obtain ⟨Γ', c', s', ha', hy'⟩ := W.exetaleChart hZ' a' b'
  refine ⟨fun l => W.K Z (b l), _, _, hc, hc', hN, ho,
    ⟨Γ, Γ', c, c', s, s', ha, ha', fun l => ⟨hy l, (hy' l).trans (hb l).symm⟩⟩, fun l => ?_⟩
  have := he l
  rwa [W.addEq_24 hZImpl, W.addEq_24 hZ', ← hb] at this
/-- 取ofDiscreteAux为wt n (![r, 0] p.1) p.2。 -/
private def ofDiscreteAux (n r : ℕ) (p : Fin 2 × Fin n) : ℝ≥0 := wt n (![r, 0] p.1) p.2
/-- 逐点验证距离的上界。 -/
private theorem distLeMul_34 {X Y : smVarieties} {x y} (h : R.LocMeasureCond_2 ![X, Y] ![x, y]) (r : ℕ) :
    dist (W.K ![X, Y] (ofDiscreteAux R.n r)) (W.ζ r X) ≤ R.n * √W.z2A := by
  have hF := GradedFam.famAux_2 h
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
/-- 按条件分段定义zModGtSub。 -/
private def auxiliaryIndex {m : ℕ} (r : ℕ) (l : Fin m) (k : ℕ) : Fin 2 ⊕ Fin m × Fin r :=
  if k = 0 then .inl 0 else if h : k < r then .inr (l, ⟨k, h⟩) else .inl 1
/-- 按条件分段定义elimAux_66。 -/
private def elimAux_66 (n r : ℕ) {m : ℕ} (l : Fin m) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim 0 fun q => if q.1 = l then wt n (r - q.2) p.2 else 0
/-- 逐点定义elimAux_56。 -/
private def elimAux_56 (n r m : ℕ) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim (fun α => ofDiscreteAux n r (α, p.2)) 0
/-- 逐点定义sqrtBd。 -/
private def sqrtBd (z : ℕ → ℕ → ℝ) (r m : ℕ) : Fin 2 ⊕ Fin m × Fin r → ℕ → ℝ :=
  Sum.elim ![z 0, z r] fun q => z q.2
/-- 由fin_cases推出属于给定集合。 -/
private theorem sqrtBoundMembership {𝔭 : valSr} {𝔖 r z} (hl : W.DepLamCond 𝔭 𝔖 r z) (m : ℕ) : ∀ δ, sqrtBd z r m δ ∈ 𝔖 := by
  rintro (α | q)
  · fin_cases α
    exacts [(hl.1 0 r.zero_le).1, (hl.1 r le_rfl).1]
  · exact (hl.1 _ q.2.2.le).1
/-- 逐点验证stepCan。 -/
private theorem sqrtBoundElim {𝔭 : valSr} {𝔖 r z} (hr : 0 < r) (hl : W.DepLamCond 𝔭 𝔖 r z) {m : ℕ} (l : Fin m) :
    stepCan W 𝔭 (sqrtBd z r m) (elimAux_56 R.n r m + elimAux_66 R.n r l) (.inl 0) (.inl 1) (𝔭.finInf ^ r) := by
  have h := finInf_2 (a := elimAux_56 R.n r m + elimAux_66 R.n r l) hl (W.sqrtBoundMembership hl m) (auxiliaryIndex r l) ?_ ?_ ?_
    (r - 1) (by omega)
  · rw [Nat.sub_add_cancel hr] at h
    simpa only [auxiliaryIndex, ite_true, hr.ne', ite_false, lt_irrefl, dite_false] using h.1
  · intro k k' hk hk'
    unfold auxiliaryIndex
    split_ifs <;> first | omega | simp [hk.ne]
  · intro k hk
    unfold auxiliaryIndex
    split_ifs with h₀ h₁
    · rw [h₀]
      rfl
    · rfl
    · rw [show k = r by omega]
      rfl
  · intro k hk
    funext j
    unfold auxiliaryIndex
    split_ifs with h₀ h₁
    · simp [elimAux_56, elimAux_66, ofDiscreteAux, h₀]
    · simp [elimAux_56, elimAux_66]
    · simp [elimAux_56, elimAux_66, ofDiscreteAux, show k = r by omega]
/-- 改写后证明cPair恒等式。 -/
private theorem elimEqMin_2 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → smVarieties} (h : GradedFam R Z) (l l' : Fin m) :
    cPair (W.K Z (elimAux_66 R.n r l)) (W.K Z (elimAux_66 R.n r l')) = if l = l' then ∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (wt R.n (r - k) j : ℝ) * wt R.n (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.matrixEqMin h, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Finset.sum_eq_single l (fun l'' _ hNeA => by simp [elimAux_66, hNeA]) (by simp)]
  split_ifs with hl <;> simp [elimAux_66, hl]
/-- 由W.locLamGt推出W.K恒等式。 -/
private theorem elimEqInl_2 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → smVarieties} (h : GradedFam R Z) :
    W.K Z (elimAux_56 R.n r m) = W.K (Z ∘ .inl) (ofDiscreteAux R.n r) :=
  W.locLamGt Z Function.Embedding.inl _ h.1 h.2 (by rintro ⟨α | q, j⟩ hp <;> simp_all [elimAux_56])
/-- 逐点验证R.LocMeasureCond_2等条件同时成立。 -/
private theorem finInfEq {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) {𝔖} (hc : W.RangeValRingCond 𝔭 𝔖) {r z} (hr : 0 < r)
    (hl : W.DepLamCond 𝔭 𝔖 r z) {Z Y : smVarieties} (h : R.LocMeasureCond_2 ![Z, Y] ![z 0, z r]) :
    R.LocMeasureCond_2 ![Z + (𝔭.finInf ^ r) • Y, Y] ![z 0, z r] ∧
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
  refine dist_le_zero.1 (W.distLeE_2 hWeightedHomogeneousComponent _ _ 0 √(∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
    (wt R.n (r - k) j : ℝ) * wt R.n (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨V, hV⟩ := exMatDiagonal (m + 1)
  have hV' := (W.sqrtBoundElim hr hl 0 _ hV).1
  have hF := GradedFam.famAux_2 hV
  have hF' := GradedFam.famAux_2 hV'
  refine ⟨_, inferInstance, _, _, elimAux_56 R.n r (m + 1), elimAux_56 R.n r (m + 1), fun l => elimAux_66 R.n r l.succ,
    fun l => elimAux_66 R.n r l.succ, hF, hF', hc _ _ hV (W.sqrtBoundMembership hl _), hc _ _ hV' (W.sqrtBoundMembership hl _),
    W.elimEqInl_2 hF, by rw [W.elimEqInl_2 hF', dualNum2], fun l => W.embeddingSubtypeEq hF hF' _ ?_, fun l => ?_, fun l l' hNeA => ?_,
    fun l => ?_⟩
  · rintro (α | q) ⟨j, hj⟩
    · exact absurd rfl hj
    · simp [mvPDvdEval]
  · refine Real.le_sqrt_of_sq_le ?_
    rw [MetricCone.powEqRk, W.elimEqMin_2 hF, ite_eq_left rfl]
  · exact (W.elimEqMin_2 hF _ _).trans (ite_eq_right fun e => hNeA (Fin.succ_injective _ e))
  · rw [(W.sqrtBoundElim hr hl l.succ _ hV).2, dist_self]
/-- 由线性关系推出距离的上界。 -/
theorem distLeMul_54 {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) {𝔖} (hc : W.RangeValRingCond 𝔭 𝔖) {r z} (hr : 0 < r) (hl : W.DepLamCond 𝔭 𝔖 r z)
    {Z Y : smVarieties} (h : R.LocMeasureCond_2 ![Z, Y] ![z 0, z r]) :
    dist (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.finInf ^ r) • Y))) ≤ 2 * R.n * √W.z2A := by
  obtain ⟨h', e⟩ := W.finInfEq hWeightedHomogeneousComponent hc hr hl h
  have d := (W.hDistBound 𝔭 _ _ hWeightedHomogeneousComponent).trans (W.distLeMul_34 h r)
  have d' := (W.hDistBound 𝔭 _ _ hWeightedHomogeneousComponent).trans (W.distLeMul_34 h' r)
  rw [← e] at d'
  linarith [dist_triangle_left (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.finInf ^ r) • Y)))
    (W.ν 𝔭 (W.K ![Z, Y] (ofDiscreteAux R.n r)))]
/-- 由hi.mono推出R.ProdRealCond。 -/
private theorem yGt {Z Y : smVarieties} (hZImpl : ∀ i, Loc (Z i)) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i)))) :
    R.ProdRealCond Z fun _ : Unit => Y := by
  refine hi.mono (fun _ => valNonneg27 _ _) fun i => ?_
  have := ciSupLeApplyLe (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i)))
    (Prod.map id fun y (_ : Unit) => y)
  rwa [Measure.map_map Measurable.of_discrete ((msA (hZImpl i)).prodMk (msA (hY i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (msA (hY i))] at this
/-- 逐点验证R.LocMeasureCond_2。 -/
private theorem optionFinCases {X Y : smVarieties} {x y} (hX : R.MesUnif X x) (hY : R.MesUnif Y y)
    (h : R.ProdRealCond Y fun _ : Unit => X) : R.LocMeasureCond_2 ![X, Y] ![x, y] := by
  have := (LocMeasureCond_2.option hX hY h).comp ⟨![some (), none], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl
/-- 由线性关系推出距离的上界。 -/
theorem distLeMul_29 {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) {𝔖} (hc : W.RangeValRingCond 𝔭 𝔖) {r z} (hl : W.DepLamCond 𝔭 𝔖 r z) {Z Y : smVarieties}
    (hZImpl : R.MesUnif Z (z 0)) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i))))
    (hb : R.BelowA Y fun i => Real.exp (z r i) / R.J i) :
    dist (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.finInf ^ r) • Y))) ≤ 4 * R.n * √W.z2A := by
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
  have c₁ : R.LocMeasureCond_2 ![Z, T + Y] ![z 0, z r] :=
    optionFinCases hZImpl hT' (ncardAux_7.comp (hT'.1 ()) l fun _ _ x => x 0)
  have c₂ : R.LocMeasureCond_2 ![Z + (𝔭.finInf ^ r) • Y, T] ![z 0, z r] :=
    optionFinCases hZ' hT (hTi.comp (hT.1 ()) l fun _ i x => x 0 + (𝔭.finInf ^ r) i * x 1)
  have d₁ := W.distLeMul_54 hWeightedHomogeneousComponent hc hr hl c₁
  have d₂ := W.distLeMul_54 hWeightedHomogeneousComponent hc hr hl c₂
  rw [smul_add, ← add_assoc, add_right_comm] at d₁
  linarith [dist_triangle_right (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.finInf ^ r) • Y)))
    (W.ν 𝔭 (W.ζ r (Z + (𝔭.finInf ^ r) • Y + (𝔭.finInf ^ r) • T)))]
end LocalGeometry
end APF.Ultralimits
end

/- P.M61727 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.ProbabilityMeasurableId
open UFTopUnif
variable {R : UFTopUnif} {τ : Type} [Fintype τ]
/-- 用反证法证明R.BelowA。 -/
theorem belowAux_2 {Y : smVarieties} {N N' : ℕ → ℝ} (h : R.BelowA Y N) {u : unifOnA}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), |(u i : ℝ)| * N i ≤ N' i) : R.BelowA (u • Y) N' := by
  refine FilterRealCond.mono' h (Eventually.of_forall fun _ => measureReal_nonneg) (hu.mono fun i hi => ?_)
  refine measureReal_mono fun ω hω => ?_
  by_contra hle
  have hY : |(Y i ω : ℝ)| ≤ N i := not_lt.1 hle
  have hlt : N' i < |((u i * Y i ω : ℤ) : ℝ)| := hω
  rw [Int.cast_mul, abs_mul] at hlt
  exact absurd ((mul_le_mul_of_nonneg_left hY (abs_nonneg _)).trans hi) (not_le.2 hlt)
/-- 由mono推出R.FilterRealCond。 -/
theorem expGt_4 {Z : smVarieties} {V : τ → smVarieties} (l : ∀ i, Loc (Z i)) (l' : ∀ β i, Loc (V β i)) (h : R.ProdRealCond Z V)
    (β : τ) : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, V β i ω)) ((prodMes.map (Z i)).prod (prodMes.map (V β i))) := by
  refine FilterRealCond.mono h (fun _ => valNonneg27 _ _) fun i => ?_
  have := ciSupLeApplyLe (prodMes.map fun ω => (Z i ω, fun α => V α i ω)) ((prodMes.map (Z i)).prod (prodMes.map fun ω α => V α i ω))
    (Prod.map id fun x => x β)
  rwa [Measure.map_map Measurable.of_discrete ((msA (l i)).prodMk (msGt2 (l' · i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (msGt2 (l' · i))] at this
/-- 化简后证明R.MesUnif等条件同时成立。 -/
theorem addGtOneMul {Z : smVarieties} {z} {V : τ → smVarieties} (h : R.MesUnif Z z) (l : ∀ β i, Loc (V β i))
    (hi : R.ProdRealCond Z V) (u : unifOnA) (β : τ) (hb : R.BelowA (u • V β) fun i => Real.exp (z i) / R.J i) :
    R.MesUnif (Z + u • V β) z ∧ R.ProdRealCond (Z + u • V β) V :=
  addGt_9 h l hi (fun i x => u i * x β) ⟨1, by simp only [one_mul]; exact hb⟩
/-- 由h.1推出R.MesUnif。 -/
theorem measureRealNonneg_2 {Z Z' : smVarieties} {z} (h : R.MesUnif Z z) (l : ∀ i, Loc (Z' i)) (e : R.RealCond_2 Z Z') :
    R.MesUnif Z' z :=
  LocMeasureCond_2.monoValueNonneg_2 h (fun _ => l) (monoValueNonneg_3 h.1 (fun _ => l) fun _ => e)
/-- 由mono推出R.RealCond_2。 -/
theorem realCond_2 (V : smVarieties) {Z Z' : smVarieties} (e : R.RealCond_2 Z Z') : R.RealCond_2 (V + Z) (V + Z') :=
  FilterRealCond.mono e (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω hc => hω (congrArg (V i ω + ·) hc)
/-- 逐点验证R.LocMeasureCond_2。 -/
theorem finCasesAux {X Y : smVarieties} {x y} (h : R.LocMeasureCond_2 ![X, Y] ![x, y]) : R.LocMeasureCond_2 ![Y, X] ![y, x] := by
  have := h.comp ⟨![1, 0], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl
/-- 由hvAux推出R.LocMeasureCond_2。 -/
theorem measureRealNonneg {Z : smVarieties} {z} {V : τ → smVarieties} (h : R.MesUnif Z z) (l : ∀ β i, Loc (V β i))
    (hi : R.ProdRealCond Z V) (β : τ) {v} (hvAux : R.MesUnif (V β) v) : R.LocMeasureCond_2 ![Z, V β] ![z, v] :=
  IdxDiscrete.optionFinCases_2 h hvAux (hi.comp (h.1 ()) l fun _ _ x => x β)
/-- 用归纳法证明指数的上界。 -/
theorem finInfLeExp {u : unifOnA} (hu : ∀ i, 0 ≤ u i) {z : ℕ → ℕ → ℝ} {r : ℕ}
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
/-- 化简后证明finInf非负。 -/
theorem finInfNonneg (𝔭 : valSr) (i : ℕ) : 0 ≤ 𝔭.finInf i := by
  cases 𝔭 <;> simp [valSr.finInf]
/-- 取对数定义zModGtSub。 -/
noncomputable abbrev zModGtSub (R : UFTopUnif) (i : ℕ) : ℝ := Real.log (2 * R.J i ^ 2 * R.P₀ i)
/-- 由one_le_pow₀推出R.P₀的上界。 -/
theorem oneLePowLeCeilLe {i : ℕ} (hJA : 1 ≤ R.J i) : (1 : ℝ) ≤ R.P₀ i := (one_le_pow₀ hJA).trans (Nat.le_ceil _)
/-- 由多项式不等式推出幂至少为一。 -/
theorem oneLePow_5 {i : ℕ} (hJA : 1 ≤ R.J i) : 1 ≤ 2 * R.J i ^ 2 * R.P₀ i :=
  one_le_mul_of_one_le_of_one_le (by nlinarith) (oneLePowLeCeilLe hJA)
/-- 由Real.exp_log推出指数恒等式。 -/
theorem expEqPow_3 {i : ℕ} (hJA : 1 ≤ R.J i) : Real.exp (zModGtSub R i) = 2 * R.J i ^ 2 * R.P₀ i :=
  Real.exp_log (zero_lt_one.trans_le (oneLePow_5 hJA))
/-- 由线性关系推出Tendsto。 -/
theorem tendstoGtFilter_2 : Tendsto (fun i => zModGtSub R i / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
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
/-- 沿滤子验证R.FilterLogCond。 -/
theorem addGt_19 {z : ℕ → ℝ} (h : R.FilterLogCond z) (k : ℕ) : R.FilterLogCond fun i => z i + k * zModGtSub R i := by
  refine (tEq_2 ?_ h.valueNonneg_55.2 ?_).1
  · filter_upwards [h.1, tendstoFilter.eventually_ge_atTop 1] with i hi hJA
    exact hi.trans (le_add_of_nonneg_right (mul_nonneg k.cast_nonneg (Real.log_nonneg (oneLePow_5 hJA))))
  · simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using h.tendstoGtTop5.add (tendstoGtFilter_2.const_mul (k : ℝ))
variable {P : ℕ → ℕ}
/-- 由线性关系推出valSr.fin。 -/
theorem finAux_4 (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) : (valSr.fin P).SrLam R := by
  refine ⟨?_, ⟨11, ?_⟩, fun u hu => by cases hu⟩
  · filter_upwards [hP, tendstoFilter.eventually_ge_atTop 1] with i hi hJA using (R.prLePow hi hJA).1.two_le
  · filter_upwards [hP, tendstoFilter.eventually_ge_atTop 2] with i hi hJA
    have hexpAux : R.J i ≤ Real.exp (R.J i) := by linarith [Real.add_one_le_exp (R.J i)]
    calc |((coeffEqSupp (valSr.fin P).u i : ℤ) : ℝ)| = P i := by simp [valSr.u]
      _ ≤ 2 * R.J i ^ 10 := (R.prLePow hi (one_le_two.trans     hJA)).2.2.1
      _ ≤ Real.exp (R.J i) * Real.exp (R.J i) ^ 10 := by        gcongr; exact hJA.trans hexpAux
      _ = Real.exp (11 * R.J i) := by rw [← pow_succ',          ← Real.exp_nat_mul]; norm_num
/-- 借助单调性证明指数至少为一。 -/
theorem oneLeExp (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) {z : ℕ → ℝ} (hz : R.FilterLogCond z) (r : ℕ) :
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
/-- 逐点定义adjIdeal。 -/
def adjIdeal (Q : ℕ → ℕ) (X X₂ : smVarieties) : smVarieties := fun i ω => (X₂ i ω - X i ω) / Q i
/-- 由evalEqZero推出Loc。 -/
theorem locAux_20 (Q : ℕ → ℕ) {X X₂ : smVarieties} (l : ∀ i, Loc (X i)) (l₂ : ∀ i, Loc (X₂ i)) (i : ℕ) :
    Loc (adjIdeal Q X X₂ i) :=
  ((l i).evalEqZero (l₂ i)).comp fun c => (c.2 - c.1) / (Q i : ℤ)
/-- 改写后证明R.RealCond_2。 -/
theorem realCond {Q : ℕ → ℕ} {X X₂ : smVarieties} (h : R.RealZMODCond Q X X₂) : R.RealCond_2 X₂ (X + coeffEqSupp Q • adjIdeal Q X X₂) := by
  refine FilterRealCond.mono h (fun _ => measureReal_nonneg) fun i => measureReal_mono fun ω hω hc => hω ?_
  change X₂ i ω = X i ω + Q i * ((X₂ i ω - X i ω) / Q i)
  rw [Int.mul_ediv_cancel' hc.dvd, add_sub_cancel]
/-- 用反证法证明R.BelowA。 -/
theorem belowAux_6 (Q : ℕ → ℕ) {X X₂ : smVarieties} {z} (h : R.MesUnif X z) (h₂ : R.MesUnif X₂ z) {N : ℕ → ℝ}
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
end APF.Ultralimits.ProbabilityMeasurableId
end

/- P.M79394 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.ProbabilityMeasurableId
open UFTopUnif LocalGeometry
variable {R : UFTopUnif} (W : LocalGeometry R) {σ : Type} [Fintype σ]
/-- 按条件分段定义only。 -/
def only [DecidableEq σ] (n : ℕ) (t : ℝ≥0) (α : σ) (p : σ × Fin n) : ℝ≥0 := if p.1 = α then top n t p.2 else 0
/-- 由top推出W.K恒等式。 -/
theorem topEq [DecidableEq σ] {Z : σ → smVarieties} (h : GradedFam R Z) (t : ℝ≥0) (α : σ) :
    W.K Z (only R.n t α) = W.ζ t (Z α) := W.iteEqRightIteEqLeftGt h α (top R.n t)
/-- 由topEq推出属于Set.range。 -/
theorem rangeMembership_6 {Z : σ → smVarieties} (h : GradedFam R Z) (t : ℝ≥0) (α : σ) : W.ζ t (Z α) ∈ Set.range (W.K Z) := by
  classical
  exact ⟨_, topEq W h t α⟩
/-- 分情形证明cPair为零。 -/
theorem matrixEqZero_50 {Z : σ → smVarieties} (h : GradedFam R Z) {α γ : σ} (hNeA : α ≠ γ) (s t : ℝ≥0) :
    cPair (W.ζ s (Z α)) (W.ζ t (Z γ)) = 0 := by
  classical
  rw [← topEq W h, ← topEq W h, W.matrixEqMin h]
  refine Finset.sum_eq_zero fun δ _ => ?_
  by_cases hδ : δ = α
  · simp [only, hδ, hNeA]
  · simp [only, hδ]
/-- 验证W.K恒等式。 -/
theorem topEq_23 {X Y : smVarieties} (h : GradedFam R ![X, Y]) (t : ℝ≥0) :
    W.K ![X, Y] (fun p => top R.n t p.2) = (APF.Ultralimits.MetricCone.box (W.ζ t X) (W.ζ t Y)) := W.finCasesConvLhsGt h _
/-- 逐点验证和式恒等式。 -/
theorem updateEqAdd (X V : smVarieties) (β : unifOnA) :
    Function.update ![X, V] 0 (β • ![X, V] 0 + (1 : unifOnA) • ![X, V] 1) = ![V + β • X, V] := by
  funext a
  fin_cases a
  · simp [add_comm]
  · simp
/-- 改写后证明GradedFam。 -/
theorem famAux_17 {X V : smVarieties} (h : GradedFam R ![X, V]) {β : unifOnA} (hβ : R.FilterExp2 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) {z} (hs : R.MesUnif (V + β • X) z) : GradedFam R ![V + β • X, V] := by
  rw [← updateEqAdd]
  exact h.mvPDvdEval zero_ne_one hβ h0 ⟨z, by simpa [add_comm] using hs⟩
/-- 改写后证明和式恒等式。 -/
theorem addEq_574 {X V : smVarieties} (h : GradedFam R ![X, V]) {β : unifOnA} (hβ : R.FilterExp2 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) {z} (hs : R.MesUnif (V + β • X) z) (t : ℝ≥0) :
    ((APF.Ultralimits.MetricCone.box (W.ζ t (V + β • X)) (W.ζ t V)) : W.X) = (APF.Ultralimits.MetricCone.box (W.ζ t X) (W.ζ t V)) := by
  rw [← topEq_23 W h, ← topEq_23 W (famAux_17 h hβ h0 hs), ← updateEqAdd]
  exact W.updateEq_2 _ 0 1 β 1 _ zero_ne_one h.1 h.2 hβ (cGt 1) h0 ⟨z, by simpa [add_comm] using hs⟩
    fun _ => le_rfl
/-- 改写后证明W.contEqFderiv恒等式。 -/
theorem mulEq_847 {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) (t : ℝ≥0) (z x : W.X) : W.contEqFderiv 𝔭 (t • z) x = t * W.contEqFderiv 𝔭 z x := by
  rw [contEqFderiv, contEqFderiv, W.natAbsEqMul _ _ _ _ hWeightedHomogeneousComponent, MetricCone.matrixEq_90, mul_sub]
/-- 借助单调性证明距离的上界。 -/
theorem distLePow_3 {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) {x' x'' ω : W.X} (h : cPair x' ω ≤ cPair x'' ω) {δ : ℝ}
    (hδ : dist (W.ν 𝔭 x') (W.ν 𝔭 x'') ≤ δ) :
    dist (W.ν 𝔭 ((APF.Ultralimits.MetricCone.box (x') (ω)))) (W.ν 𝔭 ((APF.Ultralimits.MetricCone.box (x'') (ω)))) ^ 2 ≤ 8 * δ * radius ω + 4 * δ ^ 2 + 8 * W.contEqFderiv 𝔭 ω x' := by
  refine (W.distBound_112 hWeightedHomogeneousComponent x' x'' ω h).trans ?_
  gcongr
/-- 汇集realAux_15、xAux_7等数据。 -/
structure ValRingLocLocXData (R : UFTopUnif) (𝔭 : valSr) (r : ℕ) (z : ℕ → ℕ → ℝ) (X L Y : smVarieties) (realAux_2 lowOnePt : ℕ → ℝ) (β : unifOnA) : Prop where
  realAux_15 : R.MesUnif X realAux_2
  xAux_7 : R.MesUnif L lowOnePt
  locA4 : ∀ i, Loc (Y i)
  exp : R.FilterExp2 β
  ne : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0
  form : R.RealCond_2 L (β • X + (𝔭.finInf ^ r) • Y)
  below : R.BelowA Y fun i => Real.exp (z r i) / R.J i
  facBd : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |β i| * Real.exp (realAux_2 i) ≤ Real.exp (z 0 i)
variable {𝔭 : valSr} {𝔖 : Set (ℕ → ℝ)} {r : ℕ} {z : ℕ → ℕ → ℝ} {X L Y V : smVarieties} {realAux_2 lowOnePt : ℕ → ℝ} {β : unifOnA}
/-- 由fin_cases推出Loc。 -/
theorem ValRingLocLocXData.detLog (d : ValRingLocLocXData R 𝔭 r z X L Y realAux_2 lowOnePt β) (α i) : Loc (![X, L, Y] α i) := by
  fin_cases α
  exacts [d.realAux_15.1 () i, d.xAux_7.1 () i, d.locA4 i]
/-- 由线性关系推出R.MesUnif等条件同时成立。 -/
theorem ValRingLocLocXData.detLogBelow (d : ValRingLocLocXData R 𝔭 r z X L Y realAux_2 lowOnePt β) (hV : R.MesUnif V (z 0))
    (hi : R.ProdRealCond V ![X, L, Y]) : R.MesUnif (V + β • X) (z 0) ∧ R.ProdRealCond (V + β • X) ![X, L, Y] := by
  refine addGtOneMul hV d.detLog hi β 0 (belowAux_2 d.realAux_15.finEqRk ?_)
  filter_upwards [d.facBd, IdxDiscrete.valuePos_18] with i hi hJA
  rw [le_div_iff₀ hJA]
  push_cast at hi
  linarith
/-- 改写后证明R.RealCond_2。 -/
theorem ValRingLocLocXData.realCondFinInf (d : ValRingLocLocXData R 𝔭 r z X L Y realAux_2 lowOnePt β) (V : smVarieties) :
    R.RealCond_2 (V + L) (V + β • X + (𝔭.finInf ^ r) • Y) := by
  rw [add_assoc]
  exact realCond_2 V d.form
/-- 沿滤子验证R.MesUnif。 -/
theorem ValRingLocLocXData.sizeBound_5 (d : ValRingLocLocXData R 𝔭 r z X L Y realAux_2 lowOnePt β) (hl : W.DepLamCond 𝔭 𝔖 r z) (hV : R.MesUnif V (z 0))
    (hi : R.ProdRealCond V ![X, L, Y]) : R.MesUnif (V + β • X + (𝔭.finInf ^ r) • Y) (z 0) := by
  obtain ⟨hW, hi'⟩ := d.detLogBelow hV hi
  refine (addGtOneMul hW d.detLog hi' _ 2 (belowAux_2 d.below ?_)).1
  filter_upwards [finInfLeExp (finInfNonneg 𝔭) fun α hα => (hl.2 α hα).2, IdxDiscrete.valuePos_18] with i hi hJA
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hi hJA.le
/-- 改写后证明距离的上界。 -/
theorem ValRingLocLocXData.polyE2 (d : ValRingLocLocXData R 𝔭 r z X L Y realAux_2 lowOnePt β) (hWeightedHomogeneousComponent : 𝔭.SrLam R) (hc : W.RangeValRingCond 𝔭 𝔖)
    (hl : W.DepLamCond 𝔭 𝔖 r z) (hV : R.MesUnif V (z 0)) (hi : R.ProdRealCond V ![X, L, Y]) :
    dist (W.ν 𝔭 ((APF.Ultralimits.MetricCone.box (W.ζ r X) (W.ζ r V)))) (W.ν 𝔭 ((APF.Ultralimits.MetricCone.box (W.ζ r L) (W.ζ r V)))) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.z2A + 8 * r * W.contEqFderiv 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
  obtain ⟨hW, hi'⟩ := d.detLogBelow hV hi
  have hsum := d.sizeBound_5 W hl hV hi
  have hLocEqAdd : ∀ i, Loc ((V + L) i) := fun i => ((hV.1 () i).evalEqZero (d.xAux_7.1 () i)).comp fun c => c.1 + c.2
  have hVMemL : R.MesUnif (V + (1 : unifOnA) • L) (z 0) := by
    rw [one_smul]
    exact measureRealNonneg_2 hsum hLocEqAdd (d.realCondFinInf V).symm
  have h1 : ∀ᶠ i in (R.U : Filter ℕ), (1 : unifOnA) i ≠ 0 := Eventually.of_forall fun _ => one_ne_zero
  have xMembership_2 : GradedFam R ![X, V] := .famAux_2 (finCasesAux (measureRealNonneg hV d.detLog hi 0 d.realAux_15))
  have fL : GradedFam R ![L, V] := .famAux_2 (finCasesAux (measureRealNonneg hV d.detLog hi 1 d.xAux_7))
  have h5 := W.distLeMul_29 hWeightedHomogeneousComponent hc hl hW d.locA4 (expGt_4 (hW.1 ()) d.detLog hi' 2) d.below
  have e : W.ζ r (V + β • X + (𝔭.finInf ^ r) • Y) = W.ζ r (V + (1 : unifOnA) • L) := by
    rw [one_smul]
    exact W.impLocEq _ _ _ (fun _ => ⟨_, hsum⟩) (fun _ => hLocEqAdd) fun _ => (d.realCondFinInf V).symm
  rw [e] at h5
  have p₁ : cPair (W.ζ r (V + β • X)) (W.ζ r V) = 0 := matrixEqZero_50 W (famAux_17 xMembership_2 d.exp d.ne hW) zero_ne_one r r
  have p₂ : cPair (W.ζ r (V + (1 : unifOnA) • L)) (W.ζ r V) = 0 :=
    matrixEqZero_50 W (famAux_17 fL (cGt 1) h1 hVMemL) zero_ne_one r r
  have h4 := distLePow_3 W hWeightedHomogeneousComponent (p₁.trans p₂.symm).le h5
  rw [addEq_574 W xMembership_2 d.exp d.ne hW, addEq_574 W fL (β := 1) (cGt 1) h1 hVMemL, W.mulEq_122 hV] at h4
  refine h4.trans_eq ?_
  have hz : √W.z2A ^ 2 = W.z2A := Real.sq_sqrt (mul_nonneg R.n.cast_nonneg W.hValuePos_7.le)
  rw [W.famFamEq hV r, mulEq_847 W hWeightedHomogeneousComponent, NNReal.coe_natCast]
  linear_combination (32 * R.n * r + 64 * R.n ^ 2) * hz
/-- 改写后证明和式恒等式。 -/
theorem addEq_218 (hWeightedHomogeneousComponent : 𝔭.SrLam R) {V' : smVarieties} {v} (h : R.LocMeasureCond_2 ![V, X] ![v, realAux_2]) (h' : R.LocMeasureCond_2 ![V', X] ![v, realAux_2])
    (hs : R.MesUnif (V + β • X) v) (t : ℝ≥0) :
    W.contEqFderiv 𝔭 (W.ζ 1 V') (W.ζ t (V' + β • X)) = W.contEqFderiv 𝔭 (W.ζ 1 V) (W.ζ t (V + β • X)) := by
  obtain ⟨g, hg⟩ := W.fderivE h.1 h'.1 (h.monoNonneg h')
  have e₁ : g • W.ζ 1 V = W.ζ 1 V' := hg (fun (_ : Unit) _ x => x 0) (fun _ => ⟨v, h.addGtLog 0⟩) _
  have e₂ : g • W.ζ t (V + β • X) = W.ζ t (V' + β • X) :=
    hg (fun (_ : Unit) i x => x 0 + β i * x 1) (fun _ => ⟨v, hs⟩) _
  rw [← e₁, ← e₂, W.subgroupEquivMatrixEqEq hWeightedHomogeneousComponent]
/-- 改写后证明距离的上界。 -/
theorem distLeE_5 (hWeightedHomogeneousComponent : 𝔭.SrLam R) (hc : W.RangeValRingCond 𝔭 𝔖) (hX : R.MesUnif X realAux_2) (hL : R.MesUnif L lowOnePt)
    (hX' : realAux_2 ∈ 𝔖) (hL' : lowOnePt ∈ 𝔖) (hY : ∀ i, Loc (Y i)) {v} (hvAux : R.FilterLogCond v) (hv' : v ∈ 𝔖) (t : ℝ≥0) {e : ℝ}
    (h : ∀ V, R.MesUnif V v → R.ProdRealCond V ![X, L, Y] →
      dist (W.ν 𝔭 ((APF.Ultralimits.MetricCone.box (W.ζ t X) (W.ζ t V)))) (W.ν 𝔭 ((APF.Ultralimits.MetricCone.box (W.ζ t L) (W.ζ t V)))) ≤ e) :
    dist (W.ν 𝔭 (W.ζ t X)) (W.ν 𝔭 (W.ζ t L)) ≤ e := by
  have l : ∀ α i, Loc (![X, L, Y] α i) := fun α i => by
    fin_cases α
    exacts [hX.1 () i, hL.1 () i, hY i]
  refine W.distLeE_2 hWeightedHomogeneousComponent _ _ e (t * √W.z2A) fun m => ?_
  obtain ⟨V, hV, hi, elimAux_171⟩ := elimGt_3 l (w := fun _ : Fin m => v) fun _ => hvAux
  have mvPBd4 : R.LocMeasureCond_2 (Sum.elim (fun _ : Unit => X) V) _ := elimAux_171 (fun _ _ x => x 0) _ hX
  have algMapA : R.LocMeasureCond_2 (Sum.elim (fun _ : Unit => L) V) _ := elimAux_171 (fun _ _ x => x 1) _ hL
  have xMembership_2 := GradedFam.famAux_2 mvPBd4
  have fL := GradedFam.famAux_2 algMapA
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
end APF.Ultralimits.ProbabilityMeasurableId
end

/- P.M84580 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
open UFTopUnif ProbabilityMeasurableId
/-- 由sqrt_nonneg推出inlEqOne非负。 -/
private theorem valueNonneg_78 (n r : ℕ) : 0 ≤ inlEqOne n r := Real.sqrt_nonneg _
/-- 清分母后证明幂恒等式。 -/
private theorem powEq_253 (n : ℕ) {r : ℕ} (hr : 0 < r) : (inlEqOne n r * r) ^ 2 = 32 * n * r + 64 * n ^ 2 := by
  have : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [mul_pow, inlEqOne, Real.sq_sqrt (by positivity)]
  field_simp
/-- 由多项式不等式推出inlEqOne的上界。 -/
private theorem valueNonnegLeSqrtOfSqLeLe (n r : ℕ) : inlEqOne n r ≤ depthAux_6 n r := by
  have h0 := valueNonneg_78 n r
  have h : inlEqOne n r ≤ √(8 * inlEqOne n r + 4 * inlEqOne n r ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [depthAux_6]
  linarith
namespace LocalGeometry
variable {R : UFTopUnif} (W : LocalGeometry R)
/-- 由mul_nonneg推出W.z2A非负。 -/
private theorem valueNonneg_79 : 0 ≤ W.z2A := mul_nonneg R.n.cast_nonneg W.hValuePos_7.le
/-- 逐点验证距离的上界。 -/
theorem distLePow_36 {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) {𝔖} (hc : W.RangeValRingCond 𝔭 𝔖) {r z} (hl : W.DepLamCond 𝔭 𝔖 r z) {X L Y V : smVarieties}
    {realAux_2 lowOnePt} (hX : R.MesUnif X realAux_2) (hL : R.MesUnif L lowOnePt) (hX' : realAux_2 ∈ 𝔖) (hL' : lowOnePt ∈ 𝔖) (hY : ∀ i, Loc (Y i))
    {β : unifOnA} (hβ : R.FilterExp2 β) (filter54 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0)
    (hLe : R.RealCond_2 L (β • X + (𝔭.finInf ^ r) • Y)) (hb : R.BelowA Y fun i => Real.exp (z r i) / R.J i)
    (hbig : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |β i| * Real.exp (realAux_2 i) ≤ Real.exp (z 0 i))
    (hV : R.MesUnif V (z 0)) (hi : ∀ i, ProbabilityTheory.IndepFun (V i) (fun ω => (X i ω, L i ω, Y i ω)) prodMes) :
    dist (W.ν 𝔭 (W.ζ r X)) (W.ν 𝔭 (W.ζ r L)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.z2A + 8 * r * W.contEqFderiv 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
  have d : ValRingLocLocXData R 𝔭 r z X L Y realAux_2 lowOnePt β := ⟨hX, hL, hY, hβ, filter54, hLe, hb, hbig⟩
  have hi' : R.ProdRealCond V ![X, L, Y] := zeroGtCongr (hV.1 ()) d.detLog fun i => by
    convert (hi i).comp (ψ := fun c : ℤ × ℤ × ℤ => ![c.1, c.2.1, c.2.2]) measurable_id Measurable.of_discrete using 1
    · rfl
    · funext ω α
      fin_cases α <;> rfl
  have h0 : 0 ≤ (32 * R.n * r + 64 * R.n ^ 2) * W.z2A + 8 * r * W.contEqFderiv 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
    have := W.valueNonneg_79
    have := W.valueNonneg_101 hWeightedHomogeneousComponent (W.ζ 1 V) (W.ζ r (V + β • X))
    positivity
  refine (Real.le_sqrt dist_nonneg h0).1 (distLeE_5 W hWeightedHomogeneousComponent hc hX hL hX' hL' hY (hV.2.1 ()) (hl.1 0 r.zero_le).1 r
    fun V' hV' hi'' => Real.le_sqrt_of_sq_le ?_)
  rw [← addEq_218 W hWeightedHomogeneousComponent (X := X) (measureRealNonneg hV d.detLog hi' 0 hX) (measureRealNonneg hV' d.detLog hi'' 0 hX)
    (d.detLogBelow hV hi').1]
  exact d.polyE2 W hWeightedHomogeneousComponent hc hl hV' hi''
/-- 要求属于给定集合。 -/
def TowerConstsAux (R : UFTopUnif) (𝔖 : Set (ℕ → ℝ)) (z : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, (fun i => z i + k * Real.log (2 * R.J i ^ 2 * R.P₀ i)) ∈ 𝔖
/-- 化简后证明属于给定集合。 -/
private theorem TowerConstsAux.zModIff {𝔖} {z : ℕ → ℝ} (h : TowerConstsAux R 𝔖 z) : z ∈ 𝔖 := by simpa using h 0
/-- 由整数约束推出W.DepLamCond。 -/
private theorem finGtAdd {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) (hg : W.ValH 𝔖 P)
    {z} (hz : TowerConstsAux R 𝔖 z) (hs : R.FilterLogCond z) (r : ℕ) :
    W.DepLamCond (.fin P) 𝔖 r fun α i => z i + (r + 1 - α : ℕ) * zModGtSub R i := by
  refine ⟨fun α _ => ⟨hz _, addGt_19 hs _⟩, fun α hα => ?_⟩
  have up : ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (z i + (r + 1 - (α + 1) : ℕ) * zModGtSub R i) =
      Real.exp (z i + (r + 1 - α : ℕ) * zModGtSub R i) := by
    filter_upwards [tendstoFilter.eventually_ge_atTop 1] with i hJA
    rw [← expEqPow_3 hJA, ← Real.exp_add, show r + 1 - α = r + 1 - (α + 1) + 1 by omega]
    push_cast
    ring_nf
  refine ⟨hg.2.2 _ (hz _) _ (hz _) (up.mono fun i hi => hi.le), ?_⟩
  filter_upwards [up, hP, tendstoFilter.eventually_ge_atTop 1] with i hi hPi hJA
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hi.le
  have hle : (P i : ℝ) ≤ 2 * R.P₀ i := by exact_mod_cast (R.prLePow hPi hJA).2.2.2
  calc R.J i * ((valSr.fin P).finInf i : ℝ) = R.J i * P i := by simp [valSr.finInf]
    _ ≤ R.J i ^ 2 * (2 * R.P₀ i) := by
      gcongr
      exact le_self_pow₀ hJA two_ne_zero
    _ = 2 * R.J i ^ 2 * R.P₀ i := by ring
/-- 由整数约束推出指数的上界。 -/
private theorem expBound_49 (z : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i * Real.exp (z i) ≤ Real.exp (z i + k * zModGtSub R i) := by
  filter_upwards [tendstoFilter.eventually_ge_atTop 1] with i hJA
  rw [Real.exp_add, Real.exp_nat_mul, expEqPow_3 hJA, mul_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_self_pow₀ (oneLePow_5 hJA) (by omega))) (Real.exp_pos _).le
  calc 2 * R.J i = 2 * R.J i * 1 := (mul_one _).symm
    _ ≤ 2 * R.J i ^ 2 * R.P₀ i := by
      gcongr
      exacts [le_self_pow₀ hJA two_ne_zero, oneLePowLeCeilLe hJA]
/-- 逐点验证距离的上界。 -/
theorem distLeMul_64 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) (hg : W.ValH 𝔖 P) {z}
    (hz : TowerConstsAux R 𝔖 z) {X X₂ : smVarieties} (h : R.MesUnif X z) (h₂ : R.MesUnif X₂ z) {r : ℕ} (hr : 0 < r)
    (hc : R.RealZMODCond (fun i => P i ^ r) X X₂) :
    dist (W.ν (.fin P) (W.ζ r X)) (W.ν (.fin P) (W.ζ r X₂)) ≤ inlEqOne R.n r * r * √W.z2A := by
  have hl := W.finGtAdd hP hg hz (h.2.1 ()) r
  set Q : ℕ → ℕ := fun i => P i ^ r
  have natural2 := locAux_20 Q (h.1 ()) (h₂.1 ())
  have l : ∀ α i, Loc (![X, X₂, adjIdeal Q X X₂] α i) := fun α i => by
    fin_cases α
    exacts [h.1 () i, h₂.1 () i, natural2 i]
  obtain ⟨V, hV, hi⟩ := indepFunGt l (hl.1 0 r.zero_le).2
  have hbig : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z i) ≤ Real.exp (z i + (r + 1 - 0 : ℕ) * zModGtSub R i) := by
    filter_upwards [expBound_49 (R := R) z (k := r + 1 - 0) (by omega), IdxDiscrete.valuePos_18] with i hi hJA
    linarith [mul_pos hJA (Real.exp_pos (z i))]
  have d : ValRingLocLocXData R (.fin P) r (fun α i => z i + (r + 1 - α : ℕ) * zModGtSub R i) X X₂ (adjIdeal Q X X₂) z z 1 := by
    refine ⟨h, h₂, natural2, cGt 1, Eventually.of_forall fun _ => one_ne_zero, ?_, belowAux_6 Q h h₂ ?_, ?_⟩
    · have e : (valSr.fin P).finInf ^ r = coeffEqSupp Q := funext fun i => by simp [valSr.finInf, Q]
      rw [one_smul, e]
      exact realCond hc
    · filter_upwards [expBound_49 (R := R) z (k := r + 1 - r) (by omega), IdxDiscrete.valuePos_18] with i hi hJA
      rw [le_div_iff₀ hJA]
      linarith
    · simpa using hbig
  have h6Aux := W.distLePow_36 (finAux_4 hP) hg.1 hl h h₂ hz.zModIff hz.zModIff natural2 d.exp d.ne d.form d.below d.facBd hV fun i =>
    (hi i).comp (ψ := fun x : Fin 3 → ℤ => (x 0, x 1, x 2)) measurable_id Measurable.of_discrete
  have hi' : R.ProdRealCond V ![X, X₂, adjIdeal Q X X₂] := zeroGtCongr (hV.1 ()) l hi
  have cVCore : R.LocMeasureCond_2 ![V, X] _ := measureRealNonneg hV l hi' 0 h
  have evalEqZero_3 : GradedFam R ![V + (1 : unifOnA) • X, V] :=
    famAux_17 (.famAux_2 (finCasesAux cVCore)) d.exp d.ne (d.detLogBelow hV hi').1
  rw [one_smul] at evalEqZero_3 h6Aux
  have clean : W.ScalarColumnImageDepCond (.fin P) (Set.range (W.K ![V + X, V])) :=
    hg.2.1 _ _ cVCore (Fin.forall_fin_two.2 ⟨(hl.1 0 r.zero_le).1, hz.zModIff⟩) hbig
  have hcd : W.contEqFderiv (.fin P) (W.ζ 1 V) (W.ζ r (V + X)) = 0 := clean _ (rangeMembership_6 W evalEqZero_3 r 0) _ (rangeMembership_6 W evalEqZero_3 1 1)
  rw [hcd, mul_zero, add_zero, ← powEq_253 R.n hr, ← Real.sq_sqrt W.valueNonneg_79, ← mul_pow] at h6Aux
  exact (pow_le_pow_iff_left₀ dist_nonneg
    (mul_nonneg (mul_nonneg (valueNonneg_78 _ _) r.cast_nonneg) (Real.sqrt_nonneg _)) two_ne_zero).1 h6Aux
/-- 整理多项式得距离的上界。 -/
private theorem distLePow_44 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) (hg : W.ValH 𝔖 P) {x y}
    (hx : TowerConstsAux R 𝔖 x) (hy : TowerConstsAux R 𝔖 y) {X X' Y : smVarieties} (h : R.LocMeasureCond_2 ![X, Y] ![x, y])
    (h' : R.LocMeasureCond_2 ![X', Y] ![x, y]) {r : ℕ} (hr : 0 < r) (hc : R.RealZMODCond (fun i => P i ^ r) X X') :
    dist (W.ν (.fin P) ((APF.Ultralimits.MetricCone.box (W.ζ r X) (W.ζ r Y)))) (W.ν (.fin P) ((APF.Ultralimits.MetricCone.box (W.ζ r X') (W.ζ r Y)))) ≤
      √(8 * inlEqOne R.n r + 4 * inlEqOne R.n r ^ 2) * r * √W.z2A := by
  have evalEqZero_3 := GradedFam.famAux_2 h
  have p : cPair (W.ζ r X) (W.ζ r Y) = 0 := matrixEqZero_50 W evalEqZero_3 zero_ne_one r r
  have p' : cPair (W.ζ r X') (W.ζ r Y) = 0 := matrixEqZero_50 W (.famAux_2 h') zero_ne_one r r
  have hcd : W.contEqFderiv (.fin P) (W.ζ r Y) (W.ζ r X) = 0 :=
    hg.1 _ _ h (Fin.forall_fin_two.2 ⟨hx.zModIff, hy.zModIff⟩) _ (rangeMembership_6 W evalEqZero_3 r 0) _ (rangeMembership_6 W evalEqZero_3 r 1)
  have h4 := distLePow_3 W (finAux_4 hP) (p.trans p'.symm).le (W.distLeMul_64 hP hg hx (h.addGtLog 0) (h'.addGtLog 0) hr hc)
  rw [hcd, show radius (W.ζ r Y) = _ from W.mulEq_122 (h.addGtLog 1) r, NNReal.coe_natCast] at h4
  have h0 := valueNonneg_78 R.n r
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (h4.trans_eq ?_)
  rw [mul_assoc √_, mul_pow √_, Real.sq_sqrt (by positivity)]
  ring
/-- 整理多项式得距离的上界。 -/
private theorem distLeMul_71 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) (hg : W.ValH 𝔖 P) {x y}
    (hx : TowerConstsAux R 𝔖 x) (hy : TowerConstsAux R 𝔖 y) {X Y X₂ Y₂ : smVarieties} (h : R.LocMeasureCond_2 ![X, Y] ![x, y])
    (h₂ : R.LocMeasureCond_2 ![X₂, Y₂] ![x, y]) {r : ℕ} (hr : 0 < r) (hX : R.RealZMODCond (fun i => P i ^ r) X X₂)
    (hY : R.RealZMODCond (fun i => P i ^ r) Y Y₂) :
    dist (W.ν (.fin P) ((APF.Ultralimits.MetricCone.box (W.ζ r X) (W.ζ r Y)))) (W.ν (.fin P) ((APF.Ultralimits.MetricCone.box (W.ζ r X₂) (W.ζ r Y₂)))) ≤ depthAux_6 R.n r * r * √W.z2A := by
  obtain ⟨X₃, c₁, c₂, e₁, e₂⟩ := existsRealZMODCond h h₂ _ (oneLeExp hP (h.2.1 0) r) hX
  have s₁ := W.distLePow_44 hP hg hx hy h c₁ hr e₁
  have s₂ := W.distLePow_44 hP hg hy hx (finCasesAux c₁) (finCasesAux c₂) hr hY
  have s₃ := W.distLePow_44 hP hg hx hy c₂ h₂ hr e₂
  rw [MetricCone.boxMidEqL (W.ζ r Y), MetricCone.boxMidEqL (W.ζ r Y₂)] at s₂
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three s₁ s₂ s₃).trans_eq ?_)
  rw [depthAux_6]
  ring
/-- 逐点验证距离的上界。 -/
theorem distLeMul_41 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) (hg : W.ValH 𝔖 P) {σ : Type}
    [Fintype σ] (hσ : Fintype.card σ ≤ 2) {z : σ → ℕ → ℝ} (hz : ∀ α, TowerConstsAux R 𝔖 (z α) ∧ 0 < R.logLeRk2 (z α))
    {Z Z₂ : σ → smVarieties} (h : R.LocMeasureCond_2 Z z) (h₂ : R.LocMeasureCond_2 Z₂ z) {r : ℕ} (hr : 0 < r)
    (hc : ∀ α, R.RealZMODCond (fun i => P i ^ r) (Z α) (Z₂ α)) :
    dist (W.ν (.fin P) ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2))
      (W.ν (.fin P) ((r : ℝ≥0) • W.K Z₂ fun p => top R.n 1 p.2)) ≤ depthAux_6 R.n r * r * √W.z2A := by
  have scale : ∀ {Z : σ → smVarieties}, GradedFam R Z →
      (r : ℝ≥0) • W.K Z (fun p => top R.n 1 p.2) = W.K Z fun p => top R.n r p.2 := fun hZImpl => by
    rw [← W.combEqFamEq hZImpl]
    exact congrArg (W.K _) (funext fun p => by simp [top])
  have evalEqZero_3 := GradedFam.famAux_2 h
  have hFamEq_13 := GradedFam.famAux_2 h₂
  rw [scale evalEqZero_3, scale hFamEq_13]
  have hcases : Fintype.card σ = 0 ∨ Fintype.card σ = 1 ∨ Fintype.card σ = 2 := by omega
  rcases hcases with hk | hk | hk
  · have := Fintype.card_eq_zero_iff.1 hk
    rw [Subsingleton.elim Z₂ Z, dist_self]
    exact mul_nonneg (mul_nonneg ((valueNonneg_78 _ _).trans (valueNonnegLeSqrtOfSqLeLe _ _)) r.cast_nonneg) (Real.sqrt_nonneg _)
  · let e : Unit ≃ σ := Fintype.equivOfCardEq (by simp [hk])
    rw [← W.toEmbeddingAbsurdGt evalEqZero_3 e, ← W.toEmbeddingAbsurdGt hFamEq_13 e]
    refine (W.distLeMul_64 hP hg (hz (e ())).1 (h.addGtLog _) (h₂.addGtLog _) hr (hc _)).trans ?_
    gcongr
    exact valueNonnegLeSqrtOfSqLeLe _ _
  · let e : Fin 2 ≃ σ := Fintype.equivOfCardEq (by simp [hk])
    have pair : ∀ {β : Type} (f : σ → β), f ∘ e = ![f (e 0), f (e 1)] := fun f =>
      funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    have c : R.LocMeasureCond_2 (Z ∘ e) (z ∘ e) := h.comp e.toEmbedding
    have c₂ : R.LocMeasureCond_2 (Z₂ ∘ e) (z ∘ e) := h₂.comp e.toEmbedding
    rw [← W.toEmbeddingAbsurdGt evalEqZero_3 e, ← W.toEmbeddingAbsurdGt hFamEq_13 e]
    rw [pair, pair] at c c₂
    rw [pair, pair, topEq_23 W (.famAux_2 c), topEq_23 W (.famAux_2 c₂)]
    exact W.distLeMul_71 hP hg (hz _).1 (hz _).1 c c₂ hr (hc _) (hc _)
end LocalGeometry
/-- 化简后证明Tendsto。 -/
theorem tendstoAtTop_8 (n : ℕ) : Tendsto (depthAux_6 n) atTop (𝓝 0) := by
  have inner : Tendsto (fun r : ℕ => (32 * n / r + 64 * n ^ 2 / r ^ 2 : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (32 * n : ℝ)).add
      (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  have h : Tendsto (inlEqOne n) atTop (𝓝 0) := by
    unfold inlEqOne
    simpa using inner.sqrt
  unfold depthAux_6
  simpa using ((h.const_mul 8).add ((h.pow 2).const_mul 4)).sqrt.const_mul 3
end APF.Ultralimits
end

/- P.M06444 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.AsymptoticsMeasureRealNonneg
variable {R : UFTopUnif}
/-- 改写后证明所需的m存在。 -/
theorem logPos3 {ι : Type} [Fintype ι] (B : ι → ℕ) :
    ∃ (m : ℕ) (c : Fin m → ι), ∀ f : ι → ℝ, ∑ b, f (c b) = ∑ k, B k * f k := by
  let e := Fintype.equivFin (Σ k, Fin (B k))
  refine ⟨_, fun b => (e.symm b).1, fun f => ?_⟩
  rw [e.symm.sum_comp fun s => f s.1, Fintype.sum_sigma]
  simp
/-- 由线性关系推出所需的B存在。 -/
theorem expBound_23 {t v : ℝ} (ht : 0 < t) (hvAux : 0 < v) : ∃ B : ℕ, B * v < t ∧ t ≤ B * v + v := by
  obtain ⟨B, hB⟩ := Nat.exists_eq_add_one.2 (Nat.ceil_pos.2 (div_pos ht hvAux))
  have h₁ : (B : ℝ) < t / v := Nat.lt_ceil.1 (by omega)
  have h₂ := Nat.le_ceil (t / v)
  rw [hB, div_le_iff₀ hvAux] at h₂
  push_cast at h₂
  exact ⟨B, (lt_div_iff₀ hvAux).1 h₁, by linarith⟩
/-- 沿滤子验证R.FilterExp2。 -/
theorem filterUpwardsEventually {u : ℕ → ℕ} {w : ℝ}
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) : R.FilterExp2 (coeffEqSupp u) := by
  refine ⟨w + 1, ?_⟩
  filter_upwards [h.eventually (gt_mem_nhds (lt_add_one w)), UFTopUnif.tendstoFilter.eventually_gt_atTop 0] with i hi hJA
  rw [div_lt_iff₀ hJA] at hi
  simpa using (Real.le_exp_log (u i)).trans (Real.exp_le_exp.2 hi.le)
/-- 用反证法证明大小关系。 -/
theorem filterAux_17 {u : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i := by
  filter_upwards [h.eventually (lt_mem_nhds hw)] with i hi
  by_contra hu
  have : u i = 0 ∨ u i = 1 := by omega
  rcases this with e | e <;> simp [e] at hi
/-- 由filterAux_17推出valSr.fin。 -/
theorem finAux_6 {u : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) : (valSr.fin u).SrLam R :=
  ⟨filterAux_17 hw h, filterUpwardsEventually h, fun _ e => nomatch e⟩
/-- 改写后证明Tendsto。 -/
theorem tendstoGtLog_15 {κ : Type} (s : Finset κ) {u : κ → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i) {w : ℝ}
    (h : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) (r : ℕ) :
    Tendsto (fun i => Real.log (∏ b ∈ s, u b i ^ r : ℕ) / R.J i) (R.U : Filter ℕ) (𝓝 (∑ _b ∈ s, r * w)) := by
  refine (tendsto_finsetSum s fun b _ => (h b).const_mul (r : ℝ)).congr fun i => ?_
  rw [Nat.cast_prod, Real.log_prod fun b _ => by exact_mod_cast (pow_pos (h0 b i) r).ne', Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => by rw [Nat.cast_pow, Real.log_pow, mul_div_assoc]
/-- 由mono'推出R.RealZMODCond。 -/
theorem realZMODCond_5 {Q Q' : ℕ → ℕ} {Z Z' : smVarieties} (h : R.RealZMODCond Q Z Z')
    (hd : ∀ᶠ i in (R.U : Filter ℕ), Q' i ∣ Q i) : R.RealZMODCond Q' Z Z' :=
  UFTopUnif.FilterRealCond.mono' h (Eventually.of_forall fun _ => measureReal_nonneg) (hd.mono fun _ hi =>
    measureReal_mono fun _ hω hc => hω (hc.of_dvd (Int.natCast_dvd_natCast.2 hi)))
/-- 沿滤子验证所需的H存在。 -/
theorem mulLeCard2 (d : DistGtValRingFilterDepth.SeparatedFamily R) {m : ℕ} (c : Fin m → d.ι) {u : Fin m → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i)
    {w : ℝ} (hw : 0 < w) (hu : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w))
    (hcop : ∀ i, Pairwise fun b b' => Nat.Coprime (u b i) (u b' i)) {r : ℕ} (hr : 0 < r)
    (ht : ∀ k, ∑ b with c b = k, r * w < d.t k) :
    ∃ H : Fin m → Set ProjVarsAux, UFTopUnif.ProjectiveVarietiesPairwiseCond H ∧
      ∀ b, ∀ g ∈ H b, ∀ α, d.detCol α = c b → R.RealZMODCond (fun i => u b i ^ r) (d.Z α) (g • d.Z α) := by
  refine UFTopUnif.existsProjectiveVarietiesReal_2 (fun α => (d.hElimGt (d.detCol α)).1 ⟨α, rfl⟩) d.detCol c (fun b i => u b i ^ r) ?_
    (d.valE2 (fun k i => ∏ b with c b = k, u b i ^ r) (fun k i => ?_) fun k => ?_)
  · filter_upwards [eventually_all.2 fun b => filterAux_17 hw (hu b)] with i hi
    exact ⟨fun b => (hi b).trans (Nat.le_self_pow hr.ne' _), fun b b' h => Nat.Coprime.pow r r (hcop i h)⟩
  · exact Finset.prod_pos fun b _ => pow_pos (h0 b i) r
  · have hkjA := tendstoGtLog_15 (Finset.univ.filter fun b => c b = k) h0 hu r
    exact ⟨filterUpwardsEventually hkjA, (UFTopUnif.limsupReal hkjA).trans_lt (ht k)⟩
/-- 改写后证明所需的p存在。 -/
theorem mvPId10 (W : LocalGeometry R) {𝔖 : Set (ℕ → ℝ)} {Ps : ℕ → Finset ℕ} (hIcoInclusion : ∀ i, Ps i ⊆ R.subA i)
    (hgood : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → W.ValH 𝔖 P)
    (ok : (valSr.fin fun i => ∏ P ∈ Ps i, P).SrLam R) {σ : Type} [Fintype σ] (hσ : Fintype.card σ ≤ 2)
    {z : σ → ℕ → ℝ} (hz : ∀ α, LocalGeometry.TowerConstsAux R 𝔖 (z α) ∧ 0 < R.logLeRk2 (z α)) {Z : σ → smVarieties} (h : R.LocMeasureCond_2 Z z)
    {r : ℕ} (hr : 0 < r) (G : Subgroup ProjVarsAux)
    (hG : ∀ g ∈ G, ∀ α, R.RealZMODCond (fun i => (∏ P ∈ Ps i, P) ^ r) (Z α) (g • Z α)) :
    ∃ p : W.B (.fin fun i => ∏ P ∈ Ps i, P), (∀ g ∈ G, g • p = p) ∧
      dist p (W.ν _ ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2)) ≤ depthAux_6 R.n r * r * √W.z2A := by
  have : IsIsometricSMul G (W.B (.fin fun i => ∏ P ∈ Ps i, P)) := ⟨fun g => isometry_smul _ (g : ProjVarsAux)⟩
  obtain ⟨p, fix, opTgt⟩ := CAT0.distLeR (G := G)
    (W.ν (.fin fun i => ∏ P ∈ Ps i, P) ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2)) (depthAux_6 R.n r * r * √W.z2A)
    fun g => by
      rw [Subgroup.smul_def, ← W.subgroupEquiv_5 _ _ _ ok, W.projectiveVarieties_8, W.impSmulGt _ _ _ fun α => ⟨_, h.addGtLog α⟩, dist_comm]
      refine W.distLeE Ps _ _ _ (fun i P hP => (Finset.mem_filter.1 (hIcoInclusion i hP)).2) ok fun P hP => ?_
      refine W.distLeMul_41 (hP.mono fun i hi => hIcoInclusion i hi) (hgood P hP) hσ hz h (h.smul g) hr fun α => ?_
      exact realZMODCond_5 (hG g g.2 α) (hP.mono fun i hi => pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hi) r)
  exact ⟨p, fun g hg => fix ⟨g, hg⟩, opTgt⟩
end APF.Ultralimits.AsymptoticsMeasureRealNonneg
end

/- P.M19805 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.AsymptoticsMeasureRealNonneg
variable {R : UFTopUnif} {a b c : ℕ → ℕ}
/-- 逐点定义subringEq。 -/
noncomputable def subringEq (W : DistGtValRingFilterDepth R a b c) (d : DistGtValRingFilterDepth.SeparatedFamily R) (k : d.ι) : W.X :=
  W.K (fun α : {α // d.detCol α = k} => d.Z α) fun p => top R.n 1 p.2
/-- 取对数定义sqrtBd。 -/
noncomputable def sqrtBd (d : DistGtValRingFilterDepth.SeparatedFamily R) : Set (ℕ → ℝ) :=
  Set.range fun p : d.σ × ℕ => fun i => d.z p.1 i + p.2 * Real.log (2 * R.J i ^ 2 * R.P₀ i)
/-- 由定义得所需的u存在。 -/
theorem unionEqNumberField (W : DistGtValRingFilterDepth R a b c) (d : DistGtValRingFilterDepth.SeparatedFamily R) {N : ℕ → ℕ} (hN : R.FilterExp2 (coeffEqSupp N))
    (inlInr : ∀ i, 0 < N i) {m : ℕ} (l : Fin m → d.ι) {w : ℝ} (hw : 0 < w) {r : ℕ} (hr : 0 < r)
    (ht : ∀ k, ∑ β with l β = k, r * w < d.t k) :
    ∃ (u : Fin m → ℕ → ℕ) (pt : ∀ β, W.B (.fin (u β))), (∀ β, (valSr.fin (u β)).SrLam R ∧ (valSr.fin (u β)).depth R = w) ∧
      (∀ i, Pairwise fun β β' => Nat.Coprime (u β i) (u β' i)) ∧ (∀ β i, Squarefree (u β i)) ∧
      (∀ β i, Nat.Coprime (u β i) (N i)) ∧
      (∃ H : Fin m → Set ProjVarsAux, UFTopUnif.ProjectiveVarietiesPairwiseCond H ∧ ∀ β, ∀ g ∈ H β, g • pt β = pt β) ∧
      ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • subringEq W d (l β))) ≤ depthAux_6 R.n r * r * √W.toLocalGeometry.z2A := by
  obtain ⟨𝒢, hIcoInclusion, hDepGtEq, hgood⟩ := W.good (sqrtBd d) (Set.countable_range _)
  obtain ⟨Ps, hPs, hdisj, hoff, hTendstoGtLog⟩ := R.pairwiseGtDisjoint_2 𝒢 hIcoInclusion hDepGtEq N hN inlInr m hw
  have prime : ∀ β i, ∀ P ∈ Ps β i, P.Prime := fun β i P hP => (Finset.mem_filter.1 (hIcoInclusion i (hPs β i hP))).2
  have hcop : ∀ i, Pairwise fun β β' => Nat.Coprime (∏ P ∈ Ps β i, P) (∏ P ∈ Ps β' i, P) := fun i β β' h =>
    Nat.Coprime.prod_left fun P hP => Nat.Coprime.prod_right fun P' hP' =>
      (Nat.coprime_primes (prime β i P hP) (prime β' i P' hP')).2 ((hdisj i h).forall_ne_finset hP hP')
  obtain ⟨H, hH, hcongrA⟩ := mulLeCard2 d l (u := fun β i => ∏ P ∈ Ps β i, P)
    (fun β i => Finset.prod_pos fun P hP => (prime β i P hP).pos) hw hTendstoGtLog hcop hr ht
  have point := fun β => (hH.projectiveVarietiesEq β).elim fun G hG => (mvPId10 W.toLocalGeometry (𝔖 := sqrtBd d)
    (fun i => (hPs β i).trans (hIcoInclusion i)) (fun P hP => hgood P (hP.mono fun i hi => hPs β i hi))
    (finAux_6 hw (hTendstoGtLog β)) ((Fintype.card_subtype _).trans_le (d.card (l β)))
    (fun α => ⟨fun k => ⟨(α, k), rfl⟩, d.valuePos_32 α⟩) (d.hElimGt (l β)) hr G
    fun g hg α => hcongrA β g (hG ▸ hg) α α.2).imp fun p hp =>
      And.intro (fun g (hg : g ∈ H β) => hp.1 g (by rwa [← hG] at hg)) hp.2
  choose pt fix opTgt using point
  refine ⟨fun β i => ∏ P ∈ Ps β i, P, pt, fun β => ⟨finAux_6 hw (hTendstoGtLog β), UFTopUnif.limsupReal (hTendstoGtLog β)⟩, hcop,
    fun β i => ?_, fun β i => ?_, ⟨H, hH, fix⟩, opTgt⟩
  · refine Finset.squarefree_prod_of_pairwise_isCoprime (fun P hP P' hP' h => ?_)
      fun P hP => (prime β i P hP).squarefree
    exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (prime β i P hP) (prime β i P' hP')).2 h)
  · exact Nat.Coprime.prod_left fun P hP => (prime β i P hP).coprime_iff_not_dvd.2 (hoff β i P hP)
/-- 由线性关系推出乘积的上界。 -/
theorem matrixBound_96 (W : LocalGeometry R) {𝔭 : valSr} (h : 𝔭.SrLam R) (x ω : W.X) (r : ℝ≥0) {p : W.B 𝔭} {e : ℝ}
    (opTgt : dist p (W.ν 𝔭 (r • ω)) ≤ e) : r * cPair x ω - radius x * e ≤ W.limTop 𝔭 x p := by
  have h₁ := W.matrixBound_9 𝔭 x (r • ω) h
  have h₂ := W.lamLeDist h x (W.ν 𝔭 (r • ω)) p
  have h₃ := mul_le_mul_of_nonneg_left opTgt (dist_nonneg : 0 ≤ radius x)
  rw [MetricCone.matrixEq_90] at h₁
  rw [dist_comm] at h₂
  linarith
/-- 由线性关系推出距离的上界。 -/
theorem distLeAdd_21 (W : LocalGeometry R) {𝔭 : valSr} (h : 𝔭.SrLam R) (ω : W.X) (r : ℝ≥0) {p : W.B 𝔭} {e : ℝ}
    (opTgt : dist p (W.ν 𝔭 (r • ω)) ≤ e) : dist p (W.ν 𝔭 0) ≤ r * radius ω + e := by
  have h₁ := dist_triangle p (W.ν 𝔭 (r • ω)) (W.ν 𝔭 0)
  rw [W.hDistEq_3 𝔭 _ h, MetricCone.val3] at h₁
  linarith
/-- 由线性关系推出和式的上界。 -/
theorem subringEqLeMatrix (W : DistGtValRingFilterDepth R a b c) (d : DistGtValRingFilterDepth.SeparatedFamily R) {s : d.ι → ℝ} {v : ℝ}
    (hs : ∀ k, |d.t k - s k| ≤ v) (x : W.X) :
    W.smFunc d x - v * (∑ k, radius (subringEq W d k)) * radius x ≤ ∑ k, s k * cPair x (subringEq W d k) := by
  rw [DistGtValRingFilterDepth.smFunc, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := mul_le_mul (hs k) (MetricCone.matLeMul x (subringEq W d k)) (abs_nonneg _) ((abs_nonneg _).trans (hs k))
  rw [← abs_mul] at h
  have := (le_abs_self _).trans h
  unfold subringEq at this ⊢
  linarith
/-- 清分母后证明所需的τ存在。 -/
theorem tNeZMod (W : DistGtValRingFilterDepth R a b c) (d : DistGtValRingFilterDepth.SeparatedFamily R) {N : ℕ → ℕ} (hN : R.FilterExp2 (coeffEqSupp N))
    (inlInr : ∀ i, 0 < N i) {r : ℕ} (hr : 0 < r) {v : ℝ} (hvAux : 0 < v) :
    ∃ τ : W.toLocalGeometry.CharZeroInj, (∀ k i, Nat.Coprime (τ.u k i) (N i)) ∧ τ.m * v ≤ ∑ k, d.t k ∧
      τ.𝔞 = v * (∑ k, radius (subringEq W d k) + depthAux_6 R.n r * √W.toLocalGeometry.z2A) ∧
      ∀ x, W.smFunc d x - (v * ∑ k, radius (subringEq W d k) + (∑ k, d.t k) * (depthAux_6 R.n r * √W.toLocalGeometry.z2A)) * radius x ≤
        τ.mvP4 x := by
  choose B hB hB' using fun k => expBound_23 (d.valPos5 k) hvAux
  obtain ⟨m, l, hl⟩ := logPos3 B
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hrw : r * (v / r) = v := mul_div_cancel₀ v hr'.ne'
  have fibre : ∀ k, ∑ β with l β = k, r * (v / r) < d.t k := fun k => by
    rw [hrw, Finset.sum_filter, hl fun k' => if k' = k then v else 0]
    simpa using hB k
  obtain ⟨u, pt, ok, isRelBind, squarefreePull, off, fixed, opTgt⟩ := unionEqNumberField W d hN inlInr l (div_pos hvAux hr') hr fibre
  set e := depthAux_6 R.n r * √W.toLocalGeometry.z2A with he
  have he0 : 0 ≤ e := by
    rw [he, depthAux_6]
    positivity
  have valuationIff_2 : ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • subringEq W d (l β))) ≤ r * e := fun β =>
    (opTgt β).trans_eq (by rw [he]; ring)
  have count : m * v ≤ ∑ k, d.t k := by
    have := hl fun _ => v
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at this
    exact this.trans_le (Finset.sum_le_sum fun k _ => (hB k).le)
  have hValBd : ∀ β, (valSr.fin (u β)).depth R * dist (pt β) (W.ν _ 0) ≤ v * (∑ k, radius (subringEq W d k) + e) := fun β => by
    have h₁ := distLeAdd_21 W.toLocalGeometry (ok β).1 _ _ (valuationIff_2 β)
    have h₂ : radius (subringEq W d (l β)) ≤ ∑ k, radius (subringEq W d k) :=
      Finset.single_le_sum (f := fun k => radius (subringEq W d k)) (fun _ _ => dist_nonneg) (Finset.mem_univ _)
    rw [(ok β).2, div_mul_eq_mul_div, div_le_iff₀ hr', mul_assoc]
    refine mul_le_mul_of_nonneg_left (h₁.trans ?_) hvAux.le
    rw [NNReal.coe_natCast, ← mul_add, mul_comm]
    gcongr
  refine ⟨⟨m, u, pt, fun β => (ok β).1, fun β β' h => Eventually.of_forall fun i => isRelBind i h, squarefreePull, fixed, _, hValBd⟩,
    off, count, rfl, fun x => ?_⟩
  have one : ∀ β, v * cPair x (subringEq W d (l β)) - v * (e * radius x) ≤ (valSr.fin (u β)).depth R * W.limTop _ x (pt β) :=
    fun β => by
      rw [(ok β).2]
      refine le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_left (matrixBound_96 W.toLocalGeometry (ok β).1 x _ _ (valuationIff_2 β)) (div_pos hvAux hr').le)
      rw [NNReal.coe_natCast]
      field_simp
  have total := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_sub_distrib, hl fun k => v * cPair x (subringEq W d k), Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, ← mul_assoc] at total
  have round := subringEqLeMatrix W d (s := fun k => B k * v) (v := v)
    (fun k => abs_le.2 ⟨by linarith [hB k], by linarith [hB' k]⟩) x
  have tail := mul_le_mul_of_nonneg_right count (mul_nonneg he0 (dist_nonneg : 0 ≤ radius x))
  simp only [mul_assoc] at round total tail
  refine le_trans ?_ total
  linarith
end APF.Ultralimits.AsymptoticsMeasureRealNonneg
end

/- P.M53224 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
/-- 化简后证明所需的r存在。 -/
private theorem distStrictBd (n : ℕ) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧ depthAux_6 n r ≤ 1 ∧ c * depthAux_6 n r ≤ ε := by
  have h : Tendsto (fun r => c * depthAux_6 n r) atTop (𝓝 0) := by simpa using (tendstoAtTop_8 n).const_mul c
  exact ((eventually_gt_atTop 0).and (((tendstoAtTop_8 n).eventually_le_const one_pos).and
    (h.eventually_le_const hε))).exists
/-- 化简后证明所需的v存在。 -/
private theorem powPos_3 (M A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℝ, 0 < v ∧ v * M ≤ ε ∧ A * v ^ (1 / 4 : ℝ) ≤ ε := by
  have h₁ : Tendsto (fun v : ℝ => v * M) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun v : ℝ => v * M).tendsto' 0 0 (by simp)
  have h₂ : Tendsto (fun v : ℝ => A * v ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) :=
    (by fun_prop (disch := norm_num) : Continuous fun v : ℝ => A * v ^ (1 / 4 : ℝ)).tendsto' 0 0 (by simp)
  have h := ((h₁.eventually_le_const hε).and (h₂.eventually_le_const hε)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact (eventually_mem_nhdsWithin.and h).exists
/-- 借助单调性证明幂的上界。 -/
private theorem powBoundAux_174 {m v T : ℝ} (hm : 0 ≤ m) (hvAux : 0 < v) (h : m * v ≤ T) :
    m ^ (3 / 4 : ℝ) * v ≤ T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
  have split : v = v ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hvAux]
    norm_num
  conv_lhs => rw [split, ← mul_assoc, ← Real.mul_rpow hm hvAux.le]
  gcongr
namespace DistGtValRingFilterDepth
variable {R : UFTopUnif} {a b c : ℕ → ℕ} (W : DistGtValRingFilterDepth R a b c)
/-- 由线性关系推出所需的C存在。 -/
theorem filterLeMvPoly (hn : 0 < R.n) (d : SeparatedFamily R) : ∃ C : ℝ, ∀ (N : ℕ → ℕ), R.FilterExp2 (coeffEqSupp N) → (∀ i, 0 < N i) → ∀ ε > 0,
    ∃ τ : W.toLocalGeometry.CharZeroInj, (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (N i)) ∧ τ.bound ≤ ε ∧
      τ.m * τ.𝔞 ≤ C ∧ ∀ x, W.smFunc d x - ε * radius x ≤ τ.mvP4 x := by
  set T := ∑ k, d.t k
  set M := ∑ k, radius (AsymptoticsMeasureRealNonneg.subringEq W d k)
  set s := √W.toLocalGeometry.z2A
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨T * (M + s), fun N hN inlInr ε hε => ?_⟩
  obtain ⟨r, hr, hr₁, hr₂⟩ := distStrictBd R.n (T * s) (half_pos hε)
  obtain ⟨v, hvAux, hv₁, hv₂⟩ := powPos_3 M (5 * T ^ (3 / 4 : ℝ) * (M + s)) (half_pos hε)
  obtain ⟨τ, off, count, hValBd, mvP4⟩ := AsymptoticsMeasureRealNonneg.tNeZMod W d hN inlInr hr hvAux
  have hAddEqBy_134 : τ.𝔞 ≤ v * (M + s) := by
    rw [hValBd]
    gcongr
    exact mul_le_of_le_one_left hs hr₁
  refine ⟨τ, fun k => Eventually.of_forall (off k), ?_, ?_, fun x => le_trans ?_ (mvP4 x)⟩
  · calc τ.bound ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * (v * (M + s)) := by
          rw [LocalGeometry.CharZeroInj.bound]
          gcongr
      _ = 5 * ((τ.m : ℝ) ^ (3 / 4 : ℝ) * v) * (M + s) := by ring
      _ ≤ 5 * (T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ)) * (M + s) := by
          gcongr 5 * ?_ * _
          exact powBoundAux_174 τ.m.cast_nonneg hvAux count
      _ ≤ ε := by linarith
  · calc τ.m * τ.𝔞 ≤ τ.m * (v * (M + s)) := by gcongr
      _ = τ.m * v * (M + s) := by ring
      _ ≤ T * (M + s) := by gcongr
  · gcongr
    linarith
/-- 由线性关系推出W.smFunc的上界。 -/
theorem distNonnegLeOfForallPosLeAddLe_2 (hn : 0 < R.n) (d : SeparatedFamily R) (x : W.X) : W.smFunc d x ≤ W.D x := by
  obtain ⟨C, hC⟩ := W.filterLeMvPoly hn d
  have hx : 0 ≤ radius x := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨τ, -, bound, -, mvP4⟩ := hC 1 (UFTopUnif.cGt 1) (fun _ => one_pos) (δ / (2 * radius x + 1)) (by positivity)
  have small : δ / (2 * radius x + 1) * (2 * radius x) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    linarith
  linarith [W.hMvPolyLeBound τ x, mvP4 x, mul_le_mul_of_nonneg_right bound hx]
/-- 用外延性验证和式的上界。 -/
theorem matrixBound_68 (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → smVarieties} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.MesUnif (Z α) (z α)) {t : σ → ℝ}
    (ht : ∀ α, 0 ≤ t α ∧ t α ≤ R.logLeRk2 (z α)) (hu : R.subfieldAux_2 Z t) (x : W.X) :
    ∑ α, t α * cPair x (W.toLocalGeometry.ζ 1 (Z α)) ≤ W.D x := by
  classical
  let e : ∀ k : {α // 0 < t α}, Unit ≃ {α // id α = k} := fun k =>
    ⟨fun _ => ⟨k, rfl⟩, fun _ => (), fun _ => rfl, fun α => Subtype.ext α.2.symm⟩
  have hElimGt : ∀ k : {α // 0 < t α}, R.LocMeasureCond_2 (fun α : {α // id α = k} => Z α.1) fun α => z α.1 := fun k => by
    convert UFTopUnif.LocMeasureCond_2.comp (h k) (e k).symm.toEmbedding using 2 with α α
    exacts [congrArg (fun β => Z β.1) α.2, congrArg (fun β => z β.1) α.2]
  let d : SeparatedFamily R :=
    { σ := {α // 0 < t α}, ι := {α // 0 < t α}, detCol := id, Z := fun α => Z α, z := fun α => z α,
      t := fun α => t α, valPos5 := fun k => k.2, hElimGt := hElimGt
      card := fun k => (Finset.card_le_one.2 fun α hα β hβ =>
        (Finset.mem_filter.1 hα).2.trans (Finset.mem_filter.1 hβ).2.symm).trans one_le_two
      valuePos_32 := fun α => α.2.trans_le (ht α).2
      valE2 := fun Q h1 hQ => hu.comp (fun α => (h α).1 ()) (Function.Embedding.subtype _) Q h1
        (fun k => (hQ k).1) fun k => Or.inr (hQ k).2 }
  refine le_trans (le_of_eq ?_) (W.distNonnegLeOfForallPosLeAddLe_2 hn d x)
  rw [← Finset.sum_filter_of_ne (p := fun α => 0 < t α) fun α _ hα =>
    (ht α).1.lt_of_ne' (left_ne_zero_of_mul hα), Finset.sum_subtype _ (p := fun α => 0 < t α) (by simp)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← W.toLocalGeometry.toEmbeddingAbsurdGt (LocalGeometry.GradedFam.famAux_2 (hElimGt k)) (e k)]
  rfl
/-- 改写后证明W.D恒等式。 -/
theorem sumEq_75 (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (w : σ × Fin R.n → ℝ≥0) :
    W.D (W.K Z w) = ∑ α, eNNRealLeMetric R.n W.κ (fun j => w (α, j)) * R.logLeRk2 (z α) := by
  refine le_antisymm (W.toLocalGeometry.sumBound_48 h.addGtLog h.cardCompTendsto w) (le_trans (le_of_eq ?_)
    (W.matrixBound_68 hn h.addGtLog (fun α => ⟨(h.2.1 α).valueNonneg_55.1, le_rfl⟩) h.detNeMap _))
  exact Finset.sum_congr rfl fun α _ => by rw [W.toLocalGeometry.matrixEq_218 (LocalGeometry.GradedFam.famAux_2 h), mul_comm]
/-- 改写后证明RangeValRingCond。 -/
theorem univAux_4 (hn : 0 < R.n) {𝔭 : valSr} (h : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) : W.toLocalGeometry.RangeValRingCond 𝔭 Set.univ := by
  intro σ _ Z z hZImpl _
  have evalEqZero_3 := LocalGeometry.GradedFam.famAux_2 hZImpl
  refine W.toLocalGeometry.boundSubsingleton h hd ?_
  rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩ t
  rw [← W.toLocalGeometry.combEqFamEq evalEqZero_3, ← W.toLocalGeometry.addEq_24 evalEqZero_3, W.sumEq_75 hn hZImpl, W.sumEq_75 hn hZImpl, W.sumEq_75 hn hZImpl,
    ← Finset.sum_add_distrib]
  simp only [eNNRealLeMetric, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]
end DistGtValRingFilterDepth
end APF.Ultralimits
end

/- P.M93897 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.AsymptoticsUpdate
variable {R : UFTopUnif} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → smVarieties} {z : σ → ℕ → ℝ} {α γ : σ}
/-- 由比值定义TopGoodCutEqnData。 -/
abbrev TopGoodCutEqnData (α γ : σ) : Type := {δ // δ ≠ α ∧ δ ≠ γ}
/-- 按条件分段定义split。 -/
def split (hNeA : α ≠ γ) : Unit ⊕ Unit ⊕ TopGoodCutEqnData α γ ≃ σ where
  toFun := Sum.elim (fun _ => α) (Sum.elim (fun _ => γ) Subtype.val)
  invFun δ := if h : δ = α then .inl () else if h' : δ = γ then .inr (.inl ()) else .inr (.inr ⟨δ, h, h'⟩)
  left_inv := by
    rintro (_ | _ | ⟨δ, h, h'⟩) <;> simp [*, hNeA.symm]
  right_inv δ := by
    by_cases h : δ = α
    · simp [h]
    · by_cases h' : δ = γ <;> simp [h, h', hNeA.symm]
omit [Fintype σ] in
/-- 逐点验证Sum.elim恒等式。 -/
theorem elimEqUpdate {β : Type} (hNeA : α ≠ γ) (p q : β) (f : σ → β) :
    Sum.elim (fun _ => p) (Sum.elim (fun _ => q) fun δ : TopGoodCutEqnData α γ => f δ) ∘ (split hNeA).symm.toEmbedding =
      Function.update (Function.update f γ q) α p := by
  funext δ
  obtain ⟨s, rfl⟩ := (split hNeA).surjective δ
  rw [Function.comp_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
  rcases s with _ | _ | ⟨δ, h, h'⟩ <;> simp [split, *, hNeA.symm]
/-- 分情形证明和式恒等式。 -/
theorem updateEqSum (hNeA : α ≠ γ) (s m : σ → ℝ) (d : ℝ) (hs : s α = s γ) :
    ∑ δ, Function.update (Function.update s γ (s γ - d)) α (s γ + d) δ * m δ =
      ∑ δ, m δ * s δ + d * (m α - m γ) := by
  have powNeZero : ∀ δ, Function.update (Function.update s γ (s γ - d)) α (s γ + d) δ * m δ =
      m δ * s δ + ((if δ = α then d * m α else 0) - if δ = γ then d * m γ else 0) := fun δ => by
    by_cases h : δ = α
    · simp only [h, Function.update_self, hNeA, hs, ite_true, ite_false]
      ring
    · by_cases h' : δ = γ
      · simp only [h', Function.update_of_ne hNeA.symm, Function.update_self, hNeA.symm, ite_true, ite_false]
        ring
      · simp only [Function.update_of_ne h, Function.update_of_ne h', h, h', ite_false]
        ring
  simp only [powNeZero, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring
/-- 逐点验证R.IsCMCond。 -/
theorem isCMCondGt (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ) {u : ℕ → ℕ} (hu : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i)
    (hd : 0 < R.logLeRk2 fun i => Real.log (u i))
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z α i = z γ i + 2 * Real.log (R.J i) ∧
      Real.log (u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : R.FilterLogCond fun i => z α i + Real.log (u i)) :
    R.IsCMCond (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : TopGoodCutEqnData α γ => Z δ) (z α) (z γ) (fun δ => z δ) u := by
  refine ⟨?_, h1.mono fun _ h => h.1, hu.and (h1.mono fun _ h => h.2), hd, hZImpl.2.1 γ, h2⟩
  convert hZImpl.comp (split hNeA).toEmbedding using 1 <;> funext s <;> rcases s with _ | _ | _ <;> rfl
/-- 沿滤子验证R.FilterLogCond。 -/
theorem filterUpwardsHw {w w' y : ℕ → ℝ} (hw : R.FilterLogCond w) (hw' : R.FilterLogCond w')
    (h : ∀ᶠ i in (R.U : Filter ℕ), w' i ≤ y i ∧ y i ≤ w i) : R.FilterLogCond y := by
  obtain ⟨c, hc, hwc⟩ := hw.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [hw'.1, h] with i h₀ h₁ using h₀.trans h₁.1
  · filter_upwards [hwc, h] with i h₀ h₁ using h₁.2.trans h₀
/-- 用反证法证明R.LocMeasureCond_2。 -/
theorem updateAux (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ) {χ : unifOnA}
    (hχ : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(χ i : ℝ)| * Real.exp (z γ i) ≤ Real.exp (z α i)) :
    R.LocMeasureCond_2 (Function.update Z α (Z α + χ • Z γ)) z := by
  refine (UFTopUnif.updateGt_3 hZImpl α (fun i x => χ i * x γ) (fun i x y h => congrArg _ (h γ hNeA.symm)) ⟨1, ?_⟩).1
  refine UFTopUnif.FilterRealCond.mono' (hZImpl.addGtLog γ).finEqRk (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hχ, IdxDiscrete.valuePos_18] with i hi hJA
  refine measureReal_mono fun ω hω => ?_
  by_contra small
  rw [Set.mem_ofPred_eq, not_lt] at small
  rw [Set.mem_ofPred_eq, one_mul, div_lt_iff₀ hJA, Int.cast_mul, abs_mul] at hω
  have := mul_le_mul_of_nonneg_left small (mul_nonneg hJA.le (abs_nonneg (χ i : ℝ)))
  linarith
end APF.Ultralimits.AsymptoticsUpdate
end

/- P.M24342 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.AsymptoticsUpdate
open LocalGeometry
variable {R : UFTopUnif} {a b c : ℕ → ℕ} (W : DistGtValRingFilterDepth R a b c)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z F : σ → smVarieties} {z f : σ → ℕ → ℝ} {α γ : σ}
omit [DecidableEq σ] in
/-- 改写后证明radius恒等式。 -/
theorem sqEqSqDistNonnegEq (hZImpl : GradedFam R Z) (hF : GradedFam R F) (w : σ × Fin R.n → ℝ≥0) : radius (W.K F w) = radius (W.K Z w) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricCone.powEqRk, MetricCone.powEqRk, W.toLocalGeometry.matrixEqMin hZImpl, W.toLocalGeometry.matrixEqMin hF]
omit [DecidableEq σ] in
/-- 由线性关系推出和式的上界。 -/
theorem distBound_245 (hn : 0 < R.n) (hF : ∀ δ, R.MesUnif (F δ) (f δ)) (hi : R.MeasureUniformOnCond_2 F) {t : σ → ℝ}
    (ht : ∀ δ, 0 ≤ t δ ∧ t δ ≤ R.logLeRk2 (f δ)) (hu : R.subfieldAux_2 F t) (w : σ × Fin R.n → ℝ≥0) (x : W.X) :
    ∑ δ, t δ * eNNRealLeMetric R.n W.κ (fun j => w (δ, j)) - (∑ δ, t δ) * √W.toLocalGeometry.z2A * dist x (W.K F w) ≤ W.D x := by
  have evalEqZero_3 : GradedFam R F := ⟨fun δ => ⟨_, hF δ⟩, hi⟩
  refine le_trans ?_ (W.matrixBound_68 hn hF ht hu x)
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun δ _ => ?_
  have evalBd := MetricCone.matrixLeDist_5 (W.toLocalGeometry.ζ 1 (F δ)) (W.K F w) x
  rw [W.toLocalGeometry.mulEq_122 (hF δ), NNReal.coe_one, one_mul, MetricCone.matE, W.toLocalGeometry.matrixEq_218 evalEqZero_3,
    MetricCone.matE, dist_comm] at evalBd
  rw [mul_assoc, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith) (ht δ).1
/-- 由线性关系推出W.ν恒等式。 -/
theorem signType2 {𝔭 : valSr} (h : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) {w : σ × Fin R.n → ℝ≥0}
    (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ lowOnePt, R.MesUnif (𝔭.natDeg (Z α) (Z γ)) lowOnePt)
    {s : W.X} (hs : W.K (Function.update Z α (𝔭.natDeg (Z α) (Z γ))) w = s) (hn : radius s = radius (W.K Z w))
    {C : ℝ} (hC : 0 ≤ C) (low : ∀ x, W.D (W.K Z w) + 𝔭.depth R *
      (eNNRealLeMetric R.n W.κ (fun j => w (α, j)) - eNNRealLeMetric R.n W.κ fun j => w (γ, j)) - C * dist x s ≤ W.D x) :
    W.ν 𝔭 s = W.ν 𝔭 (W.K Z w) := by
  refine W.toLocalGeometry.distLeAntisymmEq h hn (le_of_mul_le_mul_left (le_of_forall_pos_le_add fun η hη => ?_) hd)
  set N := radius (W.K Z w) with hN
  have inlInr : 0 ≤ N := dist_nonneg
  have hM : 0 < 1 + C + 𝔭.depth R * N := by positivity
  obtain ⟨x, opTgt, mvP4⟩ := W.distGt Z z α γ w 𝔭 hNeA hZImpl hz h hw hL (η / (1 + C + 𝔭.depth R * N)) (by positivity)
  set ε := η / (1 + C + 𝔭.depth R * N) with hε
  have existsCongr : η = ε * (1 + C + 𝔭.depth R * N) := (div_mul_cancel₀ η hM.ne').symm
  rw [hs] at opTgt
  have evalBd := W.toLocalGeometry.subLeDist_12 h x s (W.ν 𝔭 (W.K Z w))
  rw [W.hDistEq_3 𝔭 _ h, ← hN] at evalBd
  have hEvalBoundEq := mul_le_mul_of_nonneg_left (evalBd.trans (mul_le_mul_of_nonneg_right opTgt inlInr)) hd.le
  linarith [low x, mul_le_mul_of_nonneg_left opTgt hC]
/-- 分情形证明W.ν恒等式。 -/
theorem updateEq_9 (hn : 0 < R.n) {𝔭 : valSr} (h : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) (hZImpl : R.LocMeasureCond_2 Z z)
    (hNeA : α ≠ γ) (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i)
    (htLeRk : R.logLeRk2 (z α) = R.logLeRk2 (z γ)) (hdt : 𝔭.depth R ≤ R.logLeRk2 (z γ)) {w : σ × Fin R.n → ℝ≥0}
    (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) {lowOnePt : ℕ → ℝ} (hL : R.MesUnif (𝔭.natDeg (Z α) (Z γ)) lowOnePt)
    (hIntermediateFieldMembership : R.logLeRk2 lowOnePt = R.logLeRk2 (z γ) + 𝔭.depth R) {Y : smVarieties} {y : ℕ → ℝ} (hY : R.MesUnif Y y) (hy : R.logLeRk2 y = R.logLeRk2 (z γ))
    (hF : F = Function.update (Function.update Z γ Y) α (𝔭.natDeg (Z α) (Z γ))) (hi : R.MeasureUniformOnCond_2 F)
    (hu : R.subfieldAux_2 F (Function.update (Function.update (fun δ => R.logLeRk2 (z δ)) γ (R.logLeRk2 (z γ) - 𝔭.depth R)) α
      (R.logLeRk2 (z γ) + 𝔭.depth R)))
    (hK : W.K (Function.update Z α (𝔭.natDeg (Z α) (Z γ))) w = W.K F w) :
    W.ν 𝔭 (W.K (Function.update Z α (𝔭.natDeg (Z α) (Z γ))) w) = W.ν 𝔭 (W.K Z w) := by
  set t := Function.update (Function.update (fun δ => R.logLeRk2 (z δ)) γ (R.logLeRk2 (z γ) - 𝔭.depth R)) α
    (R.logLeRk2 (z γ) + 𝔭.depth R) with ht
  let f := Function.update (Function.update z γ y) α lowOnePt
  have data : ∀ δ, R.MesUnif (F δ) (f δ) ∧ 0 ≤ t δ ∧ t δ ≤ R.logLeRk2 (f δ) := fun δ => by
    by_cases h₁ : δ = α
    · simp only [hF, ht, f, h₁, Function.update_self]
      exact ⟨hL, by linarith, hIntermediateFieldMembership.ge⟩
    · by_cases h₂ : δ = γ
      · simp only [hF, ht, f, h₂, Function.update_of_ne hNeA.symm, Function.update_self]
        exact ⟨hY, by linarith, by linarith⟩
      · simp only [hF, ht, f, Function.update_of_ne h₁, Function.update_of_ne h₂]
        exact ⟨hZImpl.addGtLog δ, (hZImpl.2.1 δ).valueNonneg_55.1, le_rfl⟩
  have evalEqZero_3 : GradedFam R F := ⟨fun δ => ⟨_, (data δ).1⟩, hi⟩
  have hC : 0 ≤ (∑ δ, t δ) * √W.toLocalGeometry.z2A :=
    mul_nonneg (Finset.sum_nonneg fun δ _ => (data δ).2.1) (Real.sqrt_nonneg _)
  rw [hK]
  refine signType2 W h hd hZImpl hNeA hz hw ⟨_, hL⟩ hK (sqEqSqDistNonnegEq W (GradedFam.famAux_2 hZImpl) evalEqZero_3 w) hC fun x => ?_
  have low := distBound_245 W hn (fun δ => (data δ).1) hi (fun δ => (data δ).2) hu w x
  rwa [ht, updateEqSum hNeA (fun δ => R.logLeRk2 (z δ)) _ _ htLeRk, ← W.sumEq_75 hn hZImpl, ← ht] at low
end APF.Ultralimits.AsymptoticsUpdate
end

/- P.M25638 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.AsymptoticsUpdate
open LocalGeometry
variable {R : UFTopUnif} {a b c : ℕ → ℕ} (W : DistGtValRingFilterDepth R a b c)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → smVarieties} {z : σ → ℕ → ℝ} {α γ : σ} {u : ℕ → ℕ}
/-- 改写后证明R.subfieldAux_2。 -/
theorem subfieldGt_3 (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ) {L Y : smVarieties} (hL : ∀ i, Loc (L i)) (hY : ∀ i, Loc (Y i))
    {p q : ℝ} (h : R.subfieldAux_2 (Sum.elim (fun _ : Unit => L) (Sum.elim (fun _ : Unit => Y) fun δ : TopGoodCutEqnData α γ => Z δ))
      (Sum.elim (fun _ => p) (Sum.elim (fun _ => q) fun δ => R.logLeRk2 (z δ)))) :
    R.subfieldAux_2 (Function.update (Function.update Z γ Y) α L)
      (Function.update (Function.update (fun δ => R.logLeRk2 (z δ)) γ q) α p) := by
  rw [← elimEqUpdate hNeA, ← elimEqUpdate hNeA]
  refine h.comp ?_ _
  rintro (_ | _ | δ)
  exacts [hL, hY, hZImpl.1 δ]
/-- 改写后证明系数恒等式。 -/
theorem finEq_4 (hn : 0 < R.n) (h : (valSr.fin u).SrLam R) (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ)
    (hP : R.IsCMCond (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : TopGoodCutEqnData α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.fin u) (W.K (Function.update Z α (Z α + coeffEqSupp u • Z γ)) w) = W.ν (.fin u) (W.K Z w) := by
  obtain ⟨hdt, htLeRk, -, hIntermediateFieldMembership⟩ := hP.logEq_32
  have hL := hP.addGtLog_3 ()
  have evalEqZero_3 := (GradedFam.famAux_2 hZImpl).mvPDvdEval hNeA (β := 1) (χ := coeffEqSupp u) (UFTopUnif.cGt 1) (by simp)
    ⟨_, by rwa [one_smul]⟩
  rw [one_smul] at evalEqZero_3
  refine updateEq_9 W hn h hP.depth hZImpl hNeA (hP.idealQuotient.mono fun _ h => h.ge) htLeRk hdt hw hL hIntermediateFieldMembership (hZImpl.addGtLog γ) rfl
    (by rw [Function.update_eq_self]; rfl) evalEqZero_3.2 ?_ rfl
  have un := subfieldGt_3 hZImpl hNeA (hL.1 ()) (hZImpl.1 γ) hP.subfieldGtElim
  rwa [Function.update_eq_self] at un
/-- 分情形证明系数恒等式。 -/
theorem infEq_3 (hn : 0 < R.n) (h : (valSr.inf u).SrLam R) (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ)
    (hP : R.IsCMCond (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : TopGoodCutEqnData α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.inf u) (W.K (Function.update Z α (coeffEqSupp u • Z α + Z γ)) w) = W.ν (.inf u) (W.K Z w) := by
  obtain ⟨hdt, htLeRk, hIntermediateFieldMembership, -⟩ := hP.logEq_32
  have hL := hP.addGtLog_2 ()
  have evalEqZero_3 : GradedFam R (Function.update (Function.update Z γ (Z α)) α (coeffEqSupp u • Z α + Z γ)) := by
    have mvP342 := ((GradedFam.famAux_2 hZImpl).comp (Equiv.swap α γ).toEmbedding).mvPDvdEval hNeA (β := 1) (χ := coeffEqSupp u)
      (UFTopUnif.cGt 1) (by simp) ⟨_, by simpa [add_comm] using hL⟩
    convert mvP342 using 1
    funext δ
    by_cases h₁ : δ = α
    · simp [h₁, add_comm]
    · by_cases h₂ : δ = γ
      · simp [h₂, hNeA.symm]
      · simp [h₁, h₂, Equiv.swap_apply_of_ne_of_ne]
  refine updateEq_9 W hn h hP.depth hZImpl hNeA (hP.idealQuotient.mono fun _ h => h.ge) htLeRk hdt hw hL hIntermediateFieldMembership (hZImpl.addGtLog α) htLeRk
    rfl evalEqZero_3.2 (subfieldGt_3 hZImpl hNeA (hL.1 ()) (hZImpl.1 α) hP.subfieldGtElim_3) ?_
  have mvPDvdEval := W.updateEq_2 _ γ α (-coeffEqSupp u) 1 w hNeA.symm evalEqZero_3.1 evalEqZero_3.2 h.2.1.exAlgClos (UFTopUnif.cGt 1)
    (h.1.mono fun i (hi : 2 ≤ u i) => by simp; omega) ⟨_, by simpa [hNeA.symm] using hZImpl.addGtLog γ⟩ fun l => (hw l).1
  refine Eq.trans (congrArg (W.K · w) ?_) mvPDvdEval
  rw [Function.update_comm hNeA, Function.update_idem]
  simp [hNeA.symm, valSr.natDeg]
end APF.Ultralimits.AsymptoticsUpdate
end

/- P.M87171 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
open LocalGeometry
/-- 由线性关系推出R.FilterLogCond等条件同时成立。 -/
private theorem logLeExp_2 {R : UFTopUnif} {u : ℕ → ℕ} {w w' : ℕ → ℝ} (hu : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i)
    (hw : R.FilterLogCond w) (hw' : R.FilterLogCond w')
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    R.FilterLogCond (fun i => w' i + 2 * Real.log (R.J i)) ∧
      R.FilterLogCond (fun i => w' i + 2 * Real.log (R.J i) + Real.log (u i)) ∧
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (w' i + 2 * Real.log (R.J i)) ≤ Real.exp (w i)) ∧
      ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (w' i) ≤ Real.exp (w i) := by
  have hJA := (UFTopUnif.tendstoFilter (R := R)).eventually_ge_atTop 1
  have logBound_33 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (R.J i) ∧ 0 ≤ Real.log (u i) :=
    hJA.mono fun i hi => ⟨Real.log_nonneg hi, Real.log_natCast_nonneg _⟩
  refine ⟨AsymptoticsUpdate.filterUpwardsHw hw hw' ?_, AsymptoticsUpdate.filterUpwardsHw hw hw' ?_, ?_, ?_⟩
  · filter_upwards [logBound_33, h2] with i h₀ h₂ using ⟨by linarith, by linarith⟩
  · filter_upwards [logBound_33, h2] with i h₀ h₂ using ⟨by linarith, by linarith⟩
  · filter_upwards [hJA, logBound_33, h2] with i h₁ h₀ h₂
    nth_rw 1 [← Real.exp_log (one_pos.trans_le h₁)]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  · filter_upwards [hJA, hu, logBound_33, h2] with i h₁ hu h₀ h₂
    rw [← Real.exp_log (one_pos.trans_le h₁), ← Real.exp_log (x := u i) (by positivity), ← Real.exp_add,
      ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
namespace DistGtValRingFilterDepth
variable {R : UFTopUnif} {a b c : ℕ → ℕ} (W : DistGtValRingFilterDepth R a b c)
/-- 由hP推出W.ν恒等式。 -/
theorem updateEq_12 (hn : 0 < R.n) {𝔭 : valSr} (h : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) {σ : Type} [Fintype σ] [DecidableEq σ]
    {Z : σ → smVarieties} {z} (hZImpl : R.LocMeasureCond_2 Z z) {α γ : σ} (hNeA : α ≠ γ)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z α i = z γ i + 2 * Real.log (R.J i) ∧
      Real.log (𝔭.u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : R.FilterLogCond fun i => z α i + Real.log (𝔭.u i)) (w : σ × Fin R.n → ℝ≥0)
    (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν 𝔭 (W.K (Function.update Z α (𝔭.natDeg (Z α) (Z γ))) w) = W.ν 𝔭 (W.K Z w) := by
  have hP := AsymptoticsUpdate.isCMCondGt hZImpl hNeA h.1 hd h1 h2
  cases 𝔭 with
  | fin u => exact AsymptoticsUpdate.finEq_4 W hn h hZImpl hNeA hP hw
  | inf u => exact AsymptoticsUpdate.infEq_3 W hn h hZImpl hNeA hP hw
/-- 逐步推得系数恒等式。 -/
private theorem finEq_6 (hn : 0 < R.n) {u : ℕ → ℕ} (h : (valSr.fin u).SrLam R) (hd : 0 < (valSr.fin u).depth R) {σ : Type}
    [Fintype σ] [DecidableEq σ] {V : σ → smVarieties} {v} (hV : R.LocMeasureCond_2 V v) {α γ ξ : σ} (hNeAux_3 : α ≠ γ) (hNeAux_15 : α ≠ ξ)
    (hNeAux_21 : ξ ≠ γ) (hξ : v ξ = fun i => v γ i + 2 * Real.log (R.J i))
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ v γ i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), v γ i + Real.log (u i) + 5 * Real.log (R.J i) ≤ v α i)
    {w : σ × Fin R.n → ℝ≥0} (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) (statement_eq_proof_type : ∀ j, w (ξ, j) = w (α, j)) :
    W.ν (.fin u) (W.K (Function.update V α (V α + coeffEqSupp u • V γ)) w) = W.ν (.fin u) (W.K V w) := by
  obtain ⟨-, hLevels_2, hLevels_5, hLevels_3⟩ := logLeExp_2 (u := u) h.1 (hV.2.1 α) (hV.2.1 γ) h2
  have hx : ∀ᶠ i in (R.U : Filter ℕ), v ξ i = v γ i + 2 * Real.log (R.J i) ∧
      Real.log (u i) + Real.log (R.J i) ≤ v γ i := h1.mono fun i hi => ⟨congrFun hξ i, hi⟩
  have hLogEq_344 : R.FilterLogCond fun i => v ξ i + Real.log (u i) := by rwa [hξ]
  have hw' : SubMem (fun j => w (ξ, j)) fun j => w (γ, j) := by simpa only [statement_eq_proof_type] using hw
  have levels : ∀ l, subMemL (fun j => w (α, j)) l ≤ subMemL (fun j => w (ξ, j)) l := fun l => by simp only [statement_eq_proof_type, le_rfl]
  have one : ∀ᶠ i in (R.U : Filter ℕ), (1 : unifOnA) i ≠ 0 := by simp
  have hUpdateEq_6 := AsymptoticsUpdate.updateAux hV hNeAux_15 (χ := -1) (by simpa [hξ] using hLevels_5)
  have hUpdateEq_7 := AsymptoticsUpdate.updateAux hV hNeAux_3 (χ := coeffEqSupp u) (by simpa using hLevels_3)
  set V₁ := Function.update V α (V α + (-1 : unifOnA) • V ξ) with hV₁
  set V₂ := Function.update V α (V α + coeffEqSupp u • V γ) with hV₂
  have size₁ : R.MesUnif ((1 : unifOnA) • V α + (-1 : unifOnA) • V ξ) (v α) := by simpa [hV₁] using hUpdateEq_6.addGtLog α
  have size₂ : R.MesUnif (V α + coeffEqSupp u • V γ) (v α) := by simpa [hV₂] using hUpdateEq_7.addGtLog α
  have evalEqZero_3 := (GradedFam.famAux_2 hUpdateEq_6).mvPDvdEval hNeAux_21 (β := 1) (χ := coeffEqSupp u) (UFTopUnif.cGt 1) one
    ⟨_, by simpa using (AsymptoticsUpdate.isCMCondGt (u := u) hUpdateEq_6 hNeAux_21 h.1 hd hx hLogEq_344).addGtLog_3 ()⟩
  rw [one_smul] at evalEqZero_3
  set V₃ := Function.update V₁ ξ (V₁ ξ + coeffEqSupp u • V₁ γ) with hV₃
  have sum : (1 : unifOnA) • V₃ α + (1 : unifOnA) • V₃ ξ = V α + coeffEqSupp u • V γ := by
    simp [hV₃, hV₁, hNeAux_15, hNeAux_15.symm, hNeAux_3.symm]
  have last : Function.update V₃ α (V α + coeffEqSupp u • V γ) = Function.update V₂ ξ (V₂ ξ + coeffEqSupp u • V₂ γ) := by
    simp [hV₃, hV₁, hV₂, hNeAux_15.symm, hNeAux_3.symm, Function.update_comm hNeAux_15]
  have hUpdateEqEq := W.updateEq_2 V α ξ 1 (-1) w hNeAux_15 (GradedFam.famAux_2 hV).1 hV.cardCompTendsto (UFTopUnif.cGt 1)
    (UFTopUnif.cGt (-1)) one ⟨_, size₁⟩ levels
  have hUpdateEqEq_2 := W.updateEq_2 V₃ α ξ 1 1 w hNeAux_15 evalEqZero_3.1 evalEqZero_3.2 (UFTopUnif.cGt 1) (UFTopUnif.cGt 1) one
    ⟨_, sum ▸ size₂⟩ levels
  rw [one_smul] at hUpdateEqEq
  rw [sum, last] at hUpdateEqEq_2
  calc W.ν (.fin u) (W.K V₂ w) = W.ν _ (W.K (Function.update V₂ ξ (V₂ ξ + coeffEqSupp u • V₂ γ)) w) :=
        (W.updateEq_12 hn h hd hUpdateEq_7 hNeAux_21 hx hLogEq_344 w hw').symm
    _ = W.ν _ (W.K V₃ w) := by rw [hUpdateEqEq_2]
    _ = W.ν _ (W.K V₁ w) := W.updateEq_12 hn h hd hUpdateEq_6 hNeAux_21 hx hLogEq_344 w hw'
    _ = W.ν _ (W.K V w) := by rw [hUpdateEqEq]
/-- 分情形证明MatIsSymmCases。 -/
theorem finUniv (hn : 0 < R.n) {u : ℕ → ℕ} (h : (valSr.fin u).SrLam R) (hd : 0 < (valSr.fin u).depth R) {w w' : ℕ → ℝ}
    (hw : R.FilterLogCond w) (hw' : R.FilterLogCond w')
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toLocalGeometry.MatIsSymmCases (.fin u) Set.univ w w' := by
  intro σ _ _ Z z α γ y hNeA hZImpl hα hγ _ hy
  subst hα hγ
  obtain ⟨realAux_15, -, -, hLevels_3⟩ := logLeExp_2 (u := u) h.1 hw hw' h2
  refine dist_le_zero.1 (W.toLocalGeometry.distLeE_2 h _ _ 0
    √(∑ j : Fin R.n, ∑ j' : Fin R.n, (y (α, j) : ℝ) * y (α, j') * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨X, -, -, hX⟩ := UFTopUnif.elimGt_3 hZImpl.1 (w := fun _ : Fin m => fun i => z γ i + 2 * Real.log (R.J i))
    fun _ => realAux_15
  have hElimGt := hX (fun δ _ x => x δ) z hZImpl
  have hUpdateEq_2 := AsymptoticsUpdate.updateAux hElimGt (α := .inl α) (γ := .inl γ) (by simpa) (χ := coeffEqSupp u) (by simpa using hLevels_3)
  set V := Sum.elim (fun δ i ω => Z δ i ω) X with hV
  set V' := Function.update V (.inl α) (V (.inl α) + coeffEqSupp u • V (.inl γ)) with hV'
  have evalEqZero_3 := GradedFam.famAux_2 hElimGt
  have instFam := GradedFam.famAux_2 hUpdateEq_2
  let A : (σ ⊕ Fin m) × Fin R.n → ℝ≥0 := fun p => Sum.elim (fun δ => y (δ, p.2)) 0 p.1
  let B : Fin m → (σ ⊕ Fin m) × Fin R.n → ℝ≥0 := fun l p => if p.1 = .inr l then y (α, p.2) else 0
  have hRangeEmbedding : ∀ p : (σ ⊕ Fin m) × Fin R.n, p.1 ∉ Set.range (Function.Embedding.inl : σ ↪ σ ⊕ Fin m) → A p = 0 := by
    rintro ⟨δ | l, j⟩ hp
    exacts [absurd ⟨δ, rfl⟩ hp, rfl]
  have restrict : V' ∘ Function.Embedding.inl = Function.update Z α (Z α + coeffEqSupp u • Z γ) :=
    Function.update_comp_eq_of_injective _ Sum.inl_injective _ _
  refine ⟨σ ⊕ Fin m, inferInstance, V', V, A, A, B, B, instFam, evalEqZero_3, W.univAux_4 hn h hd _ _ hUpdateEq_2 fun _ => trivial,
    W.univAux_4 hn h hd _ _ hElimGt fun _ => trivial, ?_, W.locLamGt V _ A evalEqZero_3.1 evalEqZero_3.2 hRangeEmbedding, fun l => ?_, fun l => ?_,
    fun l l' hl => ?_, fun l => ?_⟩
  · rw [W.locLamGt V' _ A instFam.1 instFam.2 hRangeEmbedding, restrict]
    rfl
  · rw [W.toLocalGeometry.iteEqRightIteEqLeftGt instFam (.inr l) fun j => y (α, j), W.toLocalGeometry.iteEqRightIteEqLeftGt evalEqZero_3 (.inr l) fun j => y (α, j)]
    simp [hV']
  · rw [W.toLocalGeometry.iteEqRightIteEqLeftGt instFam (.inr l) fun j => y (α, j)]
    refine Real.le_sqrt_of_sq_le (le_of_eq ?_)
    rw [MetricCone.powEqRk, W.toLocalGeometry.matrixEqMin (GradedFam.famAux_2 (hUpdateEq_2.addGtLog (.inr l))), Fintype.sum_unique]
  · refine (W.toLocalGeometry.matrixEqMin instFam _ _).trans (Finset.sum_eq_zero fun δ _ => ?_)
    by_cases hδ : δ = .inr l
    · simp [B, hδ, hl]
    · simp [B, hδ]
  · refine (dist_eq_zero.2 (finEq_6 W hn h hd hElimGt (α := .inl α) (γ := .inl γ) (ξ := .inr l) (by simpa)
      (by simp) (by simp) rfl h1 h2 ?_ fun j => ?_)).le
    · simpa [A, B] using hy
    · simp [A, B]
end DistGtValRingFilterDepth
end APF.Ultralimits
end
