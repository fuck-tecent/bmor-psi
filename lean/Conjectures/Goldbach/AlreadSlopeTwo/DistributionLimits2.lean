import Conjectures.Goldbach.AlreadSlopeTwo.DistributionLimits
import Conjectures.Goldbach.AlreadSlopeTwo.GeneralPosition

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

/-! 沿超滤子研究归一化随机变量的极限，比较概率分布和高度界。 研究模素数幂的滤过及其低层部分，比较维特坐标与格拉姆行列式。 从素数集合的最小元和对数界出发，控制约化产生的误差。 -/

section -- P.M67877
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal
namespace APF.Ultralimits.OfDiscreteIco
open ResGeo (coordIdx coordVar)
/-- 分情况证明prodMes.map的等式。 -/ theorem mes16 {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {E : MSS → ∀ α, ZMod (q α)} (h : LocU E) : prodMes.map (fun ω α => ((E ω α).val : ℤ)) = Measure.pi fun α => mesAux6 (q α) := by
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
/-- 逐步推得 ℤ, Loc F 等条件。 -/ theorem flatLeCard (hQ : ∀ b, 2 ≤ Q b) (hc : Pairwise fun b b' => Nat.Coprime (Q b) (Q b')) (idx : κ × σ ↪ ℕ) :
    ∃ F : MSS → σ → ℤ, Loc F ∧ (prodMes.map F = Measure.pi fun α => mesAux6 (∏ b with c b = detCol α, Q b : ℕ)) ∧
      ∀ b α, detCol α = c b → ∀ ω ω' : MSS, ω (coordIdx (Q b) (idx (b, α))) = ω' (coordIdx (Q b) (idx (b, α))) → F ω α ≡ F ω' α [ZMOD Q b] := by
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
  have key : ∀ ω : MSS, ((((evalLeN α).symm fun b => coordVar (Q b) (idx (b, α)) ω).val : ℤ) : ZMod (Q b)) = coordVar (Q b) (idx (b, α)) ω := fun ω => by
    have := congrFun ((evalLeN α).apply_symm_apply fun b => coordVar (Q b) (idx (b, α)) ω) ⟨b, hb.symm⟩
    exact (hrootsAux_9 _).trans this
  refine (ZMod.intCast_eq_intCast_iff _ _ _).1 ((key ω).trans (Eq.trans ?_ (key ω').symm))
  simp only [coordVar, h]
/-- 构造满足连乘积条件的 g。 -/ theorem exetaleChart {Z : σ → MSS → ℤ} (l : ∀ α, Loc (Z α)) (hQ : ∀ b, 2 ≤ Q b)
    (hc : Pairwise fun b b' => Nat.Coprime (Q b) (Q b')) (idx : κ × σ ↪ ℕ) : ∃ g : sgEquiv, ∀ b α, detCol α = c b → ∀ h : sgEquiv,
      (∀ ω, (g⁻¹ * h * g : sgEquiv).1 ω (coordIdx (Q b) (idx (b, α))) = ω (coordIdx (Q b) (idx (b, α)))) →
      prodMes.real {ω | ¬ Z α ω ≡ moveVar h (Z α) ω [ZMOD Q b]} ≤ 2 * fderivEqAdd (prodMes.map fun ω α => Z α ω % (∏ b with c b = detCol α, Q b : ℕ))
          (Measure.pi fun α => mesAux6 (∏ b with c b = detCol α, Q b : ℕ)) := by
  obtain ⟨F, lF, hF, hres⟩ := flatLeCard detCol c hQ hc idx
  have loc68 : Loc fun ω α => Z α ω % (∏ b with c b = detCol α, Q b : ℕ) := (ResGeo.Loc.prodSubms l).comp fun x α => x α % (∏ b with c b = detCol α, Q b : ℕ)
  obtain ⟨g, hg⟩ := realBd2 lF loc68
  rw [hF, absMesEq] at hg
  refine ⟨g, fun b α hb h hh => ?_⟩
  set suppLeLog : MSS → Prop := fun ω => moveVar g F ω ≠ fun α => Z α ω % (∏ b with c b = detCol α, Q b : ℕ) with hUnivGtGood
  have hLocEq_21 : Loc suppLeLog := ((lF.locA g).evalEqZero loc68).comp fun v => v.1 ≠ v.2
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

section -- P.M40987
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
namespace UFTopUnif
open IdxDiscrete OfDiscreteIco
variable {R : UFTopUnif} {κ τ : Type} [Fintype κ] [Fintype τ]
/-- 将 hElimGt、idealQuotient 等组织成一组数据。 -/
structure IsCMCond (R : UFTopUnif) (X Y : κ → smVarieties) (W : τ → smVarieties) (x y : ℕ → ℝ) (w : τ → ℕ → ℝ) (u : ℕ → ℕ) : Prop where
  hElimGt : R.LocMeasureCond_2 (Sum.elim X (Sum.elim Y W)) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w))
  idealQuotient : ∀ᶠ i in (R.U : Filter ℕ), x i = y i + 2 * Real.log (R.J i)
  hLogBound_4 : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i ∧ Real.log (u i) + Real.log (R.J i) ≤ y i
  depth : 0 < R.logLeRk2 fun i => Real.log (u i)
  transLt : R.FilterLogCond y
  size : R.FilterLogCond fun i => x i + Real.log (u i)
variable {X Y : κ → smVarieties} {W : τ → smVarieties} {x y w u}
/-- 用线性估计证明对数的等式。 -/ private theorem IsCMCond.tendstoGtLog_27 (h : R.IsCMCond X Y W x y w u) : Tendsto (fun i => Real.log (u i) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.logLeRk2 fun i => Real.log (u i))) := by
  obtain ⟨c, -, hc⟩ := h.transLt.2
  refine (FilterExp2.filterGtLog ⟨c, ?_⟩).1
  filter_upwards [hc, h.hLogBound_4, oneLeLog_13] with i hc hu hJA
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu.1.trans_lt' two_pos
  rw [Int.cast_natCast, Nat.abs_cast, ← Real.log_le_iff_le_exp hu0]
  linarith [hu.2]
/-- 改写后证明极限的等式。 -/ private theorem IsCMCond.tendstoGtFilter_5 (h : R.IsCMCond X Y W x y w u) :
    Tendsto (fun i => x i / R.J i) (R.U : Filter ℕ) (𝓝 (R.logLeRk2 y)) := by
  have := h.transLt.tendstoGtTop5.add (tendstoGtLog_8.const_mul 2)
  rw [mul_zero, add_zero] at this
  refine this.congr' (h.idealQuotient.mono fun i hi => ?_)
  simp only [hi, add_div, mul_div_assoc]
/-- 化简后得到对数的等式。 -/ private theorem IsCMCond.tendstoGtLog_20 (h : R.IsCMCond X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t + R.logLeRk2 fun i => Real.log (u i))) := by
  simpa only [add_div] using hz.add h.tendstoGtLog_27
/-- 化简后得到对数的等式。 -/ private theorem IsCMCond.tendstoGtLog_21 (h : R.IsCMCond X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t - R.logLeRk2 fun i => Real.log (u i))) := by
  simpa only [sub_div] using hz.sub h.tendstoGtLog_27
/-- 用线性估计证明 1 ≤ u i 等条件。 -/ private theorem IsCMCond.oneLeExp_8 (h : R.IsCMCond X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (y i) ∧ R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i) := by
  filter_upwards [h.idealQuotient, h.hLogBound_4, oneLeLog_13, valuePos_18] with i hx hu hl hJA
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu.1.trans_lt' two_pos
  have hlu := Real.log_natCast_nonneg (u i)
  rw [Nat.cast_one, one_mul, ← Real.exp_log hu0, ← Real.exp_log hJA, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Real.exp_le_exp]
  exact ⟨by omega, by linarith [hu.2], by linarith⟩
/-- 用线性估计证明 1 ≤ u i 等条件。 -/ private theorem IsCMCond.oneLeExp_4 (h : R.IsCMCond X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (x i) ∧ R.J i * ((1 : ℕ) * Real.exp (x i)) ≤ u i * Real.exp (y i) := by
  have h3 := tendstoGtLog_8 (R := R).const_mul 3
  rw [mul_zero] at h3
  filter_upwards [h.idealQuotient, h.hLogBound_4, oneLeLog_13, valuePos_18, h3.eventually_lt h.tendstoGtLog_27 h.depth]
    with i hx hu hl hJA hd
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu.1.trans_lt' two_pos
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hJA] at hd
  rw [Nat.cast_one, one_mul, ← Real.exp_log hu0, ← Real.exp_log hJA, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Real.exp_le_exp]
  exact ⟨by omega, by linarith [hu.2], by linarith⟩
/-- 逐步推得对数的等式。 -/ private theorem IsCMCond.logGt_2 (h : R.IsCMCond X Y W x y w u) : R.FilterLogCond fun i => y i + Real.log (u i) := by
  obtain ⟨c, hc, hx⟩ := h.size.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [h.transLt.1] with i hi using hi.trans (le_add_of_nonneg_right (Real.log_natCast_nonneg _))
  · filter_upwards [hx, h.idealQuotient, oneLeLog_13] with i h₁ h₂ h₃
    linarith
/-- 逐点验证 coeffEqSupp (fun _ => 1) • Z = Z。 -/ private theorem zEq_49 (Z : smVarieties) : coeffEqSupp (fun _ => 1) • Z = Z := by
  funext i ω
  simp
/-- 改写后证明对数的等式。 -/ theorem IsCMCond.addGtLog_3 (h : R.IsCMCond X Y W x y w u) (k : κ) :
    R.MesUnif (X k + coeffEqSupp u • Y k) fun i => y i + Real.log (u i) := by
  have := addGtLog_4 h.hElimGt (α := .inr (.inl k)) (γ := .inl k) (by simp) (a := fun _ => 1)
    (Eventually.of_forall fun i => Nat.coprime_one_left (u i)) h.oneLeExp_4 h.logGt_2
  rwa [zEq_49, add_comm] at this
/-- 改写后证明对数的等式。 -/ theorem IsCMCond.addGtLog_2 (h : R.IsCMCond X Y W x y w u) (k : κ) :
    R.MesUnif (coeffEqSupp u • X k + Y k) fun i => x i + Real.log (u i) := by
  have := addGtLog_4 h.hElimGt (α := .inl k) (γ := .inr (.inl k)) (by simp) (a := fun _ => 1)
    (Eventually.of_forall fun i => Nat.coprime_one_left (u i)) h.oneLeExp_8 h.size
  rwa [zEq_49] at this
/-- 用线性估计证明对数的比较关系。 -/
theorem IsCMCond.logEq_32 (h : R.IsCMCond X Y W x y w u) : R.logLeRk2 (fun i => Real.log (u i)) ≤ R.logLeRk2 y ∧ R.logLeRk2 x = R.logLeRk2 y ∧
    R.logLeRk2 (fun i => x i + Real.log (u i)) = R.logLeRk2 y + R.logLeRk2 (fun i => Real.log (u i)) ∧
    R.logLeRk2 (fun i => y i + Real.log (u i)) = R.logLeRk2 y + R.logLeRk2 fun i => Real.log (u i) := by
  refine ⟨le_of_tendsto_of_tendsto h.tendstoGtLog_27 h.transLt.tendstoGtTop5 ?_, limsupReal h.tendstoGtFilter_5,
    limsupReal (h.tendstoGtLog_20 h.tendstoGtFilter_5), limsupReal (h.tendstoGtLog_20 h.transLt.tendstoGtTop5)⟩
  filter_upwards [h.hLogBound_4, oneLeLog_13, valuePos_18] with i hu hl hJA
  exact div_le_div_of_nonneg_right (by linarith [hu.2]) hJA.le
/-- 逐点验证对数的等式。 -/ theorem IsCMCond.subfieldGtElim (h : R.IsCMCond X Y W x y w u) :
    R.subfieldAux_2 (Sum.elim (fun k => X k + coeffEqSupp u • Y k) (Sum.elim Y W))
      (Sum.elim (fun _ => R.logLeRk2 y + R.logLeRk2 fun i => Real.log (u i))
        (Sum.elim (fun _ => R.logLeRk2 y - R.logLeRk2 fun i => Real.log (u i)) fun β => R.logLeRk2 (w β))) := by
  have hswap : R.LocMeasureCond_2 (Sum.elim Y (Sum.elim X W)) (Sum.elim (fun _ => y) (Sum.elim (fun _ => x) w)) := by
    let e : κ ⊕ κ ⊕ τ → κ ⊕ κ ⊕ τ := Sum.elim (fun k => .inr (.inl k)) (Sum.elim .inl fun β => .inr (.inr β))
    have he : Function.Involutive e := by rintro (k | k | β) <;> rfl
    convert h.hElimGt.comp ⟨e, he.injective⟩ using 1 <;> funext s <;> rcases s with k | k | β <;> rfl
  simpa only [add_comm (X _)] using
    subfieldGtElim_2 hswap h.oneLeExp_4 (h.tendstoGtLog_20 h.transLt.tendstoGtTop5) (h.tendstoGtLog_21 h.tendstoGtFilter_5)
/-- 证明对数的等式。 -/ theorem IsCMCond.subfieldGtElim_3 (h : R.IsCMCond X Y W x y w u) :
    R.subfieldAux_2 (Sum.elim (fun k => coeffEqSupp u • X k + Y k) (Sum.elim X W))
      (Sum.elim (fun _ => R.logLeRk2 y + R.logLeRk2 fun i => Real.log (u i))
        (Sum.elim (fun _ => R.logLeRk2 y - R.logLeRk2 fun i => Real.log (u i)) fun β => R.logLeRk2 (w β))) :=
  subfieldGtElim_2 h.hElimGt h.oneLeExp_8 (h.tendstoGtLog_20 h.tendstoGtFilter_5) (h.tendstoGtLog_21 h.transLt.tendstoGtTop5)
/-- 证明与H有关的存在性结论。 -/
theorem existsProjectiveVarietiesReal_2 {σ ι : Type} [Fintype σ] [DecidableEq κ] [DecidableEq ι] {Z : σ → smVarieties} (l : ∀ α i, Loc (Z α i))
    (detCol : σ → ι) (c : κ → ι) (Q : κ → ℕ → ℕ) (hQ : ∀ᶠ i in (R.U : Filter ℕ), (∀ b, 2 ≤ Q b i) ∧ Pairwise fun b b' => Nat.Coprime (Q b i) (Q b' i))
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

section -- P.M93897
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.AsymptoticsUpdateTheory
variable {R : UFTopUnif} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → smVarieties} {z : σ → ℕ → ℝ} {α γ : σ}
/-- 以 {δ // δ ≠ α ∧ δ ≠ γ} 定义此量。 -/ abbrev TopGoodCutEqnData (α γ : σ) : Type := {δ // δ ≠ α ∧ δ ≠ γ}
/-- 根据条件分段定义 split。 -/ def split (hNeA : α ≠ γ) : Unit ⊕ Unit ⊕ TopGoodCutEqnData α γ ≃ σ where
  toFun := Sum.elim (fun _ => α) (Sum.elim (fun _ => γ) Subtype.val)
  invFun δ := if h : δ = α then .inl () else if h' : δ = γ then .inr (.inl ()) else .inr (.inr ⟨δ, h, h'⟩)
  left_inv := by
    rintro (_ | _ | ⟨δ, h, h'⟩) <;> simp [*, hNeA.symm]
  right_inv δ := by
    by_cases h : δ = α
    · simp [h]
    · by_cases h' : δ = γ <;> simp [h, h', hNeA.symm]
omit [Fintype σ] in
/-- 逐点验证Sum.elim的等式。 -/ theorem elimEqUpdate {β : Type} (hNeA : α ≠ γ) (p q : β) (f : σ → β) :
    Sum.elim (fun _ => p) (Sum.elim (fun _ => q) fun δ : TopGoodCutEqnData α γ => f δ) ∘ (split hNeA).symm.toEmbedding =
      Function.update (Function.update f γ q) α p := by
  funext δ
  obtain ⟨s, rfl⟩ := (split hNeA).surjective δ
  rw [Function.comp_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
  rcases s with _ | _ | ⟨δ, h, h'⟩ <;> simp [split, *, hNeA.symm]
/-- 分情况证明左端表达式等于 ∑ δ, m δ * s δ + d * (m α - m γ)。 -/ theorem updateEqSum (hNeA : α ≠ γ) (s m : σ → ℝ) (d : ℝ) (hs : s α = s γ) :
    ∑ δ, Function.update (Function.update s γ (s γ - d)) α (s γ + d) δ * m δ = ∑ δ, m δ * s δ + d * (m α - m γ) := by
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
/-- 逐点验证R.IsCMCond的等式。 -/ theorem isCMCondGt (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ) {u : ℕ → ℕ} (hu : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i)
    (hd : 0 < R.logLeRk2 fun i => Real.log (u i))
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z α i = z γ i + 2 * Real.log (R.J i) ∧ Real.log (u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : R.FilterLogCond fun i => z α i + Real.log (u i)) :
    R.IsCMCond (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : TopGoodCutEqnData α γ => Z δ) (z α) (z γ) (fun δ => z δ) u := by
  refine ⟨?_, h1.mono fun _ h => h.1, hu.and (h1.mono fun _ h => h.2), hd, hZImpl.2.1 γ, h2⟩
  convert hZImpl.comp (split hNeA).toEmbedding using 1 <;> funext s <;> rcases s with _ | _ | _ <;> rfl
/-- 逐步推得 R.FilterLogCond y。 -/ theorem filterUpwardsHw {w w' y : ℕ → ℝ} (hw : R.FilterLogCond w) (hw' : R.FilterLogCond w')
    (h : ∀ᶠ i in (R.U : Filter ℕ), w' i ≤ y i ∧ y i ≤ w i) : R.FilterLogCond y := by
  obtain ⟨c, hc, hwc⟩ := hw.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [hw'.1, h] with i h₀ h₁ using h₀.trans h₁.1
  · filter_upwards [hwc, h] with i h₀ h₁ using h₁.2.trans h₀
/-- 用反证法证明关于和的断言。 -/ theorem updateAux (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ) {χ : unifOnA}
    (hχ : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(χ i : ℝ)| * Real.exp (z γ i) ≤ Real.exp (z α i)) : R.LocMeasureCond_2 (Function.update Z α (Z α + χ • Z γ)) z := by
  refine (UFTopUnif.updateGt_3 hZImpl α (fun i x => χ i * x γ) (fun i x y h => congrArg _ (h γ hNeA.symm)) ⟨1, ?_⟩).1
  refine UFTopUnif.FilterRealCond.mono' (hZImpl.addGtLog γ).finEqRk (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hχ, IdxDiscrete.valuePos_18] with i hi hJA
  refine measureReal_mono fun ω hω => ?_
  by_contra small
  rw [Set.mem_ofPred_eq, not_lt] at small
  rw [Set.mem_ofPred_eq, one_mul, div_lt_iff₀ hJA, Int.cast_mul, abs_mul] at hω
  have := mul_le_mul_of_nonneg_left small (mul_nonneg hJA.le (abs_nonneg (χ i : ℝ)))
  linarith
end APF.Ultralimits.AsymptoticsUpdateTheory
end

section -- P.M13140
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal
namespace APF.Ultralimits.DepthAsymptoticsTheory
open ResGeo (coordIdx coordVar)
open OfDiscreteIco
variable {κ σ : Type} [Fintype κ] [Fintype σ] {Q : κ → σ → ℕ}
/-- 逐步推得 ℤ, Loc F 等条件。 -/ theorem flatLeCard (hQ : ∀ b α, 2 ≤ Q b α) (hc : ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α) (Q b' α))
    (idx : κ × σ ↪ ℕ) : ∃ F : MSS → σ → ℤ, Loc F ∧ (prodMes.map F = Measure.pi fun α => mesAux6 (∏ b, Q b α : ℕ)) ∧
      ∀ b α, ∀ ω ω' : MSS, ω (coordIdx (Q b α) (idx (b, α))) = ω' (coordIdx (Q b α) (idx (b, α))) → F ω α ≡ F ω' α [ZMOD Q b α] := by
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
  have key : ∀ ω : MSS, ((((evalLeN α).symm fun b => coordVar (Q b α) (idx (b, α)) ω).val : ℤ) : ZMod (Q b α)) = coordVar (Q b α) (idx (b, α)) ω := fun ω => by
    have := congrFun ((evalLeN α).apply_symm_apply fun b => coordVar (Q b α) (idx (b, α)) ω) b
    exact (hrootsAux_9 _).trans this
  refine (ZMod.intCast_eq_intCast_iff _ _ _).1 ((key ω).trans (Eq.trans ?_ (key ω').symm))
  simp only [coordVar, h]
/-- 构造满足连乘积条件的 g。 -/ theorem exetaleChart {Z : σ → MSS → ℤ} (l : ∀ α, Loc (Z α)) (hQ : ∀ b α, 2 ≤ Q b α)
    (hc : ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α) (Q b' α)) (idx : κ × σ ↪ ℕ) : ∃ g : sgEquiv, ∀ b α, ∀ h : sgEquiv,
      (∀ ω, (g⁻¹ * h * g : sgEquiv).1 ω (coordIdx (Q b α) (idx (b, α))) = ω (coordIdx (Q b α) (idx (b, α)))) →
      prodMes.real {ω | ¬ Z α ω ≡ moveVar h (Z α) ω [ZMOD Q b α]} ≤
        2 * fderivEqAdd (prodMes.map fun ω α => Z α ω % (∏ b, Q b α : ℕ)) (Measure.pi fun α => mesAux6 (∏ b, Q b α : ℕ)) := by
  obtain ⟨F, lF, hF, hres⟩ := flatLeCard hQ hc idx
  have loc68 : Loc fun ω α => Z α ω % (∏ b, Q b α : ℕ) := (ResGeo.Loc.prodSubms l).comp fun x α => x α % (∏ b, Q b α : ℕ)
  obtain ⟨g, hg⟩ := realBd2 lF loc68
  rw [hF, absMesEq] at hg
  refine ⟨g, fun b α h hh => ?_⟩
  set suppLeLog : MSS → Prop := fun ω => moveVar g F ω ≠ fun α => Z α ω % (∏ b, Q b α : ℕ) with hUnivGtGood
  have hLocEq_21 : Loc suppLeLog := ((lF.locA g).evalEqZero loc68).comp fun v => v.1 ≠ v.2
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
/-- 证明与H有关的存在性结论。 -/ theorem projectiveVarietiesMemReal {R : UFTopUnif} {Z : σ → smVarieties} (l : ∀ α i, Loc (Z α i)) (Q : κ → σ → ℕ → ℕ)
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), (∀ b α, 2 ≤ Q b α i) ∧ ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α i) (Q b' α i))
    (hu : R.MeasureUniformOnCond_3 Z fun α i => ∏ b, Q b α i) :
    ∃ H : κ → Set ProjVarsAux, UFTopUnif.ProjectiveVarietiesPairwiseCond H ∧ ∀ b, ∀ g ∈ H b, ∀ α, R.RealZMODCond (Q b α) (Z α) (g • Z α) := by
  classical
  obtain ⟨idx⟩ := nonempty_embedding_nat (κ × σ)
  let I : κ → ℕ → Finset MAI := fun b i => Finset.univ.image fun α => coordIdx (Q b α i) (idx (b, α))
  choose! g hg using fun i (hi : (∀ b α, 2 ≤ Q b α i) ∧ ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α i) (Q b' α i)) =>
    exetaleChart (Q := fun b α => Q b α i) (fun α => l α i) hi.1 hi.2 idx
  refine ⟨_, ⟨g, I, fun i b b' hb => ?_, fun _ => rfl⟩, fun b h hh α => ?_⟩
  · refine Finset.disjoint_left.2 fun m hm hm' => ?_
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨α', -, e⟩ := Finset.mem_image.1 hm'
    exact hb (congrArg Prod.fst (idx.injective (congrArg Prod.snd e))).symm
  · refine (UFTopUnif.FilterRealCond.algMapA6 hu 2).mono' (Eventually.of_forall fun _ => measureReal_nonneg)
      (hQ.mono fun i hi => ?_)
    exact hg i hi b α (h i) fun ω => hh i ω _ (Finset.mem_image_of_mem _ (Finset.mem_univ α))
end APF.Ultralimits.DepthAsymptoticsTheory
end

section -- P.M36651
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.AsymptoticsIsLittleOLogIdAtTopTheory
open UFTopUnif
variable {R : UFTopUnif}
/-- 证明对数的等式。 -/ theorem tendstoGtLog_16 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendstoFilter
/-- 清除分母后证明对数的等式。 -/ theorem tendstoGtLog_18 (s k : ℝ) :
    Tendsto (fun i => (s * R.J i + k * Real.log (R.J i)) / R.J i) (R.U : Filter ℕ) (𝓝 s) := by
  have h := (tendstoGtLog_16 (R := R).const_mul k).const_add s
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [IdxDiscrete.valuePos_18] with i hJA
  field_simp
variable {A B : smVarieties} {x y : ℕ → ℝ}
end APF.Ultralimits.AsymptoticsIsLittleOLogIdAtTopTheory
end

section -- P.M04441
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.OptionMap
open UFTopUnif LimitGeometry MeasureRealNonnegMeasureRealMonoTheory L2
variable {R : UFTopUnif} {W : LimitGeometry R} {w : ℕ → Fin R.n → ℝ≥0}
/-- 用归纳法证明关于乘方的断言。 -/ theorem finInf_2 (hw : ∀ i, SubMem (w (i + 1)) (w i)) {σ : Type} [Fintype σ] [DecidableEq σ] {𝔭 : valSr}
    {s : σ → ℕ → ℝ} {a : σ × Fin R.n → ℝ≥0} {𝔖 r z} (hl : W.DepLamCond 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = w (r - k)) (k : ℕ) (hk : k < r) :
    DifferentiableIcc W 𝔭 s a (e 0) (e (k + 1)) (𝔭.finInf ^ (k + 1)) ∧ DifferentiableIcc W 𝔭 s a (e 0) (e (k + 1)) (-𝔭.finInf ^ (k + 1)) := by
  have step : ∀ k < r, DifferentiableIcc W 𝔭 s a (e k) (e (k + 1)) 𝔭.finInf ∧ DifferentiableIcc W 𝔭 s a (e k) (e (k + 1)) (-𝔭.finInf) := by
    intro k hk
    refine finInf_3 hs (he _ _ k.lt_succ_self hk) ?_ ?_ ?_
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).1
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).2
    · rw [ha k hk.le, ha _ hk, show r - k = r - (k + 1) + 1 by omega]
      exact hw _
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
/-- 以 w (![r, 0] p.1) p.2 定义此量。 -/ def ofDiscreteAux {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) (p : Fin 2 × Fin n) : ℝ≥0 := w (![r, 0] p.1) p.2
/-- 根据条件分段定义 boundedLevelIndex。 -/ private def boundedLevelIndex {m : ℕ} (r : ℕ) (l : Fin m) (k : ℕ) : Fin 2 ⊕ Fin m × Fin r :=
  if k = 0 then .inl 0 else if h : k < r then .inr (l, ⟨k, h⟩) else .inl 1
/-- 根据条件分段定义 elimAux_66。 -/ private def elimAux_66 {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) {m : ℕ} (l : Fin m)
    (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 := p.1.elim 0 fun q => if q.1 = l then w (r - q.2) p.2 else 0
/-- 给出 elimAux_56 的逐点定义。 -/ private def elimAux_56 {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r m : ℕ) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim (fun α => ofDiscreteAux w r (α, p.2)) 0
/-- 以 Sum.elim ![z 0, z r] fun q => z q.2 定义此量。 -/ private def sqrtBd (z : ℕ → ℕ → ℝ) (r m : ℕ) : Fin 2 ⊕ Fin m × Fin r → ℕ → ℝ :=
  Sum.elim ![z 0, z r] fun q => z q.2
/-- 证明 sqrtBd z r m δ ∈ 𝔖。 -/ private theorem sqrtBoundMembership {𝔭 : valSr} {𝔖 r z} (hl : W.DepLamCond 𝔭 𝔖 r z) (m : ℕ) : ∀ δ, sqrtBd z r m δ ∈ 𝔖 := by
  rintro (α | q)
  · fin_cases α
    exacts [(hl.1 0 r.zero_le).1, (hl.1 r le_rfl).1]
  · exact (hl.1 _ q.2.2.le).1
/-- 分情况证明关于乘方的断言。 -/ private theorem sqrtBoundElim (hw : ∀ i, SubMem (w (i + 1)) (w i)) {𝔭 : valSr} {𝔖 r z} (hr : 0 < r)
    (hl : W.DepLamCond 𝔭 𝔖 r z) {m : ℕ} (l : Fin m) :
    DifferentiableIcc W 𝔭 (sqrtBd z r m) (elimAux_56 w r m + elimAux_66 w r l) (.inl 0) (.inl 1) (𝔭.finInf ^ r) := by
  have h := finInf_2 hw (a := elimAux_56 w r m + elimAux_66 w r l) hl (sqrtBoundMembership hl m) (boundedLevelIndex r l) ?_ ?_ ?_
    (r - 1) (by omega)
  · rw [Nat.sub_add_cancel hr] at h
    simpa only [boundedLevelIndex, ite_true, hr.ne', ite_false, lt_irrefl, dite_false] using h.1
  · intro k k' hk hk'
    unfold boundedLevelIndex
    split_ifs <;> first | omega | simp [hk.ne]
  · intro k hk
    unfold boundedLevelIndex
    split_ifs with h₀ h₁
    · rw [h₀]
      rfl
    · rfl
    · rw [show k = r by omega]
      rfl
  · intro k hk
    funext j
    unfold boundedLevelIndex
    split_ifs with h₀ h₁
    · simp [elimAux_56, elimAux_66, ofDiscreteAux, h₀]
    · simp [elimAux_56, elimAux_66]
    · simp [elimAux_56, elimAux_66, ofDiscreteAux, show k = r by omega]
/-- 分情况证明和式的等式。 -/ private theorem elimEqMin_2 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → smVarieties} (h : FamA R Z) (l l' : Fin m) :
    matA (W.K Z (elimAux_66 w r l)) (W.K Z (elimAux_66 w r l')) = if l = l' then ∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.matrixEqMin h, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_eq_single l (fun l'' _ hNeA => by simp [elimAux_66, hNeA]) (by simp)]
  split_ifs with hl <;> simp [elimAux_66, hl]
/-- 求出 W.K Z (elimAux_56 w r m) 的等价表达式。 -/ private theorem elimEqInl_2 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → smVarieties} (h : FamA R Z) :
    W.K Z (elimAux_56 w r m) = W.K (Z ∘ .inl) (ofDiscreteAux w r) :=
  W.locLamGt Z Function.Embedding.inl _ h.1 h.2 (by rintro ⟨α | q, j⟩ hp <;> simp_all [elimAux_56])
/-- 逐点验证乘方的等式。 -/
theorem finInfEq (hw : ∀ i, SubMem (w (i + 1)) (w i)) {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) {𝔖} (hc : W.RangeValSubringCond 𝔭 𝔖) {r z}
    (hr : 0 < r) (hl : W.DepLamCond 𝔭 𝔖 r z) {Z Y : smVarieties} (h : R.LocMeasureCond_2 ![Z, Y] ![z 0, z r]) :
    R.LocMeasureCond_2 ![Z + (𝔭.finInf ^ r) • Y, Y] ![z 0, z r] ∧
    W.ν 𝔭 (W.K ![Z, Y] (ofDiscreteAux w r)) = W.ν 𝔭 (W.K ![Z + (𝔭.finInf ^ r) • Y, Y] (ofDiscreteAux w r)) := by
  have exMatDiagonal : ∀ m : ℕ, ∃ V : Fin m × Fin r → smVarieties, R.LocMeasureCond_2 (Sum.elim ![Z, Y] V) (sqrtBd z r m) := fun m => by
    obtain ⟨V, -, -, hV⟩ := elimGt_3 h.1 (w := fun q : Fin m × Fin r => z q.2) fun q => (hl.1 _ q.2.2.le).2
    exact ⟨V, hV (fun α _ x => x α) _ h⟩
  have dualNum2 : ∀ {m : ℕ} (V : Fin m × Fin r → smVarieties),
      mvPDvdEval (.inl 0) (.inl 1) (𝔭.finInf ^ r) (Sum.elim ![Z, Y] V) ∘ .inl = ![Z + (𝔭.finInf ^ r) • Y, Y] := fun V => by
    funext α
    fin_cases α <;> rfl
  constructor
  · obtain ⟨V, hV⟩ := exMatDiagonal 1
    exact dualNum2 V ▸ (sqrtBoundElim hw hr hl 0 _ hV).1.comp Function.Embedding.inl
  refine dist_le_zero.1 (W.distLeE_2 hWeightedHomogComponent _ _ 0 √(∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
    (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨V, hV⟩ := exMatDiagonal (m + 1)
  have hV' := (sqrtBoundElim hw hr hl 0 _ hV).1
  have hF := FamA.famAux_2 hV
  have hF' := FamA.famAux_2 hV'
  refine ⟨_, inferInstance, _, _, elimAux_56 w r (m + 1), elimAux_56 w r (m + 1), fun l => elimAux_66 w r l.succ,
    fun l => elimAux_66 w r l.succ, hF, hF', hc _ _ hV (sqrtBoundMembership hl _), hc _ _ hV' (sqrtBoundMembership hl _),
    elimEqInl_2 hF, by rw [elimEqInl_2 hF', dualNum2], fun l => W.embeddingSubtypeEq hF hF' _ ?_, fun l => ?_, fun l l' hNeA => ?_, fun l => ?_⟩
  · rintro (α | q) ⟨j, hj⟩
    · exact absurd rfl hj
    · simp [mvPDvdEval]
  · refine Real.le_sqrt_of_sq_le ?_
    rw [MetricCone.powEqRk, elimEqMin_2 hF, ite_eq_left rfl]
  · exact (elimEqMin_2 hF _ _).trans (ite_eq_right fun e => hNeA (Fin.succ_injective _ e))
  · rw [(sqrtBoundElim hw hr hl l.succ _ hV).2, dist_self]
/-- 改写后证明 R.ProdRealCond Z fun _ : Unit => Y。 -/ theorem yGt {Z Y : smVarieties} (hZImpl : ∀ i, Loc (Z i)) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i)))) :
    R.ProdRealCond Z fun _ : Unit => Y := by
  refine hi.mono (fun _ => valNonneg27 _ _) fun i => ?_
  have := ciSupLeApplyLe (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i)))
    (Prod.map id fun y (_ : Unit) => y)
  rwa [Measure.map_map Measurable.of_discrete ((msA (hZImpl i)).prodMk (msA (hY i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id, Measure.map_map Measurable.of_discrete (msA (hY i))] at this
/-- 逐点验证 R.LocMeasureCond_2 ![X, Y] ![x, y]。 -/ theorem optionFinCases {X Y : smVarieties} {x y} (hX : R.MesUnif X x) (hY : R.MesUnif Y y)
    (h : R.ProdRealCond Y fun _ : Unit => X) : R.LocMeasureCond_2 ![X, Y] ![x, y] := by
  have := (LocMeasureCond_2.option hX hY h).comp ⟨![some (), none], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl
end APF.Ultralimits.OptionMap
end

section -- P.M84580
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
open UFTopUnif ProbabilityTheoryMeasurableIdTheory
/-- 证明 inlEqOne n r 非负。 -/ private theorem valueNonneg_78 (n r : ℕ) : 0 ≤ inlEqOne n r := Real.sqrt_nonneg _
/-- 求出 (inlEqOne n r * r) ^ 2 的等价表达式。 -/ private theorem powEq_253 (n : ℕ) {r : ℕ} (hr : 0 < r) : (inlEqOne n r * r) ^ 2 = 32 * n * r + 64 * n ^ 2 := by
  have : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [mul_pow, inlEqOne, Real.sq_sqrt (by positivity)]
  field_simp
/-- 用多项式估计证明 inlEqOne n r ≤ depthAux_6 n r。 -/ private theorem valueNonnegLeSqrtOfSqLeLe (n r : ℕ) : inlEqOne n r ≤ depthAux_6 n r := by
  have h0 := valueNonneg_78 n r
  have h : inlEqOne n r ≤ √(8 * inlEqOne n r + 4 * inlEqOne n r ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [depthAux_6]
  linarith
namespace LimitGeometry
variable {R : UFTopUnif} (W : LimitGeometry R)
/-- 证明 W.z2A 非负。 -/ private theorem valueNonneg_79 : 0 ≤ W.z2A := mul_nonneg R.n.cast_nonneg W.hValuePos_7.le
/-- 逐点验证距离的比较关系。 -/
theorem distLePow_36 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) {𝔖} (hc : W.RangeValSubringCond 𝔭 𝔖) {r z} (hl : W.DepLamCond 𝔭 𝔖 r z) {X L Y V : smVarieties}
    {realAux_2 lowOnePt} (hX : R.MesUnif X realAux_2) (hL : R.MesUnif L lowOnePt) (hX' : realAux_2 ∈ 𝔖) (hL' : lowOnePt ∈ 𝔖) (hY : ∀ i, Loc (Y i))
    {β : unifOnA} (hβ : R.FilterExp2 β) (filter54 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0)
    (hLe : R.RealCond_2 L (β • X + (𝔭.finInf ^ r) • Y)) (hb : R.BelowA Y fun i => Real.exp (z r i) / R.J i)
    (hbig : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |β i| * Real.exp (realAux_2 i) ≤ Real.exp (z 0 i))
    (hV : R.MesUnif V (z 0)) (hi : ∀ i, ProbabilityTheory.IndepFun (V i) (fun ω => (X i ω, L i ω, Y i ω)) prodMes) :
    dist (W.ν 𝔭 (W.ζ r X)) (W.ν 𝔭 (W.ζ r L)) ^ 2 ≤ (32 * R.n * r + 64 * R.n ^ 2) * W.z2A + 8 * r * W.contEqFderiv 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
  have d : ValSubringLocLocXData R 𝔭 r z X L Y realAux_2 lowOnePt β := ⟨hX, hL, hY, hβ, filter54, hLe, hb, hbig⟩
  have hi' : R.ProdRealCond V ![X, L, Y] := zeroGtCongr (hV.1 ()) d.detLog fun i => by
    convert (hi i).comp (ψ := fun c : ℤ × ℤ × ℤ => ![c.1, c.2.1, c.2.2]) measurable_id Measurable.of_discrete using 1
    · rfl
    · funext ω α
      fin_cases α <;> rfl
  have h0 : 0 ≤ (32 * R.n * r + 64 * R.n ^ 2) * W.z2A + 8 * r * W.contEqFderiv 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
    have := W.valueNonneg_79
    have := W.valueNonneg_101 hWeightedHomogComponent (W.ζ 1 V) (W.ζ r (V + β • X))
    positivity
  refine (Real.le_sqrt dist_nonneg h0).1 (distLeE_5 W hWeightedHomogComponent hc hX hL hX' hL' hY (hV.2.1 ()) (hl.1 0 r.zero_le).1 r
    fun V' hV' hi'' => Real.le_sqrt_of_sq_le ?_)
  rw [← addEq_218 W hWeightedHomogComponent (X := X) (measureRealNonneg hV d.detLog hi' 0 hX) (measureRealNonneg hV' d.detLog hi'' 0 hX)
    (d.detLogBelow hV hi').1]
  exact d.polyE2 W hWeightedHomogComponent hc hl hV' hi''
/-- 规定对数所需满足的全称条件。 -/ def TowerConstsAux (R : UFTopUnif) (𝔖 : Set (ℕ → ℝ)) (z : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, (fun i => z i + k * Real.log (2 * R.J i ^ 2 * R.P₀ i)) ∈ 𝔖
/-- 化简后得到 z ∈ 𝔖。 -/ private theorem TowerConstsAux.zModIff {𝔖} {z : ℕ → ℝ} (h : TowerConstsAux R 𝔖 z) : z ∈ 𝔖 := by simpa using h 0
/-- 利用单调性证明和的等式。 -/ private theorem finGtAdd {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) (hg : W.ValH 𝔖 P)
    {z} (hz : TowerConstsAux R 𝔖 z) (hs : R.FilterLogCond z) (r : ℕ) : W.DepLamCond (.fin P) 𝔖 r fun α i => z i + (r + 1 - α : ℕ) * zModGtSub R i := by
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
/-- 给出 2 * R.J i * Real.exp (z i) 的上界。 -/ private theorem expBound_49 (z : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i * Real.exp (z i) ≤ Real.exp (z i + k * zModGtSub R i) := by
  filter_upwards [tendstoFilter.eventually_ge_atTop 1] with i hJA
  rw [Real.exp_add, Real.exp_nat_mul, expEqPow_3 hJA, mul_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_self_pow₀ (oneLePow_5 hJA) (by omega))) (Real.exp_pos _).le
  calc 2 * R.J i = 2 * R.J i * 1 := (mul_one _).symm
    _ ≤ 2 * R.J i ^ 2 * R.P₀ i := by
      gcongr
      exacts [le_self_pow₀ hJA two_ne_zero, oneLePowLeCeilLe hJA]
/-- 以 inlEqOne R.n r * r * √W.z2A 为上界。 -/ theorem distLeMul_64 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) (hg : W.ValH 𝔖 P) {z}
    (hz : TowerConstsAux R 𝔖 z) {X X₂ : smVarieties} (h : R.MesUnif X z) (h₂ : R.MesUnif X₂ z) {r : ℕ} (hr : 0 < r)
    (hc : R.RealZMODCond (fun i => P i ^ r) X X₂) : dist (W.ν (.fin P) (W.ζ r X)) (W.ν (.fin P) (W.ζ r X₂)) ≤ inlEqOne R.n r * r * √W.z2A := by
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
  have d : ValSubringLocLocXData R (.fin P) r (fun α i => z i + (r + 1 - α : ℕ) * zModGtSub R i) X X₂ (adjIdeal Q X X₂) z z 1 := by
    refine ⟨h, h₂, natural2, cGt 1, Eventually.of_forall fun _ => one_ne_zero, ?_, belowAux_6 Q h h₂ ?_, ?_⟩
    · have e : (valSr.fin P).finInf ^ r = coeffEqSupp Q := funext fun i => by simp [valSr.finInf, Q]
      rw [one_smul, e]
      exact realCond hc
    · filter_upwards [expBound_49 (R := R) z (k := r + 1 - r) (by omega), IdxDiscrete.valuePos_18] with i hi hJA
      rw [le_div_iff₀ hJA]
      linarith
    · simpa using hbig
  have h6Aux := W.distLePow_36 (UFTopUnif.finAux_4 hP) hg.1 hl h h₂ hz.zModIff hz.zModIff natural2 d.exp d.ne d.form d.below d.facBd hV fun i =>
    (hi i).comp (ψ := fun x : Fin 3 → ℤ => (x 0, x 1, x 2)) measurable_id Measurable.of_discrete
  have hi' : R.ProdRealCond V ![X, X₂, adjIdeal Q X X₂] := zeroGtCongr (hV.1 ()) l hi
  have cVImpl : R.LocMeasureCond_2 ![V, X] _ := measureRealNonneg hV l hi' 0 h
  have evalEqZero_3 : FamA R ![V + (1 : unifOnA) • X, V] := famAux_17 (.famAux_2 (finCasesAux cVImpl)) d.exp d.ne (d.detLogBelow hV hi').1
  rw [one_smul] at evalEqZero_3 h6Aux
  have clean : W.RampProfiles (.fin P) (Set.range (W.K ![V + X, V])) := hg.2.1 _ _ cVImpl (Fin.forall_fin_two.2 ⟨(hl.1 0 r.zero_le).1, hz.zModIff⟩) hbig
  have hcd : W.contEqFderiv (.fin P) (W.ζ 1 V) (W.ζ r (V + X)) = 0 := clean _ (rangeMembership_6 W evalEqZero_3 r 0) _ (rangeMembership_6 W evalEqZero_3 1 1)
  rw [hcd, mul_zero, add_zero, ← powEq_253 R.n hr, ← Real.sq_sqrt W.valueNonneg_79, ← mul_pow] at h6Aux
  exact (pow_le_pow_iff_left₀ dist_nonneg
    (mul_nonneg (mul_nonneg (valueNonneg_78 _ _) r.cast_nonneg) (Real.sqrt_nonneg _)) two_ne_zero).1 h6Aux
/-- 逐步推得距离的比较关系。 -/ private theorem distLePow_44 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) (hg : W.ValH 𝔖 P) {x y}
    (hx : TowerConstsAux R 𝔖 x) (hy : TowerConstsAux R 𝔖 y) {X X' Y : smVarieties} (h : R.LocMeasureCond_2 ![X, Y] ![x, y])
    (h' : R.LocMeasureCond_2 ![X', Y] ![x, y]) {r : ℕ} (hr : 0 < r) (hc : R.RealZMODCond (fun i => P i ^ r) X X') :
    dist (W.ν (.fin P) (APF.Ultralimits.MetricCone.box (W.ζ r X) (W.ζ r Y))) (W.ν (.fin P) (APF.Ultralimits.MetricCone.box (W.ζ r X') (W.ζ r Y))) ≤
      √(8 * inlEqOne R.n r + 4 * inlEqOne R.n r ^ 2) * r * √W.z2A := by
  have evalEqZero_3 := FamA.famAux_2 h
  have p : matA (W.ζ r X) (W.ζ r Y) = 0 := matrixEqZero_50 W evalEqZero_3 zero_ne_one r r
  have p' : matA (W.ζ r X') (W.ζ r Y) = 0 := matrixEqZero_50 W (.famAux_2 h') zero_ne_one r r
  have hcd : W.contEqFderiv (.fin P) (W.ζ r Y) (W.ζ r X) = 0 :=
    hg.1 _ _ h (Fin.forall_fin_two.2 ⟨hx.zModIff, hy.zModIff⟩) _ (rangeMembership_6 W evalEqZero_3 r 0) _ (rangeMembership_6 W evalEqZero_3 r 1)
  have h4 := distLePow_3 W (UFTopUnif.finAux_4 hP) (p.trans p'.symm).le (W.distLeMul_64 hP hg hx (h.addGtLog 0) (h'.addGtLog 0) hr hc)
  rw [hcd, show idealEqLog (W.ζ r Y) = _ from W.mulEq_122 (h.addGtLog 1) r, NNReal.coe_natCast] at h4
  have h0 := valueNonneg_78 R.n r
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (h4.trans_eq ?_)
  rw [mul_assoc √_, mul_pow √_, Real.sq_sqrt (by positivity)]
  ring
/-- 以 depthAux_6 R.n r * r * √W.z2A 为上界。 -/ private theorem distLeMul_71 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) (hg : W.ValH 𝔖 P) {x y}
    (hx : TowerConstsAux R 𝔖 x) (hy : TowerConstsAux R 𝔖 y) {X Y X₂ Y₂ : smVarieties} (h : R.LocMeasureCond_2 ![X, Y] ![x, y])
    (h₂ : R.LocMeasureCond_2 ![X₂, Y₂] ![x, y]) {r : ℕ} (hr : 0 < r) (hX : R.RealZMODCond (fun i => P i ^ r) X X₂)
    (hY : R.RealZMODCond (fun i => P i ^ r) Y Y₂) :
    dist (W.ν (.fin P) (APF.Ultralimits.MetricCone.box (W.ζ r X) (W.ζ r Y))) (W.ν (.fin P) (APF.Ultralimits.MetricCone.box (W.ζ r X₂) (W.ζ r Y₂))) ≤ depthAux_6 R.n r * r * √W.z2A := by
  obtain ⟨X₃, c₁, c₂, e₁, e₂⟩ := existsRealZMODCond h h₂ _ (oneLeExp hP (h.2.1 0) r) hX
  have s₁ := W.distLePow_44 hP hg hx hy h c₁ hr e₁
  have s₂ := W.distLePow_44 hP hg hy hx (finCasesAux c₁) (finCasesAux c₂) hr hY
  have s₃ := W.distLePow_44 hP hg hx hy c₂ h₂ hr e₂
  rw [MetricCone.boxMidEqL (W.ζ r Y), MetricCone.boxMidEqL (W.ζ r Y₂)] at s₂
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three s₁ s₂ s₃).trans_eq ?_)
  rw [depthAux_6]
  ring
/-- 以 depthAux_6 R.n r * r * √W.z2A 为上界。 -/ theorem distLeMul_41 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) (hg : W.ValH 𝔖 P) {σ : Type}
    [Fintype σ] (hσ : Fintype.card σ ≤ 2) {z : σ → ℕ → ℝ} (hz : ∀ α, TowerConstsAux R 𝔖 (z α) ∧ 0 < R.logLeRk2 (z α))
    {Z Z₂ : σ → smVarieties} (h : R.LocMeasureCond_2 Z z) (h₂ : R.LocMeasureCond_2 Z₂ z) {r : ℕ} (hr : 0 < r)
    (hc : ∀ α, R.RealZMODCond (fun i => P i ^ r) (Z α) (Z₂ α)) : dist (W.ν (.fin P) ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2))
      (W.ν (.fin P) ((r : ℝ≥0) • W.K Z₂ fun p => top R.n 1 p.2)) ≤ depthAux_6 R.n r * r * √W.z2A := by
  have scale : ∀ {Z : σ → smVarieties}, FamA R Z → (r : ℝ≥0) • W.K Z (fun p => top R.n 1 p.2) = W.K Z fun p => top R.n r p.2 := fun hZImpl => by
    rw [← W.combEqFamEq hZImpl]
    exact congrArg (W.K _) (funext fun p => by simp [top])
  have evalEqZero_3 := FamA.famAux_2 h
  have hFamEq_13 := FamA.famAux_2 h₂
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
end LimitGeometry
/-- 化简后得到 (depthAux_6 n) atTop (𝓝 0) 的沿滤子的收敛性。 -/ theorem tendstoAtTop_8 (n : ℕ) : Tendsto (depthAux_6 n) atTop (𝓝 0) := by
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

section -- P.M06444
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.AsymptoticsMeasureRealNonnegTheory
variable {R : UFTopUnif}
/-- 构造满足和式条件的 m。 -/ theorem logPos3 {ι : Type} [Fintype ι] (B : ι → ℕ) :
    ∃ (m : ℕ) (c : Fin m → ι), ∀ f : ι → ℝ, ∑ b, f (c b) = ∑ k, B k * f k := by
  let e := Fintype.equivFin (Σ k, Fin (B k))
  refine ⟨_, fun b => (e.symm b).1, fun f => ?_⟩
  rw [e.symm.sum_comp fun s => f s.1, Fintype.sum_sigma]
  simp
/-- 选取 B 使 B * v < t。 -/ theorem expBound_23 {t v : ℝ} (ht : 0 < t) (hvAux : 0 < v) : ∃ B : ℕ, B * v < t ∧ t ≤ B * v + v := by
  obtain ⟨B, hB⟩ := Nat.exists_eq_add_one.2 (Nat.ceil_pos.2 (div_pos ht hvAux))
  have h₁ : (B : ℝ) < t / v := Nat.lt_ceil.1 (by omega)
  have h₂ := Nat.le_ceil (t / v)
  rw [hB, div_le_iff₀ hvAux] at h₂
  push_cast at h₂
  exact ⟨B, (lt_div_iff₀ hvAux).1 h₁, by linarith⟩
/-- 逐步推得 R.FilterExp2 (coeffEqSupp u)。 -/ theorem filterUpwardsEventually {u : ℕ → ℕ} {w : ℝ}
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) : R.FilterExp2 (coeffEqSupp u) := by
  refine ⟨w + 1, ?_⟩
  filter_upwards [h.eventually (gt_mem_nhds (lt_add_one w)), UFTopUnif.tendstoFilter.eventually_gt_atTop 0] with i hi hJA
  rw [div_lt_iff₀ hJA] at hi
  simpa using (Real.le_exp_log (u i)).trans (Real.exp_le_exp.2 hi.le)
/-- 用反证法证明 2 ≤ u i。 -/ theorem filterAux_17 {u : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i := by
  filter_upwards [h.eventually (lt_mem_nhds hw)] with i hi
  by_contra hu
  have : u i = 0 ∨ u i = 1 := by omega
  rcases this with e | e <;> simp [e] at hi
/-- 证明 (valSr.fin u).SrLam R。 -/ theorem finAux_6 {u : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) : (valSr.fin u).SrLam R :=
  ⟨filterAux_17 hw h, filterUpwardsEventually h, fun _ e => nomatch e⟩
/-- 改写后证明对数的归属条件。 -/ theorem tendstoGtLog_15 {κ : Type} (s : Finset κ) {u : κ → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i) {w : ℝ}
    (h : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) (r : ℕ) :
    Tendsto (fun i => Real.log (∏ b ∈ s, u b i ^ r : ℕ) / R.J i) (R.U : Filter ℕ) (𝓝 (∑ _b ∈ s, r * w)) := by
  refine (tendsto_finsetSum s fun b _ => (h b).const_mul (r : ℝ)).congr fun i => ?_
  rw [Nat.cast_prod, Real.log_prod fun b _ => by exact_mod_cast (pow_pos (h0 b i) r).ne', Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => by rw [Nat.cast_pow, Real.log_pow, mul_div_assoc]
/-- 证明 R.RealZMODCond Q' Z Z'。 -/ theorem realZMODCond_5 {Q Q' : ℕ → ℕ} {Z Z' : smVarieties} (h : R.RealZMODCond Q Z Z')
    (hd : ∀ᶠ i in (R.U : Filter ℕ), Q' i ∣ Q i) : R.RealZMODCond Q' Z Z' :=
  UFTopUnif.FilterRealCond.mono' h (Eventually.of_forall fun _ => measureReal_nonneg) (hd.mono fun _ hi =>
    measureReal_mono fun _ hω hc => hω (hc.of_dvd (Int.natCast_dvd_natCast.2 hi)))
/-- 逐步推得与乘方有关的存在性结论。 -/ theorem mulLeCard2 (d : DistGtValSubringFilterDepth.Datum R) {m : ℕ} (c : Fin m → d.ι) {u : Fin m → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i)
    {w : ℝ} (hw : 0 < w) (hu : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w))
    (hcop : ∀ i, Pairwise fun b b' => Nat.Coprime (u b i) (u b' i)) {r : ℕ} (hr : 0 < r)
    (ht : ∀ k, ∑ b with c b = k, r * w < d.t k) : ∃ H : Fin m → Set ProjVarsAux, UFTopUnif.ProjectiveVarietiesPairwiseCond H ∧
      ∀ b, ∀ g ∈ H b, ∀ α, d.detCol α = c b → R.RealZMODCond (fun i => u b i ^ r) (d.Z α) (g • d.Z α) := by
  refine UFTopUnif.existsProjectiveVarietiesReal_2 (fun α => (d.hElimGt (d.detCol α)).1 ⟨α, rfl⟩) d.detCol c (fun b i => u b i ^ r) ?_
    (d.valE2 (fun k i => ∏ b with c b = k, u b i ^ r) (fun k i => ?_) fun k => ?_)
  · filter_upwards [eventually_all.2 fun b => filterAux_17 hw (hu b)] with i hi
    exact ⟨fun b => (hi b).trans (Nat.le_self_pow hr.ne' _), fun b b' h => Nat.Coprime.pow r r (hcop i h)⟩
  · exact Finset.prod_pos fun b _ => pow_pos (h0 b i) r
  · have hkjA := tendstoGtLog_15 (Finset.univ.filter fun b => c b = k) h0 hu r
    exact ⟨filterUpwardsEventually hkjA, (UFTopUnif.limsupReal hkjA).trans_lt (ht k)⟩
/-- 选取 p 使 (∀ g ∈ G, g • p = p)。 -/ theorem mvPId10 (W : LimitGeometry R) {𝔖 : Set (ℕ → ℝ)} {Ps : ℕ → Finset ℕ} (hIcoInclusion : ∀ i, Ps i ⊆ R.subA i)
    (hgood : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → W.ValH 𝔖 P)
    (ok : (valSr.fin fun i => ∏ P ∈ Ps i, P).SrLam R) {σ : Type} [Fintype σ] (hσ : Fintype.card σ ≤ 2)
    {z : σ → ℕ → ℝ} (hz : ∀ α, LimitGeometry.TowerConstsAux R 𝔖 (z α) ∧ 0 < R.logLeRk2 (z α)) {Z : σ → smVarieties} (h : R.LocMeasureCond_2 Z z)
    {r : ℕ} (hr : 0 < r) (G : Subgroup ProjVarsAux)
    (hG : ∀ g ∈ G, ∀ α, R.RealZMODCond (fun i => (∏ P ∈ Ps i, P) ^ r) (Z α) (g • Z α)) : ∃ p : W.B (.fin fun i => ∏ P ∈ Ps i, P), (∀ g ∈ G, g • p = p) ∧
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
end APF.Ultralimits.AsymptoticsMeasureRealNonnegTheory
end

section -- P.M19805
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.AsymptoticsMeasureRealNonnegTheory
variable {R : UFTopUnif} {a b c : ℕ → ℕ}
/-- 给出 subringEq 的逐点定义。 -/ noncomputable def subringEq (W : DistGtValSubringFilterDepth R a b c) (d : DistGtValSubringFilterDepth.Datum R) (k : d.ι) : W.X :=
  W.K (fun α : {α // d.detCol α = k} => d.Z α) fun p => top R.n 1 p.2
/-- 给出 sqrtBd 的逐点定义。 -/ noncomputable def sqrtBd (d : DistGtValSubringFilterDepth.Datum R) : Set (ℕ → ℝ) :=
  Set.range fun p : d.σ × ℕ => fun i => d.z p.1 i + p.2 * Real.log (2 * R.J i ^ 2 * R.P₀ i)
/-- 构造满足距离条件的 u。 -/
theorem unionEqNumField (W : DistGtValSubringFilterDepth R a b c) (d : DistGtValSubringFilterDepth.Datum R) {N : ℕ → ℕ} (hN : R.FilterExp2 (coeffEqSupp N))
    (inlInr : ∀ i, 0 < N i) {m : ℕ} (l : Fin m → d.ι) {w : ℝ} (hw : 0 < w) {r : ℕ} (hr : 0 < r)
    (ht : ∀ k, ∑ β with l β = k, r * w < d.t k) :
    ∃ (u : Fin m → ℕ → ℕ) (pt : ∀ β, W.B (.fin (u β))), (∀ β, (valSr.fin (u β)).SrLam R ∧ (valSr.fin (u β)).depth R = w) ∧
      (∀ i, Pairwise fun β β' => Nat.Coprime (u β i) (u β' i)) ∧ (∀ β i, Squarefree (u β i)) ∧ (∀ β i, Nat.Coprime (u β i) (N i)) ∧
      (∃ H : Fin m → Set ProjVarsAux, UFTopUnif.ProjectiveVarietiesPairwiseCond H ∧ ∀ β, ∀ g ∈ H β, g • pt β = pt β) ∧
      ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • subringEq W d (l β))) ≤ depthAux_6 R.n r * r * √W.toLimitGeometry.z2A := by
  obtain ⟨𝒢, hIcoInclusion, hDepGtE, hgood⟩ := W.good (sqrtBd d) (Set.countable_range _)
  obtain ⟨Ps, hPs, hdisj, hoff, hTendstoGtLog⟩ := R.pairwiseGtDisjoint_2 𝒢 hIcoInclusion hDepGtE N hN inlInr m hw
  have prime : ∀ β i, ∀ P ∈ Ps β i, P.Prime := fun β i P hP => (Finset.mem_filter.1 (hIcoInclusion i (hPs β i hP))).2
  have hcop : ∀ i, Pairwise fun β β' => Nat.Coprime (∏ P ∈ Ps β i, P) (∏ P ∈ Ps β' i, P) := fun i β β' h =>
    Nat.Coprime.prod_left fun P hP => Nat.Coprime.prod_right fun P' hP' =>
      (Nat.coprime_primes (prime β i P hP) (prime β' i P' hP')).2 ((hdisj i h).forall_ne_finset hP hP')
  obtain ⟨H, hH, hcongrA⟩ := mulLeCard2 d l (u := fun β i => ∏ P ∈ Ps β i, P)
    (fun β i => Finset.prod_pos fun P hP => (prime β i P hP).pos) hw hTendstoGtLog hcop hr ht
  have point := fun β => (hH.projectiveVarietiesEq β).elim fun G hG => (mvPId10 W.toLimitGeometry (𝔖 := sqrtBd d)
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
/-- 给出 r * matA x ω - idealEqLog x * e 的上界。 -/ theorem matrixBound_96 (W : LimitGeometry R) {𝔭 : valSr} (h : 𝔭.SrLam R) (x ω : W.X) (r : ℝ≥0) {p : W.B 𝔭} {e : ℝ}
    (opTgt : dist p (W.ν 𝔭 (r • ω)) ≤ e) : r * matA x ω - idealEqLog x * e ≤ W.limTop 𝔭 x p := by
  have h₁ := W.matrixBound_9 𝔭 x (r • ω) h
  have h₂ := W.lamLeDist h x (W.ν 𝔭 (r • ω)) p
  have h₃ := mul_le_mul_of_nonneg_left opTgt (dist_nonneg : 0 ≤ idealEqLog x)
  rw [MetricCone.matrixEq_90] at h₁
  rw [dist_comm] at h₂
  linarith
/-- 给出 dist p (W.ν 𝔭 0) 的上界。 -/ theorem distLeAdd_21 (W : LimitGeometry R) {𝔭 : valSr} (h : 𝔭.SrLam R) (ω : W.X) (r : ℝ≥0) {p : W.B 𝔭} {e : ℝ}
    (opTgt : dist p (W.ν 𝔭 (r • ω)) ≤ e) : dist p (W.ν 𝔭 0) ≤ r * idealEqLog ω + e := by
  have h₁ := dist_triangle p (W.ν 𝔭 (r • ω)) (W.ν 𝔭 0)
  rw [W.hDistEq_3 𝔭 _ h, MetricCone.val3] at h₁
  linarith
/-- 以 ∑ k, s k * matA x (subringEq W d k) 为上界。 -/
theorem subringEqLeMatrix (W : DistGtValSubringFilterDepth R a b c) (d : DistGtValSubringFilterDepth.Datum R) {s : d.ι → ℝ} {v : ℝ}
    (hs : ∀ k, |d.t k - s k| ≤ v) (x : W.X) : W.smFunc d x - v * (∑ k, idealEqLog (subringEq W d k)) * idealEqLog x ≤ ∑ k, s k * matA x (subringEq W d k) := by
  rw [DistGtValSubringFilterDepth.smFunc, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := mul_le_mul (hs k) (MetricCone.matLeMul x (subringEq W d k)) (abs_nonneg _) ((abs_nonneg _).trans (hs k))
  rw [← abs_mul] at h
  have := (le_abs_self _).trans h
  unfold subringEq at this ⊢
  linarith
/-- 选取 τ 使 (∀ k i, Nat.Coprime (τ.u k i) (N i))。 -/
theorem tNeZMod (W : DistGtValSubringFilterDepth R a b c) (d : DistGtValSubringFilterDepth.Datum R) {N : ℕ → ℕ} (hN : R.FilterExp2 (coeffEqSupp N))
    (inlInr : ∀ i, 0 < N i) {r : ℕ} (hr : 0 < r) {v : ℝ} (hvAux : 0 < v) :
    ∃ τ : W.toLimitGeometry.CharZeroInj, (∀ k i, Nat.Coprime (τ.u k i) (N i)) ∧ τ.m * v ≤ ∑ k, d.t k ∧
      τ.𝔞 = v * (∑ k, idealEqLog (subringEq W d k) + depthAux_6 R.n r * √W.toLimitGeometry.z2A) ∧
      ∀ x, W.smFunc d x - (v * ∑ k, idealEqLog (subringEq W d k) + (∑ k, d.t k) * (depthAux_6 R.n r * √W.toLimitGeometry.z2A)) * idealEqLog x ≤ τ.mvP4 x := by
  choose B hB hB' using fun k => expBound_23 (d.valPos5 k) hvAux
  obtain ⟨m, l, hl⟩ := logPos3 B
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hrw : r * (v / r) = v := mul_div_cancel₀ v hr'.ne'
  have fibre : ∀ k, ∑ β with l β = k, r * (v / r) < d.t k := fun k => by
    rw [hrw, Finset.sum_filter, hl fun k' => if k' = k then v else 0]
    simpa using hB k
  obtain ⟨u, pt, ok, isRelBind, squarefreePull, off, fixed, opTgt⟩ := unionEqNumField W d hN inlInr l (div_pos hvAux hr') hr fibre
  set e := depthAux_6 R.n r * √W.toLimitGeometry.z2A with he
  have he0 : 0 ≤ e := by
    rw [he, depthAux_6]
    positivity
  have valuationIff_2 : ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • subringEq W d (l β))) ≤ r * e := fun β =>
    (opTgt β).trans_eq (by rw [he]; ring)
  have count : m * v ≤ ∑ k, d.t k := by
    have := hl fun _ => v
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at this
    exact this.trans_le (Finset.sum_le_sum fun k _ => (hB k).le)
  have hValBd : ∀ β, (valSr.fin (u β)).depth R * dist (pt β) (W.ν _ 0) ≤ v * (∑ k, idealEqLog (subringEq W d k) + e) := fun β => by
    have h₁ := distLeAdd_21 W.toLimitGeometry (ok β).1 _ _ (valuationIff_2 β)
    have h₂ : idealEqLog (subringEq W d (l β)) ≤ ∑ k, idealEqLog (subringEq W d k) :=
      Finset.single_le_sum (f := fun k => idealEqLog (subringEq W d k)) (fun _ _ => dist_nonneg) (Finset.mem_univ _)
    rw [(ok β).2, div_mul_eq_mul_div, div_le_iff₀ hr', mul_assoc]
    refine mul_le_mul_of_nonneg_left (h₁.trans ?_) hvAux.le
    rw [NNReal.coe_natCast, ← mul_add, mul_comm]
    gcongr
  refine ⟨⟨m, u, pt, fun β => (ok β).1, fun β β' h => Eventually.of_forall fun i => isRelBind i h, squarefreePull, fixed, _, hValBd⟩,
    off, count, rfl, fun x => ?_⟩
  have one : ∀ β, v * matA x (subringEq W d (l β)) - v * (e * idealEqLog x) ≤ (valSr.fin (u β)).depth R * W.limTop _ x (pt β) := fun β => by
      rw [(ok β).2]
      refine le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_left (matrixBound_96 W.toLimitGeometry (ok β).1 x _ _ (valuationIff_2 β)) (div_pos hvAux hr').le)
      rw [NNReal.coe_natCast]
      field_simp
  have total := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_sub_distrib, hl fun k => v * matA x (subringEq W d k), Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc] at total
  have round := subringEqLeMatrix W d (s := fun k => B k * v) (v := v)
    (fun k => abs_le.2 ⟨by linarith [hB k], by linarith [hB' k]⟩) x
  have tail := mul_le_mul_of_nonneg_right count (mul_nonneg he0 (dist_nonneg : 0 ≤ idealEqLog x))
  simp only [mul_assoc] at round total tail
  refine le_trans ?_ total
  linarith
end APF.Ultralimits.AsymptoticsMeasureRealNonnegTheory
end

section -- P.M53224
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
/-- 选取 r 使 0 < r。 -/ private theorem distStrictBd (n : ℕ) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧ depthAux_6 n r ≤ 1 ∧ c * depthAux_6 n r ≤ ε := by
  have h : Tendsto (fun r => c * depthAux_6 n r) atTop (𝓝 0) := by simpa using (tendstoAtTop_8 n).const_mul c
  exact ((eventually_gt_atTop 0).and (((tendstoAtTop_8 n).eventually_le_const one_pos).and
    (h.eventually_le_const hε))).exists
/-- 选取 v 使 0 < v。 -/ private theorem powPos_3 (M A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℝ, 0 < v ∧ v * M ≤ ε ∧ A * v ^ (1 / 4 : ℝ) ≤ ε := by
  have h₁ : Tendsto (fun v : ℝ => v * M) (𝓝 0) (𝓝 0) := (by fun_prop : Continuous fun v : ℝ => v * M).tendsto' 0 0 (by simp)
  have h₂ : Tendsto (fun v : ℝ => A * v ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) :=
    (by fun_prop (disch := norm_num) : Continuous fun v : ℝ => A * v ^ (1 / 4 : ℝ)).tendsto' 0 0 (by simp)
  have h := ((h₁.eventually_le_const hε).and (h₂.eventually_le_const hε)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact (eventually_mem_nhdsWithin.and h).exists
/-- 给出 m ^ (3 / 4 : ℝ) * v 的上界。 -/ private theorem powBoundAux_174 {m v T : ℝ} (hm : 0 ≤ m) (hvAux : 0 < v) (h : m * v ≤ T) :
    m ^ (3 / 4 : ℝ) * v ≤ T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
  have split : v = v ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hvAux]
    norm_num
  conv_lhs => rw [split, ← mul_assoc, ← Real.mul_rpow hm hvAux.le]
  gcongr
namespace DistGtValSubringFilterDepth
variable {R : UFTopUnif} {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c)
/-- 利用单调性证明与积有关的存在性结论。 -/ theorem filterLeMvPoly (hn : 0 < R.n) (d : Datum R) : ∃ C : ℝ, ∀ (N : ℕ → ℕ), R.FilterExp2 (coeffEqSupp N) → (∀ i, 0 < N i) → ∀ ε > 0,
    ∃ τ : W.toLimitGeometry.CharZeroInj, (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (N i)) ∧ τ.bound ≤ ε ∧
      τ.m * τ.𝔞 ≤ C ∧ ∀ x, W.smFunc d x - ε * idealEqLog x ≤ τ.mvP4 x := by
  set T := ∑ k, d.t k
  set M := ∑ k, idealEqLog (AsymptoticsMeasureRealNonnegTheory.subringEq W d k)
  set s := √W.toLimitGeometry.z2A
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨T * (M + s), fun N hN inlInr ε hε => ?_⟩
  obtain ⟨r, hr, hr₁, hr₂⟩ := distStrictBd R.n (T * s) (half_pos hε)
  obtain ⟨v, hvAux, hv₁, hv₂⟩ := powPos_3 M (5 * T ^ (3 / 4 : ℝ) * (M + s)) (half_pos hε)
  obtain ⟨τ, off, count, hValBd, mvP4⟩ := AsymptoticsMeasureRealNonnegTheory.tNeZMod W d hN inlInr hr hvAux
  have hAddEqBy_134 : τ.𝔞 ≤ v * (M + s) := by
    rw [hValBd]
    gcongr
    exact mul_le_of_le_one_left hs hr₁
  refine ⟨τ, fun k => Eventually.of_forall (off k), ?_, ?_, fun x => le_trans ?_ (mvP4 x)⟩
  · calc τ.bound ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * (v * (M + s)) := by
          rw [LimitGeometry.CharZeroInj.bound]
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
/-- 利用单调性证明 W.smFunc d x ≤ W.D x。 -/ theorem distNonnegLeOfForallPosLeAddLe_2 (hn : 0 < R.n) (d : Datum R) (x : W.X) : W.smFunc d x ≤ W.D x := by
  obtain ⟨C, hC⟩ := W.filterLeMvPoly hn d
  have hx : 0 ≤ idealEqLog x := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨τ, -, bound, -, mvP4⟩ := hC 1 (UFTopUnif.cGt 1) (fun _ => one_pos) (δ / (2 * idealEqLog x + 1)) (by positivity)
  have small : δ / (2 * idealEqLog x + 1) * (2 * idealEqLog x) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    linarith
  linarith [W.hMvPolyLeBound τ x, mvP4 x, mul_le_mul_of_nonneg_right bound hx]
/-- 以 W.D x 为上界。 -/ theorem matrixBound_68 (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → smVarieties} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.MesUnif (Z α) (z α)) {t : σ → ℝ}
    (ht : ∀ α, 0 ≤ t α ∧ t α ≤ R.logLeRk2 (z α)) (hu : R.subfieldAux_2 Z t) (x : W.X) : ∑ α, t α * matA x (W.toLimitGeometry.ζ 1 (Z α)) ≤ W.D x := by
  classical
  let e : ∀ k : {α // 0 < t α}, Unit ≃ {α // id α = k} := fun k =>
    ⟨fun _ => ⟨k, rfl⟩, fun _ => (), fun _ => rfl, fun α => Subtype.ext α.2.symm⟩
  have hElimGt : ∀ k : {α // 0 < t α}, R.LocMeasureCond_2 (fun α : {α // id α = k} => Z α.1) fun α => z α.1 := fun k => by
    convert UFTopUnif.LocMeasureCond_2.comp (h k) (e k).symm.toEmbedding using 2 with α α
    exacts [congrArg (fun β => Z β.1) α.2, congrArg (fun β => z β.1) α.2]
  let d : Datum R :=
    { σ := {α // 0 < t α}, ι := {α // 0 < t α}, detCol := id, Z := fun α => Z α, z := fun α => z α, t := fun α => t α, valPos5 := fun k => k.2, hElimGt := hElimGt
      card := fun k => (Finset.card_le_one.2 fun α hα β hβ =>
        (Finset.mem_filter.1 hα).2.trans (Finset.mem_filter.1 hβ).2.symm).trans one_le_two
      valuePos_32 := fun α => α.2.trans_le (ht α).2
      valE2 := fun Q h1 hQ => hu.comp (fun α => (h α).1 ()) (Function.Embedding.subtype _) Q h1
        (fun k => (hQ k).1) fun k => Or.inr (hQ k).2 }
  refine le_trans (le_of_eq ?_) (W.distNonnegLeOfForallPosLeAddLe_2 hn d x)
  rw [← Finset.sum_filter_of_ne (p := fun α => 0 < t α) fun α _ hα =>
    (ht α).1.lt_of_ne' (left_ne_zero_of_mul hα), Finset.sum_subtype _ (p := fun α => 0 < t α) (by simp)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← W.toLimitGeometry.toEmbeddingAbsurdGt (LimitGeometry.FamA.famAux_2 (hElimGt k)) (e k)]
  rfl
/-- 求出 W.D (W.K Z w) 的等价表达式。 -/
theorem sumEq_75 (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (w : σ × Fin R.n → ℝ≥0) :
    W.D (W.K Z w) = ∑ α, eNNRealLeMetric R.n W.κ (fun j => w (α, j)) * R.logLeRk2 (z α) := by
  refine le_antisymm (W.toLimitGeometry.sumBound_48 h.addGtLog h.cardCompTendsto w) (le_trans (le_of_eq ?_)
    (W.matrixBound_68 hn h.addGtLog (fun α => ⟨(h.2.1 α).valueNonneg_55.1, le_rfl⟩) h.detNeMap _))
  exact Finset.sum_congr rfl fun α _ => by rw [W.toLimitGeometry.matrixEq_218 (LimitGeometry.FamA.famAux_2 h), mul_comm]
/-- 改写后证明关于RangeValSubringCond的断言。 -/
theorem univAux_4 (hn : 0 < R.n) {𝔭 : valSr} (h : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) : W.toLimitGeometry.RangeValSubringCond 𝔭 Set.univ := by
  intro σ _ Z z hZImpl _
  have evalEqZero_3 := LimitGeometry.FamA.famAux_2 hZImpl
  refine W.toLimitGeometry.boundSubsingleton h hd ?_
  rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩ t
  rw [← W.toLimitGeometry.combEqFamEq evalEqZero_3, ← W.toLimitGeometry.addEq_24 evalEqZero_3, W.sumEq_75 hn hZImpl, W.sumEq_75 hn hZImpl, W.sumEq_75 hn hZImpl,
    ← Finset.sum_add_distrib]
  simp only [eNNRealLeMetric, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]
end DistGtValSubringFilterDepth
end APF.Ultralimits
end

section -- P.M24342
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.AsymptoticsUpdateTheory
open LimitGeometry
variable {R : UFTopUnif} {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z F : σ → smVarieties} {z f : σ → ℕ → ℝ} {α γ : σ}
omit [DecidableEq σ] in
/-- 改写后证明 idealEqLog (W.K F w) = idealEqLog (W.K Z w)。 -/
theorem sqEqSqDistNonnegEq (hZImpl : FamA R Z) (hF : FamA R F) (w : σ × Fin R.n → ℝ≥0) : idealEqLog (W.K F w) = idealEqLog (W.K Z w) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricCone.powEqRk, MetricCone.powEqRk, W.toLimitGeometry.matrixEqMin hZImpl, W.toLimitGeometry.matrixEqMin hF]
omit [DecidableEq σ] in
/-- 以 W.D x 为上界。 -/ theorem distBound_245 (hn : 0 < R.n) (hF : ∀ δ, R.MesUnif (F δ) (f δ)) (hi : R.MeasureUniformOnCond_2 F) {t : σ → ℝ}
    (ht : ∀ δ, 0 ≤ t δ ∧ t δ ≤ R.logLeRk2 (f δ)) (hu : R.subfieldAux_2 F t) (w : σ × Fin R.n → ℝ≥0) (x : W.X) :
    ∑ δ, t δ * eNNRealLeMetric R.n W.κ (fun j => w (δ, j)) - (∑ δ, t δ) * √W.toLimitGeometry.z2A * dist x (W.K F w) ≤ W.D x := by
  have evalEqZero_3 : FamA R F := ⟨fun δ => ⟨_, hF δ⟩, hi⟩
  refine le_trans ?_ (W.matrixBound_68 hn hF ht hu x)
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun δ _ => ?_
  have evalBd := MetricCone.matrixLeDist_5 (W.toLimitGeometry.ζ 1 (F δ)) (W.K F w) x
  rw [W.toLimitGeometry.mulEq_122 (hF δ), NNReal.coe_one, one_mul, MetricCone.matE, W.toLimitGeometry.matrixEq_218 evalEqZero_3,
    MetricCone.matE, dist_comm] at evalBd
  rw [mul_assoc, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith) (ht δ).1
/-- 逐步推得 W.ν 𝔭 s = W.ν 𝔭 (W.K Z w)。 -/ theorem signType2 {𝔭 : valSr} (h : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) {w : σ × Fin R.n → ℝ≥0}
    (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ lowOnePt, R.MesUnif (𝔭.natDeg (Z α) (Z γ)) lowOnePt)
    {s : W.X} (hs : W.K (Function.update Z α (𝔭.natDeg (Z α) (Z γ))) w = s) (hn : idealEqLog s = idealEqLog (W.K Z w))
    {C : ℝ} (hC : 0 ≤ C) (low : ∀ x, W.D (W.K Z w) + 𝔭.depth R *
      (eNNRealLeMetric R.n W.κ (fun j => w (α, j)) - eNNRealLeMetric R.n W.κ fun j => w (γ, j)) - C * dist x s ≤ W.D x) : W.ν 𝔭 s = W.ν 𝔭 (W.K Z w) := by
  refine W.toLimitGeometry.distLeAntisymmEq h hn (le_of_mul_le_mul_left (le_of_forall_pos_le_add fun η hη => ?_) hd)
  set N := idealEqLog (W.K Z w) with hN
  have inlInr : 0 ≤ N := dist_nonneg
  have hM : 0 < 1 + C + 𝔭.depth R * N := by positivity
  obtain ⟨x, opTgt, mvP4⟩ := W.distGt Z z α γ w 𝔭 hNeA hZImpl hz h hw hL (η / (1 + C + 𝔭.depth R * N)) (by positivity)
  set ε := η / (1 + C + 𝔭.depth R * N) with hε
  have existsCongr : η = ε * (1 + C + 𝔭.depth R * N) := (div_mul_cancel₀ η hM.ne').symm
  rw [hs] at opTgt
  have evalBd := W.toLimitGeometry.subLeDist_12 h x s (W.ν 𝔭 (W.K Z w))
  rw [W.hDistEq_3 𝔭 _ h, ← hN] at evalBd
  have hEvalBdE := mul_le_mul_of_nonneg_left (evalBd.trans (mul_le_mul_of_nonneg_right opTgt inlInr)) hd.le
  linarith [low x, mul_le_mul_of_nonneg_left opTgt hC]
/-- 分情况证明左端表达式等于 W.ν 𝔭 (W.K Z w)。 -/ theorem updateEq_9 (hn : 0 < R.n) {𝔭 : valSr} (h : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) (hZImpl : R.LocMeasureCond_2 Z z)
    (hNeA : α ≠ γ) (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i)
    (htLeRk : R.logLeRk2 (z α) = R.logLeRk2 (z γ)) (hdt : 𝔭.depth R ≤ R.logLeRk2 (z γ)) {w : σ × Fin R.n → ℝ≥0}
    (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) {lowOnePt : ℕ → ℝ} (hL : R.MesUnif (𝔭.natDeg (Z α) (Z γ)) lowOnePt)
    (hIntermediateFieldMembership : R.logLeRk2 lowOnePt = R.logLeRk2 (z γ) + 𝔭.depth R) {Y : smVarieties} {y : ℕ → ℝ} (hY : R.MesUnif Y y) (hy : R.logLeRk2 y = R.logLeRk2 (z γ))
    (hF : F = Function.update (Function.update Z γ Y) α (𝔭.natDeg (Z α) (Z γ))) (hi : R.MeasureUniformOnCond_2 F)
    (hu : R.subfieldAux_2 F (Function.update (Function.update (fun δ => R.logLeRk2 (z δ)) γ (R.logLeRk2 (z γ) - 𝔭.depth R)) α
      (R.logLeRk2 (z γ) + 𝔭.depth R)))
    (hK : W.K (Function.update Z α (𝔭.natDeg (Z α) (Z γ))) w = W.K F w) : W.ν 𝔭 (W.K (Function.update Z α (𝔭.natDeg (Z α) (Z γ))) w) = W.ν 𝔭 (W.K Z w) := by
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
  have evalEqZero_3 : FamA R F := ⟨fun δ => ⟨_, (data δ).1⟩, hi⟩
  have hC : 0 ≤ (∑ δ, t δ) * √W.toLimitGeometry.z2A := mul_nonneg (Finset.sum_nonneg fun δ _ => (data δ).2.1) (Real.sqrt_nonneg _)
  rw [hK]
  refine signType2 W h hd hZImpl hNeA hz hw ⟨_, hL⟩ hK (sqEqSqDistNonnegEq W (FamA.famAux_2 hZImpl) evalEqZero_3 w) hC fun x => ?_
  have low := distBound_245 W hn (fun δ => (data δ).1) hi (fun δ => (data δ).2) hu w x
  rwa [ht, updateEqSum hNeA (fun δ => R.logLeRk2 (z δ)) _ _ htLeRk, ← W.sumEq_75 hn hZImpl, ← ht] at low
end APF.Ultralimits.AsymptoticsUpdateTheory
end

section -- P.M25638
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.AsymptoticsUpdateTheory
open LimitGeometry
variable {R : UFTopUnif} {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → smVarieties} {z : σ → ℕ → ℝ} {α γ : σ} {u : ℕ → ℕ}
/-- 改写后证明R.subfieldAux_2的等式。 -/
theorem subfieldGt_3 (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ) {L Y : smVarieties} (hL : ∀ i, Loc (L i)) (hY : ∀ i, Loc (Y i))
    {p q : ℝ} (h : R.subfieldAux_2 (Sum.elim (fun _ : Unit => L) (Sum.elim (fun _ : Unit => Y) fun δ : TopGoodCutEqnData α γ => Z δ))
      (Sum.elim (fun _ => p) (Sum.elim (fun _ => q) fun δ => R.logLeRk2 (z δ)))) : R.subfieldAux_2 (Function.update (Function.update Z γ Y) α L)
      (Function.update (Function.update (fun δ => R.logLeRk2 (z δ)) γ q) α p) := by
  rw [← elimEqUpdate hNeA, ← elimEqUpdate hNeA]
  refine h.comp ?_ _
  rintro (_ | _ | δ)
  exacts [hL, hY, hZImpl.1 δ]
/-- 改写后证明左端表达式等于 W.ν (.fin u) (W.K Z w)。 -/ theorem finEq_4 (hn : 0 < R.n) (h : (valSr.fin u).SrLam R) (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ)
    (hP : R.IsCMCond (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : TopGoodCutEqnData α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.fin u) (W.K (Function.update Z α (Z α + coeffEqSupp u • Z γ)) w) = W.ν (.fin u) (W.K Z w) := by
  obtain ⟨hdt, htLeRk, -, hIntermediateFieldMembership⟩ := hP.logEq_32
  have hL := hP.addGtLog_3 ()
  have evalEqZero_3 := (FamA.famAux_2 hZImpl).mvPDvdEval hNeA (β := 1) (χ := coeffEqSupp u) (UFTopUnif.cGt 1) (by simp)
    ⟨_, by rwa [one_smul]⟩
  rw [one_smul] at evalEqZero_3
  refine updateEq_9 W hn h hP.depth hZImpl hNeA (hP.idealQuotient.mono fun _ h => h.ge) htLeRk hdt hw hL hIntermediateFieldMembership (hZImpl.addGtLog γ) rfl
    (by rw [Function.update_eq_self]; rfl) evalEqZero_3.2 ?_ rfl
  have un := subfieldGt_3 hZImpl hNeA (hL.1 ()) (hZImpl.1 γ) hP.subfieldGtElim
  rwa [Function.update_eq_self] at un
/-- 分情况证明左端表达式等于 W.ν (.inf u) (W.K Z w)。 -/ theorem infEq_3 (hn : 0 < R.n) (h : (valSr.inf u).SrLam R) (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ)
    (hP : R.IsCMCond (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : TopGoodCutEqnData α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.inf u) (W.K (Function.update Z α (coeffEqSupp u • Z α + Z γ)) w) = W.ν (.inf u) (W.K Z w) := by
  obtain ⟨hdt, htLeRk, hIntermediateFieldMembership, -⟩ := hP.logEq_32
  have hL := hP.addGtLog_2 ()
  have evalEqZero_3 : FamA R (Function.update (Function.update Z γ (Z α)) α (coeffEqSupp u • Z α + Z γ)) := by
    have mvP342 := ((FamA.famAux_2 hZImpl).comp (Equiv.swap α γ).toEmbedding).mvPDvdEval hNeA (β := 1) (χ := coeffEqSupp u)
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
end APF.Ultralimits.AsymptoticsUpdateTheory
end

section -- P.M87171
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
open LimitGeometry
/-- 用线性估计证明对数的比较关系。 -/ private theorem logLeExp_2 {R : UFTopUnif} {u : ℕ → ℕ} {w w' : ℕ → ℝ} (hu : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i)
    (hw : R.FilterLogCond w) (hw' : R.FilterLogCond w')
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) : R.FilterLogCond (fun i => w' i + 2 * Real.log (R.J i)) ∧
      R.FilterLogCond (fun i => w' i + 2 * Real.log (R.J i) + Real.log (u i)) ∧
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (w' i + 2 * Real.log (R.J i)) ≤ Real.exp (w i)) ∧
      ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (w' i) ≤ Real.exp (w i) := by
  have hJA := (UFTopUnif.tendstoFilter (R := R)).eventually_ge_atTop 1
  have logBound_33 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (R.J i) ∧ 0 ≤ Real.log (u i) := hJA.mono fun i hi => ⟨Real.log_nonneg hi, Real.log_natCast_nonneg _⟩
  refine ⟨AsymptoticsUpdateTheory.filterUpwardsHw hw hw' ?_, AsymptoticsUpdateTheory.filterUpwardsHw hw hw' ?_, ?_, ?_⟩
  · filter_upwards [logBound_33, h2] with i h₀ h₂ using ⟨by linarith, by linarith⟩
  · filter_upwards [logBound_33, h2] with i h₀ h₂ using ⟨by linarith, by linarith⟩
  · filter_upwards [hJA, logBound_33, h2] with i h₁ h₀ h₂
    nth_rw 1 [← Real.exp_log (one_pos.trans_le h₁)]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  · filter_upwards [hJA, hu, logBound_33, h2] with i h₁ hu h₀ h₂
    rw [← Real.exp_log (one_pos.trans_le h₁), ← Real.exp_log (x := u i) (by positivity), ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
namespace DistGtValSubringFilterDepth
variable {R : UFTopUnif} {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c)
/-- 证明左端表达式等于 W.ν 𝔭 (W.K Z w)。 -/ theorem updateEq_12 (hn : 0 < R.n) {𝔭 : valSr} (h : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) {σ : Type} [Fintype σ] [DecidableEq σ]
    {Z : σ → smVarieties} {z} (hZImpl : R.LocMeasureCond_2 Z z) {α γ : σ} (hNeA : α ≠ γ)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z α i = z γ i + 2 * Real.log (R.J i) ∧ Real.log (𝔭.u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : R.FilterLogCond fun i => z α i + Real.log (𝔭.u i)) (w : σ × Fin R.n → ℝ≥0)
    (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) : W.ν 𝔭 (W.K (Function.update Z α (𝔭.natDeg (Z α) (Z γ))) w) = W.ν 𝔭 (W.K Z w) := by
  have hP := AsymptoticsUpdateTheory.isCMCondGt hZImpl hNeA h.1 hd h1 h2
  cases 𝔭 with
  | fin u => exact AsymptoticsUpdateTheory.finEq_4 W hn h hZImpl hNeA hP hw
  | inf u => exact AsymptoticsUpdateTheory.infEq_3 W hn h hZImpl hNeA hP hw
/-- 逐步推得左端表达式等于 W.ν (.fin u) (W.K V w)。 -/
private theorem finEq_6 (hn : 0 < R.n) {u : ℕ → ℕ} (h : (valSr.fin u).SrLam R) (hd : 0 < (valSr.fin u).depth R) {σ : Type}
    [Fintype σ] [DecidableEq σ] {V : σ → smVarieties} {v} (hV : R.LocMeasureCond_2 V v) {α γ ξ : σ} (hNeAux_3 : α ≠ γ) (hNeAux_15 : α ≠ ξ)
    (hNeAux_21 : ξ ≠ γ) (hξ : v ξ = fun i => v γ i + 2 * Real.log (R.J i))
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ v γ i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), v γ i + Real.log (u i) + 5 * Real.log (R.J i) ≤ v α i)
    {w : σ × Fin R.n → ℝ≥0} (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) (statement_eq_proof_type : ∀ j, w (ξ, j) = w (α, j)) :
    W.ν (.fin u) (W.K (Function.update V α (V α + coeffEqSupp u • V γ)) w) = W.ν (.fin u) (W.K V w) := by
  obtain ⟨-, hLevels_2, hLevels_5, hLevels_3⟩ := logLeExp_2 (u := u) h.1 (hV.2.1 α) (hV.2.1 γ) h2
  have hx : ∀ᶠ i in (R.U : Filter ℕ), v ξ i = v γ i + 2 * Real.log (R.J i) ∧ Real.log (u i) + Real.log (R.J i) ≤ v γ i := h1.mono fun i hi => ⟨congrFun hξ i, hi⟩
  have hLogEq_344 : R.FilterLogCond fun i => v ξ i + Real.log (u i) := by rwa [hξ]
  have hw' : SubMem (fun j => w (ξ, j)) fun j => w (γ, j) := by simpa only [statement_eq_proof_type] using hw
  have levels : ∀ l, subMemL (fun j => w (α, j)) l ≤ subMemL (fun j => w (ξ, j)) l := fun l => by simp only [statement_eq_proof_type, le_rfl]
  have one : ∀ᶠ i in (R.U : Filter ℕ), (1 : unifOnA) i ≠ 0 := by simp
  have hUpdateEq_6 := AsymptoticsUpdateTheory.updateAux hV hNeAux_15 (χ := -1) (by simpa [hξ] using hLevels_5)
  have hUpdateEq_7 := AsymptoticsUpdateTheory.updateAux hV hNeAux_3 (χ := coeffEqSupp u) (by simpa using hLevels_3)
  set V₁ := Function.update V α (V α + (-1 : unifOnA) • V ξ) with hV₁
  set V₂ := Function.update V α (V α + coeffEqSupp u • V γ) with hV₂
  have size₁ : R.MesUnif ((1 : unifOnA) • V α + (-1 : unifOnA) • V ξ) (v α) := by simpa [hV₁] using hUpdateEq_6.addGtLog α
  have size₂ : R.MesUnif (V α + coeffEqSupp u • V γ) (v α) := by simpa [hV₂] using hUpdateEq_7.addGtLog α
  have evalEqZero_3 := (FamA.famAux_2 hUpdateEq_6).mvPDvdEval hNeAux_21 (β := 1) (χ := coeffEqSupp u) (UFTopUnif.cGt 1) one
    ⟨_, by simpa using (AsymptoticsUpdateTheory.isCMCondGt (u := u) hUpdateEq_6 hNeAux_21 h.1 hd hx hLogEq_344).addGtLog_3 ()⟩
  rw [one_smul] at evalEqZero_3
  set V₃ := Function.update V₁ ξ (V₁ ξ + coeffEqSupp u • V₁ γ) with hV₃
  have sum : (1 : unifOnA) • V₃ α + (1 : unifOnA) • V₃ ξ = V α + coeffEqSupp u • V γ := by
    simp [hV₃, hV₁, hNeAux_15, hNeAux_15.symm, hNeAux_3.symm]
  have last : Function.update V₃ α (V α + coeffEqSupp u • V γ) = Function.update V₂ ξ (V₂ ξ + coeffEqSupp u • V₂ γ) := by
    simp [hV₃, hV₁, hV₂, hNeAux_15.symm, hNeAux_3.symm, Function.update_comm hNeAux_15]
  have hUpdateEqEq := W.updateEq_2 V α ξ 1 (-1) w hNeAux_15 (FamA.famAux_2 hV).1 hV.cardCompTendsto (UFTopUnif.cGt 1)
    (UFTopUnif.cGt (-1)) one ⟨_, size₁⟩ levels
  have hUpdateEqEq_2 := W.updateEq_2 V₃ α ξ 1 1 w hNeAux_15 evalEqZero_3.1 evalEqZero_3.2 (UFTopUnif.cGt 1) (UFTopUnif.cGt 1) one
    ⟨_, sum ▸ size₂⟩ levels
  rw [one_smul] at hUpdateEqEq
  rw [sum, last] at hUpdateEqEq_2
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc W.ν (.fin u) (W.K V₂ w) = W.ν _ (W.K (Function.update V₂ ξ (V₂ ξ + coeffEqSupp u • V₂ γ)) w) :=
        (W.updateEq_12 hn h hd hUpdateEq_7 hNeAux_21 hx hLogEq_344 w hw').symm
    _ = W.ν _ (W.K V₃ w) := by rw [hUpdateEqEq_2]
    _ = W.ν _ (W.K V₁ w) := W.updateEq_12 hn h hd hUpdateEq_6 hNeAux_21 hx hLogEq_344 w hw'
    _ = W.ν _ (W.K V w) := by rw [hUpdateEqEq]
/-- 分情况证明关于MatIsSymmCases的断言。 -/ theorem finUniv (hn : 0 < R.n) {u : ℕ → ℕ} (h : (valSr.fin u).SrLam R) (hd : 0 < (valSr.fin u).depth R) {w w' : ℕ → ℝ}
    (hw : R.FilterLogCond w) (hw' : R.FilterLogCond w')
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) : W.toLimitGeometry.MatIsSymmCases (.fin u) Set.univ w w' := by
  intro σ _ _ Z z α γ y hNeA hZImpl hα hγ _ hy
  subst hα hγ
  obtain ⟨realAux_15, -, -, hLevels_3⟩ := logLeExp_2 (u := u) h.1 hw hw' h2
  refine dist_le_zero.1 (W.toLimitGeometry.distLeE_2 h _ _ 0
    √(∑ j : Fin R.n, ∑ j' : Fin R.n, (y (α, j) : ℝ) * y (α, j') * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨X, -, -, hX⟩ := UFTopUnif.elimGt_3 hZImpl.1 (w := fun _ : Fin m => fun i => z γ i + 2 * Real.log (R.J i))
    fun _ => realAux_15
  have hElimGt := hX (fun δ _ x => x δ) z hZImpl
  have hUpdateEq_2 := AsymptoticsUpdateTheory.updateAux hElimGt (α := .inl α) (γ := .inl γ) (by simpa) (χ := coeffEqSupp u) (by simpa using hLevels_3)
  set V := Sum.elim (fun δ i ω => Z δ i ω) X with hV
  set V' := Function.update V (.inl α) (V (.inl α) + coeffEqSupp u • V (.inl γ)) with hV'
  have evalEqZero_3 := FamA.famAux_2 hElimGt
  have instFam := FamA.famAux_2 hUpdateEq_2
  let A : (σ ⊕ Fin m) × Fin R.n → ℝ≥0 := fun p => Sum.elim (fun δ => y (δ, p.2)) 0 p.1
  let B : Fin m → (σ ⊕ Fin m) × Fin R.n → ℝ≥0 := fun l p => if p.1 = .inr l then y (α, p.2) else 0
  have hRangeEmbedding : ∀ p : (σ ⊕ Fin m) × Fin R.n, p.1 ∉ Set.range (Function.Embedding.inl : σ ↪ σ ⊕ Fin m) → A p = 0 := by
    rintro ⟨δ | l, j⟩ hp
    exacts [absurd ⟨δ, rfl⟩ hp, rfl]
  have restrict : V' ∘ Function.Embedding.inl = Function.update Z α (Z α + coeffEqSupp u • Z γ) := Function.update_comp_eq_of_injective _ Sum.inl_injective _ _
  refine ⟨σ ⊕ Fin m, inferInstance, V', V, A, A, B, B, instFam, evalEqZero_3, W.univAux_4 hn h hd _ _ hUpdateEq_2 fun _ => trivial,
    W.univAux_4 hn h hd _ _ hElimGt fun _ => trivial, ?_, W.locLamGt V _ A evalEqZero_3.1 evalEqZero_3.2 hRangeEmbedding, fun l => ?_, fun l => ?_,
    fun l l' hl => ?_, fun l => ?_⟩
  · rw [W.locLamGt V' _ A instFam.1 instFam.2 hRangeEmbedding, restrict]
    rfl
  · rw [W.toLimitGeometry.iteEqRightIteEqLeftGt instFam (.inr l) fun j => y (α, j), W.toLimitGeometry.iteEqRightIteEqLeftGt evalEqZero_3 (.inr l) fun j => y (α, j)]
    simp [hV']
  · rw [W.toLimitGeometry.iteEqRightIteEqLeftGt instFam (.inr l) fun j => y (α, j)]
    refine Real.le_sqrt_of_sq_le (le_of_eq ?_)
    rw [MetricCone.powEqRk, W.toLimitGeometry.matrixEqMin (FamA.famAux_2 (hUpdateEq_2.addGtLog (.inr l))), Fintype.sum_unique]
  · refine (W.toLimitGeometry.matrixEqMin instFam _ _).trans (Finset.sum_eq_zero fun δ _ => ?_)
    by_cases hδ : δ = .inr l
    · simp [B, hδ, hl]
    · simp [B, hδ]
  · refine (dist_eq_zero.2 (finEq_6 W hn h hd hElimGt (α := .inl α) (γ := .inl γ) (ξ := .inr l) (by simpa)
      (by simp) (by simp) rfl h1 h2 ?_ fun j => ?_)).le
    · simpa [A, B] using hy
    · simp [A, B]
end DistGtValSubringFilterDepth
end APF.Ultralimits
end

section -- P.M03675
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.UltrafilterLamPlaceClsData
open Function (update update_self update_of_ne update_idem update_comm)
variable {R : UFTopUnif} {ρ : Type} [Fintype ρ] [DecidableEq ρ] {V : ρ → smVarieties} {z : ρ → ℕ → ℝ}
/-- 改写后证明和的等式。 -/ theorem updateGtAdd (h : R.LocMeasureCond_2 V z) (α : ρ) (f : ℕ → (ρ → ℤ) → ℤ) (hf : ∀ i, DependsOn (f i) {α}ᶜ)
    {s : ℕ → ℝ} (hs : R.MesUnif (fun i ω => f i fun β => V β i ω) s)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), s i + Real.log (R.J i) ≤ z α i) : R.LocMeasureCond_2 (update V α fun i ω => V α i ω + f i fun β => V β i ω) z := by
  refine (UFTopUnif.updateGt_3 h α f hf ⟨1, UFTopUnif.FilterRealCond.mono' hs.finEqRk (Eventually.of_forall fun _ => measureReal_nonneg) ?_⟩).1
  filter_upwards [hle, UFTopUnif.tendstoFilter.eventually_gt_atTop 0] with i hi hJA
  have small : Real.exp (s i) ≤ 1 * Real.exp (z α i) / R.J i := by
    rw [one_mul, le_div_iff₀ hJA, ← Real.exp_log hJA, ← Real.exp_add]
    exact Real.exp_le_exp.2 hi
  exact measureReal_mono fun ω hω => small.trans_lt hω
/-- 证明关于和的断言。 -/ theorem updateAux_4 (h : R.LocMeasureCond_2 V z) {α γ : ρ} (hNeA : α ≠ γ)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) : R.LocMeasureCond_2 (update V α (V α + V γ)) z :=
  updateGtAdd h α (fun _ x => x γ) (fun _ _ _ e => e γ hNeA.symm) (h.addGtLog γ) hle
/-- 化简后得到 W.K (update V α (V α + V γ)) b = W.K V b。 -/ theorem updateEq_23 (W : LimitGeometry R) (h : LimitGeometry.FamA R V) {α γ : ρ} (hNeA : α ≠ γ)
    (hs : ∃ s, R.MesUnif (V α + V γ) s) {b : ρ × Fin R.n → ℝ≥0}
    (hb : ∀ l, subMemL (fun j => b (α, j)) l ≤ subMemL (fun j => b (γ, j)) l) : W.K (update V α (V α + V γ)) b = W.K V b := by
  have := W.updateEq_2 V α γ 1 1 b hNeA h.1 h.2 (UFTopUnif.cGt 1) (UFTopUnif.cGt 1)
    (Eventually.of_forall fun _ => one_ne_zero) (by simpa only [one_smul] using hs) hb
  simpa only [one_smul] using this
/-- 将 hPDistinct、hQDistinct_2 等组织成一组数据。 -/ structure PairComm (R : UFTopUnif) (u : ℕ → ℕ) (z : ρ → ℕ → ℝ) (α p q γ : ρ) : Prop where
  hPDistinct : α ≠ p
  hQDistinct_2 : α ≠ q
  hNeAux_3 : α ≠ γ
  natDegreeEqEval : p ≠ q
  hQDistinct : q ≠ γ
  pair : ∀ᶠ i in (R.U : Filter ℕ), z p i = z q i + 2 * Real.log (R.J i) ∧ Real.log (u i) + Real.log (R.J i) ≤ z q i
  top : ∀ᶠ i in (R.U : Filter ℕ), z p i + Real.log (u i) + Real.log (R.J i) ≤ z α i
  low : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z q i
variable {u : ℕ → ℕ} {α p q γ : ρ}
/-- 证明 Real.log (R.J i) 非负。 -/ theorem logNonneg_10 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (R.J i) :=
  (UFTopUnif.tendstoFilter.eventually_ge_atTop 1).mono fun _ hJA => Real.log_nonneg hJA
/-- 逐步推得 R.FilterLogCond x。 -/ theorem filterUpwardsAux_2 {x y w : ℕ → ℝ} (hy : R.FilterLogCond y) (hw : R.FilterLogCond w)
    (h : ∀ᶠ i in (R.U : Filter ℕ), y i ≤ x i ∧ x i ≤ w i) : R.FilterLogCond x := by
  obtain ⟨c, hc, hw⟩ := hw.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [hy.1, h] with i h₁ h₂ using h₁.trans h₂.1
  · filter_upwards [hw, h] with i h₁ h₂ using h₂.2.trans h₁
omit [DecidableEq ρ] in
/-- 用线性估计证明对数的等式。 -/ theorem PairComm.logGt_3 (s : PairComm R u z α p q γ) (h : R.LocMeasureCond_2 V z) : R.FilterLogCond fun i => z p i + Real.log (u i) := by
  refine filterUpwardsAux_2 (h.2.1 p) (h.2.1 α) ?_
  filter_upwards [s.top, logNonneg_10] with i h₁ h₂
  exact ⟨le_add_of_nonneg_right (Real.log_natCast_nonneg _), by linarith⟩
omit [Fintype ρ] [DecidableEq ρ] in
/-- 用线性估计证明 z γ i + Real.log (R.J i) ≤ z α i。 -/
theorem PairComm.signE (s : PairComm R u z α p q γ) : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i := by
  filter_upwards [s.pair, s.top, s.low, logNonneg_10] with i h₁ h₂ h₃ h₄
  linarith [h₁.1, Real.log_natCast_nonneg (u i)]
omit [DecidableEq ρ] in
/-- 逐点验证对数的等式。 -/ theorem PairComm.addGtLog (s : PairComm R u z α p q γ) (hu : (valSr.inf u).SrLam R) (h : R.LocMeasureCond_2 V z) :
    R.MesUnif (coeffEqSupp u • V p + V q) fun i => z p i + Real.log (u i) := by
  let e : Unit ⊕ Unit ⊕ Empty ↪ ρ := ⟨Sum.elim (fun _ => p) (Sum.elim (fun _ => q) Empty.elim), by
    rintro (_ | _ | ⟨⟨⟩⟩) (_ | _ | ⟨⟨⟩⟩) e
    exacts [rfl, absurd e s.natDegreeEqEval, absurd e.symm s.natDegreeEqEval, rfl]⟩
  have mvPLeCard : R.IsCMCond (fun _ : Unit => V p) (fun _ => V q) (Empty.elim : Empty → smVarieties) (z p) (z q) Empty.elim u :=
    { hElimGt := by
        convert h.comp e using 1 <;> funext k <;> rcases k with _ | _ | ⟨⟨⟩⟩ <;> rfl
      idealQuotient := s.pair.mono fun _ h => h.1
      hLogBound_4 := hu.1.and (s.pair.mono fun _ h => h.2)
      depth := hu.2.2 u rfl
      transLt := h.2.1 q
      size := s.logGt_3 h }
  exact mvPLeCard.addGtLog_2 ()
/-- 化简后得到关于和的断言。 -/ theorem PairComm.updateAux_12 (s : PairComm R u z α p q γ) (hu : (valSr.inf u).SrLam R) (h : R.LocMeasureCond_2 V z) :
    R.LocMeasureCond_2 (update V α (V α + (coeffEqSupp u • V p + V q))) z :=
  updateGtAdd h α (fun i x => u i * x p + x q) (fun _ _ _ e => by simp only [e p s.hPDistinct.symm, e q s.hQDistinct_2.symm])
    (s.addGtLog hu h) s.top
variable {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c) {w : ρ × Fin R.n → ℝ≥0}
/-- 改写后证明左端表达式等于 W.ν (.inf u) (W.K V w)。 -/ theorem infEq_7 (hn : 0 < R.n) (hu : (valSr.inf u).SrLam R) (s : PairComm R u z α p q γ) (h : R.LocMeasureCond_2 V z)
    (hpq : SubMem (fun j => w (p, j)) fun j => w (q, j)) (updateComm : ∀ j, w (α, j) = w (p, j)) :
    W.ν (.inf u) (W.K (update V α (V α + (coeffEqSupp u • V p + V q))) w) = W.ν (.inf u) (W.K V w) := by
  have h' := s.updateAux_12 hu h
  have toFunInvFun := W.updateEq_12 hn hu (hu.2.2 u rfl) h s.natDegreeEqEval s.pair (s.logGt_3 h) w hpq
  have back := W.updateEq_12 hn hu (hu.2.2 u rfl) h' s.natDegreeEqEval s.pair (s.logGt_3 h) w hpq
  have evalEqZero_3 : LimitGeometry.FamA R (update V p (coeffEqSupp u • V p + V q)) := by
    have := (LimitGeometry.FamA.famAux_2 h).mvPDvdEval s.natDegreeEqEval (β := coeffEqSupp u) (χ := 1) hu.2.1
      (hu.1.mono fun i hi => Int.natCast_ne_zero.2 (two_pos.trans_le hi).ne')
      ⟨_, by simpa only [one_smul] using s.addGtLog hu h⟩
    simpa only [one_smul] using this
  have flat := updateEq_23 W.toLimitGeometry evalEqZero_3 s.hPDistinct (b := w)
    ⟨_, by simpa only [update_self, update_of_ne s.hPDistinct] using h'.addGtLog α⟩ fun l => by simp only [updateComm, le_refl]
  simp only [valSr.natDeg, update_of_ne s.hPDistinct.symm, update_of_ne s.hQDistinct_2.symm] at toFunInvFun back
  rw [update_self, update_of_ne s.hPDistinct, update_comm s.hPDistinct.symm] at flat
  rw [← back, flat, toFunInvFun]
/-- 改写后证明左端表达式等于 W.ν (.inf u) (W.K V w)。 -/ theorem infEq_4 (hn : 0 < R.n) (hu : (valSr.inf u).SrLam R) (s : PairComm R u z α p q γ) (h : R.LocMeasureCond_2 V z)
    (hpq : SubMem (fun j => w (p, j)) fun j => w (q, j)) (updateComm : ∀ j, w (α, j) = w (p, j))
    (updateComm_2 : ∀ j, w (q, j) = w (γ, j)) : W.ν (.inf u) (W.K (update V α (V α + V γ)) w) = W.ν (.inf u) (W.K V w) := by
  have low : ∀ {V' : ρ → smVarieties}, R.LocMeasureCond_2 V' z → W.K (update V' q (V' q + V' γ)) w = W.K V' w := fun h' =>
    updateEq_23 W.toLimitGeometry (.famAux_2 h') s.hQDistinct
      ⟨_, by simpa only [update_self] using (updateAux_4 h' s.hQDistinct s.low).addGtLog q⟩ fun l => by simp only [updateComm_2, le_refl]
  have h' := updateAux_4 h s.hNeAux_3 s.signE
  rw [← infEq_7 W hn hu s h' hpq updateComm, ← low (s.updateAux_12 hu h'), ← low h, ← infEq_7 W hn hu s (updateAux_4 h s.hQDistinct s.low) hpq updateComm]
  congr 2
  simp only [update_self, update_idem, update_of_ne s.hPDistinct.symm, update_of_ne s.hQDistinct_2.symm, update_of_ne s.hNeAux_3.symm,
    update_of_ne s.hQDistinct_2, update_of_ne s.natDegreeEqEval, update_comm s.hQDistinct_2]
  congr 1
  abel
end APF.Ultralimits.UltrafilterLamPlaceClsData
end

section -- P.M66659
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.UltrafilterLamPlaceClsData
open Function (update update_of_ne)
variable {R : UFTopUnif} {σ : Type} [Fintype σ] {m : ℕ}
/-- 以 Sum.elim (fun β => a (β, p.2)) 0 p.1 定义此量。 -/ def ext {n : ℕ} (m : ℕ) (a : σ × Fin n → ℝ≥0) (p : (σ ⊕ Fin m × Fin 2) × Fin n) : ℝ≥0 :=
  Sum.elim (fun β => a (β, p.2)) 0 p.1
/-- 根据条件分段定义 mvPIffEval2。 -/ def mvPIffEval2 {n : ℕ} (σ : Type) (y : Fin 2 → Fin n → ℝ≥0) (l : Fin m) (p : (σ ⊕ Fin m × Fin 2) × Fin n) : ℝ≥0 :=
  Sum.elim 0 (fun k => if k.1 = l then y k.2 p.2 else 0) p.1
variable (W : LimitGeometry R) {V : σ ⊕ Fin m × Fin 2 → smVarieties}
/-- 化简后得到 W.K V (ext m a) = W.K (V ∘ Sum.inl) a。 -/
theorem inlEq_28 (h : LimitGeometry.FamA R V) (a : σ × Fin R.n → ℝ≥0) : W.K V (ext m a) = W.K (V ∘ Sum.inl) a :=
  W.locLamGt V Function.Embedding.inl _ h.1 h.2 (by rintro ⟨β | k, j⟩ hp <;> simp_all [ext])
/-- 分情况证明和式的等式。 -/ theorem matrixEqMin_10 (h : LimitGeometry.FamA R V) (y : Fin 2 → Fin R.n → ℝ≥0) (l l' : Fin m) :
    matA (W.K V (mvPIffEval2 σ y l)) (W.K V (mvPIffEval2 σ y l')) = if l = l' then
      ∑ b, ∑ j : Fin R.n, ∑ j' : Fin R.n, (y b j : ℝ) * y b j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.matrixEqMin h, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_eq_single l (fun k _ hk => by simp [mvPIffEval2, hk])
    (by simp)]
  by_cases e : l = l' <;> simp [mvPIffEval2, e]
/-- 证明左端表达式等于 W.K V (mvPIffEval2 σ y l)。 -/
theorem updateEq_11 [DecidableEq σ] {α : σ} {Z : smVarieties} (h : LimitGeometry.FamA R V) (h' : LimitGeometry.FamA R (update V (.inl α) Z))
    (y : Fin 2 → Fin R.n → ℝ≥0) (l : Fin m) : W.K (update V (.inl α) Z) (mvPIffEval2 σ y l) = W.K V (mvPIffEval2 σ y l) := W.embeddingSubtypeEq h' h _ (by
    rintro (β | k) ⟨j, hj⟩
    exacts [absurd rfl hj, update_of_ne Sum.inr_ne_inl _ _])
/-- 给出 logAux_79 的逐点定义。 -/ noncomputable def logAux_79 (R : UFTopUnif) (w' : ℕ → ℝ) : Fin 2 → ℕ → ℝ :=
  ![fun i => w' i + 3 * Real.log (R.J i), fun i => w' i + Real.log (R.J i)]
/-- 用线性估计证明 R.FilterLogCond (logAux_79 R w' b)。 -/ theorem logAux_73 {u : ℕ → ℕ} {w w' : ℕ → ℝ} (hw : R.FilterLogCond w) (hw' : R.FilterLogCond w')
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) (b : Fin 2) : R.FilterLogCond (logAux_79 R w' b) := by
  refine filterUpwardsAux_2 hw' hw ?_
  filter_upwards [h2, logNonneg_10] with i h₁ h₂
  have h₃ := Real.log_natCast_nonneg (u i)
  fin_cases b <;> simp only [logAux_79, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    constructor <;> linarith
omit [Fintype σ] in
/-- 用线性估计证明PairComm的等式。 -/ theorem elimGtLog {u : ℕ → ℕ} {z : σ → ℕ → ℝ} {α γ : σ} (hNeA : α ≠ γ)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (u i) + 5 * Real.log (R.J i) ≤ z α i) (l : Fin m) :
    PairComm R u (Sum.elim z fun k : Fin m × Fin 2 => logAux_79 R (z γ) k.2) (.inl α) (.inr (l, 0)) (.inr (l, 1))
      (.inl γ) where
  hPDistinct := Sum.inl_ne_inr
  hQDistinct_2 := Sum.inl_ne_inr
  hNeAux_3 := Sum.inl_injective.ne hNeA
  natDegreeEqEval := by simp
  hQDistinct := Sum.inr_ne_inl
  pair := by
    filter_upwards [h1, logNonneg_10] with i h₁ h₂
    change z γ i + 3 * Real.log (R.J i) = z γ i + Real.log (R.J i) + 2 * Real.log (R.J i) ∧ Real.log (u i) + Real.log (R.J i) ≤ z γ i + Real.log (R.J i)
    constructor <;> linarith
  top := by
    filter_upwards [h2, logNonneg_10] with i h₁ h₂
    change z γ i + 3 * Real.log (R.J i) + Real.log (u i) + Real.log (R.J i) ≤ z α i
    linarith
  low := Eventually.of_forall fun _ => le_rfl
end APF.Ultralimits.UltrafilterLamPlaceClsData
end

section -- P.M75410
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
namespace DistGtValSubringFilterDepth
variable {R : UFTopUnif} {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c)
/-- 利用外延性证明关于MatIsSymmCases的断言。 -/ theorem infUniv (hn : 0 < R.n) {u : ℕ → ℕ} (h : (valSr.inf u).SrLam R) {w w' : ℕ → ℝ}
    (hw : R.FilterLogCond w) (hw' : R.FilterLogCond w')
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) : W.toLimitGeometry.MatIsSymmCases (.inf u) Set.univ w w' := by
  intro σ _ _ Z z α γ x hNeA hZImpl hα hγ _ hx
  subst hα hγ
  let y : Fin 2 → Fin R.n → ℝ≥0 := ![fun j => x (α, j), fun j => x (γ, j)]
  rw [valSr.finInf, one_smul]
  refine dist_le_zero.1 (W.toLimitGeometry.distLeE_2 h _ _ 0
    √(∑ b, ∑ j : Fin R.n, ∑ j' : Fin R.n, (y b j : ℝ) * y b j' * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨C, -, -, hC⟩ := UFTopUnif.elimGt_3 hZImpl.1 fun k : Fin m × Fin 2 => UltrafilterLamPlaceClsData.logAux_73 hw hw' h2 k.2
  have hElimGt : R.LocMeasureCond_2 (Sum.elim Z C) _ := hC (fun β _ v => v β) z hZImpl
  have hUpdateEq_2 := UltrafilterLamPlaceClsData.updateAux_4 hElimGt (Sum.inl_injective.ne hNeA) (by
    filter_upwards [h2, UltrafilterLamPlaceClsData.logNonneg_10] with i h₁ h₂
    change z γ i + Real.log (R.J i) ≤ z α i
    linarith [Real.log_natCast_nonneg (u i)])
  have evalEqZero_3 := LimitGeometry.FamA.famAux_2 hElimGt
  have instFam := LimitGeometry.FamA.famAux_2 hUpdateEq_2
  have clean := @W.univAux_4 R a b c hn _ h (h.2.2 u rfl)
  refine ⟨_, inferInstance, _, _, UltrafilterLamPlaceClsData.ext m x, UltrafilterLamPlaceClsData.ext m x, UltrafilterLamPlaceClsData.mvPIffEval2 σ y, UltrafilterLamPlaceClsData.mvPIffEval2 σ y, instFam, evalEqZero_3,
    clean _ _ hUpdateEq_2 fun _ => trivial, clean _ _ hElimGt fun _ => trivial, ?_, UltrafilterLamPlaceClsData.inlEq_28 _ evalEqZero_3 x,
    UltrafilterLamPlaceClsData.updateEq_11 _ evalEqZero_3 instFam y, fun l => ?_, fun l l' e => ?_, fun l => dist_le_zero.2 ?_⟩
  · rw [UltrafilterLamPlaceClsData.inlEq_28 _ instFam, Function.update_comp_eq_of_injective _ Sum.inl_injective]
    rfl
  · refine Real.le_sqrt_of_sq_le (le_of_eq ?_)
    rw [MetricCone.powEqRk, UltrafilterLamPlaceClsData.matrixEqMin_10 _ instFam, ite_eq_left rfl]
  · exact (UltrafilterLamPlaceClsData.matrixEqMin_10 _ instFam y l l').trans (ite_eq_right e)
  · refine UltrafilterLamPlaceClsData.infEq_4 W hn h (UltrafilterLamPlaceClsData.elimGtLog hNeA h1 h2 l) hElimGt ?_ (fun j => ?_) fun j => ?_
    · simpa [UltrafilterLamPlaceClsData.ext, UltrafilterLamPlaceClsData.mvPIffEval2, y] using hx
    · simp [UltrafilterLamPlaceClsData.ext, UltrafilterLamPlaceClsData.mvPIffEval2, y]
    · simp [UltrafilterLamPlaceClsData.ext, UltrafilterLamPlaceClsData.mvPIffEval2, y]
/-- 证明关于MatIsSymmCases的断言。 -/ theorem univAux_8 (hn : 0 < R.n) {𝔭 : valSr} (h : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) {w w' : ℕ → ℝ} (hw : R.FilterLogCond w)
    (hw' : R.FilterLogCond w') (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (𝔭.u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (𝔭.u i) + 5 * Real.log (R.J i) ≤ w i) : W.toLimitGeometry.MatIsSymmCases 𝔭 Set.univ w w' := by
  cases 𝔭 with
  | fin u => exact W.finUniv hn h hd hw hw' h1 h2
  | inf u => exact W.infUniv hn h hw hw' h1 h2
end DistGtValSubringFilterDepth
end APF.Ultralimits
end

section -- P.M69931
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
/-- 以 elim7 (o p.1) (t p.1) p.2 定义此量。 -/ def elimAux_19 {σ : Type} {n : ℕ} (o : σ → Fin n) (t : σ → ℝ≥0) (p : σ × Fin n) : ℝ≥0 := elim7 (o p.1) (t p.1) p.2
namespace UFTopUnif
variable (R : UFTopUnif)
/-- 规定指数函数所需满足的全称条件。 -/ def MatDer (Y : smVarieties) : Prop := ∀ ε > 0, R.BelowA Y fun i => Real.exp (ε * R.J i)
end UFTopUnif
namespace LimitGeometry
variable {R : UFTopUnif} (W : LimitGeometry R)
/-- 给出 elimAux_26 的逐点定义。 -/ def elimAux_26 (o : Fin R.n) (t : ℝ≥0) (Z : smVarieties) : W.X := W.K (fun _ : Unit => Z) fun p => elim7 o t p.2
/-- 规定积所需满足的全称条件。 -/ def UFRep : Prop := ∀ (u u' : ℕ → ℕ) (ξ finIdx : ℝ≥0) (x z : W.X), (valSr.inf u).SrLam R → (valSr.inf u').SrLam R →
  ξ * (valSr.inf u).depth R = finIdx * (valSr.inf u').depth R →
  (valSr.inf u).depth R * W.limTop _ x (W.ν (.inf u) (ξ • z)) = (valSr.inf u').depth R * W.limTop _ x (W.ν (.inf u') (finIdx • z))
/-- 要求 W.limTop 𝔭 x (W.ν 𝔭 w) ≤ W.D x。 -/ def Top (𝔭 : valSr) (w : W.X) : Prop := ∀ x, W.limTop 𝔭 x (W.ν 𝔭 w) ≤ W.D x
/-- 限制 W.limTop 𝔭 x (W.ν 𝔭 w) + matA x Θ 的上界。 -/
def SmMat3 (𝔭 : valSr) (w Θ : W.X) : Prop := ∀ x, W.limTop 𝔭 x (W.ν 𝔭 w) + matA x Θ ≤ W.limTop 𝔭 x (W.ν 𝔭 (APF.Ultralimits.MetricCone.box w Θ))
end LimitGeometry
end APF.Ultralimits
end

section -- P.M80738
open scoped NNReal BigOperators
namespace APF.Ultralimits.OptionMap
variable {n : ℕ} (o : Fin n)
/-- 化简后得到 ∑ j, (elim7 o t j : ℝ) * f j = t * f o。 -/ theorem elimEqMul (t : ℝ≥0) (f : Fin n → ℝ) : ∑ j, (elim7 o t j : ℝ) * f j = t * f o := by
  simp [elim7, apply_ite NNReal.toReal]
/-- 分情况证明差的比较关系。 -/ theorem elimEq_72 (i : ℕ) (j : Fin n) : (infA o i j : ℝ) - elim7 o i j = if (j : ℕ) < o then 1 else 0 := by
  simp only [infA, elim7, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> first | omega | simp
/-- 利用外延性证明左端表达式等于 ∑ j ∈ Finset.range o, f j。 -/ private theorem sumEqRange_2 (f : ℕ → ℝ) :
    ∑ j : Fin n, (if (j : ℕ) < o then f j else 0) = ∑ j ∈ Finset.range o, f j := by
  rw [Fin.sum_univ_eq_sum_range fun j => if j < (o : ℕ) then f j else 0, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega
/-- 以 (o : ℕ) ^ 2 * n / 2 为上界。 -/ theorem elimLePow (i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((infA o i j : ℝ) - elim7 o i j) * (infA o i j' - elim7 o i j') * (min (j : ℕ) j' + 1) ≤ (o : ℕ) ^ 2 * n / 2 := by
  have inner : ∀ j : Fin n, ∑ j' : Fin n, ((infA o i j : ℝ) - elim7 o i j) * (infA o i j' - elim7 o i j') * (min (j : ℕ) j' + 1) =
      if (j : ℕ) < o then ∑ j' ∈ Finset.range o, ((min (j : ℕ) j' : ℕ) + 1 : ℝ) else 0 := fun j => by
    rw [← sumEqRange_2]
    simp only [elimEq_72]
    split_ifs <;> simp
  simp only [inner]
  rw [sumEqRange_2 o fun j => ∑ j' ∈ Finset.range o, ((min j j' : ℕ) + 1 : ℝ), rangeEqAdd_8]
  have hn : ((o : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast o.2
  rcases (o : ℕ).eq_zero_or_pos with h | h
  · simp [h]
  · have h1 : (1 : ℝ) ≤ (o : ℕ) := by exact_mod_cast h
    have h₂ : ((o : ℕ) : ℝ) ^ 2 * ((o : ℕ) + 1) ≤ (o : ℕ) ^ 2 * n := by gcongr
    have h₃ : 0 ≤ ((o : ℕ) : ℝ) * ((o : ℕ) + 1) * ((o : ℕ) - 1) := by
      have := sub_nonneg.2 h1
      positivity
    linarith
end APF.Ultralimits.OptionMap
end

section -- P.M01207
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
open OptionMap
/-- 给出 subMemL (elim7 o t) l 的上界。 -/
theorem exactsLeRflLe_2 {n : ℕ} (o : Fin n) {t t' : ℝ≥0} (h : t ≤ t') (l : ℕ) : subMemL (elim7 o t) l ≤ subMemL (elim7 o t') l := by
  rw [subMem16, subMem16]
  split_ifs
  exacts [h, le_rfl]
namespace LimitGeometry
open UFTopUnif
variable {R : UFTopUnif} (W : LimitGeometry R) {σ : Type} [Fintype σ] {o : Fin R.n}
/-- 求出 W.elimAux_26 o (s * t) X 的等价表达式。 -/ theorem mulEq_332 {X z} (h : R.MesUnif X z) (s t : ℝ≥0) : W.elimAux_26 o (s * t) X = s • W.elimAux_26 o t X := by
  rw [elimAux_26, elimAux_26, ← W.combEqFamEq (FamA.famAux_2 h)]
  refine congrArg (W.K _) (funext fun p => ?_)
  simp [elim7]
/-- 求出 idealEqLog (W.elimAux_26 o t X) ^ 2 的等价表达式。 -/
theorem powEq_73 {X z} (h : R.MesUnif X z) (t : ℝ≥0) : idealEqLog (W.elimAux_26 o t X) ^ 2 = t ^ 2 * ((o + 1) * W.κ) := by
  rw [MetricCone.powEqRk, elimAux_26, W.matrixEqMin (FamA.famAux_2 h), Fintype.sum_unique]
  simp only [mul_assoc, ← Finset.mul_sum, elimEqMul, min_self]
  ring
/-- 给出 idealEqLog (W.elimAux_26 o t X) 的上界。 -/ theorem mulBoundAux_40 {X z} (h : R.MesUnif X z) (t : ℝ≥0) : idealEqLog (W.elimAux_26 o t X) ≤ t * √W.z2A := by
  have hκ := W.hValuePos_7.le
  have ho : ((o : ℕ) : ℝ) + 1 ≤ R.n := by exact_mod_cast o.2
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [W.powEq_73 h, mul_pow, Real.sq_sqrt (by unfold z2A; positivity), z2A]
  gcongr
/-- 证明左端元素属于 Set.range (W.K Z)。 -/
theorem rangeMembership_4 {Z : σ → smVarieties} (h : FamA R Z) (t : ℝ≥0) (α : σ) : W.elimAux_26 o t (Z α) ∈ Set.range (W.K Z) := by
  classical
  exact ⟨_, W.iteEqRightIteEqLeftGt h α (elim7 o t)⟩
/-- 分情况证明W.K的等式。 -/ theorem sumEqZeroGt [DecidableEq σ] {Z : σ → smVarieties} (h : FamA R Z) (a : σ × Fin R.n → ℝ≥0) (α : σ) {t : ℝ≥0}
    (ha : ∀ j, a (α, j) = elim7 o t j) : W.K Z a = (APF.Ultralimits.MetricCone.box (W.elimAux_26 o t (Z α)) (W.K Z (fun p => if p.1 = α then 0 else a p))) ∧
      matA (W.elimAux_26 o t (Z α)) (W.K Z fun p => if p.1 = α then 0 else a p) = 0 := by
  have split : a = (fun p => if p.1 = α then elim7 o t p.2 else 0) + fun p => if p.1 = α then 0 else a p := by
    funext ⟨β, j⟩
    by_cases hβ : β = α <;> simp [hβ, ha]
  rw [elimAux_26, ← W.iteEqRightIteEqLeftGt h α (elim7 o t), ← W.addEq_24 h, ← split, W.matrixEqMin h]
  refine ⟨rfl, Finset.sum_eq_zero fun β _ => ?_⟩
  by_cases hβ : β = α <;> simp [hβ]
/-- 以 (o : ℕ) * √W.z2A 为上界。 -/ private theorem distLeMul_34 {X Y : smVarieties} {x y} (h : R.LocMeasureCond_2 ![X, Y] ![x, y]) (r : ℕ) :
    dist (W.K ![X, Y] (ofDiscreteAux (infA o) r)) (W.elimAux_26 o r X) ≤ (o : ℕ) * √W.z2A := by
  have hF := FamA.famAux_2 h
  have hζ : W.elimAux_26 o r X = W.K ![X, Y] fun p => elim7 o (![r, 0] p.1 : ℕ) p.2 := by
    refine (W.iteEqRightIteEqLeftGt hF 0 (elim7 o r)).symm.trans (congrArg _ (funext fun ⟨α, j⟩ => ?_))
    fin_cases α <;> simp [elim7]
  have hκ := W.hValuePos_7.le
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [hζ, W.distEqMin hF, mul_pow, Real.sq_sqrt (by unfold z2A; positivity)]
  simp only [ofDiscreteAux, ← mul_assoc, ← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun α _ => elimLePow o _) hκ).trans_eq ?_
  rw [Fin.sum_univ_two, z2A]
  ring
/-- 以 2 * (o : ℕ) * √W.z2A 为上界。 -/
theorem distLeMul_68 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) {𝔖} (hc : W.RangeValSubringCond 𝔭 𝔖) {r z} (hr : 0 < r) (hl : W.DepLamCond 𝔭 𝔖 r z)
    {Z Y : smVarieties} (h : R.LocMeasureCond_2 ![Z, Y] ![z 0, z r]) :
    dist (W.ν 𝔭 (W.elimAux_26 o r Z)) (W.ν 𝔭 (W.elimAux_26 o r (Z + (𝔭.finInf ^ r) • Y))) ≤ 2 * (o : ℕ) * √W.z2A := by
  obtain ⟨h', e⟩ := finInfEq (leLtOrGe o) hWeightedHomogComponent hc hr hl h
  have d := (W.hDistBound 𝔭 _ _ hWeightedHomogComponent).trans (W.distLeMul_34 (o := o) h r)
  have d' := (W.hDistBound 𝔭 _ _ hWeightedHomogComponent).trans (W.distLeMul_34 (o := o) h' r)
  rw [← e] at d'
  linarith [dist_triangle_left (W.ν 𝔭 (W.elimAux_26 o r Z)) (W.ν 𝔭 (W.elimAux_26 o r (Z + (𝔭.finInf ^ r) • Y)))
    (W.ν 𝔭 (W.K ![Z, Y] (ofDiscreteAux (infA o) r)))]
/-- 以 4 * (o : ℕ) * √W.z2A 为上界。 -/
theorem distLeMul_23 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) {𝔖} (hc : W.RangeValSubringCond 𝔭 𝔖) {r z} (hl : W.DepLamCond 𝔭 𝔖 r z) {Z Y : smVarieties}
    (hZImpl : R.MesUnif Z (z 0)) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i))))
    (hb : R.BelowA Y fun i => Real.exp (z r i) / R.J i) :
    dist (W.ν 𝔭 (W.elimAux_26 o r Z)) (W.ν 𝔭 (W.elimAux_26 o r (Z + (𝔭.finInf ^ r) • Y))) ≤ 4 * (o : ℕ) * √W.z2A := by
  have small : R.BelowA ((𝔭.finInf ^ r) • Y) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine MeasureRealNonnegMeasureRealMonoTheory.belowAux_2 hb _ ?_
    filter_upwards [MeasureRealNonnegMeasureRealMonoTheory.finInfLeExp hl r le_rfl, IdxDiscrete.valuePos_18] with i h hJA
    rw [Pi.pow_apply, abs_of_nonneg (by exact_mod_cast pow_nonneg (MeasureRealNonnegMeasureRealMonoTheory.finInfNonneg 𝔭 i) r), one_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) hJA.le
  have hZ' : R.MesUnif (Z + (𝔭.finInf ^ r) • Y) (z 0) :=
    (addGt_9 hZImpl (fun _ => hY) (yGt (hZImpl.1 ()) hY hi) (fun i y => (𝔭.finInf ^ r) i * y ()) ⟨1, small⟩).1
  rcases r.eq_zero_or_pos with rfl | hr
  · rw [Nat.cast_zero, ← zero_mul 0, W.mulEq_332 hZImpl, W.mulEq_332 hZ', MetricCone.zero_smul', MetricCone.zero_smul', dist_self]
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
  have d₁ := W.distLeMul_68 (o := o) hWeightedHomogComponent hc hr hl c₁
  have d₂ := W.distLeMul_68 (o := o) hWeightedHomogComponent hc hr hl c₂
  rw [smul_add, ← add_assoc, add_right_comm] at d₁
  linarith [dist_triangle_right (W.ν 𝔭 (W.elimAux_26 o r Z)) (W.ν 𝔭 (W.elimAux_26 o r (Z + (𝔭.finInf ^ r) • Y)))
    (W.ν 𝔭 (W.elimAux_26 o r (Z + (𝔭.finInf ^ r) • Y + (𝔭.finInf ^ r) • T)))]
/-- 以 8 * δ * idealEqLog (W.K Z a) + 4 * δ ^ 2 为上界。 -/
theorem distLePow_8 [DecidableEq σ] {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) {𝔖} (hc : W.RangeValSubringCond 𝔭 𝔖) {Z : σ → smVarieties} {z}
    (hz : ∀ α, z α ∈ 𝔖) (α : σ) {Z' : smVarieties} (h : R.LocMeasureCond_2 Z z) (h' : R.LocMeasureCond_2 (Function.update Z α Z') z)
    (a : σ × Fin R.n → ℝ≥0) {t : ℝ≥0} (ha : ∀ j, a (α, j) = elim7 o t j) {δ : ℝ}
    (hδ : dist (W.ν 𝔭 (W.elimAux_26 o t (Z α))) (W.ν 𝔭 (W.elimAux_26 o t Z')) ≤ δ) :
    dist (W.ν 𝔭 (W.K Z a)) (W.ν 𝔭 (W.K (Function.update Z α Z') a)) ^ 2 ≤ 8 * δ * idealEqLog (W.K Z a) + 4 * δ ^ 2 := by
  have hF := FamA.famAux_2 h
  have hF' := FamA.famAux_2 h'
  set sumSm2 : σ × Fin R.n → ℝ≥0 := fun p => if p.1 = α then 0 else a p with hrestA
  have statement_eq_proof_type : W.K (Function.update Z α Z') sumSm2 = W.K Z sumSm2 := W.embeddingSubtypeEq hF' hF _ fun β ⟨j, hj⟩ =>
    Function.update_of_ne (fun e => hj (ite_eq_left e)) _ _
  obtain ⟨e, p⟩ := W.sumEqZeroGt hF a α ha
  obtain ⟨e', p'⟩ := W.sumEqZeroGt hF' a α ha
  rw [← hrestA] at e p
  rw [← hrestA, statement_eq_proof_type, Function.update_self] at e' p'
  have hcd : W.contEqFderiv 𝔭 (W.K Z sumSm2) (W.elimAux_26 o t (Z α)) = 0 := hc Z z h hz _ (W.rangeMembership_4 hF t α) _ ⟨sumSm2, rfl⟩
  have h4 := ProbabilityTheoryMeasurableIdTheory.distLePow_3 W hWeightedHomogComponent (p.trans p'.symm).le hδ
  rw [hcd, mul_zero, add_zero, ← e, ← e'] at h4
  have hω : idealEqLog (W.K Z sumSm2) ≤ idealEqLog (W.K Z a) := by
    refine abs_le_of_sq_le_sq' ?_ dist_nonneg |>.2
    rw [MetricCone.powEqRk (W.K Z a), e, MetricCone.hMatrixEq, p, ← MetricCone.powEqRk, ← MetricCone.powEqRk]
    linarith [sq_nonneg (idealEqLog (W.elimAux_26 o t (Z α)))]
  have h0 : 0 ≤ δ := dist_nonneg.trans hδ
  refine h4.trans ?_
  gcongr
end LimitGeometry
end APF.Ultralimits
end

section -- P.M67495
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.AsymptoticsIsLittleOLogIdAtTopTheory
open UFTopUnif
variable {R : UFTopUnif} {a b c : ℕ → ℕ}
variable {r : ℕ} {𝔭 𝔮 : valSr} {u v w : ℕ → ℕ}
/-- 逐步推得 (𝔭.finInf i : ℝ) ≤ 𝔭.u i。 -/ theorem multiplicityBound (hWeightedHomogComponent : 𝔭.SrLam R) : ∀ᶠ i in (R.U : Filter ℕ), (𝔭.finInf i : ℝ) ≤ 𝔭.u i := by
  filter_upwards [hWeightedHomogComponent.1] with i hu
  cases 𝔭 with
  | fin u => simp [valSr.finInf, valSr.u]
  | inf u => simpa [valSr.finInf] using one_le_two.trans hu
variable (W : DistGtValSubringFilterDepth R a b c)
end APF.Ultralimits.AsymptoticsIsLittleOLogIdAtTopTheory
end

section -- P.M66229
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.BddDeg
/-- 逐步推得 Real.log J ^ k ≤ J ^ s。 -/ theorem logLePow_6 (k : ℕ) {s : ℝ} (hs : 0 < s) : ∀ᶠ J : ℝ in atTop, Real.log J ^ k ≤ J ^ s := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop k hs).eventuallyLE, eventually_ge_atTop 0] with J h h₀
  rw [Real.rpow_natCast, Real.norm_of_nonneg (Real.rpow_nonneg h₀ s)] at h
  exact (le_abs_self _).trans h
/-- 证明对数的等式。 -/ theorem tendstoGtLog_17 (k : ℕ) : Tendsto (fun J : ℝ => Real.log J ^ k / J) atTop (𝓝 0) :=
  Real.isLittleO_pow_log_id_atTop.tendsto_div_nhds_zero
/-- 证明对数的等式。 -/ theorem tendstoGtLog_14 : Tendsto (fun J : ℝ => (Real.log J)⁻¹) atTop (𝓝 0) :=
  Real.tendsto_log_atTop.inv_tendsto_atTop
/-- 改写后证明 srMem atTop (𝓝 0) 的沿滤子的收敛性。 -/ theorem tendstoSubringMembership : Tendsto srMem atTop (𝓝 0) := by
  have := tendstoGtLog_14.pow 2
  rwa [zero_pow two_ne_zero] at this
variable {b : ℕ} {J : ℝ}
/-- 证明 (fun J : ℝ => Real.log J ^ b) atTop atTop 的沿滤子的收敛性。 -/ theorem tendstoGtLog_6 (hb : b ≠ 0) : Tendsto (fun J : ℝ => Real.log J ^ b) atTop atTop :=
  (tendsto_pow_atTop hb).comp Real.tendsto_log_atTop
/-- 逐步推得 (1 : ℝ) ≤ lePrimes b J。 -/ theorem oneLePowLogBoundLe (h : 3 ≤ Real.log J) : (1 : ℝ) ≤ lePrimes b J := (one_le_pow₀ (by linarith)).trans logBd17
/-- 逐步推得 lePrimes b J ≤ Real.log J ^ (b + 1)。 -/ theorem logBound_87 (h : 3 ≤ Real.log J) : lePrimes b J ≤ Real.log J ^ (b + 1) := by
  have one : 1 ≤ Real.log J ^ b := one_le_pow₀ (by linarith)
  have := Nat.ceil_lt_add_one (zero_le_one.trans one)
  rw [pow_succ]
  nlinarith
/-- 改写后证明极限的等式。 -/ theorem tendstoGtAtTop_51 (hb : b ≠ 0) (m : ℕ) {f : ℝ → ℝ} {κ : ℝ}
    (h : ∀ᶠ J in atTop, |f J - κ * (Real.log J ^ b) ^ m| ≤ 3 * srMem J * (Real.log J ^ b) ^ m) : Tendsto (fun J => f J / (lePrimes b J : ℝ) ^ m) atTop (𝓝 κ) := by
  have pos := (tendstoGtLog_6 hb).eventually_gt_atTop 0
  have first : Tendsto (fun J => f J / (Real.log J ^ b) ^ m) atTop (𝓝 κ) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
      (by simpa only [mul_zero] using tendstoSubringMembership.const_mul 3))
    filter_upwards [h, pos] with J hJA h₀
    rwa [Real.dist_eq, div_sub' (by positivity), abs_div, abs_of_pos (pow_pos h₀ m), div_le_iff₀ (by positivity), mul_comm _ κ]
  have second := (tendsto_nat_ceil_div_atTop.comp (tendstoGtLog_6 hb)).pow m
  have := first.div second (by simp)
  rw [one_pow, div_one] at this
  refine this.congr' (pos.mono fun J h₀ => ?_)
  simp only [Pi.div_apply, Function.comp, div_pow]
  exact div_div_div_cancel_right₀ (by positivity) _ _
end APF.Ultralimits.BddDeg
end
end

section -- P.M46456
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open Ultralimits
/-- 将 exact、normal组织成一组数据。 -/ structure FSF (X : mat7) (R : UFTopUnif) extends IndepH R where
  exact : ∀ᶠ p in R.filterPrimes, X p.2 (A.res p.2) R.n (ζ p) (mvPolynomialIff p.1)
  normal : ∀ᶠ p in R.filterPrimes, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod ((p.2 : ℕ) ^ R.n)) a, LocU (fun ω α => E α ω) →
      (ζ p E a).rankMes = ProbabilityTheory.gaussianReal 0 (RMA.radius (ζ p E a) ^ 2).toNNReal
end APF.PPM
end
end
