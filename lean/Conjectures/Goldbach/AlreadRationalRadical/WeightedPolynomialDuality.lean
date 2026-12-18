import Conjectures.Goldbach.AlreadRationalRadical.LabelledTensors
import Conjectures.Goldbach.AlreadRationalRadical.ChartPolynomialIdeals
import Conjectures.Goldbach.AlreadRationalRadical.WeightedWittCoordinates

/-! 按加权次数截取多项式空间，构造其对偶作用并利用维数比较确定核。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M35571 -/
section
open Finset
namespace APF
variable {V:Type} {X:V → Type} [Fintype V] [DecidableEq V] {E:Type} [Fintype E] [DecidableEq E]
  {en:E → Bool → V} {A B:E → Type} [∀ e, Fintype (A e)] [∀ e, DecidableEq (A e)] [∀ e, Fintype (B e)]
  [∀ e, DecidableEq (B e)] {S:(∀ v, X v) → ℚ}
/-- 要求y e=y' e -/
def Sub7 (en:E → Bool → V) (v:V) (y y': ∀ e, A e):Prop := ∀ e b, en e b = v → y e = y' e
/-- 赋予Sub7 en v y y'可判定性 -/
instance (en:E → Bool → V) (v:V) (y y': ∀ e, A e):Decidable (Sub7 en v y y') := by
  unfold Sub7; infer_instance
/-- 将applyMaps展开为二重和 -/
theorem logEqSum (T: ∀ v, X v → (∀ e, A e) → ℚ) (x: ∀ v, X v) :
    applyMaps T (logE en A) x = ∑ y: ∀ e, A e, ∏ v, ∑ w, if Sub7 en v w y then T v (x v) w else 0 := by
  simp only [applyMaps, prod_univ_sum, Fintype.piFinset_univ]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  simp only [prod_ite_zero, mem_univ, true_imp_iff]
  rw [Fintype.sum_eq_single fun e => z (en e false) e]
  · have:(∀ v, Sub7 en v (z v) fun e => z (en e false) e) ↔ ∀ e, z (en e false) e = z (en e true) e := by
      refine ⟨fun h e => (h _ e true rfl).symm, ?_⟩
      rintro h _ e (_ | _) rfl
      exacts [rfl, (h e).symm]
    simp [logE, this]
  · intro y hy
    exact ite_eq_right fun h => hy (funext fun e => (h _ e false rfl).symm)
/-- 选取a满足ℤ -/
theorem MaxH.xMemC (h:MaxH S (logE en A)): ∃ a: ∀ v, X v → (∀ e, A e) → ℤ,
    (∀ v x y y', Sub7 en v y y' → a v x y = a v x y') ∧ ∀ x, S x = ∑ y, ∏ v, (a v (x v) y:ℚ) := by
  obtain ⟨T, hT⟩ := h
  refine ⟨fun v x y => ∑ w, if Sub7 en v w y then T v x w else 0, fun v x y y' h => ?_, fun x => ?_⟩
  · refine sum_congr rfl fun w _ => if_congr ?_ rfl rfl
    exact forall₃_congr fun e b he => by rw [h e b he]
  · simp only [hT, logEqSum, Int.cast_sum, Int.cast_ite, Int.cast_zero]
/-- 反证得MaxH S (logE en A) -/
theorem MaxH.logE26 [∀ e, Nonempty (A e)] (a: ∀ v, X v → (∀ e, A e) → ℤ)
    (ha: ∀ v x y y', Sub7 en v y y' → a v x y = a v x y') (h: ∀ x, S x = ∑ y, ∏ v, (a v (x v) y:ℚ)) :
    MaxH S (logE en A) := by
  obtain ⟨y₀⟩:Nonempty (∀ e, A e) := inferInstance
  refine ⟨fun v x w => if ∀ e, (∀ b, en e b ≠ v) → w e = y₀ e then a v x w else 0, fun x => ?_⟩
  rw [h, logEqSum]
  refine sum_congr rfl fun y _ => prod_congr rfl fun v _ => ?_
  beta_reduce
  have hs:Sub7 en v (fun e => if ∀ b, en e b ≠ v then y₀ e else y e) y :=
    fun e b he => ite_eq_right fun h => h b he
  rw [Fintype.sum_eq_single fun e => if ∀ b, en e b ≠ v then y₀ e else y e]
  · rw [ite_eq_left hs, ite_eq_left fun e he => ite_eq_left he, ha v _ _ _ hs]
  · intro w hw
    split_ifs with h1 h2
    · refine absurd (funext fun e => ?_) hw
      split_ifs with he
      · exact h2 e he
      · push Not at he
        exact he.elim (h1 e)
    · simp
    · rfl
/-- 逐项得MaxH S (logE en A) -/
theorem MaxH.logE11 [∀ e, Nonempty (A e)] {F:Type} [Fintype F] (loc:F → V)
    (a: ∀ f, X (loc f) → (∀ e, A e) → ℤ) (ha: ∀ f x y y', Sub7 en (loc f) y y' → a f x y = a f x y')
    (h: ∀ x, S x = ∑ y, ∏ f, (a f (x (loc f)) y:ℚ)):MaxH S (logE en A) := by
  refine MaxH.logE26 (fun v x y => ∏ f, if hf:loc f = v then a f (hf ▸ x) y else 1)
    (fun v x y y' hy => prod_congr rfl fun f _ => ?_) fun x => ?_
  · split_ifs with hf
    · subst hf
      exact ha f _ _ _ hy
    · rfl
  · rw [h]
    refine sum_congr rfl fun y _ => ?_
    simp only [← Int.cast_prod]
    rw [prod_comm]
    refine congrArg _ (prod_congr rfl fun f _ => ?_)
    rw [Fintype.prod_eq_single (loc f)]
    · simp
    · exact fun v hvAux => dite_eq_right hvAux.symm
/-- 构造MaxH所需见证 -/
theorem logGt2 {E':Type} [Fintype E'] [DecidableEq E'] {A:E' → Type} [∀ e, Fintype (A e)]
    [∀ e, DecidableEq (A e)] (r:E' → E)
    (h: ∀ e, ∏ e' with r e' = e, Fintype.card (A e') ≤ Fintype.card (B e)) :
    MaxH (logE (fun e' => en (r e')) A) (logE en B) := by
  have hι: ∀ e, Nonempty ((∀ e':{e' // r e' = e}, A e') ↪ B e) := fun e => by
    refine Function.Embedding.nonempty_of_card_le (le_of_eq_of_le ?_ (h e))
    rw [Fintype.card_pi, prod_subtype (F := inferInstance) (p := fun e' => r e' = e) _ (by simp)]
  obtain ⟨ι⟩:Nonempty (∀ e, (∀ e':{e' // r e' = e}, A e') ↪ B e) := inferInstance
  refine MaxH.sub' (fun _ z e => ι e fun e' => z e') fun z => if_congr ?_ rfl rfl
  simp only [EmbeddingLike.apply_eq_iff_eq, funext_iff]
  exact ⟨fun h e e' => by have := h e'; rwa [e'.2] at this, fun h e' => h _ ⟨e', rfl⟩⟩
/-- 化简得MaxH (logE en A) (logE en B) -/
theorem log93 (h: ∀ e, Fintype.card (A e) ≤ Fintype.card (B e)):MaxH (logE en A) (logE en B) :=
  logGt2 id fun e => by simpa [filter_eq'] using h e
/-- 验证张量赋值的MaxH -/
abbrev LogH (en:E → Bool → V) (S:(∀ v, X v) → ℚ) (n:E → ℕ):Prop :=
  MaxH S (logE en fun e => Fin (n e))
variable [∀ v, Fintype (X v)] {n n':E → ℕ}
omit [(v : V) → Fintype (X v)] in
/-- 构造LogH所需见证 -/
theorem LogH.aevalIff [Nonempty V]:LogH en (0:(∀ v, X v) → ℚ) n :=
  ⟨fun _ _ _ => 0, fun _ => by simp [applyMaps]⟩
omit [(v : V) → Fintype (X v)] in
/-- 化简验证LogH -/
theorem LogH.ackMem:LogH en (1:(∀ v, X v) → ℚ) fun _ => 1 :=
  MaxH.sub' (fun _ _ _ => 0) fun _ => by simp [logE]
omit [(v : V) → Fintype (X v)] in
/-- 化简得LogH en S n' -/
theorem LogH.mono (h:LogH en S n) (hn: ∀ e, n e ≤ n' e):LogH en S n' :=
  h.trans (log93 (by simpa using hn))
omit [(v : V) → Fintype (X v)] in
/-- 化简证LogH对积的封闭性 -/
protected theorem LogH.kronMapEqTr {Y:V → Type} [∀ v, Fintype (Y v)] {T:(∀ v, Y v) → ℚ} (h:LogH en S n)
    (h':LogH en T n'):LogH en (tensKron S T) fun e => n e*n' e := by
  have h1:MaxH (tensKron (logE en fun e => Fin (n e)) (logE en fun e => Fin (n' e)))
      (logE en fun e => Fin (n e) × Fin (n' e)) :=
    MaxH.sub' (fun _ z e => (z.1 e, z.2 e)) fun z => by
      simp only [tensKron, logE, Prod.mk.injEq, forall_and, ite_and, ite_mul, one_mul, zero_mul]
  exact ((MaxH.kronMapEqTr h h').trans h1).trans (log93 (by simp))
/-- 按定义证连乘保持LogH -/
protected theorem LogH.intA {ι:Type} [Fintype ι] [DecidableEq ι] {X:ι → V → Type} [∀ i v, Fintype (X i v)]
    {S: ∀ i, (∀ v, X i v) → ℚ} {n:ι → E → ℕ} (h: ∀ i, LogH en (S i) (n i)) :
    LogH en (intA S) fun e => ∏ i, n i e := by
  have h1:MaxH (intA fun i => logE en fun e => Fin (n i e)) (logE en fun e => ∀ i, Fin (n i e)) :=
    MaxH.sub' (fun _ z e i => z i e) fun z => by
      simp only [intA, logE, prod_ite_zero, mem_univ, true_imp_iff, prod_const_one, funext_iff]
      exact if_congr forall_comm rfl rfl
  exact ((MaxH.intA h).trans h1).trans (log93 (by simp))
end APF
end

/- P.M01807 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.valAuxL
/-- 将积分化为v -/
theorem gsEqV (v:ℝ≥0): ∫ t, t^2 ∂gaussianReal 0 v = v := by
  have var := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at var
  simpa using var
/-- 把gaussianReal化为映射 -/
theorem gsRealId2 (σ:ℝ):gaussianReal 0 (σ^2).toNNReal = (gaussianReal 0 1).map (σ * ·) := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg σ))
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω}
section One
variable {X:Ω → ℝ} {v:ℝ≥0} (hX:Measurable X) (h:μ.map X = gaussianReal 0 v)
include hX h
/-- 改写得MemLp X 2 μ -/
theorem memLp2:MemLp X 2 μ := by
  have := memLp_id_gaussianReal (μ := 0) (v := v) 2
  rw [← h] at this
  exact this.comp_of_map hX.aemeasurable
/-- 改写得∫ ω,X ω^2∂μ=v -/
theorem intgEqIoi: ∫ ω, X ω^2 ∂μ = v := by
  rw [← gsEqV, ← h, integral_map hX.aemeasurable (by fun_prop)]
/-- 证明Real.exp (t*X ω)可积 -/
theorem intgGtExp2 (t:ℝ):Integrable (fun ω => Real.exp (t*X ω)) μ := by
  have := integrable_exp_mul_gaussianReal (μ := 0) (v := v) t
  rw [← h] at this
  exact this.comp_measurable hX
/-- 把积分化为指数 -/
theorem exp75: ∫ ω, Real.exp (X ω) ∂μ = Real.exp ((∫ ω, X ω^2 ∂μ)/2) := by
  have := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) 1
  rw [← h, mgf_id_map hX.aemeasurable] at this
  simpa [mgf, intgEqIoi hX h] using this
end One
/-- 逐项，把幂的积分化为和式 -/
theorem sum430 {ι:Type*} [Fintype ι] {X:ι → Ω → ℝ} (h: ∀ i, MemLp (X i) 2 μ) (c:ι → ℝ) :
    ∫ ω, (∑ i, c i*X i ω)^2 ∂μ = ∑ i, ∑ k, c i*c k * ∫ ω, X i ω*X k ω ∂μ := by
  have int: ∀ i k, Integrable (fun ω => c i*c k*(X i ω*X k ω)) μ :=
    fun i k => ((h i).integrable_mul (h k)).const_mul _
  simp only [← integral_const_mul]
  simp only [← integral_finsetSum _ fun k _ => int _ k]
  rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => int i k]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
/-- 选取v实现映射等式 -/
theorem addEqGsReal (ν:Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (h: ∀ a b:ℝ≥0, ∃ v:ℝ≥0, ν.map (fun p => (a:ℝ)*p.1+b*p.2) = gaussianReal 0 v) (s t:ℝ) :
    ∃ v:ℝ≥0, ν.map (fun p => s*p.1+t*p.2) = gaussianReal 0 v := by
  obtain ⟨v₁, fst⟩ := h 1 0
  obtain ⟨v₂, snd⟩ := h 0 1
  simp only [NNReal.coe_one, NNReal.coe_zero, one_mul, zero_mul, add_zero, zero_add] at fst snd
  have all:IntgExp ν :=
    monoProp (intgGtExp2 measurable_fst fst) (intgGtExp2 measurable_snd snd)
  have m₁ := memLp2 measurable_fst fst
  have m₂ := memLp2 measurable_snd snd
  set Q:ℝ → ℝ → ℝ := fun s t => ∫ p, (s*p.1+t*p.2)^2 ∂ν with hQ
  have form: ∀ s t, Q s t = s^2*v₁+2*s*t * ∫ p, p.1*p.2 ∂ν+t^2*v₂ := fun s t => by
    have i₁ := m₁.integrable_sq.const_mul (s^2)
    have i₂:Integrable (fun p:ℝ × ℝ => 2*s*t*(p.1*p.2)) ν := (m₁.integrable_mul m₂).const_mul _
    have i₁₂:Integrable (fun p:ℝ × ℝ => s^2*p.1^2+2*s*t*(p.1*p.2)) ν := i₁.add i₂
    have i₃ := m₂.integrable_sq.const_mul (t^2)
    rw [← intgEqIoi measurable_fst fst, ← intgEqIoi measurable_snd snd, ← integral_const_mul,
      ← integral_const_mul, ← integral_const_mul, ← integral_add i₁ i₂, ← integral_add i₁₂ i₃]
    exact integral_congr_ae (.of_forall fun p => by ring)
  have univA12: ∀ s > 0, ∀ t > 0, exp35 ν s t = Real.exp (Q s t/2) := fun s hs t ht => by
    obtain ⟨v, hvAux⟩ := h ⟨s, hs.le⟩ ⟨t, ht.le⟩
    exact exp75 (by fun_prop) hvAux
  have hnormalSpan: ∀ s t, exp35 ν s t = Real.exp (Q s t/2) := fun s t => by
    have opTgt: ∀ u:ℝ, ∀ᶠ τ in 𝓝 (0:ℝ), 0 < 1+τ*u := fun u =>
      (by fun_prop:Continuous fun τ:ℝ => 1+τ*u).continuousAt.eventually (lt_mem_nhds (by simp))
    have analyticAtGtPolynomial:AnalyticOnNhd ℝ (fun τ => Real.exp (Q (1+τ*(s-1)) (1+τ*(t-1))/2)) Set.univ := by
      simp only [form]
      intro τ _
      fun_prop
    have eq := (all.analyticGtExp (s-1) (t-1)).eq_of_eventuallyEq analyticAtGtPolynomial (z₀ := 0)
      (((opTgt (s-1)).and (opTgt (t-1))).mono fun τ hτ => univA12 _ hτ.1 _ hτ.2)
    simpa using congrFun eq 1
  have line: ∀ (τ:ℝ) (p:ℝ × ℝ), τ*(s*p.1+t*p.2) = τ*s*p.1+τ*t*p.2 := fun τ p => by ring
  have nonneg:0 ≤ Q s t := integral_nonneg fun _ => sq_nonneg _
  refine ⟨(Q s t).toNNReal, ?_⟩
  rw [← Measure.map_id (μ := gaussianReal 0 _)]
  refine allSetEq (by fun_prop) measurable_id (fun τ => by simpa only [line] using all _ _) ?_
  funext τ
  rw [mgf_id_gaussianReal, mgf]
  simp only [line]
  refine (hnormalSpan _ _).trans (congrArg Real.exp ?_)
  rw [Real.coe_toNNReal _ nonneg, form, form]
  ring
variable [IsProbabilityMeasure μ] {ι:Type*} [Fintype ι] {X:ι → Ω → ℝ} (hX: ∀ i, Measurable (X i))
  (h: ∀ a:ι → ℝ≥0, ∃ v:ℝ≥0, μ.map (fun ω => ∑ i, (a i:ℝ)*X i ω) = gaussianReal 0 v)
include hX h
/-- 选取v实现映射等式 -/
theorem comapEqMvP (c:ι → ℝ): ∃ v:ℝ≥0, μ.map (fun ω => ∑ i, c i*X i ω) = gaussianReal 0 v := by
  let pair:Ω → ℝ × ℝ := fun ω => (∑ i, ((c i).toNNReal:ℝ)*X i ω, ∑ i, ((-c i).toNNReal:ℝ)*X i ω)
  have measGt:Measurable pair := by fun_prop
  have cone: ∀ a b:ℝ≥0, ∃ v:ℝ≥0,
      (μ.map pair).map (fun p => (a:ℝ)*p.1+b*p.2) = gaussianReal 0 v := fun a b => by
    refine (h fun i => a*(c i).toNNReal+b*(-c i).toNNReal).imp fun v hvAux => ?_
    rw [← hvAux, Measure.map_map (by fun_prop) measGt]
    congr 1
    funext ω
    simp only [pair, Function.comp, Finset.mul_sum, ← Finset.sum_add_distrib, NNReal.coe_add, NNReal.coe_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine (addEqGsReal (μ.map pair) cone 1 (-1)).imp fun v hvAux => ?_
  rw [← hvAux, Measure.map_map (by fun_prop) measGt]
  congr 1
  funext ω
  simp only [pair, Function.comp, Finset.mul_sum, ← Finset.sum_add_distrib, Real.coe_toNNReal']
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← max_zero_sub_max_neg_zero_eq_self (c i)]
  ring
/-- 将映射写作gaussianReal值 -/
theorem sumEqReal2 (c:ι → ℝ):μ.map (fun ω => ∑ i, c i*X i ω) =
    gaussianReal 0 (∑ i, ∑ k, c i*c k * ∫ ω, X i ω*X k ω ∂μ).toNNReal := by
  classical
  have sq: ∀ i, MemLp (X i) 2 μ := fun i => by
    obtain ⟨v, hvAux⟩ := comapEqMvP hX h (Pi.single i 1)
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hvAux
    exact memLp2 (hX i) hvAux
  obtain ⟨v, hvAux⟩ := comapEqMvP hX h c
  rw [← sum430 sq, intgEqIoi (by fun_prop) hvAux, Real.toNNReal_coe, hvAux]
end APF.PPM.valAuxL
end
end

/- P.M86421 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.NegTop
variable {ρ κ α:Type} [Fintype ρ] [Fintype κ]
/-- 要求MatNegLog含nonneg及supp -/
structure MatNegLog (v:Matrix ρ κ ℤ) (π:ρ → κ → ℝ):Prop where
  nonneg: ∀ r i, 0 ≤ π r i
  supp: ∀ r i, v r i = 0 → π r i = 0
  total: ∑ r, ∑ i, π r i = 1
/-- 用二重和定义negLog -/
def negLog (π:ρ → κ → ℝ):ℝ := ∑ r, Real.negMulLog (∑ i, π r i)
variable {v:Matrix ρ κ ℤ} {π:ρ → κ → ℝ}
/-- 素数泛函中有0≤∑i,π r i -/
theorem MatNegLog.sumNonneg4 (h:MatNegLog v π) (r:ρ):0 ≤ ∑ i, π r i := sum_nonneg fun i _ => h.nonneg r i
/-- 素数泛函中有∑i,π r i≤1 -/
theorem MatNegLog.sumLeOne11 (h:MatNegLog v π) (r:ρ): ∑ i, π r i ≤ 1 :=
  h.total ▸ single_le_sum (f := fun r => ∑ i, π r i) (fun r _ => h.sumNonneg4 r) (mem_univ r)
/-- 素数泛函中有π r i≤1 -/
theorem MatNegLog.finLeOne (h:MatNegLog v π) (r:ρ) (i:κ):π r i ≤ 1 :=
  (single_le_sum (fun i _ => h.nonneg r i) (mem_univ i)).trans (h.sumLeOne11 r)
/-- 由sum_le_sum推得sumBd60 -/
theorem MatNegLog.sumBd60 (h:MatNegLog v π) (β:κ → ℝ): ∑ i, (∑ r, π r i)*β i ≤ ∑ i, |β i| := by
  refine sum_le_sum fun i _ => ?_
  have h0 (i:κ):0 ≤ ∑ r, π r i := sum_nonneg fun r _ => h.nonneg r i
  have h1: ∑ r, π r i ≤ 1 := by
    rw [← h.total, sum_comm]
    exact single_le_sum (f := fun i => ∑ r, π r i) (fun i _ => h0 i) (mem_univ i)
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (h0 i)).trans (mul_le_of_le_one_left (abs_nonneg _) h1)
/-- 用对数和控制差 -/
theorem MatNegLog.unifLeCard (h:MatNegLog v π) :
    logEntropy v π-negLog π ≤ ∑ r, ∑ i, (abs (Real.log |(v r i:ℝ)|)+1) := by
  have h1:0 ≤ negLog π := sum_nonneg fun r _ => Real.negMulLog_nonneg (h.sumNonneg4 r) (h.sumLeOne11 r)
  refine (sub_le_self _ h1).trans (sum_le_sum fun r _ => sum_le_sum fun i _ => add_le_add ?_ ?_)
  · exact (mul_le_mul_of_nonneg_left (le_abs_self _) (h.nonneg r i)).trans
      (mul_le_of_le_one_left (abs_nonneg _) (h.finLeOne r i))
  · linarith [Real.negMulLog_le_one_sub_self (h.nonneg r i), h.nonneg r i]
/-- 反证得Fintype.card ρ*ν r=1 -/
theorem cardEqOne3 {ν:ρ → ℝ} (h0: ∀ r, 0 ≤ ν r) (h1: ∑ r, ν r = 1)
    (h:Real.log (Fintype.card ρ) ≤ ∑ r, Real.negMulLog (ν r)) (r:ρ):Fintype.card ρ*ν r = 1 := by
  have hb:(0:ℝ) < Fintype.card ρ := by exact_mod_cast Fintype.card_pos_iff.2 ⟨r⟩
  set b:ℝ := (Fintype.card ρ:ℝ) with hBEqMat
  by_contra hr
  have hlt: ∑ r, Real.negMulLog (b*ν r) < ∑ r, (1-b*ν r) :=
    sum_lt_sum (fun r _ => Real.negMulLog_le_one_sub_self (mul_nonneg hb.le (h0 r)))
      ⟨r, mem_univ r, Real.negMulLog_lt_one_sub_self (mul_nonneg hb.le (h0 r)) hr⟩
  simp only [Real.negMulLog_mul, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, h1, sum_const, card_univ,
    nsmul_eq_mul, ← hBEqMat] at hlt
  rw [Real.negMulLog] at hlt
  nlinarith [mul_le_mul_of_nonneg_left h hb.le]
/-- 环化简，将logEntropy化为积 -/
theorem mulEqLog5 (h:MatNegLog v π) (b:ℝ) :
    logEntropy v (fun r i => b*π r i) = b*(logEntropy v π-Real.log b) := by
  have h1: ∑ r, ∑ i, π r i*Real.negMulLog b = Real.negMulLog b := by
    simp only [← sum_mul, h.total, one_mul]
  simp only [logEntropy, Real.negMulLog_mul, sum_add_distrib, h1, mul_assoc, ← mul_sum]
  rw [Real.negMulLog]
  ring
/-- 展开证negLog连续 -/
theorem cont61:Continuous (negLog:(ρ → κ → ℝ) → ℝ) := by
  unfold negLog
  fun_prop
/-- 展开证函数连续 -/
theorem cont31 (v:Matrix ρ κ ℤ):Continuous fun π:ρ → κ → ℝ => logEntropy v π := by
  unfold logEntropy
  fun_prop
/-- 选取π₀满足MatNegLog -/
theorem exTendsto (u:Ultrafilter α) {π:α → ρ → κ → ℝ} (h: ∀ᶠ p in u, MatNegLog v (π p)) :
    ∃ π₀, MatNegLog v π₀ ∧ Tendsto π u (𝓝 π₀) := by
  obtain ⟨π₀, -, hπ⟩ := (isCompact_Icc (a := (0:ρ → κ → ℝ)) (b := 1)).ultrafilter_le_nhds (u.map π)
    (le_principal_iff.2 (h.mono fun p hp => ⟨fun r i => hp.nonneg r i, fun r i => hp.finLeOne r i⟩))
  have hπ':Tendsto π u (𝓝 π₀) := hπ
  have he (r:ρ) (i:κ):Tendsto (fun p => π p r i) u (𝓝 (π₀ r i)) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hπ' r) i
  refine ⟨π₀, ⟨fun r i => ge_of_tendsto (he r i) (h.mono fun p hp => hp.nonneg r i), fun r i hvAux => ?_, ?_⟩, hπ'⟩
  · exact tendsto_nhds_unique (he r i) (tendsto_const_nhds.congr' (h.mono fun p hp => (hp.supp r i hvAux).symm))
  · exact tendsto_nhds_unique (tendsto_finsetSum _ fun r _ => tendsto_finsetSum _ fun i _ => he r i)
      (tendsto_const_nhds.congr' (h.mono fun p hp => hp.total.symm))
/-- 选取矩阵满足IsRowAllocation -/
theorem tendstoGt16 (u:Ultrafilter α) {π:α → ρ → κ → ℝ} {L:α → ℝ} (hL:Tendsto L u atTop) {K:ℝ}
    (h: ∀ᶠ p in u, MatNegLog v (π p) ∧ L p*(Real.log (Fintype.card ρ)-negLog (π p)) ≤ K) :
    ∃ w:Matrix ρ κ ℝ, IsRowAllocation v (fun i => ∑ r, w r i) w ∧
      (∀ i, Tendsto (fun p => (Fintype.card ρ:ℝ) * ∑ r, π p r i) u (𝓝 (∑ r, w r i))) ∧
      Tendsto (fun p => Fintype.card ρ*(logEntropy v (π p)-negLog (π p))) u (𝓝 (logEntropy v w)) := by
  obtain ⟨π₀, h₀, hπ⟩ := exTendsto u (h.mono fun p hp => hp.1)
  have hH:Tendsto (fun p => negLog (π p)) u (𝓝 (negLog π₀)) := (cont61.tendsto π₀).comp hπ
  have diffExp:Real.log (Fintype.card ρ) ≤ negLog π₀ := by
    have hK:Tendsto (fun p => K/L p) u (𝓝 0) := tendsto_const_nhds.div_atTop hL
    refine sub_nonpos.1 (le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hH) hK ?_)
    filter_upwards [h, hL.eventually_gt_atTop 0] with p hp hp0
    exact (le_div_iff₀' hp0).2 hp.2
  have hu := cardEqOne3 h₀.sumNonneg4 h₀.total diffExp
  have memSpanPair:negLog π₀ = Real.log (Fintype.card ρ) := by
    have (r:ρ):Real.negMulLog (∑ i, π₀ r i) = (∑ i, π₀ r i)*Real.log (Fintype.card ρ) := by
      rw [Real.negMulLog, eq_inv_of_mul_eq_one_right (hu r), Real.log_inv]
      ring
    simp only [negLog, this, ← sum_mul, h₀.total, one_mul]
  refine ⟨fun r i => Fintype.card ρ*π₀ r i, ⟨fun r i => mul_nonneg (Nat.cast_nonneg _) (h₀.nonneg r i),
    fun r i hvAux => by rw [h₀.supp r i hvAux, mul_zero], fun r => by rw [← mul_sum, hu r], fun _ => rfl⟩, fun i => ?_, ?_⟩
  · rw [← mul_sum]
    exact (tendsto_finsetSum _ fun r _ => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hπ r) i).const_mul _
  · rw [mulEqLog5 h₀, ← memSpanPair]
    exact ((((cont31 v).tendsto π₀).comp hπ).sub hH).const_mul _
end APF.FlatR.NegTop
end
end

/- P.M28137 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
variable {p:ℕ} [Fact p.Prime] {ι:Type} {dep:ι → ℕ}
/-- 用p控制0:ℝ -/
private theorem castPosOutLt:(0:ℝ) < p := Nat.cast_pos.2 (Fact.out:p.Prime).pos
omit [Fact p.Prime] in
/-- 将idlEqP化为积 -/
private theorem finsuppEqMul (ω:ι → ℝ) (v:inrE dep) (k:ℕ) :
    idlEqP p ω (Finsupp.single v k) = k*(ω v.1.1*natBd p v) := by
  rw [idlEqP, Finsupp.weight_single, nsmul_eq_mul]
omit [Fact p.Prime] in
/-- 维特坐标中idlEqP为零 -/
private theorem depEqZero3 (ω:ι → ℝ):idlEqP p ω (0:ProjH dep) = 0 := map_zero _
omit [Fact p.Prime] in
/-- 将idlEqP p ω a展开为有限和 -/
private theorem supp6 (ω:ι → ℝ) (a:ProjH dep) :
    idlEqP p ω a = ∑ v ∈ a.support, (a v:ℝ)*(ω v.1.1*natBd p v) := by
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
omit [Fact p.Prime] in
/-- 维特坐标中domDeg为零 -/
private theorem depEqZero [DecidableEq ι] (l:ι):domDeg p (0:ProjH dep) l = 0 := map_zero _
omit [Fact p.Prime] in
/-- 证明domDeg保持加法 -/
private theorem add15 [DecidableEq ι] (a b:ProjH dep) (l:ι):domDeg p (a+b) l = domDeg p a l+domDeg p b l :=
  map_add _ _ _
omit [Fact p.Prime] in
/-- 改写求domDeg的值 -/
private theorem finsuppEqSingle [DecidableEq ι] (v:inrE dep) (k:ℕ) (l:ι) :
    domDeg p (Finsupp.single v k) l = if v.1.1 = l then k*p^v.1.2 else 0 := by
  rw [domDeg, Finsupp.weight_single, smul_eq_mul, mul_ite, mul_zero]
/-- 维特坐标中有0<natBd p v -/
theorem valPos16 (v:inrE dep):0 < natBd p v := by
  exact div_pos (pow_pos castPosOutLt _) (pow_pos castPosOutLt _)
omit [Fact (Nat.Prime p)] in
/-- 证明idlEqP保持加法 -/
theorem mLeAdd (ω:ι → ℝ) (a b:ProjH dep):idlEqP p ω (a+b) = idlEqP p ω a+idlEqP p ω b := map_add _ _ _
/-- 改写得0≤idlEqP p ω a -/
theorem degNonneg {ω:ι → ℝ} (h: ∀ l, 0 ≤ ω l) (a:ProjH dep):0 ≤ idlEqP p ω a := by
  rw [supp6]
  exact Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (h _) (valPos16 v).le)
/-- 比较idlEqP在ω和ω'处 -/
theorem suppLeSumLe {ω ω':ι → ℝ} (h: ∀ l, ω l ≤ ω' l) (a:ProjH dep):idlEqP p ω a ≤ idlEqP p ω' a := by
  rw [supp6, supp6]
  exact Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h _) (valPos16 v).le) (Nat.cast_nonneg _)
omit [Fact (Nat.Prime p)] in
/-- 将idlEqP p ω a展开为求和 -/
theorem depE [Fintype ι] [DecidableEq ι] (ω:ι → ℝ) (a:ProjH dep) :
    idlEqP p ω a = ∑ l, ω l*((domDeg p a l:ℝ)*p/(p:ℝ)^dep l) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [depEqZero3, depEqZero]
  | add a b ha hb =>
    rw [mLeAdd, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [add15]; push_cast; ring
  | single v k =>
    rw [finsuppEqMul, Finset.sum_eq_single v.1.1]
    · rw [finsuppEqSingle, ite_eq_left rfl, natBd]; push_cast; ring
    · intro l _ hl
      rw [finsuppEqSingle, ite_eq_right hl.symm]; simp
    · simp
/-- 由mLeAdd推得depBd4 -/
theorem depBd4 [Finite ι] (γ:ℝ):{a:ProjH dep | idlEqP p 1 a ≤ γ}.Finite := by
  classical
  let b:ProjH dep := Finsupp.equivFunOnFinite.symm fun v => ⌈γ/natBd p v⌉₊
  refine (Set.finite_Iic b).subset fun a ha v => ?_
  have hsplit:idlEqP p 1 a = idlEqP p 1 (a.erase v)+idlEqP p 1 (Finsupp.single v (a v)) := by
    rw [← mLeAdd, Finsupp.erase_add_single]
  have hrestA:0 ≤ idlEqP p 1 (a.erase v) := degNonneg (fun _ => zero_le_one) _
  have hvAux:(a v:ℝ)*natBd p v ≤ γ := by
    have ha':idlEqP p 1 a ≤ γ := ha
    rw [hsplit, finsuppEqMul, Pi.one_apply, one_mul] at ha'
    linarith
  have hceil:(a v:ℝ) ≤ (⌈γ/natBd p v⌉₊ : ℕ) := ((le_div_iff₀ (valPos16 v)).2 hvAux).trans (Nat.le_ceil _)
  exact_mod_cast hceil
section ring
variable {K:Type} [CommRing K] {ω:ι → ℝ} {γ γ':ℝ} {Q R:psIdl K dep}
omit [Fact (Nat.Prime p)] in
/-- 按定义证属于smDep的判据 -/
theorem depIffSupp:Q ∈ smDep p dep K ω γ ↔ ∀ a ∈ Q.support, idlEqP p ω a ≤ γ := Iff.rfl
omit [Fact (Nat.Prime p)] in
/-- 按定义证属于smDep6的判据 -/
theorem depIffSupp4:Q ∈ smDep6 p dep K ω γ ↔ ∀ a ∈ Q.support, idlEqP p ω a < γ := Iff.rfl
omit [Fact (Nat.Prime p)] in
/-- 按定义证属于smDep3的判据 -/
theorem depIffSupp3:Q ∈ smDep3 p dep K ω γ ↔ ∀ a ∈ Q.support, γ ≤ idlEqP p ω a := Iff.rfl
omit [Fact (Nat.Prime p)] in
/-- 按定义证属于smDep7的判据 -/
theorem depIffSupp5:Q ∈ smDep7 p dep K ω γ ↔ ∀ a ∈ Q.support, γ < idlEqP p ω a := Iff.rfl
omit [Fact (Nat.Prime p)] in
/-- 按定义证属于smDep2的判据 -/
theorem depIffSupp2:Q ∈ smDep2 p dep K ω γ ↔ ∀ a ∈ Q.support, idlEqP p ω a = γ := Iff.rfl
/-- 选取b使a=b+c -/
theorem suppEqAdd {a:ProjH dep} (ha:a ∈ (Q*R).support) :
    ∃ b ∈ Q.support, ∃ c ∈ R.support, a = b+c := by
  classical
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul Q R ha)
  exact ⟨b, hb, c, hc, rfl⟩
omit [Fact (Nat.Prime p)] in
/-- 推出Q*R∈smDep p dep K ω (γ+γ') -/
theorem mulDep (h:Q ∈ smDep p dep K ω γ) (h':R ∈ smDep p dep K ω γ'):Q*R ∈ smDep p dep K ω (γ+γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := suppEqAdd ha
  exact (mLeAdd ω b c).trans_le (add_le_add (depIffSupp.1 h b hb) (depIffSupp.1 h' c hc))
omit [Fact (Nat.Prime p)] in
/-- 按定义证Q*R属于smDep3 -/
theorem mulDep4 (h:Q ∈ smDep3 p dep K ω γ) (h':R ∈ smDep3 p dep K ω γ'):Q*R ∈ smDep3 p dep K ω (γ+γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := suppEqAdd ha
  exact (add_le_add (depIffSupp3.1 h b hb) (depIffSupp3.1 h' c hc)).trans_eq (mLeAdd ω b c).symm
omit [Fact (Nat.Prime p)] in
/-- 按定义证Q*R属于smDep7 -/
theorem mulDep6 (h:Q ∈ smDep7 p dep K ω γ) (h':R ∈ smDep3 p dep K ω γ'):Q*R ∈ smDep7 p dep K ω (γ+γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := suppEqAdd ha
  exact (add_lt_add_of_lt_of_le (depIffSupp5.1 h b hb) (depIffSupp3.1 h' c hc)).trans_eq (mLeAdd ω b c).symm
omit [Fact (Nat.Prime p)] in
/-- 由同余性证Q*R属于smDep2 -/
theorem mulDep3 (h:Q ∈ smDep2 p dep K ω γ) (h':R ∈ smDep2 p dep K ω γ'):Q*R ∈ smDep2 p dep K ω (γ+γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := suppEqAdd ha
  exact (mLeAdd ω b c).trans (congrArg₂ (· + ·) (depIffSupp2.1 h b hb) (depIffSupp2.1 h' c hc))
omit [Fact p.Prime] in
/-- 改写得idlEqP p ω a=0 -/
private theorem valEqZero480 {a:ProjH dep} (ha:a ∈ (1:psIdl K dep).support):idlEqP p ω a = 0 := by
  rw [← C_1] at ha
  rw [WVD.WtEqZero.aEqZero4 ha, depEqZero3]
omit [Fact (Nat.Prime p)] in
/-- 推出Q^k∈smDep p dep K ω (k*γ) -/
theorem powDep (h:Q ∈ smDep p dep K ω γ) (k:ℕ):Q^k ∈ smDep p dep K ω (k*γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact depIffSupp.2 fun a ha => (valEqZero480 ha).le
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mulDep ih h
omit [Fact (Nat.Prime p)] in
/-- 推出Q^k∈smDep3 p dep K ω (k*γ) -/
theorem powDep5 (h:Q ∈ smDep3 p dep K ω γ) (k:ℕ):Q^k ∈ smDep3 p dep K ω (k*γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact depIffSupp3.2 fun a ha => (valEqZero480 ha).ge
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mulDep4 ih h
omit [Fact (Nat.Prime p)] in
/-- 推出Q^k∈smDep2 p dep K ω (k*γ) -/
theorem powDep2 (h:Q ∈ smDep2 p dep K ω γ) (k:ℕ):Q^k ∈ smDep2 p dep K ω (k*γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact depIffSupp2.2 fun a ha => valEqZero480 ha
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mulDep3 ih h
variable [Fintype ι] [DecidableEq ι]
/-- 选取b实现idlEqP p ω a等式 -/
private theorem subE176 {I a:ProjH dep} (ha:a ∈ (D p K I Q).support) (ω:ι → ℝ) :
    ∃ b ∈ Q.support, idlEqP p ω a = idlEqP p ω b-idlEqP p ω I := by
  obtain ⟨b, hb, e⟩ := add12 ha
  refine ⟨b, hb, eq_sub_of_add_eq ?_⟩
  simp only [depE, e, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun l _ => by push_cast; ring
/-- 比较idlEqP在a和b处 -/
private theorem exSupp2 (hω: ∀ l, 0 ≤ ω l) {y:Pt p ι K} {a:ProjH dep} (ha:a ∈ (algIndepEqZero dep K y Q).support) :
    ∃ b ∈ Q.support, idlEqP p ω a ≤ idlEqP p ω b := by
  obtain ⟨b, hb, e, -⟩ := exSupp ha
  refine ⟨b, hb, ?_⟩
  rw [depE, depE]
  refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (hω l)
  have hl:(domDeg p a l:ℝ) ≤ domDeg p b l := Nat.cast_le.2 (e l)
  have hp:(0:ℝ) < p := castPosOutLt
  gcongr
/-- 逐项证a换成b不改变idlEqP -/
private theorem exSupp3 {y:Pt p ι K} (hy: ∀ l, ω l ≠ 0 → y l = 0) {a:ProjH dep}
    (ha:a ∈ (algIndepEqZero dep K y Q).support): ∃ b ∈ Q.support, idlEqP p ω a = idlEqP p ω b := by
  obtain ⟨b, hb, -, e⟩ := exSupp ha
  refine ⟨b, hb, ?_⟩
  rw [depE, depE]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl:ω l = 0
  · rw [hl, zero_mul, zero_mul]
  · rw [e l (hy l hl)]
/-- 线性组合证D p K I Q属于smDep -/
theorem depMem (I:ProjH dep) (h:Q ∈ smDep p dep K ω γ):D p K I Q ∈ smDep p dep K ω (γ-idlEqP p ω I) := by
  refine depIffSupp.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := subE176 ha ω
  linarith [depIffSupp.1 h b hb]
/-- 改写证D p K I Q属于smDep2 -/
theorem depMem10 (I:ProjH dep) (h:Q ∈ smDep2 p dep K ω γ):D p K I Q ∈ smDep2 p dep K ω (γ-idlEqP p ω I) := by
  refine depIffSupp2.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := subE176 ha ω
  rw [e, depIffSupp2.1 h b hb]
/-- algIndepEqZero属于smDep6 -/
theorem depMem16 (hω: ∀ l, 0 ≤ ω l) (y:Pt p ι K) (h:Q ∈ smDep6 p dep K ω γ):algIndepEqZero dep K y Q ∈ smDep6 p dep K ω γ := by
  refine depIffSupp4.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := exSupp2 hω ha
  exact e.trans_lt (depIffSupp4.1 h b hb)
omit [Fintype ι] [DecidableEq ι] in
/-- 按定义证属于smDep4的判据 -/
private theorem depIff7 {y:Pt p ι K}:Q ∈ smDep4 dep K y ω γ ↔ algIndepEqZero dep K y Q ∈ smDep7 p dep K ω γ := Iff.rfl
omit [Fintype ι] [DecidableEq ι] in
/-- 改写证属于smDep4的判据 -/
theorem depEqZero2 {y:Pt p ι K} :
    Q ∈ smDep4 dep K y ω γ ↔ ∀ I:ProjH dep, idlEqP p ω I ≤ γ → ev K dep y (D p K I Q) = 0 := by
  rw [depIff7, depIffSupp5]
  refine forall_congr' fun I => ?_
  rw [mem_support_iff, dep14, ← not_le, not_imp_not]
omit [Fintype ι] [DecidableEq ι] in
/-- 用外延性，把smDep4化为smDep7 -/
theorem depE9:smDep4 dep K (0:Pt p ι K) ω γ = smDep7 p dep K ω γ := by
  ext Q
  rw [depIff7, depEqHom, AlgHom.id_apply]
omit [Fintype ι] [DecidableEq ι] in
/-- 改写得Q*R∈smDep4 dep K y ω γ -/
theorem mulDep5 (hω: ∀ l, 0 ≤ ω l) {y:Pt p ι K} (h:Q ∈ smDep4 dep K y ω γ) (R:psIdl K dep) :
    Q*R ∈ smDep4 dep K y ω γ := by
  rw [depIff7, map_mul, ← add_zero γ]
  exact mulDep6 (depIff7.1 h) (depIffSupp3.2 fun a _ => degNonneg hω a)
/-- 改写证D p K I Q属于smDep4 -/
theorem depMem14 {y:Pt p ι K} (I:ProjH dep) (h:Q ∈ smDep4 dep K y ω γ) :
    D p K I Q ∈ smDep4 dep K y ω (γ-idlEqP p ω I) := by
  rw [depIff7, dep38]
  refine depIffSupp5.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := subE176 ha ω
  linarith [depIffSupp5.1 (depIff7.1 h) b hb]
/-- 分类，比较smDep4在y和y'处 -/
private theorem depBd24 {y y':Pt p ι K}
    (h: ∀ l, ω l ≠ 0 → WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    smDep4 dep K y ω γ ≤ smDep4 dep K y' ω γ := by
  classical
  intro Q hQ
  let δ:Pt p ι K := fun l => if ω l = 0 then y' l-y l else 0
  have hδ:algIndepEqZero dep K y' = algIndepEqZero dep K (δ+y) := by
    refine dep27 fun l => ?_
    by_cases hl:ω l = 0
    · simp [δ, hl]
    · simp [δ, hl, h l hl]
  rw [depIff7, hδ, trdeg2]
  refine depIffSupp5.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := exSupp3 (ω := ω) (fun l hl => ite_eq_right hl) ha
  exact (depIffSupp5.1 (depIff7.1 hQ) b hb).trans_eq e.symm
/-- y换成y'不改变smDep4 -/
theorem depE11 {y y':Pt p ι K}
    (h: ∀ l, ω l ≠ 0 → WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    smDep4 dep K y ω γ = smDep4 dep K y' ω γ := by
  exact le_antisymm (depBd24 h) (depBd24 fun l hl => (h l hl).symm)
variable (p) in
/-- 按条件分段定义dep3 -/
def dep3 (n:ℕ) (T:Finset ι) (v:inrE dep):ℕ := if v.1.1 ∈ T then p^(v.1.2+(n-dep v.1.1)) else 0
omit [Fintype ι] in
/-- 由depEqZero3推得finsuppEqPow -/
theorem finsuppEqPow {n:ℕ} (hn: ∀ l, dep l ≤ n) (T:Finset ι) (a:ProjH dep) :
    (Finsupp.weight (dep3 p n T) a:ℝ)*p = idlEqP p (valLtOne2 T) a*(p:ℝ)^n := by
  induction a using Finsupp.induction_linear with
  | zero => simp [depEqZero3]
  | add a b ha hb => rw [map_add, mLeAdd, Nat.cast_add, add_mul, add_mul, ha, hb]
  | single v k =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hn v.1.1)
    have hp:(p:ℝ) ≠ 0 := castPosOutLt.ne'
    rw [Finsupp.weight_single, finsuppEqMul, dep3, valLtOne2, natBd, hd, Nat.add_sub_cancel_left]
    split_ifs
    · simp only [smul_eq_mul]
      push_cast
      field_simp
      ring
    · simp
variable (p dep K) in
/-- 由WVD.mvP14构造dep4 -/
def dep4 (n:ℕ) (T:Finset ι):WVD.MulSubgroups (psIdl K dep) := WVD.mvP14 K fun v => (dep3 p n T v:ℤ)
variable (dep K) in
/-- 由x和one构造dep10 -/
def dep10 (n:ℕ) (T:Finset ι) (y:Pt p ι K):WVD.MulSubgroups (psIdl K dep) where
  F x := ((WVD.mvP14 K fun v:inrE dep => -(dep3 p n T v:ℤ)).F x).comap (algIndepEqZero dep K y:psIdl K dep →+* psIdl K dep).toAddMonoidHom
  one := by simpa using (WVD.mvP14 K fun v:inrE dep => -(dep3 p n T v:ℤ)).one
  mul := fun ha hb => by
    simpa using (WVD.mvP14 K fun v:inrE dep => -(dep3 p n T v:ℤ)).mul ha hb
omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
/-- 将系数写作X值 -/
private theorem evalEqInr (l:ι) {j:ℕ} (hj:j < dep l) :
    (aevalId p dep K l).coeff j = X (⟨(l, j), hj⟩:inrE dep) :=
  dite_eq_left hj
omit [Fact p.Prime] [Fintype ι] in
/-- 用幂律，将dep3化为积 -/
private theorem dep75 (n:ℕ) (T:Finset ι) (l:ι) {j:ℕ} (hj:j < dep l) :
    (dep3 p n T (⟨(l, j), hj⟩:inrE dep):ℤ) = (if l ∈ T then (p:ℤ)^(n-dep l) else 0)*(p:ℤ)^j := by
  by_cases hl:l ∈ T
  · simp [dep3, hl, pow_add, mul_comm]
  · simp [dep3, hl]
omit [Fact (Nat.Prime p)] [Fintype ι] in
/-- 用mvPMem2推出WVD.AnalyticAtH -/
theorem depMem3 {n:ℕ} (T:Finset ι) (l:ι) (m:ℕ) :
    WVD.AnalyticAtH (dep4 p dep K n T) (if l ∈ T then (p:ℤ)^(n-dep l) else 0) m (aevalId p dep K l) := by
  intro j _
  by_cases hj:j < dep l
  · rw [evalEqInr l hj, ← dep75 n T l hj]
    exact WVD.mvPMem2 (fun v => (dep3 p n T v:ℤ)) _
  · have h0:(aevalId p dep K l).coeff j = 0 := by simp [aevalId, hj]
    rw [h0]
    exact zero_mem _
omit [Fintype ι] [DecidableEq ι] in
/-- 化简求algIndepEqZero的值 -/
private theorem depEqInr2 (y:Pt p ι K) (l:ι) {j:ℕ} (hj:j < dep l) :
    algIndepEqZero dep K y ((aevalId p dep K l-Pt.map (C:K →+* psIdl K dep) y l).coeff j) = X (⟨(l, j), hj⟩:inrE dep) := by
  have hC:WittVector.map (algIndepEqZero dep K y:psIdl K dep →+* psIdl K dep) (Pt.map (C:K →+* psIdl K dep) y l) =
      Pt.map (C:K →+* psIdl K dep) y l := by
    ext1 i
    simp only [Pt.map, WittVector.map_coeff]
    exact (algIndepEqZero dep K y).commutes _
  have hu:WittVector.truncate (dep l) (WittVector.map (algIndepEqZero dep K y:psIdl K dep →+* psIdl K dep) (aevalId p dep K l)) =
      WittVector.truncate (dep l) (Pt.map (C:K →+* psIdl K dep) y l+aevalId p dep K l) :=
    wittVecE2 (Pt.map (C:K →+* psIdl K dep) y+aevalId p dep K) l
  have htrAux:WittVector.truncate (dep l) (WittVector.map (algIndepEqZero dep K y:psIdl K dep →+* psIdl K dep)
      (aevalId p dep K l-Pt.map (C:K →+* psIdl K dep) y l)) = WittVector.truncate (dep l) (aevalId p dep K l) := by
    rw [map_sub, map_sub, hC, hu, map_add, add_sub_cancel_left]
  have hj' := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) htrAux
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, evalEqInr l hj] at hj'
  exact hj'
omit [Fintype ι] in
/-- 用hX推出WVD.AnalyticAtH -/
theorem depMem9 {n:ℕ} (T:Finset ι) (y:Pt p ι K) (l:ι) {m:ℕ} (hm:m < dep l) :
    WVD.AnalyticAtH (dep10 dep K n T y) (if l ∈ T then -(p:ℤ)^(n-dep l) else 0) m
      (aevalId p dep K l-Pt.map (C:K →+* psIdl K dep) y l) := by
  intro j hjm
  have hj:j < dep l := hjm.trans_lt hm
  have hw:(if l ∈ T then -(p:ℤ)^(n-dep l) else 0)*(p:ℤ)^j =
      -(dep3 p n T (⟨(l, j), hj⟩:inrE dep):ℤ) := by
    rw [dep75]
    split_ifs <;> ring
  have hX := WVD.mvPMem2 (R := K) (fun v:inrE dep => -(dep3 p n T v:ℤ)) ⟨(l, j), hj⟩
  rw [hw]
  change algIndepEqZero dep K y _ ∈ (WVD.mvP14 K fun v:inrE dep => -(dep3 p n T v:ℤ)).F _
  rw [depEqInr2 y l hj]
  exact hX
omit [Fact p.Prime] in
/-- 将Finsupp.weight展开为求和 -/
private theorem finsuppEqSum5 (g:ι → ℤ) (a:ProjH dep) :
    Finsupp.weight (fun v:inrE dep => g v.1.1*(p:ℤ)^v.1.2) a = ∑ l, g l*(domDeg p a l:ℤ) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [depEqZero]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [add15]; push_cast; ring
  | single v k =>
    rw [Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · rw [finsuppEqSingle, ite_eq_left rfl, nsmul_eq_mul]; push_cast; ring
    · intro l _ hl
      rw [finsuppEqSingle, ite_eq_right hl.symm]; simp
    · simp
omit [Fact (Nat.Prime p)] in
/-- 改写得ev K dep z Q∈Φ.F x -/
theorem depMem7 {S:Type} [CommRing S] [Algebra K S] (Φ:WVD.MulSubgroups S) (hm:Monotone Φ.F)
    (hK: ∀ c:K, algebraMap K S c ∈ Φ.F 0) {z:Pt p ι S} {g:ι → ℤ}
    (hz: ∀ l, ∀ j < dep l, (z l).coeff j ∈ Φ.F (g l*(p:ℤ)^j)) {x:ℤ}
    (hQ: ∀ a ∈ Q.support, ∑ l, g l*(domDeg p a l:ℤ) ≤ x):ev K dep z Q ∈ Φ.F x := by
  refine Φ.mvPLeSupp hm hK (fun v:inrE dep => g v.1.1*(p:ℤ)^v.1.2) _ x Q (fun v _ => hz _ _ v.2) fun a ha => ?_
  rw [finsuppEqSum5]
  exact hQ a ha
end ring
section field
variable {K:Type} [Field K] [Finite ι] {N:ℝ}
/-- 维特坐标中Module有限 -/
theorem dep91 (N:ℝ):Module.Finite K (smDep5 p dep K N) := by
  have hfin:{a:ProjH dep | idlEqP p 1 a < N}.Finite :=
    (depBd4 (p := p) N).subset fun a (ha:idlEqP p 1 a < N) => ha.le
  have := hfin.to_subtype
  exact Module.Finite.of_basis (basisRestrictSupport K {a:ProjH dep | idlEqP p 1 a < N})
/-- 赋予K有限性 -/
instance (N:ℝ):Module.Finite K (smDep5 p dep K N) := dep91 N
end field
end APF.PPM.WCP
end
end

/- P.M81871 -/
section
noncomputable section
namespace APF.PPM.WCP.EndFunc
open MvPolynomial
variable {p:ℕ} [Fact p.Prime] {ι:Type} {dep:ι → ℕ} {A:Type} [CommRing A]
variable (p) in
/-- 用系数定义evalEqPoly2 -/
def evalEqPoly2 (I J L:ProjH dep):ℤ := (D p ℤ J (monomial L 1)).coeff I
/-- 把系数化为evalEqPoly2 -/
theorem monomial25 (I J L:ProjH dep):(D p A J (monomial L 1)).coeff I = (evalEqPoly2 p I J L:A) := by
  have h := mvP45 (p := p) (Int.castRingHom A) J (monomial L (1:ℤ))
  rw [map_monomial, map_one] at h
  rw [h, coeff_map]
  rfl
/-- 将domDeg化为和 -/
theorem add471 [DecidableEq ι] {I J L:ProjH dep} (h:evalEqPoly2 p I J L ≠ 0):domDeg p L = domDeg p I+domDeg p J := by
  obtain ⟨b, hb, hw⟩ := add12 (p := p) (mem_support_iff.mpr h)
  have:b = L := by simpa [support_monomial] using hb
  rwa [this] at hw
/-- 展开核对evalEqPoly2的等式 -/
theorem unfoldEndEq (I J L:ProjH dep):evalEqPoly2 p I J L = evalEqPoly2 p J I L := by
  unfold evalEqPoly2
  rw [← constEqCoeff (p := p) I, ← constEqCoeff (p := p) J, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
    (commute19 I J).eq]
/-- 逐项，将系数展开为系数和 -/
theorem coeff32 (I J:ProjH dep) (Q:psIdl A dep) {s:Finset (ProjH dep)} (hs:Q.support ⊆ s) :
    (D p A J Q).coeff I = ∑ L ∈ s, evalEqPoly2 p I J L • Q.coeff L := by
  have hQ:Q = ∑ L ∈ s, Q.coeff L • monomial L (1:A) := by
    conv_lhs => rw [Q.as_sum]
    rw [Finset.sum_subset hs fun L _ hL => by rw [notMem_support_iff.mp hL, map_zero]]
    exact Finset.sum_congr rfl fun L _ => by rw [smul_monomial, smul_eq_mul, mul_one]
  conv_lhs => rw [hQ]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [map_smul, coeff_smul, monomial25, smul_eq_mul, zsmul_eq_mul, mul_comm]
section points
variable {S:Type} [CommRing S] [Algebra A S]
omit [Fact p.Prime] in
/-- 将ev A dep z Q展开为系数和 -/
theorem supp7 (z:Pt p ι S) (Q:psIdl A dep) {s:Finset (ProjH dep)} (hs:Q.support ⊆ s) :
    ev A dep z Q = ∑ I ∈ s, Q.coeff I • ev A dep z (monomial I 1) := by
  conv_lhs => rw [Q.as_sum]
  rw [Finset.sum_subset hs fun L _ hL => by rw [notMem_support_iff.mp hL, map_zero], map_sum]
  exact Finset.sum_congr rfl fun L _ => by rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]
/-- 化简证ev与代数映射换序 -/
theorem depEqMap {B:Type} [CommRing B] [Algebra B S] (y:Pt p ι A) (I:ProjH dep) :
    ev B dep (Pt.map (algebraMap A S) y) (monomial I 1) = algebraMap A S (ev A dep y (monomial I 1)) := by
  simp [ev, aeval_monomial, Pt.map, map_finsuppProd]
/-- 逐点，把ev化为代数映射 -/
theorem depEqMap2 (Q:psIdl A dep):ev A dep (0:Pt p ι S) Q = algebraMap A S (constantCoeff Q) := by
  have h := sfE (Algebra.ofId A S) (0:Pt p ι A) Q
  have h0:Pt.map (Algebra.ofId A S:A →+* S) (0:Pt p ι A) = 0 := by
    funext l
    exact map_zero _
  rw [h0, depEqConstCoeff] at h
  exact h.symm
/-- 化简得D p A I T=C (T.coeff I)*T -/
theorem coeff77 {T:psIdl A dep}
    (h: ∀ x y:Pt p ι (psIdl (psIdl A dep) dep), ev A dep (x+y) T = ev A dep x T*ev A dep y T) (I:ProjH dep) :
    D p A I T = C (T.coeff I)*T := by
  have h1:ev A dep (Pt.map (C:psIdl A dep →+* psIdl (psIdl A dep) dep) (aevalId p dep A)) T = C T := by
    have := sfE (IsScalarTower.toAlgHom A (psIdl A dep) (psIdl (psIdl A dep) dep)) (aevalId p dep A) T
    rw [depEqQ] at this
    exact this.symm
  have h2:ev A dep (aevalId p dep (psIdl A dep)) T = MvPolynomial.map C T := by
    have:ev A dep (aevalId p dep (psIdl A dep)) = mapAlgHom (Algebra.ofId A (psIdl A dep)) := by
      refine algHom_ext fun v => ?_
      rw [depEqCoeff]
      simp [aevalId, v.2]
      rfl
    rw [this]
    rfl
  rw [pderiv2, isRelBind, h, h1, h2, coeff_C_mul, coeff_map, mul_comm]
/-- 逐项，将ev化为积 -/
theorem depE45 {T:psIdl A dep} (h: ∀ I, D p A I T = C (T.coeff I)*T) (x y:Pt p ι S) :
    ev A dep (x+y) T = ev A dep x T*ev A dep y T := by
  classical
  rw [eval10 x y T (s := (isRelBind p dep A T).support ∪ T.support) Finset.subset_union_left,
    supp7 y T (s := (isRelBind p dep A T).support ∪ T.support) Finset.subset_union_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [h, ← smul_eq_C_mul, map_smul, smul_mul_assoc, mul_smul_comm]
end points
/-- 改写得x*y∈M -/
theorem monoSm {K E:Type} [CommRing K] [Ring E] [Algebra K E] {s s':Set E} {M:Submodule K E}
    (h: ∀ a ∈ s, ∀ b ∈ s', a*b ∈ M) {x y:E} (hx:x ∈ Submodule.span K s) (hy:y ∈ Submodule.span K s') :
    x*y ∈ M := by
  have := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at this
  refine Submodule.span_le.mpr ?_ this
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact h a ha b hb
/-- 分类证和式属于M -/
theorem sumMem17 [DecidableEq ι] {K E:Type} [CommRing K] [AddCommGroup E] [Module K E] {M:Submodule K E}
    (I J:ProjH dep) (s:Finset (ProjH dep)) {t:ProjH dep → E} (h: ∀ L, domDeg p L = domDeg p I+domDeg p J → t L ∈ M) :
    ∑ L ∈ s, evalEqPoly2 p I J L • t L ∈ M := by
  refine M.sum_mem fun L _ => ?_
  by_cases h0:evalEqPoly2 p I J L = 0
  · rw [h0, zero_smul]
    exact M.zero_mem
  · exact zsmul_mem (h L (add471 h0)) _
end APF.PPM.WCP.EndFunc
end
end

/- P.M42112 -/
section
noncomputable section
namespace APF.PPM.WCP.EndFunc
open MvPolynomial WVD.ToSum
variable {p:ℕ} [Fact p.Prime] {ι:Type} [DecidableEq ι] {dep:ι → ℕ} {A:Type} [CommRing A]
/-- 指定变量的代数求值 -/
def tendstoGtTop3 (v:inrE dep):psIdl A dep →ₐ[A] Polynomial A := aeval fun u => if u = v then Polynomial.X else 0
/-- 归纳，将系数写作T.coeff值 -/
theorem coeff69 (v:inrE dep) (T:psIdl A dep) (s:ℕ):(tendstoGtTop3 v T).coeff s = T.coeff (Finsupp.single v s) := by
  induction T using MvPolynomial.induction_on generalizing s with
  | C a =>
    rw [tendstoGtTop3, aeval_C, coeff_C, Polynomial.algebraMap_apply, Polynomial.coeff_C]
    simp [eq_comm]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P u hP =>
    rw [map_mul, coeff_mul_X', tendstoGtTop3, aeval_X, ← tendstoGtTop3]
    by_cases hu:u = v
    · subst hu
      cases s with
      | zero => simp
      | succ s => simp [hP, Finsupp.single_add]
    · simp [hu]
/-- 由Pi.single构造singleVec2 -/
def singleVec2 (p:ℕ) [Fact p.Prime] {S:Type} [CommRing S] (l:ι) (i:ℕ) (τ:S):Pt p ι S := Pi.single l (wittVec6 p i τ)
/-- 由wittVecE18推得coeff123 -/
theorem coeff123 {S:Type} [CommRing S] (l l':ι) (i j:ℕ) (τ:S) :
    (singleVec2 p l i τ l').coeff j = if l' = l ∧ j = i then τ else 0 := by
  unfold singleVec2
  by_cases h:l' = l
  · subst h
    simp [wittVecE18]
  · simp [h]
/-- 逐点，将数乘写作singleVec2值 -/
theorem pow407 {S:Type} [CommRing S] [CharP S p] (l:ι) (i:ℕ) (τ:S) :
    p • singleVec2 p l i τ = singleVec2 p l (i+1) (τ^p) := by
  funext l'
  rw [Pi.smul_apply, nsmul_eq_mul, mul_comm]
  ext j
  cases j with
  | zero => simp [WittVector.mul_charP_coeff_zero, coeff123]
  | succ j =>
    rw [WittVector.mul_charP_coeff_succ, coeff123, coeff123]
    simp [(Fact.out:p.Prime).ne_zero]
/-- 逐系数求ev的值 -/
theorem depEqPoly (v:inrE dep) (m:ℕ) (T:psIdl A dep) :
    ev A dep (singleVec2 p v.1.1 v.1.2 (Polynomial.X^m:Polynomial A)) T = Polynomial.expand A m (tendstoGtTop3 v T) := by
  have:ev A dep (singleVec2 p v.1.1 v.1.2 (Polynomial.X^m:Polynomial A)) =
      (Polynomial.expand A m).comp (tendstoGtTop3 v) := by
    refine algHom_ext fun u => ?_
    have hu:(u.1.1 = v.1.1 ∧ u.1.2 = v.1.2) ↔ u = v := by
      rw [← Prod.ext_iff]
      exact Subtype.ext_iff.symm
    rw [depEqCoeff, coeff123, AlgHom.comp_apply, tendstoGtTop3, aeval_X]
    simp only [hu]
    split_ifs <;> simp
  rw [this, AlgHom.comp_apply]
omit [DecidableEq ι] in
/-- 归纳，将ev值化为ev A dep x T^k -/
theorem depE68 {S:Type} [CommRing S] [Algebra A S] {T:psIdl A dep} (h0:constantCoeff T = 1)
    (h: ∀ x y:Pt p ι S, ev A dep (x+y) T = ev A dep x T*ev A dep y T) (x:Pt p ι S) (k:ℕ) :
    ev A dep (k • x) T = ev A dep x T^k := by
  induction k with
  | zero => rw [zero_smul, depEqMap2, h0, map_one, pow_zero]
  | succ k ih => rw [succ_nsmul, h, ih, pow_succ]
/-- 把系数化为幂 -/
theorem depEqCoeff2 [CharP A p] {T:psIdl A dep} (h0:constantCoeff T = 1)
    (h: ∀ x y:Pt p ι (Polynomial A), ev A dep (x+y) T = ev A dep x T*ev A dep y T) (v:inrE dep) (s:ℕ) :
    (ev A dep (singleVec2 p v.1.1 (v.1.2+1) (Polynomial.X^p:Polynomial A)) T).coeff (s*p) =
      T.coeff (Finsupp.single v s)^p := by
  have h1 := depEqPoly (p := p) v 1 T
  rw [pow_one, Polynomial.expand_one] at h1
  rw [← pow407, depE68 h0 h, h1, ← Polynomial.map_frobenius_expand, Polynomial.coeff_map,
    Polynomial.coeff_expand_mul (Fact.out:p.Prime).pos, coeff69, frobenius_def]
/-- 把ev化为代数映射 -/
theorem depEqMap3 {S:Type} [CommRing S] [Algebra A S] (l:ι) (τ:S) (T:psIdl A dep) :
    ev A dep (singleVec2 p l (dep l) τ) T = algebraMap A S (constantCoeff T) := by
  have:ev A dep (singleVec2 p l (dep l) τ) = ev A dep (0:Pt p ι S) := by
    refine algHom_ext fun u => ?_
    rw [depEqCoeff, depEqCoeff, coeff123, ite_eq_right]
    · simp
    · rintro ⟨rfl, h⟩
      exact u.2.ne h
  rw [this, depEqMap2]
end APF.PPM.WCP.EndFunc
end
end

/- P.M62496 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
variable (p:ℕ) {ι:Type} {dep:ι → ℕ}
/-- 取elimInrDep为β.1.2+1 -/
def elimInrDep (dep:ι → ℕ):inrE dep → ℕ := fun β => β.1.2+1
/-- 用权重定义finsuppWt -/
def finsuppWt (ω:ι → ℝ) (a:ProjH dep):ℝ := Finsupp.weight (fun β => ω β.1.1/(p:ℝ)^β.1.2) a
/-- 用权重定义affHt -/
def affHt (a:ProjH dep):ℝ := Finsupp.weight (fun β => (β.1.2:ℝ)/(p:ℝ)^β.1.2) a
section
variable (dep) (K:Type) [CommRing K]
/-- 构造子模smDep10 -/
def smDep10 (ω:ι → ℝ) (γ:ℝ):Submodule K (psIdl K dep) := restrictSupport K {a | finsuppWt p ω a ≤ γ}
/-- 构造子模smDep13 -/
def smDep13 (ω:ι → ℝ) (γ:ℝ):Submodule K (psIdl K dep) := restrictSupport K {a | finsuppWt p ω a < γ}
/-- 构造子模smDep9 -/
def smDep9 (ω:ι → ℝ) (γ:ℝ):Submodule K (psIdl K dep) := restrictSupport K {a | γ ≤ finsuppWt p ω a}
end
variable {p} [Fact p.Prime] {K:Type} [Field K] {E:Type} [Ring E] [Algebra K E]
/-- 用数乘定义val -/
def val (t:ProjH dep →₀ E) (ε:Pt p ι K):E := t.sum fun I x => ev K dep ε (monomial I 1) • x
variable (p K) in
/-- 要求SmBd含zero及和 -/
structure SmBd (t:ProjH dep →₀ E):Prop where
  zero:t 0 = 1
  add: ∀ ε ε':Pt p ι K, val t (ε+ε') = val t ε*val t ε'
variable [DecidableEq ι]
variable (p K) in
/-- 取所给向量张成的子模 -/
def iteratedPreimage (t:ProjH dep →₀ E) (S:(ι → ℕ) → Prop):Submodule K E :=
  Submodule.span K {x | ∃ I, S (domDeg p I) ∧ x = t I}
variable (p K) in
/-- 用积定义sm196 -/
def sm196 (D:ℕ) (t:ProjH (elimInrDep dep) →₀ E) (s:ProjH dep):Submodule K E :=
  iteratedPreimage p K t fun w => ∀ β, w β = p^D*s β
variable (p K dep) in
/-- 要求DepSurjDep含surj及核 -/
structure DepSurjDep [Fintype ι] (π: ∀ N:ℝ, psIdl K dep →ₗ[K] DualCarrier p dep K N) (e:(ι → ℤ) → psIdl K dep):Prop where
  surj: ∀ N:ℝ, N ≤ p → Function.Surjective (π N)
  ker: ∀ N:ℝ, N ≤ p → LinearMap.ker (π N) = smDep9 p dep K 1 N
  aevalIffSumAlgEquiv: ∀ z, constantCoeff (e z) = 1
  real21: ∀ N:ℝ, N ≤ p → ∀ z (T:Finset ι) (θ:ℝ),
    ((smDep10 p dep K (valLtOne2 T) θ).map (LinearMap.mulLeft K (e z))).map (π N) =
      natEqPoly p dep K N (smDep4 dep K (wittVec2 p K z) (valLtOne2 T) θ)
  signE: ∀ N:ℝ, N ≤ p → ∀ τ:ι → ℝ, (∀ l, 0 ≤ τ l) → ∀ γ:ℝ,
    (smDep9 p dep K τ γ).map (π N) = natEqPoly p dep K N (smDep6 p dep K τ γ)
variable (p K) in
/-- 要求Lift含intMem及lead -/
structure Lift [Fintype ι] (D:ℕ) (t:ProjH (elimInrDep dep) →₀ E) (e:(ι → ℤ) → psIdl K dep)
    (ϱ:psIdl K dep →ₐ[K] E) (ν:inrE dep → E):Prop where
  intMem: ∀ β, ν β ∈ sm196 p K D t (Finsupp.single β 1)
  lead: ∀ a:ProjH dep, ∀ L:List (inrE dep), L.Nodup → (∀ β, β ∈ L) →
    ϱ (monomial a 1)-(L.map fun β => ν β^a β).prod ∈
      ⨆ s ∈ {s:ProjH dep | (∀ l, finsuppWt p (valLtOne2 {l}) s = finsuppWt p (valLtOne2 {l}) a) ∧ affHt p a < affHt p s}, sm196 p K D t s
  point: ∀ z:ι → ℤ, ∃ J ∈ iteratedPreimage p K t fun w => ∀ β, w β ≤ 2*p^(D+β.1.2),
    ϱ (e z)-val t (wittVec2 p K fun β:inrE dep => z β.1.1)*J ∈
      iteratedPreimage p K t fun w => (p:ℝ) ≤ ∑ β, (w β:ℝ)/(p:ℝ)^(D+β.1.2)
  top: ∀ β:inrE dep, ∃ J ∈ iteratedPreimage p K t fun w => w β ≤ 2*p^(D+β.1.2) ∧ ∀ β' ≠ β, w β' = 0,
    ∃ f:Polynomial K, f.coeff 0 = 1 ∧
      val t (wittVec2 p K (Pi.single β ((p:ℤ)^β.1.2)))*J = Polynomial.aeval (ν β^p^β.1.2) f
end APF.PPM.WCP
end
end

/- P.M21505 -/
section
noncomputable section
namespace APF.PPM.WCP.EndFunc
open MvPolynomial
variable {p:ℕ} [Fact p.Prime] {ι:Type} {dep:ι → ℕ} {K:Type} [Field K]
omit [Fact p.Prime] in
/-- 逐点得P=Q -/
theorem pEqQ14 [Infinite K] {P Q:psIdl K dep} (h: ∀ y:Pt p ι K, ev K dep y P = ev K dep y Q):P = Q := by
  refine MvPolynomial.funext fun x => ?_
  let y:Pt p ι K := fun l => WittVector.mk p fun j => if h:j < dep l then x ⟨(l, j), h⟩ else 0
  have hy:ev K dep y = aeval x := by
    refine algHom_ext fun v => ?_
    rw [depEqCoeff, aeval_X]
    simp only [y, v.2, dite_true]
    rfl
  have := h y
  rwa [hy] at this
section rep
variable {E:Type} [Ring E] [Algebra K E] {t:ProjH dep →₀ E}
/-- 用有限和定义mNePoly -/
def mNePoly (t:ProjH dep →₀ E) (φ:Module.Dual K E):psIdl K dep := ∑ I ∈ t.support, monomial I (φ (t I))
/-- 推出(mNePoly t φ).coeff I=φ (t I) -/
theorem coeffEqGet (φ:Module.Dual K E) (I:ProjH dep):(mNePoly t φ).coeff I = φ (t I) := by
  classical
  rw [mNePoly, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.mp h, map_zero]
/-- 改写证支撑包含于t.support -/
theorem suppInc2 (φ:Module.Dual K E):(mNePoly t φ).support ⊆ t.support := fun I hI => by
  rw [mem_support_iff, coeffEqGet] at hI
  exact Finsupp.mem_support_iff.mpr fun h => hI (by rw [h, map_zero])
omit [Fact p.Prime] in
/-- 逐项，将ev值化为φ (val t y) -/
theorem algMap50 (φ:Module.Dual K E) (y:Pt p ι K):ev K dep y (mNePoly t φ) = φ (val t y) := by
  rw [supp7 y _ (suppInc2 φ), val, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun I _ => by rw [coeffEqGet, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
/-- 逐点得Pt.map (algebraMap K K) y=y -/
theorem algEqY3 (y:Pt p ι K):Pt.map (algebraMap K K) y = y := by
  funext l
  ext j
  simp [Pt.map]
/-- 选取T满足各项条件 -/
theorem exliftA {A:Type} [CommRing A] (t:ProjH dep →₀ E) (f:A →+* E) (hf:Function.Injective f)
    (h: ∀ I, ∃ a, f a = t I): ∃ T:psIdl A dep, T.support ⊆ t.support ∧ ∀ I, f (T.coeff I) = t I := by
  classical
  choose a ha using h
  have hT: ∀ I, f ((∑ L ∈ t.support, monomial L (a L):psIdl A dep).coeff I) = t I := fun I => by
    rw [coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hI
    · exact ha I
    · rw [Finsupp.notMem_support_iff.mp hI, map_zero]
  refine ⟨_, fun I hI => Finsupp.mem_support_iff.mpr fun h0 => mem_support_iff.mp hI (hf ?_), hT⟩
  rw [hT, h0, map_zero]
variable [Infinite K]
/-- 改写求algIndepEqZero的值 -/
theorem depEqLinMap (h:SmBd p K t) (φ:Module.Dual K E) (y:Pt p ι K) :
    algIndepEqZero dep K y (mNePoly t φ) = mNePoly t (φ ∘ₗ LinearMap.mulLeft K (val t y)) :=
  pEqQ14 (p := p) fun x => by
    rw [dep13, algEqY3, algMap50, algMap50, h.add]
    rfl
/-- 按定义求D的值 -/
theorem linMap27 (h:SmBd p K t) (φ:Module.Dual K E) (J:ProjH dep) :
    D p K J (mNePoly t φ) = mNePoly t (φ ∘ₗ LinearMap.mulRight K (t J)) :=
  pEqQ14 (p := p) fun y => by
    rw [← dep14, depEqLinMap h, coeffEqGet, algMap50]
    rfl
/-- 逐项，将t I*t J展开为有限和 -/
theorem mulEqSupp (h:SmBd p K t) (I J:ProjH dep):t I*t J = ∑ L ∈ t.support, evalEqPoly2 p I J L • t L := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro φ
  have h1 := coeff32 (p := p) I J (mNePoly t φ) (suppInc2 φ)
  rw [linMap27 h, coeffEqGet] at h1
  rw [map_sub, map_sum, sub_eq_zero]
  refine h1.trans (Finset.sum_congr rfl fun L _ => ?_)
  rw [coeffEqGet, map_zsmul]
end rep
section regular
variable [Fintype ι] [DecidableEq ι]
/-- 逐项证D p K I Q属于smDep6 -/
theorem depMem28 {γ:ℝ} {Q:psIdl K dep} (I:ProjH dep) (h:Q ∈ smDep6 p dep K 1 γ) :
    D p K I Q ∈ smDep6 p dep K 1 (γ-idlEqP p 1 I) := by
  refine depIffSupp4.mpr fun a ha => ?_
  obtain ⟨b, hb, hw⟩ := add12 ha
  have hdegAux:idlEqP p 1 b = idlEqP p 1 a+idlEqP p 1 I := by
    rw [← mLeAdd, depE, depE, hw]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [domDeg, map_add, Pi.add_apply]
  have := depIffSupp4.mp h b hb
  linarith
/-- 推出D p K I Q∈smDep5 p dep K N -/
theorem depMem34 {N:ℝ} (I:ProjH dep) (Q:psIdl K dep) (h:Q ∈ smDep5 p dep K N):D p K I Q ∈ smDep5 p dep K N := by
  refine depIffSupp4.mpr fun a ha => ?_
  have h1 := depIffSupp4.mp (depMem28 I h) a ha
  have h2:0 ≤ idlEqP p 1 I := degNonneg (fun _ => zero_le_one) I
  linarith
/-- 改写证线性组合得D p K I Q=0 -/
theorem valEqZero780 {N:ℝ} {I:ProjH dep} (hI:N < idlEqP p 1 I) {Q:psIdl K dep} (h:Q ∈ smDep5 p dep K N) :
    D p K I Q = 0 := by
  rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  have h1 := depIffSupp4.mp (depMem28 I h) a ha
  have h2:0 ≤ idlEqP p 1 a := degNonneg (fun _ => zero_le_one) a
  linarith
variable (p dep K) in
/-- 给出idealAdj的取值规则 -/
def idealAdj (N:ℝ):ProjH dep →₀ Module.End K (smDep5 p dep K N) :=
  Finsupp.ofSupportFinite (fun I => (D p K I).restrict (depMem34 I)) <|
    (depBd4 (p := p) N).subset fun I hI => by
      by_contra hlt
      exact hI (LinearMap.ext fun Q => Subtype.ext (valEqZero780 (not_le.mp hlt) Q.2))
/-- 将idealAdj值化为D p K I Q -/
theorem dep39 {N:ℝ} (I:ProjH dep) (Q:smDep5 p dep K N):(idealAdj p dep K N I Q:psIdl K dep) = D p K I Q := rfl
/-- 核对idealAdj与(D p K I^k) Q相等 -/
theorem depEqPow {N:ℝ} (I:ProjH dep) (k:ℕ) (Q:smDep5 p dep K N) :
    ((idealAdj p dep K N I^k) Q:psIdl K dep) = (D p K I^k) Q := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, dep39, ih]
/-- 按定义求val的值 -/
theorem dep46 {N:ℝ} (y:Pt p ι K) (Q:smDep5 p dep K N) :
    (val (E := Module.End K (smDep5 p dep K N)) (idealAdj p dep K N) y Q:psIdl K dep) = algIndepEqZero dep K y Q := by
  have hs:(isRelBind p dep K (Q:psIdl K dep)).support ⊆ (idealAdj p dep K N).support := fun I hI => by
    rw [mem_support_iff, ← pderiv2, ← dep39] at hI
    exact Finsupp.mem_support_iff.mpr fun h => hI (by rw [h]; rfl)
  rw [algIndepEqZero, add_comm, eval10 _ _ _ hs, val, Finsupp.sum, LinearMap.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [depEqQ, ← algebraMap_eq, depEqMap, LinearMap.smul_apply, Submodule.coe_smul, dep39, mul_comm,
    Algebra.smul_def]
/-- 用外延性验证SmBd -/
theorem dep56 (N:ℝ):SmBd (E := Module.End K (smDep5 p dep K N)) p K (idealAdj p dep K N) where
  zero := LinearMap.ext fun Q => Subtype.ext (by rw [dep39, depEqOne]; rfl)
  add y y' := LinearMap.ext fun Q => Subtype.ext (by rw [mul_apply_eq_comp, dep46, dep46, dep46, trdeg2])
omit [Fintype ι] [DecidableEq ι] [Fact p.Prime] in
/-- 选取N满足归属条件 -/
theorem qMemDep8 (Q:psIdl K dep): ∃ N:ℝ, Q ∈ smDep5 p dep K N := by
  obtain ⟨M, hM⟩ := (Q.support.image (idlEqP p 1)).bddAbove
  refine ⟨M+1, fun a ha => ?_⟩
  have:idlEqP p 1 a ≤ M := hM (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha))
  exact lt_of_le_of_lt this (lt_add_one M)
end regular
end APF.PPM.WCP.EndFunc
end
end

/- P.M19582 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
section count
variable {σ:Type} [Fintype σ] {w:σ → ℝ}
/-- 验证finsuppBd2 -/
theorem finsuppBd2 (hw: ∀ v, 0 < w v) (T:ℝ):{a:σ →₀ ℕ | Finsupp.weight w a ≤ T}.Finite :=
  BinDeg3.logBd103 hw T
/-- 用条件集控制商 -/
theorem cardLeFinsupp (hw: ∀ v, 0 < w v) {T:ℝ} (hT:0 < T) :
    T^Fintype.card σ/((Fintype.card σ).factorial * ∏ v, w v) ≤
      {a:σ →₀ ℕ | Finsupp.weight w a < T}.ncard := by
  have hP:0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have h := BinDeg3.cardPos4 hw Finset.univ T hT
  rw [BinDeg3.ptsEqFinsupp, Finset.card_univ] at h
  rwa [div_le_iff₀' (by positivity)]
end count
variable {p:ℕ} [Fact p.Prime] {ι:Type} [Fintype ι] [DecidableEq ι] {dep:ι → ℕ} {K:Type} [Field K]
/-- 以(v.1.1为首项构造evalEqZero8 -/
def evalEqZero8 (v:inrE dep):inrE dep := ⟨(v.1.1, dep v.1.1-1-v.1.2), by have := v.2; dsimp only; omega⟩
omit [Fintype ι] [DecidableEq ι] in
/-- 推出evalEqZero8 (evalEqZero8 v)=v -/
theorem vE10 (v:inrE dep):evalEqZero8 (evalEqZero8 v) = v := by
  refine Subtype.ext (Prod.ext rfl ?_)
  have := v.2
  show dep v.1.1-1-(dep v.1.1-1-v.1.2) = v.1.2
  omega
/-- 将Finsupp.weight化为数乘 -/
private theorem finsupp6 {σ τ:Type} (w:τ → ℝ) (f:σ → τ) (a:σ →₀ ℕ) :
    Finsupp.weight w (a.mapDomain f) = a.sum fun v c => c • w (f v) :=
  Finsupp.sum_mapDomain_index (h := fun v (c:ℕ) => c • w v) (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _
omit [Fintype ι] [DecidableEq ι] in
/-- 将finsuppWt值化为idlEqP p ω a -/
theorem mapDom2 (ω:ι → ℝ) (a:ProjH dep):finsuppWt p ω (a.mapDomain evalEqZero8) = idlEqP p ω a := by
  have hp:(p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero
  refine (finsupp6 _ evalEqZero8 a).trans (Finset.sum_congr rfl fun v _ => congrArg (a v • ·) ?_)
  have hvAux:dep v.1.1 = v.1.2+1+(dep v.1.1-1-v.1.2) := by have := v.2; omega
  show ω v.1.1/(p:ℝ)^(dep v.1.1-1-v.1.2) = ω v.1.1*((p:ℝ)^(v.1.2+1)/(p:ℝ)^dep v.1.1)
  conv_rhs => rw [hvAux, pow_add _ (v.1.2+1)]
  field_simp
omit [Fintype ι] [DecidableEq ι] in
/-- 由mem_ofPred_eq推得depE72 -/
private theorem depE72 (ω ω':ι → ℝ) (P:ℝ → ℝ → Prop) :
    {a:ProjH dep | P (idlEqP p ω a) (idlEqP p ω' a)}.ncard = {a:ProjH dep | P (finsuppWt p ω a) (finsuppWt p ω' a)}.ncard := by
  have hinv: ∀ a:ProjH dep, (a.mapDomain evalEqZero8).mapDomain evalEqZero8 = a := fun a => by
    rw [← Finsupp.mapDomain_comp, show (evalEqZero8 ∘ evalEqZero8:inrE dep → inrE dep) = id from funext vE10, Finsupp.mapDomain_id]
  refine Set.ncard_congr (fun a _ => a.mapDomain evalEqZero8) (fun a ha => ?_) (fun a b _ _ h => ?_) fun b hb => ?_
  · simpa only [Set.mem_ofPred_eq, mapDom2] using ha
  · rw [← hinv a, h, hinv]
  · refine ⟨b.mapDomain evalEqZero8, ?_, hinv b⟩
    simpa only [Set.mem_ofPred_eq, ← mapDom2, hinv] using hb
/-- 将finrank值化为s.ncard -/
private theorem rkEqNcard2 {σ:Type} (s:Set (σ →₀ ℕ)) :
    Module.finrank K (restrictSupport K s) = s.ncard :=
  Module.finrank_eq_nat_card_basis (basisRestrictSupport K s)
omit [Fact (Nat.Prime p)] [Fintype ι] [DecidableEq ι] in
/-- 将Module.finrank化为条件集 -/
theorem rkEqDep4 (N:ℝ) :
    Module.finrank K (smDep6 p dep K 1 N) = {a:ProjH dep | idlEqP p 1 a < N}.ncard :=
  rkEqNcard2 _
omit [Fintype ι] [DecidableEq ι] in
/-- 将Module.finrank化为条件集 -/
theorem rkEqDep2 (N:ℝ) :
    Module.finrank K (DualCarrier p dep K N) = {a:ProjH dep | finsuppWt p 1 a < N}.ncard := by
  rw [Subspace.dual_finrank_eq, rkEqDep4]
  exact depE72 1 1 fun x _ => x < N
end APF.PPM.WCP
end
end

/- P.M62172 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
variable {p:ℕ} [Fact p.Prime] {ι:Type} [Fintype ι] [DecidableEq ι] {dep:ι → ℕ}
variable (p) in
/-- 要求DepConstDep含zero及和 -/
structure DepConstDep {A:Type} [CommRing A] (T:psIdl A dep):Prop where
  zero:constantCoeff T = 1
  add: ∀ (S:Type) [CommRing S] [Algebra A S] (x y:Pt p ι S), ev A dep (x+y) T = ev A dep x T*ev A dep y T
variable (p) in
/-- 取所给向量张成的子模 -/
def sm113 (K:Type) [CommRing K] {A:Type} [CommRing A] [Algebra K A] (T:psIdl A dep) (w:ι → ℕ):Submodule K A :=
  Submodule.span K {x | ∃ I, domDeg p I = w ∧ x = T.coeff I}
section comm
variable {A:Type} [CommRing A] {T:psIdl A dep}
omit [Fintype ι] [DecidableEq ι] in
/-- 推出D p A I T=C (T.coeff I)*T -/
theorem DepConstDep.algMap36 (h:DepConstDep p T) (I:ProjH dep):D p A I T = C (T.coeff I)*T := by
  exact EndFunc.coeff77 (h.add _) I
omit [Fintype ι] in
/-- 改写得x*y∈sm113 p K T (w+w') -/
theorem DepConstDep.mulPreimage (K:Type) [CommRing K] [Algebra K A] (h:DepConstDep p T) {w w':ι → ℕ} {x y:A}
    (hx:x ∈ sm113 p K T w) (hy:y ∈ sm113 p K T w'):x*y ∈ sm113 p K T (w+w') := by
  refine EndFunc.monoSm ?_ hx hy
  rintro _ ⟨I, rfl, rfl⟩ _ ⟨J, rfl, rfl⟩
  have hc := EndFunc.coeff32 (p := p) I J T (Finset.Subset.refl _)
  rw [h.algMap36, coeff_C_mul, mul_comm] at hc
  rw [hc]
  exact EndFunc.sumMem17 I J _ fun L hL => Submodule.subset_span ⟨L, hL, rfl⟩
omit [Fintype ι] in
/-- 把幂化为系数 -/
theorem DepConstDep.coeff40 (hp:(p:A) = 0) (h:DepConstDep p T) (l:ι) (i s:ℕ) (hi:i+1 < dep l) :
    T.coeff (Finsupp.single ⟨(l, i), by dsimp only; omega⟩ s)^p = T.coeff (Finsupp.single ⟨(l, i+1), hi⟩ s) := by
  nontriviality A
  have:CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  have h1 := EndFunc.depEqCoeff2 h.zero (h.add _) ⟨(l, i), Nat.lt_of_succ_lt hi⟩ s
  have h2 := congrArg (fun g : Polynomial A => g.coeff (s*p)) (EndFunc.depEqPoly (p := p) ⟨(l, i+1), hi⟩ p T)
  simp only [Polynomial.coeff_expand_mul (Fact.out:p.Prime).pos] at h2
  exact h1.symm.trans (h2.trans (EndFunc.coeff69 ⟨(l, i+1), hi⟩ T s))
omit [Fintype ι] in
/-- 改写证幂为零 -/
theorem DepConstDep.coeffEqZero16 (hp:(p:A) = 0) (h:DepConstDep p T) (v:inrE dep) (hvAux:v.1.2+1 = dep v.1.1) {s:ℕ}
    (hs:s ≠ 0):T.coeff (Finsupp.single v s)^p = 0 := by
  nontriviality A
  have:CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  rw [← EndFunc.depEqCoeff2 h.zero (h.add _), hvAux, EndFunc.depEqMap3, Polynomial.algebraMap_apply,
    Polynomial.coeff_C_of_ne_zero (mul_ne_zero hs (Fact.out:p.Prime).ne_zero)]
end comm
variable {K:Type} [Field K] [Infinite K] {E:Type} [Ring E] [Algebra K E] {t:ProjH dep →₀ E}
omit [Fintype ι] [DecidableEq ι] in
/-- 逐项得Commute (t I) (t J) -/
theorem SmBd.commute6 (h:SmBd p K t) (I J:ProjH dep):Commute (t I) (t J) := by
  rw [Commute, SemiconjBy, EndFunc.mulEqSupp h, EndFunc.mulEqSupp h]
  exact Finset.sum_congr rfl fun L _ => by rw [EndFunc.unfoldEndEq]
omit [Fintype ι] in
/-- 改写证x*y属于iteratedPreimage -/
theorem SmBd.mulPreimage (h:SmBd p K t) {S S' S'':(ι → ℕ) → Prop} (hS: ∀ w w', S w → S' w' → S'' (w+w'))
    {x y:E} (hx:x ∈ iteratedPreimage p K t S) (hy:y ∈ iteratedPreimage p K t S'):x*y ∈ iteratedPreimage p K t S'' := by
  refine EndFunc.monoSm ?_ hx hy
  rintro _ ⟨I, hI, rfl⟩ _ ⟨J, hJA, rfl⟩
  rw [EndFunc.mulEqSupp h]
  exact EndFunc.sumMem17 I J _ fun L hL => Submodule.subset_span ⟨L, hL ▸ hS _ _ hI hJA, rfl⟩
omit [Fintype ι] [DecidableEq ι] in
/-- 选取A满足DepConstDep -/
theorem SmBd.inj3 (h:SmBd p K t): ∃ (A:Type) (_:CommRing A) (_:Algebra K A) (f:A →ₐ[K] E)
    (T:psIdl A dep), Function.Injective f ∧ DepConstDep p T ∧ (∀ I, f (T.coeff I) = t I) ∧
      ∀ y:Pt p ι K, f (ev A dep (Pt.map (algebraMap K A) y) T) = val t y := by
  have hcomm:IsMulCommutative (Algebra.adjoin K (Set.range t)) := by
    refine Algebra.isMulCommutative_adjoin K ?_
    rintro _ ⟨I, rfl⟩ _ ⟨J, rfl⟩ _
    exact h.commute6 I J
  let A:Type := Algebra.adjoin K (Set.range t)
  let _:CommRing A := { (inferInstance:Ring A) with mul_comm := hcomm.is_comm.comm }
  let f:A →ₐ[K] E := (Algebra.adjoin K (Set.range t)).val
  have hf:Function.Injective f := Subtype.val_injective
  obtain ⟨T, hs, hT⟩ := EndFunc.exliftA t (f:A →+* E) hf fun I => ⟨⟨t I, Algebra.subset_adjoin ⟨I, rfl⟩⟩, rfl⟩
  replace hT: ∀ I, f (T.coeff I) = t I := hT
  refine ⟨A, inferInstance, inferInstance, f, T, hf, ⟨hf ?_, fun S _ _ => EndFunc.depE45 fun J => ?_⟩, hT, fun y => ?_⟩
  · rw [constantCoeff_eq, hT, h.zero, map_one]
  · refine MvPolynomial.ext _ _ fun I => hf ?_
    rw [EndFunc.coeff32 I J T hs, coeff_C_mul, mul_comm, map_mul, hT, hT, EndFunc.mulEqSupp h, map_sum]
    exact Finset.sum_congr rfl fun L _ => by rw [map_zsmul, hT]
  · rw [EndFunc.supp7 _ T hs, map_sum, val, Finsupp.sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [EndFunc.depEqMap, smul_eq_mul, mul_comm, map_mul, hT, AlgHom.commutes, Algebra.smul_def]
omit [Infinite K] in
/-- 选取函数t满足SmBd -/
theorem fNeSA (N:ℝ): ∃ t:ProjH dep →₀ Module.End K (smDep5 p dep K N), SmBd (E := Module.End K (smDep5 p dep K N)) p K t ∧
    (∀ I Q, (t I Q:psIdl K dep) = D p K I Q) ∧ ∀ (y:Pt p ι K) Q, (val (E := Module.End K (smDep5 p dep K N)) t y Q:psIdl K dep) = algIndepEqZero dep K y Q := by
  exact ⟨EndFunc.idealAdj p dep K N, EndFunc.dep56 N, EndFunc.dep39, EndFunc.dep46⟩
/-- 用外延性，将幂写作D值 -/
theorem finsupp21 [CharP K p] (l:ι) (i s:ℕ) (hi:i+1 < dep l) :
    D p K (Finsupp.single (⟨(l, i), by dsimp only; omega⟩:inrE dep) s)^p =
      D p K (Finsupp.single (⟨(l, i+1), hi⟩:inrE dep) s) := by
  refine LinearMap.ext fun Q => ?_
  obtain ⟨N, hN⟩ := EndFunc.qMemDep8 (p := p) Q
  obtain ⟨A, _, _, f, T, -, hT, hf, -⟩ := (EndFunc.dep56 (p := p) (dep := dep) (K := K) N).inj3
  have hp:(p:A) = 0 := by rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have hpowA := congrArg f (hT.coeff40 hp l i s hi)
  rw [map_pow, hf, hf] at hpowA
  exact (EndFunc.depEqPow _ p ⟨Q, hN⟩).symm.trans (by rw [hpowA, EndFunc.dep39])
end APF.PPM.WCP
end
end

/- P.M99666 -/
section
noncomputable section
namespace APF.PPM.WCP.ConstEqPderiv
open MvPolynomial
variable {p:ℕ} {ι:Type} [DecidableEq ι] {dep:ι → ℕ} {A:Type} [CommRing A]
/-- 以(l为首项构造exHt -/
def exHt (l:ι) (k:ℕ) (h:k < dep l):inrE dep := ⟨(l, k), h⟩
/-- 逐点证domDeg为零 -/
theorem depEqZero:domDeg p (0:ProjH dep) = 0 := funext fun _ => map_zero _
/-- 逐点证domDeg保持加法 -/
theorem add15 (I J:ProjH dep):domDeg p (I+J) = domDeg p I+domDeg p J := funext fun _ => map_add _ _ _
/-- 证明domDeg与数乘相容 -/
theorem canHeightsEq (n:ℕ) (I:ProjH dep):domDeg p (n • I) = n • domDeg p I := funext fun _ => map_nsmul _ _ _
/-- 逐点，把domDeg化为Pi.single -/
theorem finsuppEqSingle (v:inrE dep) (s:ℕ):domDeg p (Finsupp.single v s) = Pi.single v.1.1 (s*p^v.1.2) := by
  funext l
  rw [domDeg, Finsupp.weight_single, Pi.single_apply]
  by_cases h:v.1.1 = l
  · simp [h]
  · simp [h, Ne.symm h]
/-- 把domDeg化为Pi.single -/
theorem finsuppEqSingle3 (l:ι) (k:ℕ) (h:k < dep l) (s:ℕ) :
    domDeg p (Finsupp.single (exHt l k h) s) = Pi.single l (s*p^k) :=
  finsuppEqSingle _ _
/-- 改写得∃l,1≤domDeg p I l -/
theorem oneBd100 (hp:0 < p) {I:ProjH dep} (hI:I ≠ 0): ∃ l, 1 ≤ domDeg p I l := by
  obtain ⟨v, hvAux⟩ := Finsupp.ne_iff.1 hI
  have e:I-Finsupp.single v 1+Finsupp.single v 1 = I :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hvAux))
  refine ⟨v.1.1, ?_⟩
  rw [← e, add15, finsuppEqSingle, Pi.add_apply, Pi.single_eq_same, one_mul]
  exact le_add_left (Nat.pow_pos hp)
section iso
variable {σ:Type} [SetLike σ A] [AddSubmonoidClass σ A]
variable (p dep) in
/-- 用条件集定义depSR -/
def depSR (Φ:(ι → ℕ) → σ) [SetLike.GradedMonoid Φ]:Subsemiring (psIdl A dep) := {
  carrier := {P | ∀ I, P.coeff I ∈ Φ (domDeg p I)}
  zero_mem' := fun _ => zero_mem _, add_mem' := fun hP hQ I => add_mem (hP I) (hQ I)
  one_mem' := fun I => by
    rw [coeff_one]
    split_ifs with h
    · rw [← h, depEqZero]; exact SetLike.one_mem_graded Φ
    · exact zero_mem _
  mul_mem' := fun hP hQ I => by
    rw [coeff_mul]
    refine sum_mem fun q hq => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, add15]
    exact SetLike.mul_mem_graded (hP _) (hQ _) }
variable {Φ:(ι → ℕ) → σ} [SetLike.GradedMonoid Φ]
/-- 推出monomial J a∈depSR p dep Φ -/
theorem monomialDep {J:ProjH dep} {a:A} (ha:a ∈ Φ (domDeg p J)):monomial J a ∈ depSR p dep Φ := fun I => by
  rw [coeff_monomial]
  split_ifs with h
  · exact h ▸ ha
  · exact zero_mem _
end iso
/-- 用闭包定义addSMon6 -/
def addSMon6 (w₀:ι → ℕ) (ν:A) (w:ι → ℕ):AddSubmonoid A :=
  AddSubmonoid.closure {x | ∃ s:ℕ, w = s • w₀ ∧ x = ν^s}
omit [DecidableEq ι] in
/-- 由closure_mono推得gradedSMon -/
theorem gradedSMon (w₀:ι → ℕ) (ν:A):SetLike.GradedMonoid (addSMon6 w₀ ν) where
  one_mem := AddSubmonoid.subset_closure ⟨0, by simp, by simp⟩
  mul_mem := fun w w' x y hx hy => by
    have := AddSubmonoid.mul_mem_mul hx hy
    rw [addSMon6, addSMon6, AddSubmonoid.closure_mul_closure] at this
    refine AddSubmonoid.closure_mono ?_ this
    rintro _ ⟨_, ⟨s, rfl, rfl⟩, _, ⟨t, rfl, rfl⟩, rfl⟩
    exact ⟨s+t, (add_smul _ _ _).symm, (pow_add _ _ _).symm⟩
/-- 为addSMon6给出GradedMonoid -/
instance (w₀:ι → ℕ) (ν:A):SetLike.GradedMonoid (addSMon6 w₀ ν) := gradedSMon w₀ ν
omit [DecidableEq ι] in
/-- 反证证使x与乘z的积相等 -/
theorem wEqPow {w₀ w:ι → ℕ} (h₀:w₀ ≠ 0) {ν x:A} (hx:x ∈ addSMon6 w₀ ν w) (h0:x ≠ 0) :
    ∃ s z:ℕ, w = s • w₀ ∧ x = z*ν^s := by
  by_cases h: ∃ s:ℕ, w = s • w₀
  · obtain ⟨s, rfl⟩ := h
    have:addSMon6 w₀ ν (s • w₀) ≤ AddSubmonoid.closure {ν^s} := by
      refine AddSubmonoid.closure_mono ?_
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨l, hl⟩ := Function.ne_iff.1 h₀
      rw [Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hl) (congrFun ht l), Set.mem_singleton_iff]
    obtain ⟨z, rfl⟩ := AddSubmonoid.mem_closure_singleton.1 (this hx)
    exact ⟨s, z, rfl, nsmul_eq_mul _ _⟩
  · have:addSMon6 w₀ ν w ≤ ⊥ := AddSubmonoid.closure_le.2 fun _ ⟨s, hs, _⟩ => absurd ⟨s, hs⟩ h
    exact absurd (AddSubmonoid.mem_bot.1 (this hx)) h0
omit [DecidableEq ι] in
/-- 环化简，把系数化为和 -/
theorem coeff67 (v:inrE dep) (P Q:psIdl A dep) :
    (P*Q).coeff (Finsupp.single v 1) =
      P.coeff (Finsupp.single v 1)*constantCoeff Q+constantCoeff P*Q.coeff (Finsupp.single v 1) := by
  have key: ∀ R:psIdl A dep, R.coeff (Finsupp.single v 1) = constantCoeff (pderiv v R) := fun R => by
    rw [constantCoeff_eq, coeff_pderiv]; simp
  rw [key, key, key, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  ring
omit [DecidableEq ι] in
/-- 将系数展开为系数和 -/
theorem coeff63 {β:Type} (v:inrE dep) (s:Finset β) {f:β → psIdl A dep}
    (hf: ∀ b ∈ s, constantCoeff (f b) = 1) :
    (∏ b ∈ s, f b).coeff (Finsupp.single v 1) = ∑ b ∈ s, (f b).coeff (Finsupp.single v 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_one, (Finsupp.single_ne_zero.2 one_ne_zero).symm]
  | insert b s hb ih =>
    have hs: ∀ b ∈ s, constantCoeff (f b) = 1 := fun b h => hf b (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert hb, Finset.sum_insert hb, coeff67, ih hs, map_prod,
      Finset.prod_eq_one hs, hf b (Finset.mem_insert_self _ _), mul_one, one_mul]
variable [Fact p.Prime] [Fintype ι]
variable (p dep A) in
/-- 由carrier构造sMonDep -/
def sMonDep:Submonoid (psIdl A dep) where
  carrier := {T | DepConstDep p T}
  one_mem' := ⟨map_one _, fun _ _ _ _ _ => by simp⟩
  mul_mem' := fun hP hQ =>
    ⟨by rw [map_mul, hP.zero, hQ.zero, mul_one], fun S _ _ x y => by
      rw [map_mul, map_mul, map_mul, hP.add, hQ.add]; ring⟩
omit [DecidableEq ι] [Fintype ι] in
/-- 按定义证属于sMonDep的判据 -/
theorem sMonDepIff {T:psIdl A dep}:T ∈ sMonDep p dep A ↔ DepConstDep p T := Iff.rfl
variable (K:Type) [CommRing K] [Algebra K A] {T:psIdl A dep}
omit [Fact p.Prime] [Fintype ι] in
/-- 按定义证T.coeff I属于sm113 -/
theorem coeffSm (T:psIdl A dep) (I:ProjH dep):T.coeff I ∈ sm113 p K T (domDeg p I) :=
  Submodule.subset_span ⟨I, rfl, rfl⟩
omit [Fintype ι] in
/-- 改写证明gradedSm -/
theorem gradedSm (h:DepConstDep p T):SetLike.GradedMonoid (sm113 p K T) where
  one_mem := by
    have := coeffSm (p := p) K T 0
    rwa [depEqZero, ← constantCoeff_eq, h.zero] at this
  mul_mem := fun _ _ _ _ hx hy => h.mulPreimage K hx hy
omit [Fintype ι] in
/-- 对k归纳，将T.coeff化为幂 -/
theorem coeff75 (hp:(p:A) = 0) (h:DepConstDep p T) (l:ι) (h0:0 < dep l) (k:ℕ) (hk:k < dep l) :
    T.coeff (Finsupp.single (exHt l k hk) 1) = T.coeff (Finsupp.single (exHt l 0 h0) 1)^p^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ← ih (by omega)]
    exact (h.coeff40 hp l k 1 hk).symm
omit [Fintype ι] in
/-- 用幂律证整数运算证幂为零 -/
theorem coeffEqZero13 (hp:(p:A) = 0) (h:DepConstDep p T) (l:ι) (h0:0 < dep l) :
    T.coeff (Finsupp.single (exHt l 0 h0) 1)^p^dep l = 0 := by
  obtain ⟨k, hk⟩: ∃ k, dep l = k+1 := ⟨dep l-1, by omega⟩
  have := h.coeffEqZero16 hp (exHt l k (by omega)) hk.symm one_ne_zero
  rw [coeff75 hp h l h0, ← pow_mul, ← pow_succ, ← hk] at this
  exact this
end APF.PPM.WCP.ConstEqPderiv
end
end

/- P.M41683 -/
section
noncomputable section
namespace APF.PPM.WCP.ConstEqPderiv
open MvPolynomial
variable {p:ℕ} [Fact p.Prime] {ι:Type} {dep:ι → ℕ}
section frobenius
variable {S:Type} [CommRing S]
/-- 把系数化为幂 -/
theorem wittEqCoeff23 (hp:(p:S) = 0) (x:WittVector p S) (k:ℕ) :
    (WittVector.frobenius x).coeff k = x.coeff k^p := by
  rcases subsingleton_or_nontrivial S with _ | _
  · exact Subsingleton.elim _ _
  · have:CharP S p := (CharP.charP_iff_prime_eq_zero (Fact.out:p.Prime)).2 hp
    exact WittVector.coeff_frobenius_charP p x k
/-- 对i归纳，把系数化为幂 -/
theorem wittEqCoeff13 (hp:(p:S) = 0) (i:ℕ) (x:WittVector p S) (k:ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] x).coeff k = x.coeff k^p^i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', wittEqCoeff23 hp, ih, ← pow_mul, ← pow_succ]
/-- 把系数化为幂 -/
theorem coeff22 (hp:(p:S) = 0) (i:ι → ℕ) (z:Pt p ι S) (l:ι) (k:ℕ) :
    (Pt.valBd3 i z l).coeff k = (z l).coeff k^p^i l :=
  wittEqCoeff13 hp _ _ _
/-- 逐点证valBd3保持加法 -/
theorem add135 (i:ι → ℕ) (x y:Pt p ι S):Pt.valBd3 i (x+y) = Pt.valBd3 i x+Pt.valBd3 i y :=
  funext fun l => iterate_map_add WittVector.frobenius (i l) (x l) (y l)
omit [Fact p.Prime] in
/-- 改写证p:S为零 -/
theorem valEqZero216 {A:Type} [CommRing A] (hp:(p:A) = 0) (S:Type) [CommRing S] [Algebra A S] :
    (p:S) = 0 := by
  rw [← map_natCast (algebraMap A S), hp, map_zero]
end frobenius
variable {A:Type} [CommRing A]
omit [Fact p.Prime] in
/-- 按定义，把系数化为X v -/
theorem evalEqInr (v:inrE dep):(aevalId p dep A v.1.1).coeff v.1.2 = X v := by
  simp only [aevalId, WittVector.coeff_mk, dite_eq_left v.2]
  rfl
/-- 改写核对ev的等式 -/
theorem dep50 (hp:(p:A) = 0) {S:Type} [CommRing S] [Algebra A S] (z:Pt p ι S) (Q:psIdl A dep) :
    ev A dep (Pt.valBd3 (fun _ => 1) z) Q = ev A dep z (expand p Q) := by
  have:ev A dep (Pt.valBd3 (fun _ => 1) z) = (ev A dep z).comp (expand p) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [depEqCoeff, coeff22 (valEqZero216 hp S), AlgHom.comp_apply, expand_X, map_pow, depEqCoeff, pow_one]
  rw [this, AlgHom.comp_apply]
variable (p dep A) in
/-- 用映射定义mvPInr10 -/
def mvPInr10 (b:Bool):Pt p ι (MvPolynomial (Bool × inrE dep) A) :=
  Pt.map ((rename (Prod.mk b):psIdl A dep →ₐ[A] _):psIdl A dep →+* MvPolynomial (Bool × inrE dep) A) (aevalId p dep A)
/-- 逐点，把映射化为Pt.valBd3 -/
theorem expand2 (hp:(p:A) = 0) (b:Bool) :
    Pt.map ((expand p (σ := Bool × inrE dep) (R := A) :):_ →+* _) (mvPInr10 p dep A b) =
      Pt.valBd3 (fun _ => 1) (mvPInr10 p dep A b) := by
  funext l
  ext1 k
  rw [coeff22 (valEqZero216 hp _)]
  simp only [Pt.map, mvPInr10, WittVector.map_coeff, aevalId]
  split_ifs with h
  · have e:rename (Prod.mk b) (X ⟨(l, k), h⟩:psIdl A dep) = X (b, (⟨(l, k), h⟩:inrE dep)) := rename_X _ _
    simp only [RingHom.coe_coe, e, pow_one]
    exact expand_X p _
  · simp [(Fact.out:p.Prime).ne_zero]
/-- 用外延性，将ev化为积 -/
theorem dep62 {T:psIdl A dep}
    (h:ev A dep (mvPInr10 p dep A false+mvPInr10 p dep A true) T =
      ev A dep (mvPInr10 p dep A false) T*ev A dep (mvPInr10 p dep A true) T)
    (S:Type) [CommRing S] [Algebra A S] (x y:Pt p ι S) :
    ev A dep (x+y) T = ev A dep x T*ev A dep y T := by
  let ψ:MvPolynomial (Bool × inrE dep) A →ₐ[A] S :=
    aeval fun q => ((bif q.1 then y else x) q.2.1.1).coeff q.2.1.2
  have hψ: ∀ b l, WittVector.truncate (dep l) (Pt.map (ψ:_ →+* S) (mvPInr10 p dep A b) l) =
      WittVector.truncate (dep l) ((bif b then y else x) l) := fun b l => by
    ext k
    have hk:(aevalId p dep A l).coeff k = X ⟨(l, k), k.2⟩ := evalEqInr ⟨(l, k), k.2⟩
    simp only [WittVector.coeff_truncate, Pt.map, mvPInr10, WittVector.map_coeff, hk, RingHom.coe_coe]
    exact (congrArg ψ (rename_X _ _)).trans (aeval_X _ _)
  have hx := evalId5L (K := A) (hψ false)
  have hy := evalId5L (K := A) (hψ true)
  have hxy:ev A dep (Pt.map (ψ:_ →+* S) (mvPInr10 p dep A false) +
      Pt.map (ψ:_ →+* S) (mvPInr10 p dep A true)) = ev A dep (x+y) :=
    evalId5L fun l => by simp only [Pi.add_apply, map_add, hψ, Bool.cond_true, Bool.cond_false]
  have := congrArg ψ h
  rw [map_mul, sfE, sfE, sfE, Pt.add41, hx, hy, hxy] at this
  exact this
/-- 反证得∃T',expand p T'=T -/
theorem expandEqT {σ:Type} (hp:(p:A) = 0) {T:MvPolynomial σ A} (h: ∀ v, pderiv v T = 0) :
    ∃ T', expand p T' = T := by
  classical
  have hd: ∀ a ∈ T.support, ∀ v, p ∣ a v := fun a ha v => by
    by_contra hvAux
    have hv0Aux:a v ≠ 0 := fun h0 => hvAux (h0 ▸ dvd_zero p)
    have e:a-Finsupp.single v 1+Finsupp.single v 1 = a :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hv0Aux))
    have e':(((a-Finsupp.single v 1:σ →₀ ℕ) v:ℕ):A)+1 = (a v:A) := by
      have := congrArg (fun f:σ →₀ ℕ => ((f v:ℕ):A)) e
      simpa using this
    have h0 := coeff_pderiv (i := v) T (a-Finsupp.single v 1)
    rw [h v, e, e'] at h0
    have hu:IsUnit (a v:A) := by
      have:IsCoprime (p:A) (a v:A) := (((Fact.out:p.Prime).coprime_iff_not_dvd).2 hvAux).cast
      rwa [hp, isCoprime_zero_left] at this
    exact mem_support_iff.1 ha (hu.mul_left_eq_zero.1 h0.symm)
  refine ⟨∑ a ∈ T.support, monomial (a.mapRange (· / p) (Nat.zero_div p)) (T.coeff a), ?_⟩
  rw [map_sum]
  conv_rhs => rw [T.as_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [expand_monomial]
  congr 2
  ext v
  simp [Nat.mul_div_cancel' (hd a ha v)]
/-- 改写得DepConstDep p T -/
theorem constCoeffEqZero (hp:(p:A) = 0) {T:psIdl A dep} (h:DepConstDep p (expand p T)):DepConstDep p T where
  zero := by
    have := h.zero
    rwa [constantCoeff_eq, coeff_expand_zero p (Fact.out:p.Prime).ne_zero] at this
  add := dep62 <| expand_injective (Fact.out:p.Prime).pos <| by
    rw [map_mul, sfE, sfE, sfE, Pt.add41, expand2 hp, expand2 hp, ← add135,
      dep50 hp, dep50 hp, dep50 hp, h.add]
/-- 选取T满足DepConstDep -/
theorem qEqEval [Fintype ι] [DecidableEq ι] (hp:(p:A) = 0) {T:psIdl A dep}
    (h:DepConstDep p T) (h1: ∀ v, T.coeff (Finsupp.single v 1) = 0) :
    ∃ T':psIdl A dep, DepConstDep p T' ∧ expand p T' = T := by
  have hd: ∀ v:inrE dep, pderiv v T = 0 := fun v =>
    pderivEqZero5 (p := p) (fun u _ => by rw [h.algMap36, h1, map_zero, zero_mul]) v rfl
  obtain ⟨T', rfl⟩ := expandEqT hp hd
  exact ⟨T', constCoeffEqZero hp h, rfl⟩
end APF.PPM.WCP.ConstEqPderiv
end
end

/- P.M59360 -/
section
noncomputable section
namespace APF.PPM.WCP.ProdEqOneDep
variable {p:ℕ} [Fact p.Prime] {ι:Type} [Fintype ι] [DecidableEq ι] {dep:ι → ℕ}
/-- 用p控制0:ℝ -/
theorem castPosOutLt:(0:ℝ) < p := Nat.cast_pos.2 (Fact.out:p.Prime).pos
/-- 用p控制1:ℝ -/
theorem pBd:(1:ℝ) < p := Nat.one_lt_cast.2 (Fact.out:p.Prime).one_lt
omit [Fact p.Prime] [DecidableEq ι] in
/-- 将Finsupp.weight展开为求和 -/
theorem expEqIci (w:inrE dep → ℝ) (s:ProjH dep):Finsupp.weight w s = ∑ β, s β*w β := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp
omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
/-- 证明finsuppWt保持加法 -/
theorem add292 (ω:ι → ℝ) (s s':ProjH dep):finsuppWt p ω (s+s') = finsuppWt p ω s+finsuppWt p ω s' := map_add _ _ _
omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
/-- 证明affHt保持加法 -/
theorem affHt9 (s s':ProjH dep):affHt p (s+s') = affHt p s+affHt p s' := map_add _ _ _
omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
/-- 将finsuppWt化为积 -/
theorem finsuppEqPow5 (ω:ι → ℝ) (β:inrE dep) (e:ℕ) :
    finsuppWt p ω (Finsupp.single β e) = e*(ω β.1.1/(p:ℝ)^β.1.2) := by
  simp [finsuppWt, Finsupp.weight_single]
omit [Fact p.Prime] [Fintype ι] in
/-- 化简求valLtOne2的值 -/
theorem depEq (l l':ι):valLtOne2 {l} l' = if l' = l then 1 else 0 := by simp [valLtOne2]
omit [Fact p.Prime] [Fintype ι] in
/-- 分类证valLtOne2非负 -/
theorem valNonneg21 (l l':ι):0 ≤ valLtOne2 {l} l' := by
  rw [depEq]
  split_ifs <;> norm_num
/-- 用finsuppWt控制商 -/
theorem powBd687 {s:ProjH dep} {β:inrE dep} (h:s β ≠ 0):1/(p:ℝ)^β.1.2 ≤ finsuppWt p (valLtOne2 {β.1.1}) s := by
  have hp := castPosOutLt (p := p)
  rw [finsuppWt, expEqIci]
  refine le_trans ?_ (Finset.single_le_sum (f := fun γ:inrE dep => s γ*(valLtOne2 {β.1.1} γ.1.1/(p:ℝ)^γ.1.2))
    (fun γ _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (valNonneg21 _ _) (by positivity))) (Finset.mem_univ β))
  rw [depEq, ite_eq_left rfl]
  exact le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (Nat.pos_of_ne_zero h))
variable (p) in
/-- 将finsuppWt化为积 -/
def DepCondL (u:ι → ℕ) (s:ProjH dep):Prop := ∀ l, finsuppWt p (valLtOne2 {l}) s = (u l:ℝ)*p/(p:ℝ)^dep l
variable (p) in
/-- 要求DepCondL p u s∧2≤s.degree -/
def DepDeg (u:ι → ℕ) (s:ProjH dep):Prop := DepCondL p u s ∧ 2 ≤ s.degree
omit [Fact p.Prime] [Fintype ι] in
/-- 化简证环化简验证AddCommMon -/
theorem depDep:AddCommMon (DepCondL p (dep := dep)) where
  zero l := by simp [finsuppWt]
  add u u' s s' h h' l := by
    rw [add292, h l, h' l, Pi.add_apply, Nat.cast_add]
    ring
omit [Fintype ι] in
/-- 化简得1≤s.degree -/
theorem DepCondL.rkBd28 {u:ι → ℕ} {s:ProjH dep} (h:DepCondL p u s) (hu:u ≠ 0):1 ≤ s.degree := by
  have hp := castPosOutLt (p := p)
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hu
  rw [Nat.one_le_iff_ne_zero, Ne, Finsupp.degree_eq_zero_iff]
  rintro rfl
  have h1:(0:ℝ) < (u l:ℝ)*p/(p:ℝ)^dep l := by
    have:(0:ℝ) < u l := Nat.cast_pos.2 (Nat.pos_of_ne_zero hl)
    positivity
  rw [← h l] at h1
  simp [finsuppWt] at h1
omit [Fintype ι] in
/-- 改写得DepDeg p (u+u') (s+s') -/
theorem mapLeAdd (u u':ι → ℕ) (s s':ProjH dep) (hu:u ≠ 0) (hu':u' ≠ 0) (h:DepCondL p u s) (h':DepCondL p u' s') :
    DepDeg p (u+u') (s+s') :=
  ⟨depDep.add _ _ _ _ h h', by
    rw [map_add]
    exact add_le_add (h.rkBd28 hu) (h'.rkBd28 hu')⟩
omit [Fintype ι] in
/-- 构造DepCondL所需见证 -/
theorem depSingle (β:inrE dep) {k:ℕ} (hk:k ≤ β.1.2) :
    DepCondL p (Pi.single β.1.1 (p^(dep β.1.1-1-k))) (Finsupp.single β (p^(β.1.2-k))) := by
  have hp := castPosOutLt (p := p)
  intro l
  rw [finsuppEqPow5, depEq]
  split_ifs with h
  · subst h
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hk
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_lt β.2
    have e1:β.1.2-k = a := by omega
    have e2:dep β.1.1-1-k = a+b := by omega
    rw [Pi.single_eq_same, e1, e2, hb, ha]
    push_cast
    field_simp
    ring
  · rw [Pi.single_eq_of_ne' h]
    simp
variable (p) in
/-- 定义subA13 -/
def subA13 (a s:ProjH dep):Prop := (∀ l, finsuppWt p (valLtOne2 {l}) s = finsuppWt p (valLtOne2 {l}) a) ∧ affHt p a ≤ affHt p s
variable (p) in
/-- 定义AffHt -/
def AffHt (a s:ProjH dep):Prop := (∀ l, finsuppWt p (valLtOne2 {l}) s = finsuppWt p (valLtOne2 {l}) a) ∧ affHt p a < affHt p s
omit [Fact p.Prime] [Fintype ι] in
/-- 用add_le_add推出AddCommMon -/
theorem dep63:AddCommMon (subA13 p (dep := dep)) where
  zero := ⟨fun _ => rfl, le_rfl⟩
  add a b s s' h h' := ⟨fun l => by rw [add292, add292, h.1, h'.1], by
    rw [affHt9, affHt9]
    exact add_le_add h.2 h'.2⟩
omit [Fact p.Prime] [Fintype ι] in
/-- 改写得AffHt p (a+b) (s+s') -/
theorem addLtLtLe (a b s s':ProjH dep) (h:AffHt p a s) (h':subA13 p b s'):AffHt p (a+b) (s+s') :=
  ⟨fun l => by rw [add292, add292, h.1, h'.1], by
    rw [affHt9, affHt9]
    exact add_lt_add_of_lt_of_le h.2 h'.2⟩
/-- 推出AffHt p (Finsupp.single β 1) s -/
theorem DepDeg.finsuppSingle18 {β:inrE dep} {s:ProjH dep} (h:DepDeg p (Pi.single β.1.1 (p^(dep β.1.1-1-β.1.2))) s) :
    AffHt p (Finsupp.single β 1) s := by
  have hp := castPosOutLt (p := p)
  have hdegAux: ∀ l, finsuppWt p (valLtOne2 {l}) s = finsuppWt p (valLtOne2 {l}) (Finsupp.single β 1) := fun l => by
    have := depSingle (p := p) β le_rfl l
    rw [Nat.sub_self, pow_zero] at this
    rw [h.1 l, this]
  have hβ:finsuppWt p (valLtOne2 {β.1.1}) s = 1/(p:ℝ)^β.1.2 := by
    rw [hdegAux, finsuppEqPow5, depEq, ite_eq_left rfl, Nat.cast_one, one_mul]
  have hEquivFinIff: ∀ γ, s γ ≠ 0 → γ.1.1 = β.1.1 ∧ β.1.2 ≤ γ.1.2 := fun γ hγ => by
    have h1 := powBd687 (p := p) hγ
    have hl:γ.1.1 = β.1.1 := by
      by_contra hNeA
      rw [hdegAux, finsuppEqPow5, depEq, ite_eq_right (Ne.symm hNeA), zero_div, mul_zero] at h1
      exact absurd h1 (not_le.2 (by positivity))
    rw [hl, hβ, one_div_le_one_div (by positivity) (by positivity), pow_le_pow_iff_right₀ pBd] at h1
    exact ⟨hl, h1⟩
  obtain ⟨γ, hγ, hlt⟩: ∃ γ, s γ ≠ 0 ∧ β.1.2 < γ.1.2 := by
    by_contra hn
    have hs:s = Finsupp.single β (s β) := by
      ext γ
      by_cases e:γ = β
      · simp [e]
      · rw [Finsupp.single_eq_of_ne e]
        by_contra hγ
        exact e (Subtype.ext (Prod.ext (hEquivFinIff γ hγ).1 (le_antisymm (not_lt.1 fun hlt => hn ⟨γ, hγ, hlt⟩)
          (hEquivFinIff γ hγ).2)))
    have h2 := h.2
    rw [hs, Finsupp.degree_single] at h2
    rw [hs, finsuppEqPow5, depEq, ite_eq_left rfl, mul_eq_right₀ (by positivity), Nat.cast_eq_one] at hβ
    omega
  refine ⟨hdegAux, ?_⟩
  have e:affHt p (Finsupp.single β 1) = β.1.2*finsuppWt p (valLtOne2 {β.1.1}) s := by
    rw [hβ, affHt, Finsupp.weight_single, one_smul, mul_one_div]
  have key: ∀ γ:inrE dep, s γ ≠ 0 → (β.1.2:ℝ)*(s γ*(valLtOne2 {β.1.1} γ.1.1/(p:ℝ)^γ.1.2)) =
      s γ*(β.1.2/(p:ℝ)^γ.1.2) := fun γ hγ => by
    rw [depEq, ite_eq_left (hEquivFinIff γ hγ).1]
    ring
  rw [e, finsuppWt, affHt, expEqIci, expEqIci, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun γ _ => ?_) ⟨γ, Finset.mem_univ _, ?_⟩
  · by_cases h0:s γ = 0
    · simp [h0]
    · rw [key γ h0]
      gcongr
      exact (hEquivFinIff γ h0).2
  · rw [key γ hγ]
    have:(0:ℝ) < s γ := Nat.cast_pos.2 (Nat.pos_of_ne_zero hγ)
    gcongr
/-- 清分母时用和式控制p -/
theorem DepCondL.logBd12 {l:ι} {n:ℕ} {s:ProjH dep} (h:DepCondL p (Pi.single l n) s) (hn:p^dep l ≤ n) (D:ℕ) :
    (p:ℝ) ≤ ∑ β, ((p^D*s β:ℕ):ℝ)/(p:ℝ)^(D+β.1.2) := by
  have hp := castPosOutLt (p := p)
  have h1:(p:ℝ) ≤ finsuppWt p (valLtOne2 {l}) s := by
    rw [h l, Pi.single_eq_same, le_div_iff₀ (by positivity), mul_comm]
    gcongr
    exact_mod_cast hn
  rw [finsuppWt, expEqIci] at h1
  refine h1.trans (Finset.sum_le_sum fun β _ => ?_)
  have e:((p^D*s β:ℕ):ℝ)/(p:ℝ)^(D+β.1.2) = s β*(1/(p:ℝ)^β.1.2) := by
    push_cast
    rw [pow_add]
    field_simp
  rw [e, depEq]
  gcongr
  split_ifs <;> norm_num
/-- 归纳时用2*p^(D+j)控制和式 -/
theorem rangeLePow5 (D j:ℕ): ∑ i ∈ Finset.range D, p^(j+1)*p^i ≤ 2*p^(D+j) := by
  induction D with
  | zero => simp
  | succ D ih =>
    have h2:2*p^(D+j) ≤ p*p^(D+j) := Nat.mul_le_mul_right _ (Fact.out:p.Prime).two_le
    have e1:p^(j+1)*p^D = p*p^(D+j) := by ring
    have e2:p^(D+1+j) = p*p^(D+j) := by ring
    rw [Finset.sum_range_succ, e1, e2]
    omega
end APF.PPM.WCP.ProdEqOneDep
end
end

/- P.M30009 -/
section
noncomputable section
namespace APF.PPM.WCP.RestrictRestrict
open MvPolynomial
variable {p:ℕ} [Fact p.Prime] {ι:Type} [Fintype ι] [DecidableEq ι] {dep:ι → ℕ} {K:Type} [Field K] {N:ℝ}
variable (p K N) in
/-- 以映射复合构造prodGt -/
def prodGt (I:ProjH dep):DualCarrier p dep K N := (lcoeff K I).comp (smDep5 p dep K N).subtype
omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
/-- 按定义，把prodGt化为系数 -/
theorem prodGtEqDep (I:ProjH dep) (Q:smDep5 p dep K N):prodGt p K N I Q = (Q:psIdl K dep).coeff I := rfl
omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
/-- 用量化式刻画φ -/
theorem valEqZero797 {M:Submodule K (psIdl K dep)} {φ:DualCarrier p dep K N} :
    φ ∈ natEqPoly p dep K N M ↔ ∀ Q:smDep5 p dep K N, (Q:psIdl K dep) ∈ M → φ Q = 0 :=
  Submodule.mem_dualAnnihilator φ
omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
/-- 单项式属于smDep5 -/
theorem monomialDep5 {I:ProjH dep} (hI:idlEqP p 1 I < N):(monomial I 1:psIdl K dep) ∈ smDep5 p dep K N :=
  (monomial_mem_restrictSupport K).2 (Or.inl hI)
omit [DecidableEq ι] in
/-- 验证depStrictBd -/
theorem depStrictBd (N:ℝ):{I:ProjH dep | idlEqP p 1 I < N}.Finite :=
  (depBd4 (p := p) N).subset fun a (h:idlEqP p 1 a < N) => (h.le:idlEqP p 1 a ≤ N)
omit [DecidableEq ι] in
/-- 将φ展开为有限和 -/
theorem sum274 (φ:DualCarrier p dep K N) :
    φ = ∑ I ∈ (depStrictBd (p := p) (dep := dep) N).toFinset.attach,
      φ ⟨monomial I.1 1, monomialDep5 ((depStrictBd N).mem_toFinset.1 I.2)⟩ • prodGt p K N I.1 := by
  refine LinearMap.ext fun Q => ?_
  have hQ:Q = ∑ I ∈ (depStrictBd (p := p) (dep := dep) N).toFinset.attach,
      (Q:psIdl K dep).coeff I.1 • (⟨monomial I.1 1, monomialDep5 ((depStrictBd N).mem_toFinset.1 I.2)⟩ :
        smDep5 p dep K N) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul, smul_monomial, smul_eq_mul, mul_one]
    rw [Finset.sum_attach _ fun I => (monomial I ((Q:psIdl K dep).coeff I):psIdl K dep)]
    conv_lhs => rw [(Q:psIdl K dep).as_sum]
    refine Finset.sum_subset (fun I hI => (Set.Finite.mem_toFinset _).2 (depIffSupp4.1 Q.2 I hI)) fun I _ hI => ?_
    rw [notMem_support_iff.1 hI, map_zero]
  conv_lhs => rw [hQ]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, prodGtEqDep, smul_eq_mul, mul_comm]
omit [DecidableEq ι] in
/-- 把natEqPoly化为张成空间 -/
theorem depEqSm (U:Set (ProjH dep)) :
    natEqPoly p dep K N (restrictSupport K U) = Submodule.span K (prodGt p K N '' Uᶜ) := by
  apply le_antisymm
  · intro φ hφ
    rw [sum274 φ]
    refine Submodule.sum_mem _ fun I _ => ?_
    by_cases hI:I.1 ∈ U
    · rw [valEqZero797.1 hφ _ ((monomial_mem_restrictSupport K).2 (Or.inl hI)), zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I.1, hI, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨I, hI, rfl⟩
    refine valEqZero797.2 fun Q hQ => ?_
    rw [prodGtEqDep]
    by_contra h
    exact hI (hQ (mem_support_iff.2 h))
omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
/-- 用外延性证natEqPoly为底元 -/
theorem depEqBot:natEqPoly p dep K N (smDep6 p dep K 1 N) = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  exact LinearMap.ext fun Q => valEqZero797.1 hφ Q Q.2
omit [Fintype ι] [DecidableEq ι] in
omit [Fact (Nat.Prime p)] in
/-- 反证证natEqPoly为顶元 -/
theorem depEqTop:natEqPoly p dep K N (smDep3 p dep K 1 N) = ⊤ := by
  rw [eq_top_iff]
  intro φ _
  refine valEqZero797.2 fun Q hQ => ?_
  have:Q = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_zero, ← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    exact fun a ha => absurd (depIffSupp4.1 Q.2 a ha) (not_lt.2 (depIffSupp3.1 hQ a ha))
  rw [this, map_zero]
omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
/-- 把映射化为natEqPoly -/
theorem dep28 {u u':Module.End K (smDep5 p dep K N)} {g:psIdl K dep →ₗ[K] psIdl K dep}
    (hu: ∀ Q, (u Q:psIdl K dep) = g Q) (h: ∀ Q, u (u' Q) = Q) (h': ∀ Q, u' (u Q) = Q) (M:Submodule K (psIdl K dep)) :
    (natEqPoly p dep K N M).map u.dualMap = natEqPoly p dep K N (M.comap g) := by
  apply le_antisymm
  · rintro _ ⟨φ, hφ, rfl⟩
    refine valEqZero797.2 fun Q hQ => valEqZero797.1 hφ (u Q) ?_
    rwa [hu]
  · intro ψ hψ
    refine ⟨u'.dualMap ψ, valEqZero797.2 fun Q hQ => valEqZero797.1 hψ (u' Q) ?_, LinearMap.ext fun Q => ?_⟩
    · rwa [Submodule.mem_comap, ← hu, h]
    · simp only [LinearMap.dualMap_apply, h']
/-- 由domDeg构造mapDom -/
def mapDom (p:ℕ) (a:ProjH dep):ι → ℕ := domDeg p (a.mapDomain evalEqZero8)
variable (p dep) in
/-- 用求和定义dep15 -/
def dep15 (ω:ι → ℝ) (w:ι → ℕ):ℝ := ∑ l, ω l*((w l:ℝ)*p/(p:ℝ)^dep l)
omit [Fact (Nat.Prime p)] in
/-- 把idlEqP化为dep15 -/
theorem dep19 (ω:ι → ℝ) (a:ProjH dep):idlEqP p ω a = dep15 p dep ω (domDeg p a) := depE ω a
omit [Fintype ι] [DecidableEq ι] in
/-- 逐点，把mapDomain化为a -/
theorem mapDep (a:ProjH dep):(a.mapDomain (evalEqZero8 (dep := dep))).mapDomain evalEqZero8 = a := by
  rw [← Finsupp.mapDomain_comp]
  have:(evalEqZero8 ∘ evalEqZero8:inrE dep → inrE dep) = id := funext vE10
  rw [this, Finsupp.mapDomain_id]
/-- 把finsuppWt化为dep15 -/
theorem dep30 (ω:ι → ℝ) (a:ProjH dep):finsuppWt p ω a = dep15 p dep ω (mapDom p a) := by
  rw [mapDom, ← dep19, ← mapDom2, mapDep]
omit [Fact p.Prime] [Fintype ι] in
/-- 逐点证domDeg保持加法 -/
theorem add15 (a b:ProjH dep):domDeg p (a+b) = domDeg p a+domDeg p b := funext fun _ => map_add _ _ _
omit [Fact p.Prime] [Fintype ι] in
/-- 逐点证domDeg为零 -/
theorem depEqZero:domDeg p (0:ProjH dep) = 0 := funext fun _ => map_zero _
omit [Fact p.Prime] [Fintype ι] in
/-- 逐点，把domDeg化为Pi.single -/
theorem finsuppEqSingle (v:inrE dep) (s:ℕ):domDeg p (Finsupp.single v s) = Pi.single v.1.1 (p^v.1.2*s) := by
  funext l
  rw [domDeg, Finsupp.weight_single, Pi.single_apply]
  by_cases h:v.1.1 = l
  · simp [h, mul_comm]
  · simp [h, Ne.symm h]
omit [Fact p.Prime] [Fintype ι] in
/-- 证明mapDom保持加法 -/
theorem mapDom3 (a b:ProjH dep):mapDom p (a+b) = mapDom p a+mapDom p b := by
  rw [mapDom, Finsupp.mapDomain_add, add15, mapDom, mapDom]
omit [Fact p.Prime] [Fintype ι] in
/-- 改写证mapDom为零 -/
theorem mapEqZero:mapDom p (0:ProjH dep) = 0 := by
  rw [mapDom, Finsupp.mapDomain_zero, depEqZero]
omit [Fact p.Prime] [Fintype ι] in
/-- 按定义，把mapDom化为Pi.single -/
theorem mapEqSingle (v:inrE dep) (s:ℕ) :
    mapDom p (Finsupp.single v s) = Pi.single v.1.1 (p^(evalEqZero8 v).1.2*s) := by
  rw [mapDom, Finsupp.mapDomain_single, finsuppEqSingle]
  rfl
omit [DecidableEq ι] in
/-- 改写证明depStrictBd2 -/
theorem depStrictBd2 (N:ℝ):{a:ProjH dep | finsuppWt p 1 a < N}.Finite := by
  refine ((depStrictBd (p := p) (dep := dep) N).image (Finsupp.mapDomain evalEqZero8)).subset fun a ha => ?_
  refine ⟨a.mapDomain evalEqZero8, ?_, mapDep a⟩
  rwa [Set.mem_ofPred_eq, ← mapDom2, mapDep]
omit [DecidableEq ι] in
/-- 形式指数中Module有限 -/
theorem dep83 (N:ℝ):Module.Finite K (smDep13 p dep K 1 N) :=
  have := (depStrictBd2 (p := p) (dep := dep) N).to_subtype
  Module.Finite.of_basis (basisRestrictSupport K _)
omit [Fintype ι] [DecidableEq ι] in
/-- 核对smDep13对维数的影响 -/
theorem rk38 (N:ℝ):Module.finrank K (smDep13 p dep K 1 N) = Module.finrank K (DualCarrier p dep K N) := by
  rw [rkEqDep2]
  exact Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)
set_option maxHeartbeats 460000 in
omit [DecidableEq ι] in
/-- 用外延性，把核化为smDep9 -/
theorem linEqDep (π:psIdl K dep →ₗ[K] DualCarrier p dep K N) (hlt:(smDep13 p dep K 1 N).map π = ⊤)
    (hgeAux:(smDep9 p dep K 1 N).map π = ⊥):LinearMap.ker π = smDep9 p dep K 1 N := by
  classical
  have hle:smDep9 p dep K 1 N ≤ LinearMap.ker π := LinearMap.le_ker_iff_map.2 hgeAux
  refine le_antisymm (fun φ hφ => ?_) hle
  have := dep83 (p := p) (dep := dep) (K := K) N
  have hinj:Function.Injective (π.domRestrict (smDep13 p dep K 1 N)) := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := π.domRestrict (smDep13 p dep K 1 N)) (rk38 (p := p) (K := K) (dep := dep) N)).2 ?_
    intro y
    have hy:y ∈ (smDep13 p dep K 1 N).map π := hlt.ge Submodule.mem_top
    obtain ⟨x,hx,e⟩ := Submodule.mem_map.1 hy
    exact ⟨⟨x,hx⟩,e⟩
  have hsup:smDep13 p dep K 1 N ⊔ smDep9 p dep K 1 N = ⊤ := by
    rw [smDep13, smDep9, restrictSupport_eq_span, restrictSupport_eq_span, ← Submodule.span_union, ← Set.image_union,
      ← restrictSupport_eq_span, ← restrictSupport_univ]
    congr 1
    ext a
    simpa using lt_or_ge _ _
  obtain ⟨φ₁, h₁, φ₂, h₂, rfl⟩ := Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top:φ ∈ _ ⊔ _)
  have h0:π φ₁ = 0 := by
    rw [LinearMap.mem_ker, map_add, LinearMap.mem_ker.1 (hle h₂), add_zero] at hφ
    exact hφ
  have:(⟨φ₁, h₁⟩:smDep13 p dep K 1 N) = 0 := hinj (by rw [map_zero]; exact h0)
  rw [show φ₁ = 0 from congrArg Subtype.val this, zero_add]
  exact h₂
end APF.PPM.WCP.RestrictRestrict
end
end

/- P.M61187 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
variable {p:ℕ} [Fact p.Prime]
/-- 用连乘定义rangeCoeff3 -/
def rangeCoeff3 (c:ℕ → ℕ) (n:ℕ) {S:Type} [CommRing S] (ξ:WittVector p S) (ν:S):S :=
  ∏ k ∈ Finset.range n, ∑ i ∈ Finset.range (p^n), (c i:S)*(ξ.coeff k*ν^p^k)^i
variable (p) in
/-- 要求WittMod含zero及one -/
structure WittMod (c:ℕ → ℕ):Prop where
  zero:c 0 = 1
  one:c 1 = 1
  add: ∀ (S:Type) [CommRing S], (p:S) = 0 → ∀ (n:ℕ) (ν:S), ν^p^n = 0 → ∀ ξ η:WittVector p S,
    rangeCoeff3 c n (ξ+η) ν = rangeCoeff3 c n ξ ν*rangeCoeff3 c n η ν
/-- 化简证f与rangeCoeff3换序 -/
theorem rangeCoeff (c:ℕ → ℕ) (n:ℕ) {S S':Type} [CommRing S] [CommRing S'] (f:S →+* S')
    (ξ:WittVector p S) (ν:S):f (rangeCoeff3 c n ξ ν) = rangeCoeff3 c n (WittVector.map f ξ) (f ν) := by
  simp [rangeCoeff3, WittVector.map_coeff]
/-- 化简得∃c,WittMod p c -/
theorem exPowInt: ∃ c, WittMod p c := by
  obtain ⟨b, hb0Aux, hb1, hb⟩ := PowComp.pow137 p
  refine ⟨fun i => (PadicInt.toZMod (b i)).val, by simp [hb0Aux, ZMod.val_one], by simp [hb1, ZMod.val_one], ?_⟩
  intro S _ hS n ν hν ξ η
  let f:ℤ_[p] →+* S := (ZMod.castHom (ringChar.dvd hS) S).comp PadicInt.toZMod
  have hf (i:ℕ):((PadicInt.toZMod (b i)).val:S) = f (b i) := ZMod.natCast_val _
  simpa only [rangeCoeff3, PowComp.rangeCoeff7, hf] using PowComp.rangeCoeff2 hb0Aux (hb n) f hν ξ η
end APF.PPM.WCP
end
end

/- P.M17682 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
variable {p:ℕ} [Fact p.Prime] {ι:Type} [Fintype ι] [DecidableEq ι] {dep:ι → ℕ}
variable (p dep) in
/-- 由rangeCoeff3构造cardEqMap -/
def cardEqMap (c:ℕ → ℕ) {A:Type} [CommRing A] (l:ι) (i:ℕ) (ν:A):psIdl A dep :=
  rangeCoeff3 c (dep l) (Pt.valBd3 (fun _ => i) (aevalId p dep A) l) (C ν)
section rangeCoeff3
variable {c:ℕ → ℕ} {n:ℕ} {S:Type} [CommRing S] {ξ η:WittVector p S} {ν:S}
omit [Fact p.Prime] in
/-- ξ换成η不改变rangeCoeff3 -/
private theorem prodRangeEq (h: ∀ k < n, ξ.coeff k = η.coeff k):rangeCoeff3 c n ξ ν = rangeCoeff3 c n η ν :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]
/-- 反证证有限和为一 -/
private theorem rangeEqOne6 (hc:c 0 = 1) (n:ℕ): ∑ i ∈ Finset.range (p^n), (c i:S)*0^i = 1 := by
  rw [Finset.sum_eq_single 0 (fun i _ hi => by rw [zero_pow hi, mul_zero])
    fun h => absurd (Finset.mem_range.2 (Nat.pow_pos (Fact.out:p.Prime).pos)) h, hc]
  simp
/-- 改写得rangeCoeff3 c n ξ ν=1 -/
private theorem one174 (hc:c 0 = 1) (h: ∀ k, ξ.coeff k*ν^p^k = 0):rangeCoeff3 c n ξ ν = 1 :=
  Finset.prod_eq_one fun k _ => by rw [h k, rangeEqOne6 hc]
/-- 化简得rangeCoeff3 c n ξ ν^p^n=1 -/
private theorem powEqOne23 (hc:c 0 = 1) (hp:(p:S) = 0) (hν:ν^p^n = 0):rangeCoeff3 c n ξ ν^p^n = 1 := by
  have h:ν ∣ rangeCoeff3 c n ξ ν-1 := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, rangeCoeff,
      one174 hc, sub_self]
    intro k
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self ν),
      zero_pow (Nat.pow_pos (Fact.out:p.Prime).pos).ne', mul_zero]
  obtain ⟨u, hu⟩ := h
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (Fact.out:p.Prime) 1 (ν*u) n
  rw [eq_add_of_sub_eq' hu, hr, mul_pow, hν, hp]
  simp
end rangeCoeff3
section fac
variable {c:ℕ → ℕ} {A:Type} [CommRing A]
omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
/-- 将系数写作X值 -/
private theorem eval119 (l:ι) (k:ℕ) (h:k < dep l):(aevalId p dep A l).coeff k = X (ConstEqPderiv.exHt l k h) :=
  ConstEqPderiv.evalEqInr (ConstEqPderiv.exHt l k h)
omit [Fintype ι] [DecidableEq ι] in
/-- 按定义，把ev化为代数映射 -/
private theorem dep69 (hp:(p:A) = 0) (l:ι) (i:ℕ) (ν:A) {S:Type} [CommRing S] [Algebra A S]
    (z:Pt p ι S) :
    ev A dep z (cardEqMap p dep c l i ν) = rangeCoeff3 c (dep l) (Pt.valBd3 (fun _ => i) z l) (algebraMap A S ν) := by
  have h := rangeCoeff c (dep l) (ev A dep z:psIdl A dep →+* S) (Pt.valBd3 (fun _ => i) (aevalId p dep A) l) (C ν)
  have hC:(ev A dep z:psIdl A dep →+* S) (C ν) = algebraMap A S ν := (ev A dep z).commutes ν
  rw [hC] at h
  refine h.trans (prodRangeEq fun k hk => ?_)
  rw [WittVector.map_coeff, ConstEqPderiv.coeff22 (ConstEqPderiv.valEqZero216 hp _), ConstEqPderiv.coeff22 (ConstEqPderiv.valEqZero216 hp _),
    map_pow, eval119 l k hk, RingHom.coe_coe, depEqCoeff]
  rfl
omit [Fintype ι] [DecidableEq ι] in
/-- 逐项，将cardEqMap展开为连乘 -/
private theorem dep48 (hp:(p:A) = 0) (l:ι) (i:ℕ) (ν:A) :
    cardEqMap p dep c l i ν = ∏ k:Fin (dep l), ∑ j ∈ Finset.range (p^dep l),
      monomial (Finsupp.single (ConstEqPderiv.exHt l k k.2) (p^i*j)) (c j*(ν^p^(k:ℕ))^j) := by
  rw [cardEqMap, rangeCoeff3, Finset.prod_range]
  refine Finset.prod_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ConstEqPderiv.coeff22 (ConstEqPderiv.valEqZero216 hp _), eval119 l k k.2, ← C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_pow, map_natCast]
  ring
omit [Fintype ι] in
/-- 环化简证cardEqMap属于depSR -/
private theorem depMemSubsemiringDep {σ:Type} [SetLike σ A] [AddSubmonoidClass σ A] {Φ:(ι → ℕ) → σ}
    [SetLike.GradedMonoid Φ] (hp:(p:A) = 0) {l:ι} {i:ℕ} {ν:A} (hν:ν ∈ Φ (Pi.single l (p^i))) :
    cardEqMap p dep c l i ν ∈ ConstEqPderiv.depSR p dep Φ := by
  rw [dep48 hp]
  refine prod_mem fun k _ => sum_mem fun j _ => ConstEqPderiv.monomialDep ?_
  have e:domDeg p (Finsupp.single (ConstEqPderiv.exHt l k k.2) (p^i*j)) =
      (p^(k:ℕ)*j) • (Pi.single l (p^i):ι → ℕ) := by
    rw [ConstEqPderiv.finsuppEqSingle3, ← Pi.single_smul, smul_eq_mul]
    congr 1
    ring
  rw [e, ← nsmul_eq_mul, ← pow_mul]
  exact nsmul_mem (SetLike.pow_mem_graded _ hν) _
omit [Fintype ι] [DecidableEq ι] in
/-- 改写证幂为一 -/
private theorem depEqOne2 (hc:c 0 = 1) (hp:(p:A) = 0) (l:ι) (i:ℕ) {ν:A} (hν:ν^p^dep l = 0) :
    cardEqMap p dep c l i ν^p^dep l = 1 :=
  powEqOne23 hc (ConstEqPderiv.valEqZero216 hp _) (by rw [← map_pow, hν, map_zero])
omit [Fintype ι] [DecidableEq ι] in
/-- 按定义，把expand化为cardEqMap -/
private theorem expandEqDep (hp:(p:A) = 0) (l:ι) (i:ℕ) (ν:A) :
    expand p (cardEqMap p dep c l i ν) = cardEqMap p dep c l (i+1) ν := by
  rw [← depEqQ (p := p) (expand p _), ← ConstEqPderiv.dep50 hp, dep69 hp]
  rfl
omit [Fintype ι] in
/-- 核对系数与分段式相等 -/
private theorem depEqPow5 (hc:WittMod p c) (hp:(p:A) = 0) (l:ι) (ν:A) (v:inrE dep) :
    (cardEqMap p dep c l 0 ν).coeff (Finsupp.single v 1) = if v.1.1 = l then ν^p^v.1.2 else 0 := by
  have hconst: ∀ k:Fin (dep l), constantCoeff (∑ j ∈ Finset.range (p^dep l),
      monomial (Finsupp.single (ConstEqPderiv.exHt l k k.2) (p^0*j)) (c j*(ν^p^(k:ℕ))^j)) = 1 := fun k => by
    rw [map_sum, ← rangeEqOne6 (p := p) hc.zero (dep l)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · simp [constantCoeff_monomial, hj]
  have hlinAux: ∀ k:Fin (dep l), (∑ j ∈ Finset.range (p^dep l),
      monomial (Finsupp.single (ConstEqPderiv.exHt l k k.2) (p^0*j)) (c j*(ν^p^(k:ℕ))^j):psIdl A dep).coeff
        (Finsupp.single v 1) = if ConstEqPderiv.exHt l k k.2 = v then ν^p^(k:ℕ) else 0 := fun k => by
    have h1:1 ∈ Finset.range (p^dep l) :=
      Finset.mem_range.2 (Nat.one_lt_pow k.pos.ne' (Fact.out:p.Prime).one_lt)
    rw [coeff_sum, Finset.sum_eq_single_of_mem 1 h1]
    · simp [coeff_monomial, hc.one, Finsupp.single_left_inj]
    · intro j _ hj
      simp [coeff_monomial, Finsupp.single_eq_single_iff, hj]
  rw [dep48 hp, ConstEqPderiv.coeff63 v _ fun k _ => hconst k, Finset.sum_congr rfl fun k _ => hlinAux k]
  obtain ⟨⟨l', k'⟩, hvAux⟩ := v
  split_ifs with h
  · obtain rfl:l' = l := h
    rw [Finset.sum_eq_single_of_mem ⟨k', hvAux⟩ (Finset.mem_univ _)]
    · exact ite_eq_left rfl
    · exact fun k _ hk => ite_eq_right fun e => hk (Fin.ext (congrArg (fun u:inrE dep => u.1.2) e))
  · exact Finset.sum_eq_zero fun k _ => ite_eq_right fun e => h (congrArg (fun u:inrE dep => u.1.1) e).symm
end fac
omit [Fintype ι] [DecidableEq ι] in
/-- 用add推出DepConstDep -/
theorem depA39 {c:ℕ → ℕ} (hc:WittMod p c) {A:Type} [CommRing A] (hp:(p:A) = 0) (l:ι) (i:ℕ) {ν:A}
    (hν:ν^p^dep l = 0):DepConstDep p (cardEqMap p dep c l i ν) := by
  refine ⟨?_, fun S _ _ x y => ?_⟩
  · rw [← depEqConstCoeff (p := p), dep69 hp]
    refine one174 hc.zero fun k => ?_
    rw [ConstEqPderiv.coeff22 hp, Pi.zero_apply, WittVector.zero_coeff,
      zero_pow (Nat.pow_pos (Fact.out:p.Prime).pos).ne', zero_mul]
  · rw [dep69 hp, dep69 hp, dep69 hp, ConstEqPderiv.add135, Pi.add_apply]
    exact hc.add S (ConstEqPderiv.valEqZero216 hp S) _ _ (by rw [← map_pow, hν, map_zero]) _ _
omit [Fintype ι] in
/-- 使domDeg p I与Pi.single相等 -/
theorem single34 (c:ℕ → ℕ) {A:Type} [CommRing A] (hp:(p:A) = 0) (l:ι) (i:ℕ) (ν:A) (I:ProjH dep)
    (hI:(cardEqMap p dep c l i ν).coeff I ≠ 0) :
    ∃ s z:ℕ, domDeg p I = Pi.single l (p^i*s) ∧ (cardEqMap p dep c l i ν).coeff I = z*ν^s := by
  have hν:ν ∈ ConstEqPderiv.addSMon6 (Pi.single l (p^i)) ν (Pi.single l (p^i)) :=
    AddSubmonoid.subset_closure ⟨1, (one_smul _ _).symm, (pow_one _).symm⟩
  have h0:(Pi.single l (p^i):ι → ℕ) ≠ 0 :=
    Pi.single_ne_zero_iff.2 (Nat.pow_pos (Fact.out:p.Prime).pos).ne'
  obtain ⟨s, z, hs, hz⟩ := ConstEqPderiv.wEqPow h0 (depMemSubsemiringDep hp hν I) hI
  exact ⟨s, z, by rw [hs, ← Pi.single_smul, smul_eq_mul, mul_comm], hz⟩
/-- 选取T满足DepConstDep -/
theorem DepConstDep.qEqEval {A:Type} [CommRing A] (hp:(p:A) = 0) {T:psIdl A dep} (h:DepConstDep p T)
    (h1: ∀ v, T.coeff (Finsupp.single v 1) = 0): ∃ T':psIdl A dep, DepConstDep p T' ∧ expand p T' = T :=
  ConstEqPderiv.qEqEval hp h h1
/-- 选取ν满足各项条件 -/
private theorem DepConstDep.depEqExpand {c:ℕ → ℕ} (hc:WittMod p c) (K:Type) [CommRing K] {A:Type} [CommRing A]
    [Algebra K A] (hp:(p:A) = 0) {T:psIdl A dep} (h:DepConstDep p T) :
    ∃ (ν:ι → A) (T':psIdl A dep), (∀ l, ν l ∈ sm113 p K T (Pi.single l (p^0))) ∧ (∀ l, ν l^p^dep l = 0) ∧
      DepConstDep p T' ∧ (∀ I, T'.coeff I ∈ sm113 p K T (p • domDeg p I)) ∧
      T = expand p T' * ∏ l, cardEqMap p dep c l 0 (ν l) := by
  have := ConstEqPderiv.gradedSm K h
  let ν:ι → A := fun l => if h0:0 < dep l then T.coeff (Finsupp.single (ConstEqPderiv.exHt l 0 h0) 1) else 0
  have hmem: ∀ l, ν l ∈ sm113 p K T (Pi.single l (p^0)) := fun l => by
    simp only [ν]
    split_ifs with h0
    · have := ConstEqPderiv.coeffSm (p := p) K T (Finsupp.single (ConstEqPderiv.exHt l 0 h0) 1)
      rwa [ConstEqPderiv.finsuppEqSingle3, one_mul] at this
    · exact zero_mem _
  have hnil: ∀ l, ν l^p^dep l = 0 := fun l => by
    simp only [ν]
    split_ifs with h0
    · exact ConstEqPderiv.coeffEqZero13 hp h l h0
    · exact zero_pow (Nat.pow_pos (Fact.out:p.Prime).pos).ne'
  have hfac: ∀ l, DepConstDep p (cardEqMap p dep c l 0 (ν l)) := fun l => depA39 hc hp l 0 (hnil l)
  set G:psIdl A dep := ∏ l, cardEqMap p dep c l 0 (ν l) with hG
  have hCoeff56: ∀ v, G.coeff (Finsupp.single v 1) = T.coeff (Finsupp.single v 1) := fun v => by
    have h0:0 < dep v.1.1 := Nat.zero_lt_of_lt v.2
    rw [hG, ConstEqPderiv.coeff63 v _ fun l _ => (hfac l).zero,
      Finset.sum_congr rfl fun l _ => depEqPow5 hc hp l (ν l) v, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_univ _)]
    simp only [ν, dite_eq_left h0]
    exact (ConstEqPderiv.coeff75 hp h v.1.1 h0 v.1.2 v.2).symm
  have hG1Aux:constantCoeff G = 1 := by rw [hG, map_prod, Finset.prod_eq_one fun l _ => (hfac l).zero]
  let H:psIdl A dep := ∏ l, cardEqMap p dep c l 0 (ν l)^(p^dep l-1)
  have hHG:H*G = 1 := by
    rw [hG, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun l _ => ?_
    rw [← pow_succ, Nat.sub_add_cancel (Nat.pow_pos (Fact.out:p.Prime).pos), depEqOne2 hc.zero hp l 0 (hnil l)]
  have hT:T*H*G = T := by rw [mul_assoc, hHG, mul_one]
  have hTsubH:DepConstDep p (T*H) :=
    (ConstEqPderiv.sMonDep p dep A).mul_mem h (prod_mem fun l _ => pow_mem (ConstEqPderiv.sMonDepIff.2 (hfac l)) _)
  have hiso:T*H ∈ ConstEqPderiv.depSR p dep (sm113 p K T) :=
    (ConstEqPderiv.depSR p dep _).mul_mem (ConstEqPderiv.coeffSm K T) (prod_mem fun l _ => pow_mem (depMemSubsemiringDep hp (hmem l)) _)
  have hlinAux: ∀ v, (T*H).coeff (Finsupp.single v 1) = 0 := fun v => by
    have := ConstEqPderiv.coeff67 v (T*H) G
    rw [hT, hG1Aux, hTsubH.zero, mul_one, one_mul, hCoeff56] at this
    exact left_eq_add.1 (this.trans (add_comm _ _))
  obtain ⟨T', hT', e⟩ := hTsubH.qEqEval hp hlinAux
  refine ⟨ν, T', hmem, hnil, hT', fun I => ?_, by rw [e, hT]⟩
  rw [← coeff_expand_smul p (Fact.out:p.Prime).ne_zero, e, ← ConstEqPderiv.canHeightsEq]
  exact hiso _
/-- 选取ν满足各项条件 -/
theorem DepConstDep.appE2 {c:ℕ → ℕ} (hc:WittMod p c) (K:Type) [Field K] [CharP K p] {A:Type} [CommRing A]
    [Algebra K A] {T:psIdl A dep} (h:DepConstDep p T) (M:ℕ) (hM: ∀ I l, p^M ≤ domDeg p I l → T.coeff I = 0) :
    ∃ ν:ι → ℕ → A, (∀ l i, ν l i ∈ sm113 p K T (Pi.single l (p^i))) ∧ (∀ l i, ν l i^p^dep l = 0) ∧
      T = ∏ l, ∏ i ∈ Finset.range M, cardEqMap p dep c l i (ν l i) := by
  have hp:(p:A) = 0 := ConstEqPderiv.valEqZero216 (CharP.cast_eq_zero K p) A
  have hp0:0 < p := (Fact.out:p.Prime).pos
  induction M generalizing T with
  | zero =>
    refine ⟨0, fun _ _ => zero_mem _, fun l _ => zero_pow (Nat.pow_pos hp0).ne', ?_⟩
    simp only [Finset.range_zero, Finset.prod_empty, Finset.prod_const_one]
    ext I
    rw [coeff_one]
    split_ifs with hI
    · exact hI ▸ h.zero
    · obtain ⟨l, hl⟩ := ConstEqPderiv.oneBd100 hp0 (Ne.symm hI)
      exact hM I l (by rwa [pow_zero])
  | succ M ih =>
    obtain ⟨mes22, T', hmem, hnil, hT', hcoeff, e⟩ := h.depEqExpand hc K hp
    have hle: ∀ w, sm113 p K T' w ≤ sm113 p K T (p • w) := fun w => Submodule.span_le.2 <| by
      rintro _ ⟨I, rfl, rfl⟩
      exact hcoeff I
    have hM': ∀ I l, p^M ≤ domDeg p I l → T'.coeff I = 0 := fun I l hl => by
      have:sm113 p K T (p • domDeg p I) ≤ ⊥ := Submodule.span_le.2 <| by
        rintro _ ⟨J, hJA, rfl⟩
        refine hM J l ?_
        rw [hJA, pow_succ', Pi.smul_apply, smul_eq_mul]
        exact Nat.mul_le_mul_left p hl
      exact this (hcoeff I)
    obtain ⟨ν, hν, hHTHM, e'⟩ := ih hT' hM'
    refine ⟨fun l i => Nat.casesOn i (mes22 l) (ν l), fun l i => ?_, fun l i => ?_, ?_⟩
    · cases i with
      | zero => exact hmem l
      | succ i =>
        have := hle _ (hν l i)
        rwa [← Pi.single_smul, smul_eq_mul, ← pow_succ'] at this
    · cases i with
      | zero => exact hnil l
      | succ i => exact hHTHM l i
    · rw [e, e', map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [Finset.prod_range_succ', map_prod, Finset.prod_congr rfl fun i _ => expandEqDep hp l i (ν l i)]
      rfl
variable (p dep) in
/-- 用连乘定义dep23 -/
def dep23 (c:ℕ → ℕ) (K:Type) [CommRing K] (z:ι → ℤ):psIdl K dep :=
  ∏ β:inrE dep, rangeCoeff3 c (dep β.1.1) (wittVec2 p (psIdl K dep) z β.1.1) (X β)
end APF.PPM.WCP
end
end

/- P.M02900 -/
section
noncomputable section
namespace APF.PPM.WCP.RestrictRestrict
open MvPolynomial
variable {p:ℕ} [Fact p.Prime] {ι:Type} [Fintype ι] [DecidableEq ι] {dep:ι → ℕ} {K:Type} [Field K]
  {A:Type} [CommRing A] [Algebra K A] {T:psIdl A dep} {ν:ι → ℕ → A} {c:ℕ → ℕ}
variable (K dep) in
/-- 指定变量的代数求值 -/
def gen (ν:ι → ℕ → A):psIdl K dep →ₐ[K] A := aeval fun β => ν β.1.1 (evalEqZero8 β).1.2
omit [Fintype ι] [DecidableEq ι] in
/-- 核对gen与ν相等 -/
theorem gen19 (β:inrE dep):gen dep K ν (X β) = ν β.1.1 (evalEqZero8 β).1.2 := aeval_X _ _
omit [Fintype ι] in
/-- 1:A属于sm113 -/
theorem smSpanMem4 (h:DepConstDep p T):(1:A) ∈ sm113 p K T 0 :=
  Submodule.subset_span ⟨0, depEqZero, h.zero.symm⟩
omit [Fintype ι] in
/-- 归纳得x^s∈sm113 p K T (s•w) -/
theorem powMem48 (h:DepConstDep p T) {x:A} {w:ι → ℕ} (hx:x ∈ sm113 p K T w) (s:ℕ) :
    x^s ∈ sm113 p K T (s • w) := by
  induction s with
  | zero => simpa using smSpanMem4 h
  | succ s ih => rw [pow_succ, succ_nsmul]; exact h.mulPreimage K ih hx
omit [Fintype ι] in
/-- 对a归纳证gen属于sm113 -/
theorem genMem4 (h:DepConstDep p T) (hν: ∀ l i, ν l i ∈ sm113 p K T (Pi.single l (p^i))) (a:ProjH dep) :
    gen dep K ν (monomial a 1) ∈ sm113 p K T (mapDom p a) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [mapEqZero, monomial_zero', map_one, map_one]
    exact smSpanMem4 h
  | add a b ha hb =>
    rw [mapDom3, ← one_mul (1:K), ← monomial_mul_monomial, map_mul]
    exact h.mulPreimage K ha hb
  | single v s =>
    rw [mapEqSingle, ← X_pow_eq_monomial, map_pow, gen19, mul_comm, ← smul_eq_mul, Pi.single_smul]
    exact powMem48 h (hν _ _) s
variable (p K dep ν) in
/-- 用映射定义hom -/
def hom (w:ι → ℕ):Submodule K A := (restrictSupport K {a:ProjH dep | mapDom p a = w}).map (gen dep K ν).toLinearMap
omit [Fact p.Prime] [Fintype ι] in
/-- 按定义证gen属于hom -/
theorem genDep (a:ProjH dep):gen dep K ν (monomial a 1) ∈ hom p dep K ν (mapDom p a) :=
  ⟨monomial a 1, (monomial_mem_restrictSupport K).2 (Or.inl rfl), rfl⟩
omit [Fact p.Prime] [Fintype ι] in
/-- 改写证1:A属于hom p dep K ν 0 -/
theorem depMem30:(1:A) ∈ hom p dep K ν 0 := by
  have := genDep (p := p) (K := K) (ν := ν) (0:ProjH dep)
  rwa [mapEqZero, monomial_zero', map_one, map_one] at this
omit [Fact p.Prime] [Fintype ι] in
/-- 改写得x*y∈hom p dep K ν (w+w') -/
theorem mulDep13 {w w':ι → ℕ} {x y:A} (hx:x ∈ hom p dep K ν w) (hy:y ∈ hom p dep K ν w') :
    x*y ∈ hom p dep K ν (w+w') := by
  obtain ⟨Q, hQ, rfl⟩ := hx
  obtain ⟨R, hR, rfl⟩ := hy
  refine ⟨Q*R, fun a ha => ?_, map_mul (gen dep K ν) Q R⟩
  obtain ⟨b, hb, b', hb', rfl⟩ := suppEqAdd ha
  rw [Set.mem_ofPred_eq, mapDom3, show mapDom p b = w from hQ hb, show mapDom p b' = w' from hR hb']
omit [Fact p.Prime] [Fintype ι] in
/-- 分类证ν l i^s属于hom -/
theorem powMemDep8 (hν: ∀ l i, dep l ≤ i → ν l i = 0) (l:ι) (i s:ℕ) :
    ν l i^s ∈ hom p dep K ν (Pi.single l (p^i*s)) := by
  by_cases hi:i < dep l
  · have key: ∀ v:inrE dep, ν v.1.1 v.1.2^s ∈ hom p dep K ν (Pi.single v.1.1 (p^v.1.2*s)) := fun v => by
      have := genDep (p := p) (K := K) (ν := ν) (Finsupp.single (evalEqZero8 v) s)
      rwa [mapEqSingle, ← X_pow_eq_monomial, map_pow, gen19, vE10] at this
    exact key ⟨(l, i), hi⟩
  · rcases Nat.eq_zero_or_pos s with rfl | hs
    · simpa using depMem30
    · rw [hν l i (not_lt.1 hi), zero_pow hs.ne']
      exact Submodule.zero_mem _
variable (p K ν) in
/-- 要求P.coeff I属于hom -/
def IsLocalIdeal (P:psIdl A dep):Prop := ∀ I, P.coeff I ∈ hom p dep K ν (domDeg p I)
omit [Fact p.Prime] [Fintype ι] in
/-- 用depMem30推出IsLocalIdeal -/
theorem dep34:IsLocalIdeal p K ν (1:psIdl A dep) := by
  intro I
  rw [coeff_one]
  split_ifs with h
  · rw [← h, depEqZero]
    exact depMem30
  · exact Submodule.zero_mem _
omit [Fact p.Prime] [Fintype ι] in
/-- 改写得IsLocalIdeal p K ν (P*R) -/
theorem IsLocalIdeal.mul {P R:psIdl A dep} (hP:IsLocalIdeal p K ν P) (hR:IsLocalIdeal p K ν R):IsLocalIdeal p K ν (P*R) := by
  intro I
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, add15]
  exact mulDep13 (hP _) (hR _)
omit [Fintype ι] in
/-- 用zero_mem推出IsLocalIdeal -/
theorem dep45 (hp:(p:A) = 0) (hν: ∀ l i, dep l ≤ i → ν l i = 0) (l:ι) (i:ℕ) :
    IsLocalIdeal p K ν (cardEqMap p dep c l i (ν l i)) := by
  intro I
  by_cases hI:(cardEqMap p dep c l i (ν l i)).coeff I = 0
  · rw [hI]
    exact Submodule.zero_mem _
  · obtain ⟨s, z, hs, hz⟩ := single34 c hp l i _ I hI
    rw [hs, hz, ← nsmul_eq_mul]
    exact nsmul_mem (powMemDep8 hν l i s) z
/-- 验证形式指数的IsLocalIdeal -/
theorem prodRange (hp:(p:A) = 0) (hν: ∀ l i, dep l ≤ i → ν l i = 0) (M:ℕ) :
    IsLocalIdeal p K ν (∏ l, ∏ i ∈ Finset.range M, cardEqMap p dep c l i (ν l i)) :=
  Finset.prod_induction _ _ (fun _ _ => IsLocalIdeal.mul) dep34 fun l _ =>
    Finset.prod_induction _ _ (fun _ _ => IsLocalIdeal.mul) dep34 fun i _ => dep45 hp hν l i
/-- 反证得rangeCoeff3 c n ξ 0=1 -/
theorem one81 (hc:c 0 = 1) (n:ℕ) {S:Type} [CommRing S] (ξ:WittVector p S):rangeCoeff3 c n ξ 0 = 1 := by
  have hp:0 < p := (Fact.out:p.Prime).pos
  refine Finset.prod_eq_one fun k _ => ?_
  rw [zero_pow (pow_pos hp k).ne', mul_zero, Finset.sum_eq_single 0]
  · simp [hc]
  · intro i _ hi
    rw [zero_pow hi, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (pow_pos hp n)) h
omit [Fact p.Prime] in
/-- ξ换成η不改变rangeCoeff3 -/
theorem prodRangeEq {n:ℕ} {S:Type} [CommRing S] {ξ η:WittVector p S} (h: ∀ k < n, ξ.coeff k = η.coeff k)
    (x:S):rangeCoeff3 c n ξ x = rangeCoeff3 c n η x :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]
/-- 对i归纳，把系数化为幂 -/
theorem wittFrob3 {S:Type} [CommRing S] [CharP S p] (i:ℕ) (ξ:WittVector p S) (k:ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] ξ).coeff k = ξ.coeff k^p^i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]
omit [Fintype ι] [DecidableEq ι] in
/-- 把ev化为rangeCoeff3 -/
theorem dep59 [CharP A p] (z:ι → ℤ) (l:ι) (i:ℕ) (x:A) :
    ev A dep (wittVec2 p A z) (cardEqMap p dep c l i x) = rangeCoeff3 c (dep l) (wittVec2 p A z l) x := by
  have hx:(ev A dep (wittVec2 p A z):psIdl A dep →+* A) (C x) = x := (ev A dep (wittVec2 p A z)).commutes x
  refine (rangeCoeff c _ (ev A dep (wittVec2 p A z):psIdl A dep →+* A) _ _).trans ?_
  rw [hx]
  refine prodRangeEq (fun k hk => ?_) x
  have hz:(⇑(WittVector.frobenius (p := p) (R := A)))^[i] (wittVec2 p A z l) = wittVec2 p A z l :=
    Function.iterate_fixed (map_intCast _ _) i
  rw [WittVector.map_coeff, Pt.valBd3, wittFrob3, map_pow, ← hz, wittFrob3]
  congr 1
  rw [aevalId, WittVector.coeff_mk, dite_eq_left hk]
  exact depEqCoeff _ _
omit [DecidableEq ι] in
/-- 把连乘化为二重积 -/
theorem depEqRange {R:Type} [CommMonoid R] (g:ι → ℕ → R) (hg: ∀ l i, dep l ≤ i → g l i = 1) {M:ℕ}
    (hM: ∀ l, dep l ≤ M): ∏ β:inrE dep, g β.1.1 (evalEqZero8 β).1.2 = ∏ l, ∏ i ∈ Finset.range M, g l i := by
  classical
  have h1: ∏ β:inrE dep, g β.1.1 (evalEqZero8 β).1.2 = ∏ β:inrE dep, g β.1.1 β.1.2 :=
    Fintype.prod_equiv (Function.Involutive.toPerm evalEqZero8 vE10) _ _ fun _ => rfl
  rw [h1, ← Finset.prod_product', ← Finset.prod_image (s := Finset.univ) (g := fun β:inrE dep => β.1)
    (f := fun v:ι × ℕ => g v.1 v.2) fun _ _ _ _ h => Subtype.ext h]
  refine Finset.prod_subset (fun v hvAux => ?_) fun v _ hvAux => hg _ _ (not_lt.1 fun h => hvAux ?_)
  · obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hvAux
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (β.2.trans_le (hM _))⟩
  · exact Finset.mem_image.2 ⟨⟨v, h⟩, Finset.mem_univ _, rfl⟩
omit [DecidableEq ι] in
/-- 逐项，把gen化为连乘 -/
theorem genEqDep [CharP K p] (hc:c 0 = 1) (hν: ∀ l i, dep l ≤ i → ν l i = 0) {M:ℕ} (hM: ∀ l, dep l ≤ M)
    (z:ι → ℤ):gen dep K ν (dep23 p dep c K z) =
      ev A dep (wittVec2 p A z) (∏ l, ∏ i ∈ Finset.range M, cardEqMap p dep c l i (ν l i)) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  have:CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  simp only [map_prod, dep59]
  rw [← depEqRange (fun l i => rangeCoeff3 c (dep l) (wittVec2 p A z l) (ν l i)) (fun l i hi => by rw [hν l i hi, one81 hc]) hM,
    dep23, map_prod]
  refine Finset.prod_congr rfl fun β _ => (rangeCoeff c _ (gen dep K ν:psIdl K dep →+* A) _ _).trans ?_
  rw [RingHom.coe_coe, gen19, ← Pt.wittVecE4 (gen dep K ν:psIdl K dep →+* A)]
  rfl
omit [DecidableEq ι] in
/-- 改写证常数项为一 -/
theorem constEqOne (hc:c 0 = 1) (z:ι → ℤ):constantCoeff (dep23 p dep c K z) = 1 := by
  rw [dep23, map_prod]
  exact Finset.prod_eq_one fun β _ => by rw [rangeCoeff, constantCoeff_X, one81 hc]
end APF.PPM.WCP.RestrictRestrict
end
end

/- P.M51259 -/
section
noncomputable section
namespace ExpBd
section surjectiveEqCoeff
variable {p:ℕ} [Fact p.Prime] {R:Type*} [CommRing R]
/-- 对i归纳证系数为零 -/
theorem wittEqZero2 (x:WittVector p R) {i j:ℕ} (h:j < i) :
    ((⇑(WittVector.verschiebung (p := p) (R := R)))^[i] x).coeff j = 0 := by
  induction i generalizing j with
  | zero => exact absurd h j.not_lt_zero
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    cases j with
    | zero => exact WittVector.verschiebung_coeff_zero _
    | succ j => rw [WittVector.verschiebung_coeff_succ]; exact ih (by omega)
/-- 选取y实现幂等式 -/
theorem wittVec69 [CharP R p] (x:WittVector p R) (m:ℕ) :
    ∃ y:WittVector p R,
      WittVector.verschiebung x^m = (⇑(WittVector.verschiebung (p := p) (R := R)))^[m] y := by
  induction m with
  | zero => exact ⟨1, by simp⟩
  | succ m ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨WittVector.frobenius y*(⇑(WittVector.frobenius (p := p) (R := R)))^[m] x, ?_⟩
    rw [pow_succ, hy]
    simpa using WittVector.iterate_verschiebung_mul y x m 1
/-- 用外延性证truncate为零 -/
theorem wittEqZero3 [CharP R p] (n:ℕ) (x:WittVector p R) :
    WittVector.truncate n (WittVector.verschiebung x^n) = 0 := by
  obtain ⟨y, hy⟩ := wittVec69 x n
  refine TruncatedWittVector.ext fun i => ?_
  rw [hy, WittVector.coeff_truncate, wittEqZero2 y i.2]
  simp
/-- 比较truncate第2个输入 -/
theorem wittVec37 [CharP R p] (n:ℕ) {a b:ℤ}
    (h:a ≡ b [ZMOD (p:ℤ)^n]) :
    WittVector.truncate n (a:WittVector p R) = WittVector.truncate n (b:WittVector p R) := by
  obtain ⟨d, hd⟩ := h.dvd
  have hp:WittVector.truncate n ((p:WittVector p R)^n) = 0 :=
    TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_p_pow_eq_zero p R i.2.ne]
      simp
  rw [← sub_add_cancel b a, hd]
  push_cast
  rw [map_add, map_mul, hp, zero_mul, zero_add]
end surjectiveEqCoeff
/-- 对k归纳证积为一 -/
theorem rangeEqOne {A:Type*} [CommRing A] {m:A} {n:ℕ} (hm:m^n = 0)
    (k:ℕ) :
    (1+m)^k *
      ∑ i ∈ Finset.range n, (((-1:ℤ)^i*((k+i-1).choose i:ℤ):ℤ):A)*m^i = 1 := by
  obtain _ | n := n
  · have:Subsingleton A := subsingleton_of_zero_eq_one (by simpa using hm.symm)
    exact Subsingleton.elim _ _
  set a:ℕ → ℕ → A := fun k i => (((-1:ℤ)^i*((k+i-1).choose i:ℤ):ℤ):A)
  have hsplit (k:ℕ): ∑ i ∈ Finset.range (n+1), a k i*m^i =
      ∑ i ∈ Finset.range n, a k (i+1)*m^(i+1)+1 := by
    simp [Finset.sum_range_succ', a]
  have hAdd377 (k i:ℕ):a k (i+1) = a (k+1) (i+1)+a (k+1) i := by
    simp only [a]
    rw [show k+1+(i+1)-1 = k+i+1 by omega, show k+1+i-1 = k+i by omega,
      show k+(i+1)-1 = k+i by omega, Nat.choose_succ_succ]
    push_cast
    ring
  have hstepA (k:ℕ):(1+m) * ∑ i ∈ Finset.range (n+1), a (k+1) i*m^i =
      ∑ i ∈ Finset.range (n+1), a k i*m^i := by
    have hshift:m * ∑ i ∈ Finset.range (n+1), a (k+1) i*m^i =
        ∑ i ∈ Finset.range n, a (k+1) i*m^(i+1) := by
      rw [Finset.mul_sum, Finset.sum_range_succ, mul_left_comm, ← pow_succ', hm, mul_zero,
        (add_zero)]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [add_mul, one_mul, hshift, hsplit, hsplit, add_right_comm, ← Finset.sum_add_distrib]
    exact congrArg (· + 1) (Finset.sum_congr rfl fun i _ => by rw [hAdd377 k i, add_mul])
  induction k with
  | zero => rw [pow_zero, one_mul, hsplit]; simp [a]
  | succ k ih => rw [pow_succ, mul_assoc, hstepA, ih]
end ExpBd
end
end
