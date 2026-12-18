import Mathlib

/-! 从可测集合上的取值构造有限测度，并为后续坐标计算建立线性估计。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M46146 -/
section
open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace APF
section IntgIsMes
variable {μ μ':Measure ℝ}
/-- 分情形得max s 0≤Real.exp (2*s) -/
private theorem maxLeExp (s:ℝ):max s 0 ≤ Real.exp (2*s) := by
  refine max_le ?_ (Real.exp_pos _).le
  rcases le_total s 0 with h | h
  · exact h.trans (Real.exp_pos _).le
  · linarith [Real.add_one_le_exp (2*s)]
/-- 线性组合证Real.exp μ可积 -/
theorem intgExp [IsFiniteMeasure μ] (h₁:Integrable (fun t => t) μ)
    (h₂:Integrable (fun t => Real.exp (2*t)) μ')
    (h: ∀ c, ∫ t, max (t-c) 0 ∂μ ≤ ∫ t, max (t-c) 0 ∂μ'):Integrable Real.exp μ := by
  set C := ∫ t, Real.exp (2*t) ∂μ'
  have cut: ∀ c, Integrable (fun t => max (t-c) 0) μ := fun c => (h₁.sub (integrable_const c)).pos_part
  have tail: ∀ c, ∫ t, max (t-c) 0 ∂μ ≤ Real.exp (-(2*c))*C := fun c => by
    refine (h c).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => le_max_right _ _) (h₂.const_mul _) (ae_of_all _ fun t => ?_)
    exact (maxLeExp _).trans_eq ((congrArg _ (by ring)).trans (Real.exp_add _ _))
  have bdd: ∀ {s:Set ℝ} (b:ℝ), MeasurableSet s → s ⊆ Iic b → IntegrableOn Real.exp s μ := fun b hs hb =>
    Measure.integrableOn_of_bounded (M := Real.exp b) (measure_ne_top _ _) (by fun_prop)
      ((ae_restrict_iff' hs).2 (ae_of_all _ fun t ht => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.2 (hb ht)))
  have iteratedPreimage: ∀ j:ℕ, ∫ t in Ico (j+1:ℝ) (j+2), ‖Real.exp t‖ ∂μ ≤
      Real.exp 2*C*Real.exp (-1)^j := fun j => by
    calc _ ≤ ∫ t in Ico (j+1:ℝ) (j+2), Real.exp (j+2)*max (t-j) 0 ∂μ := by
          refine setIntegral_mono_on (bdd _ measurableSet_Ico fun t ht => ht.2.le).norm
            ((cut j).const_mul _).integrableOn measurableSet_Ico fun t ht => ?_
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact (Real.exp_le_exp.2 ht.2.le).trans
            (le_mul_of_one_le_right (Real.exp_pos _).le (le_max_of_le_left (by linarith [ht.1])))
      _ ≤ ∫ t, Real.exp (j+2)*max (t-j) 0 ∂μ :=
          setIntegral_le_integral ((cut j).const_mul _) (ae_of_all _ fun t => by positivity)
      _ ≤ Real.exp (j+2)*(Real.exp (-(2*j))*C) := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (tail j) (Real.exp_pos _).le
      _ = _ := by
          rw [← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add, mul_right_comm, ← Real.exp_add]
          congr 2
          ring
  have high:IntegrableOn Real.exp (⋃ j:ℕ, Ico (j+1:ℝ) (j+2)) μ :=
    integrableOn_iUnion_of_summable_integral_norm (fun j => bdd _ measurableSet_Ico fun t ht => ht.2.le)
      (Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) iteratedPreimage
        ((summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by norm_num))).mul_left _))
  rw [← integrableOn_univ]
  refine ((bdd 1 measurableSet_Iic le_rfl).union high).mono_set fun t _ => ?_
  rcases le_or_gt t 1 with ht | ht
  · exact .inl ht
  · refine .inr (mem_iUnion.2 ⟨⌊t-1⌋₊, ?_, ?_⟩)
    · linarith [Nat.floor_le (sub_nonneg.2 ht.le)]
    · linarith [Nat.lt_floor_add_one (t-1)]
/-- 由max_eq_left推得intgGtPow2 -/
theorem intgGtPow2 [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (h₁:Integrable (fun t => t) μ) (h₂: ∀ s, Integrable (fun t => Real.exp (s*t)) μ')
    (mean: ∫ t, t ∂μ = ∫ t, t ∂μ') (h: ∀ c, ∫ t, max (t-c) 0 ∂μ ≤ ∫ t, max (t-c) 0 ∂μ') (n:ℕ) :
    Integrable (fun t => |t| ^ n) μ := by
  have h₁':Integrable (fun t => t) μ' := by
    simpa using integrable_pow_of_integrable_exp_mul (X := fun t => t) one_ne_zero (h₂ 1) (h₂ (-1)) 1
  have flip: ∀ (ν:Measure ℝ) [IsProbabilityMeasure ν], Integrable (fun t => t) ν → ∀ c,
      ∫ t, max (t-c) 0 ∂ν.map Neg.neg = ∫ t, max (t - -c) 0 ∂ν-(∫ t, t ∂ν+c) := fun ν _ hν c => by
    have e: ∀ t:ℝ, max (-t-c) 0 = max (t - -c) 0-(t+c) := fun t => by
      rcases le_total (t+c) 0 with h | h
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp only [e]
    have i₁:Integrable (fun t => max (t - -c) 0) ν := (hν.sub (integrable_const _)).pos_part
    have i₂:Integrable (fun t => t+c) ν := hν.add (integrable_const c)
    rw [integral_sub i₁ i₂, integral_add hν (integrable_const c)]
    simp
  have up := intgExp h₁ (h₂ 2) h
  have down:Integrable Real.exp (μ.map Neg.neg) := by
    refine intgExp (μ' := μ'.map Neg.neg) ?_ ?_ fun c => ?_
    · exact (integrable_map_measure (by fun_prop) (by fun_prop)).2 h₁.neg
    · exact (integrable_map_measure (by fun_prop) (by fun_prop)).2 (by simpa [Function.comp_def] using h₂ (-2))
    · rw [flip μ h₁, flip μ' h₁', mean]
      exact sub_le_sub_right (h _) _
  rw [integrable_map_measure (by fun_prop) (by fun_prop)] at down
  exact integrable_pow_abs_of_integrable_exp_mul (X := fun t => t) one_ne_zero (by simpa using up)
    (by simpa [Function.comp_def] using down) n
end IntgIsMes
section MesIsFin
variable {Ω:Type*} [MeasurableSpace Ω] {ν:Measure Ω} {f g:Ω → ℝ}
/-- 要求可测且各阶矩可积 -/
structure MesIsFin (ν:Measure Ω) (f:Ω → ℝ):Prop where
  measGt:Measurable f
  int: ∀ n:ℕ, Integrable (fun ω => |f ω| ^ n) ν
namespace MesIsFin
/-- 化简证f ν可积 -/
theorem intgA (h:MesIsFin ν f):Integrable f ν :=
  (integrable_norm_iff h.measGt.aestronglyMeasurable).1 (by simpa using h.int 1)
/-- 构造MesIsFin所需见证 -/
theorem const [IsFiniteMeasure ν] (c:ℝ):MesIsFin ν fun _ => c := ⟨measurable_const, fun _ => integrable_const _⟩
/-- 改写证MesIsFin对和的封闭性 -/
theorem add (hf:MesIsFin ν f) (hg:MesIsFin ν g):MesIsFin ν fun ω => f ω+g ω := by
  have measGt := hf.measGt.add hg.measGt
  refine ⟨measGt, fun n => (((hf.int n).add (hg.int n)).const_mul (2^(n-1))).mono'
    (measGt.abs.pow_const n).aestronglyMeasurable (ae_of_all _ fun ω => ?_)⟩
  rw [Real.norm_of_nonneg (by positivity)]
  exact (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) n).trans (add_pow_le (abs_nonneg _) (abs_nonneg _) n)
/-- MesIsFin对积的封闭性 -/
theorem mul (hf:MesIsFin ν f) (hg:MesIsFin ν g):MesIsFin ν fun ω => f ω*g ω := by
  have measGt := hf.measGt.mul hg.measGt
  refine ⟨measGt, fun n => ((hf.int (n*2)).add (hg.int (n*2))).mono'
    (measGt.abs.pow_const n).aestronglyMeasurable (ae_of_all _ fun ω => ?_)⟩
  rw [Real.norm_of_nonneg (by positivity), abs_mul, mul_pow, Pi.add_apply, pow_mul, pow_mul]
  nlinarith [sq_nonneg (|f ω| ^ n - |g ω| ^ n), pow_nonneg (abs_nonneg (f ω)) n, pow_nonneg (abs_nonneg (g ω)) n]
variable [IsFiniteMeasure ν]
/-- 化简证MesIsFin对差的封闭性 -/
theorem midFldGt (hf:MesIsFin ν f) (hg:MesIsFin ν g):MesIsFin ν fun ω => f ω-g ω := by
  simpa [sub_eq_add_neg] using hf.add ((const (-1)).mul hg)
/-- 归纳证MesIsFin对幂的封闭性 -/
theorem pow (hf:MesIsFin ν f) (n:ℕ):MesIsFin ν fun ω => f ω^n := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf
/-- 归纳证求和保持MesIsFin -/
theorem mprA {J:Type*} (s:Finset J) {X:J → Ω → ℝ} (h: ∀ j ∈ s, MesIsFin ν (X j)) :
    MesIsFin ν fun ω => ∑ j ∈ s, X j ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun j hj => h j (by simp [hj]))
end MesIsFin
/-- 用(v+x)^(2*m)控制和 -/
private theorem powBd750 (m:ℕ) (v x:ℝ):v^(2*m)+2*m*(x*v^(2*m-1)) ≤ (v+x)^(2*m) := by
  have conv:ConvexOn ℝ univ fun t:ℝ => t^(2*m) := (even_two_mul m).convexOn_pow
  have evalEqPoly := hasDerivAt_pow (2*m) v
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have := conv.slope_le_of_hasDerivAt (mem_univ (v+x)) (mem_univ v) (by linarith) evalEqPoly
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    push_cast at this
    linarith
  · simp
  · have := conv.le_slope_of_hasDerivAt (mem_univ v) (mem_univ (v+x)) (by linarith) evalEqPoly
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    push_cast at this
    linarith
/-- 用和控制乘x的积 -/
private theorem powBd921 (m:ℕ) (v x:ℝ) {δ:ℝ} (hδ:0 < δ) :
    x*(v+x)^(2*m+1) ≤ x*v^(2*m+1) +
      (2*m+1)*((1+δ)^(2*m)*(x^2*v^(2*m))+(1+δ⁻¹)^(2*m)*x^(2*m+2)) := by
  have even: ∀ t:ℝ, |t| ^ (2*m) = t^(2*m) := fun t => (even_two_mul m).pow_abs t
  have facBd:max |v+x| |v| ^ (2*m) ≤ (1+δ)^(2*m)*v^(2*m)+(1+δ⁻¹)^(2*m)*x^(2*m) := by
    have triA:max |v+x| |v| ≤ |v| + |x| := max_le (abs_add_le _ _) (le_add_of_nonneg_right (abs_nonneg x))
    rw [← even v, ← even x, ← mul_pow, ← mul_pow]
    rcases le_total |x| (δ * |v|) with h | h
    · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
    · have: |v| ≤ δ⁻¹ * |x| := by rwa [le_inv_mul_iff₀ hδ]
      exact le_add_of_nonneg_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have diff := abs_pow_sub_pow_le (v+x) v (2*m+1)
  rw [add_sub_cancel_left, Nat.add_sub_cancel] at diff
  calc x*(v+x)^(2*m+1) = x*v^(2*m+1)+x*((v+x)^(2*m+1)-v^(2*m+1)) := by ring
    _ ≤ x*v^(2*m+1) + |x| * (|x| * (2*m+1:ℕ)*max |v+x| |v| ^ (2*m)) := by
        exact add_le_add_right ((le_abs_self _).trans ((abs_mul _ _).trans_le
          (mul_le_mul_of_nonneg_left diff (abs_nonneg x)))) _
    _ = x*v^(2*m+1)+(2*m+1)*(x^2*max |v+x| |v| ^ (2*m)) := by
        rw [← sq_abs x]; push_cast; ring
    _ ≤ x*v^(2*m+1)+(2*m+1) *
        (x^2*((1+δ)^(2*m)*v^(2*m)+(1+δ⁻¹)^(2*m)*x^(2*m))) := by gcongr
    _ = _ := by ring
/-- 用积分控制幂的积分 -/
theorem intBd17 [IsFiniteMeasure ν] {X V:Ω → ℝ} (hX:MesIsFin ν X) (hV:MesIsFin ν V) {c δ:ℝ}
    (hc:0 ≤ c) (hδ:0 < δ) (m:ℕ) (comapSm5: ∀ n, ∫ ω, X ω*V ω^n ∂ν = 0)
    (var: ∫ ω, X ω^2*V ω^(2*m) ∂ν = c * ∫ ω, V ω^(2*m) ∂ν) :
    ∫ ω, X ω*(V ω+X ω)^(2*m+1) ∂ν ≤ (2*m+1)*((1+δ)^(2*m)*(c * ∫ ω, (V ω+X ω)^(2*m) ∂ν) +
      (1+δ⁻¹)^(2*m) * ∫ ω, X ω^(2*m+2) ∂ν) := by
  have i₁ := fun n => (hX.mul (hV.pow n)).intgA
  have i₂ := (((hX.pow 2).mul (hV.pow (2*m))).intgA).const_mul ((1+δ)^(2*m))
  have i₃ := (hX.pow (2*m+2)).intgA.const_mul ((1+δ⁻¹)^(2*m))
  have aLeCircleAverage: ∫ ω, V ω^(2*m) ∂ν ≤ ∫ ω, (V ω+X ω)^(2*m) ∂ν := by
    have := integral_mono ((hV.pow (2*m)).intgA.add ((i₁ (2*m-1)).const_mul (2*m)))
      ((hV.add hX).pow (2*m)).intgA fun ω => powBd750 m (V ω) (X ω)
    simp only [Pi.add_apply] at this
    rwa [integral_add (hV.pow (2*m)).intgA ((i₁ _).const_mul _), integral_const_mul, comapSm5, mul_zero,
      (add_zero)] at this
  have i₄:Integrable (fun ω => (2*m+1)*((1+δ)^(2*m)*(X ω^2*V ω^(2*m)) +
      (1+δ⁻¹)^(2*m)*X ω^(2*m+2))) ν := (i₂.add i₃).const_mul _
  have main := integral_mono (hX.mul ((hV.add hX).pow (2*m+1))).intgA
    ((i₁ (2*m+1)).add i₄) fun ω => powBd921 m (V ω) (X ω) hδ
  simp only [Pi.add_apply] at main
  rw [integral_add (i₁ _) i₄, comapSm5, zero_add, integral_const_mul, integral_add i₂ i₃,
    integral_const_mul, integral_const_mul, var] at main
  exact main.trans (by gcongr)
/-- 逐项比较两侧和式 -/
theorem sumBd39 [IsFiniteMeasure ν] {J:Type*} [Fintype J] {X:J → Ω → ℝ} (hX: ∀ j, MesIsFin ν (X j))
    {c:J → ℝ} (hc: ∀ j, 0 ≤ c j) {δ:ℝ} (hδ:0 < δ) (m:ℕ)
    (comapSm5: ∀ j n, ∫ ω, X j ω*(∑ i, X i ω-X j ω)^n ∂ν = 0)
    (var: ∀ j, ∫ ω, X j ω^2*(∑ i, X i ω-X j ω)^(2*m) ∂ν =
      c j * ∫ ω, (∑ i, X i ω-X j ω)^(2*m) ∂ν) :
    ∫ ω, (∑ i, X i ω)^(2*m+2) ∂ν ≤ (2*m+1)*((1+δ)^(2*m) *
      ((∑ j, c j) * ∫ ω, (∑ i, X i ω)^(2*m) ∂ν)+(1+δ⁻¹)^(2*m) * ∑ j, ∫ ω, X j ω^(2*m+2) ∂ν) := by
  have hU:MesIsFin ν fun ω => ∑ i, X i ω := .mprA _ fun j _ => hX j
  have split: ∫ ω, (∑ i, X i ω)^(2*m+2) ∂ν = ∑ j, ∫ ω, X j ω*(∑ i, X i ω)^(2*m+1) ∂ν := by
    rw [← integral_finsetSum _ fun j _ => ((hX j).mul (hU.pow _)).intgA]
    simp only [← Finset.sum_mul, ← pow_succ']
  rw [split]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  simpa only [sub_add_cancel] using intBd17 (hX j) (hU.midFldGt (hX j)) (hc j) hδ m (comapSm5 j) (var j)
end MesIsFin
/-- 选取ν满足IsFiniteMeasure -/
theorem real4 {α:Type*} [MeasurableSpace α] (m:Measure α) [IsFiniteMeasure m] (q:Set α → ℝ)
    (h0: ∀ I, MeasurableSet I → 0 ≤ q I) (le: ∀ I, MeasurableSet I → q I ≤ m.real I)
    (add: ∀ I I', MeasurableSet I → MeasurableSet I' → Disjoint I I' → q (I ∪ I') = q I+q I') :
    ∃ ν:Measure α, IsFiniteMeasure ν ∧ ∀ I, MeasurableSet I → ν.real I = q I := by
  have empty:q ∅ = 0 := by simpa using add ∅ ∅ .empty .empty (by simp)
  have sum: ∀ f:ℕ → Set α, (∀ i, MeasurableSet (f i)) → Pairwise (Function.onFun Disjoint f) →
      HasSum (fun i => q (f i)) (q (⋃ i, f i)) := fun f hf hd => by
    have tail: ∀ n, MeasurableSet (⋃ i, f (i+n)) := fun n => .iUnion fun _ => hf _
    have split: ∀ n, q (⋃ i, f i) = ∑ i ∈ Finset.range n, q (f i)+q (⋃ i, f (i+n)) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [ih, Finset.sum_range_succ, add_assoc, ← add _ _ (hf n) (tail (n+1))
          (disjoint_iUnion_right.2 fun i => hd (by omega)), ← union_iUnion_nat_succ fun i => f (i+n)]
        simp only [zero_add, add_assoc, add_comm 1 n]
    have small:Tendsto (fun n => m.real (⋃ i, f (i+n))) atTop (𝓝 0) := by
      have e: ∀ n, m (⋃ i, f (i+n)) = ∑' i, m (f (i+n)) := fun n =>
        measure_iUnion (fun i j hij => hd (by omega)) fun _ => hf _
      have := ENNReal.tendsto_sum_nat_add (fun i => m (f i)) (by rw [← measure_iUnion hd hf]; exact measure_ne_top _ _)
      simpa only [Measure.real, e, Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
    rw [hasSum_iff_tendsto_nat_of_nonneg fun i => h0 _ (hf i)]
    have := (squeeze_zero (fun n => h0 _ (tail n)) (fun n => le _ (tail n)) small).const_sub (q (⋃ i, f i))
    simpa only [sub_zero, fun n => (eq_sub_of_add_eq (split n).symm).symm] using this
  let ν := Measure.ofMeasurable (fun I _ => ENNReal.ofReal (q I)) (by simp [empty]) fun f hf hd => by
    rw [← (sum f hf hd).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => h0 _ (hf i)) (sum f hf hd).summable]
  have apply: ∀ I, MeasurableSet I → ν I = ENNReal.ofReal (q I) := fun I hI => Measure.ofMeasurable_apply I hI
  exact ⟨ν, ⟨by rw [apply _ .univ]; exact ENNReal.ofReal_lt_top⟩,
    fun I hI => by rw [Measure.real, apply I hI, ENNReal.toReal_ofReal (h0 I hI)]⟩
end APF
end
end

/- P.M59466 -/
section
open scoped BigOperators
namespace APF.ResGeo.SymmSymm
variable {R σ:Type} [CommRing R] [Fintype σ] [DecidableEq σ] {s:Finset σ} {P:Matrix σ σ R → Prop}
/-- 要求素幂滤过中传递l条件 -/
def CharZero4 (s:Finset σ) (l l':σ) (c:R):Prop := l ≠ l' ∧ (l ∈ s → l' ∉ s → ¬IsUnit c)
/-- 要求MatAlg含缩放及和 -/
structure MatAlg (s:Finset σ) (P:Matrix σ σ R → Prop):Prop where
  scale: ∀ g (l:σ) (β:Rˣ), P g → P (g.updateRow l ((β:R) • g l))
  add: ∀ g (l l':σ) (c:R), CharZero4 s l l' c → P g → P (g.updateRow l (g l+c • g l'))
omit [Fintype σ] [DecidableEq σ] in
/-- 推出CharZero4 s l l' (-c) -/
theorem CharZero4.exAlgClos {l l':σ} {c:R} (h:CharZero4 s l l' c):CharZero4 s l l' (-c) :=
  ⟨h.1, fun hl hl' hc => h.2 hl hl' ((IsUnit.neg_iff c).1 hc)⟩
/-- 用mul推出MatAlg -/
theorem isUnitMat9:MatAlg s (IsUnit:Matrix σ σ R → Prop) where
  scale g l β h := by
    rw [Matrix.isUnit_iff_isUnit_det] at h ⊢
    rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
    exact β.isUnit.mul h
  add g l l' c hc h := by
    rw [Matrix.isUnit_iff_isUnit_det] at h ⊢
    rwa [Matrix.det_updateRow_add_smul_self g hc.1]
omit [Fintype σ] in
/-- 改写得P g -/
theorem MatAlg.scaleMat (hP:MatAlg s P) (g:Matrix σ σ R) (l:σ) (β:Rˣ)
    (h:P (g.updateRow l ((β:R) • g l))):P g := by
  have := hP.scale _ l β⁻¹ h
  rwa [Matrix.updateRow_self, smul_smul, Units.inv_mul, one_smul, Matrix.updateRow_idem,
    Matrix.updateRow_eq_self] at this
omit [Fintype σ] in
/-- 改写得P g -/
theorem MatAlg.matSelf (hP:MatAlg s P) (g:Matrix σ σ R) {l l':σ} {c:R} (hc:CharZero4 s l l' c)
    (h:P (g.updateRow l (g l+c • g l'))):P g := by
  have := hP.add _ l l' _ hc.exAlgClos h
  rwa [Matrix.updateRow_self, Matrix.updateRow_ne hc.1.symm, neg_smul, add_neg_cancel_right, Matrix.updateRow_idem,
    Matrix.updateRow_eq_self] at this
omit [Fintype σ] in
/-- 对u归纳证P对和的封闭性 -/
theorem MatAlg.matGtAdd3 (hP:MatAlg s P) (g:Matrix σ σ R) (j:σ) (c:σ → R) (u:Finset σ)
    (hu: ∀ l ∈ u, CharZero4 s l j (c l)) (h:P g) :
    P (Matrix.of fun l => if l ∈ u then g l+c l • g j else g l) := by
  induction u using Finset.induction_on with
  | empty => exact h
  | insert i u hi ih =>
    have hj:j ∉ u := fun hj => (hu j (Finset.mem_insert_of_mem hj)).1 rfl
    have := hP.add _ i j _ (hu i (Finset.mem_insert_self _ _)) (ih fun l hl => hu l (Finset.mem_insert_of_mem hl))
    convert this using 1
    ext l k
    obtain rfl | hl := eq_or_ne l i
    · simp [hi, hj]
    · simp [hl]
/-- 要求MetDep含unit及block -/
structure MetDep (s t:Finset σ) (g:Matrix σ σ R):Prop where
  unit:IsUnit g
  block: ∀ l ∈ s, ∀ l' ∉ s, ¬IsUnit (g l l')
  done: ∀ j ∈ t, ∀ l, g l j = if l = j then 1 else 0
variable [IsLocalRing R] {t:Finset σ} {g:Matrix σ σ R}
/-- 素幂滤过中有¬IsUnit (a+b) -/
theorem notIsUnit {a b:R} (ha: ¬IsUnit a) (hb: ¬IsUnit b): ¬IsUnit (a+b) :=
  fun h => (IsLocalRing.isUnit_or_isUnit_of_isUnit_add h).elim ha hb
/-- 反证得∃l∉t,IsUnit (g l j) -/
theorem MetDep.wEqSpan (h:MetDep s t g) {j:σ} (hj:j ∉ t): ∃ l ∉ t, IsUnit (g l j) := by
  obtain ⟨u, rfl⟩ := h.unit
  have inv: ∀ a b, ∑ l, (u⁻¹).1 a l*u.1 l b = if a = b then 1 else 0 := fun a b => by
    rw [← Matrix.mul_apply, Units.inv_mul, Matrix.one_apply]
  have zero: ∀ l ∈ t, (u⁻¹).1 j l = 0 := fun l hl => by
    simpa [h.done l hl, ne_of_mem_of_not_mem hl hj |>.symm] using inv j l
  by_contra! none
  have mem: ∑ l, (u⁻¹).1 j l*u.1 l j ∈ IsLocalRing.maximalIdeal R := by
    refine Ideal.sum_mem _ fun l _ => ?_
    by_cases hl:l ∈ t
    · simp [zero l hl]
    · exact Ideal.mul_mem_left _ _ (none l hl)
  rw [inv, ite_eq_left rfl] at mem
  exact mem isUnit_one
omit [IsLocalRing R] in
/-- 化简传递MetDep条件 -/
theorem MetDep.evalIff (h:MetDep s t g) {l:σ} (hl:l ∉ t) (β:Rˣ):MetDep s t (g.updateRow l ((β:R) • g l)) where
  unit := (isUnitMat9 (s := s)).scale g l β h.unit
  block i hi k hk := by
    obtain rfl | ne := eq_or_ne i l
    · simpa using h.block i hi k hk
    · simpa [ne] using h.block i hi k hk
  done j hj i := by
    obtain rfl | ne := eq_or_ne i l
    · simp [h.done j hj, (ne_of_mem_of_not_mem hj hl).symm]
    · simp [ne, h.done j hj]
/-- 分类得¬IsUnit (g l k+c*g l' k) -/
theorem MetDep.notIsUnit2 (h:MetDep s t g) {l l':σ} {c:R} (hc:CharZero4 s l l' c) (hl:l ∈ s) {k:σ}
    (hk:k ∉ s): ¬IsUnit (g l k+c*g l' k) := by
  refine notIsUnit (h.block l hl k hk) fun hu => ?_
  by_cases hl':l' ∈ s
  · exact h.block l' hl' k hk (isUnit_of_mul_isUnit_right hu)
  · exact hc.2 hl hl' (isUnit_of_mul_isUnit_left hu)
/-- 化简传递MetDep条件 -/
theorem MetDep.add (h:MetDep s t g) {l l':σ} {c:R} (hc:CharZero4 s l l' c) (hl':l' ∉ t) :
    MetDep s t (g.updateRow l (g l+c • g l')) where
  unit := (isUnitMat9 (s := s)).add g l l' c hc h.unit
  block i hi k hk := by
    obtain rfl | ne := eq_or_ne i l
    · simpa using h.notIsUnit2 hc hi hk
    · simpa [ne] using h.block i hi k hk
  done j hj i := by
    obtain rfl | ne := eq_or_ne i l
    · simp [h.done j hj, (ne_of_mem_of_not_mem hj hl').symm]
    · simp [ne, h.done j hj]
/-- 用外延性得P g -/
theorem MetDep.clear (hP:MatAlg s P) (h:MetDep s t g) {j:σ} (hj:j ∉ t) (one:g j j = 1)
    (next: ∀ g', MetDep s (insert j t) g' → P g'):P g := by
  have al: ∀ l ∈ Finset.univ.erase j, CharZero4 s l j (g l j) := fun l hl =>
    ⟨Finset.ne_of_mem_erase hl, fun a b => h.block l a j b⟩
  let g':Matrix σ σ R := Matrix.of fun l => if l ∈ Finset.univ.erase j then g l+(-g l j) • g j else g l
  have st:MetDep s (insert j t) g' := by
    refine ⟨isUnitMat9.matGtAdd3 g j _ _ (fun l hl => (al l hl).exAlgClos) h.unit, fun l hl k hk => ?_, fun k hk l => ?_⟩
    · obtain rfl | ne := eq_or_ne l j
      · simpa [g'] using h.block l hl k hk
      · simpa [g', ne] using h.notIsUnit2 (al l (by simpa using ne)).exAlgClos hl hk
    · obtain rfl | hk' := Finset.mem_insert.1 hk
      · obtain rfl | ne := eq_or_ne l k
        · simp [g', one]
        · simp [g', ne, one]
      · obtain rfl | ne := eq_or_ne l j
        · simp [g', h.done k hk']
        · simp [g', ne, h.done k hk', (ne_of_mem_of_not_mem hk' hj).symm]
  convert hP.matGtAdd3 g' j (fun l => g l j) _ al (next g' st) using 1
  ext l k
  obtain rfl | ne := eq_or_ne l j
  · simp [g']
  · simp [g', ne]
/-- 反证得P g -/
theorem MetDep.polyE2 (hP:MatAlg s P) (h:MetDep s t g) {j:σ} (hj:j ∉ t) (first:j ∈ s → ∀ l ∉ t, l ∈ s)
    (next: ∀ g', MetDep s (insert j t) g' → P g'):P g := by
  have unit: ∀ g:Matrix σ σ R, MetDep s t g → IsUnit (g j j) → P g := fun g h ⟨β, hβ⟩ =>
    hP.scaleMat g j β⁻¹ ((h.evalIff hj β⁻¹).clear hP hj (by simp [← hβ]) next)
  by_cases hu:IsUnit (g j j)
  · exact unit g h hu
  obtain ⟨l, hl, pivot⟩ := h.wEqSpan hj
  have al:CharZero4 s j l (1:R) := ⟨fun e => hu (e ▸ pivot), fun a b => (b (first a l hl)).elim⟩
  refine hP.matSelf g al (unit _ (h.add al hl) ?_)
  by_contra no
  refine notIsUnit no (fun hn => hu ((IsUnit.neg_iff _).1 hn)) ?_
  simpa using pivot
/-- 对k归纳得P g -/
theorem MatAlg.induction (hP:MatAlg s P) (h1:P 1) (hg:IsUnit g) (hs: ∀ l ∈ s, ∀ l' ∉ s, ¬IsUnit (g l l')) :
    P g := by
  suffices all: ∀ (k:ℕ) (t:Finset σ) (g:Matrix σ σ R), tᶜ.card = k → MetDep s t g → P g from
    all _ ∅ g rfl ⟨hg, hs, by simp⟩
  intro k
  induction k with
  | zero =>
    intro t g ht h
    obtain rfl:t = Finset.univ := by simpa using ht
    convert h1
    ext l j
    rw [h.done j (Finset.mem_univ j), Matrix.one_apply]
  | succ k ih =>
    intro t g ht h
    obtain ⟨j, hj, first⟩: ∃ j ∉ t, j ∈ s → ∀ l ∉ t, l ∈ s := by
      by_cases all: ∀ l ∉ t, l ∈ s
      · obtain ⟨j, hj⟩ := Finset.card_pos.1 (ht ▸ k.succ_pos:0 < tᶜ.card)
        exact ⟨j, Finset.mem_compl.1 hj, fun _ => all⟩
      · push Not at all
        obtain ⟨j, hj, hj'⟩ := all
        exact ⟨j, hj, fun a => (hj' a).elim⟩
    refine h.polyE2 hP hj first fun g' => ih _ g' ?_
    rw [Finset.compl_insert, Finset.card_erase_of_mem (Finset.mem_compl.2 hj), ht, Nat.add_sub_cancel]
end APF.ResGeo.SymmSymm
end

/- P.M17866 -/
section
open Filter Finsupp
open scoped BigOperators
noncomputable section
namespace APF.ResGeo.SymmSymm
section Reduction
variable {R K:Type} [CommRing R] [CommRing K] (φ:R →+* K)
/-- 由a.mapRange构造grpOver -/
def grpOver (a:ℕ →₀ R):ℕ →₀ K := a.mapRange φ φ.map_zero
/-- 构造自同态end16 -/
def end16 (f:Module.End R (ℕ →₀ R)):Module.End K (ℕ →₀ K) :=
  linearCombination K fun l => grpOver φ (f (single l 1))
/-- 逐点证grpOver保持加法 -/
theorem grpOver27 (a b:ℕ →₀ R):grpOver φ (a+b) = grpOver φ a+grpOver φ b := by ext; simp [grpOver]
/-- 证明grpOver与数乘相容 -/
theorem grpEqStar (c:R) (a:ℕ →₀ R):grpOver φ (c • a) = φ c • grpOver φ a := by ext; simp [grpOver]
/-- 把grpOver化为single -/
theorem grpEqSingle (l:ℕ) (c:R):grpOver φ (single l c) = single l (φ c) := mapRange_single
/-- 把end16化为grpOver -/
theorem singleEqOver (f:Module.End R (ℕ →₀ R)) (l:ℕ):end16 φ f (single l 1) = grpOver φ (f (single l 1)) := by
  simp [end16]
/-- 对a归纳，把end16化为grpOver -/
theorem grpOver15 (f:Module.End R (ℕ →₀ R)) (a:ℕ →₀ R):end16 φ f (grpOver φ a) = grpOver φ (f a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [grpOver]
  | add a b ha hb => rw [grpOver27, map_add, ha, hb, map_add, grpOver27]
  | single l c =>
    rw [grpEqSingle, ← smul_single_one, map_smul, singleEqOver, ← smul_single_one l c, map_smul, grpEqStar]
/-- 用外延性得end16 φ 1=1 -/
theorem one99:end16 φ 1 = 1 := by
  ext l:2
  simp [singleEqOver, grpEqSingle]
/-- 逐点证end16保持乘法 -/
theorem mul487 (f f':Module.End R (ℕ →₀ R)):end16 φ (f*f') = end16 φ f*end16 φ f' := by
  ext l:2
  simp [singleEqOver, grpOver15]
/-- 把end16值化为恒等映射 -/
theorem linMap29 {f f':Module.End R (ℕ →₀ R)} (h:f ∘ₗ f' = LinearMap.id) :
    end16 φ f ∘ₗ end16 φ f' = LinearMap.id :=
  (mul487 φ f f').symm.trans ((congrArg (end16 φ) h).trans (one99 φ))
/-- 用互逆线性映射给出同构 -/
def linMap (g:(ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)):(ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K) :=
  LinearEquiv.ofLinearMap (end16 φ g.toLinearMap) (end16 φ g.symm.toLinearMap)
    (linMap29 φ g.comp_symm) (linMap29 φ g.symm_comp)
/-- 按定义，把linMap化为end16 -/
theorem toLinMap4 (g:(ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) (a:ℕ →₀ K):linMap φ g a = end16 φ g.toLinearMap a := rfl
/-- SecIsSec含sec及hSecEqC -/
structure SecIsSec where
  sec:K → R
  hSecEqZero:sec 0 = 0
  mvPowerSeriesMembership:sec 1 = 1
  hSecEqC: ∀ c, φ (sec c) = c
  π:R
  nil:IsNilpotent π
  dvd: ∀ x, φ x = 0 → π ∣ x
variable {φ} (T:SecIsSec φ)
/-- 由a.mapRange构造lift -/
def SecIsSec.lift (a:ℕ →₀ K):ℕ →₀ R := a.mapRange T.sec T.hSecEqZero
/-- 化简得grpOver φ (T.lift a)=a -/
theorem SecIsSec.grpEqA (a:ℕ →₀ K):grpOver φ (T.lift a) = a := by ext; simp [grpOver, SecIsSec.lift, T.hSecEqC]
/-- 推出T.lift (single l 1)=single l 1 -/
theorem SecIsSec.liftEqSingle (l:ℕ):T.lift (single l 1) = single l 1 := by simp [SecIsSec.lift, T.mvPowerSeriesMembership]
/-- 推出(T.lift a).support⊆a.support -/
theorem SecIsSec.liftSupp (a:ℕ →₀ K):(T.lift a).support ⊆ a.support := support_mapRange
/-- 反证得∃b,a=T.π•b -/
theorem SecIsSec.exAlgRange {a:ℕ →₀ R} (h:grpOver φ a = 0): ∃ b, a = T.π • b := by
  have dvd: ∀ l, ∃ c, a l = T.π*c := fun l => T.dvd _ (by simpa [grpOver] using DFunLike.congr_fun h l)
  choose c hc using dvd
  classical
  refine ⟨onFinset a.support (fun l => if l ∈ a.support then c l else 0) fun l hl => by_contra fun h =>
    hl (ite_eq_right h), Finsupp.ext fun l => ?_⟩
  rw [Finsupp.smul_apply, onFinset_apply]
  split_ifs with hl
  · exact hc l
  · rw [smul_zero, notMem_support_iff.1 hl]
include T in
/-- 对k归纳证f为单位 -/
theorem SecIsSec.isUnit43 {f:Module.End R (ℕ →₀ R)} (h:end16 φ f = 1):IsUnit f := by
  have step: ∀ a, ∃ b, (f-1) a = T.π • b := fun a => T.exAlgRange <| by
    have := grpOver15 φ f a
    rw [h] at this
    ext l
    simpa [grpOver, sub_eq_zero] using (DFunLike.congr_fun this l).symm
  have pow: ∀ k a, ∃ b, ((f-1)^k) a = T.π^k • b := fun k a => by
    induction k with
    | zero => exact ⟨a, by simp⟩
    | succ k ih =>
      obtain ⟨b, hb⟩ := ih
      obtain ⟨c, hc⟩ := step b
      exact ⟨c, by rw [pow_succ', mul_apply_eq_comp, hb, map_smul, hc, smul_smul, pow_succ]⟩
  obtain ⟨k, hk⟩ := T.nil
  have nil:IsNilpotent (f-1) := ⟨k, LinearMap.ext fun a => by
    obtain ⟨b, hb⟩ := pow k a
    rw [hb, hk, zero_smul, LinearMap.zero_apply]⟩
  have hunit : IsUnit (f-1+1) := IsNilpotent.isUnit_add_one (R := Module.End R (ℕ →₀ R)) (r := f-1) nil
  exact (congrArg (fun u : Module.End R (ℕ →₀ R) => IsUnit u) (sub_add_cancel f 1)).mp hunit
include T in
/-- 化简证使linMap φ g与h相等 -/
theorem SecIsSec.algEqEval (h:(ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K)) (v:ℕ → ℕ →₀ R) (hvAux: ∀ l, grpOver φ (v l) = h (single l 1)) :
    ∃ g:(ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R), linMap φ g = h ∧ ∀ l, g (single l 1) = v l := by
  let f:Module.End R (ℕ →₀ R) := linearCombination R v
  let f':Module.End R (ℕ →₀ R) := linearCombination R fun l => T.lift (h.symm (single l 1))
  have hf:end16 φ f = h.toLinearMap := by
    ext l:2
    simp [singleEqOver, f, hvAux]
  have hf':end16 φ f' = h.symm.toLinearMap := by
    ext l:2
    simp [singleEqOver, f', T.grpEqA]
  have right:IsUnit (f*f') := T.isUnit43 (by rw [mul487, hf, hf']; ext; simp)
  have left:IsUnit (f'*f) := T.isUnit43 (by rw [mul487, hf, hf']; ext; simp)
  rw [Module.End.isUnit_iff] at right left
  have bij:Function.Bijective f := ⟨.of_comp (f := f') left.1, .of_comp (g := f') right.2⟩
  refine ⟨LinearEquiv.ofBijective f bij, LinearEquiv.toLinearMap_injective hf, fun l => by simp [f]⟩
end Reduction
/-- 选取g满足各项条件 -/
theorem atTop3 {K σ:Type} [Field K] [Finite σ] (a:σ → ℕ →₀ K) (h:LinearIndependent K a)
    (i:σ ↪ ℕ): ∃ g:(ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K), (∀ᶠ n in atTop, g (single n 1) = single n 1) ∧
      ∀ l, g (single (i l) 1) = a l := by
  obtain ⟨s, hs⟩: ∃ s:Finset ℕ, ∀ l, (a l).support ⊆ s ∧ i l ∈ s := by
    cases nonempty_fintype σ
    refine ⟨Finset.univ.biUnion fun l => insert (i l) (a l).support, fun l => ⟨fun k hk => ?_, ?_⟩⟩
    · exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, Finset.mem_insert_of_mem hk⟩
    · exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, Finset.mem_insert_self _ _⟩
  let V : Submodule K (ℕ →₀ K) := supported K K (s:Set ℕ)
  let C := supported K K (s:Set ℕ)ᶜ
  have compl:IsCompl V C := ⟨disjoint_supported_supported disjoint_compl_right, by
    rw [codisjoint_iff, ← supported_union, Set.union_compl_self, supported_univ]⟩
  let v:σ → V := fun l => ⟨single (i l) 1, single_mem_supported K 1 (hs l).2⟩
  let w:σ → V := fun l => ⟨a l, (hs l).1⟩
  have hvAux:LinearIndependent K v :=
    .of_comp V.subtype ((linearIndependent_single_one K ℕ).comp i i.injective)
  have hw:LinearIndependent K w := .of_comp V.subtype h
  let _ := FiniteDimensional.span_of_finite K (Set.finite_range v)
  obtain ⟨g₀, hg₀⟩ := Submodule.exists_linearEquiv_restrict_eq (K := K) (V := ↥V)
    (W := Submodule.span K (Set.range v)) (W' := Submodule.span K (Set.range w))
    ((Module.Basis.span hvAux).equiv (Module.Basis.span hw) (Equiv.refl σ))
  have move: ∀ l, g₀ (v l) = w l := fun l => by
    have := hg₀ (Module.Basis.span hvAux l)
    rw [Module.Basis.equiv_apply, Module.Basis.span_apply, Module.Basis.span_apply] at this
    exact this.symm
  let E := V.prodEquivOfIsCompl C compl
  refine ⟨E.symm ≪≫ₗ g₀.prodCongr (.refl K C) ≪≫ₗ E, ?_, fun l => ?_⟩
  · filter_upwards [s.eventually_cofinite_notMem.filter_mono Nat.cofinite_eq_atTop.ge] with n hn
    have := Submodule.prodEquivOfIsCompl_symm_apply_right V C compl ⟨single n 1, single_mem_supported K 1 hn⟩
    simp only [LinearEquiv.trans_apply, E]
    rw [this]
    simp
  · have := Submodule.prodEquivOfIsCompl_symm_apply_left V C compl (v l)
    simp only [LinearEquiv.trans_apply, E]
    rw [this]
    simp [move, w]
end APF.ResGeo.SymmSymm
end
end

/- P.M32900 -/
section
open scoped BigOperators
noncomputable section
namespace APF.ResGeo.AbsLeEqCard
/-- 由单调性证明cardCardPos -/
theorem cardCardPos {α:Type} {S T:Finset α} (hT:T ⊆ S) (hNeA:T.Nonempty) {f:α → ℝ}
    (h0: ∀ a, 0 ≤ f a) (h1: ∀ a, f a ≤ 1) :
    |(𝔼 a ∈ S, f a)-𝔼 a ∈ T, f a| ≤ (S.card-T.card)/S.card := by
  classical
  have ht:(0:ℝ) < T.card := by exact_mod_cast hNeA.card_pos
  have htsAux:(T.card:ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card hT
  have hs:(0:ℝ) < S.card := ht.trans_le htsAux
  have bound: ∀ U:Finset α, 0 ≤ ∑ a ∈ U, f a ∧ ∑ a ∈ U, f a ≤ U.card := fun U =>
    ⟨Finset.sum_nonneg fun a _ => h0 a, by simpa using Finset.sum_le_card_nsmul U f 1 fun a _ => h1 a⟩
  obtain ⟨x0, x1⟩ := bound T
  obtain ⟨y0A, y1A⟩ := bound (S \ T)
  rw [Finset.cast_card_sdiff hT] at y1A
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, ← Finset.sum_sdiff hT,
    div_sub_div _ _ hs.ne' ht.ne', abs_div, abs_of_pos (mul_pos hs ht), div_le_div_iff₀ (mul_pos hs ht) hs]
  have key: |(∑ a ∈ S \ T, f a + ∑ a ∈ T, f a)*T.card-S.card * ∑ a ∈ T, f a| ≤ (S.card-T.card)*T.card :=
    abs_le.2 ⟨by nlinarith, by nlinarith⟩
  calc _ ≤ (S.card-T.card)*T.card*(S.card:ℝ) := by gcongr
    _ = _ := by ring
/-- 由a和x构造zMod_35 -/
def zMod_35 (q:ℕ) [NeZero q]:Fin q ≃ ZMod q where
  toFun a := ((a:ℕ):ZMod q)
  invFun x := ⟨x.val, ZMod.val_lt x⟩
  left_inv a := Fin.ext (ZMod.val_cast_of_lt a.2)
  right_inv x := ZMod.natCast_zmod_val x
/-- 整数运算核对𝔼的等式 -/
theorem zEqIco (q:ℕ) [NeZero q] (c:ℤ) (f:ℤ → ℝ) :
    (𝔼 x:ZMod q, f (x.val+c)) = 𝔼 a ∈ Finset.Ico c (c+q), f a := by
  refine Finset.expect_nbij (fun x => x.val+c) (fun x _ => ?_) (fun _ _ => rfl) (fun x _ y _ h => ?_) fun a ha => ?_
  · have := ZMod.val_lt x
    rw [Finset.mem_Ico]
    omega
  · exact ZMod.val_injective q (Nat.cast_injective (add_right_cancel h))
  · obtain ⟨h, h'⟩:c ≤ a ∧ a < c+q := by simpa using ha
    refine ⟨((a-c:ℤ):ZMod q), by simp, ?_⟩
    simp only [ZMod.val_intCast]
    rw [Int.emod_eq_of_lt (by omega) (by omega), sub_add_cancel]
/-- 用外延性核对𝔼的等式 -/
theorem zEqIco2 (m k:ℕ) [NeZero m] [NeZero k] (c:ℤ) (f:ℤ → ℝ) :
    (𝔼 x:ZMod m × ZMod k, f (x.1.val+m*x.2.val+c)) = 𝔼 a ∈ Finset.Ico c (c+m*k), f a := by
  have hm:(0:ℤ) < m := by exact_mod_cast NeZero.pos m
  refine Finset.expect_nbij (fun x => x.1.val+m*x.2.val+c) (fun x _ => ?_) (fun _ _ => rfl)
    (fun x _ y _ h => ?_) fun a ha => ?_
  · have h₁:(x.1.val:ℤ) < m := by exact_mod_cast ZMod.val_lt x.1
    have h₂:(x.2.val:ℤ)+1 ≤ k := by exact_mod_cast ZMod.val_lt x.2
    rw [Finset.mem_Ico]
    exact ⟨le_add_of_nonneg_left (by positivity), by nlinarith⟩
  · have e:x.1.val+m*x.2.val = y.1.val+m*y.2.val := by exact_mod_cast add_right_cancel h
    have e₁:x.1 = y.1 := by simpa using congrArg (Nat.cast:ℕ → ZMod m) e
    rw [e₁, add_right_inj, Nat.mul_right_inj (NeZero.ne m)] at e
    exact Prod.ext e₁ (ZMod.val_injective k e)
  · obtain ⟨h, h'⟩:c ≤ a ∧ a < c+m*k := by simpa using ha
    refine ⟨(((a-c:ℤ):ZMod m), (((a-c)/m:ℤ):ZMod k)), by simp, ?_⟩
    simp only [ZMod.val_intCast]
    rw [Int.emod_eq_of_lt (a := (a-c)/m) (Int.ediv_nonneg (by omega) hm.le)
      (Int.ediv_lt_of_lt_mul hm (by linarith)), Int.emod_add_mul_ediv, sub_add_cancel]
/-- 线性组合证Finset.Ico属于商 -/
theorem icoIcc {A B Q M:ℕ} (hQ:1 ≤ Q) (h₁:Q*B ≤ M) (h₂:M ≤ Q*B+Q) {f:ℤ → ℝ}
    (h0: ∀ a, 0 ≤ f a) (h1: ∀ a, f a ≤ 1) :
    |(𝔼 a ∈ Finset.Ico (-(A+Q*B):ℤ) (-(A+Q*B)+Q*(2*B+1:ℕ)), f a) -
      𝔼 a ∈ Finset.Icc (-M:ℤ) M, f a| ≤ (2*A+3*Q+1)/(M+1) := by
  obtain ⟨N, hN⟩: ∃ N:ℕ, N = Q*B := ⟨_, rfl⟩
  have e:(-(A+Q*B)+Q*(2*B+1:ℕ):ℤ) = N+Q-A := by rw [hN]; push_cast; ring
  rw [e, ← Nat.cast_mul, ← hN]
  rw [← hN] at h₁ h₂
  have hT := cardCardPos (S := Finset.Ico (-(A+M):ℤ) (M+Q+1)) (T := Finset.Ico (-(A+N)) (N+Q-A))
    (Finset.Ico_subset_Ico (by omega) (by omega)) (Finset.nonempty_Ico.2 (by omega)) h0 h1
  have hS := cardCardPos (S := Finset.Ico (-(A+M):ℤ) (M+Q+1)) (T := Finset.Icc (-M) M)
    (fun a ha => by rw [Finset.mem_Icc] at ha; rw [Finset.mem_Ico]; omega) (Finset.nonempty_Icc.2 (by omega)) h0 h1
  have cUA:(Finset.Ico (-(A+M):ℤ) (M+Q+1)).card = 2*M+A+Q+1 := by rw [Int.card_Ico]; omega
  have gam_2:(Finset.Ico (-(A+N):ℤ) (N+Q-A)).card = 2*N+Q := by rw [Int.card_Ico]; omega
  have cS:(Finset.Icc (-M:ℤ) M).card = 2*M+1 := by rw [Int.card_Icc]; omega
  rw [cUA, gam_2, abs_sub_comm] at hT
  rw [cUA, cS] at hS
  refine ((abs_sub_le _ _ _).trans (add_le_add hT hS)).trans ?_
  have h₂':(M:ℝ) ≤ N+Q := by exact_mod_cast h₂
  rw [← add_div]
  push_cast
  exact div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith [(by positivity:(0:ℝ) ≤ M+A+Q)])
open Classical in
/-- 反证时用绝对值控制基数 -/
theorem univFilter_3 (q:ℕ) [NeZero q] (v:ℤ) :
    ((Finset.univ.filter fun x:ZMod q => (((x+v).val:ℕ):ℤ) ≠ x.val+v).card:ℝ) ≤ |(v:ℝ)| := by
  have h:(Finset.univ.filter fun x:ZMod q => (((x+v).val:ℕ):ℤ) ≠ x.val+v).card ≤
      (Finset.Ico (0:ℤ) (-v) ∪ Finset.Ico (q-v) q).card := by
    refine Finset.card_le_card_of_injOn (fun x => (x.val:ℤ)) (fun x hx => ?_) fun x _ y _ h => ?_
    · have hNeA:(((x+v).val:ℕ):ℤ) ≠ x.val+v := by simpa using hx
      have hx := ZMod.val_lt x
      by_contra hn
      have hinAux:0 ≤ (x.val:ℤ)+v ∧ (x.val:ℤ)+v < q := by
        simp only [Finset.coe_union, Finset.coe_Ico, Set.mem_union, Set.mem_Ico] at hn
        omega
      refine hNeA ?_
      rw [← Int.emod_eq_of_lt hinAux.1 hinAux.2, ← ZMod.val_intCast]
      simp
    · exact ZMod.val_injective q (Nat.cast_injective (R := ℤ) h)
  have h' := h.trans (Finset.card_union_le _ _)
  rw [Int.card_Ico, Int.card_Ico] at h'
  have e:(-v-0).toNat+(q-(q-v)).toNat = v.natAbs := by omega
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast e ▸ h'
/-- 由单调性合并和与商的条件 -/
theorem addBd70 {x D:ℝ} (hD:2 ≤ D) (hx:D^2 ≤ x) {A B Q M k:ℕ} (hA:A = ⌊x*D⌋₊) (hQ:Q = ⌊x⌋₊)
    (hB:B = ⌊x^2/Q⌋₊) (hM:M = ⌊x^2⌋₊) (hk:(2*A+1)/Q = k) :
    (1 ≤ A ∧ 1 ≤ B ∧ Q*B ≤ M ∧ M ≤ Q*B+Q) ∧ D/2 ≤ k ∧ (Q:ℝ)/(2*A+1:ℕ) ≤ 1/D ∧
      (k:ℝ)/(2*B+1:ℕ) ≤ 6/D ∧ (2*A+3*Q+1:ℝ)/(M+1) ≤ 6/D ∧
      (B:ℝ)/(2*A+1:ℕ) ≤ 2/D := by
  have hD0:0 < D := by linarith
  have hPowLeX_3:4 ≤ x := by nlinarith
  have hx0:0 < x := by linarith
  have hxD:x ≤ x*D := by nlinarith
  have A₁:(A:ℝ) ≤ x*D := hA ▸ Nat.floor_le (by positivity)
  have A₂:x*D < A+1 := hA ▸ Nat.lt_floor_add_one _
  have Q₁:(Q:ℝ) ≤ x := hQ ▸ Nat.floor_le hx0.le
  have Q₂:x < Q+1 := hQ ▸ Nat.lt_floor_add_one _
  have hAevalGtElim:(0:ℝ) < Q := by linarith
  have B₁:(B:ℝ)*Q ≤ x^2 := (le_div_iff₀ hAevalGtElim).1 (hB ▸ Nat.floor_le (by positivity))
  have B₂:x^2 < (B+1)*Q := (div_lt_iff₀ hAevalGtElim).1 (hB ▸ Nat.lt_floor_add_one _)
  have B₃:x < B+1 := by nlinarith
  have B₄:(B:ℝ) ≤ 2*x := by nlinarith
  have M₁:(M:ℝ) ≤ x^2 := hM ▸ Nat.floor_le (by positivity)
  have M₂:x^2 < M+1 := hM ▸ Nat.lt_floor_add_one _
  have k₁:(Q:ℝ)*k ≤ 2*A+1 := by exact_mod_cast hk ▸ Nat.mul_div_le (2*A+1) Q
  have k₂:(2*A+1:ℝ) < Q*(k+1) := by
    exact_mod_cast hk ▸ Nat.lt_mul_div_succ (2*A+1) (show 0 < Q by exact_mod_cast hAevalGtElim)
  have k₃:(k:ℝ) ≤ 6*D := by nlinarith
  have k₄:D < k+1 := by nlinarith
  push_cast
  refine ⟨⟨?_, ?_, ?_, ?_⟩, by linarith, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show (1:ℝ) ≤ A by linarith)
  · exact_mod_cast (show (1:ℝ) ≤ B by linarith)
  · exact hM ▸ Nat.le_floor (by push_cast; linarith)
  · exact_mod_cast (show (M:ℝ) ≤ Q*B+Q by linarith)
  all_goals rw [div_le_div_iff₀ (by positivity) hD0]
  · linarith [mul_le_mul_of_nonneg_right Q₁ hD0.le]
  · linarith [mul_le_mul_of_nonneg_right k₃ hD0.le]
  · calc (2*A+3*Q+1:ℝ)*D ≤ 6*(x*D)*D := by gcongr; linarith
      _ = 6*(x*D^2) := by ring
      _ ≤ 6*(x*x) := by gcongr
      _ ≤ 6*(M+1) := by linarith
  · linarith [mul_le_mul_of_nonneg_right B₄ hD0.le]
/-- 推出Real.binEntropy q≤2*√q -/
theorem binLeMul {q:ℝ} (h₀:0 ≤ q) (h₁:q ≤ 1):Real.binEntropy q ≤ 2 * √q := by
  have first:q*Real.log q⁻¹ ≤ 2 * √q-2*q := by
    rcases h₀.eq_or_lt with rfl | h
    · simp
    have hs:0 < √q := Real.sqrt_pos.2 h
    have hl := Real.log_le_sub_one_of_pos (inv_pos.2 hs)
    rw [← Real.sqrt_inv, Real.log_sqrt (inv_pos.2 h).le, Real.sqrt_inv] at hl
    have e:q*(√q)⁻¹ = √q := by rw [← div_eq_mul_inv, Real.div_sqrt]
    nlinarith
  have second:(1-q)*Real.log (1-q)⁻¹ ≤ q := by
    rcases h₁.eq_or_lt with rfl | h
    · simp
    have hs:0 < 1-q := sub_pos.2 h
    have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.2 hs)) hs.le
    rw [mul_sub, mul_inv_cancel₀ hs.ne'] at hl
    linarith
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  rw [Real.log_inv] at first second
  linarith
end APF.ResGeo.AbsLeEqCard
end
end

/- P.M26168 -/
section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace APF
/-- 可测且绝对值有统一上界。 -/
structure BoundedMeas (F:ℝ → ℝ):Prop where
  measGt:Measurable F
  bdd: ∃ B, ∀ x, |F x| ≤ B
/-- 函数及其导数有界可测，且导数满足李普希茨条件。 -/
structure SmoothBound (f f':ℝ → ℝ) (L:ℝ):Prop where
  evalEqPoly: ∀ x, HasDerivAt f (f' x) x
  bdd:BoundedMeas f
  cosA:BoundedMeas f'
  evalBd: ∀ x y, |f' x-f' y| ≤ L * |x-y|
section Test
variable {f f' F:ℝ → ℝ} {L:ℝ}
/-- 构造MsCos所需见证 -/
theorem BoundedMeas.evalIff (h:BoundedMeas F) (a u:ℝ):BoundedMeas fun x => a*F (u*x) := by
  obtain ⟨measGt, B, hB⟩ := h
  exact ⟨by fun_prop, |a| * B, fun x => (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hB _) (abs_nonneg a))⟩
/-- 证明X ω*F (V ω)可积 -/
theorem BoundedMeas.intgGtReal {Ω:Type*} [MeasurableSpace Ω] {ν:Measure Ω} (h:BoundedMeas F) {X V:Ω → ℝ}
    (hX:Integrable X ν) (hV:Measurable V):Integrable (fun ω => X ω*F (V ω)) ν := by
  obtain ⟨measGt, B, hB⟩ := h
  exact hX.mul_bdd (c := B) (measGt.comp hV).aestronglyMeasurable (ae_of_all _ fun ω => hB _)
/-- 证明F (V ω)可积 -/
theorem BoundedMeas.intgA {Ω:Type*} [MeasurableSpace Ω] {ν:Measure Ω} [IsFiniteMeasure ν] (h:BoundedMeas F)
    {V:Ω → ℝ} (hV:Measurable V):Integrable (fun ω => F (V ω)) ν := by
  simpa using h.intgGtReal (integrable_const 1) hV
/-- 化简得0≤L -/
theorem SmoothBound.valNonneg3 (h:SmoothBound f f' L):0 ≤ L := by
  simpa using (abs_nonneg _).trans (h.evalBd 1 0)
/-- 化简证环化简传递HasCos条件 -/
theorem SmoothBound.evalIff (h:SmoothBound f f' L) (u:ℝ) :
    SmoothBound (fun x => f (u*x)) (fun x => u*f' (u*x)) (u^2*L) where
  evalEqPoly x := mul_comm (f' (u*x)) u ▸ (h.evalEqPoly (u*x)).comp x (hasDerivAt_const_mul u)
  bdd := by simpa using h.bdd.evalIff 1 u
  cosA := h.cosA.evalIff u u
  evalBd x y := by
    rw [← mul_sub, abs_mul, ← sq_abs u]
    refine (mul_le_mul_of_nonneg_left (h.evalBd _ _) (abs_nonneg u)).trans_eq ?_
    rw [← mul_sub, abs_mul]
    ring
/-- 化简得HasCos Real.sin Real.cos 1 -/
theorem sinCos:SmoothBound Real.sin Real.cos 1 :=
  ⟨Real.hasDerivAt_sin, ⟨by fun_prop, 1, Real.abs_sin_le_one⟩, ⟨by fun_prop, 1, Real.abs_cos_le_one⟩,
    fun x y => by simpa using Real.abs_cos_sub_cos_le x y⟩
/-- 验证余弦满足HasCos -/
theorem cosGtSin:SmoothBound Real.cos (fun x => -Real.sin x) 1 :=
  ⟨Real.hasDerivAt_cos, ⟨by fun_prop, 1, Real.abs_cos_le_one⟩,
    ⟨by fun_prop, 1, fun x => by simpa using Real.abs_sin_le_one x⟩,
    fun x y => by simpa [neg_add_eq_sub, abs_sub_comm y x] using Real.abs_sin_sub_sin_le y x⟩
/-- 化简得|f (v+x)-f v-x*f' v|≤L*x^2 -/
theorem SmoothBound.eval10 (h:SmoothBound f f' L) (v x:ℝ): |f (v+x)-f v-x*f' v| ≤ L*x^2 := by
  have evalEqPoly: ∀ y ∈ uIcc v (v+x), HasDerivWithinAt (fun y => f y-y*f' v) (f' y-f' v) (uIcc v (v+x)) y :=
    fun y _ => ((h.evalEqPoly y).sub (hasDerivAt_mul_const (f' v))).hasDerivWithinAt
  have small: ∀ y ∈ uIcc v (v+x), ‖f' y-f' v‖ ≤ L * |x| := fun y hy =>
    (h.evalBd y v).trans (mul_le_mul_of_nonneg_left (by simpa using abs_sub_left_of_mem_uIcc hy) h.valNonneg3)
  have := (convex_uIcc v (v+x)).norm_image_sub_le_of_norm_hasDerivWithin_le evalEqPoly small left_mem_uIcc right_mem_uIcc
  rw [add_sub_cancel_left, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] at this
  convert this using 2
  ring
end Test
section Sum
variable {Ω:Type*} [MeasurableSpace Ω] {ν:Measure Ω} [IsFiniteMeasure ν] {f f':ℝ → ℝ} {L:ℝ}
/-- 以积分估计积分差的绝对值 -/
theorem SmoothBound.depBd2 (h:SmoothBound f f' L) {X V:Ω → ℝ} (hX:MesIsFin ν X) (hV:Measurable V) {c:ℝ} (hc:0 ≤ c)
    (comapSm5: ∫ ω, X ω*f (V ω) ∂ν = 0) (var: ∫ ω, X ω^2*f' (V ω) ∂ν = c * ∫ ω, f' (V ω) ∂ν) :
    |∫ ω, X ω*f (V ω+X ω) ∂ν-c * ∫ ω, f' (V ω+X ω) ∂ν| ≤ L*(∫ ω, |X ω| ^ 3 ∂ν+c * ∫ ω, |X ω| ∂ν) := by
  have hU:Measurable fun ω => V ω+X ω := hV.add hX.measGt
  have i₁ := h.bdd.intgGtReal hX.intgA hU
  have i₂ := h.bdd.intgGtReal hX.intgA hV
  have i₃ := h.cosA.intgGtReal (hX.pow 2).intgA hV
  have i₄ := (h.cosA.intgA (ν := ν) hU).const_mul c
  have i₅ := (h.cosA.intgA (ν := ν) hV).const_mul c
  have i₆ := hX.intgA.abs.const_mul c
  have split: ∫ ω, X ω*f (V ω+X ω) ∂ν-c * ∫ ω, f' (V ω+X ω) ∂ν =
      ∫ ω, (X ω*f (V ω+X ω)-X ω*f (V ω)-X ω^2*f' (V ω))+(c*f' (V ω)-c*f' (V ω+X ω)) ∂ν := by
    rw [integral_add (((i₁.sub' i₂)).sub' i₃) (i₅.sub' i₄), integral_sub (i₁.sub' i₂) i₃,
      integral_sub i₁ i₂, integral_sub i₅ i₄, comapSm5, var, integral_const_mul, integral_const_mul]
    ring
  rw [split, ← integral_const_mul, ← integral_add (hX.int 3) i₆, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (((hX.int 3).add i₆).const_mul L) (ae_of_all _ fun ω => ?_)
  have taylor := mul_le_mul_of_nonneg_left (h.eval10 (V ω) (X ω)) (abs_nonneg (X ω))
  have evalBd := mul_le_mul_of_nonneg_left (h.evalBd (V ω) (V ω+X ω)) hc
  rw [sub_add_cancel_left, abs_neg, ← abs_of_nonneg hc, ← abs_mul, abs_of_nonneg hc, mul_sub] at evalBd
  rw [← abs_mul, ← sq_abs (X ω)] at taylor
  refine (norm_add_le _ _).trans ((add_le_add (le_of_eq_of_le ?_ taylor) evalBd).trans_eq (by ring))
  rw [Real.norm_eq_abs]
  congr 1
  ring
/-- 由sum_mul推得infLeHt -/
theorem SmoothBound.infLeHt (h:SmoothBound f f' L) {J:Type*} [Fintype J] {X:J → Ω → ℝ} (hX: ∀ j, MesIsFin ν (X j))
    {c:J → ℝ} (hc: ∀ j, 0 ≤ c j) (comapSm5: ∀ j, ∫ ω, X j ω*f (∑ i, X i ω-X j ω) ∂ν = 0)
    (var: ∀ j, ∫ ω, X j ω^2*f' (∑ i, X i ω-X j ω) ∂ν = c j * ∫ ω, f' (∑ i, X i ω-X j ω) ∂ν) :
    |∫ ω, (∑ i, X i ω)*f (∑ i, X i ω) ∂ν-(∑ j, c j) * ∫ ω, f' (∑ i, X i ω) ∂ν| ≤
      L * ∑ j, (∫ ω, |X j ω| ^ 3 ∂ν+c j * ∫ ω, |X j ω| ∂ν) := by
  have hU:MesIsFin ν fun ω => ∑ i, X i ω := .mprA _ fun j _ => hX j
  have split: ∫ ω, (∑ i, X i ω)*f (∑ i, X i ω) ∂ν = ∑ j, ∫ ω, X j ω*f (∑ i, X i ω) ∂ν := by
    rw [← integral_finsetSum _ fun j _ => h.bdd.intgGtReal (hX j).intgA hU.measGt]
    simp only [Finset.sum_mul]
  rw [split, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  simpa only [sub_add_cancel] using h.depBd2 (hX j) (hU.midFldGt (hX j)).measGt (hc j) (comapSm5 j) (var j)
end Sum
section Char
open Complex
variable {μ:Measure ℝ} [IsProbabilityMeasure μ] {c:ℝ≥0}
omit [IsProbabilityMeasure μ] in
/-- 用外延性，把积分化为和 -/
private theorem expEqCos {g:ℝ → ℝ} (hg:Integrable g μ) (s:ℝ): ∫ x, g x*exp (s*x*I) ∂μ =
    (∫ x, g x*Real.cos (s*x) ∂μ:ℝ)+(∫ x, g x*Real.sin (s*x) ∂μ:ℝ)*I := by
  have i₁:Integrable (fun x => ((g x*Real.cos (s*x):ℝ):ℂ)) μ :=
    ((cosGtSin.evalIff s).bdd.intgGtReal hg measurable_id').ofReal
  have i₂:Integrable (fun x => ((g x*Real.sin (s*x):ℝ):ℂ)) μ :=
    ((sinCos.evalIff s).bdd.intgGtReal hg measurable_id').ofReal
  rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const, ← integral_add i₁ (i₂.mul_const I)]
  congr 1
  ext x
  rw [exp_mul_I]
  simp
  ring
/-- 线性组合证charFun的导数公式 -/
private theorem hasDerivFun (int:Integrable id μ)
    (hInt3: ∀ f f' L, SmoothBound f f' L → ∫ x, x*f x ∂μ = c * ∫ x, f' x ∂μ) (s:ℝ) :
    HasDerivAt (charFun μ) (-(c*s)*charFun μ s) s := by
  have lp:MemLp id (1:ℕ) μ := by simpa using memLp_one_iff_integrable.2 int
  have evalEqPoly := ((contDiff_charFun lp).differentiable (by simp) s).hasDerivAt
  have val := iteratedDeriv_charFun (t := s) lp
  have char := expEqCos (μ := μ) (integrable_const 1) s
  have schemeSetting := expEqCos int s
  have cos := hInt3 _ _ _ (cosGtSin.evalIff s)
  have sin := hInt3 _ _ _ (sinCos.evalIff s)
  simp only [iteratedDeriv_one, pow_one] at val
  simp only [ofReal_one, one_mul, ← charFun_apply_real] at char
  simp only [id] at schemeSetting
  rw [integral_const_mul, integral_neg] at cos
  rw [integral_const_mul] at sin
  rw [val, schemeSetting, cos, sin] at evalEqPoly
  convert evalEqPoly using 1
  rw [char]
  push_cast
  linear_combination -(c*s*(∫ x, Real.cos (s*x) ∂μ:ℝ))*I_mul_I
/-- 逐点得μ=gaussianReal 0 c -/
theorem gsReal6 (int:Integrable id μ)
    (hInt3: ∀ f f' L, SmoothBound f f' L → ∫ x, x*f x ∂μ = c * ∫ x, f' x ∂μ):μ = gaussianReal 0 c := by
  have factor: ∀ s:ℝ, HasDerivAt (fun s:ℝ => exp (c*s^2/2)) (exp (c*s^2/2)*(c*s)) s := fun s => by
    have := ((((hasDerivAt_pow 2 (s:ℂ)).const_mul (c:ℂ)).div_const 2).cexp).comp_ofReal
    convert this using 1
    simp
    ring
  have flat: ∀ s:ℝ, HasDerivAt (fun s:ℝ => charFun μ s*exp (c*s^2/2)) 0 s := fun s => by
    convert (hasDerivFun int hInt3 s).mul (factor s) using 1
    ring
  refine Measure.ext_of_charFun (funext fun s => ?_)
  have const := is_const_of_deriv_eq_zero (fun s => (flat s).differentiableAt) (fun s => (flat s).deriv) s 0
  simp only [charFun_zero, probReal_univ, ofReal_one, ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_div, exp_zero, mul_one] at const
  rw [charFun_gaussianReal, eq_inv_of_mul_eq_one_left const, ← exp_neg]
  simp
end Char
end APF
end
end

/- P.M14174 -/
section
namespace APF.PPM.ExtBaer
variable {q:ℕ} [NeZero q]
/-- 由同余性得a∣y -/
theorem aDvdY {a y:ZMod q} (h: ∀ r, r*a = 0 → r*y = 0):a ∣ y := by
  obtain ⟨r, hr⟩ := Nat.gcd_dvd_right a.val q
  obtain ⟨s, hs⟩ := Nat.gcd_dvd_left a.val q
  have tendstoGtAtTop:r ≠ 0 := fun zero => NeZero.ne q (by rw [hr, zero, mul_zero])
  have aevalMemSubmodule:(r:ZMod q)*a = 0 := by
    rw [← ZMod.natCast_zmod_val a, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact ⟨s, by rw [hs, ← mul_assoc, mul_comm r, ← hr]⟩
  have ry:a.val.gcd q*r ∣ y.val*r := by
    rw [← hr, ← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm, h _ aevalMemSubmodule]
  have gcd:a ∣ (a.val.gcd q:ZMod q) := by
    have norm2 := congrArg (Int.cast:ℤ → ZMod q) (Nat.gcd_eq_gcd_ab a.val q)
    exact ⟨(a.val.gcdA q:ℤ), by simpa using norm2⟩
  simpa using gcd.trans (Nat.cast_dvd_cast (Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_ne_zero tendstoGtAtTop) ry))
/-- 推出Module.Baer (ZMod q) (ZMod q) -/
theorem baerMod:Module.Baer (ZMod q) (ZMod q) := fun I g => by
  have := IsPrincipalIdealRing.of_surjective (Int.castRingHom (ZMod q)) (ZMod.ringHom_surjective _)
  obtain ⟨a, rfl⟩ := (IsPrincipalIdealRing.principal I).principal
  have mem:a ∈ Submodule.span (ZMod q) {a} := Submodule.mem_span_singleton_self a
  obtain ⟨c, hc⟩:a ∣ g ⟨a, mem⟩ := aDvdY fun r hr => by
    rw [← smul_eq_mul, ← map_smul, ← map_zero g]
    exact congrArg g (Subtype.ext hr)
  refine ⟨LinearMap.toSpanSingleton _ _ c, fun x hx => ?_⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [LinearMap.toSpanSingleton_apply, smul_assoc, smul_eq_mul a, ← hc, ← map_smul]
  rfl
/-- 按定义证使ψ a与φ a相等 -/
theorem isHomIffCl {M:Type} [AddCommGroup M] [Module (ZMod q) M] {N N':Submodule (ZMod q) M}
    (φ:M →ₗ[ZMod q] ZMod q) (h: ∀ a ∈ N ⊓ N', φ a = 0) :
    ∃ ψ:M →ₗ[ZMod q] ZMod q, (∀ a ∈ N, ψ a = φ a) ∧ ∀ a ∈ N', ψ a = 0 := by
  let f:M →ₗ.[ZMod q] ZMod q := ⟨N, φ.domRestrict N⟩
  let f':M →ₗ.[ZMod q] ZMod q := ⟨N', 0⟩
  have agree: ∀ (x:f.domain) (y:f'.domain), (x:M) = y → f x = f' y := fun x y e => h x ⟨x.2, e ▸ y.2⟩
  obtain ⟨ψ, hψ⟩ := baerMod.extension_property (f.sup f' agree).domain.subtype Subtype.val_injective
    (f.sup f' agree).toFun
  have ext: ∀ a:(f.sup f' agree).domain, ψ a = f.sup f' agree a := LinearMap.congr_fun hψ
  refine ⟨ψ, fun a ha => ?_, fun a ha => ?_⟩
  · exact (ext ⟨a, (f.left_le_sup f' agree).1 ha⟩).trans ((f.left_le_sup f' agree).2 (x := ⟨a, ha⟩) rfl).symm
  · exact (ext ⟨a, (f.right_le_sup f' agree).1 ha⟩).trans ((f.right_le_sup f' agree).2 (x := ⟨a, ha⟩) rfl).symm
end APF.PPM.ExtBaer
end

/- P.M23878 -/
section
open Finset
namespace APF.ResGeo.UFRep
/-- 用筛选集定义iocFilter -/
def iocFilter (n:ℕ):Finset ℕ := (Ioc n (2*n)).filter Nat.Prime
/-- 给出中心二项系数上界 -/
theorem rangeLeSqrt {n:ℕ} (hn:0 < n) :
    ∏ p ∈ range (2*n/3+1), p^n.centralBinom.factorization p
      ≤ (2*n)^Nat.sqrt (2*n)*4^(2*n/3) := by
  have hMulEqMulPos_17:1 ≤ 2*n := mul_pos (zero_lt_two' ℕ) hn
  let S := {p ∈ range (2*n/3+1) | Nat.Prime p}
  let f x := x^n.centralBinom.factorization x
  have hS: ∏ x ∈ S, f x = ∏ x ∈ range (2*n/3+1), f x := by
    refine prod_filter_of_ne fun p _ h => ?_
    contrapose h
    dsimp only [f]
    rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom h, pow_zero]
  rw [← hS, ← prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2*n))]
  apply mul_le_mul'
  · refine (prod_le_prod fun p _ => (?_:f p ≤ 2*n)).trans ?_
    · exact Nat.pow_factorization_choose_le hMulEqMulPos_17
    have hcard:(Icc 1 (Nat.sqrt (2*n))).card = Nat.sqrt (2*n) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    rw [prod_const]
    refine pow_right_mono₀ hMulEqMulPos_17 ((card_le_card fun x hx => ?_).trans hcard.le)
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    exact mem_Icc.mpr ⟨(mem_filter.1 h1).2.one_lt.le, h2⟩
  · refine le_trans ?_ (primorial_le_four_pow (2*n/3))
    refine (prod_le_prod fun p hp => (?_:f p ≤ p)).trans ?_
    · obtain ⟨h1, h2⟩ := mem_filter.1 hp
      refine (pow_right_mono₀ (mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp <| not_le.1 h2)
    refine prod_le_prod_of_subset_of_one_le (filter_subset _ _) ?_
    exact fun p hp _ => (mem_filter.1 hp).2.one_lt.le
/-- 给出中心二项系数上界 -/
theorem centralLeSqrt {n:ℕ} (hn:2 < n) :
    n.centralBinom ≤ (2*n)^Nat.sqrt (2*n)*4^(2*n/3)*(2*n)^(iocFilter n).card := by
  have hn0Aux:0 < n := by omega
  let f x := x^n.centralBinom.factorization x
  have hdisj:Disjoint (range (2*n/3+1)) (iocFilter n) := by
    refine disjoint_left.2 fun p hp hp' => ?_
    have h1 := mem_range.1 hp
    have h2 := (mem_Ioc.1 (mem_filter.1 hp').1).1
    omega
  have hsplit:n.centralBinom = ∏ p ∈ range (2*n/3+1) ∪ iocFilter n, f p := by
    refine (Eq.trans ?_ n.prod_pow_factorization_centralBinom).symm
    apply prod_subset
    · intro p hp
      rcases mem_union.1 hp with h | h
      · have := mem_range.1 h
        exact mem_range.2 (by omega)
      · have := (mem_Ioc.1 (mem_filter.1 h).1).2
        exact mem_range.2 (by omega)
    intro p hp hp'
    rw [mem_union, not_or, mem_range] at hp'
    have hp2 := mem_range.1 hp
    dsimp only [f]
    by_cases hprime:p.Prime
    · have hpn:p ≤ n := by
        by_contra hlt
        exact hp'.2 (mem_filter.2 ⟨mem_Ioc.2 ⟨by omega, by omega⟩, hprime⟩)
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hpn (by omega), pow_zero]
    · rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom hprime, pow_zero]
  rw [hsplit, prod_union hdisj]
  refine mul_le_mul' (rangeLeSqrt hn0Aux) ?_
  refine (prod_le_prod fun p _ => (?_:f p ≤ 2*n)).trans (by rw [prod_const])
  exact Nat.pow_factorization_choose_le (by omega)
/-- 用对数控制(n:ℝ)/3 -/
theorem sqrtBd24 {n:ℕ} (hn:4 ≤ n) :
    (n:ℝ)/3 ≤ (Nat.sqrt (2*n)+(iocFilter n).card+1:ℝ)*Real.log (2*n) := by
  set k := (iocFilter n).card
  set r := Nat.sqrt (2*n)
  have h1:4^(n-2*n/3)*4^(2*n/3) ≤ (2*n)^(r+k+1)*4^(2*n/3) :=
    calc 4^(n-2*n/3)*4^(2*n/3) = 4^n := by rw [← pow_add]; congr 1; omega
      _ ≤ 2*n*n.centralBinom := Nat.four_pow_le_two_mul_self_mul_centralBinom n (by omega)
      _ ≤ 2*n*((2*n)^r*4^(2*n/3)*(2*n)^k) := by gcongr; exact centralLeSqrt (by omega)
      _ = (2*n)^(r+k+1)*4^(2*n/3) := by ring
  have h2:4^(n-2*n/3) ≤ (2*n)^(r+k+1) := Nat.le_of_mul_le_mul_right h1 (by positivity)
  have h3:(4:ℝ)^(n-2*n/3) ≤ (2*n)^(r+k+1) := by exact_mod_cast h2
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_pow, Real.log_pow] at h4
  have diffExp:(1:ℝ) ≤ Real.log 4 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact Real.exp_one_lt_d9.le.trans (by norm_num)
  have h5:(n:ℝ) ≤ 3*((n-2*n/3:ℕ):ℝ) := by exact_mod_cast (by omega:n ≤ 3*(n-2*n/3))
  push_cast at h4
  have h6Aux:((n-2*n/3:ℕ):ℝ) ≤ ((n-2*n/3:ℕ):ℝ)*Real.log 4 :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) diffExp
  linarith
/-- 反证得y^9≤(iocFilter n).card -/
theorem powLeFilter {n:ℕ} {y:ℝ} (hy:361^2 ≤ y) (hn:y^10 ≤ 2*n) :
    y^9 ≤ (iocFilter n).card := by
  have hy0:0 ≤ y := le_trans (by positivity) hy
  obtain ⟨u, hu0, hu⟩: ∃ u:ℝ, 0 ≤ u ∧ u^20 = 2*n :=
    ⟨(2*n:ℝ)^((20:ℕ):ℝ)⁻¹, by positivity, Real.rpow_inv_natCast_pow (by positivity) (by norm_num)⟩
  have hyuAux:y ≤ u^2 :=
    le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) (by rw [← pow_mul, hu]; exact hn)
  have hu1:361 ≤ u := le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hu0 (hy.trans hyuAux)
  have honeA:1 ≤ u := by linarith
  have hLeTrans:4 ≤ n := by
    have:(8:ℝ) ≤ 2*n := by rw [← hu]; exact le_trans (by linarith) (le_self_pow₀ honeA (by norm_num))
    exact_mod_cast (by linarith:(4:ℝ) ≤ n)
  have hNNRealEqBy:(Nat.sqrt (2*n):ℝ) ≤ u^18 := by
    have h1:(Nat.sqrt (2*n):ℝ)^2 ≤ (u^10)^2 := by
      rw [← pow_mul, hu]; exact_mod_cast Nat.sqrt_le' (2*n)
    exact (le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1).trans (pow_le_pow_right₀ honeA (by norm_num))
  have diffExp:Real.log (2*n) ≤ 20*u := by
    rw [← hu, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by linarith:0 < u)
    push_cast
    linarith
  have hLogNonneg:0 ≤ Real.log (2*n) := by rw [← hu]; exact Real.log_nonneg (one_le_pow₀ honeA)
  by_contra hlt
  have hk:((iocFilter n).card:ℝ) ≤ u^18 :=
    (not_le.1 hlt).le.trans ((pow_le_pow_left₀ hy0 hyuAux 9).trans_eq (by ring))
  have memComplSingletonIff_4:1 ≤ u^18 := one_le_pow₀ honeA
  have hmainA:(n:ℝ)/3 ≤ 3*u^18*(20*u) :=
    (sqrtBd24 hLeTrans).trans (mul_le_mul (by linarith) diffExp hLogNonneg (by positivity))
  have memComplSingletonIff_6:0 < u^19 := by positivity
  have:u^19*u ≤ u^19*360 := by nlinarith
  have := le_of_mul_le_mul_left this memComplSingletonIff_6
  linarith
end APF.ResGeo.UFRep
end

/- P.M42158 -/
section
open Finset
open scoped BigOperators
namespace APF.ResGeo.UFRep
/-- 用M控制基数 -/
theorem filterLeM {ι:Type*} (s:Finset ι) (u:ι → ℝ) (hu: ∀ i ∈ s, 0 ≤ u i) {a M:ℝ} (ha:0 ≤ a)
    (hM:0 ≤ M) (h: ∑ i ∈ s, u i ≤ a*M):((s.filter fun i => a < u i).card:ℝ) ≤ M := by
  set T := s.filter fun i => a < u i
  rcases T.eq_empty_or_nonempty with hT | hT
  · simpa [hT] using hM
  have h1: ∑ _i ∈ T, a < ∑ i ∈ T, u i := sum_lt_sum_of_nonempty hT fun i hi => (mem_filter.1 hi).2
  have h2: ∑ i ∈ T, u i ≤ ∑ i ∈ s, u i :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => hu i hi
  rw [sum_const, nsmul_eq_mul, mul_comm] at h1
  exact (lt_of_mul_lt_mul_left (h1.trans_le (h2.trans h)) ha).le
/-- 用Fintype.card Θ/3控制基数 -/
theorem univLeCard10 {Θ:Type*} [Fintype Θ] [Nonempty Θ] (u:Θ → ℝ) (hu: ∀ θ, 0 ≤ u θ) {A:ℝ}
    (hA:(𝔼 θ, u θ) ≤ A):((univ.filter fun θ => 3*A < u θ).card:ℝ) ≤ Fintype.card Θ/3 := by
  have hA0Aux:0 ≤ A := (expect_nonneg fun θ _ => hu θ).trans hA
  have hN:(0:ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
  refine filterLeM _ u (fun θ _ => hu θ) (by positivity) (by positivity) ?_
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ hN] at hA
  linarith
/-- 推出∃θ,u θ≤3*A∧v θ≤3*B -/
theorem mulBd103 {Θ:Type*} [Fintype Θ] [Nonempty Θ] (u v:Θ → ℝ) (hu: ∀ θ, 0 ≤ u θ)
    (hvAux: ∀ θ, 0 ≤ v θ) {A B:ℝ} (hA:(𝔼 θ, u θ) ≤ A) (hB:(𝔼 θ, v θ) ≤ B) :
    ∃ θ, u θ ≤ 3*A ∧ v θ ≤ 3*B := by
  classical
  by_contra hno
  have hcover:(univ:Finset Θ) ⊆ (univ.filter fun θ => 3*A < u θ) ∪ univ.filter fun θ => 3*B < v θ := by
    intro θ _
    simp only [mem_union, mem_filter, mem_univ, true_and]
    by_contra h
    exact hno ⟨θ, by simpa [not_or] using h⟩
  have hcard:(Fintype.card Θ:ℝ) ≤ ((univ.filter fun θ => 3*A < u θ).card:ℝ) +
      ((univ.filter fun θ => 3*B < v θ).card:ℝ) := by
    exact_mod_cast (card_le_card hcover).trans (card_union_le _ _)
  have hN:(0:ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
  linarith [univLeCard10 u hu hA, univLeCard10 v hvAux hB]
/-- 以对数约束m.primeFactors.card -/
theorem prBd {m:ℕ} (hm:m ≠ 0):(m.primeFactors.card:ℝ) ≤ 2*Real.log m := by
  have h1:2^m.primeFactors.card ≤ m :=
    (pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le).trans
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m))
  have h2:(2:ℝ)^m.primeFactors.card ≤ m := by exact_mod_cast h1
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h3
  have h4:(0:ℝ) ≤ m.primeFactors.card := Nat.cast_nonneg _
  nlinarith [Real.log_two_gt_d9]
end APF.ResGeo.UFRep
end

/- P.M58324 -/
section
open Finset
namespace APF.Ultralimits.PrimesCard2
/-- 用Real.log P控制1/2:ℝ -/
theorem logBd26 {P:ℕ} (hP:P.Prime):(1/2:ℝ) ≤ Real.log P := by
  have h2:Real.log 2 ≤ Real.log P := Real.log_le_log two_pos (by exact_mod_cast hP.two_le)
  linarith [Real.log_two_gt_d9]
/-- 用2*T控制基数 -/
theorem prBd {u:ℤ} (h0:u ≠ 0) {T:ℝ} (hu:(|u| : ℝ) ≤ Real.exp T) :
    (u.natAbs.primeFactors.card:ℝ) ≤ 2*T := by
  have hpos:0 < u.natAbs := Int.natAbs_pos.2 h0
  have hprodA:((∏ P ∈ u.natAbs.primeFactors, P:ℕ):ℝ) ≤ Real.exp T := by
    refine le_trans (Nat.cast_le.2 (Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd _))) ?_
    rwa [Nat.cast_natAbs, Int.cast_abs]
  have hNeA: ∀ P ∈ u.natAbs.primeFactors, (P:ℝ) ≠ 0 := fun P hP => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hP).ne_zero
  have diffExp: ∑ P ∈ u.natAbs.primeFactors, Real.log P ≤ T := by
    rw [← Real.log_prod hNeA, Real.log_le_iff_le_exp (lt_of_le_of_ne (by positivity) (prod_ne_zero_iff.2 hNeA).symm)]
    rwa [Nat.cast_prod] at hprodA
  have hcard := card_nsmul_le_sum u.natAbs.primeFactors (fun P => Real.log P) (1/2)
    fun P hP => logBd26 (Nat.prime_of_mem_primeFactors hP)
  rw [nsmul_eq_mul] at hcard
  linarith
end APF.Ultralimits.PrimesCard2
end

/- P.M72738 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.PPM
variable {A:Type} [CommRing A]
/-- 取monCol为MonoidAlgebra ℤ A -/
abbrev monCol (A:Type) [CommRing A] := MonoidAlgebra ℤ A
/-- 取单点支撑的代数元 -/
def colId (t:A):monCol A := MonoidAlgebra.single t 1
/-- 用和定义mat73 -/
def mat73 (s t:A):monCol A := colId s+colId t-colId (s+t)
/-- 取生成理想 -/
def colLeSpan (A:Type) [CommRing A]:Ideal (monCol A) := Ideal.span {x | ∃ s t, x = mat73 s t}
/-- 延拓到幺半群代数 -/
def eval4 (p:ℕ) [Fact p.Prime] (A:Type) [CommRing A]:monCol A →ₐ[ℤ] WittVector p A :=
  MonoidAlgebra.lift ℤ (WittVector p A) A (WittVector.teichmuller p)
/-- 证明colId保持乘法 -/
theorem colIdL (s t:A):colId (s*t) = colId s*colId t := by
  simp [colId, MonoidAlgebra.single_mul_single]
/-- 按定义证colId (1:A)为一 -/
theorem algRefl:colId (1:A) = 1 := rfl
/-- 化简得colId (t^k)=colId t^k -/
theorem col2 (t:A) (k:ℕ):colId (t^k) = colId t^k := by
  simp [colId, MonoidAlgebra.single_pow]
/-- 将积写作mat73值 -/
theorem colEqMat (r s t:A):colId r*mat73 s t = mat73 (r*s) (r*t) := by
  simp only [mat73, ← mul_add, colIdL, mul_sub]
/-- 按定义得mat73 s t∈colLeSpan A -/
theorem matMem8 (s t:A):mat73 s t ∈ colLeSpan A := Ideal.subset_span ⟨s, t, rfl⟩
/-- 化简求eval4的值 -/
theorem evalEqVec (p:ℕ) [Fact p.Prime] (t:A):eval4 p A (colId t) = WittVector.teichmuller p t := by
  simp [eval4, colId]
/-- 对χ归纳得χ∈H -/
private theorem hMem2 (H:AddSubgroup (monCol A)) (h: ∀ t, colId t ∈ H) (χ:monCol A):χ ∈ H := by
  induction χ using MonoidAlgebra.induction_on with
  | of t => exact h t
  | add _ _ hx hy => exact H.add_mem hx hy
  | smul z _ hx => exact H.zsmul_mem hx z
/-- 对h归纳证χ属于闭包 -/
private theorem addSgMem13 {χ:monCol A} (h:χ ∈ colLeSpan A) :
    χ ∈ AddSubgroup.closure {x:monCol A | ∃ s t, x = mat73 s t} := by
  set H := AddSubgroup.closure {x:monCol A | ∃ s t, x = mat73 s t}
  have hbrAux (r:A):H ≤ H.comap (AddMonoidHom.mulLeft (colId r)) := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨s, t, rfl⟩
    exact AddSubgroup.subset_closure ⟨r*s, r*t, colEqMat r s t⟩
  induction h using Submodule.span_induction with
  | mem x hx => exact AddSubgroup.subset_closure hx
  | zero => exact H.zero_mem
  | add _ _ _ _ hx hy => exact H.add_mem hx hy
  | smul a x _ hx => exact hMem2 (H.comap (AddMonoidHom.mulRight x)) (fun r => hbrAux r hx) a
/-- 延拓到幺半群代数 -/
private def ev (A:Type) [CommRing A]:monCol A →ₐ[ℤ] A := MonoidAlgebra.lift ℤ A A (MonoidHom.id A)
/-- 化简得ev A (colId t)=t -/
private theorem srMem26 (t:A):ev A (colId t) = t := by simp [ev, colId]
/-- 通过mk'构造amHomMk7 -/
private def amHomMk7 (A:Type) [CommRing A]:A →+ monCol A ⧸ colLeSpan A :=
  AddMonoidHom.mk' (fun t => Ideal.Quotient.mk _ (colId t)) fun s t => by
    rw [← map_add, eq_comm, Ideal.Quotient.eq]
    exact matMem8 s t
/-- 改写得χ∈colLeSpan A -/
private theorem keyIdealMem2 {χ:monCol A} (h:ev A χ = 0):χ ∈ colLeSpan A := by
  have key:Ideal.Quotient.mk (colLeSpan A) χ = amHomMk7 A (ev A χ) := by
    refine hMem2 (AddMonoidHom.eqLocus (Ideal.Quotient.mk (colLeSpan A):monCol A →+ monCol A ⧸ colLeSpan A)
      ((amHomMk7 A).comp (ev A:monCol A →+ A))) (fun t => ?_) χ
    change Ideal.Quotient.mk (colLeSpan A) (colId t) = amHomMk7 A (ev A (colId t))
    rw [srMem26]
    rfl
  rw [← Ideal.Quotient.eq_zero_iff_mem, key, h, map_zero]
/-- 将mat73化为和 -/
private theorem cardEqAdd (s t b:A):mat73 s t = mat73 s b+mat73 (s+b) t-mat73 (s+t) b := by
  simp only [mat73, add_right_comm s b t]
  abel
/-- 化简证χ属于闭包 -/
private theorem addEqMat5 {ι K:Type} [Field K] [Infinite K] {χ:monCol (ι → K)} (h:χ ∈ colLeSpan (ι → K)) :
    χ ∈ AddSubgroup.closure {x | ∃ s t:ι → K, (∀ i, s i+t i ≠ 0) ∧ x = mat73 s t} := by
  classical
  refine (AddSubgroup.closure_le _).2 ?_ (addSgMem13 h)
  rintro _ ⟨s, t, rfl⟩
  choose b hb using fun i => Infinite.exists_notMem_finset ({-s i, -(s i+t i)}:Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← add_eq_zero_iff_eq_neg'] at hb
  rw [cardEqAdd s t b]
  refine sub_mem (add_mem ?_ ?_) ?_
  · exact AddSubgroup.subset_closure ⟨s, b, fun i => (hb i).1, rfl⟩
  · refine AddSubgroup.subset_closure ⟨s+b, t, fun i => ?_, rfl⟩
    rw [Pi.add_apply, add_right_comm]
    exact (hb i).2
  · exact AddSubgroup.subset_closure ⟨s+t, b, fun i => (hb i).2, rfl⟩
/-- 对n归纳证χ属于连乘 -/
theorem addEqMat3 {ι K:Type} [Field K] [Infinite K] (n:ℕ) {χ:monCol (ι → K)} (h:χ ∈ colLeSpan (ι → K)^(n+1)) :
    χ ∈ AddSubgroup.closure {x | ∃ s t:Fin (n+1) → ι → K, (∀ j i, s j i+t j i ≠ 0) ∧
      x = ∏ j, mat73 (s j) (t j)} := by
  induction n generalizing χ with
  | zero =>
    refine AddSubgroup.closure_mono ?_ (addEqMat5 (by simpa using h))
    rintro _ ⟨s, t, hst, rfl⟩
    exact ⟨fun _ => s, fun _ => t, fun _ => hst, by simp⟩
  | succ n ih =>
    set H := AddSubgroup.closure {x | ∃ s t:Fin (n+1+1) → ι → K, (∀ j i, s j i+t j i ≠ 0) ∧
      x = ∏ j, mat73 (s j) (t j)}
    rw [pow_succ'] at h
    refine Submodule.mul_induction_on h (fun x hx y hy => ?_) fun _ _ => add_mem
    refine (AddSubgroup.closure_le (H.comap (AddMonoidHom.mulRight y))).2 ?_ (addEqMat5 hx)
    rintro _ ⟨s₀, t₀, h₀, rfl⟩
    refine (AddSubgroup.closure_le (H.comap (AddMonoidHom.mulLeft (mat73 s₀ t₀)))).2 ?_ (ih hy)
    rintro _ ⟨s, t, hst, rfl⟩
    refine AddSubgroup.subset_closure ⟨Fin.cons s₀ s, Fin.cons t₀ t, fun j => ?_, ?_⟩
    · exact Fin.cases h₀ hst j
    · rw [Fin.prod_univ_succ (n := n+1)]
      rfl
variable (p:ℕ) [Fact p.Prime] [CharP A p] [PerfectRing A p]
omit [Fact p.Prime] [PerfectRing A p] in
/-- 改写证p:monCol A属于colLeSpan A -/
private theorem mapPMem:(p:monCol A) ∈ colLeSpan A :=
  keyIdealMem2 (by rw [map_natCast, CharP.cast_eq_zero])
/-- 用并控制colLeSpan A -/
private theorem idealBd12:colLeSpan A ≤ colLeSpan A*colLeSpan A ⊔ Ideal.span {(p:monCol A)} := by
  have hp:p.Prime := Fact.out
  refine Ideal.span_le.2 ?_
  rintro _ ⟨s, t, rfl⟩
  obtain ⟨a, rfl⟩ := surjective_frobenius A p s
  obtain ⟨b, rfl⟩ := surjective_frobenius A p t
  obtain ⟨u, hu⟩ := exists_add_pow_prime_eq hp (colId a) (colId b)
  obtain ⟨v, hvAux⟩ := exists_add_pow_prime_eq hp (mat73 a b) (colId (a+b))
  have hsum:mat73 a b+colId (a+b) = colId a+colId b := by rw [mat73, sub_add_cancel]
  have key:mat73 (frobenius A p a) (frobenius A p b) =
      mat73 a b^p+p*(mat73 a b*colId (a+b)*v-colId a*colId b*u) := by
    rw [mat73, ← map_add]
    simp only [frobenius_def, col2]
    rw [hsum] at hvAux
    linear_combination hvAux-hu
  rw [key]
  refine Submodule.add_mem_sup ?_ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  rw [← sq]
  exact Ideal.pow_le_pow_right hp.two_le (Ideal.pow_mem_pow (matMem8 a b) p)
/-- 归纳时用并控制colLeSpan A -/
private theorem idealBd11 (n:ℕ):colLeSpan A ≤ colLeSpan A^n ⊔ Ideal.span {(p:monCol A)} := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (idealBd12 p).trans (sup_le ((Ideal.mul_mono_left ih).trans ?_) le_sup_right)
    rw [Ideal.sup_mul, pow_succ]
    exact sup_le_sup_left Ideal.mul_le_left _
omit [CharP A p] [PerfectRing A p] in
/-- 推出(eval4 p A χ).coeff 0=ev A χ -/
private theorem evalEqMat (χ:monCol A):(eval4 p A χ).coeff 0 = ev A χ := by
  refine hMem2 (AddMonoidHom.eqLocus
    ((WittVector.constantCoeff:WittVector p A →+* A).toAddMonoidHom.comp (eval4 p A:monCol A →+ WittVector p A))
    (ev A:monCol A →+ A)) (fun t => ?_) χ
  change (eval4 p A (colId t)).coeff 0 = ev A (colId t)
  rw [evalEqVec, srMem26, WittVector.teichmuller_coeff_zero]
/-- 化简证幂整除eval4 p A χ -/
private theorem wittDvdEval {n:ℕ} {χ:monCol A} (h:χ ∈ colLeSpan A^n) :
    (p:WittVector p A)^n ∣ eval4 p A χ := by
  have h₁:(colLeSpan A).map (eval4 p A) ≤ Ideal.span {(p:WittVector p A)} := by
    rw [Ideal.map_le_iff_le_comap]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨s, t, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, WittVector.mem_span_p_iff_coeff_zero_eq_zero, evalEqMat]
    simp [mat73, srMem26]
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  refine Ideal.pow_right_mono h₁ n ?_
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h
/-- 对n归纳得χ∈colLeSpan A^n -/
private theorem powMem8 {n:ℕ} {χ:monCol A} (h:(p:WittVector p A)^n ∣ eval4 p A χ) :
    χ ∈ colLeSpan A^n := by
  induction n generalizing χ with
  | zero => simp
  | succ n ih =>
    have hχ:χ ∈ colLeSpan A := by
      refine keyIdealMem2 ?_
      rw [← evalEqMat p, ← WittVector.mem_span_p_iff_coeff_zero_eq_zero, Ideal.mem_span_singleton]
      exact (dvd_pow_self _ n.succ_ne_zero).trans h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (idealBd11 p (n+1) hχ)
    obtain ⟨ψ, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [map_add, dvd_add_right (wittDvdEval p ha), map_mul, map_natCast] at h
    obtain ⟨w, hw⟩ := h
    have hψ:eval4 p A ψ = (p:WittVector p A)^n*w := by
      refine sub_eq_zero.1 (WittVector.eq_zero_of_p_mul_eq_zero _ ?_)
      linear_combination hw
    refine add_mem ha ?_
    rw [pow_succ]
    exact Ideal.mul_mem_mul (ih ⟨w, hψ⟩) (mapPMem p)
/-- 用量化式刻画幂 -/
private theorem wittIffCoeff5 (n:ℕ) (x:WittVector p A) :
    (p:WittVector p A)^n ∣ x ↔ ∀ j < n, x.coeff j = 0 := by
  rw [← Ideal.mem_span_singleton, WittVector.mem_span_p_pow_iff_le_coeff_eq_zero]
variable {p}
/-- 将teichmuller值化为-1 -/
private theorem wittVec42 (hp:p ≠ 2):WittVector.teichmuller p (-1:A) = -1 := by
  have hodd (k:ℕ):Odd (p^k) := ((Fact.out:p.Prime).odd_of_ne_two hp).pow
  have h₁:(p:WittVector p A) ∣ WittVector.teichmuller p (-1:A) - -1 := by
    rw [← Ideal.mem_span_singleton, ← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, sub_eq_zero,
      map_neg WittVector.constantCoeff, map_one]
    rfl
  ext k
  have h₂ := dvd_sub_pow_of_dvd_sub h₁ k
  rw [← map_pow, (hodd k).neg_one_pow, (hodd k).neg_one_pow, wittIffCoeff5,
    ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero] at h₂
  exact h₂ k k.lt_succ_self
omit [PerfectRing A p] in
/-- 用外延性，把系数化为幂 -/
private theorem wittEqPow3 {n:ℕ} (t:Fin n → A) (j:Fin n) :
    (∑ i, WittVector.teichmuller p (t i)*(p:WittVector p A)^(i:ℕ)).coeff j = t j^p^(j:ℕ) := by
  rw [WittVector.sum_coeff_eq_coeff_sum, Finset.sum_eq_single j, WittVector.teichmuller_mul_pow_coeff]
  · exact fun i _ hi => WittVector.teichmuller_mul_pow_coeff_of_ne _ (Fin.val_ne_of_ne hi.symm)
  · simp
  · refine fun m => ⟨fun ⟨a, _, ha⟩ ⟨b, _, hb⟩ => Subtype.ext (Fin.ext ?_)⟩
    have ha' := Not.imp_symm (WittVector.teichmuller_mul_pow_coeff_of_ne _) ha
    have hb' := Not.imp_symm (WittVector.teichmuller_mul_pow_coeff_of_ne _) hb
    exact ha'.symm.trans hb'
/-- 用系数和定义colCoeff -/
def colCoeff (n:ℕ) (h:ℤ) (ξ:WittVector p A):monCol A :=
  ∑ j:Fin n, ((p:ℤ)^(j:ℕ)*h) • (colId (ξ.coeff j^p^(n-1-j))-colId (-ξ.coeff j^p^(n-1-j)))
variable {n:ℕ} {h:ℤ} (hp:p ≠ 2) (hh:2*h ≡ 1 [ZMOD (p:ℤ)^n])
include hp hh
/-- 环化简，把系数化为幂 -/
theorem evalEqCoeff6 (ξ:WittVector p A) {j:ℕ} (hj:j < n) :
    (eval4 p A (colCoeff n h ξ)).coeff j = ξ.coeff j^p^(n-1) := by
  set τ:Fin n → A := fun i => ξ.coeff i^p^(n-1-i) with hτ
  set S := ∑ i, WittVector.teichmuller p (τ i)*(p:WittVector p A)^(i:ℕ) with hS
  have hvalAux:eval4 p A (colCoeff n h ξ) = ((2*h:ℤ):WittVector p A)*S := by
    rw [colCoeff, map_sum, hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_sub, evalEqVec, evalEqVec, ← neg_one_mul, map_mul, wittVec42 hp, zsmul_eq_mul]
    push_cast
    ring
  have hdvd:(p:WittVector p A)^n ∣ eval4 p A (colCoeff n h ξ)-S := by
    obtain ⟨c, hc⟩ := hh.symm.dvd
    refine ⟨c*S, ?_⟩
    rw [hvalAux, eq_add_of_sub_eq hc]
    push_cast
    ring
  rw [wittIffCoeff5, ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero] at hdvd
  rw [hdvd j hj, wittEqPow3 τ ⟨j, hj⟩, hτ]
  simp only
  rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (Nat.le_sub_one_of_lt hj)]
/-- 改写证幂整除差 -/
private theorem wittDvdEval2 (ξ:WittVector p A):(p:WittVector p A)^n ∣
    eval4 p A (colCoeff n h ξ)-(WittVector.frobenius^(n-1):WittVector p A →+* WittVector p A) ξ := by
  rw [wittIffCoeff5, ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero]
  intro j hj
  rw [evalEqCoeff6 hp hh ξ hj, RingHom.coe_pow, WittVector.iterate_frobenius_coeff]
/-- 环化简证差属于colLeSpan A^n -/
theorem addPow (ξ ε:WittVector p A):colCoeff n h (ξ+ε)-(colCoeff n h ξ+colCoeff n h ε) ∈ colLeSpan A^n := by
  refine powMem8 p ?_
  have hsum := (wittDvdEval2 hp hh (ξ+ε)).sub
    ((wittDvdEval2 hp hh ξ).add (wittDvdEval2 hp hh ε))
  convert hsum using 1
  simp only [map_sub, map_add]
  ring
/-- 改写证差属于colLeSpan A^n -/
theorem wittVecPow (z:ℤ):colCoeff n h (z:WittVector p A)-z • colId 1 ∈ colLeSpan A^n := by
  refine powMem8 p ?_
  have hz := wittDvdEval2 hp hh (z:WittVector p A)
  rw [map_intCast] at hz
  rwa [map_sub, map_zsmul, algRefl, map_one, zsmul_one]
end APF.PPM
end
end

/- Q.M19235 -/
section
namespace MulSec
open Finset Filter Topology
variable {M:Type*} [Mul M] [One M]
/-- 要求Cone含closed及和 -/
structure Cone (c:M → ℝ) (C:Set (M → ℝ)):Prop where
  closed:IsClosed C
  add: ∀ f ∈ C, ∀ g ∈ C, f+g ∈ C
  smul: ∀ f ∈ C, ∀ a:ℝ, 0 ≤ a → a • f ∈ C
  tr: ∀ f ∈ C, ∀ S, (fun U => f (S*U)) ∈ C
  comm: ∀ f ∈ C, ∀ S T U, f (S*(T*U)) = f (T*(S*U))
  one: ∀ f ∈ C, ∀ S, f (S*1) = f S
  valLePow: ∀ f ∈ C, ∀ U, 0 ≤ f U ∧ f U ≤ c U*f 1
variable {c:M → ℝ} {C:Set (M → ℝ)}
/-- 改写证条件集紧 -/
lemma Cone.exValMap2 (h:Cone c C):IsCompact {f ∈ C | f 1 = 1} := by
  refine (isCompact_univ_pi fun U => isCompact_Icc (a := (0:ℝ)) (b := c U)).of_isClosed_subset
    (h.closed.inter (isClosed_eq (continuous_apply 1) continuous_const)) ?_
  rintro f ⟨hf, h1⟩ U -
  have := h.valLePow f hf U
  rwa [h1, mul_one] at this
/-- 化简证线性组合传递Cone条件 -/
lemma Cone.evRange (h:Cone c C) (R:Set (ℝ × M × ℝ × M)) :
    Cone c {f ∈ C | ∀ r ∈ R, ∀ U, r.1*f (r.2.1*U) ≤ r.2.2.1*f (r.2.2.2*U)} where
  closed := h.closed.inter <| by
    show IsClosed {f:M → ℝ | ∀ r ∈ R, ∀ U, r.1*f (r.2.1*U) ≤ r.2.2.1*f (r.2.2.2*U)}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun r => isClosed_iInter fun _ => isClosed_iInter fun U =>
      isClosed_le (by fun_prop) (by fun_prop)
  add f hf g hg := ⟨h.add f hf.1 g hg.1, fun r hr U => by
    have := hf.2 r hr U; have := hg.2 r hr U; simp only [Pi.add_apply]; linarith⟩
  smul f hf a ha := ⟨h.smul f hf.1 a ha, fun r hr U => by
    have := mul_le_mul_of_nonneg_left (hf.2 r hr U) ha
    simp only [Pi.smul_apply, smul_eq_mul]; linarith⟩
  tr f hf S := ⟨h.tr f hf.1 S, fun r hr U => by
    show _*f _ ≤ _*f _
    rw [h.comm f hf.1 S, h.comm f hf.1 S]; exact hf.2 r hr _⟩
  comm f hf := h.comm f hf.1
  one f hf := h.one f hf.1
  valLePow f hf := h.valLePow f hf.1
/-- 对N归纳得∑n∈range N,p n∈C -/
lemma Cone.mprA (h:Cone c C) (p:ℕ → M → ℝ) (hp: ∀ n, p n ∈ C) (N:ℕ) :
    ∑ n ∈ range N, p n ∈ C := by
  induction N with
  | zero => simpa using h.smul _ (hp 0) 0 le_rfl
  | succ N ih => rw [sum_range_succ]; exact h.add _ ih _ (hp N)
/-- 选取f控制乘r.1的积 -/
lemma Cone.mvPIffHyperfilter (h:Cone c C) (R:Set (ℝ × M × ℝ × M)) (e:ℝ × M × ℝ × M → ℝ)
    (H: ∀ ε > 0, ∃ f ∈ C, 0 < f 1 ∧ ∀ r ∈ R, r.1*f r.2.1 ≤ r.2.2.1*f r.2.2.2+ε*e r*f 1) :
    ∃ f ∈ C, f 1 = 1 ∧ ∀ r ∈ R, r.1*f r.2.1 ≤ r.2.2.1*f r.2.2.2 := by
  choose p hp h1 hR using fun n:ℕ => H (1/((n:ℝ)+1)) (by positivity)
  let q:ℕ → M → ℝ := fun n => (p n 1)⁻¹ • p n
  have hq: ∀ n, q n ∈ {f ∈ C | f 1 = 1} := fun n =>
    ⟨h.smul _ (hp n) _ (inv_pos.2 (h1 n)).le, by simp [q, (h1 n).ne']⟩
  let F:Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨f, hf, hl⟩ := h.exValMap2.ultrafilter_le_nhds (F.map q)
    (by simp only [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
        exact univ_mem' hq)
  refine ⟨f, hf.1, hf.2, fun r hr => ?_⟩
  have ht: ∀ U, Tendsto (fun n => q n U) F (𝓝 (f U)) := fun U =>
    ((continuous_apply U).tendsto f).comp hl
  have h0:Tendsto (fun n:ℕ => 1/((n:ℝ)+1)) F (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  have := le_of_tendsto_of_tendsto' ((ht r.2.1).const_mul r.1)
    (((ht r.2.2.2).const_mul r.2.2.1).add (h0.mul_const (e r))) fun n => by
      have := mul_le_mul_of_nonneg_left (hR n r hr) (inv_pos.2 (h1 n)).le
      have e1:(p n 1)⁻¹*p n 1 = 1 := inv_mul_cancel₀ (h1 n).ne'
      simp only [q, Pi.smul_apply, smul_eq_mul]
      linear_combination this+(1/((n:ℝ)+1)*e r)*e1
  simpa using this
/-- 对n归纳证使g 1与1相等 -/
lemma Cone.mvPNeZero4 (h:Cone c C) (S:M) {l:ℝ} (hl:0 < l) {f} (hf:f ∈ C) (h1:f 1 = 1) :
    ∃ g ∈ C, g 1 = 1 ∧ ((∀ U, l*g U ≤ g (S*U)) ∨ ∀ U, g (S*U) ≤ l*g U) := by
  let p:ℕ → M → ℝ := fun n => n.rec f fun _ g => l⁻¹ • fun U => g (S*U)
  have hp: ∀ n, p n ∈ C := fun n => by
    induction n with
    | zero => exact hf
    | succ n ih => exact h.smul _ (h.tr _ ih S) _ (inv_pos.2 hl).le
  have key: ∀ N U, (∑ n ∈ range N, p n) (S*U) =
      l*(∑ n ∈ range N, p n) U+l*p N U-l*f U := fun N U => by
    induction N with
    | zero => simp [p]
    | succ N ih =>
      have:l*p (N+1) U = p N (S*U) := by simp [p, hl.ne']
      simp only [sum_range_succ, Pi.add_apply, ih]; linarith
  have hB: ∀ N, 1 ≤ (∑ n ∈ range (N+1), p n) 1 := fun N => by
    rw [sum_range_succ', Pi.add_apply]
    have := (h.valLePow _ (h.mprA _ (fun n => hp (n+1)) N) 1).1
    have e:p 0 1 = 1 := h1
    linarith
  have hc: ∀ U, 0 ≤ c U := fun U => by have := h.valLePow f hf U; rw [h1] at this; linarith
  by_cases hb: ∀ ε > 0, ∃ N, p (N+1) 1 ≤ ε
  · obtain ⟨g, hg, g1, hR⟩ := h.mvPIffHyperfilter {r | ∃ U, r = (1, S*U, l, U)} (fun r => l*c r.2.2.2)
      fun ε hε => by
        obtain ⟨N, hN⟩ := hb ε hε
        refine ⟨_, h.mprA p hp (N+1), by linarith [hB N], ?_⟩
        rintro _ ⟨U, rfl⟩
        simp only [key, one_mul]
        have a1 := mul_le_mul_of_nonneg_left ((h.valLePow _ (hp (N+1)) U).2.trans
          (mul_le_mul_of_nonneg_left hN (hc U))) hl.le
        have a2 := mul_nonneg hl.le (h.valLePow f hf U).1
        have a3 := mul_le_mul_of_nonneg_left (hB N) (mul_nonneg hε.le (mul_nonneg hl.le (hc U)))
        linarith
    exact ⟨g, hg, g1, Or.inr fun U => by simpa using hR _ ⟨U, rfl⟩⟩
  · push Not at hb
    obtain ⟨η, hη, hb⟩ := hb
    have hB': ∀ N:ℕ, N*η ≤ (∑ n ∈ range (N+1), p n) 1 := fun N => by
      induction N with
      | zero => simpa using zero_le_one.trans (hB 0)
      | succ N ih => rw [sum_range_succ, Pi.add_apply]; push_cast; linarith [hb N]
    obtain ⟨g, hg, g1, hR⟩ := h.mvPIffHyperfilter {r | ∃ U, r = (l, U, 1, S*U)} (fun r => l*c r.2.1)
      fun ε hε => by
        obtain ⟨N, hN⟩ := exists_nat_ge (1/(ε*η))
        rw [div_le_iff₀ (by positivity)] at hN
        refine ⟨_, h.mprA p hp (N+1), by linarith [hB N], ?_⟩
        rintro _ ⟨U, rfl⟩
        simp only [key, one_mul]
        have a1 := mul_nonneg hl.le (h.valLePow _ (hp (N+1)) U).1
        have a2 := mul_le_mul_of_nonneg_left (h.valLePow f hf U).2 hl.le
        have a3 := mul_le_mul_of_nonneg_left (hB' N) (mul_nonneg hε.le (mul_nonneg hl.le (hc U)))
        have a4A := mul_le_mul_of_nonneg_left hN (mul_nonneg hl.le (hc U))
        rw [h1] at a2
        linarith
    exact ⟨g, hg, g1, Or.inl fun U => by simpa using hR _ ⟨U, rfl⟩⟩
/-- 使g (S*U)与乘g S的积相等 -/
theorem Cone.finInf (h:Cone c C) {f} (hf:f ∈ C) (h1:f 1 = 1) :
    ∃ g ∈ C, g 1 = 1 ∧ ∀ S U, g (S*U) = g S*g U := by
  classical
  have one': ∀ {C}, Cone c C → ∀ g ∈ C, ∀ U, g (1*U) = g U := fun h g hg U => by
    have := h.one _ (h.tr g hg 1) U
    rw [← this, h.comm g hg, h.one _ (h.tr g hg U) 1, h.one g hg]
  let t:M × Set.Ioi (0:ℝ) → Set (M → ℝ) := fun i =>
    {g | ∀ U, i.2*g U ≤ g (i.1*U)} ∪ {g | ∀ U, g (i.1*U) ≤ i.2*g U}
  have fin: ∀ (u:Finset (M × Set.Ioi (0:ℝ))) (C), Cone c C → ∀ f ∈ C, f 1 = 1 →
      ∃ g ∈ C, g 1 = 1 ∧ ∀ i ∈ u, g ∈ t i := fun u => by
    induction u using Finset.induction_on with
    | empty => exact fun C _ f hf h1 => ⟨f, hf, h1, by simp⟩
    | insert i u _ ih =>
      intro C h f hf h1
      obtain ⟨g, hg, g1, H | H⟩ := h.mvPNeZero4 i.1 i.2.2 hf h1
      · obtain ⟨g', hg', subalgebraCoreCondition, H'⟩ := ih _ (h.evRange {(i.2.1, 1, 1, i.1)}) g
          ⟨hg, by simpa [one' h g hg] using H⟩ g1
        exact ⟨g', hg'.1, subalgebraCoreCondition, forall_mem_insert _ _ _ |>.2 ⟨Or.inl fun U => by
          simpa [one' h g' hg'.1] using hg'.2 _ rfl U, H'⟩⟩
      · obtain ⟨g', hg', subalgebraCoreCondition, H'⟩ := ih _ (h.evRange {(1, i.1, i.2.1, 1)}) g
          ⟨hg, by simpa [one' h g hg] using H⟩ g1
        exact ⟨g', hg'.1, subalgebraCoreCondition, forall_mem_insert _ _ _ |>.2 ⟨Or.inr fun U => by
          simpa [one' h g' hg'.1] using hg'.2 _ rfl U, H'⟩⟩
  obtain ⟨g, ⟨hg, g1⟩, H⟩ := h.exValMap2.inter_iInter_nonempty t
    (fun i => by
      simp only [t, Set.ofPred_forall]
      exact (isClosed_iInter fun U => isClosed_le (by fun_prop) (by fun_prop)).union
        (isClosed_iInter fun U => isClosed_le (by fun_prop) (by fun_prop)))
    fun u => by
      obtain ⟨g, hg, g1, H⟩ := fin u C h f hf h1
      exact ⟨g, ⟨hg, g1⟩, by simpa using H⟩
  rw [Set.mem_iInter] at H
  refine ⟨g, hg, g1, fun S U => ?_⟩
  have hS := (h.valLePow g hg S).1
  have hU := (h.valLePow g hg U).1
  have hSU := (h.valLePow g hg (S*U)).1
  have aux: ∀ ε > 0, ε/(g U+1)*g U ≤ ε := fun ε hε => by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (le_of_forall_pos_le_add fun ε hε => ?_)
  · have hp:0 < ε/(g U+1) := by positivity
    rcases H (S, ⟨g S+ε/(g U+1), by simp only [Set.mem_Ioi]; positivity⟩) with H | H
    · have := H 1
      simp only [g1, h.one g hg] at this; linarith
    · have := H U
      simp only at this; linarith [aux ε hε]
  · have hp:0 < ε/(g U+1) := by positivity
    by_cases hh:0 < g S-ε/(g U+1)
    · rcases H (S, ⟨g S-ε/(g U+1), hh⟩) with H | H
      · have := H U
        simp only at this; linarith [aux ε hε]
      · have := H 1
        simp only [g1, h.one g hg] at this; linarith
    · have := mul_le_mul_of_nonneg_right (not_lt.1 hh) hU
      linarith [aux ε hε]
end MulSec
end

/- Q.M65999 -/
section
namespace valSr.M
open Filter Topology Set
/-- 张量度量中d对积的封闭性 -/
def IsPrTrdeg {Y:Type} (d:Y → Y → ℝ) (x y:Y) (r:ℝ) (c:Y):Prop :=
  d x c = r*d x y ∧ d c y = (1-r)*d x y
/-- 要求SelfComm含self及comm -/
structure SelfComm (S: ∀ Y:Type, (Y → Y → ℝ) → Prop):Prop where
  self: ∀ {Y d}, S Y d → ∀ x, d x x = 0
  comm: ∀ {Y d}, S Y d → ∀ x y, d x y = d y x
  triA: ∀ {Y d}, S Y d → ∀ x y z, d x z ≤ d x y+d y z
  pull: ∀ {X Y d}, S Y d → ∀ f:X → Y, S X fun a b => d (f a) (f b)
  scale: ∀ {Y d}, S Y d → ∀ s:ℝ, 0 < s → S Y fun a b => s*d a b
  lim: ∀ {Y ι:Type} {d} (F:Filter ι) [F.NeBot] (e:ι → Y → Y → ℝ), (∀ i, S Y (e i)) →
    (∀ a b, Tendsto (fun i => e i a b) F (𝓝 (d a b))) → S Y d
  addLeMax2: ∀ {Y d}, S Y d → ∀ a c b b' e e', ∃ K:ℝ, ∀ m v:ℕ, v ≤ m → ∃ l:ℝ,
    l*d a c+m*d b e ≤ K+max (l*(d a b+d b b'+d b' c)+m*d b' e+(v+1)*d b b')
      (l*(d a e+d e e'+d e' c)+m*d b e'-v*d e e')
  sat: ∀ {Y d}, S Y d → ∃ (Z:Type) (d':Z → Z → ℝ) (i:Y → Z) (m:Y → Y → ℝ → Z), S Z d' ∧
    (∀ u v, d' (i u) (i v) = d u v) ∧ (∀ x y, ∀ r ∈ Icc (0:ℝ) 1, IsPrTrdeg d' (i x) (i y) r (m x y r)) ∧
    (∀ x y, ∀ r ∈ Icc (0:ℝ) 1, ∀ r' ∈ Icc (0:ℝ) 1, d' (m x y r) (m x y r') ≤ |r-r'| * d x y) ∧
    ∀ x y x' y', ∀ r ∈ Icc (0:ℝ) 1, d' (m x y r) (m x' y' r) ≤ (1-r)*d x x'+r*d y y'
variable {S: ∀ Y:Type, (Y → Y → ℝ) → Prop} (I:SelfComm S) {Y:Type} {d:Y → Y → ℝ}
include I
/-- 线性组合得0≤d x y -/
lemma SelfComm.nonnegativeA (h:S Y d) (x y):0 ≤ d x y := by
  linarith [I.triA h x y x, I.comm h x y, I.self h x]
/-- 反证得2*d b e≤d b' e+d b e' -/
lemma SelfComm.w2A (h:S Y d) {a c b b' e e'} (h1:d a b+d b b'+d b' c = d a c)
    (h2:d a e+d e e'+d e' c = d a c) (h3:d b b' = d e e'):2*d b e ≤ d b' e+d b e' := by
  wlog hw:d b' e ≤ d b e' generalizing b b' e e'
  · have := this h2 h1 h3.symm (by rw [I.comm h e' b, I.comm h e b']; linarith)
    linarith [I.comm h e' b, I.comm h e b', I.comm h b e]
  have t1 := I.triA h b b' e; have t2 := I.triA h b e e'
  rcases (I.nonnegativeA h b b').eq_or_lt with h0 | h0
  · linarith
  obtain ⟨K, hK⟩ := I.addLeMax2 h a c b b' e e'
  rw [h1, h2, ← h3] at hK
  obtain ⟨θ, hθ⟩: ∃ θ, θ = (d b e'-d b' e)/(2*d b b') := ⟨_, rfl⟩
  have valueNeZero_6:0 ≤ θ := hθ ▸ div_nonneg (by linarith) (by linarith)
  have hEMem2:θ ≤ 1 := hθ ▸ (div_le_one (by linarith)).2 (by linarith)
  have hStarE:θ*(2*d b b') = d b e'-d b' e := by rw [hθ]; field_simp
  by_contra hc
  obtain ⟨m, hm⟩ := exists_nat_gt ((2*K+2*d b b')/(2*d b e-(d b' e+d b e')))
  rw [div_lt_iff₀ (by linarith)] at hm
  have m0:(0:ℝ) ≤ m := Nat.cast_nonneg m
  obtain ⟨l, hl⟩ := hK m ⌊θ*m⌋₊ (Nat.floor_le_of_le (by nlinarith))
  have f1 := mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg valueNeZero_6 m0)) h0.le
  have f2 := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (θ*m)).le h0.le
  have f3A := congrArg (· * (m:ℝ)) hStarE
  rcases le_max_iff.1 (sub_le_iff_le_add'.2 hl) with k | k <;> nlinarith
/-- 对n归纳得d c c'=0 -/
lemma SelfComm.toPE (h:S Y d) {x y r c c'} (h1:IsPrTrdeg d x y r c) (h2:IsPrTrdeg d x y r c'):d c c' = 0 := by
  obtain ⟨Z, e, i, m, hZImpl, hi, m1, prodEqMul, -⟩ := I.sat h
  obtain ⟨ρ, hρ⟩: ∃ ρ, ρ = (1-r)*d x y := ⟨_, rfl⟩
  have key: ∀ M:ℕ, 0 < M → d c c'^2 ≤ (ρ/M)^2*(2*M) := by
    intro M hM
    have M0:(0:ℝ) < M := by exact_mod_cast hM
    have isIntegrallyMvP: ∀ j:ℕ, j ≤ M → (j:ℝ)/M ∈ Icc (0:ℝ) 1 := fun j hj =>
      ⟨by positivity, (div_le_one M0).2 (by exact_mod_cast hj)⟩
    have A: ∀ c, IsPrTrdeg d x y r c → ∀ j:ℕ, j ≤ M → e (i y) (m y c (j/M)) = j*(ρ/M) ∧
        e (m y c (j/M)) (i c) = ρ-j*(ρ/M) := fun c hc j hj => by
      have := m1 y c _ (isIntegrallyMvP j hj)
      rw [IsPrTrdeg, hi, I.comm h y c, hc.2, ← hρ] at this
      exact ⟨by rw [this.1]; ring, by rw [this.2]; ring⟩
    have B: ∀ c, IsPrTrdeg d x y r c → ∀ j:ℕ, j+1 ≤ M →
        e (m y c ((j+1:ℕ)/M)) (m y c (j/M)) = ρ/M ∧
        e (i x) (m y c ((j+1:ℕ)/M))+e (m y c ((j+1:ℕ)/M)) (m y c (j/M)) +
          e (m y c (j/M)) (i y) = e (i x) (i y) := fun c hc j hj => by
      have a1 := A c hc j (by omega); have a2 := A c hc _ hj
      have a3 := prodEqMul y c _ (isIntegrallyMvP _ hj) _ (isIntegrallyMvP j (by omega))
      rw [I.comm h y c, hc.2, ← hρ, show ((j+1:ℕ):ℝ)/M-j/M = 1/M by push_cast; ring,
        abs_of_pos (by positivity), one_div_mul_eq_div] at a3
      generalize m y c ((j+1:ℕ)/M) = u at *
      generalize m y c (j/M) = v at *
      have := I.triA hZImpl (i y) v u; have := I.comm hZImpl u v; have := I.triA hZImpl (i x) (i c) u
      have := I.comm hZImpl u (i c); have := I.comm hZImpl v (i y); have := I.triA hZImpl (i x) u (i y)
      have := I.comm hZImpl u (i y); have := hi x c; have := hi x y; have := hc.1
      push_cast at a2
      constructor <;> linarith
    have C: ∀ n a b:ℕ, a+b = n → a ≤ M → b ≤ M →
        e (m y c (a/M)) (m y c' (b/M))^2 ≤ (ρ/M)^2*((a-b)^2+a+b) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
      intro a b hn ha hb
      have n0 := I.nonnegativeA hZImpl (m y c (a/M)) (m y c' (b/M))
      have t := I.triA hZImpl (m y c (a/M)) (i y) (m y c' (b/M))
      rw [I.comm hZImpl _ (i y), (A c h1 a ha).1, (A c' h2 b hb).1] at t
      have t := pow_le_pow_left₀ n0 t 2
      rcases a with _ | a
      · refine t.trans ?_
        simp only [Nat.cast_zero]; nlinarith [mul_nonneg (sq_nonneg (ρ/M)) (Nat.cast_nonneg (α := ℝ) b)]
      rcases b with _ | b
      · refine t.trans ?_
        simp only [Nat.cast_zero]; nlinarith [mul_nonneg (sq_nonneg (ρ/M)) (Nat.cast_nonneg (α := ℝ) (a+1))]
      have w := I.w2A hZImpl (B c h1 a ha).2 (B c' h2 b hb).2 ((B c h1 a ha).1.trans (B c' h2 b hb).1.symm)
      have i1A := ih _ (by omega) a (b+1) rfl (by omega) hb
      have i2A := ih _ (by omega) (a+1) b rfl ha (by omega)
      have w := pow_le_pow_left₀ (by linarith) w 2
      generalize e (m y c ((a+1:ℕ)/M)) (m y c' ((b+1:ℕ)/M)) = f at *
      generalize e (m y c (a/M)) (m y c' ((b+1:ℕ)/M)) = f1 at *
      generalize e (m y c ((a+1:ℕ)/M)) (m y c' (b/M)) = f2 at *
      push_cast at *
      nlinarith [sq_nonneg (f1-f2)]
    have c1 := C _ M M rfl le_rfl le_rfl
    have a1 := (A c h1 M le_rfl).2; have a2 := (A c' h2 M le_rfl).2
    rw [mul_div_cancel₀ _ M0.ne'] at a1 a2
    refine (pow_le_pow_left₀ (I.nonnegativeA h _ _) ?_ 2).trans (c1.trans_eq (by ring))
    generalize m y c (M/M) = u at *
    generalize m y c' (M/M) = v at *
    linarith [hi c c', I.triA hZImpl (i c) u (i c'), I.triA hZImpl u v (i c'), I.comm hZImpl u (i c)]
  by_contra hc
  have p:0 < d c c'^2 := by positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (2*ρ^2/d c c'^2)
  have M0:(0:ℝ) < M := lt_of_le_of_lt (by positivity) hM
  have := key M (by exact_mod_cast M0)
  rw [show (ρ/M)^2*(2*M) = 2*ρ^2/M by field_simp, le_div_iff₀ M0] at this
  rw [div_lt_iff₀ p] at hM
  linarith
/-- 推出d c c'≤(1-r)*d x x'+r*d y y' -/
lemma SelfComm.conv (h:S Y d) {x y x' y' r c c'} (hr:r ∈ Icc (0:ℝ) 1) (h1:IsPrTrdeg d x y r c)
    (h2:IsPrTrdeg d x' y' r c'):d c c' ≤ (1-r)*d x x'+r*d y y' := by
  obtain ⟨Z, e, i, m, hZImpl, hi, m1, -, maxLeMaxRightMap⟩ := I.sat h
  have a1 := I.toPE hZImpl (c := i c) (by simpa only [IsPrTrdeg, hi] using h1) (m1 x y r hr)
  have a2 := I.toPE hZImpl (c' := i c') (m1 x' y' r hr) (by simpa only [IsPrTrdeg, hi] using h2)
  linarith [hi c c', I.triA hZImpl (i c) (m x y r) (i c'), I.triA hZImpl (m x y r) (m x' y' r) (i c'), maxLeMaxRightMap x y x' y' r hr]
/-- 化简得IsPrTrdeg d x x r x -/
lemma SelfComm.selfA (h:S Y d) (x r):IsPrTrdeg d x x r x := by simp [IsPrTrdeg, I.self h]
omit I in
/-- 选取函数g满足Tendsto -/
lemma tendstoGt {ι T:Type} (U:Ultrafilter ι) (f:ι → T → ℝ) (h: ∀ t, ∃ C, ∀ᶠ i in U, |f i t| ≤ C) :
    ∃ g:T → ℝ, ∀ t, Tendsto (fun i => f i t) U (𝓝 (g t)) := by
  have: ∀ t, ∃ g, Tendsto (fun i => f i t) U (𝓝 g) := fun t => by
    obtain ⟨C, hC⟩ := h t
    obtain ⟨g, -, hg⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (U.map fun i => f i t)
      (le_principal_iff.2 (hC.mono fun i hi => abs_le.1 hi))
    exact ⟨g, hg⟩
  exact Classical.axiomOfChoice this
end valSr.M
namespace valSr.M
open Filter Topology Set
variable {S: ∀ Y:Type, (Y → Y → ℝ) → Prop} (I:SelfComm S) {Y:Type} {d:Y → Y → ℝ}
/-- 要求d (γ s) (γ t)=|s-t| -/
def MatZeroLocus (d:Y → Y → ℝ) (γ:ℝ → Y):Prop := ∀ s ∈ Icc (-1:ℝ) 2, ∀ t ∈ Icc (-1:ℝ) 2, d (γ s) (γ t) = |s-t|
/-- 要求存在Y满足各项条件 -/
def LocMes (S: ∀ Y:Type, (Y → Y → ℝ) → Prop) (L:ℝ → ℝ):Prop :=
  ∃ (Y:Type) (d:Y → Y → ℝ) (A:Y) (γ:ℝ → Y), S Y d ∧ MatZeroLocus d γ ∧ ∀ s, L s = d (γ s) A
/-- 要求张量度量中传递S条件 -/
def mat2 (S: ∀ Y:Type, (Y → Y → ℝ) → Prop) (N:ℝ × ℝ → ℝ):Prop :=
  S (ℝ × ℝ) (fun u v => N (u-v)) ∧ (∀ r:ℝ, 0 ≤ r → ∀ v, N (r • v) = r*N v) ∧ N (1, 0) = 1
/-- 构造IsPrTrdeg所需见证 -/
lemma MatZeroLocus.evalLePow {γ} (h:MatZeroLocus d γ) {s t r u} (hs:s ∈ Icc (-1:ℝ) 2) (ht:t ∈ Icc (-1:ℝ) 2) (hr:r ∈ Icc (0:ℝ) 1)
    (hu:u = (1-r)*s+r*t):IsPrTrdeg d (γ s) (γ t) r (γ u) := by
  have:u ∈ Icc (-1:ℝ) 2 := hu ▸ convex_Icc _ _ hs ht (sub_nonneg.2 hr.2) hr.1 (by ring)
  rw [IsPrTrdeg, h _ hs _ this, h _ this _ ht, h _ hs _ ht, show s-u = r*(s-t) by rw [hu]; ring,
    show u-t = (1-r)*(s-t) by rw [hu]; ring, abs_mul, abs_mul, abs_of_nonneg hr.1,
    abs_of_nonneg (sub_nonneg.2 hr.2)]
  exact ⟨rfl, rfl⟩
include I
/-- 改写得L s≤L t+|s-t| -/
lemma LocMes.evalBd {L} (h:LocMes S L) {s t} (hs:s ∈ Icc (-1:ℝ) 2) (ht:t ∈ Icc (-1:ℝ) 2):L s ≤ L t + |s-t| := by
  obtain ⟨Y, d, A, γ, h, g, hL⟩ := h
  rw [hL, hL, ← g s hs t ht, add_comm]; exact I.triA h ..
/-- 化简得ConvexOn ℝ (Icc (-1) 2) L -/
lemma LocMes.convexIcc {L} (h:LocMes S L):ConvexOn ℝ (Icc (-1) 2) L := by
  obtain ⟨Y, d, A, γ, h, g, hL⟩ := h
  refine ⟨convex_Icc _ _, fun s hs t ht a b ha hb hab => ?_⟩
  obtain rfl:a = 1-b := by linarith
  simp only [hL]
  exact I.conv h ⟨hb, by linarith⟩ (g.evalLePow hs ht ⟨hb, by linarith⟩ rfl) (I.selfA h A b)
/-- 选取β满足Tendsto -/
lemma LocMes.tendstoBd {L} (h:LocMes S L): ∃ β, ∀ s, 0 ≤ s →
    Tendsto (fun e => (L (e*s)-L 0)/e) (𝓝[>] 0) (𝓝 (β*s)) := by
  have z:(0:ℝ) ∈ Icc (-1:ℝ) 2 := by norm_num
  have k := MonotoneOn.tendsto_nhdsWithin_Ioo_right (f := fun x => (L x-L 0)/(x-0)) (x := 0) (y := 2)
    ⟨1, by norm_num⟩ (fun x hx y hy hxy => (h.convexIcc I).secant_mono z ⟨by linarith [hx.1], hx.2.le⟩
      ⟨by linarith [hy.1], hy.2.le⟩ hx.1.ne' hy.1.ne' hxy) ⟨-1, by
      rintro _ ⟨x, hx, rfl⟩
      have := h.evalBd I z (t := x) ⟨by linarith [hx.1], hx.2.le⟩
      rw [zero_sub, abs_neg, abs_of_pos hx.1] at this
      beta_reduce; rw [sub_zero, le_div_iff₀ hx.1]; linarith⟩
  generalize sInf (_:Set ℝ) = β at k
  refine ⟨β, fun s hs => ?_⟩
  rcases hs.eq_or_lt with rfl | hs
  · simp
  have:Tendsto (fun e:ℝ => e*s) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨by simpa using (tendsto_id.mul_const s).mono_left (nhdsWithin_le_nhds (a := (0:ℝ))),
      eventually_mem_nhdsWithin.mono fun e he => mul_pos he hs⟩
  refine ((k.comp this).mul_const s).congr fun e => ?_
  simp only [Function.comp, sub_zero]
  rw [← div_div, div_mul_cancel₀ _ hs.ne']
/-- 选取Z满足S -/
lemma SelfComm.exIcc (h:S Y d) (n:ℕ): ∃ (Z:Type) (e:Z → Z → ℝ) (i:Y → Z) (P:ℕ → Z → Prop), S Z e ∧
    (∀ u v, e (i u) (i v) = d u v) ∧ (∀ k x, P k (i x)) ∧ (∀ k x, P k x → P (k+1) x) ∧
    ∀ k < n, ∀ x y r, P k x → P k y → r ∈ Icc (0:ℝ) 1 → ∃ c, P (k+1) c ∧ IsPrTrdeg e x y r c := by
  induction n with
  | zero => exact ⟨Y, d, id, fun _ _ => True, h, by simp⟩
  | succ n ih =>
    obtain ⟨Z, e, i, P, h1, h2, h3, h4, h5⟩ := ih
    obtain ⟨Z', e', j, m, k1A, k2A, k3, -⟩ := I.sat h1
    refine ⟨Z', e', j ∘ i, fun k z => k ≤ n → ∃ x, P k x ∧ j x = z, k1A, fun u v => (k2A ..).trans (h2 ..),
      fun k x _ => ⟨_, h3 k x, rfl⟩, fun k z hz hk => (hz (by omega)).imp fun x hx => ⟨h4 _ _ hx.1, hx.2⟩,
      fun k hk x y r hx hy hr => ?_⟩
    obtain ⟨x, hx', rfl⟩ := hx (by omega)
    obtain ⟨y, hy', rfl⟩ := hy (by omega)
    by_cases hk:k < n
    · obtain ⟨c, c1, c2⟩ := h5 k hk x y r hx' hy' hr
      exact ⟨j c, fun _ => ⟨c, c1, rfl⟩, by simpa only [IsPrTrdeg, k2A] using c2⟩
    · exact ⟨_, fun _ => by omega, k3 x y r hr⟩
/-- 要求存在C使d o (z e)≤e*C -/
def Bd (d:Y → Y → ℝ) (o:Y) (z:ℝ → Y):Prop := ∃ C, ∀ᶠ e in 𝓝[>] (0:ℝ), d o (z e) ≤ e*C
/-- 多项式估算得Bd d o z' -/
lemma Bd.srMap (h:S Y d) {o z z'} (hz:Bd d o z) {g:ℝ → ℝ} {c} (hg:Tendsto g (𝓝[>] 0) (𝓝 c))
    (H: ∀ᶠ e in 𝓝[>] (0:ℝ), d (z e) (z' e) ≤ e*g e):Bd d o z' := by
  obtain ⟨C, hC⟩ := hz
  refine ⟨C+(c+1), ?_⟩
  filter_upwards [hC, H, hg.eventually (gt_mem_nhds (lt_add_one c)), self_mem_nhdsWithin] with e a b c d
  nlinarith [I.triA h o (z e) (z' e), mul_le_mul_of_nonneg_left c.le (le_of_lt d)]
/-- 选取函数w满足S -/
lemma SelfComm.coneA (h:S Y d) (o:Y): ∃ w:{z // Bd d o z} → {z // Bd d o z} → ℝ, S _ w ∧
    (∀ z z' (g:ℝ → ℝ) c, Tendsto g (𝓝[>] 0) (𝓝 c) → (∀ᶠ e in 𝓝[>] (0:ℝ), d (z.1 e) (z'.1 e) ≤ e*g e) → w z z' ≤ c) ∧
    (∀ z z' (g:ℝ → ℝ) c, Tendsto g (𝓝[>] 0) (𝓝 c) → (∀ᶠ e in 𝓝[>] (0:ℝ), e*g e ≤ d (z.1 e) (z'.1 e)) → c ≤ w z z') ∧
    ∀ z z' y y', (∀ᶠ e in 𝓝[>] (0:ℝ), d (z.1 e) (z'.1 e) ≤ d (y.1 e) (y'.1 e)) → w z z' ≤ w y y' ∧
      ∀ r, (∀ᶠ e in 𝓝[>] (0:ℝ), d (z.1 e) (z'.1 e) = r*d (y.1 e) (y'.1 e)) → w z z' = r*w y y' := by
  let U := Ultrafilter.of (𝓝[>] (0:ℝ))
  have hU:(U:Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  obtain ⟨w, hw⟩ := tendstoGt U (fun e (t:{z // Bd d o z} × {z // Bd d o z}) => d (t.1.1 e) (t.2.1 e)/e) fun t => by
    obtain ⟨C, hC⟩ := t.1.2; obtain ⟨C', hC'⟩ := t.2.2
    refine ⟨C+C', Eventually.filter_mono hU ?_⟩
    filter_upwards [hC, hC', self_mem_nhdsWithin] with e a b c
    rw [abs_of_nonneg (div_nonneg (I.nonnegativeA h ..) (le_of_lt c)), div_le_iff₀ c]
    linarith [I.triA h (t.1.1 e) o (t.2.1 e), I.comm h o (t.1.1 e)]
  refine ⟨fun a b => w (a, b), I.lim U (fun e a b => (if 0 < e then e⁻¹ else 1)*d (a.1 e) (b.1 e))
    (fun e => I.scale (I.pull h fun a:{z // Bd d o z} => a.1 e) _ (by split_ifs <;> positivity))
    fun a b => (hw (a, b)).congr' (Eventually.filter_mono hU ?_), fun z z' g c hg H => ?_, fun z z' g c hg H => ?_,
    fun z z' y y' H => ⟨?_, fun r H => ?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin] with e he
    rw [ite_eq_left (show 0 < e from he), div_eq_inv_mul]
  · refine le_of_tendsto_of_tendsto (hw _) (hg.mono_left hU) (Eventually.filter_mono hU ?_)
    filter_upwards [H, self_mem_nhdsWithin] with e a b
    exact (div_le_iff₀' b).2 a
  · refine le_of_tendsto_of_tendsto (hg.mono_left hU) (hw _) (Eventually.filter_mono hU ?_)
    filter_upwards [H, self_mem_nhdsWithin] with e a b
    exact (le_div_iff₀' b).2 a
  · refine le_of_tendsto_of_tendsto (hw _) (hw _) (Eventually.filter_mono hU ?_)
    filter_upwards [H, self_mem_nhdsWithin] with e a b
    exact div_le_div_of_nonneg_right a (le_of_lt b)
  · refine tendsto_nhds_unique_of_eventuallyEq (hw _) ((hw _).const_mul r) (Eventually.filter_mono hU ?_)
    filter_upwards [H] with e a
    rw [a, mul_div_assoc]
/-- 选取函数w满足S -/
lemma LocMes.distBd4 {L} (hL:LocMes S L): ∃ w:ℝ × ℝ → ℝ × ℝ → ℝ, S _ w ∧
    (∀ x y, 0 ≤ x → 0 ≤ y → ∀ r ∈ Icc (0:ℝ) 1, IsPrTrdeg w x y r ((1-r) • x+r • y)) ∧
    (∀ s t t', 0 ≤ s → 0 ≤ t → t ≤ t' → w (s, t) (s, t') = (t'-t)*L 0) ∧
    (∀ s s' t, 0 ≤ s → 0 ≤ s' → 0 ≤ t → w (s, t) (s', t) ≤ |s-s'|) ∧
    (∀ s s', 0 ≤ s → 0 ≤ s' → |s-s'| ≤ w (s, 0) (s', 0)) ∧
    ∀ a ∈ Ico (-1:ℝ) 2, w (1+a, 0) (1, 1) ≤ L a := by
  obtain ⟨β, hβ⟩ := hL.tendstoBd I
  have evalBd := fun s t => hL.evalBd I (s := s) (t := t)
  obtain ⟨ContainsSpecialLinearPtsCondition, d0, A0A, hValuePos_30, h0, g0A, hL⟩ := hL
  obtain ⟨Y, d, i, P, h, hi, p1, p2, p3A⟩ := I.exIcc h0 3
  obtain ⟨γ, A, g, hL, hCone, pAA⟩: ∃ (γ:ℝ → Y) (A:Y), MatZeroLocus d γ ∧ (∀ s, d (γ s) A = L s) ∧ (∀ s, P 0 (γ s)) ∧ ∀ k, P k A :=
    ⟨i ∘ hValuePos_30, i A0A, fun s hs t ht => (hi ..).trans (g0A s hs t ht), fun s => (hi ..).trans (hL s).symm,
      fun _ => p1 .., fun _ => p1 ..⟩
  have:Nonempty Y := ⟨A⟩
  choose! m m1 prodEqMul using p3A
  obtain ⟨w, hw, w1A, w2A, smSym⟩ := I.coneA h (γ 0)
  have t0:Tendsto (fun e:ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have smA: ∀ s, 0 ≤ s → ∀ᶠ e in 𝓝[>] (0:ℝ), e*s ∈ Icc (0:ℝ) 1 := fun s hs => by
    filter_upwards [(t0.mul_const s).eventually (gt_mem_nhds (by simp:0*s < 1)), self_mem_nhdsWithin] with e a b
    exact ⟨mul_nonneg (le_of_lt b) hs, a.le⟩
  have constantCoeffEqAdd: ∀ {x:ℝ}, x ∈ Icc (0:ℝ) 1 → x ∈ Icc (-1:ℝ) 2 := fun h => ⟨by linarith [h.1], by linarith [h.2]⟩
  have hEvalEqBy: ∀ s, 0 ≤ s → Tendsto (fun e => L (e*s)) (𝓝[>] 0) (𝓝 (L 0)) := fun s hs => by
    have := (t0.mul (hβ s hs)).add_const (L 0)
    rw [zero_mul, zero_add] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with e he
    rw [mul_div_cancel₀ _ (ne_of_gt he)]; ring
  have optionLeft2: ∀ s, 0 ≤ s → Bd d (γ 0) fun e => γ (e*s) := fun s hs => ⟨s, (smA s hs).mono fun e he => by
    rw [g _ (by norm_num) _ (constantCoeffEqAdd he), zero_sub, abs_neg, abs_of_nonneg he.1]⟩
  obtain ⟨G, hG⟩: ∃ G:ℝ × ℝ → {z // Bd d (γ 0) z}, ∀ x, 0 ≤ x → ∀ᶠ e in 𝓝[>] (0:ℝ),
      P 1 ((G x).1 e) ∧ IsPrTrdeg d (γ (e*x.1)) A (e*x.2) ((G x).1 e) := by
    refine Classical.axiomOfChoice (r := fun (x:ℝ × ℝ) (z:{z // Bd d (γ 0) z}) => 0 ≤ x → ∀ᶠ e in 𝓝[>] (0:ℝ),
      P 1 (z.1 e) ∧ IsPrTrdeg d (γ (e*x.1)) A (e*x.2) (z.1 e)) fun x => ?_
    by_cases hx:0 ≤ x
    · have k := (smA x.2 hx.2).mono fun e he => And.intro (m1 0 (by omega) _ _ _ (hCone (e*x.1)) (pAA 0) he)
        (prodEqMul 0 (by omega) _ _ _ (hCone (e*x.1)) (pAA 0) he)
      exact ⟨⟨_, (optionLeft2 x.1 hx.1).srMap I h ((hEvalEqBy x.1 hx.1).const_mul x.2) (k.mono fun e he => by
        rw [he.2.1, hL, mul_assoc])⟩, fun _ => k⟩
    · exact ⟨⟨_, optionLeft2 0 le_rfl⟩, fun h => absurd h hx⟩
  have mid: ∀ s t (hs:0 ≤ s), 0 ≤ t → ∀ (z:{z // Bd d (γ 0) z}) (g1 g2:ℝ → ℝ),
      Tendsto g1 (𝓝[>] 0) (𝓝 (t*L 0)) → Tendsto g2 (𝓝[>] 0) (𝓝 (t*L 0)) →
      (∀ᶠ e in 𝓝[>] (0:ℝ), P 2 (z.1 e) ∧ d (γ (e*s)) (z.1 e) ≤ e*g1 e ∧ d (z.1 e) A ≤ L (e*s)-e*g2 e) →
      ∃ y, IsPrTrdeg w ⟨_, optionLeft2 s hs⟩ y (1/2) z ∧ ∀ᶠ e in 𝓝[>] (0:ℝ), IsPrTrdeg d (z.1 e) A (e*t) (y.1 e) := by
    intro s t hs ht z g1 g2 a1 a2 H
    have k := (H.and (smA t ht)).mono fun e he => prodEqMul 2 (by omega) _ _ _ he.1.1 (pAA 2) he.2
    have k1A := ((hEvalEqBy s hs).sub (t0.mul a2)).const_mul t
    have k2A: ∀ᶠ e in 𝓝[>] (0:ℝ), d (z.1 e) (m 2 (z.1 e) A (e*t)) ≤ e*(t*(L (e*s)-e*g2 e)) := by
      filter_upwards [k, H, smA t ht] with e a b c
      rw [a.1, ← mul_assoc]; exact mul_le_mul_of_nonneg_left b.2.2 c.1
    refine ⟨⟨_, z.2.srMap I h k1A k2A⟩, ?_, k⟩
    have b1A := w1A ⟨_, optionLeft2 s hs⟩ z _ _ a1 (H.mono fun _ h => h.2.1)
    have b2A := w1A z ⟨_, z.2.srMap I h k1A k2A⟩ _ _ k1A k2A
    have b3A := w2A ⟨_, optionLeft2 s hs⟩ ⟨_, z.2.srMap I h k1A k2A⟩ _ _ (((hEvalEqBy s hs).const_mul t).add
      (((t0.mul_const t).const_sub 1).mul a2)) (by
      filter_upwards [k, H, smA t ht] with e a b c
      have := I.triA h (γ (e*s)) (m 2 (z.1 e) A (e*t)) A
      rw [a.2, hL] at this
      nlinarith [mul_le_mul_of_nonneg_left b.2.2 (sub_nonneg.2 c.2)])
    have b4A := I.triA hw ⟨_, optionLeft2 s hs⟩ z ⟨_, z.2.srMap I h k1A k2A⟩
    constructor <;> linarith
  have g0A: ∀ s, 0 ≤ s → ∀ᶠ e in 𝓝[>] (0:ℝ), d (γ (e*s)) ((G (s, 0)).1 e) = 0 := fun s hs =>
    (hG (s, 0) ⟨hs, le_rfl⟩).mono fun e he => by simpa using he.2.1
  have existsDifferentiableOnMetric: ∀ x y, 0 ≤ x → 0 ≤ y → ∀ r ∈ Icc (0:ℝ) 1, IsPrTrdeg w (G x) (G y) r (G ((1-r) • x+r • y)) := by
    intro x y hx hy r hr
    obtain ⟨v, hvAux⟩: ∃ v, v = (1-r) • x+r • y := ⟨_, rfl⟩
    have v0:0 ≤ v := hvAux ▸ ⟨add_nonneg (mul_nonneg (sub_nonneg.2 hr.2) hx.1) (mul_nonneg hr.1 hy.1),
      (add_nonneg) (mul_nonneg (sub_nonneg.2 hr.2) hx.2) (mul_nonneg hr.1 hy.2)⟩
    have v1:v.1 = (1-r)*x.1+r*y.1 := by simp [hvAux]
    have v2:v.2 = (1-r)*x.2+r*y.2 := by simp [hvAux]
    rw [← hvAux]
    have k := ((hG x hx).and (hG y hy)).mono fun e he => And.intro (m1 1 (by omega) _ _ _ he.1.1 he.2.1 hr)
      (prodEqMul 1 (by omega) _ _ _ he.1.1 he.2.1 hr)
    have k1A := (((hEvalEqBy _ hx.1).const_mul x.2).const_mul (1-r)).add (((hEvalEqBy _ hy.1).const_mul y.2).const_mul r)
    rw [show (1-r)*(x.2*L 0)+r*(y.2*L 0) = v.2*L 0 by rw [v2]; ring] at k1A
    have k2A: ∀ᶠ e in 𝓝[>] (0:ℝ), d (γ (e*v.1)) (m 1 ((G x).1 e) ((G y).1 e) r) ≤
        e*((1-r)*(x.2*L (e*x.1))+r*(y.2*L (e*y.1))) := by
      filter_upwards [k, hG x hx, hG y hy, smA _ hx.1, smA _ hy.1] with e a b c b' c'
      refine (I.conv h hr (g.evalLePow (constantCoeffEqAdd b') (constantCoeffEqAdd c') hr (by rw [v1]; ring)) a.2).trans_eq ?_
      rw [b.2.1, c.2.1, hL, hL]; ring
    have k3 := k1A.add ((hβ _ v0.1).sub (((hβ _ hx.1).const_mul (1-r)).add ((hβ _ hy.1).const_mul r)))
    rw [show v.2*L 0+(β*v.1-((1-r)*(β*x.1)+r*(β*y.1))) = v.2*L 0 by rw [v1]; ring] at k3
    obtain ⟨u, hu⟩: ∃ u:{z // Bd d (γ 0) z}, ∀ e, m 1 ((G x).1 e) ((G y).1 e) r = u.1 e :=
      ⟨⟨_, (optionLeft2 _ v0.1).srMap I h k1A k2A⟩, fun _ => rfl⟩
    simp only [hu] at k k2A
    obtain ⟨y1A, a1, a2⟩ := mid _ _ v0.1 v0.2 u _ _ k1A k3 (by
      filter_upwards [k, k2A, hG x hx, hG y hy, self_mem_nhdsWithin] with e a a' b c e0
      refine ⟨a.1, a', (I.conv h hr a.2 (I.selfA h A r)).trans_eq ?_⟩
      have:e ≠ 0 := ne_of_gt e0
      rw [b.2.2, c.2.2, hL, hL]; field_simp; ring)
    obtain ⟨y2, b1A, b2A⟩ := mid _ _ v0.1 v0.2 (G v) _ _ ((hEvalEqBy _ v0.1).const_mul v.2) ((hEvalEqBy _ v0.1).const_mul v.2)
      ((hG v v0).mono fun e he => ⟨p2 _ _ he.1, by rw [he.2.1, hL, mul_assoc], by rw [he.2.2, hL]; linarith⟩)
    have c1 := I.conv hw (by norm_num) a1 b1A
    have c2 := (smSym y1A y2 u (G v) (by
      filter_upwards [a2, b2A, smA _ v0.2] with e a b c
      have := I.conv h c a b
      rw [I.self h] at this
      nlinarith [mul_nonneg c.1 (I.nonnegativeA h (u.1 e) ((G v).1 e))])).1
    rw [I.self hw] at c1
    have c3A := (smSym (G x) u (G x) (G y) (k.mono fun e he => he.2.1.trans_le
      (mul_le_of_le_one_left (I.nonnegativeA h ..) hr.2))).2 _ (k.mono fun e he => he.2.1)
    have ofNatH := (smSym u (G y) (G x) (G y) (k.mono fun e he => he.2.2.trans_le
      (mul_le_of_le_one_left (I.nonnegativeA h ..) (by linarith [hr.1])))).2 _ (k.mono fun e he => he.2.2)
    have := I.triA hw (G x) u (G v); have := I.triA hw (G v) u (G y); have := I.comm hw u (G v)
    have := I.triA hw (G x) (G v) (G y)
    constructor <;> linarith
  have eval18: ∀ s t, 0 ≤ s → 0 ≤ t → w (G (s, 0)) (G (s, t)) = t*L 0 := fun s t hs ht => by
    have k: ∀ᶠ e in 𝓝[>] (0:ℝ), d ((G (s, 0)).1 e) ((G (s, t)).1 e) = e*(t*L (e*s)) := by
      filter_upwards [g0A s hs, hG (s, t) ⟨hs, ht⟩] with e a b
      have := b.2.1
      rw [hL] at this
      linarith [I.triA h ((G (s, 0)).1 e) (γ (e*s)) ((G (s, t)).1 e), I.comm h (γ (e*s)) ((G (s, 0)).1 e),
        I.triA h (γ (e*s)) ((G (s, 0)).1 e) ((G (s, t)).1 e)]
    exact le_antisymm (w1A _ _ _ _ ((hEvalEqBy s hs).const_mul t) (k.mono fun _ => le_of_eq))
      (w2A _ _ _ _ ((hEvalEqBy s hs).const_mul t) (k.mono fun _ => ge_of_eq))
  refine ⟨_, I.pull hw G, existsDifferentiableOnMetric, fun s t t' hs ht ht' => ?_, fun s s' t hs hs' ht => ?_, fun s s' hs hs' => ?_,
    fun a ha => ?_⟩
  · rcases ht'.eq_or_lt with rfl | k
    · simp [I.self hw]
    have p:0 < t' := by linarith
    have := (existsDifferentiableOnMetric (s, 0) (s, t') ⟨hs, le_rfl⟩ ⟨hs, p.le⟩ (t/t') ⟨by positivity, (div_le_one p).2 ht'⟩).2
    rw [eval18 s t' hs p.le, show (1-t/t') • (s, (0:ℝ))+(t/t') • (s, t') = (s, t) by
      ext <;> simp [p.ne']; ring] at this
    rw [this]; field_simp
  · refine w1A _ _ _ _ tendsto_const_nhds ?_
    filter_upwards [hG (s, t) ⟨hs, ht⟩, hG (s', t) ⟨hs', ht⟩, smA s hs, smA s' hs', smA t ht, self_mem_nhdsWithin]
      with e a b c c' k e0
    have := I.conv h k a.2 b.2
    rw [I.self h, g _ (constantCoeffEqAdd c) _ (constantCoeffEqAdd c'), ← mul_sub, abs_mul, abs_of_pos e0] at this
    nlinarith [mul_nonneg k.1 (mul_nonneg (le_of_lt e0) (abs_nonneg (s-s')))]
  · refine w2A _ _ _ _ tendsto_const_nhds ?_
    filter_upwards [g0A s hs, g0A s' hs', smA s hs, smA s' hs', self_mem_nhdsWithin] with e a b c c' e0
    have := g _ (constantCoeffEqAdd c) _ (constantCoeffEqAdd c')
    rw [← mul_sub, abs_mul, abs_of_pos e0] at this
    linarith [I.triA h (γ (e*s)) ((G (s, 0)).1 e) (γ (e*s')), I.comm h (γ (e*s')) ((G (s', 0)).1 e),
      I.triA h ((G (s, 0)).1 e) ((G (s', 0)).1 e) (γ (e*s'))]
  · refine w1A _ _ _ _ (by simpa using t0.const_add (L a)) ?_
    filter_upwards [g0A (1+a) (by linarith [ha.1]), hG (1, 1) ⟨zero_le_one, zero_le_one⟩, smA 1 zero_le_one,
      t0.eventually (gt_mem_nhds (sub_pos.2 ha.2))] with e a1 b c k
    simp only [mul_one] at b c
    have m:e+a ∈ Icc (-1:ℝ) 2 := ⟨by linarith [c.1, ha.1], by linarith⟩
    have k1A := I.conv h c (g.evalLePow (u := e*(1+a)) (constantCoeffEqAdd c) m c (by ring)) b.2
    have k2A := evalBd _ _ m ⟨ha.1, ha.2.le⟩
    rw [add_sub_cancel_right, abs_of_nonneg c.1] at k2A
    rw [I.self h, hL] at k1A
    linarith [I.triA h ((G (1+a, 0)).1 e) (γ (e*(1+a))) ((G (1, 1)).1 e),
      I.comm h (γ (e*(1+a))) ((G (1+a, 0)).1 e), mul_le_mul_of_nonneg_left k2A c.1]
/-- 选取N满足mat2 -/
lemma LocMes.flat {L} (hL:LocMes S L): ∃ N, mat2 S N ∧ N (0, -1) = L 0 ∧ ∀ a ∈ Ico (-1:ℝ) 2, N (a, -1) ≤ L a := by
  obtain ⟨w, h, existsDifferentiableOnMetric, eval18, aMemB, valueEqZero_322, top⟩ := hL.distBd4 I
  have valLePow: ∀ x y, 0 ≤ x → 0 ≤ y → w x y ≤ |x.1-y.1| + |x.2-y.2| * L 0 := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ hx hy
    refine (I.triA h _ (s', t) _).trans (add_le_add (aMemB _ _ _ hx.1 hy.1 hx.2) (le_of_eq ?_))
    rcases le_total t t' with k | k
    · rw [eval18 _ _ _ hy.1 hx.2 k, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 k)]
    · rw [I.comm h, eval18 _ _ _ hy.1 hy.2 k, abs_of_nonneg (sub_nonneg.2 k)]
  have t0:Tendsto (fun e:ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have smA: ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r ∈ Icc (0:ℝ) 1 := by
    filter_upwards [t0.eventually (gt_mem_nhds zero_lt_one), self_mem_nhdsWithin] with e a b
    exact ⟨b, le_of_lt b, a.le⟩
  have signE: ∀ x z:ℝ × ℝ, 0 ≤ x → 0 ≤ z → ∀ r:ℝ, 0 < r ∧ r ∈ Icc (0:ℝ) 1 →
      0 ≤ x+r⁻¹ • z ∧ IsPrTrdeg w x (x+r⁻¹ • z) r (x+z) := fun x z hx hz r hr => by
    have k:0 ≤ x+r⁻¹ • z := ⟨add_nonneg hx.1 (mul_nonneg (inv_pos.2 hr.1).le hz.1),
      (add_nonneg) hx.2 (mul_nonneg (inv_pos.2 hr.1).le hz.2)⟩
    have := existsDifferentiableOnMetric _ _ hx k r hr.2
    rw [smul_add, smul_inv_smul₀ hr.1.ne', ← add_assoc, ← add_smul, sub_add_cancel, one_smul] at this
    exact ⟨k, this⟩
  have mono: ∀ x y z, 0 ≤ x → 0 ≤ y → 0 ≤ z → w (x+z) (y+z) ≤ w x y := fun x y z hx hy hz => by
    have := ((t0.const_sub 1).mul_const (w x y)).add (t0.mul_const (|x.1-y.1| + |x.2-y.2| * L 0))
    simp only [sub_zero, one_mul, zero_mul, add_zero] at this
    refine ge_of_tendsto this (smA.mono fun r hr => ?_)
    refine (I.conv h hr.2 (signE x z hx hz r hr).2 (signE y z hy hz r hr).2).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left ?_ hr.1.le) _)
    simpa using valLePow _ _ (signE x z hx hz r hr).1 (signE y z hy hz r hr).1
  let N:ℝ × ℝ → ℝ := fun v => sInf {c | ∃ x, 0 ≤ x ∧ 0 ≤ v+x ∧ w (v+x) x = c}
  have submoduleMatrix: ∀ v x, 0 ≤ x → 0 ≤ v+x → N v ≤ w (v+x) x := fun v x a b =>
    csInf_le ⟨0, by rintro _ ⟨x, -, -, rfl⟩; exact I.nonnegativeA h ..⟩ ⟨x, a, b, rfl⟩
  have ev: ∀ x:ℝ × ℝ, ∀ᶠ z in atTop, 0 ≤ x+z := fun x =>
    (eventually_ge_atTop (-x)).mono fun z hz => ⟨neg_le_iff_add_nonneg'.1 hz.1, neg_le_iff_add_nonneg'.1 hz.2⟩
  have N2: ∀ u v, Tendsto (fun z => w (u+z) (v+z)) atTop (𝓝 (N (u-v))) := fun u v => by
    refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
    · filter_upwards [ev u, ev v] with z a b
      have := submoduleMatrix (u-v) (v+z) b
      rw [show u-v+(v+z) = u+z by abel] at this; linarith [this a]
    · obtain ⟨x, hx⟩ := ((ev 0).and (ev (u-v))).exists
      obtain ⟨_, ⟨x, a, b, rfl⟩, k⟩ := exists_lt_of_csInf_lt (by exact ⟨_, x, by simpa using hx.1, hx.2, rfl⟩) hc
      filter_upwards [ev (v-x)] with z hz
      have := mono _ _ _ b a hz
      rw [show u-v+x+(v-x+z) = u+z by abel, show x+(v-x+z) = v+z by abel] at this
      linarith
  have onePt2: ∀ v c, (∀ z, 0 ≤ z → 0 ≤ v+z → w (v+z) z = c) → N v = c := fun v c H => by
    have := N2 v 0
    rw [sub_zero] at this
    refine tendsto_nhds_unique_of_eventuallyEq this tendsto_const_nhds ?_
    filter_upwards [ev 0, ev v] with z a b
    rw [zero_add] at *; exact H z a b
  have AlgebraicIsCM2: ∀ r ∈ Icc (0:ℝ) 1, ∀ v, N (r • v) = r*N v := fun r hr v => by
    have a := N2 (r • v) 0; have b := (N2 v 0).const_mul r
    rw [sub_zero] at a b
    refine tendsto_nhds_unique_of_eventuallyEq a b ?_
    filter_upwards [ev 0, ev v] with z a b
    rw [zero_add] at *
    rw [I.comm h, I.comm h (v+z), ← (existsDifferentiableOnMetric _ _ a b r hr).1]
    congr 1; module
  refine ⟨N, ⟨I.lim atTop _ (fun z => I.pull h (· + z)) N2, fun r hr v => ?_, onePt2 _ _ ?_⟩, onePt2 _ _ ?_, fun a ha => ?_⟩
  · rcases le_total r 1 with k | k
    · exact AlgebraicIsCM2 r ⟨hr, k⟩ v
    · have p:0 < r := by linarith
      have := AlgebraicIsCM2 r⁻¹ ⟨by positivity, inv_le_one_of_one_le₀ k⟩ (r • v)
      rw [inv_smul_smul₀ p.ne'] at this
      rw [this]; field_simp
  · rintro ⟨s, t⟩ a b
    refine le_antisymm (by simpa using valLePow _ _ b a) ?_
    have := (t0.mul_const (2*t*L 0)).const_sub 1
    rw [zero_mul, sub_zero] at this
    refine le_of_tendsto this (smA.mono fun r hr => ?_)
    obtain ⟨k1A, k2A, -⟩ := signE (s, t) (1, 0) a ⟨zero_le_one, le_rfl⟩ r hr
    rw [I.comm h, add_comm, k2A]
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, mul_zero, add_zero] at k1A ⊢
    have e1 := valueEqZero_322 s (s+r⁻¹) a.1 k1A.1
    rw [sub_add_cancel_left, abs_neg, abs_of_pos (inv_pos.2 hr.1)] at e1
    have:r⁻¹-2*t*L 0 ≤ w (s, t) (s+r⁻¹, t) := by
      linarith [eval18 s 0 t a.1 le_rfl a.2, eval18 _ 0 t k1A.1 le_rfl a.2, I.triA h (s, 0) (s, t) (s+r⁻¹, 0),
        I.triA h (s, t) (s+r⁻¹, t) (s+r⁻¹, 0), I.comm h (s+r⁻¹, t) (s+r⁻¹, 0)]
    have := mul_le_mul_of_nonneg_left this hr.1.le
    rwa [mul_sub, mul_inv_cancel₀ hr.1.ne'] at this
  · rintro ⟨s, t⟩ a b
    simpa using eval18 s (-1+t) t a.1 b.2 (by linarith)
  · refine (submoduleMatrix _ (1, 1) ⟨zero_le_one, zero_le_one⟩ ⟨by simp; linarith [ha.1], by simp⟩).trans ?_
    simpa [add_comm] using top a ha
end valSr.M
end

/- Q.M94296 -/
section
namespace WVD
variable {σ R:Type*} [CommSemiring R]
/-- 按定义证系数为零 -/
theorem hahnEqPS (m:σ →₀ ℕ):(0:MvPolynomial σ R).coeff m = 0 := rfl
/-- 改写得P.coeff a=Q.coeff a -/
theorem coeff35 (a:σ →₀ ℕ) {P Q:MvPolynomial σ R} (h:P = Q):P.coeff a = Q.coeff a := by rw [h]
end WVD
end

/- Q.M32042 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal
/-- 要求限制支撑项的权重上界 -/
def PolyH {σ R:Type*} [CommSemiring R] (w:σ → ℕ) (N:ℕ) (P:MvPolynomial σ R):Prop :=
  ∀ a ∈ P.support, Finsupp.weight w a ≤ N
/-- 要求限制支撑项的权重下界 -/
def SuppFinsupp {σ R:Type*} [CommSemiring R] (w:σ → ℕ) (s:ℕ) (P:MvPolynomial σ R):Prop :=
  ∀ a ∈ P.support, s ≤ Finsupp.weight w a
/-- MulSubgroups含F及one -/
structure MulSubgroups (S:Type*) [CommRing S] where
  F:ℤ → AddSubgroup S
  one:(1:S) ∈ F 0
  mul: ∀ {x y:ℤ} {a b:S}, a ∈ F x → b ∈ F y → a*b ∈ F (x+y)
/-- 取V为Fin n×ℕ -/
abbrev V (n:ℕ) := Fin n × ℕ
/-- 取dep15为p^v.2 -/
def dep15 (p:ℕ) {n:ℕ} (v:V n):ℕ := p^v.2
/-- 取wittVec52为v.2*n+v.1 -/
def wittVec52 {n:ℕ} (v:V n):ℕ := v.2*n+v.1
section Witt
variable (p:ℕ) [Fact p.Prime] {n:ℕ}
/-- 要求a.coeff j属于Φ.F -/
def AnalyticAtH {p:ℕ} {S:Type*} [CommRing S] (Φ:MulSubgroups S) (γ:ℤ) (m:ℕ) (a:WittVector p S):Prop :=
  ∀ j ≤ m, a.coeff j ∈ Φ.F (γ*(p:ℤ)^j)
/-- 要求a.coeff j属于Φ.F -/
def Coeff3 {p:ℕ} {S:Type*} [CommRing S] (Φ:MulSubgroups S) (γ:ℤ) (m:ℕ) (a:WittVector p S):Prop :=
  ∀ j ≤ m, a.coeff j ∈ Φ.F ((γ+j)*(p:ℤ)^j)
/-- 由WittVector.mk构造aevalId -/
def aevalId (R:Type*) [CommRing R] (i:Fin n):WittVector p (MvPolynomial (V n) R) :=
  WittVector.mk p fun j => X (i, j)
/-- 将(z v.1).coeff v.2代入aeval -/
def ev {p:ℕ} (k:Type*) [CommRing k] {S:Type*} [CommRing S] [Algebra k S]
    (z:Fin n → WittVector p S):MvPolynomial (V n) k →ₐ[k] S :=
  aeval fun v => (z v.1).coeff v.2
/-- 用映射定义coeffEqSupp -/
def coeffEqSupp (k:Type*) [CommRing k] (S:Type*) [CommRing S] [Algebra k S] :
    WittVector p k →+* WittVector p S := WittVector.map (algebraMap k S)
/-- 用mulVec定义arActA -/
def arActA {p:ℕ} [Fact p.Prime] {k:Type*} [CommRing k] {S:Type*} [CommRing S] [Algebra k S]
    (B:Matrix (Fin n) (Fin n) (WittVector p k)) (z:Fin n → WittVector p S) :
    Fin n → WittVector p S := (B.map (coeffEqSupp p k S)).mulVec z
/-- 由WittVector.mk构造wittVec7 -/
def wittVec7 {S:Type*} [CommRing S] (y:ℕ → S):WittVector p S :=
  WittVector.mk p fun j => if j = 0 then 1 else y j
/-- 用和定义trans -/
def trans {p:ℕ} [Fact p.Prime] {k:Type*} [CommRing k] (z:Fin n → WittVector p k) :
    MvPolynomial (V n) k →ₐ[k] MvPolynomial (V n) k :=
  ev k fun i => coeffEqSupp p k _ (z i)+aevalId p k i
/-- 用和定义shift -/
def shift (k:Type*) [CommRing k] (i:Fin n) :
    MvPolynomial (V n) k →ₐ[k] (MvPolynomial (V n) k)[X] :=
  ev k fun i' => WittVector.map Polynomial.C (aevalId p k i') +
    if i' = i then WittVector.teichmuller p Polynomial.X else 0
end Witt
section Abstract
variable {σ α k:Type*} [CommRing k]
/-- 要求τ (X v)-X v属于supported -/
def ConstSaturation (rk:σ → ℕ) (τ:MvPolynomial σ k →ₐ[k] MvPolynomial σ k):Prop :=
  ∀ v, τ (X v)-X v ∈ supported k {u | rk u < rk v}
/-- 要求LocSm2含iEqJ及zero -/
structure LocSm2 (w rk:σ → ℕ) (T:α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]):Prop where
  hValuePos_10: ∀ v, 0 < w v
  iEqJ:Function.Injective rk
  zero: ∀ i P, (T i P).coeff 0 = P
  hom: ∀ i v a, ∀ c ∈ ((T i (X v)).coeff a).support, Finsupp.weight w c+a = w v
  supp: ∀ i v a, (T i (X v)).coeff a ∈ supported k {u | rk u ≤ rk v}
  ker: ∀ F, Irreducible F → ∃ i, (T i F).coeff 1 ≠ 0
/-- 将τ化为系数 -/
def TopConst (T:α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X])
    (τ:MvPolynomial σ k →ₐ[k] MvPolynomial σ k):Prop :=
  ∀ i P a, τ ((T i P).coeff a) = (T i (τ P)).coeff a
end Abstract
section Count
end Count
end WVD
end
end

/- Q.M15210 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal
namespace MatZeroLocus
/-- 用和式控制积 -/
theorem powLeRange3 (t:ℝ) (h0:0 ≤ t) (h1:t ≤ 1) (β:ℕ) :
    (β:ℝ)*t^β ≤ ∑ i ∈ Finset.range β, t^i := by
  have: ∀ i ∈ Finset.range β, t^β ≤ t^i := fun i hi =>
    pow_le_pow_of_le_one h0 h1 (Finset.mem_range.1 hi).le
  have h := Finset.card_nsmul_le_sum _ _ _ this
  simpa [nsmul_eq_mul] using h
/-- 由nsmul_eq_mul推得rangeBd53 -/
theorem rangeBd53 (t:ℝ) (h0:0 ≤ t) (h1:t ≤ 1) {α β:ℕ} (h:β ≤ α) :
    (β:ℝ) * ∑ i ∈ Finset.range α, t^i ≤ α * ∑ i ∈ Finset.range β, t^i := by
  rw [← Finset.sum_range_add_sum_Ico _ h]
  have hI: ∑ i ∈ Finset.Ico β α, t^i ≤ ((α:ℝ)-β)*t^β := by
    have: ∀ i ∈ Finset.Ico β α, t^i ≤ t^β := fun i hi =>
      pow_le_pow_of_le_one h0 h1 (Finset.mem_Ico.1 hi).1
    have h2 := Finset.sum_le_card_nsmul _ _ _ this
    simpa [nsmul_eq_mul, Nat.cast_sub h] using h2
  have hg := powLeRange3 t h0 h1 β
  have hb:(0:ℝ) ≤ β := Nat.cast_nonneg _
  have hab:(β:ℝ) ≤ α := by exact_mod_cast h
  nlinarith [mul_le_mul_of_nonneg_left hI hb, mul_le_mul_of_nonneg_left hg (sub_nonneg.2 hab)]
/-- 用α*(1-t^β)控制积 -/
theorem addBd102 (t:ℝ) (h0:0 ≤ t) (h1:t ≤ 1) {α β:ℕ} (h:β ≤ α) :
    (β:ℝ)*(1-t^α) ≤ α*(1-t^β) := by
  rw [← mul_neg_geom_sum, ← mul_neg_geom_sum]
  have := rangeBd53 t h0 h1 h
  have h2:0 ≤ 1-t := by linarith
  nlinarith [mul_le_mul_of_nonneg_left this h2]
/-- 把逆元化为实数嵌入 -/
theorem powEqReal2 {x:ℝ≥0∞} (hx:x < 1) {k:ℕ} (hk:0 < k) :
    (1-x^k)⁻¹ = ENNReal.ofReal ((1-x.toReal^k)⁻¹) := by
  have hxt:x ≠ ⊤ := (hx.trans ENNReal.one_lt_top).ne
  have ht0Aux:0 ≤ x.toReal := ENNReal.toReal_nonneg
  have ht1Aux:x.toReal < 1 := by
    rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_lt_toReal hxt ENNReal.one_ne_top).2 hx
  have hp:x.toReal^k < 1 := pow_lt_one₀ ht0Aux ht1Aux hk.ne'
  rw [ENNReal.ofReal_inv_of_pos (by linarith), ENNReal.ofReal_sub _ (by positivity),
    ENNReal.ofReal_one, ENNReal.ofReal_pow ht0Aux, ENNReal.ofReal_toReal hxt]
/-- 改写得x.toReal<1 -/
theorem toRealLtOne {x:ℝ≥0∞} (hx:x < 1):x.toReal < 1 := by
  have hxt:x ≠ ⊤ := (hx.trans ENNReal.one_lt_top).ne
  rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_lt_toReal hxt ENNReal.one_ne_top).2 hx
end MatZeroLocus
open MatZeroLocus
/-- 以乘α的积约束逆元 -/
theorem powBd158 {x:ℝ≥0∞} (hx:x < 1) {α β:ℕ} (hβ:0 < β) (h:β ≤ α) :
    (β:ℝ≥0∞)*(1-x^β)⁻¹ ≤ α*(1-x^α)⁻¹ := by
  have ht0Aux:0 ≤ x.toReal := ENNReal.toReal_nonneg
  have ht1Aux := toRealLtOne hx
  rw [powEqReal2 hx hβ, powEqReal2 hx (lt_of_lt_of_le hβ h), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_natCast (α:ℕ), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hb:0 < 1-x.toReal^β := by have := pow_lt_one₀ ht0Aux ht1Aux hβ.ne'; linarith
  have ha:0 < 1-x.toReal^α := by
    have := pow_lt_one₀ ht0Aux ht1Aux (lt_of_lt_of_le hβ h).ne'; linarith
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hb ha]
  exact addBd102 _ ht0Aux ht1Aux.le h
end WVD
end
end

/- P.M65920 -/
section
section
namespace ExpBd
open MvPolynomial
section Pow
variable {K A:Type} [CommRing K] [CommRing A] [Algebra K A] {S S' W Z:Submodule K A}
/-- 归纳时用并控制(S ⊔ S')的幂 -/
theorem powBd776 (h:S ≤ W) (h':S' ≤ W) (a b:ℕ) :
    (S ⊔ S')^(a+b) ≤ S^a*W^b ⊔ S'^b*W^a := by
  induction a generalizing b with
  | zero => simpa using le_sup_of_le_left (pow_le_pow_left' (sup_le h h') b)
  | succ a iha =>
    induction b with
    | zero => simpa using le_sup_of_le_right (pow_le_pow_left' (sup_le h h') (a+1))
    | succ b ihb =>
      rw [← add_assoc, pow_succ', Submodule.sup_mul]
      refine sup_le ?_ ?_
      · grw [show a+1+b = a+(b+1) by omega, iha, Submodule.mul_sup]
        exact sup_le_sup (le_of_eq (by ring)) ((mul_le_mul' h le_rfl).trans_eq (by ring))
      · grw [ihb, Submodule.mul_sup]
        exact sup_le_sup ((mul_le_mul' h' le_rfl).trans_eq (by ring)) (le_of_eq (by ring))
/-- 推出∏a,P a∈S^m -/
theorem prodPow {m:ℕ} {P:Fin m → A} (h: ∀ a, P a ∈ S): ∏ a, P a ∈ S^m :=
  Submodule.pow_subset_pow (M := S) <| Set.mem_pow.2 ⟨fun a => ⟨P a, h a⟩, List.prod_ofFn⟩
/-- 化简得S^m≤Z -/
theorem powLeZ2 {m:ℕ} (h: ∀ P:Fin m → A, (∀ a, P a ∈ S) → ∏ a, P a ∈ Z) :
    S^m ≤ Z := by
  rw [Submodule.pow_eq_span_pow_set, Submodule.span_le]
  intro x hx
  obtain ⟨P, rfl⟩ := Set.mem_pow.1 hx
  simpa [List.prod_ofFn] using h (fun a => P a) fun a => (P a).2
end Pow
/-- 改写得ψ B∈Z -/
theorem zMem22 {K σ A:Type} [Field K] [CommRing A] [Algebra K A]
    (ψ:MvPolynomial σ K →ₐ[K] A) {Z:Submodule K A} {B:MvPolynomial σ K}
    (h: ∀ a ∈ B.support, ψ (monomial a 1) ∈ Z):ψ B ∈ Z := by
  rw [B.as_sum, map_sum]
  refine Z.sum_mem fun a ha => ?_
  rw [← mul_one (B.coeff a), ← smul_eq_mul, ← smul_monomial, map_smul]
  exact Z.smul_mem _ (h a ha)
end ExpBd
end
end
