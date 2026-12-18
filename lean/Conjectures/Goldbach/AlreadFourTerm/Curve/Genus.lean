import Conjectures.Goldbach.AlreadFourTerm.Curve.TraceDuality

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/-! 对偶基给出正则微分的维数公式。将它用于二次覆盖，由平方自由多项式的次数计算亏格。 -/

/- P.M12838 · CurveFunctionFields.BasisDerivation -/
section
noncomputable section
namespace Corollaries.Curves
namespace w260052
open Module Polynomial IntermediateField
variable {k K : Type} [Field k] [Field K] [Algebra k K]
/- 逐一取迹消去系数，证明迹对偶向量线性无关。 -/
theorem dualIndependent (𝓑 : v354052 k K) : LinearIndependent k⟮𝓑.t⟯ 𝓑.dual := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrArg (fun x => Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω i * x)) hg
  simpa [Finset.mul_sum, mul_smul_comm, 𝓑.w075722] using h
/- 由线性无关及维数相等得到迹对偶基。 -/
def dualBasis (𝓑 : v354052 k K) : Basis (Fin (𝓑.m + 1)) k⟮𝓑.t⟯ K :=
  haveI : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  basisOfLinearIndependentOfCardEqFinrank (dualIndependent 𝓑) (by rw [finrank_eq_card_basis 𝓑.ω])
/- 把任意函数展开为以迹为坐标的对偶基线性组合。 -/
theorem traceExpansion (𝓑 : v354052 k K) (s : K) :
    ∑ l, Algebra.trace k⟮𝓑.t⟯ K (s * 𝓑.ω l) • 𝓑.dual l = s := by
  have hb : ∀ l, dualBasis 𝓑 l = 𝓑.dual l := fun l => by simp [dualBasis]
  have h : ∀ l, Algebra.trace k⟮𝓑.t⟯ K (s * 𝓑.ω l) = (dualBasis 𝓑).repr s l := by
    intro l
    conv_lhs => rw [← (dualBasis 𝓑).sum_repr s]
    simp [hb, Finset.sum_mul, mul_comm (𝓑.dual _) (𝓑.ω l), 𝓑.w075722]
  simp_rw [h, ← hb]
  exact (dualBasis 𝓑).sum_repr s
/- 对乘法封闭的有限生成模应用整性判据。 -/
theorem integralOfSpan (R : Subalgebra k K) {n : ℕ} (f : Fin (n + 1) → K) (h0 : f 0 = 1)
    (hmul : ∀ i j, f i * f j ∈ Submodule.span R (Set.range f)) (l : Fin (n + 1)) : IsIntegral R (f l) := by
  let M : Submodule R K := Submodule.span R (Set.range f)
  have hM : ∀ x y, x ∈ M → y ∈ M → x * y ∈ M := by
    intro x y hx hy
    have : M * M ≤ M := by
      rw [Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact hmul i j
    exact this (Submodule.mul_mem_mul hx hy)
  have h1 : (1 : K) ∈ M := h0 ▸ Submodule.subset_span ⟨0, rfl⟩
  exact IsIntegral.of_mem_of_fg (M.toSubalgebra h1 hM) (by simpa using Submodule.fg_span (Set.finite_range f))
    _ (Submodule.subset_span ⟨l, rfl⟩)
/- 从整基的乘法表推出各向量在参数多项式环上整。 -/
theorem basisIntegral (𝓑 : v354052 k K) (l : Fin (𝓑.m + 1)) : IsIntegral (Algebra.adjoin k {𝓑.t}) (𝓑.ω l) := by
  refine integralOfSpan _ 𝓑.ω 𝓑.w692732 (fun i j => ?_) l
  rw [𝓑.mul_eq]
  refine Submodule.sum_mem _ fun a _ => ?_
  have : aeval 𝓑.t (𝓑.table i j a) * 𝓑.ω a =
      (⟨_, aeval_mem_adjoin_singleton k 𝓑.t⟩ : Algebra.adjoin k {𝓑.t}) • 𝓑.ω a := rfl
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
/- 用反向多项式把次数受控的商写成逆参数的多项式。 -/
theorem reverseMonomial {t : K} (ht : t ≠ 0) {p : k[X]} {e n : ℕ} (h : p.natDegree + e ≤ n) :
    aeval t p * t ^ e / t ^ n ∈ Algebra.adjoin k {t⁻¹} := by
  rw [aeval_eq_sum_range, Finset.sum_mul, Finset.sum_div]
  refine Subalgebra.sum_mem _ fun i hi => ?_
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (show i + e ≤ n by have := Finset.mem_range.1 hi; omega)
  have : p.coeff i • t ^ i * t ^ e / t ^ (i + e + c) = algebraMap k K (p.coeff i) * t⁻¹ ^ c := by
    rw [Algebra.smul_def, inv_pow]
    field_simp
    ring
  rw [this]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton k _) _)
/- 由乘法表的次数界推出缩放基向量在逆参数多项式环上整。 -/
theorem scaledIntegral (𝓑 : v354052 k K) (l : Fin (𝓑.m + 1)) :
    IsIntegral (Algebra.adjoin k {𝓑.t⁻¹}) (𝓑.ω l / 𝓑.t ^ 𝓑.d l) := by
  have ht : 𝓑.t ≠ 0 := 𝓑.transcendental.ne_zero
  refine integralOfSpan _ (fun l => 𝓑.ω l / 𝓑.t ^ 𝓑.d l) (by simp [𝓑.w692732, 𝓑.d_zero])
    (fun i j => ?_) l
  have : 𝓑.ω i / 𝓑.t ^ 𝓑.d i * (𝓑.ω j / 𝓑.t ^ 𝓑.d j) = ∑ a, (aeval 𝓑.t (𝓑.table i j a) * 𝓑.t ^ 𝓑.d a /
      𝓑.t ^ (𝓑.d i + 𝓑.d j)) * (𝓑.ω a / 𝓑.t ^ 𝓑.d a) := by
    rw [div_mul_div_comm, 𝓑.mul_eq, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    field_simp
    ring
  rw [this]
  refine Submodule.sum_mem _ fun a _ => ?_
  have hc : aeval 𝓑.t (𝓑.table i j a) * 𝓑.t ^ 𝓑.d a / 𝓑.t ^ (𝓑.d i + 𝓑.d j) ∈ Algebra.adjoin k {𝓑.t⁻¹} := by
    by_cases h0 : 𝓑.table i j a = 0
    · simp [h0]
    · exact reverseMonomial ht (𝓑.w495396 i j a h0)
  have : (aeval 𝓑.t (𝓑.table i j a) * 𝓑.t ^ 𝓑.d a / 𝓑.t ^ (𝓑.d i + 𝓑.d j)) * (𝓑.ω a / 𝓑.t ^ 𝓑.d a) =
      (⟨_, hc⟩ : Algebra.adjoin k {𝓑.t⁻¹}) • (𝓑.ω a / 𝓑.t ^ 𝓑.d a) := rfl
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
/- 比较两张图的多项式表达，得到正则微分系数的次数界。 -/
theorem degreeOfInverseChart {t : K} (ht : Transcendental k t) {p q : k[X]} {d : ℕ}
    (h : aeval t⁻¹ q = t ^ 2 / t ^ d * aeval t p) (hp : p ≠ 0) : p.natDegree + 2 ≤ d := by
  have w846707 : t ≠ 0 := ht.ne_zero
  let _ : Invertible t := invertibleOfNonzero w846707
  set N := q.natDegree
  have hle : (reflect N q).natDegree ≤ N := le_of_le_of_eq natDegree_reflect_le (max_self _)
  have h1 : aeval t (reflect N q) = aeval t⁻¹ q * t ^ N := by
    have := eval₂_reflect_mul_pow (algebraMap k K) t N (reflect N q) hle
    rw [reflect_reflect, invOf_eq_inv] at this
    simpa [aeval_def] using this.symm
  have h2 : aeval t (X ^ d * reflect N q - X ^ (N + 2) * p) = 0 := by
    simp only [map_sub, map_mul, map_pow, aeval_X, h1, h]
    field_simp
    ring
  have h3 := sub_eq_zero.1 ((transcendental_iff.1 ht) _ h2)
  have hq : reflect N q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h3
    exact hp (by simpa using (mul_eq_zero.1 h3.symm).resolve_left (pow_ne_zero _ X_ne_zero))
  have := congrArg natDegree h3
  rw [natDegree_X_pow_mul _ hq, natDegree_X_pow_mul _ hp] at this
  omega
/- 生成元与它的逆生成相同的中间域。 -/
theorem adjoinInverse (t : K) : k⟮t⁻¹⟯ = k⟮t⟯ :=
  le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k t)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self k t⁻¹)))
/- 沿中间域的等式传递迹。 -/
theorem traceCongruence {E F : IntermediateField k K} (h : E = F) (x : K) :
    (Algebra.trace E K x : K) = Algebra.trace F K x := by
  subst h
  rfl
/- 用逆元求导公式转换微分的参数。 -/
theorem inverseDifferential {t : K} (ht : t ≠ 0) (s : K) :
    (-(t ^ 2 * s)) • KaehlerDifferential.D k K t⁻¹ = s • KaehlerDifferential.D k K t := by
  rw [Derivation.leibniz_inv, smul_smul]
  congr 1
  field_simp
/- 在每个赋值环中把正则微分写成局部微分的线性组合。 -/
theorem regularAtPlace {t s : K} (h : v024771 k t s) (O : ValuationSubring K)
    (hO : ∀ c : k, algebraMap k K c ∈ O) : s • KaehlerDifferential.D k K t ∈
      Submodule.span k {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u} := by
  have h' := h
  unfold v024771 regularDifferentials at h'
  exact (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 h' O) hO
/- 根据两张图上的迹判据限制迹坐标的次数。 -/
theorem traceDegree [CharZero k] (hD : w187995) (𝓑 : v354052 k K) {s : K} (hs : v024771 k 𝓑.t s)
    (l : Fin (𝓑.m + 1)) : ∃ p : k[X], (Algebra.trace k⟮𝓑.t⟯ K (s * 𝓑.ω l) : K) = aeval 𝓑.t p ∧
      (p = 0 ∨ p.natDegree + 2 ≤ 𝓑.d l) := by
  have w846707 : 𝓑.t ≠ 0 := 𝓑.transcendental.ne_zero
  have hfin : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have heq := adjoinInverse (k := k) 𝓑.t
  have w539228 : FiniteDimensional k⟮𝓑.t⁻¹⟯ K := heq ▸ hfin
  have w046262 : Transcendental k 𝓑.t⁻¹ := fun h => 𝓑.transcendental (by simpa using h.inv)
  have h1 := (hD k K 𝓑.t s 𝓑.transcendental hfin).1 (fun O hO _ => regularAtPlace hs O hO)
  have h2 := (hD k K 𝓑.t⁻¹ (-(𝓑.t ^ 2 * s)) w046262 w539228).1
    (fun O hO _ => by rw [inverseDifferential w846707]; exact regularAtPlace hs O hO)
  obtain ⟨p, hp⟩ : ∃ p : k[X], aeval 𝓑.t p = (Algebra.trace k⟮𝓑.t⟯ K (s * 𝓑.ω l) : K) := by
    have := h1 (𝓑.ω l) (basisIntegral 𝓑 l)
    rwa [Algebra.adjoin_singleton_eq_range_aeval] at this
  refine ⟨p, hp.symm, ?_⟩
  by_cases hp0 : p = 0
  · exact Or.inl hp0
  refine Or.inr ?_
  have h3 := h2 (𝓑.ω l / 𝓑.t ^ 𝓑.d l) (scaledIntegral 𝓑 l)
  rw [traceCongruence heq] at h3
  set g := AdjoinSimple.gen k 𝓑.t
  have hc : -(𝓑.t ^ 2 * s) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) = (-g ^ 2 / g ^ 𝓑.d l) • (s * 𝓑.ω l) := by
    rw [Algebra.smul_def]
    simp only [g, map_div₀, map_neg, map_pow, AdjoinSimple.algebraMap_gen]
    field_simp
  rw [hc, map_smul, smul_eq_mul, IntermediateField.coe_mul, ← hp] at h3
  have h4 := Subalgebra.neg_mem _ h3
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h4
  obtain ⟨q, hq⟩ := h4
  refine degreeOfInverseChart 𝓑.transcendental (q := q) ?_ hp0
  have hq' : aeval 𝓑.t⁻¹ q = _ := hq
  rw [hq']
  simp [g]
  ring
/- 将任意正则微分的系数展开为候选系数的线性组合。 -/
theorem regularInSpan [CharZero k] (hD : w187995) (𝓑 : v354052 k K) {s : K} (hs : v024771 k 𝓑.t s) :
    s ∈ Submodule.span k (Set.range 𝓑.s) := by
  rw [← traceExpansion 𝓑 s]
  refine Submodule.sum_mem _ fun l _ => ?_
  obtain ⟨p, hp, w795580⟩ := traceDegree hD 𝓑 hs l
  rw [Algebra.smul_def, IntermediateField.algebraMap_apply, hp]
  rcases w795580 with rfl | w795580
  · simp
  rw [aeval_eq_sum_range, Finset.sum_mul]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i < 𝓑.d l - 1 := by have := Finset.mem_range.1 hi; omega
  have : p.coeff i • 𝓑.t ^ i * 𝓑.dual l = p.coeff i • 𝓑.s ⟨l, ⟨i, hi'⟩⟩ := by
    simp [v354052.s]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
/- 超越元的各个自然数次幂在常数域上线性无关。 -/
theorem powersIndependent {t : K} (ht : Transcendental k t) :
    LinearIndependent k fun j : ℕ => AdjoinSimple.gen k t ^ j := by
  refine LinearIndependent.of_comp (k⟮t⟯.val.toLinearMap) ?_
  have h := (linearIndependent_powers_iff_aeval (Algebra.lmul k K t) 1).2 fun p hp => by
    rw [aeval_algHom_apply] at hp
    exact transcendental_iff.1 ht p (by simpa using hp)
  have he : ∀ n : ℕ, (Algebra.lmul k K t ^ n) 1 = t ^ n := fun n => by
    rw [← map_pow]
    simp
  simp only [he] at h
  convert h using 1
  funext j
  simp
/- 由对偶基及参数幂的线性无关性证明候选系数线性无关。 -/
theorem coefficientsIndependent (𝓑 : v354052 k K) : LinearIndependent k 𝓑.s := by
  have h : LinearIndependent k fun p : ℕ × Fin (𝓑.m + 1) => AdjoinSimple.gen k 𝓑.t ^ p.1 • 𝓑.dual p.2 :=
    linearIndependent_smul (R := k) (S := k⟮𝓑.t⟯) (A := K)
      (powersIndependent 𝓑.transcendental) (dualIndependent 𝓑)
  let e : 𝓑.indices → ℕ × Fin (𝓑.m + 1) := fun a => ((a.2 : ℕ), a.1)
  have hinj : Function.Injective e := by
    rintro ⟨l, j⟩ ⟨l', j'⟩ hab
    obtain ⟨hj, hl⟩ := Prod.mk.inj hab
    dsimp only at hj hl
    subst hl
    rw [Fin.ext hj]
  have hs : 𝓑.s = (fun p : ℕ × Fin (𝓑.m + 1) => AdjoinSimple.gen k 𝓑.t ^ p.1 • 𝓑.dual p.2) ∘ e := by
    funext a
    simp [e, v354052.s, Algebra.smul_def]
  rw [hs]
  exact h.comp e hinj
/- 超越参数的微分构成函数域上的微分基。 -/
theorem differentialEquiv [CharZero k] (𝓑 : v354052 k K) :
    Function.Bijective fun s : K => s • KaehlerDifferential.D k K 𝓑.t := by
  have hfin : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  refine ⟨fun s s' h => ?_, fun w => ?_⟩
  · have := congrArg 𝓑.D.liftKaehlerDifferential h
    simpa [Derivation.liftKaehlerDifferential_comp_D, 𝓑.w308399] using this
  · obtain ⟨b, hb⟩ := Arithmetic.FunctionFields.DifferentialLine.basisOfTranscendental
      (Arithmetic.FunctionFields.LocalRegularity.trdegOne 𝓑.t 𝓑.transcendental hfin) 𝓑.t 𝓑.transcendental
    refine ⟨b.repr w (), ?_⟩
    simp only
    rw [← hb]
    conv_rhs => rw [← b.sum_repr w]
    simp
end w260052
open Module w260052 in
/- 用迹判据确定微分空间的维数及取等条件。 -/
theorem w836144 : w260052 := by
  intro hD k K _ _ _ _ 𝓑
  have hbij := differentialEquiv 𝓑
  let φ : K →ₗ[k] Ω[K⁄k] := (LinearMap.toSpanSingleton K Ω[K⁄k] (KaehlerDifferential.D k K 𝓑.t)).restrictScalars k
  have hle : regularDifferentials k K ≤ (Submodule.span k (Set.range 𝓑.s)).map φ := by
    intro w hw
    obtain ⟨s, rfl⟩ := hbij.2 w
    exact ⟨s, regularInSpan hD 𝓑 hw, rfl⟩
  have : FiniteDimensional k (Submodule.span k (Set.range 𝓑.s)) :=
    FiniteDimensional.span_of_finite k (Set.finite_range _)
  refine ⟨coefficientsIndependent 𝓑, fun s hs => regularInSpan hD 𝓑 hs, ?_, fun w387345 => ?_, hbij⟩
  · calc functionFieldGenus k K = finrank k (regularDifferentials k K) := rfl
      _ ≤ finrank k ((Submodule.span k (Set.range 𝓑.s)).map φ) := Submodule.finrank_mono hle
      _ ≤ finrank k (Submodule.span k (Set.range 𝓑.s)) := Submodule.finrank_map_le φ _
      _ ≤ Fintype.card 𝓑.indices := finrank_range_le_card _
  · have heq : regularDifferentials k K = (Submodule.span k (Set.range 𝓑.s)).map φ := by
      refine le_antisymm hle ?_
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      exact w387345 a
    rw [functionFieldGenus, heq, ← (Submodule.equivMapOfInjective φ hbij.1 _).finrank_eq,
      finrank_span_eq_card (coefficientsIndependent 𝓑)]
end Corollaries.Curves
end
end

/- P.M80944 · CurveFunctionFields.CorollariesCurves3 -/
section
noncomputable section
namespace Corollaries.Curves
open Module Polynomial IntermediateField
namespace w022811
variable {k K : Type} [Field k] [Field K] [Algebra k K]
/- 多项式的代入值在参数域中。 -/
theorem w713358 (t : K) (p : k[X]) : aeval t p ∈ k⟮t⟯ :=
  algebra_adjoin_le_adjoin k {t} (aeval_mem_adjoin_singleton k t)
/- 逆元与原参数生成相同的中间域。 -/
theorem adjoinInverseField (t : K) : k⟮t⁻¹⟯ = k⟮t⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]; exact inv_mem (mem_adjoin_simple_self k t)
  · rw [adjoin_simple_le_iff]; simpa using inv_mem (mem_adjoin_simple_self k t⁻¹)
/- 逆参数处的多项式取值在原参数域中。 -/
theorem evalInverseMem (t : K) (p : k[X]) : aeval t⁻¹ p ∈ k⟮t⟯ := by
  rw [← adjoinInverseField]; exact w713358 _ _
/- 超越元的逆仍超越。 -/
theorem inverseTranscendental {t : K} (ht : Transcendental k t) : Transcendental k t⁻¹ := fun h =>
  ht (by simpa using h.inv)
/- 超越参数非零。 -/
theorem parameterNe {t : K} (ht : Transcendental k t) : t ≠ 0 := fun h =>
  ht (h ▸ isAlgebraic_zero)
/- 通过反向多项式在两张仿射图间转换取值。 -/
theorem reflectEval {t : K} (ht : t ≠ 0) {p : k[X]} {N : ℕ} (h : p.natDegree ≤ N) :
    aeval t⁻¹ (reflect N p) * t ^ N = aeval t p := by
  let _ := invertibleOfNonzero ht
  rw [aeval_def, aeval_def, ← invOf_eq_inv]
  exact eval₂_reflect_mul_pow _ _ _ _ h
/- 利用迹对偶基计算整基展开的指定坐标。 -/
theorem traceCoordinate (𝓑 : v354052 k K) (r : k⟮𝓑.t⟯) (a : Fin (𝓑.m + 1) → k⟮𝓑.t⟯) (l : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K
      (algebraMap k⟮𝓑.t⟯ K r * 𝓑.dual l * ∑ b, algebraMap k⟮𝓑.t⟯ K (a b) * 𝓑.ω b) = r * a l := by
  have h : ∀ b, algebraMap k⟮𝓑.t⟯ K r * 𝓑.dual l * (algebraMap k⟮𝓑.t⟯ K (a b) * 𝓑.ω b) =
      (r * a b) • (𝓑.ω b * 𝓑.dual l) := fun b => by rw [Algebra.smul_def, map_mul]; ring
  simp_rw [Finset.mul_sum, h, map_sum, LinearMap.map_smul, 𝓑.w075722, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
/- 由基的线性无关性得到展开坐标的唯一性。 -/
theorem coordinateUnique (𝓑 : v354052 k K) {c c' : Fin (𝓑.m + 1) → K} (hc : ∀ b, c b ∈ k⟮𝓑.t⟯)
    (hc' : ∀ b, c' b ∈ k⟮𝓑.t⟯) (h : ∑ b, c b * 𝓑.ω b = ∑ b, c' b * 𝓑.ω b) (l : Fin (𝓑.m + 1)) : c l = c' l := by
  have h1 := traceCoordinate 𝓑 1 (fun b => ⟨c b, hc b⟩) l
  have h2 := traceCoordinate 𝓑 1 (fun b => ⟨c' b, hc' b⟩) l
  simp only [map_one, one_mul, IntermediateField.algebraMap_apply] at h1 h2
  rw [h] at h1
  exact congrArg Subtype.val (h1.symm.trans h2)
/- 用两张图上的整元展开验证每个候选微分正则。 -/
theorem allCoefficientsRegular [CharZero k] (w039027 : w187995) (𝓑 : v354052 k K)
    (hfin : ∀ f : K, IsIntegral (Algebra.adjoin k {𝓑.t}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l)
    (hinf : ∀ f : K, IsIntegral (Algebra.adjoin k {𝓑.t⁻¹}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) : 𝓑.v374654 := by
  have : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have w846707 := parameterNe 𝓑.transcendental
  rintro ⟨l, j⟩
  have hj : (j : ℕ) + 2 ≤ 𝓑.d l := by have := j.2; omega
  unfold v024771 regularDifferentials
  simp only [Submodule.mem_iInf]
  intro O hO
  rcases O.mem_or_inv_mem 𝓑.t with ht | ht
  · refine (w039027 k K 𝓑.t _ 𝓑.transcendental inferInstance).2 ?_ O hO ht
    intro f hf
    obtain ⟨c, rfl⟩ := hfin f hf
    have key := traceCoordinate 𝓑 ⟨𝓑.t ^ (j : ℕ), pow_mem (mem_adjoin_simple_self k _) _⟩
      (fun b => ⟨aeval 𝓑.t (c b), w713358 _ _⟩) l
    simp only [IntermediateField.algebraMap_apply] at key
    rw [v354052.s, key]
    simp only [MulMemClass.coe_mul]
    rw [← aeval_X_pow (R := k), ← map_mul]
    exact aeval_mem_adjoin_singleton k _
  · have w446696 := w039027 k K 𝓑.t⁻¹ (-𝓑.t ^ 2 * 𝓑.s ⟨l, j⟩) (inverseTranscendental 𝓑.transcendental)
    rw [adjoinInverseField] at w446696
    have w365541 : (-𝓑.t ^ 2 * 𝓑.s ⟨l, j⟩) • KaehlerDifferential.D k K 𝓑.t⁻¹ =
        𝓑.s ⟨l, j⟩ • KaehlerDifferential.D k K 𝓑.t := by
      rw [Derivation.leibniz_inv, smul_smul]
      congr 1
      field_simp
    rw [← w365541]
    refine (w446696 inferInstance).2 ?_ O hO ht
    intro f hf
    obtain ⟨c, rfl⟩ := hinf f hf
    have key := traceCoordinate 𝓑 ⟨-𝓑.t ^ ((j : ℕ) + 2), neg_mem (pow_mem (mem_adjoin_simple_self k _) _)⟩
      (fun b => ⟨aeval 𝓑.t⁻¹ (c b) / 𝓑.t ^ 𝓑.d b,
        div_mem (evalInverseMem _ _) (pow_mem (mem_adjoin_simple_self k _) _)⟩) l
    simp only [IntermediateField.algebraMap_apply] at key
    have hsum : ∑ b, aeval 𝓑.t⁻¹ (c b) * (𝓑.ω b / 𝓑.t ^ 𝓑.d b) =
        ∑ b, aeval 𝓑.t⁻¹ (c b) / 𝓑.t ^ 𝓑.d b * 𝓑.ω b :=
      Finset.sum_congr rfl fun b _ => by ring
    have hs : -𝓑.t ^ 2 * 𝓑.s ⟨l, j⟩ = -𝓑.t ^ ((j : ℕ) + 2) * 𝓑.dual l := by
      rw [v354052.s]; ring
    rw [hsum, hs, key]
    obtain ⟨e, he⟩ : ∃ e, 𝓑.d l = e + ((j : ℕ) + 2) := ⟨_, (Nat.sub_add_cancel hj).symm⟩
    have w107972 : ((⟨-𝓑.t ^ ((j : ℕ) + 2), neg_mem (pow_mem (mem_adjoin_simple_self k _) _)⟩ : k⟮𝓑.t⟯) *
        ⟨aeval 𝓑.t⁻¹ (c l) / 𝓑.t ^ 𝓑.d l,
          div_mem (evalInverseMem _ _) (pow_mem (mem_adjoin_simple_self k _) _)⟩ : k⟮𝓑.t⟯) =
        (aeval 𝓑.t⁻¹ (-c l * X ^ e) : K) := by
      simp only [MulMemClass.coe_mul, map_mul, map_neg, aeval_X_pow, he, pow_add, inv_pow]
      field_simp
    rw [w107972]
    exact aeval_mem_adjoin_singleton k _
/- 将亏格写成各基向量次数减一的截断和。 -/
theorem genusFromDegrees [CharZero k] (w039027 : w187995) (w875129 : w389901) (𝓑 : v354052 k K)
    (hfin : ∀ f : K, IsIntegral (Algebra.adjoin k {𝓑.t}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l)
    (hinf : ∀ f : K, IsIntegral (Algebra.adjoin k {𝓑.t⁻¹}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) :
    functionFieldGenus k K = ∑ l, (𝓑.d l - 1) := by
  rw [(w875129 k K 𝓑).2.2.2.1 (allCoefficientsRegular w039027 𝓑 hfin hinf)]
  simp [v354052.indices, Fintype.card_sigma]
/- 整元的多项式线性组合仍为整元。 -/
theorem integralSum (u : K) {m : ℕ} (b : Fin (m + 1) → K) (h0 : b 0 = 1)
    (hmul : ∀ l l', ∃ c : Fin (m + 1) → k[X], b l * b l' = ∑ a, aeval u (c a) * b a) (c : Fin (m + 1) → k[X]) :
    IsIntegral (Algebra.adjoin k {u}) (∑ l, aeval u (c l) * b l) := by
  let N : Submodule (Algebra.adjoin k {u}) K := Submodule.span _ (Set.range b)
  have hmem : ∀ c : Fin (m + 1) → k[X], ∑ l, aeval u (c l) * b l ∈ N := fun c =>
    Submodule.sum_mem _ fun l _ => by
      have := N.smul_mem (⟨aeval u (c l), aeval_mem_adjoin_singleton k u⟩ : Algebra.adjoin k {u})
        (Submodule.subset_span ⟨l, rfl⟩)
      simpa [Subalgebra.smul_def] using this
  have hle : N * N ≤ N := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨l, rfl⟩, _, ⟨l', rfl⟩, rfl⟩
    obtain ⟨c, hc⟩ := hmul l l'
    show b l * b l' ∈ N
    rw [hc]
    exact hmem c
  have h1 : (1 : K) ∈ N := h0 ▸ Submodule.subset_span ⟨0, rfl⟩
  exact IsIntegral.of_mem_of_fg (N.toSubalgebra h1 fun x y hx hy => hle (Submodule.mul_mem_mul hx hy))
    (by rw [Submodule.toSubalgebra_toSubmodule]; exact Submodule.fg_span (Set.finite_range b)) _ (hmem c)
/- 按逆参数改写缩放基的乘法表。 -/
theorem scaledMultiplication (𝓑 : v354052 k K) (l l' : Fin (𝓑.m + 1)) : ∃ c : Fin (𝓑.m + 1) → k[X],
    𝓑.ω l / 𝓑.t ^ 𝓑.d l * (𝓑.ω l' / 𝓑.t ^ 𝓑.d l') = ∑ a, aeval 𝓑.t⁻¹ (c a) * (𝓑.ω a / 𝓑.t ^ 𝓑.d a) := by
  have w846707 := parameterNe 𝓑.transcendental
  refine ⟨fun a => reflect (𝓑.d l + 𝓑.d l' - 𝓑.d a) (𝓑.table l l' a), ?_⟩
  rw [div_mul_div_comm, 𝓑.mul_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : 𝓑.table l l' a = 0
  · simp [h]
  have hle := 𝓑.w495396 l l' a h
  dsimp only
  rw [← reflectEval w846707 (N := 𝓑.d l + 𝓑.d l' - 𝓑.d a) (by omega)]
  have w462571 : 𝓑.t ^ 𝓑.d l * 𝓑.t ^ 𝓑.d l' = 𝓑.t ^ (𝓑.d l + 𝓑.d l' - 𝓑.d a) * 𝓑.t ^ 𝓑.d a := by
    rw [← pow_add, ← pow_add, Nat.sub_add_cancel (by omega)]
  rw [w462571]
  field_simp
/- 在有限处正则当且仅当可用多项式系数展开。 -/
theorem integralAtFinite (𝓑 : v354052 k K)
    (hfin : ∀ f : K, IsIntegral (Algebra.adjoin k {𝓑.t}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l) (x : K) :
    x ∈ Arithmetic.FunctionFields.w848205 k K 𝓑.t ↔ ∃ c : Fin (𝓑.m + 1) → k[X], x = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l := by
  rw [Arithmetic.FunctionFields.affineIntegrality k K]
  refine ⟨hfin x, ?_⟩
  rintro ⟨c, rfl⟩
  exact integralSum _ _ 𝓑.w692732 (fun l l' => ⟨𝓑.table l l', 𝓑.mul_eq l l'⟩) c
/- 在逆参数的仿射图上用缩放基展开正则函数。 -/
theorem inverseExpansion (𝓑 : v354052 k K)
    (hinf : ∀ f : K, IsIntegral (Algebra.adjoin k {𝓑.t⁻¹}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) (x : K) :
    x ∈ Arithmetic.FunctionFields.w848205 k K 𝓑.t⁻¹ ↔
      ∃ c : Fin (𝓑.m + 1) → k[X], x = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) := by
  rw [Arithmetic.FunctionFields.affineIntegrality k K]
  refine ⟨hinf x, ?_⟩
  rintro ⟨c, rfl⟩
  exact integralSum _ _ (by simp [𝓑.w692732, 𝓑.d_zero]) (scaledMultiplication 𝓑) c
/- 从另一张图上的极点阶数推出多项式次数上界。 -/
theorem degreeFromPoles {t : K} (ht : Transcendental k t) {p q : k[X]} {n d : ℕ}
    (h : aeval t p = t ^ n * aeval t⁻¹ q / t ^ d) : p.natDegree ≤ n - d := by
  have w846707 := parameterNe ht
  have hE : (reflect q.natDegree q).natDegree ≤ q.natDegree := natDegree_reflect_le.trans (by simp)
  have hq : aeval t⁻¹ q * t ^ q.natDegree = aeval t (reflect q.natDegree q) := by
    have := reflectEval w846707 hE
    rwa [reflect_reflect] at this
  have w724196 : p * X ^ (d + q.natDegree) = reflect q.natDegree q * X ^ n := by
    apply transcendental_iff_injective.1 ht
    simp only [map_mul, map_pow, aeval_X, ← hq, h, pow_add]
    field_simp
  by_cases hp : p = 0
  · simp [hp]
  have h1 := congrArg natDegree w724196
  have h2 := natDegree_mul_le (p := reflect q.natDegree q) (q := X ^ n)
  rw [natDegree_mul_X_pow _ hp] at h1
  simp only [natDegree_X_pow] at h2
  omega
/- 按基向量分别统计允许的参数幂，计算充分大极点空间的维数。 -/
theorem largePoleDimension (hRE : w861408) (w039027 : w187995) (w875129 : w389901) : w283900 := by
  intro k K _ _ _ _ hC t ht
  obtain ⟨𝓑, rfl, hfin, hinf⟩ := hRE k K hC t ht
  have w846707 := parameterNe 𝓑.transcendental
  refine ⟨∑ l, 𝓑.d l, fun n hn V hV => ?_⟩
  have hdn : ∀ l, 𝓑.d l ≤ n := fun l =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hn
  have hV' : ∀ f, f ∈ V ↔ (∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l) ∧
      ∃ c : Fin (𝓑.m + 1) → k[X], f / 𝓑.t ^ n = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) := by
    intro f
    rw [hV, ← integralAtFinite 𝓑 hfin, ← inverseExpansion 𝓑 hinf]
    constructor
    · intro h
      refine ⟨fun O hO ht => (h O hO).resolve_right fun h' => h'.1 ht, fun O hO ht => ?_⟩
      rcases h O hO with h' | h'
      · rw [div_eq_mul_inv, ← inv_pow]; exact mul_mem h' (pow_mem ht _)
      · exact h'.2
    · rintro ⟨h1, h2⟩ O hO
      by_cases ht : 𝓑.t ∈ O
      · exact Or.inl (h1 O hO ht)
      · exact Or.inr ⟨ht, h2 O hO ((O.mem_or_inv_mem _).resolve_left ht)⟩
  have hfd : ∀ N, FiniteDimensional k (degreeLT k N) := fun N =>
    LinearEquiv.finiteDimensional (degreeLTEquiv k N).symm
  let Φ : (∀ l : Fin (𝓑.m + 1), degreeLT k (n + 1 - 𝓑.d l)) →ₗ[k] K :=
    { toFun := fun c => ∑ l, aeval 𝓑.t (c l : k[X]) * 𝓑.ω l
      map_add' := fun c c' => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [Finset.smul_sum] }
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    funext l
    have := coordinateUnique 𝓑 (c := fun b => aeval 𝓑.t (c b : k[X])) (c' := fun _ => 0) (fun b => w713358 _ _)
      (fun _ => zero_mem _) (by simp only [zero_mul, Finset.sum_const_zero]; exact hc) l
    apply Subtype.ext
    exact transcendental_iff_injective.1 𝓑.transcendental (by simpa using this)
  have hrange : V = LinearMap.range Φ := by
    ext f
    rw [hV', LinearMap.mem_range]
    constructor
    · rintro ⟨⟨c, rfl⟩, e, he⟩
      refine ⟨fun l => ⟨c l, ?_⟩, rfl⟩
      have w734129 := coordinateUnique 𝓑 (c := fun b => aeval 𝓑.t (c b))
        (c' := fun b => 𝓑.t ^ n * aeval 𝓑.t⁻¹ (e b) / 𝓑.t ^ 𝓑.d b) (fun b => w713358 _ _)
        (fun b => div_mem (mul_mem (pow_mem (mem_adjoin_simple_self k _) _) (evalInverseMem _ _))
          (pow_mem (mem_adjoin_simple_self k _) _)) ?_ l
      · have w795580 := degreeFromPoles 𝓑.transcendental w734129
        have := hdn l
        rw [mem_degreeLT]
        exact degree_le_natDegree.trans_lt (by exact_mod_cast (by omega : (c l).natDegree < n + 1 - 𝓑.d l))
      · have : ∑ b, aeval 𝓑.t (c b) * 𝓑.ω b = 𝓑.t ^ n * ((∑ b, aeval 𝓑.t (c b) * 𝓑.ω b) / 𝓑.t ^ n) := by
          field_simp
        rw [this, he, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
    · rintro ⟨c, rfl⟩
      refine ⟨⟨fun l => c l, rfl⟩, fun l => reflect (n - 𝓑.d l) (c l), ?_⟩
      show (∑ l, aeval 𝓑.t (c l : k[X]) * 𝓑.ω l) / 𝓑.t ^ n = _
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hc := (c l).2
      rw [mem_degreeLT] at hc
      have w795580 : (c l : k[X]).natDegree ≤ n - 𝓑.d l := by
        by_cases h0 : (c l : k[X]) = 0
        · simp [h0]
        · rw [degree_eq_natDegree h0] at hc
          have : (c l : k[X]).natDegree < n + 1 - 𝓑.d l := by exact_mod_cast hc
          omega
      rw [← reflectEval w846707 w795580]
      have hp : 𝓑.t ^ n = 𝓑.t ^ (n - 𝓑.d l) * 𝓑.t ^ 𝓑.d l := by rw [← pow_add, Nat.sub_add_cancel (hdn l)]
      rw [hp]
      field_simp
  have hdim : ∀ N, finrank k (degreeLT k N) = N := fun N => by
    rw [(degreeLTEquiv k N).finrank_eq, Module.finrank_fin_fun]
  have hm : finrank k⟮𝓑.t⟯ K = 𝓑.m + 1 := by rw [finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  rw [genusFromDegrees w039027 w875129 𝓑 hfin hinf, hm, hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi_fintype]
  simp only [hdim]
  rw [← Finset.sum_add_distrib, Fin.sum_univ_succ, 𝓑.d_zero]
  have h1 : ∀ i : Fin 𝓑.m, n + 1 - 𝓑.d i.succ + (𝓑.d i.succ - 1) = n := fun i => by
    have := 𝓑.d_pos i.succ (Fin.succ_ne_zero _)
    have := hdn i.succ
    omega
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, tsub_zero]
  ring
/- 参数域中代数于常数域的元素已经在常数域中。 -/
theorem algebraicConstant {t z : K} (ht : Transcendental k t) (hz : z ∈ k⟮t⟯) (ha : IsAlgebraic k z) :
    ∃ c : k, algebraMap k K c = z := by
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_simple_iff k _).1 hz
  by_cases hQ : aeval t Q = 0
  · exact ⟨0, by simp [hQ]⟩
  have w307765 : Q ≠ 0 := by rintro rfl; simp at hQ
  have : FiniteDimensional k k⟮aeval t P / aeval t Q⟯ := adjoin.finiteDimensional ha.isIntegral
  let H : (k⟮aeval t P / aeval t Q⟯)[X] := P.map (algebraMap k _) -
    C (AdjoinSimple.gen k (aeval t P / aeval t Q)) * Q.map (algebraMap k _)
  have hH : aeval t H = 0 := by
    simp only [H, map_sub, map_mul, aeval_map_algebraMap, aeval_C, AdjoinSimple.algebraMap_gen]
    field_simp
    ring
  by_cases w152520 : H = 0
  · obtain ⟨i, hi⟩ : ∃ i, Q.coeff i ≠ 0 := by
      by_contra! h
      exact w307765 (by ext i; simp [h i])
    have := congrArg (fun p => algebraMap _ K (p.coeff i)) w152520
    simp only [H, coeff_sub, coeff_C_mul, coeff_map, map_sub, map_mul, AdjoinSimple.algebraMap_gen,
      coeff_zero, map_zero] at this
    refine ⟨P.coeff i / Q.coeff i, ?_⟩
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at this
    have hi' : algebraMap k K (Q.coeff i) ≠ 0 := by simpa using hi
    rw [map_div₀, sub_eq_zero.1 this, mul_div_cancel_right₀ _ hi']
  · exact absurd (IsAlgebraic.restrictScalars k (⟨H, w152520, hH⟩ : IsAlgebraic _ t)) ht
/- 正次数平方自由多项式不可能乘一个非零平方后成为常数乘平方。 -/
theorem squarefreeObstruction {f P Q : k[X]} {γ : k} (hf : Squarefree f) (w795580 : 0 < f.natDegree)
    (h : P ^ 2 * f = C γ * Q ^ 2) : P = 0 := by
  classical
  by_contra hP
  have w029106 : f ≠ 0 := by rintro rfl; simp at w795580
  have hQ : Q ≠ 0 := by rintro rfl; simp [hP, w029106] at h
  have hg : gcd P Q ≠ 0 := fun h0 => hQ ((gcd_eq_zero_iff P Q).1 h0).2
  have hcop := isCoprime_div_gcd_div_gcd (p := P) hQ
  have w676923 := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left P Q)
  have w850544 := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right P Q)
  set P' := P / gcd P Q
  set Q' := Q / gcd P Q
  have h' : P' ^ 2 * f = C γ * Q' ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hg)
    have h2 : (gcd P Q * P') ^ 2 * f = C γ * (gcd P Q * Q') ^ 2 := by rw [w676923, w850544]; exact h
    linear_combination h2
  have hdvd : Q' ^ 2 ∣ f * P' ^ 2 := ⟨C γ, by rw [mul_comm f, h']; ring⟩
  have hunit := hf Q' (by rw [← sq]; exact hcop.symm.pow.dvd_of_dvd_mul_right hdvd)
  have hP' : P' ≠ 0 := by rintro hz; rw [hz, mul_zero] at w676923; exact hP w676923.symm
  have h1 := congrArg natDegree h'
  rw [natDegree_mul (pow_ne_zero 2 hP') w029106, natDegree_pow] at h1
  have h2 : (C γ * Q' ^ 2).natDegree = 0 :=
    natDegree_eq_zero_of_isUnit ((isUnit_C.2 (Ne.isUnit fun hγ => by simp [hγ, hP', w029106] at h')).mul (hunit.pow 2))
  omega
/- 验证平方自由二次覆盖的整基并由次数公式计算亏格。 -/
theorem quadraticGenus (hRE : w861408) (w039027 : w187995) (w875129 : w389901) : w500844 := by
  intro k K _ _ _ _ f t y w827350 w795580 hM
  have ht := hM.transcendental
  have w846707 := parameterNe ht
  have w029106 : f ≠ 0 := by rintro rfl; simp at w795580
  have h2K : (2 : K) ≠ 0 := by
    have := (algebraMap k K).injective.ne (two_ne_zero (α := k))
    rwa [map_ofNat, map_zero] at this
  have w432456 : y ^ 2 = aeval t f := by
    have := hM.root
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at this
    exact sub_eq_zero.1 this
  have h2 : finrank k⟮t⟯ K = 2 := by rw [← hM.natDegree_eq, natDegree_X_pow_sub_C]
  have : FiniteDimensional k⟮t⟯ K := Module.finite_of_finrank_pos (by omega)
  have hy : y ∉ k⟮t⟯ := by
    intro hyL
    have hle : k⟮t, y⟯ ≤ k⟮t⟯ := by
      rw [adjoin_le_iff]
      rintro z (rfl | rfl)
      · exact mem_adjoin_simple_self k z
      · exact hyL
    rw [hM.adjoin_eq, top_le_iff] at hle
    have := IntermediateField.finrank_eq_one_iff_eq_top.2 hle
    omega
  have hind : ∀ a b : K, a ∈ k⟮t⟯ → b ∈ k⟮t⟯ → a + b * y = 0 → a = 0 ∧ b = 0 := by
    intro a b ha hb h
    by_cases w055743 : b = 0
    · subst w055743
      simpa using h
    refine absurd ?_ hy
    rw [show y = -a / b by field_simp; linear_combination h]
    exact div_mem (neg_mem ha) hb
  let w258098 : Basis (Fin 2) k⟮t⟯ K := basisOfLinearIndependentOfCardEqFinrank (b := ![1, y])
    (LinearIndependent.pair_iff.2 fun s u h => by
      have := hind s u s.2 u.2 (by simpa [Algebra.smul_def] using h)
      exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩) (by simp [h2])
  have w055743 : w258098 0 = 1 := by simp [w258098]
  have hb1 : w258098 1 = y := by simp [w258098]
  have w275956 : ∀ x : K, ∃ a ∈ k⟮t⟯, ∃ b ∈ k⟮t⟯, x = a + b * y := by
    intro x
    refine ⟨_, (w258098.repr x 0).2, _, (w258098.repr x 1).2, ?_⟩
    conv_lhs => rw [← w258098.sum_repr x]
    simp [Fin.sum_univ_two, w055743, hb1, Algebra.smul_def]
  have w660625 : Algebra.trace k⟮t⟯ K y = 0 := by
    rw [Algebra.trace_eq_matrix_trace w258098, Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, w055743, hb1, mul_one]
    have e1 : y * y = (⟨aeval t f, w713358 t f⟩ : k⟮t⟯) • w258098 0 := by
      rw [w055743, ← sq, w432456, Algebra.smul_def, mul_one]
      rfl
    rw [e1, ← hb1, w258098.repr_self, LinearEquiv.map_smul, w258098.repr_self]
    simp
  have htrace : ∀ a b : K, a ∈ k⟮t⟯ → b ∈ k⟮t⟯ → (Algebra.trace k⟮t⟯ K (a + b * y) : K) = 2 * a := by
    intro a b ha hb
    have e : a + b * y = algebraMap k⟮t⟯ K ⟨a, ha⟩ + (⟨b, hb⟩ : k⟮t⟯) • y := by
      rw [Algebra.smul_def]
      rfl
    rw [e, map_add, LinearMap.map_smul, w660625, smul_zero, add_zero, Algebra.trace_algebraMap, h2]
    simp
  have hclosed : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := w275956 x
    have w592256 : IsIntegral k (2 * a) := by
      rw [← htrace a b ha hb]
      exact (Algebra.isIntegral_trace (L := k⟮t⟯) hx.isIntegral).algebraMap
    have ha' : IsIntegral k a := by
      have := w592256.mul (isIntegral_algebraMap (x := (2⁻¹ : k)) (A := K))
      rwa [map_inv₀, map_ofNat, mul_comm, ← mul_assoc, inv_mul_cancel₀ h2K, one_mul] at this
    obtain ⟨α, rfl⟩ := algebraicConstant ht ha ha'.isAlgebraic
    have hby : IsIntegral k (b * y) := by
      have := hx.isIntegral.sub (isIntegral_algebraMap (x := α) (A := K))
      rwa [add_sub_cancel_left] at this
    have hsq : IsIntegral k (b ^ 2 * aeval t f) := by
      have := hby.pow 2
      rwa [mul_pow, w432456] at this
    obtain ⟨γ, hγ⟩ := algebraicConstant ht (mul_mem (pow_mem hb 2) (w713358 t f)) hsq.isAlgebraic
    obtain ⟨P, Q, rfl⟩ := (mem_adjoin_simple_iff k _).1 hb
    by_cases hQ : aeval t Q = 0
    · exact ⟨α, by simp [hQ]⟩
    have hP : P = 0 := by
      refine squarefreeObstruction w827350 w795580 (γ := γ) (Q := Q) (transcendental_iff_injective.1 ht ?_)
      simp only [map_mul, map_pow, aeval_C]
      rw [hγ]
      field_simp
    exact ⟨α, by simp [hP]⟩
  have hC : IsCurveFunctionField k K := ⟨⟨t, ht, inferInstance⟩, hclosed⟩
  refine ⟨hC, ?_⟩
  obtain ⟨𝓑, w667559, hfin, hinf⟩ := hRE k K hC t ht
  subst w667559
  rw [genusFromDegrees w039027 w875129 𝓑 hfin hinf]
  have hm : 𝓑.m + 1 = 2 := by rw [← h2, finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  let i1Impl : Fin (𝓑.m + 1) := ⟨1, by omega⟩
  have hi1 : i1Impl ≠ 0 := by simp [i1Impl, Fin.ext_iff]
  have w264725 : ∀ l : Fin (𝓑.m + 1), l ≠ 0 ∧ l ≠ i1Impl → False := fun l ⟨h0, h1⟩ => by
    simp only [ne_eq, Fin.ext_iff, Fin.val_zero, i1Impl] at h0 h1
    omega
  have hsum : ∀ F : Fin (𝓑.m + 1) → K, ∑ l, F l = F 0 + F i1Impl := fun F =>
    Fintype.sum_eq_add 0 i1Impl hi1.symm fun l hl => (w264725 l hl).elim
  rw [Fintype.sum_eq_add 0 i1Impl hi1.symm fun l hl => (w264725 l hl).elim, 𝓑.d_zero]
  obtain ⟨α, hα, c, hc, hω⟩ := w275956 (𝓑.ω i1Impl)
  have hα0 : α = 0 := by
    have := htrace α c hα hc
    rw [← hω, 𝓑.w412264 i1Impl hi1] at this
    simp at this
    exact this.resolve_left h2K
  rw [hα0, zero_add] at hω
  have w110784 : IsIntegral (Algebra.adjoin k {𝓑.t}) y := IsIntegral.of_pow two_pos (by
    rw [w432456]
    exact isIntegral_algebraMap (x := (⟨aeval 𝓑.t f, aeval_mem_adjoin_singleton k _⟩ : Algebra.adjoin k {𝓑.t})))
  obtain ⟨p, hp⟩ := hfin y w110784
  rw [hsum, 𝓑.w692732, hω] at hp
  have w585898 : aeval 𝓑.t (p i1Impl) * c = 1 := sub_eq_zero.1 (hind (aeval 𝓑.t (p 0)) (aeval 𝓑.t (p i1Impl) * c - 1)
    (w713358 _ _) (sub_mem (mul_mem (w713358 _ _) hc) (one_mem _)) (by linear_combination -hp)).2
  have w434411 := 𝓑.mul_eq i1Impl i1Impl
  rw [hsum, 𝓑.w692732, hω] at w434411
  have w404670 : aeval 𝓑.t (𝓑.table i1Impl i1Impl 0) = c ^ 2 * aeval 𝓑.t f := (sub_eq_zero.1 (hind
    (aeval 𝓑.t (𝓑.table i1Impl i1Impl 0) - c ^ 2 * aeval 𝓑.t f) (aeval 𝓑.t (𝓑.table i1Impl i1Impl i1Impl) * c)
    (sub_mem (w713358 _ _) (mul_mem (pow_mem hc 2) (w713358 _ _))) (mul_mem (w713358 _ _) hc)
    (by linear_combination -w434411 + c ^ 2 * w432456)).1)
  have w724196 : 𝓑.table i1Impl i1Impl 0 * p i1Impl ^ 2 = f := by
    apply transcendental_iff_injective.1 𝓑.transcendental
    simp only [map_mul, map_pow]
    rw [w404670]
    linear_combination aeval 𝓑.t f * (aeval 𝓑.t (p i1Impl) * c + 1) * w585898
  have hunit : IsUnit (p i1Impl) := w827350 _ ⟨𝓑.table i1Impl i1Impl 0, by rw [← w724196]; ring⟩
  have w554574 : (p i1Impl).natDegree = 0 := natDegree_eq_zero_of_isUnit hunit
  have w849569 : 𝓑.table i1Impl i1Impl 0 ≠ 0 := by
    rintro h
    rw [h, zero_mul] at w724196
    exact w029106 w724196.symm
  have w942592 : (𝓑.table i1Impl i1Impl 0).natDegree = f.natDegree := by
    rw [← w724196, natDegree_mul w849569 (pow_ne_zero _ hunit.ne_zero), natDegree_pow, w554574]
    simp
  have w800715 : f.natDegree ≤ 𝓑.d i1Impl + 𝓑.d i1Impl := by
    have := 𝓑.w495396 i1Impl i1Impl 0 w849569
    rw [𝓑.d_zero] at this
    omega
  obtain ⟨κ, hκ⟩ : ∃ κ, p i1Impl = C κ := ⟨_, eq_C_of_natDegree_eq_zero w554574⟩
  rw [hκ, aeval_C] at w585898
  have w336326 : κ ≠ 0 := by rintro rfl; simp [hκ] at hunit
  set e := (f.natDegree + 1) / 2 with he
  have hz : (y / 𝓑.t ^ e) ^ 2 = aeval 𝓑.t⁻¹ (reflect (2 * e) f) := by
    rw [div_pow, w432456, ← reflectEval w846707 (show f.natDegree ≤ 2 * e by omega), ← pow_mul, mul_comm e 2,
      mul_div_cancel_right₀ _ (pow_ne_zero _ w846707)]
  have hzint : IsIntegral (Algebra.adjoin k {𝓑.t⁻¹}) (y / 𝓑.t ^ e) := IsIntegral.of_pow two_pos (by
    rw [hz]
    exact isIntegral_algebraMap
      (x := (⟨aeval 𝓑.t⁻¹ (reflect (2 * e) f), aeval_mem_adjoin_singleton k _⟩ : Algebra.adjoin k {𝓑.t⁻¹})))
  obtain ⟨q, hq⟩ := hinf _ hzint
  rw [hsum, 𝓑.w692732, 𝓑.d_zero, hω] at hq
  have hrel := sub_eq_zero.1 (hind (-aeval 𝓑.t⁻¹ (q 0))
    ((𝓑.t ^ e)⁻¹ - aeval 𝓑.t⁻¹ (q i1Impl) * c / 𝓑.t ^ 𝓑.d i1Impl)
    (neg_mem (evalInverseMem _ _)) (sub_mem (inv_mem (pow_mem (mem_adjoin_simple_self k _) _))
      (div_mem (mul_mem (evalInverseMem _ _) hc) (pow_mem (mem_adjoin_simple_self k _) _)))
    (by linear_combination hq)).2
  rw [eq_div_iff (pow_ne_zero _ w846707), inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ w846707)] at hrel
  have w974735 := degreeFromPoles (p := C κ * X ^ 𝓑.d i1Impl) (q := q i1Impl) (n := e) (d := 0) 𝓑.transcendental (by
    simp only [map_mul, aeval_C, map_pow, aeval_X, pow_zero, div_one]
    linear_combination algebraMap k K κ * hrel + 𝓑.t ^ e * aeval 𝓑.t⁻¹ (q i1Impl) * w585898)
  rw [natDegree_C_mul_X_pow _ _ w336326] at w974735
  omega
end w022811
open w022811 in
/- 从整基存在性、迹判据和微分基引理导出所需的两个曲线公式。 -/
theorem w562601 : w022811 := fun hRE w039027 w875129 =>
  ⟨quadraticGenus hRE w039027 w875129, largePoleDimension hRE w039027 w875129⟩
end Corollaries.Curves
end
end

