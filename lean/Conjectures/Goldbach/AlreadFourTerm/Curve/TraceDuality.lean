import Conjectures.Goldbach.AlreadFourTerm.Curve.IntegralBases

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/-! 将正则微分的局部条件化为迹对偶条件。按不可约多项式局部化，再用不同理想控制分歧。 -/

/- P.M06667 · CurveFunctionFields.ValuationSubring -/
section
noncomputable section
namespace Arithmetic.FunctionFields
open Polynomial
section Local
variable (k K : Type) [Field k] [Field K] [Algebra k K]
/- 局部参数是生成赋值环极大理想的非零元。 -/
def Uniformizer (O : ValuationSubring K) (π : K) : Prop :=
  π ∈ O ∧ π ≠ 0 ∧ ∀ x ∈ O, O.valuation x < 1 ↔ ∃ y ∈ O, x = π * y
/- 指定包含参数且位于给定不可约多项式之上的赋值环。 -/
def AbovePolynomial (t : K) (P : k[X]) (O : ValuationSubring K) : Prop :=
  w358831 k K O ∧ t ∈ O ∧ O.valuation (aeval t P) < 1
/- 要求微分属于由局部函数微分生成的模。 -/
def RegularDifferentialAt (O : ValuationSubring K) (w : Ω[K⁄k]) : Prop :=
  w ∈ Submodule.span k {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u}
/- 取给定多项式上方所有赋值环的交。 -/
def regularAbove (t : K) (P : k[X]) : Set K := {x | ∀ O : ValuationSubring K, AbovePolynomial k K t P O → x ∈ O}
end Local
end Arithmetic.FunctionFields
end
end

/- P.M96168 · CurveFunctionFields.ArithmeticCondition -/
section
noncomputable section
namespace Arithmetic.FunctionFields
open Polynomial hiding map_ne_zero
open IntermediateField
/- 每个非平凡赋值环都有局部参数。 -/
def UniformizersExist : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K),
  Transcendental k t → FiniteDimensional k⟮t⟯ K → ∀ O : ValuationSubring K, w358831 k K O →
    (∃ x : K, x ∉ O) → ∃ π : K, Uniformizer K O π
/- 用局部参数求导保持该赋值环。 -/
def LocalDerivative : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K),
  Transcendental k t → FiniteDimensional k⟮t⟯ K → ∀ (O : ValuationSubring K) (π : K), w358831 k K O →
    Uniformizer K O π → ∀ u ∈ O, derivativeIn k K π u ∈ O
/- 用局部参数的微分刻画微分的正则性。 -/
def LocalRegularity : Prop := LocalDerivative → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K),
  Transcendental k t → FiniteDimensional k⟮t⟯ K → ∀ (O : ValuationSubring K) (π : K), w358831 k K O →
    Uniformizer K O π → ∀ s : K,
      RegularDifferentialAt k K O (s • KaehlerDifferential.D k K t) ↔ s / derivativeIn k K t π ∈ O
/- 比较参数导数与不可约多项式取值的赋值。 -/
def ParameterValuation : Prop := LocalDerivative → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (t : K) (P : k[X]) (O : ValuationSubring K) (π : K), Transcendental k t → FiniteDimensional k⟮t⟯ K →
    Irreducible P → AbovePolynomial k K t P O → Uniformizer K O π →
      derivativeIn k K t π * aeval t P / π ∈ O ∧ π / (derivativeIn k K t π * aeval t P) ∈ O
/- 限制不同理想中某个素理想的重数。 -/
def DifferentBound : Prop := ∀ (A B : Type) [CommRing A] [IsDomain A] [IsDedekindDomain A] [CommRing B] [IsDomain B]
  [IsDedekindDomain B] [Algebra A B] [Module.IsTorsionFree A B] [Module.Finite A B] [Algebra ℚ A] (p : Ideal A)
  [p.IsMaximal] (P : Ideal B) [P.IsPrime] (e : ℕ), p ≠ ⊥ → 0 < e → P ^ e ∣ p.map (algebraMap A B) →
    ¬ P ^ (e + 1) ∣ p.map (algebraMap A B) → ¬ P ^ e ∣ differentIdeal A B
/- 把局部迹的整性判据化为各上方赋值环的条件。 -/
def LocalTraceDuality : Prop := DifferentBound → UniformizersExist → ∀ (k K : Type) [Field k] [CharZero k] [Field K]
  [Algebra k K] (t : K) (P : k[X]), Transcendental k t → FiniteDimensional k⟮t⟯ K → Irreducible P → ∀ s : K,
    (∀ x ∈ regularAbove k K t P, ∃ a b : k[X], ¬ P ∣ b ∧ (Algebra.trace k⟮t⟯ K (s * x) : K) = aeval t a / aeval t b) ↔
      ∀ O : ValuationSubring K, AbovePolynomial k K t P O → ∀ π : K, Uniformizer K O π → s * aeval t P / π ∈ O
/- 微分在给定不可约多项式上方正则当且仅当与整元相乘后的迹在此处正则。 -/
def LocalTraceCriterion : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (P : k[X]),
  Transcendental k t → FiniteDimensional k⟮t⟯ K → Irreducible P → ∀ s : K,
    (∀ O : ValuationSubring K, AbovePolynomial k K t P O → RegularDifferentialAt k K O (s • KaehlerDifferential.D k K t)) ↔
      ∀ x ∈ regularAbove k K t P, ∃ a b : k[X], ¬ P ∣ b ∧ (Algebra.trace k⟮t⟯ K (s * x) : K) = aeval t a / aeval t b
/- 汇集局部参数、导数和迹对偶的引理，推得局部迹判据。 -/
def CombineLocal : Prop := UniformizersExist → LocalDerivative → LocalRegularity → ParameterValuation →
  DifferentBound → LocalTraceDuality → LocalTraceCriterion
end Arithmetic.FunctionFields
end
end

/- P.M53106 · CurveFunctionFields.CorollariesCurvesCondition -/
section
noncomputable section
namespace Arithmetic.FunctionFields
/- 从每个不可约多项式上方的局部判据得到全体有限处的迹判据。 -/
def GlobalizeTrace : Prop := LocalTraceCriterion → Corollaries.Curves.w187995
end Arithmetic.FunctionFields
end
end

/- P.M41288 · CurveFunctionFields.HderivTranscendental -/
section
noncomputable section
namespace Arithmetic.FunctionFields
namespace LocalRegularity
open Polynomial hiding map_ne_zero
open IntermediateField
variable {k K : Type} [Field k] [Field K] [Algebra k K]
/- 对超越元生成的域有限维的扩域，其超越次数为一。 -/
theorem trdegOne (t : K) (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K) :
    Algebra.trdeg k K = 1 := by
  have hb : IsTranscendenceBasis k (fun _ : Unit => t) := by
    refine ((algebraicIndependent_singleton_iff ()).2 ht).isTranscendenceBasis_iff_isAlgebraic.2 ?_
    rw [Set.range_const, ← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  simpa using hb.cardinalMk_eq_trdeg.symm
/- 局部参数在常数域上超越。 -/
theorem uniformizerTranscendental {O : ValuationSubring K} {π : K} (hO : w358831 k K O)
    (hπ : Uniformizer K O π) : Transcendental k π := by
  intro halg
  let A : Subalgebra k K := { O.toSubring with algebraMap_mem' := hO }
  have hinv : π⁻¹ ∈ O := Subalgebra.inv_mem_of_algebraic (A := A) (x := ⟨π, hπ.1⟩) halg
  have hlt : O.valuation 1 < 1 :=
    (hπ.2.2 1 O.one_mem).2 ⟨π⁻¹, hinv, (mul_inv_cancel₀ hπ.2.1).symm⟩
  rw [map_one] at hlt
  exact lt_irrefl _ hlt
/- 把函数的微分写成参数微分的标量倍。 -/
theorem expressDifferential {t u : K}
    (h : ∃ s : K, KaehlerDifferential.D k K u = s • KaehlerDifferential.D k K t) :
    KaehlerDifferential.D k K u = derivativeIn k K t u • KaehlerDifferential.D k K t := by
  simp only [derivativeIn, h, ↓reduceDIte]
  exact h.choose_spec
/- 写出一维微分空间相对于单元素基的坐标展开。 -/
theorem expandRankOne (b : Module.Basis Unit K Ω[K⁄k]) (w : Ω[K⁄k]) : w = b.repr w () • b () := by
  conv_lhs => rw [← b.sum_repr w]
  simp
end LocalRegularity
open LocalRegularity in
/- 用局部参数导数刻画正则微分。 -/
theorem localRegularity : LocalRegularity := by
  intro hderiv k K _ _ _ _ t ht hfin O π hO hπ s
  have w592256 := trdegOne t ht hfin
  obtain ⟨w320200, hbt⟩ := DifferentialLine.basisOfTranscendental w592256 t ht
  obtain ⟨w889891, w398812⟩ := DifferentialLine.basisOfTranscendental w592256 π (uniformizerTranscendental hO hπ)
  have hdt : KaehlerDifferential.D k K t ≠ 0 := hbt ▸ w320200.ne_zero ()
  have w165953 : KaehlerDifferential.D k K π ≠ 0 := w398812 ▸ w889891.ne_zero ()
  have hq : KaehlerDifferential.D k K π = derivativeIn k K t π • KaehlerDifferential.D k K t :=
    expressDifferential ⟨w320200.repr _ (), hbt ▸ expandRankOne w320200 _⟩
  have w190203 : derivativeIn k K t π ≠ 0 := by
    intro h
    rw [h, zero_smul] at hq
    exact w165953 hq
  have hu : ∀ u : K, KaehlerDifferential.D k K u = derivativeIn k K π u • KaehlerDifferential.D k K π :=
    fun u => expressDifferential ⟨w889891.repr _ (), w398812 ▸ expandRankOne w889891 _⟩
  have key : ∀ w ∈ Submodule.span k {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u},
      ∃ r ∈ O, w = r • KaehlerDifferential.D k K π := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨c, hc, u, hu', rfl⟩ := hw
      exact ⟨c * derivativeIn k K π u, mul_mem hc (hderiv k K t ht hfin O π hO hπ u hu'),
        by rw [hu u, smul_smul]⟩
    | zero => exact ⟨0, O.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a + b, add_mem ha hb, (add_smul _ _ _).symm⟩
    | smul a x _ hx =>
      obtain ⟨b, hb, rfl⟩ := hx
      exact ⟨algebraMap k K a * b, mul_mem (hO a) hb, by rw [algebra_compatible_smul K a, smul_smul]⟩
  constructor
  · intro hreg
    obtain ⟨r, hr, hsr⟩ := key _ hreg
    rw [hq, smul_smul] at hsr
    rw [smul_left_injective K hdt hsr, mul_div_cancel_right₀ _ w190203]
    exact hr
  · intro h
    refine Submodule.subset_span ⟨s / derivativeIn k K t π, h, π, hπ.1, ?_⟩
    rw [hq, smul_smul, div_mul_cancel₀ _ w190203]
end Arithmetic.FunctionFields
end
end

/- P.M85986 · CurveFunctionFields.MvPolynomialAeval -/
section
noncomputable section
namespace Arithmetic.FunctionFields
namespace ParameterValuation
open Polynomial hiding map_ne_zero
open IntermediateField
variable {k K : Type} [Field k] [Field K] [Algebra k K]
/- 使用给定超越基计算超越次数。 -/
theorem trdegOne {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K] :
    Algebra.trdeg k K = 1 := by
  have : Algebra.IsAlgebraic k⟮t⟯ K := Algebra.IsAlgebraic.of_finite _ _
  have : Algebra.IsAlgebraic (Algebra.adjoin k ({t} : Set K)) K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp this
  have hle := Algebra.IsAlgebraic.trdeg_le_cardinalMk k ({t} : Set K)
  rw [Cardinal.mk_singleton] at hle
  have : Algebra.Transcendental k K := ⟨⟨t, ht⟩⟩
  exact le_antisymm hle (Cardinal.one_le_iff_ne_zero.mpr (trdeg_ne_zero_iff.mpr this))
/- 超越元的微分非零且张成整个微分空间。 -/
theorem differentialBasis [CharZero k] {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K] :
    KaehlerDifferential.D k K t ≠ 0 ∧ ∀ w : Ω[K⁄k], ∃ a : K, w = a • KaehlerDifferential.D k K t := by
  obtain ⟨b, hb⟩ := DifferentialLine.basisOfTranscendental (trdegOne ht) t ht
  refine ⟨hb ▸ b.ne_zero (), fun w => ⟨b.repr w (), ?_⟩⟩
  rw [← hb]
  conv_lhs => rw [← b.sum_repr w]
  simp
/- 对任意给定超越元展开函数微分。 -/
theorem expressDifferential [CharZero k] {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K] {w : K}
    (hw : KaehlerDifferential.D k K w ≠ 0) (u : K) :
    KaehlerDifferential.D k K u = derivativeIn k K w u • KaehlerDifferential.D k K w := by
  obtain ⟨-, hrep⟩ := differentialBasis ht
  obtain ⟨a, ha⟩ := hrep (KaehlerDifferential.D k K u)
  obtain ⟨c, hc⟩ := hrep (KaehlerDifferential.D k K w)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hw (by rw [hc, zero_smul])
  have hex : ∃ s : K, KaehlerDifferential.D k K u = s • KaehlerDifferential.D k K w :=
    ⟨a / c, by rw [ha, hc, smul_smul, div_mul_cancel₀ a hc0]⟩
  rw [derivativeIn, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec
variable {t : K} {P : k[X]} {O : ValuationSubring K}
/- 元与逆元都在赋值环中时，其赋值为一。 -/
theorem valuationUnit {x : K} (hx : x ≠ 0) (h1 : x ∈ O) (h2 : x⁻¹ ∈ O) : O.valuation x = 1 := by
  refine le_antisymm ((O.valuation_le_one_iff x).mpr h1) ?_
  have h := O.valuation.map_mul x x⁻¹
  rw [mul_inv_cancel₀ hx, map_one] at h
  calc (1 : O.ValueGroup) = O.valuation x * O.valuation x⁻¹ := h
    _ ≤ O.valuation x * 1 := mul_le_mul_right ((O.valuation_le_one_iff _).mpr h2) _
    _ = O.valuation x := mul_one _
/- 代入赋值环元素后多项式的值仍在赋值环中。 -/
theorem w713358 (hk : w358831 k K O) (ht : t ∈ O) (f : k[X]) : aeval t f ∈ O := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => by
    rw [Algebra.smul_def]
    exact mul_mem (hk _) (pow_mem ht _)
/- 用贝祖等式证明互素多项式的代入值为单位。 -/
theorem coprimeUnit {f : k[X]} (hO : AbovePolynomial k K t P O) (hc : IsCoprime P f) :
    O.valuation (aeval t f) = 1 := by
  obtain ⟨hk, ht, hq⟩ := hO
  obtain ⟨A, B, hAB⟩ := hc
  have hm : ∀ g : k[X], O.valuation (aeval t g) ≤ 1 := fun g =>
    (O.valuation_le_one_iff _).mpr (w713358 hk ht g)
  refine le_antisymm (hm f) (not_lt.mp fun hf => ?_)
  have h1 : aeval t A * aeval t P + aeval t B * aeval t f = 1 := by
    simpa using congrArg (aeval t) hAB
  have hA : O.valuation (aeval t A * aeval t P) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_mul_left (hm A) _) (by rwa [one_mul])
  have hB : O.valuation (aeval t B * aeval t f) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_mul_left (hm B) _) (by rwa [one_mul])
  have h := O.valuation.map_add_lt hA hB
  rw [h1, map_one] at h
  exact lt_irrefl _ h
/- 分解多项式，计算其代入值的赋值为素元赋值的幂。 -/
theorem valuationPower (hO : AbovePolynomial k K t P O) (hP : Irreducible P) {f : k[X]}
    (hf : f ≠ 0) : ∃ a : ℕ, O.valuation (aeval t f) = O.valuation (aeval t P) ^ a := by
  obtain ⟨a, g, hg, rfl⟩ := WfDvdMonoid.max_power_factor hf hP
  refine ⟨a, ?_⟩
  rw [map_mul, map_pow, map_mul, map_pow,
    coprimeUnit hO ((hP.coprime_iff_not_dvd).mpr hg), mul_one]
/- 参数域中非零元的赋值在一与素元的赋值之间没有中间值。 -/
theorem valuationGap (hO : AbovePolynomial k K t P O) (hP : Irreducible P) (w190203 : aeval t P ≠ 0) {c : K}
    (hc : c ∈ k⟮t⟯) (hc0 : c ≠ 0) : 1 ≤ O.valuation c ∨ O.valuation c ≤ O.valuation (aeval t P) := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff k c).mp hc
  have hs : aeval t s ≠ 0 := fun h => hc0 (by rw [h, div_zero])
  have hr : aeval t r ≠ 0 := fun h => hc0 (by rw [h, zero_div])
  obtain ⟨a, ha⟩ := valuationPower hO hP (f := r) (by rintro rfl; simp at hr)
  obtain ⟨b, hb⟩ := valuationPower hO hP (f := s) (by rintro rfl; simp at hs)
  have hx1 : O.valuation (aeval t P) ≤ 1 := hO.2.2.le
  have hx0 : O.valuation (aeval t P) ≠ 0 := (Valuation.ne_zero_iff _).mpr w190203
  rw [map_div₀, ha, hb]
  rcases le_or_gt a b with hab | hab
  · left
    rw [le_div_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hx0)), one_mul]
    exact pow_le_pow_right_of_le_one' hx1 hab
  · right
    obtain ⟨n, hn⟩ : ∃ n, a - b = n + 1 := ⟨a - b - 1, by omega⟩
    rw [div_eq_mul_inv, ← pow_sub₀ _ hx0 hab.le, hn, pow_succ]
    exact (mul_le_mul_left (pow_le_one' hx1 n) _).trans (one_mul _).le
/- 若所有局部参数幂的赋值都足够大，则这些幂在参数域上线性无关。 -/
theorem independentOfGap (hO : AbovePolynomial k K t P O) (hP : Irreducible P) (w190203 : aeval t P ≠ 0)
    {π : K} (hπ : Uniformizer K O π) (h : ∀ n : ℕ, O.valuation (aeval t P) ≤ O.valuation π ^ n) :
    LinearIndependent k⟮t⟯ fun n : ℕ => π ^ n := by
  classical
  obtain ⟨w997113, w452736, hiff⟩ := hπ
  have hlt : O.valuation π < 1 := (hiff π w997113).mpr ⟨1, O.one_mem, (mul_one π).symm⟩
  have w026012 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr w452736
  have w713276 : ∀ (c d : k⟮t⟯) (i j : ℕ), c ≠ 0 → d ≠ 0 → i < j →
      O.valuation ((c : K) * π ^ i) ≠ O.valuation ((d : K) * π ^ j) := by
    intro c d i j hc hd hij heq
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have w041014 : (d : K) ≠ 0 := by exact_mod_cast hd
    have w621862 : ((c / d : k⟮t⟯) : K) ≠ 0 := by exact_mod_cast div_ne_zero hc hd
    have hsplit : O.valuation π ^ (i + m + 1) = O.valuation π ^ (m + 1) * O.valuation π ^ i := by
      rw [← pow_add]
      congr 1
      omega
    rw [map_mul, map_mul, map_pow, map_pow, hsplit, ← mul_assoc] at heq
    have hcd : O.valuation (c : K) = O.valuation π ^ (m + 1) * O.valuation (d : K) := by
      rw [mul_right_cancel₀ (pow_ne_zero i w026012) heq, mul_comm]
    have w107972 : O.valuation ((c / d : k⟮t⟯) : K) = O.valuation π ^ (m + 1) := by
      rw [IntermediateField.coe_div, map_div₀]
      exact div_eq_of_eq_mul ((Valuation.ne_zero_iff _).mpr w041014) hcd
    rcases valuationGap hO hP w190203 (SetLike.coe_mem _) w621862 with h1 | h1
    · rw [w107972] at h1
      exact absurd h1 (not_le.mpr (pow_lt_one₀ zero_le hlt (Nat.succ_ne_zero m)))
    · rw [w107972] at h1
      have h2 := h1.trans (h (m + 2))
      rw [pow_succ] at h2
      have h3 := mul_lt_mul_of_pos_left hlt (zero_lt_iff.mpr (pow_ne_zero (m + 1) w026012))
      rw [mul_one] at h3
      exact absurd h2 (not_le.mpr h3)
  rw [linearIndependent_iff']
  intro s g hsum i hi
  by_contra hgi
  have hsum' : ∑ n ∈ s, (g n : K) * π ^ n = 0 := by
    simpa [Algebra.smul_def] using hsum
  rw [← Finset.sum_filter_of_ne (p := fun n => g n ≠ 0) (fun n _ hn h0 => hn (by simp [h0]))] at hsum'
  obtain ⟨j, hj, hmax⟩ := (s.filter fun n => g n ≠ 0).exists_max_image
    (fun n => O.valuation ((g n : K) * π ^ n)) ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  have w163131 : g j ≠ 0 := (Finset.mem_filter.mp hj).2
  have heq := O.valuation.map_sum_eq_of_lt hj fun n hn => by
    obtain ⟨hn, hnj⟩ := Finset.mem_sdiff.mp hn
    have hgn : g n ≠ 0 := (Finset.mem_filter.mp hn).2
    have hnj : n ≠ j := by simpa using hnj
    refine lt_of_le_of_ne (hmax n hn) ?_
    rcases lt_or_gt_of_ne hnj with hl | hl
    · exact w713276 _ _ _ _ hgn w163131 hl
    · exact (w713276 _ _ _ _ w163131 hgn hl).symm
  rw [hsum', map_zero, eq_comm, Valuation.zero_iff] at heq
  exact mul_ne_zero (by exact_mod_cast w163131) (pow_ne_zero j w452736) heq
/- 由扩张有限维推出某个局部参数幂的赋值足够小。 -/
theorem existsPower [FiniteDimensional k⟮t⟯ K] (hO : AbovePolynomial k K t P O) (hP : Irreducible P)
    (w190203 : aeval t P ≠ 0) {π : K} (hπ : Uniformizer K O π) :
    ∃ n : ℕ, ¬ O.valuation (aeval t P) ≤ O.valuation π ^ n := by
  by_contra! h
  have : Finite ℕ := (independentOfGap hO hP w190203 hπ h).finite
  exact not_finite ℕ
/- 分解不可约多项式的取值为局部参数正次幂与一个单位之积。 -/
theorem factorByUniformizer [FiniteDimensional k⟮t⟯ K] (hO : AbovePolynomial k K t P O) (hP : Irreducible P)
    (w190203 : aeval t P ≠ 0) {π : K} (hπ : Uniformizer K O π) :
    ∃ (m : ℕ) (w : K), w ∈ O ∧ O.valuation w = 1 ∧ aeval t P = π ^ (m + 1) * w := by
  classical
  have w700477 := existsPower hO hP w190203 hπ
  obtain ⟨w997113, w452736, hiff⟩ := hπ
  obtain ⟨hk, ht, w094685⟩ := hO
  have hle : ∀ x ∈ O, O.valuation x < 1 → O.valuation x ≤ O.valuation π := fun x hx hx1 => by
    obtain ⟨y, hy, rfl⟩ := (hiff x hx).mp hx1
    rw [map_mul]
    exact (mul_le_mul_right ((O.valuation_le_one_iff y).mpr hy) _).trans (mul_one _).le
  have w022775 := hle _ (w713358 hk ht P) w094685
  have hn := Nat.find_spec w700477
  have h0 : Nat.find w700477 ≠ 0 := fun h => hn (by rw [h, pow_zero]; exact w094685.le)
  have h1 : Nat.find w700477 ≠ 1 := fun h => hn (by rw [h, pow_one]; exact w022775)
  obtain ⟨m, hm⟩ : ∃ m, Nat.find w700477 = m + 2 := ⟨Nat.find w700477 - 2, by omega⟩
  rw [hm] at hn
  have w159613 : O.valuation (aeval t P) ≤ O.valuation π ^ (m + 1) :=
    not_not.mp (Nat.find_min w700477 (by omega : m + 1 < Nat.find w700477))
  have w422071 : π ^ (m + 1) ≠ 0 := pow_ne_zero _ w452736
  have hq : aeval t P = π ^ (m + 1) * (aeval t P / π ^ (m + 1)) := by field_simp
  set w := aeval t P / π ^ (m + 1)
  have w026012 : O.valuation π ^ (m + 1) ≠ 0 := by rw [← map_pow]; exact (Valuation.ne_zero_iff _).mpr w422071
  have hw1 : O.valuation w ≤ 1 := by
    rw [map_div₀, map_pow]
    exact (div_le_one₀ (zero_lt_iff.mpr w026012)).mpr w159613
  have w322930 : w ∈ O := (O.valuation_le_one_iff w).mp hw1
  refine ⟨m, w, w322930, le_antisymm hw1 (not_lt.mp fun hlt => hn ?_), hq⟩
  rw [hq, map_mul, map_pow, pow_succ]
  exact mul_le_mul_right (hle w w322930 hlt) _
end ParameterValuation
open Polynomial hiding map_ne_zero in
open ParameterValuation in
/- 对分解式求导，比较局部参数导数与素元的赋值。 -/
theorem parameterValuation : ParameterValuation := by
  intro hD k K _ _ _ _ t P O π ht hfin hP hO hπ
  set s := derivativeIn k K t π
  by_cases hs : s = 0
  · simp [hs]
  have w190203 : aeval t P ≠ 0 := fun h => ht ⟨P, hP.ne_zero, h⟩
  obtain ⟨w378312, -⟩ := differentialBasis (K := K) ht
  have w606562 : KaehlerDifferential.D k K π = s • KaehlerDifferential.D k K t :=
    expressDifferential ht w378312 π
  have w372603 : KaehlerDifferential.D k K π ≠ 0 := by
    rw [w606562]
    exact smul_ne_zero hs w378312
  obtain ⟨m, w, w322930, hw1, hqw⟩ := factorByUniformizer hO hP w190203 hπ
  obtain ⟨w997113, w452736, hiff⟩ := hπ
  have w924089 : derivativeIn k K π w ∈ O := hD k K t ht hfin O π hO.1 ⟨w997113, w452736, hiff⟩ w w322930
  set d := derivativeIn k K π w
  have w959680 : KaehlerDifferential.D k K w = d • KaehlerDifferential.D k K π :=
    expressDifferential ht w372603 w
  have key : aeval t (derivative P) = π ^ m * (((m + 1 : ℕ) : K) * w + π * d) * s := by
    apply smul_left_injective K w378312
    simp only
    rw [← Derivation.map_aeval, hqw, Derivation.leibniz, Derivation.leibniz_pow, w959680, w606562, Nat.add_sub_cancel]
    module
  have w236690 : O.valuation π < 1 := (hiff π w997113).mpr ⟨1, O.one_mem, (mul_one π).symm⟩
  have w803395 : ((m + 1 : ℕ) : K) = algebraMap k K ((m + 1 : ℕ) : k) := (map_natCast _ _).symm
  have hc0 : ((m + 1 : ℕ) : K) ≠ 0 := by
    rw [w803395]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
  have hc1 : O.valuation ((m + 1 : ℕ) : K) = 1 := by
    refine valuationUnit hc0 (by rw [w803395]; exact hO.1 _) ?_
    rw [w803395, ← map_inv₀]
    exact hO.1 _
  have hU : O.valuation (((m + 1 : ℕ) : K) * w + π * d) = 1 := by
    have hlt : O.valuation (π * d) < O.valuation (((m + 1 : ℕ) : K) * w) := by
      rw [map_mul, map_mul, hc1, hw1, one_mul]
      exact lt_of_le_of_lt (mul_le_mul_right ((O.valuation_le_one_iff d).mpr w924089) _)
        (by rwa [mul_one])
    rw [Valuation.map_add_eq_of_lt_left _ hlt, map_mul, hc1, hw1, one_mul]
  have hP' : O.valuation (aeval t (derivative P)) = 1 := coprimeUnit hO hP.separable
  have hX : s * aeval t P / π * (((m + 1 : ℕ) : K) * w + π * d) = aeval t (derivative P) * w := by
    rw [key, hqw]
    field_simp
    ring
  have w221785 : O.valuation (s * aeval t P / π) = 1 := by
    have h := congrArg O.valuation hX
    rwa [map_mul, map_mul, hU, hP', hw1, mul_one, mul_one] at h
  refine ⟨(O.valuation_le_one_iff _).mp w221785.le, ?_⟩
  rw [← inv_div]
  exact (O.valuation_le_one_iff _).mp (by rw [map_inv₀, w221785, inv_one])
end Arithmetic.FunctionFields
end
end

/- P.M49078 · CurveFunctionFields.ForallCongrImpCongrRight -/
section
noncomputable section
namespace Arithmetic.FunctionFields
open Polynomial hiding map_ne_zero
open IntermediateField
namespace CombineLocal
variable {k K : Type} [Field k] [Field K] [Algebra k K]
/- 极大理想中非零元的逆不在赋值环内。 -/
theorem inverseOutside {O : ValuationSubring K} {x : K} (hx : x ≠ 0) (w573381 : O.valuation x < 1) : x⁻¹ ∉ O := by
  intro h
  have h1 : 1 < O.valuation x⁻¹ := (Valuation.one_lt_val_iff _ (inv_ne_zero hx)).2 (by rwa [inv_inv])
  exact absurd ((O.valuation_le_one_iff x⁻¹).2 h) (not_le.2 h1)
/- 从有限维扩张假设求得超越次数为一。 -/
theorem trdegOne {t : K} (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K) :
    Algebra.trdeg k K = 1 := by
  have hi : AlgebraicIndependent k (fun _ : Unit => t) := (algebraicIndependent_singleton_iff ()).2 ht
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun _ : Unit => t)) K := by
    rw [Set.range_const]
    exact IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance
  have hb := (hi.isTranscendenceBasis_iff_isAlgebraic).2 this
  simpa using hb.lift_cardinalMk_eq_trdeg.symm
/- 极大理想中非零元在常数域上超越。 -/
theorem smallTranscendental {O : ValuationSubring K} (hO : w358831 k K O) {π : K} (w452736 : π ≠ 0)
    (w573381 : O.valuation π < 1) : Transcendental k π := by
  intro halg
  have hint : IsIntegral k π⁻¹ := (halg.inv).isIntegral
  let f : k →+* O := (algebraMap k K).codRestrict O.toSubring hO
  have w153285 : IsIntegral O π⁻¹ := by
    refine ⟨(minpoly k π⁻¹).map f, (minpoly.monic hint).map f, ?_⟩
    rw [eval₂_map]
    exact minpoly.aeval k π⁻¹
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 w153285
  exact inverseOutside w452736 w573381 (hy ▸ y.2)
/- 两个超越元之间的导数不为零。 -/
theorem derivativeNeZero [CharZero k] (w592256 : Algebra.trdeg k K = 1) {t π : K} (ht : Transcendental k t)
    (hπ : Transcendental k π) : derivativeIn k K t π ≠ 0 := by
  obtain ⟨b, hb⟩ := DifferentialLine.basisOfTranscendental w592256 t ht
  obtain ⟨c, hc⟩ := DifferentialLine.basisOfTranscendental w592256 π hπ
  have h : ∃ s : K, KaehlerDifferential.D k K π = s • KaehlerDifferential.D k K t := by
    refine ⟨b.repr (KaehlerDifferential.D k K π) (), ?_⟩
    conv_lhs => rw [← b.sum_repr (KaehlerDifferential.D k K π)]
    simp [hb]
  have hs := h.choose_spec
  intro h0
  simp only [derivativeIn, h, ↓reduceDIte] at h0
  rw [h0, zero_smul, ← hc] at hs
  exact c.ne_zero () hs
/- 把局部正则性条件改写成不可约多项式取值与局部参数的商。 -/
theorem regularityRatio [CharZero k] (hD : LocalDerivative) (w646408 : LocalRegularity) (w542852 : ParameterValuation)
    {t : K} {P : k[X]} (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K) (hP : Irreducible P)
    {O : ValuationSubring K} (hO : AbovePolynomial k K t P O) {π : K} (hπ : Uniformizer K O π) (s : K) :
    RegularDifferentialAt k K O (s • KaehlerDifferential.D k K t) ↔ s * aeval t P / π ∈ O := by
  have w026012 : O.valuation π < 1 := (hπ.2.2 π hπ.1).2 ⟨1, O.one_mem, (mul_one π).symm⟩
  have hd : derivativeIn k K t π ≠ 0 := derivativeNeZero (trdegOne ht hfin) ht
    (smallTranscendental hO.1 hπ.2.1 w026012)
  have w462405 : aeval t P ≠ 0 := fun h => ht ⟨P, hP.ne_zero, h⟩
  have w452736 := hπ.2.1
  obtain ⟨hu, hu'⟩ := w542852 hD k K t P O π ht hfin hP hO hπ
  rw [w646408 hD k K t ht hfin O π hO.1 hπ s]
  constructor
  · intro h
    have := mul_mem h hu
    convert this using 1
    field_simp
  · intro h
    have := mul_mem h hu'
    convert this using 1
    field_simp
end CombineLocal
open CombineLocal in
/- 将局部正则性与迹对偶判据合并。 -/
theorem combineLocal : CombineLocal := by
  intro hU hD w646408 w542852 w039027 w851760 k K _ _ _ _ t P ht hfin hP s
  rw [w851760 w039027 hU k K t P ht hfin hP s]
  refine forall_congr' fun O => imp_congr_right fun hO => ⟨fun hreg π hπ => ?_, fun h => ?_⟩
  · exact (regularityRatio hD w646408 w542852 ht hfin hP hO hπ s).1 hreg
  · have w462405 : aeval t P ≠ 0 := fun h => ht ⟨P, hP.ne_zero, h⟩
    obtain ⟨π, hπ⟩ := hU k K t ht hfin O hO.1 ⟨_, inverseOutside w462405 hO.2.2⟩
    exact (regularityRatio hD w646408 w542852 ht hfin hP hO hπ s).2 (h π hπ)
end Arithmetic.FunctionFields
end
end

/- P.M55220 · CurveFunctionFields.MemOrInvMemHt -/
section
noncomputable section
namespace Arithmetic.FunctionFields
open Polynomial hiding map_ne_zero
open IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin
namespace UniformizersExist
variable {k K : Type} [Field k] [Field K] [Algebra k K]
/- 由非零元的赋值得到生成极大理想的元素。 -/
theorem uniformizerOfPowers {O : ValuationSubring K} {π : K} (hπ : π ∈ O) (hlt : O.valuation π < 1)
    (w713276 : π ≠ 0)
    (w762077 : ∀ x : K, x ≠ 0 → ∃ a b : ℕ, O.valuation x * O.valuation π ^ b = O.valuation π ^ a) :
    Uniformizer K O π := by
  refine ⟨hπ, w713276, fun x _ ↦ ⟨fun hxl ↦ ?_, ?_⟩⟩
  · by_cases hx0 : x = 0
    · exact ⟨0, O.zero_mem, by rw [hx0, mul_zero]⟩
    obtain ⟨a, b, hab⟩ := w762077 x hx0
    have w528902 : O.valuation π ≠ 0 := (map_ne_zero _).2 w713276
    have w591162 : O.valuation π ≤ 1 := (O.valuation_le_one_iff π).2 hπ
    have hba : b < a := by
      by_contra h
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
      rw [pow_add, ← mul_assoc, mul_comm (O.valuation x), mul_assoc] at hab
      have h1 : O.valuation x * O.valuation π ^ d = 1 :=
        mul_left_cancel₀ (pow_ne_zero a w528902) (hab.trans (mul_one _).symm)
      exact absurd h1 (ne_of_lt (lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one' w591162 d)) hxl))
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hba
    have hvx : O.valuation x = O.valuation π ^ (d + 1) := by
      rw [add_assoc, pow_add, mul_comm (O.valuation π ^ b)] at hab
      exact mul_right_cancel₀ (pow_ne_zero b w528902) hab
    refine ⟨x / π, (O.valuation_le_one_iff _).1 ?_, by field_simp⟩
    rw [map_div₀, hvx, pow_succ, mul_div_cancel_right₀ _ w528902]
    exact pow_le_one' w591162 d
  · rintro ⟨y, hy, rfl⟩
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff y).2 hy)) hlt
/- 在非平凡赋值环中选择局部参数。 -/
theorem chooseUniformizer [CharZero k] {s : K} (hs : Transcendental k s) [FiniteDimensional k⟮s⟯ K]
    {O : ValuationSubring K} (hO : w358831 k K O) (w290170 : s ∈ O) (hx : ∃ x : K, x ∉ O) :
    ∃ π : K, Uniformizer K O π := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let A := Algebra.adjoin k ({s} : Set K)
  have : IsPrincipalIdealRing A := FiniteBasis.principalAdjoin hs
  let C := integralClosure A K
  have : IsDedekindDomain C := integralClosure.isDedekindDomain (A := A) (K := k⟮s⟯) (L := K)
  have : IsFractionRing C K := integralClosure.isFractionRing_of_finite_extension (A := A) (K := k⟮s⟯) (L := K)
  have w731079 : ∀ c : C, (c : K) ∈ O := fun c ↦ (FiniteBasis.integralAtFinite s c).2 c.2 O hO w290170
  let φ : C →+* O := (algebraMap C K).codRestrict O w731079
  let p : Ideal C := (IsLocalRing.maximalIdeal O).comap φ
  have hunit : ∀ c : C, c ∉ p → O.valuation (c : K) = 1 := fun c hc ↦ by
    have : IsUnit (φ c) := by
      simpa [p, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hc
    exact (O.valuation_eq_one_iff (φ c)).1 this
  have hp : p ≠ ⊥ := by
    intro hp
    obtain ⟨x, w538510⟩ := hx
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C) x
    apply w538510
    have w055743 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have w539633 : b ∉ p := by rw [hp, Ideal.mem_bot]; exact w055743
    rw [← O.valuation_le_one_iff, map_div₀, show O.valuation (algebraMap C K b) = 1 from hunit b w539633, div_one]
    exact (O.valuation_le_one_iff _).2 (w731079 a)
  let R := Localization.AtPrime p
  have : IsDiscreteValuationRing R := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C hp R
  have hψ : ∀ y : p.primeCompl, IsUnit (φ y) := fun y ↦
    not_not.1 fun hn ↦ y.2 ((IsLocalRing.mem_maximalIdeal _).2 hn)
  let ψ : R →+* O := IsLocalization.lift hψ
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have w462571 : ∀ c : C, c ≠ 0 → ∃ n : ℕ, O.valuation (c : K) = O.valuation ((ψ ϖ : O) : K) ^ n := by
    intro c hc
    have hc' : algebraMap C R c ≠ 0 := fun h ↦ hc (IsLocalization.injective R p.primeCompl_le_nonZeroDivisors
      (by rw [h, map_zero]))
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc' hϖ
    have hφ : φ c = ψ (algebraMap C R c) := (IsLocalization.lift_eq hψ c).symm
    have hK : (c : K) = ((ψ u : O) : K) * ((ψ ϖ : O) : K) ^ n := by
      change ((φ c : O) : K) = _
      rw [hφ, hu, map_mul, map_pow]
      rfl
    refine ⟨n, ?_⟩
    rw [hK, map_mul, map_pow, (O.valuation_eq_one_iff _).1 ((u.isUnit).map ψ), one_mul]
  set π : K := ((ψ ϖ : O) : K)
  have w762077 : ∀ x : K, x ≠ 0 → ∃ a b : ℕ, O.valuation x * O.valuation π ^ b = O.valuation π ^ a := by
    intro x hx0
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C) x
    have w055743 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hx0 (by rw [map_zero, zero_div])
    obtain ⟨m, hm⟩ := w462571 a ha0
    obtain ⟨n, hn⟩ := w462571 b w055743
    have hvb : O.valuation (algebraMap C K b) ≠ 0 :=
      (map_ne_zero _).2 ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective C K)).2 w055743)
    refine ⟨m, n, ?_⟩
    rw [map_div₀, ← show O.valuation (algebraMap C K b) = _ from hn, div_mul_cancel₀ _ hvb]
    exact hm
  obtain ⟨c, hcp, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  have w151901 : O.valuation (c : K) < 1 := (O.valuation_lt_one_iff (φ c)).1 hcp
  obtain ⟨n, hn⟩ := w462571 c hc0
  have w591162 : O.valuation π ≤ 1 := (O.valuation_le_one_iff π).2 (ψ ϖ).2
  have w143865 : n ≠ 0 := by
    rintro rfl
    rw [hn, pow_zero] at w151901
    exact lt_irrefl _ w151901
  have w528902 : O.valuation π ≠ 0 := by
    intro h
    have w697155 : (c : K) ≠ 0 := fun h' ↦ hc0 (Subtype.ext h')
    rw [h, zero_pow w143865] at hn
    exact w697155 ((map_eq_zero _).1 hn)
  have hlt : O.valuation π < 1 := by
    refine lt_of_le_of_ne w591162 fun h ↦ ?_
    rw [hn, h, one_pow] at w151901
    exact lt_irrefl _ w151901
  exact ⟨π, uniformizerOfPowers (ψ ϖ).2 hlt (fun h ↦ w528902 (by rw [h, map_zero])) w762077⟩
end UniformizersExist
open UniformizersExist in
/- 得到曲线函数域的非平凡赋值环均有局部参数。 -/
theorem uniformizersExist : UniformizersExist := by
  intro k K _ _ _ _ t ht hfin O hO hx
  rcases O.mem_or_inv_mem t with h | h
  · exact chooseUniformizer ht hO h hx
  · have ht' : Transcendental k t⁻¹ := fun h' ↦ ht (by simpa using h'.inv)
    have heq : k⟮t⁻¹⟯ = k⟮t⟯ := le_antisymm
      (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k t)))
      (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self k t⁻¹)))
    have : FiniteDimensional k⟮t⁻¹⟯ K := by rw [heq]; exact hfin
    exact chooseUniformizer ht' hO h hx
end Arithmetic.FunctionFields
end
end

/- P.M21616 · CurveFunctionFields.Submodule -/
section
noncomputable section
namespace Arithmetic.FunctionFields
namespace LocalDerivative
open Polynomial hiding map_ne_zero
open IntermediateField IsLocalRing
open scoped IntermediateField.algebraAdjoinAdjoin
variable {k K : Type} [Field k] [Field K] [Algebra k K]
/- 超越次数为一时，函数域在任一超越参数域上代数。 -/
theorem algebraicOverParameter (w592256 : Algebra.trdeg k K = 1) {π : K} (hπ : Transcendental k π) :
    Algebra.IsAlgebraic k⟮π⟯ K := by
  have hb : IsTranscendenceBasis k ![π] :=
    (algebraicIndependent_iff_transcendental.mpr hπ).isTranscendenceBasis_of_trdeg_le_of_finite
      (by rw [w592256]; simp)
  have halg := hb.isAlgebraic_field
  have hr : Set.range ![π] = {π} := by simp
  rw [hr] at halg
  exact halg
/- 单参数域是常数域上的本质有限型代数。 -/
theorem simpleEssentialFinite (t : K) : Algebra.EssFiniteType k k⟮t⟯ := by
  have : Algebra.FiniteType k (Algebra.adjoin k ({t} : Set K)) :=
    ⟨(Subalgebra.fg_top _).2 ⟨{t}, by simp⟩⟩
  have : Algebra.EssFiniteType (Algebra.adjoin k ({t} : Set K)) k⟮t⟯ :=
    .of_isLocalization k⟮t⟯ (nonZeroDivisors _)
  exact .comp k (Algebra.adjoin k ({t} : Set K)) k⟮t⟯
/- 用有限生成性将代数扩张提升为有限扩张。 -/
theorem finiteOverParameter {t π : K} (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K)
    (hπ : Transcendental k π) : FiniteDimensional k⟮π⟯ K := by
  have := algebraicOverParameter (LocalRegularity.trdegOne t ht hfin) hπ
  have := simpleEssentialFinite (k := k) t
  have : Algebra.EssFiniteType k K := .comp k k⟮t⟯ K
  have : Algebra.EssFiniteType k⟮π⟯ K := .of_comp k k⟮π⟯ K
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic
variable (k) in
/- 把赋值限制到局部参数生成的中间域。 -/
abbrev v746011 (O : ValuationSubring K) (π : K) : ValuationSubring k⟮π⟯ := O.comap (algebraMap k⟮π⟯ K)
variable (k) in
/- 限制赋值环到原赋值环的自然同态。 -/
def restrictedMap (O : ValuationSubring K) (π : K) : v746011 k O π →+* O where
  toFun r := ⟨algebraMap k⟮π⟯ K r, ValuationSubring.mem_comap.1 r.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)
/- 由自然同态赋予赋值环代数结构。 -/
instance (O : ValuationSubring K) (π : K) : Algebra (v746011 k O π) O := (restrictedMap k O π).toAlgebra
variable {O : ValuationSubring K} {π : K}
/- 赋值环之间的自然包含是局部同态。 -/
instance : IsLocalHom (algebraMap (v746011 k O π) O) := by
  refine ⟨fun r hr => ?_⟩
  obtain ⟨w, hw⟩ := hr.exists_left_inv
  have hK : (w : K) * algebraMap k⟮π⟯ K r = 1 := congrArg Subtype.val hw
  have hr0 : (r : k⟮π⟯) ≠ 0 := by
    rintro h
    rw [h, map_zero, mul_zero] at hK
    exact zero_ne_one hK
  have hinv : (r : k⟮π⟯)⁻¹ ∈ v746011 k O π := by
    rw [ValuationSubring.mem_comap, map_inv₀, ← eq_inv_of_mul_eq_one_left hK]
    exact w.2
  exact IsUnit.of_mul_eq_one (b := ⟨_, hinv⟩) (Subtype.ext (mul_inv_cancel₀ hr0))
/- 局部参数的赋值小于一。 -/
theorem uniformizerSmall (hπ : Uniformizer K O π) : O.valuation π < 1 :=
  (hπ.2.2 π hπ.1).2 ⟨1, O.one_mem, (mul_one π).symm⟩
/- 局部参数生成极大理想，因此限制赋值环的极大理想扩张后仍为极大理想。 -/
theorem mapMaximal (hπ : Uniformizer K O π) :
    (maximalIdeal (v746011 k O π)).map (algebraMap (v746011 k O π) O) = maximalIdeal O := by
  let w155602 : v746011 k O π := ⟨⟨π, mem_adjoin_simple_self k π⟩, ValuationSubring.mem_comap.2 hπ.1⟩
  have w960712 : w155602 ∈ maximalIdeal (v746011 k O π) := by
    intro hu
    have hm : algebraMap (v746011 k O π) O w155602 ∈ maximalIdeal O :=
      (ValuationSubring.valuation_lt_one_iff O _).2 (uniformizerSmall hπ)
    exact hm (hu.map _)
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun x hx => map_nonunit _ x hx) fun x hx => ?_
  rw [ValuationSubring.valuation_lt_one_iff] at hx
  obtain ⟨y, hy, hxy⟩ := (hπ.2.2 x x.2).1 hx
  have : x = algebraMap (v746011 k O π) O w155602 * ⟨y, hy⟩ := Subtype.ext hxy
  rw [this]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ w960712)
/- 常数在剩余域中的像保持特征零。 -/
theorem residueCharZero [CharZero k] (hO : w358831 k K O) :
    CharZero (ResidueField (v746011 k O π)) := by
  let f : k →+* v746011 k O π := (algebraMap k k⟮π⟯).codRestrict (v746011 k O π) fun c => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hO c
  exact charZero_of_injective_ringHom ((residue _).comp f).injective
/- 从函数域的代数性推出剩余类的代数性。 -/
theorem residueAlgebraic (halg : Algebra.IsAlgebraic k⟮π⟯ K) (u : O) :
    IsAlgebraic (ResidueField (v746011 k O π)) (residue O u) := by
  obtain ⟨p, hp0, hpu⟩ := halg.isAlgebraic (u : K)
  obtain ⟨i, hi, hmax⟩ := p.support.exists_max_image
    (fun j => O.valuation (algebraMap k⟮π⟯ K (p.coeff j))) (nonempty_support_iff.2 hp0)
  have hc : p.coeff i ≠ 0 := mem_support_iff.1 hi
  set q := p * C (p.coeff i)⁻¹ with hq
  have hqc : ∀ n, q.coeff n ∈ v746011 k O π := by
    intro n
    rw [ValuationSubring.mem_comap, hq, coeff_mul_C]
    apply ValuationSubring.mem_of_valuation_le_one
    rw [map_mul, map_mul, map_inv₀, map_inv₀]
    by_cases hn : n ∈ p.support
    · exact mul_inv_le_one_of_le₀ (hmax n hn) zero_le
    · rw [notMem_support_iff.1 hn]
      simp
  obtain ⟨q', hq'⟩ := (mem_lifts (f := (v746011 k O π).subtype) q).1 ((lifts_iff_coeff_lifts q).2 fun n => ⟨⟨_, hqc n⟩, rfl⟩)
  have w751579 : q'.coeff i = 1 := by
    apply Subtype.ext
    have h := congrArg (AddMonoidAlgebra.coeff · i) hq'
    simpa [coeff_map, hq, coeff_mul_C, hc] using h
  refine ⟨q'.map (residue _), fun h => ?_, ?_⟩
  · have h' := congrArg (AddMonoidAlgebra.coeff · i) h
    simp [coeff_map, w751579] at h'
  · have h1 : (algebraMap (ResidueField (v746011 k O π)) (ResidueField O)).comp (residue _) =
        (residue O).comp (algebraMap (v746011 k O π) O) := RingHom.ext fun x => by simp
    have h2 : O.subtype.comp (algebraMap (v746011 k O π) O) =
        (algebraMap k⟮π⟯ K).comp (v746011 k O π).subtype := RingHom.ext fun _ => rfl
    have h3 : q'.eval₂ (algebraMap (v746011 k O π) O) u = 0 := by
      apply Subtype.ext
      have h := Polynomial.hom_eval₂ q' (algebraMap (v746011 k O π) O) O.subtype u
      rw [h2, ← eval₂_map, hq'] at h
      rw [ZeroMemClass.coe_zero]
      refine h.trans ?_
      rw [← aeval_def]
      change aeval (u : K) q = 0
      rw [hq, aeval_mul, hpu, zero_mul]
    rw [aeval_def, eval₂_map, h1, ← Polynomial.hom_eval₂, h3, map_zero]
/- 特征零下剩余域扩张可分。 -/
theorem residueSeparable [CharZero k] (hO : w358831 k K O) (halg : Algebra.IsAlgebraic k⟮π⟯ K) :
    Algebra.IsSeparable (ResidueField (v746011 k O π)) (ResidueField O) := by
  have := residueCharZero (π := π) hO
  have : Algebra.IsAlgebraic (ResidueField (v746011 k O π)) (ResidueField O) :=
    ⟨fun x => by
      obtain ⟨u, rfl⟩ := residue_surjective x
      exact residueAlgebraic halg u⟩
  exact Algebra.IsAlgebraic.isSeparable_of_perfectField
variable (k) in
/- 取由局部参数微分生成的赋值环子模。 -/
abbrev uniformizerSpan (O : ValuationSubring K) (π : K) : Submodule O Ω[K⁄k] :=
  Submodule.span O {KaehlerDifferential.D k K π}
/- 该子模对赋值环元素的标量乘法封闭。 -/
theorem mulInSpan {a : K} (ha : a ∈ O) {w : Ω[K⁄k]} (hw : w ∈ uniformizerSpan k O π) :
    a • w ∈ uniformizerSpan k O π := by
  have h := Submodule.smul_mem _ (⟨a, ha⟩ : O) hw
  rwa [← algebraMap_smul K] at h
/- 用局部参数微分的倍数刻画子模中的元素。 -/
theorem memSpan {w : Ω[K⁄k]} :
    w ∈ uniformizerSpan k O π ↔ ∃ a ∈ O, w = a • KaehlerDifferential.D k K π := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, (algebraMap_smul K a _).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, (algebraMap_smul K (⟨a, ha⟩ : O) _).symm⟩
/- 用莱布尼茨法则证明乘积的微分仍在子模中。 -/
theorem productInSpan {a b : K} (ha : a ∈ O) (hb : b ∈ O)
    (w838079 : KaehlerDifferential.D k K a ∈ uniformizerSpan k O π)
    (w826361 : KaehlerDifferential.D k K b ∈ uniformizerSpan k O π) :
    KaehlerDifferential.D k K (a * b) ∈ uniformizerSpan k O π := by
  rw [Derivation.leibniz]
  exact add_mem (mulInSpan ha w826361) (mulInSpan hb w838079)
/- 用逆元求导公式证明单位的逆的微分仍在子模中。 -/
theorem inverseInSpan {a : K} (ha : a⁻¹ ∈ O) (w838079 : KaehlerDifferential.D k K a ∈ uniformizerSpan k O π) :
    KaehlerDifferential.D k K a⁻¹ ∈ uniformizerSpan k O π := by
  rw [Derivation.leibniz_inv]
  exact mulInSpan (neg_mem (pow_mem ha 2)) w838079
/- 多项式在局部参数处的值属于赋值环。 -/
theorem w713358 (hO : w358831 k K O) (w997113 : π ∈ O) (p : k[X]) : aeval π p ∈ O := by
  let A : Subalgebra k K := { O.toSubring with algebraMap_mem' := hO }
  have h := (aeval (⟨π, w997113⟩ : A) p).2
  rw [aeval_subalgebra_coe] at h
  exact h
/- 多项式在局部参数处的微分属于指定子模。 -/
theorem evalDerivativeMem (hO : w358831 k K O) (w997113 : π ∈ O) (p : k[X]) :
    KaehlerDifferential.D k K (aeval π p) ∈ uniformizerSpan k O π := by
  rw [Derivation.map_aeval]
  exact mulInSpan (w713358 hO w997113 _) (Submodule.subset_span rfl)
/- 非零常数的赋值为一。 -/
theorem constantValue (hO : w358831 k K O) {c : k} (hc : c ≠ 0) :
    O.valuation (algebraMap k K c) = 1 := by
  have hu : IsUnit (⟨_, hO c⟩ : O) := IsUnit.of_mul_eq_one (b := ⟨_, hO c⁻¹⟩)
    (Subtype.ext (by simp [hc]))
  exact (O.valuation_eq_one_iff _).1 hu
/- 常数项非零的多项式在局部参数处取值为单位。 -/
theorem coprimeUnit (hO : w358831 k K O) (hπ : Uniformizer K O π) {f : k[X]}
    (hf : f.coeff 0 ≠ 0) : O.valuation (aeval π f) = 1 := by
  obtain ⟨g, hg⟩ := X_dvd_sub_C (p := f)
  have hf' : aeval π f = algebraMap k K (f.coeff 0) + π * aeval π g := by
    have h := congrArg (aeval π) hg
    rw [map_sub, aeval_C, map_mul, aeval_X] at h
    rw [← h]
    ring
  have hc := constantValue hO hf
  rw [hf', Valuation.map_add_eq_of_lt_left, hc]
  rw [hc, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (O.valuation_le_one ⟨_, w713358 hO hπ.1 g⟩))
    (uniformizerSmall hπ)
/- 证明限制赋值环的每个元素的微分属于指定子模。 -/
theorem rationalDerivativeMem (hO : w358831 k K O) (hπ : Uniformizer K O π) (r : k⟮π⟯)
    (hr : (r : K) ∈ O) : KaehlerDifferential.D k K (r : K) ∈ uniformizerSpan k O π := by
  obtain ⟨p, q, hpq⟩ := (mem_adjoin_simple_iff k (r : K)).1 r.2
  by_cases hp : p = 0
  · rw [hpq, hp, map_zero, zero_div, map_zero]
    exact zero_mem _
  by_cases hq : q = 0
  · rw [hpq, hq, map_zero, div_zero, map_zero]
    exact zero_mem _
  obtain ⟨p₀, hp₀, hpX⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  obtain ⟨q₀, hq₀, hqX⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq 0
  rw [map_zero, sub_zero] at hp₀ hpX hq₀ hqX
  have w940719 := coprimeUnit hO hπ (fun h => hpX (X_dvd_iff.2 h))
  have w734758 := coprimeUnit hO hπ (fun h => hqX (X_dvd_iff.2 h))
  have w307765 : aeval π q₀ ≠ 0 := fun h => by
    rw [h, map_zero] at w734758
    exact zero_ne_one w734758
  have w452736 : π ≠ 0 := hπ.2.1
  set b := p.rootMultiplicity 0
  set a := q.rootMultiplicity 0
  have hr' : (r : K) * (π ^ a * aeval π q₀) = π ^ b * aeval π p₀ := by
    rw [hpq, hp₀, hq₀, map_mul, map_mul, map_pow, map_pow, aeval_X]
    field_simp
  have hab : a ≤ b := by
    have w573381 := congrArg O.valuation hr'
    simp only [map_mul, map_pow, w940719, w734758, mul_one] at w573381
    have hle : O.valuation π ^ b ≤ O.valuation π ^ a := by
      rw [← w573381]
      exact mul_le_of_le_one_left' (O.valuation_le_one ⟨_, hr⟩)
    exact (pow_le_pow_iff_right_of_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 w452736))
      (uniformizerSmall hπ)).1 hle
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hab
  have w240091 : (r : K) = aeval π (X ^ c * p₀) * (aeval π q₀)⁻¹ := by
    rw [hc, pow_add] at hr'
    have h1 : (r : K) * aeval π q₀ = π ^ c * aeval π p₀ :=
      mul_left_cancel₀ (pow_ne_zero a w452736) (by linear_combination hr')
    rw [map_mul, map_pow, aeval_X, eq_mul_inv_iff_mul_eq₀ w307765]
    exact h1
  rw [w240091]
  have hinv : (aeval π q₀)⁻¹ ∈ O := O.mem_of_valuation_le_one _ (by rw [map_inv₀, w734758, inv_one])
  exact productInSpan (w713358 hO hπ.1 _) hinv (evalDerivativeMem hO hπ.1 _)
    (inverseInSpan hinv (evalDerivativeMem hO hπ.1 _))
/- 用赋值为一的整元清除分母。 -/
theorem denominatorUnit [CharZero k] (hO : w358831 k K O) (w997113 : π ∈ O) (w647456 : Transcendental k π)
    [FiniteDimensional k⟮π⟯ K] (u : K) (hu : u ∈ O) :
    ∃ b ∈ integralClosure (Algebra.adjoin k ({π} : Set K)) K,
      ∃ c ∈ integralClosure (Algebra.adjoin k ({π} : Set K)) K, O.valuation c = 1 ∧ u * c = b := by
  have := FiniteBasis.principalAdjoin w647456
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  set A := Algebra.adjoin k ({π} : Set K)
  set C := integralClosure A K
  have : IsDedekindDomain C := integralClosure.isDedekindDomain A k⟮π⟯ K
  have : IsFractionRing C K := IsIntegralClosure.isFractionRing_of_finite_extension A k⟮π⟯ K C
  have w731079 : ∀ c : C, (c : K) ∈ O := fun c => (FiniteBasis.integralAtFinite π c).2 c.2 O hO w997113
  let J : FractionalIdeal (nonZeroDivisors C) K := 1 ⊔ FractionalIdeal.spanSingleton _ u
  have w513829 : (J : Submodule C K) = 1 ⊔ Submodule.span C {u} := by
    simp [J]
  have w562617 : (1 : K) ∈ J := by
    rw [← FractionalIdeal.mem_coeToSubmodule, w513829]
    exact Submodule.mem_sup_left (Submodule.mem_one.2 ⟨1, map_one _⟩)
  have w556180 : u ∈ J := by
    rw [← FractionalIdeal.mem_coeToSubmodule, w513829]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)
  have w632629 : J ≠ 0 := fun h => by
    rw [h, FractionalIdeal.mem_zero_iff] at w562617
    exact one_ne_zero w562617
  have w417243 : ∀ y ∈ J, y ∈ O := by
    intro y hy
    rw [← FractionalIdeal.mem_coeToSubmodule, w513829, Submodule.mem_sup] at hy
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := hy
    obtain ⟨c₁, rfl⟩ := Submodule.mem_one.1 hy₁
    obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.1 hy₂
    refine add_mem (w731079 c₁) ?_
    rw [Algebra.smul_def]
    exact mul_mem (w731079 c₂) hu
  have key : ∃ x ∈ J⁻¹, ¬ O.valuation x < 1 := by
    by_contra! w264725
    have h1 : (1 : K) ∈ J * J⁻¹ := by
      rw [mul_inv_cancel₀ w632629]
      exact FractionalIdeal.one_mem_one _
    have : O.valuation (1 : K) < 1 := by
      refine FractionalIdeal.mul_induction_on h1 (fun i hi j hj => ?_) (fun x y hx hy => ?_)
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (O.valuation_le_one ⟨i, w417243 i hi⟩)) (w264725 j hj)
      · exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)
    rw [map_one] at this
    exact lt_irrefl _ this
  obtain ⟨x, hx, hxv⟩ := key
  rw [FractionalIdeal.mem_inv_iff w632629] at hx
  obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff _).1 (hx 1 w562617)
  obtain ⟨b, hb⟩ := (FractionalIdeal.mem_one_iff _).1 (hx u w556180)
  rw [mul_one] at hc
  refine ⟨b, b.2, c, c.2, ?_, ?_⟩
  · have hc' : (c : K) = x := hc
    rw [hc']
    exact le_antisymm (O.valuation_le_one ⟨x, hc' ▸ w731079 c⟩) (not_lt.1 hxv)
  · have hc' : (c : K) = x := hc
    have hb' : (b : K) = x * u := hb
    rw [hc', hb', mul_comm]
/- 赋值环是限制赋值环上的本质有限型代数。 -/
theorem valuationEssentialFinite [CharZero k] (hO : w358831 k K O) (w997113 : π ∈ O)
    (w647456 : Transcendental k π) [FiniteDimensional k⟮π⟯ K] : Algebra.EssFiniteType (v746011 k O π) O := by
  have := FiniteBasis.principalAdjoin w647456
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  set A := Algebra.adjoin k ({π} : Set K)
  set C := integralClosure A K
  have : Module.Finite A C := IsIntegralClosure.finite A k⟮π⟯ K C
  have w731079 : ∀ c : C, (c : K) ∈ O := fun c => (FiniteBasis.integralAtFinite π c).2 c.2 O hO w997113
  obtain ⟨g, hg⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra A C).FG)
  let tov129527 : C → O := fun c => ⟨c, w731079 c⟩
  classical
  have hmem : ∀ c : C, tov129527 c ∈ Algebra.adjoin (v746011 k O π) ((g.image tov129527 : Finset O) : Set O) := by
    intro c
    have hc : c ∈ Algebra.adjoin A (g : Set C) := hg ▸ Algebra.mem_top
    induction hc using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx))
    | algebraMap a =>
      let r : v746011 k O π := ⟨⟨(a : K), IntermediateField.algebra_adjoin_le_adjoin k _ a.2⟩,
        ValuationSubring.mem_comap.2 (w731079 (algebraMap A C a))⟩
      have : tov129527 (algebraMap A C a) = algebraMap (v746011 k O π) O r := rfl
      rw [this]
      exact Subalgebra.algebraMap_mem _ r
    | add x y _ _ hx hy =>
      have : tov129527 (x + y) = tov129527 x + tov129527 y := rfl
      rw [this]
      exact add_mem hx hy
    | mul x y _ _ hx hy =>
      have : tov129527 (x * y) = tov129527 x * tov129527 y := rfl
      rw [this]
      exact mul_mem hx hy
  rw [Algebra.essFiniteType_iff]
  refine ⟨g.image tov129527, fun u => ?_⟩
  obtain ⟨b, hb, c, hc, hvc, hbc⟩ := denominatorUnit hO w997113 w647456 u u.2
  refine ⟨tov129527 ⟨c, hc⟩, hmem _, (O.valuation_eq_one_iff _).2 hvc, ?_⟩
  have : u * tov129527 ⟨c, hc⟩ = tov129527 ⟨b, hb⟩ := Subtype.ext hbc
  rw [this]
  exact hmem _
end LocalDerivative
open LocalDerivative in
/- 用剩余域可分性证明对局部参数求导保持赋值环。 -/
theorem localDerivative : LocalDerivative := by
  intro k K _ _ _ _ t ht hfin O π hO hπ u hu
  have w647456 := LocalRegularity.uniformizerTranscendental hO hπ
  have w592256 := LocalRegularity.trdegOne t ht hfin
  have halg := algebraicOverParameter w592256 w647456
  have := finiteOverParameter ht hfin w647456
  obtain ⟨bas, w156263⟩ := DifferentialLine.basisOfTranscendental w592256 π w647456
  have w372603 : KaehlerDifferential.D k K π ≠ 0 := w156263 ▸ bas.ne_zero ()
  have := valuationEssentialFinite hO hπ.1 w647456
  have := residueSeparable (π := π) hO halg
  have : Algebra.FormallyUnramified (v746011 k O π) O := .of_map_maximalIdeal (mapMaximal hπ)
  have w264725 : ∀ w : Ω[O⁄ℤ], KaehlerDifferential.map ℤ k O K w ∈ uniformizerSpan k O π := by
    intro w
    obtain ⟨x, rfl⟩ := (KaehlerDifferential.exact_mapBaseChange_map ℤ (v746011 k O π) O w).1
      (Subsingleton.elim _ _)
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [map_add, map_add]
      exact add_mem hx hy
    | tmul o w' =>
      rw [KaehlerDifferential.mapBaseChange_tmul, map_smul]
      refine Submodule.smul_mem _ o ?_
      have hw' : w' ∈ Submodule.span (v746011 k O π) (Set.range (KaehlerDifferential.D ℤ (v746011 k O π))) := by
        rw [KaehlerDifferential.span_range_derivation]
        trivial
      induction hw' using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨r, rfl⟩ := hw
        rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D]
        exact rationalDerivativeMem hO hπ r.1 (ValuationSubring.mem_comap.1 r.2)
      | zero => simp
      | add x y _ _ hx hy =>
        rw [map_add, map_add]
        exact add_mem hx hy
      | smul r x _ hx =>
        rw [map_smul, ← algebraMap_smul O r, map_smul]
        exact Submodule.smul_mem _ _ hx
  obtain ⟨a, ha, w575570⟩ := memSpan.1 (by simpa using w264725 (KaehlerDifferential.D ℤ O ⟨u, hu⟩))
  have hD := LocalRegularity.expressDifferential ⟨a, w575570⟩
  have h0 : (derivativeIn k K π u - a) • KaehlerDifferential.D k K π = 0 := by
    rw [sub_smul, ← hD, ← w575570, sub_self]
  rw [sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right w372603)]
  exact ha
end Arithmetic.FunctionFields
end
end

/- P.M21428 · CurveFunctionFields.HpAlgebraMap -/
section
noncomputable section
namespace Arithmetic.FunctionFields
open nonZeroDivisors
/- 在零特征代数情形用素理想的分歧指数控制不同理想的重数。 -/
theorem differentBound : DifferentBound := by
  intro A B _ _ _ _ _ _ _ _ _ _ p _ P _ e hp he hPe w755133
  let _ := FractionRing.liftAlgebra A (FractionRing B)
  let _ := FractionRing.isScalarTower_liftAlgebra A (FractionRing B)
  obtain ⟨Q, hQ⟩ := hPe
  have hp' : p.map (algebraMap A B) ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective A B)).not.mpr hp
  have w417569 : P ≠ ⊥ := by
    rintro rfl
    apply hp'
    rw [hQ, ← Ideal.zero_eq_bot, zero_pow he.ne', zero_mul]
  have hPQ : ¬ P ∣ Q := by
    rintro ⟨R, rfl⟩
    exact w755133 ⟨R, by rw [hQ, pow_succ, mul_assoc]⟩
  have w371800 : Prime P := (Ideal.prime_iff_isPrime w417569).mpr inferInstance
  have hcop : IsCoprime (P ^ e) Q := by
    rw [← w371800.irreducible.gcd_eq_one_iff, ← Ideal.isCoprime_iff_gcd] at hPQ
    exact hPQ.pow_left
  have : CharZero A := algebraRat.charZero A
  have : CharZero (FractionRing A) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective A (FractionRing A))
  have : IsLocalization (Algebra.algebraMapSubmonoid B A⁰) (FractionRing B) :=
    IsIntegralClosure.isLocalization _ (FractionRing A) _ _
  have : FiniteDimensional (FractionRing A) (FractionRing B) := .of_isLocalization A B A⁰
  have : Algebra.IsSeparable (FractionRing A) (FractionRing B) := inferInstance
  let := Ideal.Quotient.field p
  have : CharZero (A ⧸ p) := algebraRat.charZero (A ⧸ p)
  let : Algebra (A ⧸ p) (B ⧸ P ^ e) := Ideal.Quotient.algebraQuotientOfLEComap (by
    rw [← Ideal.map_le_iff_le_comap, hQ]
    exact Ideal.mul_le_left)
  let : Algebra (A ⧸ p) (B ⧸ Q) := Ideal.Quotient.algebraQuotientOfLEComap (by
    rw [← Ideal.map_le_iff_le_comap, hQ]
    exact Ideal.mul_le_right)
  have : IsScalarTower A (A ⧸ p) (B ⧸ P ^ e) := .of_algebraMap_eq' rfl
  have : IsScalarTower A (A ⧸ p) (B ⧸ Q) := .of_algebraMap_eq' rfl
  have : Module.Finite (A ⧸ p) (B ⧸ P ^ e) := .of_restrictScalars_finite A _ _
  have : Module.Finite (A ⧸ p) (B ⧸ Q) := .of_restrictScalars_finite A _ _
  have : Nontrivial (B ⧸ P ^ e) :=
    Ideal.Quotient.nontrivial_iff.mpr
      (ne_top_of_le_ne_top (Ideal.IsPrime.ne_top ‹_›) (Ideal.pow_le_self he.ne'))
  let f : (B ⧸ p.map (algebraMap A B)) ≃ₐ[A ⧸ p] ((B ⧸ P ^ e) × B ⧸ Q) :=
    { __ := (Ideal.quotEquivOfEq hQ).trans (Ideal.quotientMulEquivQuotientProd (P ^ e) Q hcop),
      commutes' := Quotient.ind fun _ ↦ rfl }
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (f.symm (1, 0))
  refine not_dvd_differentIdeal_of_intTrace_notMem A (P ^ e) Q hQ.symm x ?_ ?_
  · have := congr((f $hx).2)
    simp only [AlgEquiv.apply_symm_apply] at this
    simpa [f, Ideal.Quotient.eq_zero_iff_mem] using this
  · rw [← Ideal.Quotient.eq_zero_iff_mem, ← Algebra.trace_quotient_eq_of_isDedekindDomain,
      hx, Algebra.trace_eq_of_algEquiv, Algebra.trace_prod_apply, map_zero, add_zero,
      ← map_one (algebraMap (A ⧸ p) (B ⧸ P ^ e)), Algebra.trace_algebraMap, nsmul_one]
    exact Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
end Arithmetic.FunctionFields
end
end

/- P.M75495 · CurveFunctionFields.LocalRing -/
section
noncomputable section
namespace Arithmetic.FunctionFields
namespace LocalTraceDuality
open Polynomial hiding map_ne_zero
open IntermediateField
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (t : K) (P : k[X])
/- 代入参数得到多项式环在参数域上的代数结构。 -/
local instance polynomialAlgebra : Algebra k[X] k⟮t⟯ := (aeval (AdjoinSimple.gen k t)).toRingHom.toAlgebra
/- 将参数域中的代数映射写为原域中的多项式代入。 -/
theorem coePolynomialMap (a : k[X]) : ((algebraMap k[X] k⟮t⟯ a : k⟮t⟯) : K) = aeval t a :=
  AdjoinSimple.coe_aeval_gen_apply k t a
/- 代入赋值环内的参数仍得到赋值环元素。 -/
theorem w713358 (O : ValuationSubring K) (hk : w358831 k K O) (hO : t ∈ O) (a : k[X]) :
    aeval t a ∈ O := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c => rw [aeval_monomial]; exact mul_mem (hk c) (pow_mem hO n)
/- 分母未被指定素多项式整除时，代入值为单位。 -/
theorem valuationUnit (hP : Irreducible P) (O : ValuationSubring K) (hO : AbovePolynomial k K t P O)
    (b : k[X]) (hb : ¬ P ∣ b) : O.valuation (aeval t b) = 1 := by
  obtain ⟨u, v, huv⟩ := (hP.coprime_iff_not_dvd).mpr hb
  have h1 : aeval t v * aeval t b = 1 - aeval t u * aeval t P := by
    rw [← map_mul, ← map_mul, eq_sub_iff_add_eq, ← map_add, add_comm, huv, map_one]
  have hlt : O.valuation (aeval t u * aeval t P) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left'
      ((O.valuation_le_one_iff _).mpr (w713358 k t O hO.1 hO.2.1 u))) hO.2.2
  have h2 : O.valuation (aeval t v * aeval t b) = 1 := by
    rw [h1, Valuation.map_one_sub_of_lt _ hlt]
  have w573381 := (O.valuation_le_one_iff _).mpr (w713358 k t O hO.1 hO.2.1 v)
  have hb' := (O.valuation_le_one_iff _).mpr (w713358 k t O hO.1 hO.2.1 b)
  rw [map_mul] at h2
  exact le_antisymm hb' (h2 ▸ mul_le_of_le_one_left' w573381)
/- 由赋值环整闭性把整元纳入赋值环。 -/
theorem integralMem (R : Type*) [CommRing R] [Algebra R K] (O : ValuationSubring K)
    (hR : ∀ r, algebraMap R K r ∈ O) {x : K} (hx : IsIntegral R x) : x ∈ O := by
  have : IsFractionRing O.toSubring K := inferInstanceAs (IsFractionRing O K)
  have : IsIntegrallyClosedIn O.toSubring K :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn K).mp inferInstance
  exact (Subring.integralClosure_le_iff (T := O.toSubring)).mpr hR hx
variable [ht : Fact (Transcendental k t)] [hP : Fact (Irreducible P)]
/- 超越参数生成的中间域是多项式环的分式域。 -/
local instance parameterFractionField : IsFractionRing k[X] k⟮t⟯ := by
  have : FaithfulSMul k[X] k⟮t⟯ := by
    rw [faithfulSMul_iff_algebraMap_injective]
    intro a b h
    have := congrArg (fun x : k⟮t⟯ => (x : K)) h
    simp only [coePolynomialMap] at this
    exact (transcendental_iff_injective.mp ht.out) this
  refine IsFractionRing.of_field _ _ fun z => ?_
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := k) (α := t) (z : K)).mp z.2
  exact ⟨r, s, Subtype.ext (by simpa [coePolynomialMap] using hrs)⟩
include hP in
/- 不可约多项式生成素理想。 -/
local instance spanPrime : (Ideal.span {P}).IsPrime :=
  (Ideal.span_singleton_prime hP.out.ne_zero).mpr hP.out.prime
/- 素理想的补集中的每个元素均非零因子。 -/
theorem complementRegular : (Ideal.span {P}).primeCompl ≤ nonZeroDivisors k[X] := fun _ hx =>
  mem_nonZeroDivisors_of_ne_zero (by rintro rfl; exact hx (Ideal.zero_mem _))
/- 在参数域中取多项式环关于指定素理想的局部化。 -/
abbrev primeRing : Subalgebra k[X] k⟮t⟯ :=
  Localization.subalgebra.ofField k⟮t⟯ (Ideal.span {P}).primeCompl (complementRegular k P)
/- 验证该子代数满足素理想局部化的泛性质。 -/
instance : IsLocalization.AtPrime (primeRing k t P) (Ideal.span {P}) :=
  Localization.subalgebra.isLocalization_ofField _ _ _
/- 参数域是该局部环的分式域。 -/
instance : IsFractionRing (primeRing k t P) k⟮t⟯ :=
  Localization.subalgebra.isFractionRing_ofField _ _ _
/- 指定非零素理想的局部化是离散赋值环。 -/
instance : IsDiscreteValuationRing (primeRing k t P) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain k[X] (P := Ideal.span {P})
    (by rw [Ne, Ideal.span_singleton_eq_bot]; exact hP.out.ne_zero) _
/- 局部环中的分式代入为分子分母代入值的商。 -/
theorem evalLocalizedFraction (c : k[X]) (s : (Ideal.span {P}).primeCompl) :
    (((IsLocalization.mk' (primeRing k t P) c s : primeRing k t P) : k⟮t⟯) : K) =
      aeval t c / aeval t (s : k[X]) := by
  have h := IsLocalization.mk'_spec (primeRing k t P) c s
  have h' := congrArg (fun x : primeRing k t P => ((x : k⟮t⟯) : K)) h
  simp only [Subalgebra.coe_mul, IntermediateField.coe_mul, Subalgebra.coe_algebraMap] at h'
  have hs : aeval t (s : k[X]) ≠ 0 := by
    intro h0
    exact s.2 (by rw [(transcendental_iff.mp ht.out) _ h0]; exact Ideal.zero_mem _)
  rw [eq_div_iff hs]
  simpa [coePolynomialMap] using h'
/- 以分母不被指定素元整除刻画局部环的像。 -/
theorem memPrimeRing (x : K) :
    (∃ a : primeRing k t P, ((a : k⟮t⟯) : K) = x) ↔
      ∃ a b : k[X], ¬ P ∣ b ∧ x = aeval t a / aeval t b := by
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Ideal.span {P}).primeCompl a
    refine ⟨c, s, fun h => s.2 (Ideal.mem_span_singleton.mpr h), evalLocalizedFraction k t P c s⟩
  · rintro ⟨a, b, hb, rfl⟩
    have hb' : b ∈ (Ideal.span {P}).primeCompl := fun h => hb (Ideal.mem_span_singleton.mp h)
    exact ⟨IsLocalization.mk' _ a ⟨b, hb'⟩, evalLocalizedFraction k t P a _⟩
/- 局部环到原域的代数映射就是两次自然包含。 -/
theorem coePrimeRing (a : primeRing k t P) :
    algebraMap (primeRing k t P) K a = ((a : k⟮t⟯) : K) := rfl
/- 该素元上方的赋值环包含局部化的像。 -/
theorem primeRingMem (O : ValuationSubring K) (hO : AbovePolynomial k K t P O) (a : primeRing k t P) :
    ((a : k⟮t⟯) : K) ∈ O := by
  obtain ⟨c, b, hb, hx⟩ := (memPrimeRing k t P _).mp ⟨a, rfl⟩
  rw [hx, div_eq_mul_inv]
  refine mul_mem (w713358 k t O hO.1 hO.2.1 c) ((O.valuation_le_one_iff _).mp ?_)
  rw [map_inv₀, valuationUnit k t P hP.out O hO b hb, inv_one]
/- 从包含局部环及素元赋值小于一推出赋值环位于其上方。 -/
theorem aboveOfContains (V : ValuationSubring K) (hA : ∀ a : primeRing k t P, ((a : k⟮t⟯) : K) ∈ V)
    (hlt : V.valuation (aeval t P) < 1) : AbovePolynomial k K t P V := by
  have w724196 : ∀ a : k[X], aeval t a ∈ V := fun a => by
    simpa [coePolynomialMap] using hA (algebraMap k[X] _ a)
  exact ⟨fun c => by simpa using w724196 (C c), by simpa using w724196 X, hlt⟩
variable [FiniteDimensional k⟮t⟯ K]
/- 将所有上方赋值环的交刻画为局部化的整闭包。 -/
theorem integralAtPrime (x : K) : x ∈ regularAbove k K t P ↔ IsIntegral (primeRing k t P) x := by
  refine ⟨fun hx => ?_, fun hint O hO => integralMem _ O (primeRingMem k t P O hO) hint⟩
  by_contra hint
  have hxB : x ∉ (integralClosure (primeRing k t P) K).toSubring := hint
  obtain ⟨V, w648258, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxB
  have hA : ∀ a : primeRing k t P, ((a : k⟮t⟯) : K) ∈ V := fun a =>
    w648258 ((integralClosure (primeRing k t P) K).algebraMap_mem a)
  have w724196 : ∀ a : k[X], aeval t a ∈ V := fun a => by
    simpa [coePolynomialMap] using hA (algebraMap k[X] _ a)
  have hk : w358831 k K V := fun c => by simpa using w724196 (C c)
  have htV : t ∈ V := by simpa using w724196 X
  refine hxV (hx V ⟨hk, htV, ?_⟩)
  by_contra hlt
  have h1 : V.valuation (aeval t P) = 1 :=
    le_antisymm ((V.valuation_le_one_iff _).mpr (w724196 P)) (not_lt.mp hlt)
  refine hxV (integralMem k⟮t⟯ V (fun e => ?_) (IsIntegral.of_finite k⟮t⟯ x))
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := k) (α := t) (e : K)).mp e.2
  change (e : K) ∈ V
  rw [hrs]
  by_cases hs : s = 0
  · simp [hs]
  obtain ⟨n, b, hb, rfl⟩ := WfDvdMonoid.max_power_factor hs hP.out
  obtain ⟨a, ha⟩ := (memPrimeRing k t P (aeval t r / aeval t b)).mpr ⟨r, b, hb, rfl⟩
  rw [map_mul, map_pow, mul_comm, ← div_div, div_eq_mul_inv (aeval t r / aeval t b), ← ha]
  refine mul_mem (hA a) ((V.valuation_le_one_iff _).mp ?_)
  rw [map_inv₀, map_pow, h1, one_pow, inv_one]
variable [CharZero k]
/- 特征零保证参数域上的扩张可分。 -/
instance : Algebra.IsSeparable k⟮t⟯ K := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮t⟯).injective
  infer_instance
/- 指定整闭包上的自然代数结构。 -/
local instance chosenAlgebra : Algebra (primeRing k t P) (integralClosure (primeRing k t P) K) :=
  Subalgebra.algebra (integralClosure (primeRing k t P) K)
/- 在有限可分扩张中局部环的整闭包为戴德金环。 -/
instance : IsDedekindDomain (integralClosure (primeRing k t P) K) :=
  integralClosure.isDedekindDomain (primeRing k t P) k⟮t⟯ K
/- 整闭包以原函数域为分式域。 -/
instance : IsFractionRing (integralClosure (primeRing k t P) K) K :=
  integralClosure.isFractionRing_of_finite_extension k⟮t⟯ K
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 160000 in
/- 整闭包是局部基环上的有限模。 -/
instance : Module.Finite (primeRing k t P) (integralClosure (primeRing k t P) K) :=
  IsIntegralClosure.finite (primeRing k t P) k⟮t⟯ K (integralClosure (primeRing k t P) K)
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 160000 in
/- 整闭包嵌入域，从而是基环上的无挠模。 -/
instance : Module.IsTorsionFree (primeRing k t P) (integralClosure (primeRing k t P) K) := by
  refine (Module.isTorsionFree_iff_algebraMap_injective (R := primeRing k t P) (A := integralClosure (primeRing k t P) K)).mpr fun a b h => ?_
  have h' := congrArg (fun x : integralClosure (primeRing k t P) K => (x : K)) h
  exact Subtype.ext (Subtype.ext h')
end LocalTraceDuality
section Dedekind
namespace LocalTraceDuality
open UniqueFactorizationMonoid
variable {R : Type*} [CommRing R] [IsDedekindDomain R] [DecidableEq (Ideal R)]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 160000 in
/- 素理想幂的整除关系等价于其指数不超过分解中的重数。 -/
theorem powDivides {Q I : Ideal R} [hQ : Q.IsPrime] (w307765 : Q ≠ ⊥) (hI : I ≠ ⊥) (n : ℕ) :
    Q ^ n ∣ I ↔ n ≤ Multiset.count Q (normalizedFactors I) := by
  have hirr : Irreducible Q := (Ideal.prime_of_isPrime w307765 hQ).irreducible
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hirr hI, normalize_eq,
    Nat.cast_le]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 160000 in
/- 非零理想可由各素理想的重数唯一确定。 -/
theorem eqByMultiplicities {I J : Ideal R} (hI : I ≠ ⊥) (w513829 : J ≠ ⊥)
    (h : ∀ Q : Ideal R, Q.IsPrime → Q ≠ ⊥ →
      Multiset.count Q (normalizedFactors I) = Multiset.count Q (normalizedFactors J)) : I = J := by
  have hf : normalizedFactors I = normalizedFactors J := by
    ext Q
    by_cases hQ : Q ∈ normalizedFactors I ∨ Q ∈ normalizedFactors J
    · have hp : Prime Q := by
        rcases hQ with hQ | hQ <;> exact prime_of_normalized_factor Q hQ
      exact h Q (Ideal.isPrime_of_prime hp) (by simpa using hp.ne_zero)
    · push Not at hQ
      rw [Multiset.count_eq_zero.mpr hQ.1, Multiset.count_eq_zero.mpr hQ.2]
  exact associated_iff_eq.mp ((prod_normalizedFactors hI).symm.trans
    (hf ▸ prod_normalizedFactors w513829))
omit [DecidableEq (Ideal R)] in
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 160000 in
/- 非零理想的根理想不含重复素因子。 -/
theorem squareNotDivide {Q I : Ideal R} [hQ : Q.IsPrime] (w307765 : Q ≠ ⊥) (hI : I ≠ ⊥) :
    ¬ Q ^ 2 ∣ I.radical := by
  rintro ⟨C, hC⟩
  have hR : I.radical ≠ ⊥ := fun h => hI (le_bot_iff.mp (h ▸ Ideal.le_radical))
  have w819175 : C ≠ ⊥ := by rintro rfl; exact hR (by rw [hC, Ideal.mul_bot])
  have hle : Q * C ≤ I.radical := by
    intro x hx
    have hx2 : x ^ 2 ∈ I.radical := by
      have := Ideal.pow_mem_pow hx 2
      rw [mul_pow] at this
      rw [hC]
      exact Ideal.mul_mono_right (Ideal.pow_le_self two_ne_zero) this
    have hx' : x ∈ I.radical.radical := ⟨2, hx2⟩
    rwa [Ideal.radical_idem] at hx'
  rw [hC, ← Ideal.dvd_iff_le, pow_two, mul_assoc] at hle
  have w611706 : Q * C ≠ 0 := mul_ne_zero (by simpa using w307765) (by simpa using w819175)
  have h1 : Q * (Q * C) ∣ 1 * (Q * C) := by rwa [one_mul]
  exact hQ.ne_top (Ideal.isUnit_iff.mp (isUnit_of_dvd_one ((mul_dvd_mul_iff_right w611706).mp h1)))
end LocalTraceDuality
end Dedekind
namespace LocalTraceDuality
open Polynomial hiding map_ne_zero
open IntermediateField UniqueFactorizationMonoid IsLocalRing nonZeroDivisors
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (t : K) (P : k[X])
  [Fact (Transcendental k t)] [Fact (Irreducible P)]
/- 在本节中使用多项式代入的代数结构。 -/
local instance : Algebra k[X] k⟮t⟯ := polynomialAlgebra k t
/- 在本节中指定参数域为多项式环的分式域。 -/
local instance : IsFractionRing k[X] k⟮t⟯ := parameterFractionField k t
/- 在本节中启用不可约多项式生成素理想的性质。 -/
local instance : (Ideal.span {P}).IsPrime := spanPrime k P
/- 在本节中使用局部环到整闭包的自然代数结构。 -/
local instance : Algebra (primeRing k t P) (integralClosure (primeRing k t P) K) :=
  Subalgebra.algebra (integralClosure (primeRing k t P) K)
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 160000 in
/- 取指定素多项式在整闭包中的像。 -/
abbrev liftPolynomial : integralClosure (primeRing k t P) K :=
  algebraMap (primeRing k t P) _ (algebraMap k[X] (primeRing k t P) P)
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 160000 in
/- 提升的素元在函数域中的值是参数处的代入值。 -/
theorem coeLiftPolynomial : (liftPolynomial k t P : K) = aeval t P := by
  change algebraMap (primeRing k t P) K (algebraMap k[X] _ P) = _
  rw [coePrimeRing, Subalgebra.coe_algebraMap, coePolynomialMap]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 160000 in
/- 超越性保证提升的素元非零。 -/
theorem liftPolynomialNeZero : liftPolynomial k t P ≠ 0 := by
  intro h
  have h' := congrArg (fun x : integralClosure (primeRing k t P) K => (x : K)) h
  simp only [coeLiftPolynomial, ZeroMemClass.coe_zero] at h'
  exact (Fact.out : Irreducible P).ne_zero ((transcendental_iff.mp Fact.out) _ h')
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 160000 in
/- 极大理想的扩张由提升的素元生成。 -/
theorem mapMaximal :
    (maximalIdeal (primeRing k t P)).map (algebraMap (primeRing k t P) (integralClosure (primeRing k t P) K)) =
      Ideal.span {liftPolynomial k t P} := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {P}) (primeRing k t P), Ideal.map_span,
    Set.image_singleton, Ideal.map_span, Set.image_singleton]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 160000 in
/- 整闭包中任一非零素理想包含基环极大理想的扩张。 -/
theorem extendedBelowPrime (Q : Ideal (integralClosure (primeRing k t P) K)) [Q.IsPrime] (hQ : Q ≠ ⊥) :
    (maximalIdeal (primeRing k t P)).map (algebraMap (primeRing k t P) _) ≤ Q := by
  rw [Ideal.map_le_iff_le_comap]
  have w713276 : Q.comap (algebraMap (primeRing k t P) (integralClosure (primeRing k t P) K)) ≠ ⊥ :=
    Ideal.IsIntegral.under_ne_bot (primeRing k t P) (A := integralClosure (primeRing k t P) K) (I := Q) hQ
  have : (Q.comap (algebraMap (primeRing k t P) (integralClosure (primeRing k t P) K))).IsMaximal :=
    Ideal.IsPrime.isMaximal inferInstance w713276
  exact (IsLocalRing.eq_maximalIdeal this).ge
variable [FiniteDimensional k⟮t⟯ K] [CharZero k]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 160000 in
/- 由特征零常数域赋予局部环有理数代数结构。 -/
abbrev rationalAlgebra : Algebra ℚ (primeRing k t P) :=
  ((algebraMap k[X] (primeRing k t P)).comp (C.comp (algebraMap ℚ k))).toAlgebra
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 160000 in
/- 由有限可分性证明不同理想非零。 -/
theorem differentNonzero :
    differentIdeal (primeRing k t P) (integralClosure (primeRing k t P) K) ≠ ⊥ := by
  rw [Ne, ← FractionalIdeal.coeIdeal_inj (K := K),
    coeIdeal_differentIdeal (primeRing k t P) k⟮t⟯ K, FractionalIdeal.coeIdeal_bot]
  simp
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 160000 in
/- 逐一计算素因子的重数，证明不同理想乘根理想等于极大理想的扩张。 -/
theorem differentTimesRadical (hT : DifferentBound) :
    differentIdeal (primeRing k t P) (integralClosure (primeRing k t P) K) *
      ((maximalIdeal (primeRing k t P)).map (algebraMap (primeRing k t P) _)).radical =
      (maximalIdeal (primeRing k t P)).map (algebraMap (primeRing k t P) _) := by
  classical
  let _ := rationalAlgebra k t P
  set I := (maximalIdeal (primeRing k t P)).map
    (algebraMap (primeRing k t P) (integralClosure (primeRing k t P) K)) with w414730
  set D := differentIdeal (primeRing k t P) (integralClosure (primeRing k t P) K)
  have hp : maximalIdeal (primeRing k t P) ≠ ⊥ := IsDiscreteValuationRing.not_a_field _
  have hI : I ≠ ⊥ := by
    rw [w414730, mapMaximal, Ne, Ideal.span_singleton_eq_bot]
    exact liftPolynomialNeZero k t P
  have hD : D ≠ ⊥ := differentNonzero k t P
  have hR : I.radical ≠ ⊥ := fun h => hI (le_bot_iff.mp (h ▸ Ideal.le_radical))
  have w054985 : D * I.radical ≠ ⊥ := by
    rw [Ne, Ideal.mul_eq_bot]
    tauto
  refine eqByMultiplicities w054985 hI fun Q hQ w307765 => ?_
  rw [normalizedFactors_mul hD hR, Multiset.count_add]
  have w687786 : I ≤ Q := extendedBelowPrime k t P Q w307765
  set e := Multiset.count Q (normalizedFactors I)
  have he1 : 1 ≤ e := (powDivides w307765 hI 1).mp (by rw [pow_one]; exact Ideal.dvd_iff_le.mpr w687786)
  have hdvd : Q ^ e ∣ I := (powDivides w307765 hI e).mpr le_rfl
  have w392499 : ¬ Q ^ (e + 1) ∣ I := fun h => by
    have := (powDivides w307765 hI _).mp h
    omega
  have hD1 : e - 1 ≤ Multiset.count Q (normalizedFactors D) :=
    (powDivides w307765 hD _).mp (pow_sub_one_dvd_differentIdeal_aux (primeRing k t P) k⟮t⟯ K Q
      hp hdvd)
  have w750152 : Multiset.count Q (normalizedFactors D) < e := by
    by_contra h
    exact hT _ _ _ Q e hp (by omega) hdvd w392499 ((powDivides w307765 hD e).mpr (by omega))
  have hR1 : 1 ≤ Multiset.count Q (normalizedFactors I.radical) :=
    (powDivides w307765 hR 1).mp (by rw [pow_one, Ideal.dvd_iff_le]; exact hQ.radical_le_iff.mpr w687786)
  have w043364 : Multiset.count Q (normalizedFactors I.radical) < 2 := by
    by_contra h
    exact squareNotDivide w307765 hI ((powDivides w307765 hR 2).mpr (by omega))
  omega
omit [CharZero k] in
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 160000 in
/- 用上方所有赋值环中赋值小于一刻画根理想的像。 -/
theorem memRadical (y : K) :
    (∃ r ∈ ((maximalIdeal (primeRing k t P)).map
        (algebraMap (primeRing k t P) (integralClosure (primeRing k t P) K))).radical, (r : K) = y) ↔
      ∀ O : ValuationSubring K, AbovePolynomial k K t P O → y ∈ O ∧ O.valuation y < 1 := by
  rw [mapMaximal]
  constructor
  · rintro ⟨r, ⟨n, hn⟩, rfl⟩ O hO
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hn
    have w831384 : (r : K) ∈ O := (integralAtPrime k t P _).mpr r.2 O hO
    have w515693 : (c : K) ∈ O := (integralAtPrime k t P _).mpr c.2 O hO
    refine ⟨w831384, lt_of_not_ge fun w112245 => ?_⟩
    have h1 : O.valuation r = 1 := le_antisymm ((O.valuation_le_one_iff _).mpr w831384) w112245
    have h2 := congrArg (fun x : integralClosure (primeRing k t P) K => O.valuation (x : K)) hc
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, coeLiftPolynomial, map_mul, map_pow, h1,
      one_pow] at h2
    have h3 : O.valuation (c : K) * O.valuation (aeval t P) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr w515693)) hO.2.2
    exact h3.ne h2
  · intro h
    have w310462 : IsIntegral (primeRing k t P) y := (integralAtPrime k t P y).mp fun O hO => (h O hO).1
    refine ⟨⟨y, w310462⟩, ?_, rfl⟩
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro Q ⟨hIQ, hQ⟩
    by_contra w879846
    let w053045 := (integralClosure (primeRing k t P) K).toSubring
    let Q' : Ideal w053045 := Q
    have : Q'.IsPrime := hQ
    obtain ⟨V, hV⟩ := LocalSubring.exists_le_valuationSubring (LocalSubring.ofPrime w053045 Q')
    obtain ⟨hsub, hloc⟩ := LocalSubring.le_def.mp hV
    have w648258 : ∀ x ∈ integralClosure (primeRing k t P) K, x ∈ V := fun x hx =>
      hsub (LocalSubring.le_ofPrime w053045 Q' (show x ∈ w053045 from hx))
    have hPQ : liftPolynomial k t P ∈ Q := hIQ (Ideal.mem_span_singleton_self _)
    have hmax := (IsLocalization.AtPrime.to_map_mem_maximal_iff
      (LocalSubring.ofPrime w053045 Q').toSubring Q' (liftPolynomial k t P : w053045)).mpr hPQ
    have w685455 : V.valuation (aeval t P) < 1 := by
      rw [← coeLiftPolynomial]
      refine (V.valuation_lt_one_iff ⟨_, w648258 _ (liftPolynomial k t P).2⟩).mp fun hu => ?_
      exact hmax (hloc.map_nonunit _ hu)
    have hO := aboveOfContains k t P V (fun a => w648258 _ ((integralClosure _ K).algebraMap_mem a)) w685455
    have hunit := IsLocalization.map_units (LocalSubring.ofPrime w053045 Q').toSubring
      (⟨(⟨y, w310462⟩ : w053045), w879846⟩ : Q'.primeCompl)
    have w406998 : IsUnit (⟨y, w648258 _ w310462⟩ : V) := hunit.map (Subring.inclusion hsub)
    exact ((V.valuation_eq_one_iff _).mp w406998).not_lt (h V hO).2
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 160000 in
/- 用不同理想的逆刻画迹对偶，将迹条件转换成根理想成员条件。 -/
theorem memTraceDual (hT : DifferentBound) (s : K) :
    s ∈ FractionalIdeal.dual (B := integralClosure (primeRing k t P) K) (L := K) (primeRing k t P) k⟮t⟯
        1 ↔
      ∃ r ∈ ((maximalIdeal (primeRing k t P)).map
        (algebraMap (primeRing k t P) (integralClosure (primeRing k t P) K))).radical,
          (r : K) = s * aeval t P := by
  set R := ((maximalIdeal (primeRing k t P)).map
    (algebraMap (primeRing k t P) (integralClosure (primeRing k t P) K))).radical
  set D := differentIdeal (primeRing k t P) (integralClosure (primeRing k t P) K)
  have hP0 : aeval t P ≠ 0 := by rw [← coeLiftPolynomial]; exact_mod_cast liftPolynomialNeZero k t P
  have w637352 : FractionalIdeal.dual (B := integralClosure (primeRing k t P) K) (L := K) (primeRing k t P) k⟮t⟯
      1 = (D : FractionalIdeal (R := integralClosure (primeRing k t P) K) (nonZeroDivisors _) K)⁻¹ := by
    rw [coeIdeal_differentIdeal (primeRing k t P) k⟮t⟯ K, inv_inv]
  have hmul : (D : FractionalIdeal (R := integralClosure (primeRing k t P) K) (nonZeroDivisors _) K) * (FractionalIdeal.coeIdeal (R := integralClosure (primeRing k t P) K) (P := K) (S := nonZeroDivisors _) R) =
      FractionalIdeal.spanSingleton _ (aeval t P) := by
    rw [← FractionalIdeal.coeIdeal_mul, differentTimesRadical k t P hT, mapMaximal,
      FractionalIdeal.coeIdeal_span_singleton, ← coeLiftPolynomial]
    rfl
  have hinv : (D : FractionalIdeal (R := integralClosure (primeRing k t P) K) (nonZeroDivisors _) K)⁻¹ =
      FractionalIdeal.spanSingleton _ (aeval t P)⁻¹ * (FractionalIdeal.coeIdeal (R := integralClosure (primeRing k t P) K) (P := K) (S := nonZeroDivisors _) R) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [mul_left_comm, hmul, ← map_mul, inv_mul_cancel₀ hP0,
      map_one]
  rw [w637352, hinv, FractionalIdeal.mem_singleton_mul]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨r, hr, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hz
    exact ⟨r, hr, by rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hP0, one_mul]; rfl⟩
  · rintro ⟨r, hr, hrs⟩
    refine ⟨r, (FractionalIdeal.mem_coeIdeal _).mpr ⟨r, hr, rfl⟩, ?_⟩
    change s = (aeval t P)⁻¹ * (r : K)
    rw [hrs, mul_comm s, ← mul_assoc, inv_mul_cancel₀ hP0, one_mul]
end LocalTraceDuality
open Polynomial hiding map_ne_zero
open IntermediateField nonZeroDivisors LocalTraceDuality in
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 160000 in
/- 对所有上方赋值环使用局部参数，得到所需的迹对偶等价。 -/
theorem localTraceDuality : LocalTraceDuality := by
  intro hT hU k K _ _ _ _ t P ht hfd hP s
  have : Fact (Transcendental k t) := ⟨ht⟩
  have : Fact (Irreducible P) := ⟨hP⟩
  let _ := polynomialAlgebra k t
  let _ : Algebra (primeRing k t P) (integralClosure (primeRing k t P) K) :=
    Subalgebra.algebra (integralClosure (primeRing k t P) K)
  have hL : (∀ x ∈ regularAbove k K t P, ∃ a b : k[X], ¬ P ∣ b ∧
      (Algebra.trace k⟮t⟯ K (s * x) : K) = aeval t a / aeval t b) ↔
      s ∈ FractionalIdeal.dual (B := integralClosure (primeRing k t P) K) (L := K) (primeRing k t P) k⟮t⟯
        1 := by
    rw [FractionalIdeal.mem_dual one_ne_zero]
    constructor
    · intro h a ha
      obtain ⟨b, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp ha
      obtain ⟨c, hc⟩ := (memPrimeRing k t P _).mpr
        (h b ((integralAtPrime k t P _).mpr b.2))
      exact ⟨c, Subtype.ext hc⟩
    · intro h x hx
      obtain ⟨c, hc⟩ := h (algebraMap (integralClosure (primeRing k t P) K) K
        ⟨x, (integralAtPrime k t P x).mp hx⟩) ((FractionalIdeal.mem_one_iff _).mpr ⟨_, rfl⟩)
      exact (memPrimeRing k t P _).mp ⟨c, congrArg (fun e : k⟮t⟯ => (e : K)) hc⟩
  rw [hL, memTraceDual k t P hT s, memRadical k t P]
  refine forall₂_congr fun O hO => ⟨fun ⟨hy, hlt⟩ π hπ => ?_, fun h => ?_⟩
  · obtain ⟨z, hz, hyz⟩ := (hπ.2.2 _ hy).mp hlt
    rwa [hyz, mul_div_cancel_left₀ _ hπ.2.1]
  · have hP0 : aeval t P ≠ 0 := fun h0 => hP.ne_zero ((transcendental_iff.mp ht) _ h0)
    have hout : (aeval t P)⁻¹ ∉ O := fun w660186 => by
      have h1 := mul_le_of_le_one_left' (b := O.valuation (aeval t P)⁻¹)
        (a := O.valuation (aeval t P)) ((O.valuation_le_one_iff _).mpr w660186)
      rw [← map_mul, inv_mul_cancel₀ hP0, map_one] at h1
      exact (lt_of_le_of_lt h1 hO.2.2).false
    obtain ⟨π, hπ⟩ := hU k K t ht hfd O hO.1 ⟨_, hout⟩
    have h1 := h π hπ
    have hy : s * aeval t P = π * (s * aeval t P / π) := (mul_div_cancel₀ _ hπ.2.1).symm
    have w598112 : s * aeval t P ∈ O := hy ▸ mul_mem hπ.1 h1
    exact ⟨w598112, (hπ.2.2 _ w598112).mpr ⟨_, h1, hy⟩⟩
end Arithmetic.FunctionFields
end
end

/- P.M06321 · CurveFunctionFields.HspanLinearMap -/
section
noncomputable section
namespace Corollaries.Curves
namespace w187995
open Polynomial hiding map_ne_zero
open IntermediateField Arithmetic.FunctionFields
variable {k K : Type} [Field k] [Field K] [Algebra k K] {t : K}
/- 超越元处取值为零的多项式为零。 -/
theorem evalZero (ht : Transcendental k t) {p : k[X]} (h : aeval t p = 0) : p = 0 := by
  by_contra hp
  exact ht ⟨p, hp, h⟩
/- 在超越元处取值相等的多项式相等。 -/
theorem evalEqual (ht : Transcendental k t) {p q : k[X]} (h : aeval t p = aeval t q) : p = q :=
  sub_eq_zero.mp (evalZero ht (by rw [map_sub, h, sub_self]))
/- 对分母次数归纳，逐次消去不可约因子。 -/
theorem reduceDenominator (ht : Transcendental k t) {q : K}
    (h : ∀ P : k[X], Irreducible P → ∃ a b : k[X], ¬ P ∣ b ∧ q = aeval t a / aeval t b) (n : ℕ) :
    ∀ a b : k[X], b ≠ 0 → b.natDegree = n → q = aeval t a / aeval t b → q ∈ Algebra.adjoin k ({t} : Set K) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b w055743 hn hq
  have w713276 : ∀ {p : k[X]}, p ≠ 0 → aeval t p ≠ 0 := fun hp h0 => hp (evalZero ht h0)
  by_cases hu : IsUnit b
  · obtain ⟨c, -, rfl⟩ := Polynomial.isUnit_iff.mp hu
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    refine ⟨C c⁻¹ * a, ?_⟩
    rw [hq]
    simp [div_eq_mul_inv, mul_comm]
  · obtain ⟨P, hP, b₁, rfl⟩ := WfDvdMonoid.exists_irreducible_factor hu w055743
    obtain ⟨a', b', hb', hq'⟩ := h P hP
    have w878976 : b' ≠ 0 := fun h0 => hb' (h0 ▸ dvd_zero P)
    have hP0 : P ≠ 0 := left_ne_zero_of_mul w055743
    have w290671 : b₁ ≠ 0 := right_ne_zero_of_mul w055743
    have heq : a * b' = a' * (P * b₁) := by
      apply evalEqual ht
      rw [hq, div_eq_div_iff (w713276 w055743) (w713276 w878976)] at hq'
      rw [map_mul, map_mul, hq']
    have hPa : P ∣ a := by
      have hd : P ∣ a * b' := ⟨a' * b₁, by rw [heq]; ring⟩
      exact (hP.prime.dvd_or_dvd hd).resolve_right hb'
    obtain ⟨a₁, rfl⟩ := hPa
    refine ih b₁.natDegree ?_ a₁ b₁ w290671 rfl ?_
    · rw [← hn, natDegree_mul hP0 w290671]
      have := hP.natDegree_pos
      omega
    · rw [hq, map_mul, map_mul, mul_div_mul_left _ _ (w713276 hP0)]
/- 各素元处都有合法分母的有理函数必为多项式。 -/
theorem polynomialOfLocal (ht : Transcendental k t) {q : K}
    (h : ∀ P : k[X], Irreducible P → ∃ a b : k[X], ¬ P ∣ b ∧ q = aeval t a / aeval t b) :
    q ∈ Algebra.adjoin k ({t} : Set K) := by
  obtain ⟨a, b, hb, hq⟩ := h X irreducible_X
  exact reduceDenominator ht h _ a b (fun h0 => hb (h0 ▸ dvd_zero X)) rfl hq
/- 乘一个非零多项式取值，使元素在参数多项式环上整。 -/
theorem clearDenominator (hfin : FiniteDimensional k⟮t⟯ K) (x : K) :
    ∃ g : k[X], g ≠ 0 ∧ IsIntegral (Algebra.adjoin k ({t} : Set K)) (aeval t g * x) := by
  have : Algebra.IsAlgebraic k⟮t⟯ K := Algebra.IsAlgebraic.of_finite _ _
  have : Algebra.IsAlgebraic (Algebra.adjoin k ({t} : Set K)) K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp this
  obtain ⟨y, hy, hint⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin k ({t} : Set K)) x).exists_integral_multiple
  obtain ⟨g, hg⟩ : (y : K) ∈ (aeval (R := k) t).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact y.2
  replace hg : aeval t g = (y : K) := hg
  refine ⟨g, ?_, ?_⟩
  · rintro rfl
    exact hy (Subtype.ext (by simpa using hg.symm))
  · rw [hg]
    simpa [Algebra.smul_def] using hint
/- 若没有素多项式在该处消失，则每个非零多项式的代入值均为单位。 -/
theorem unitOfNoPrime {O : ValuationSubring K} (hk : w358831 k K O) (w686547 : t ∈ O)
    (hP : ∀ P : k[X], Irreducible P → ¬ O.valuation (aeval t P) < 1) {g : k[X]} (hg : g ≠ 0) :
    O.valuation (aeval t g) = 1 := by
  induction g using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hg
  | unit u hu =>
    obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp hu
    rw [aeval_C]
    refine ParameterValuation.valuationUnit ((map_ne_zero _).mpr hc.ne_zero) (hk c) ?_
    rw [← map_inv₀]
    exact hk _
  | mul a p ha hp ih =>
    rw [map_mul, Valuation.map_mul, ih ha, mul_one]
    exact le_antisymm ((O.valuation_le_one_iff _).mpr (ParameterValuation.w713358 hk w686547 p))
      (not_lt.mp (hP p hp))
/- 若所有非零多项式的代入值都是单位，则该赋值环是整个函数域。 -/
theorem allOfNoPrime (hfin : FiniteDimensional k⟮t⟯ K) {O : ValuationSubring K} (hk : w358831 k K O)
    (w686547 : t ∈ O) (hP : ∀ P : k[X], Irreducible P → ¬ O.valuation (aeval t P) < 1) (x : K) : x ∈ O := by
  obtain ⟨g, hg, hint⟩ := clearDenominator hfin x
  have h1 : aeval t g * x ∈ O := (affineIntegrality k K t _).mpr hint O hk w686547
  have w573381 := unitOfNoPrime hk w686547 hP hg
  have hg0 : aeval t g ≠ 0 := fun h0 => by
    rw [h0, map_zero] at w573381
    exact zero_ne_one w573381
  have hinv : (aeval t g)⁻¹ ∈ O := (O.valuation_le_one_iff _).mp (by rw [map_inv₀, w573381, inv_one])
  have hm := mul_mem hinv h1
  rwa [← mul_assoc, inv_mul_cancel₀ hg0, one_mul] at hm
/- 对指定素元处的整元选取不被该素元整除的公共分母。 -/
theorem clearAwayFromPrime (hfin : FiniteDimensional k⟮t⟯ K) {P : k[X]} (hP : Irreducible P)
    {x : K} (hx : x ∈ regularAbove k K t P) :
    ∃ b : k[X], ¬ P ∣ b ∧ IsIntegral (Algebra.adjoin k ({t} : Set K)) (aeval t b * x) := by
  obtain ⟨g, hg, hint⟩ := clearDenominator hfin x
  obtain ⟨n, b, hb, rfl⟩ := WfDvdMonoid.max_power_factor hg hP
  refine ⟨b, hb, (affineIntegrality k K t _).mp fun O hk w686547 => ?_⟩
  have hgx : aeval t (P ^ n * b) * x ∈ O := (affineIntegrality k K t _).mpr hint O hk w686547
  by_cases hlt : O.valuation (aeval t P) < 1
  · exact mul_mem (ParameterValuation.w713358 hk w686547 b) (hx O ⟨hk, w686547, hlt⟩)
  · have h1 : O.valuation (aeval t P) = 1 :=
      le_antisymm ((O.valuation_le_one_iff _).mpr (ParameterValuation.w713358 hk w686547 P)) (not_lt.mp hlt)
    have e : aeval t (P ^ n * b) * x = aeval t P ^ n * (aeval t b * x) := by
      rw [map_mul, map_pow]
      ring
    rw [← O.valuation_le_one_iff] at hgx ⊢
    rwa [e, Valuation.map_mul, Valuation.map_pow, h1, one_pow, one_mul] at hgx
/- 从乘积的迹中提出参数多项式的取值。 -/
theorem moveAcrossTrace (s x : K) (b : k[X]) :
    (Algebra.trace k⟮t⟯ K (s * (aeval t b * x)) : K) = aeval t b * Algebra.trace k⟮t⟯ K (s * x) := by
  have hb : aeval t b = algebraMap k⟮t⟯ K (aeval (AdjoinSimple.gen k t) b) := by
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  rw [hb, mul_left_comm, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
  rfl
/- 消除有限各处的分母，把局部迹条件合并为全局判据。 -/
theorem globalizeTrace : GlobalizeTrace := by
  intro hD k K _ _ _ _ t s ht hfin
  constructor
  · intro hreg f hf
    refine polynomialOfLocal ht fun P hP => ?_
    have hloc := (hD k K t P ht hfin hP s).mp fun O hO => hreg O hO.1 hO.2.1
    exact hloc f fun O hO => (affineIntegrality k K t f).mpr hf O hO.1 hO.2.1
  · intro w592256 O hk w686547
    by_cases hP : ∃ P : k[X], Irreducible P ∧ O.valuation (aeval t P) < 1
    · obtain ⟨P, hP, hlt⟩ := hP
      refine (hD k K t P ht hfin hP s).mpr (fun x hx => ?_) O ⟨hk, w686547, hlt⟩
      obtain ⟨b, hb, hint⟩ := clearAwayFromPrime hfin hP hx
      have hmem := w592256 _ hint
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
      obtain ⟨a, ha⟩ := hmem
      refine ⟨a, b, hb, ?_⟩
      have w055743 : aeval t b ≠ 0 := fun h0 => hb (evalZero ht h0 ▸ dvd_zero P)
      rw [moveAcrossTrace] at ha
      rw [eq_div_iff w055743, mul_comm]
      exact ha.symm
    · push Not at hP
      have hs := allOfNoPrime hfin hk w686547 (fun P hP' => not_lt.mpr (hP P hP')) s
      exact Submodule.subset_span ⟨s, hs, t, w686547, rfl⟩
end w187995
open Arithmetic.FunctionFields in
/- 以局部参数的存在性、导数性质和不同理想的重数公式证明迹判据。 -/
theorem v394382 : w187995 :=
  w187995.globalizeTrace (combineLocal uniformizersExist localDerivative localRegularity parameterValuation
    differentBound localTraceDuality)
end Corollaries.Curves
end
end

