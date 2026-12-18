import Conjectures.Goldbach.AlreadFieldsFixed.LocalizationAndWittSpan
import Conjectures.Goldbach.AlreadFieldsFixed.ResidueCoverSizes
import Conjectures.Goldbach.AlreadFieldsFixed.RelativeTangentConditions

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 在扩域中比较有限处赋值与理想绝对范数，汇总局部误差。 -/

/- P.M29223 -/
/- 在相对扩张中比较根基、高度和判别式项。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm
open NumberField IsDedekindDomain NNReal
namespace NumFieldFinitePlaceCond_11
/-- 分情形证明toNNReal恒等式。 -/
private lemma withZeroMulIntEq_3 {e e' : ℝ≥0} (he : e ≠ 0) (heAux : e' ≠ 0) {f : ℕ} (hf : f ≠ 0)
    (hee : e' = e ^ f) (x : WithZero (Multiplicative ℤ)) :
    WithZeroMulInt.toNNReal heAux x = WithZeroMulInt.toNNReal he x ^ f := by
  subst hee
  by_cases hx : x = 0
  · rw [WithZeroMulInt.toNNReal_pos_apply _ hx, WithZeroMulInt.toNNReal_pos_apply _ hx, zero_pow hf]
  · rw [WithZeroMulInt.toNNReal_neg_apply _ hx, WithZeroMulInt.toNNReal_neg_apply _ hx,
        ← zpow_natCast,
      ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
variable {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] [Algebra A B]
/-- 由Q.asIdeal.comap构造heightOneSpectrum_10。 -/
private def heightOneSpectrum_10 (Q : HeightOneSpectrum (𝓞 B)) : HeightOneSpectrum (𝓞 A) where
  asIdeal := Q.asIdeal.comap (algebraMap (𝓞 A) (𝓞 B))
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := Ideal.IsMaximal.ne_bot_of_isIntegral_int _
/-- 整理多项式得所需的m存在。 -/
private lemma eval21 (Q : HeightOneSpectrum (𝓞 B)) :
    ∃ m : ℕ, 0 < m ∧ ∀ z : A, FinitePlace.mk Q (algebraMap A B z) =
        FinitePlace.mk (heightOneSpectrum_10 Q) z ^ m := by
  have : Q.asIdeal.LiesOver (heightOneSpectrum_10 (A := A) Q).asIdeal := ⟨rfl⟩
  have hf := Ideal.absNorm_pow_inertiaDeg (heightOneSpectrum_10 (A := A) Q).asIdeal Q.asIdeal
  set f := Q.asIdeal.inertiaDeg (𝓞 A)
  have rEqZero : f ≠ 0 := by
    rintro h0
    have := HeightOneSpectrum.one_lt_absNorm Q
    rw [← hf, h0, pow_zero] at this
    exact lt_irrefl _ this
  refine ⟨(heightOneSpectrum_10 (A := A) Q).asIdeal.ramificationIdx' Q.asIdeal * f,
    Nat.mul_pos (Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver
        Q.asIdeal
      (heightOneSpectrum_10 (A := A) Q).ne_bot)) (Nat.pos_of_ne_zero rEqZero), fun z => ?_⟩
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding',
      FinitePlace.norm_embedding',
    ← HeightOneSpectrum.valuation_liesOver (K := A) B (heightOneSpectrum_10 (A := A) Q) Q z, map_pow,
    withZeroMulIntEq_3 (HeightOneSpectrum.absNorm_ne_zero (heightOneSpectrum_10 (A := A) Q)) _ rEqZero
        (by exact_mod_cast hf.symm)]
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx (heightOneSpectrum_10 (A := A) Q).asIdeal
    Q.asIdeal (heightOneSpectrum_10 (A := A) Q).ne_bot]
  push_cast
  ring
/-- 用外延性验证w'恒等式。 -/
private lemma wEq_34 (w w' : FinitePlace A) {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m')
    (h : ∀ z, w z ^ m = w' z ^ m') : w = w' := by
  rw [← FinitePlace.maximalIdeal_inj]
  ext x
  have key (v : FinitePlace A) {n : ℕ} (hn : 0 < n) : x ∈ v.maximalIdeal.asIdeal ↔ v x ^ n < 1 := by
    rw [← FinitePlace.norm_lt_one_iff_mem A, FinitePlace.norm_embedding_eq,
      pow_lt_one_iff_of_nonneg (apply_nonneg v _) hn.ne']
  rw [key w hm, key w' hm', h]
end NumFieldFinitePlaceCond_11
open NumFieldFinitePlaceCond_11 in
/-- 改写后证明该结论。 -/
theorem finitePlace_3 : NumFieldFinitePlaceCond_11 := by
  intro A B _ _ _ _ ι
  let : Algebra A B := ι.toAlgebra
  refine ⟨fun W => ?_, fun W w w' ⟨m, hm, h⟩ ⟨m', hm', h'⟩ => wEq_34 w w' hm hm' fun z => ?_,
    fun w => ?_⟩
  · obtain ⟨m, hm, h⟩ := eval21 (A := A) W.maximalIdeal
    refine ⟨FinitePlace.mk (heightOneSpectrum_10 W.maximalIdeal), m, hm, fun z => ?_⟩
    rw [← h, FinitePlace.mk_maximalIdeal]
    rfl
  · rw [← h, ← h']
  · obtain ⟨π, hπ⟩ := w.maximalIdeal.valuation_exists_uniformizer A
    exact ⟨π, by simp [order, hπ]⟩
end Arithmetic.RelativeForm
end
namespace Arithmetic.RelativeForm
open NumberField IsDedekindDomain
namespace NumFieldFinitePlaceCond_14
/-- 改写后证明范数恒等式。 -/
theorem padicNormEq {F : Type} [Field F] [NumberField F] (P : FinitePlace F) (m : ℕ) :
    P (m : F) = ‖FinitePlace.embedding P.maximalIdeal (algebraMap (𝓞 F) F (m : 𝓞 F))‖ := by
  rw [FinitePlace.norm_embedding_eq, map_natCast (algebraMap (𝓞 F) F)]
/-- 改写后证明所需的q存在。 -/
theorem maximalIdealLeIdeal {F : Type} [Field F] [NumberField F] (P : FinitePlace F) :
    ∃ q : ℕ, q.Prime ∧ ((q : 𝓞 F) ∈ P.maximalIdeal.asIdeal) ∧
      (∀ m : ℕ, ¬ q ∣ m → (m : 𝓞 F) ∉ P.maximalIdeal.asIdeal) ∧
      q ≤ Ideal.absNorm P.maximalIdeal.asIdeal := by
  set v := P.maximalIdeal
  have : v.asIdeal.IsMaximal := v.isMaximal
  let _ : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field _
  let _ := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  obtain ⟨q, hchar, n, hq, hcard⟩ := FiniteField.card' (𝓞 F ⧸ v.asIdeal)
  refine ⟨q, hq, ?_, fun m hm hmem => ?_, ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact CharP.cast_eq_zero _ q
  · have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [map_natCast, CharP.cast_eq_zero_iff _ q] at h0
    exact hm h0
  · rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card, hcard]
    exact Nat.le_self_pow n.ne_zero q
end NumFieldFinitePlaceCond_14
open NumFieldFinitePlaceCond_14 in
/-- 改写后证明该结论。 -/
theorem finitePlaceNormLtOneIffMem : NumFieldFinitePlaceCond_14 := by
  intro F _ _ P
  obtain ⟨q, hq, hMaximalIdealEq, hmem, hle⟩ := maximalIdealLeIdeal P
  refine ⟨q, hq, ?_, fun m hm => ?_, by exact_mod_cast hle⟩
  · rw [padicNormEq]
    exact (FinitePlace.norm_lt_one_iff_mem _ _ _).mpr hMaximalIdealEq
  · rw [padicNormEq]
    exact (FinitePlace.norm_eq_one_iff_notMem _ _ _).mpr (hmem m hm)
end Arithmetic.RelativeForm
noncomputable section
namespace Arithmetic.RelativeForm
open NumberField Module Arithmetic.One Arithmetic.AllDegreesForm
open AbcStatement (ht logarithmicRadical)
namespace ArithRelativeFormCond_18
/-- 化简后证明至多为一。 -/
theorem submodLeOne {F : Type} [Field F] [NumberField F] (P : FinitePlace F) (n : ℕ) :
    P (n : F) ≤ 1 := by
  have hna : IsNonarchimedean (fun x : F => P x) := fun x y => FinitePlace.add_le P x y
  exact IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna
/-- 改写后证明对数为一。 -/
theorem expEqOne_8 {F : Type} [Field F] [NumberField F] (valuationAlgebraMap_6 : FAux_3)
    (P : FinitePlace F) {z : F}
    (hz : z ≠ 0) (hN : 0 < (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ)) :
    P z * Real.exp (order P z * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal)) = 1 := by
  rw [(valuationAlgebraMap_6 F P).1 z hz, mul_comm (order P z : ℝ), ← Real.rpow_def_of_pos hN, Real.rpow_intCast,
      zpow_neg]
  exact inv_mul_cancel₀ (zpow_ne_zero _ hN.ne')
/-- 用反证法证明指数的上界。 -/
theorem logBound_52 {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    (valuationAlgebraMap_6 : FAux_3) (hRP : NumFieldFinitePlaceCond_14) (d : ℕ) (x₀ y : F) (e : FinitePlace F → ℤ)
    (P : FinitePlace F) (π : k)
    (hπ : algebraMap k F π ≠ 0) (he : order P (algebraMap k F π) = e P)
    (hA : P y * P (algebraMap k F π) ≤
      (4 * d * 4 ^ d * max 1 (P (d.factorial : F))⁻¹) ^ d * min (P x₀) (P (1 - x₀)))
    (hB : ∀ q : ℕ, q.Prime → d < q → P q < 1 →
      P y * P (algebraMap k F π) ≤ min (P x₀) (P (1 - x₀)) ∧
          (P x₀ = 1 → P y * P (algebraMap k F π) < 1)) :
    P y ≤ Real.exp (factorialLog d x₀ e P) * min (P x₀) (P (1 - x₀)) := by
  obtain ⟨q, hq, realAux_31, -, hNatBd⟩ := hRP F P
  set N : ℝ := (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) with hXEq_2
  have hN : 0 < N := lt_of_lt_of_le (by exact_mod_cast hq.pos) hNatBd
  set E : ℝ := Real.exp (e P * Real.log N) with hBall2
  have hEMembership : P (algebraMap k F π) * E = 1 := by
    rw [hBall2, ← he]; exact expEqOne_8 valuationAlgebraMap_6 P hπ hN
  have hE : 0 < E := Real.exp_pos _
  have hy : P y = P y * P (algebraMap k F π) * E := by rw [mul_assoc, hEMembership, mul_one]
  by_cases h : P (d.factorial : F) = 1
  · have hDLtQ : d < q := by
      by_contra h'
      obtain ⟨m, hm⟩ := Nat.dvd_factorial hq.pos (not_lt.1 h')
      have hprodA : P (d.factorial : F) = P q * P m := by rw [hm]; push_cast; exact map_mul P _ _
      have := mul_le_of_le_one_right (apply_nonneg P (q : F)) (submodLeOne P m)
      linarith
    obtain ⟨h1, h2⟩ := hB q hq hDLtQ realAux_31
    by_cases hc : P x₀ = 1 ∧ P (1 - x₀) = 1
    · have hlt := h2 hc.1
      have hstepA : P (y * algebraMap k F π) * N ≤ P 1 :=
        (valuationAlgebraMap_6 F P).2 _ 1 one_ne_zero (by rw [map_mul, map_one]; exact hlt)
      rw [map_mul, map_one] at hstepA
      have hPowLeJ_5 : Real.exp (factorialLog d x₀ e P) = E * N⁻¹ := by
        simp only [factorialLog, h, hc, and_self, ite_true]
        rw [← hXEq_2, hBall2, ← Real.exp_log (inv_pos.2 hN), ← Real.exp_add, Real.log_inv]
        ring_nf
      rw [hPowLeJ_5, hc.1, hc.2, min_self, mul_one]
      calc P y = (P y * P (algebraMap k F π) * N) * (E * N⁻¹) := by
              rw [show P y * P (algebraMap k F π) * N * (E * N⁻¹) =
                  P y * P (algebraMap k F π) * E * (N * N⁻¹)
                by ring, mul_inv_cancel₀ hN.ne', mul_one, ← hy]
        _ ≤ 1 * (E * N⁻¹) := mul_le_mul_of_nonneg_right hstepA (by positivity)
        _ = E * N⁻¹ := one_mul _
    · have hPowLeJ_5 : factorialLog d x₀ e P = e P * Real.log N := by
        simp only [factorialLog, h, hc, ite_true, ite_false]; ring
      rw [hPowLeJ_5, ← hBall2, hy, mul_comm E]
      exact mul_le_mul_of_nonneg_right h1 hE.le
  · have hpos : 0 < P (d.factorial : F) :=
      FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 d.factorial_ne_zero)
    have hlt : P (d.factorial : F) < 1 := lt_of_le_of_ne (submodLeOne P _) h
    have hd : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · exact absurd (by simp [h0]) h
      · exact h0
    have hmax : max 1 (P (d.factorial : F))⁻¹ = (P (d.factorial : F))⁻¹ :=
      max_eq_right ((one_le_inv₀ hpos).2 hlt.le)
    have hToRealEqENNReal : (0 : ℝ) < 4 * d * 4 ^ d := by positivity
    have hPowLeJ_5 : Real.exp (factorialLog d x₀ e P) =
        E * ((4 * d * 4 ^ d) * (P (d.factorial : F))⁻¹) ^ d := by
      simp only [factorialLog, h, ite_false]
      rw [Real.exp_sub, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hToRealEqENNReal,
        Real.exp_log hpos, ← hXEq_2, hBall2]
      ring
    rw [hmax] at hA
    rw [hPowLeJ_5, hy, mul_comm E, mul_assoc _ E, mul_comm E, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hA hE.le
end ArithRelativeFormCond_18
open ArithRelativeFormCond_18 in
/-- 整理多项式得该结论。 -/
theorem algebraMapFinitePlace : ArithRelativeFormCond_18 := by
  intro logHt8 valuationAlgebraMap_6 hRP orderAux_40 hBallMembership_2 hTS hBallMembership k F _ _ _ _ _ d x₀ hd hx0 hx1
  choose w hw using (logHt8 k F (algebraMap k F)).1
  choose π hπ using (logHt8 k F (algebraMap k F)).2.2
  set e : FinitePlace F → ℤ := fun P => order P (algebraMap k F (π (w P)))
  have hU : FinitePlaceOrderCond k e := fun P => ⟨w P, π (w P), hw P, hπ (w P), rfl⟩
  have hfin := hBallMembership k F d x₀ e hx0 hx1 hU
  refine ⟨hfin.toFinset, factorialLog d x₀ e, ?_, ?_, ?_⟩
  · intro P hP
    simpa using hP
  · have h1 := hTS k F d x₀ e hfin.toFinset hx0 hx1 hU
    have h2 := hBallMembership_2 k F d x₀ e hfin.toFinset hU
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun P => P (d.factorial : F) = 1)]
    have hsplit : (finrank ℚ F : ℝ) * (logarithmicRadical x₀ + logRootDiscr F + 10 * ((d : ℝ) + 1) ^ 3) =
        finrank ℚ F * (logarithmicRadical x₀ + logRootDiscr F) + finrank ℚ F * (10 * ((d : ℝ) + 1) ^ 3) := by ring
    rw [hsplit]
    exact add_le_add h1 h2
  · intro P w' u c e' coeEvalRingHom lmulCharpoly_4 hc hsym
    have hw' : w' = w P := (logHt8 k F (algebraMap k F)).2.1 P w' (w P) coeEvalRingHom (hw P)
    subst hw'
    have hValueNeZero : π (w P) ≠ 0 := by
      intro h0
      have := hπ (w P)
      rw [h0] at this
      simp [order] at this
    obtain ⟨hA, hB⟩ := orderAux_40 k F d x₀ P (w P) (π (w P)) u c e' hd hx0 hx1 (hw P)
        (hπ (w P)) lmulCharpoly_4 hc hsym
    exact logBound_52 valuationAlgebraMap_6 hRP d x₀ (val5 x₀ u) e P (π (w P)) ((map_ne_zero _).2 hValueNeZero) rfl hA hB
end Arithmetic.RelativeForm
end
noncomputable section
namespace Arithmetic.RelativeForm
open Polynomial NumberField Module Arithmetic.One
/-- 整理多项式得val5恒等式。 -/
private theorem valuationEqEqAlgebraMap_3 {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] {d : ℕ}
    (x₀ : F) (π : k) (u : Fin d → k) : val5 x₀ (π • u) = algebraMap k F π * val5 x₀ u := by
  have hsum : (∑ i, C ((π • u) i) * X ^ (i : ℕ)) = π • ∑ i, C (u i) * X ^ (i : ℕ) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, C_mul, smul_eq_C_mul, mul_assoc]
  simp only [val5]
  rw [hsum, map_smul, map_smul, Algebra.smul_def]
  ring
/-- 整理多项式得赋值恒等式。 -/
private theorem valuationEqEq_22 {k : Type} [Field k] [NumberField k] {d : ℕ} (t u : Fin d → k) (π : k)
    (f : MvPolynomial (Fin d) ℚ) :
    valuationEq_9 t (π • u) f = π * valuationEq_9 t u f := by
  simp only [valuationEq_9, Pi.smul_apply, smul_eq_mul]
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring
/-- 化简后证明赋值为零。 -/
private theorem valuationEqEqZero_17 {k : Type} [Field k] [NumberField k] {d : ℕ} (t u : Fin d → k)
    (f : MvPolynomial (Fin d) ℚ)
    (h : MvPolynomial.aeval t f = 0) : valuationEq_9 t u f = 0 := by
  simp only [valuationEq_9, h, div_zero]
/-- 由v.add_le推出IsNonarchimedean。 -/
private theorem isNonarchimedeanAux_6 {K : Type} [Field K] [NumberField K]
    (v : FinitePlace K) :
    IsNonarchimedean v.1 :=
  fun x y => v.add_le x y
/-- 化简后证明至多为一。 -/
private theorem oneBound_52 {K : Type} [Field K] [NumberField K] (v : FinitePlace K)
    (n : ℤ) :
    v (n : K) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := v.1) (by simp) (by simp) (fun a => by simp)
    (isNonarchimedeanAux_6 v)
/-- 分情形证明ArithVariantsCond_19。 -/
theorem idealAbsNorm_7 : ArithVariantsCond_19 := by
  intro hSB valuationAlgebraMap_6 k F _ _ _ _ _ d x₀ P w π u c e hd hx0 hx1 hIsLocalRingEqBy hπ lmulCharpoly_4 hc hint
  obtain ⟨m, hm, hMvPolyEqZero_2⟩ := hIsLocalRingEqBy
  have hN1 : (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  set N : ℝ := ((Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) : ℝ)
  have inlInr : 0 < N := zero_lt_one.trans hN1
  have hProdEqProdNonneg : ∀ z : F, 0 ≤ P z := fun z => P.1.nonneg z
  have hInfinitePlace_5 : ∀ z : k, 0 ≤ w z := fun z => w.1.nonneg z
  have hslAux : P (val5 x₀ u) * P (algebraMap k F π) = P (val5 x₀ (π • u)) := by
    rw [valuationEqEqAlgebraMap_3, map_mul, mul_comm]
  by_cases hValueNeZero : π = 0
  · have h0 : P (algebraMap k F π) = 0 := by simp [hValueNeZero]
    simp only [h0, mul_zero]
    have hb : 0 ≤ min (P x₀) (P (1 - x₀)) := le_min (hProdEqProdNonneg _) (hProdEqProdNonneg _)
    exact ⟨mul_nonneg (pow_nonneg (by positivity) _) hb, fun _ _ _ _ => ⟨hb, fun _ => zero_lt_one⟩⟩
  have hValDistinct_5 : w π = N⁻¹ := by
    rw [(valuationAlgebraMap_6 k w).1 π hValueNeZero, hπ, zpow_neg_one]
  obtain ⟨γ, hγ⟩ := lmulCharpoly_4 π
  have hbound : ∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      P.1 (algebraMap k F (valuationEq_9 (lmulCharpoly k d x₀) (π • u) f)) ≤ 1 := by
    intro f hf
    change P _ ≤ 1
    rw [valuationEqEq_22, hMvPolyEqZero_2]
    refine pow_le_one₀ (hInfinitePlace_5 _) ?_
    by_cases ha : MvPolynomial.aeval (lmulCharpoly k d x₀) f = 0
    · simp [valuationEqEqZero_17 _ _ _ ha]
    have h := hint f hf ha
    set L := valuationEq_9 (lmulCharpoly k d x₀) u f
    set o : ℤ := order w ((d.factorial : k) ^ e * MvPolynomial.aeval (lmulCharpoly k d x₀) f)
    have hL : w L ≤ N := by
      calc w L = w ((L - c * o) + c * o) := by rw [sub_add_cancel]
        _ ≤ max (w (L - c * o)) (w (c * o)) := w.add_le _ _
        _ ≤ N := by
          refine max_le (h.trans hN1.le) ?_
          rw [map_mul]
          calc w c * w (o : k) ≤ N * 1 :=
                mul_le_mul hc (oneBound_52          w o) (hInfinitePlace_5 _) inlInr.le
            _ = N := mul_one N
    rw [map_mul, hValDistinct_5]
    calc N⁻¹ * w L ≤ N⁻¹ * N := mul_le_mul_of_nonneg_left hL (inv_nonneg.2 inlInr.le)
      _ = 1 := inv_mul_cancel₀ inlInr.ne'
  obtain ⟨h1, h2⟩ := hSB k F P.1 d x₀ (π • u) γ hd hx0 hx1 hγ
      (Or.inl (isNonarchimedeanAux_6 P)) hbound
  refine ⟨by rw [hslAux]; exact h1, fun q hq hDLtQ realAux_31 => ?_⟩
  obtain ⟨h2aImpl, h2b⟩ := h2 q hq hDLtQ realAux_31
  refine ⟨by rw [hslAux]; exact h2aImpl, fun hx => ?_⟩
  rw [hslAux]
  have hFactorialEq_13 : P (d.factorial : F) = 1 :=
    Arithmetic.RelativeForm.applyIntCastLeOneMapNeg F P.1 q d.factorial hq (isNonarchimedeanAux_6 P) realAux_31
      (by rw [hq.dvd_factorial, not_le]; exact hDLtQ)
  have hFactorialEq_15 : w (d.factorial : k) = 1 := by
    have h := hMvPolyEqZero_2 (d.factorial : k)
    rw [map_natCast, hFactorialEq_13] at h
    exact (pow_eq_one_iff_of_nonneg (hInfinitePlace_5 _) hm.ne').1 h.symm
  refine h2b (N ^ m) (π * c) (one_lt_pow₀ hN1 hm.ne') ?_ ?_ hx
  · change P _ ≤ 1
    rw [hMvPolyEqZero_2, map_mul, hValDistinct_5]
    refine pow_le_one₀ (mul_nonneg (inv_nonneg.2 inlInr.le) (hInfinitePlace_5 _)) ?_
    calc N⁻¹ * w c ≤ N⁻¹ * N := mul_le_mul_of_nonneg_left hc (inv_nonneg.2 inlInr.le)
      _ = 1 := inv_mul_cancel₀ inlInr.ne'
  intro f hf ha
  have hordAux : order w ((d.factorial : k) ^ e * MvPolynomial.aeval (lmulCharpoly k d x₀) f) =
      order w (MvPolynomial.aeval (lmulCharpoly k d x₀) f) := by
    have hNeA : (d.factorial : k) ^ e * MvPolynomial.aeval (lmulCharpoly k d x₀) f ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 d.factorial_ne_zero)) ha
    have hvAux := (valuationAlgebraMap_6 k w).1 _ hNeA
    rw [map_mul, map_pow, hFactorialEq_15, one_pow, one_mul, (valuationAlgebraMap_6 k w).1 _ ha] at hvAux
    have := zpow_right_injective₀ inlInr hN1.ne' hvAux
    omega
  refine ⟨order w (MvPolynomial.aeval (lmulCharpoly k d x₀) f), ?_, ?_⟩
  · change P _ = _
    rw [hMvPolyEqZero_2, (valuationAlgebraMap_6 k w).1 _ ha, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  · change P _ < 1
    have h := hint f hf ha
    rw [valuationEqEq_22, hMvPolyEqZero_2, show π * valuationEq_9 (lmulCharpoly k d x₀) u f -
        π * c * (order w (MvPolynomial.aeval (lmulCharpoly k d x₀) f) : k) =
            π * (valuationEq_9 (lmulCharpoly k d x₀) u f -
        c * (order w ((d.factorial : k) ^ e * MvPolynomial.aeval (lmulCharpoly k d x₀) f) : k)) by
          rw [hordAux]; ring,
      map_mul, hValDistinct_5]
    refine pow_lt_one₀ (mul_nonneg (inv_nonneg.2 inlInr.le) (hInfinitePlace_5 _)) ?_ hm.ne'
    calc N⁻¹ * w _ ≤ N⁻¹ * 1 := mul_le_mul_of_nonneg_left h (inv_nonneg.2 inlInr.le)
      _ = N⁻¹ := mul_one _
      _ < 1 := inv_lt_one_of_one_lt₀ hN1
end Arithmetic.RelativeForm
end
end

/- P.M87965 -/
/- 在相对扩张中比较根基、高度和判别式项。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm
open NumberField Module Arithmetic.One Arithmetic.AllDegreesForm
open AbcStatement (ht logarithmicRadical)
namespace ArithVariantsCond_7
/-- 由hT.preimage'推出below。 -/
theorem belowAux_18 {A B : Type} (below : A → B)
    (hSLeUniv : ∀ v, ∃ t : Finset A, ∀ W, W ∈ t ↔ below W = v)
    {T : Set B} (hT : T.Finite) : (below ⁻¹' T).Finite := by
  refine hT.preimage' fun v _ => ?_
  obtain ⟨t, ht⟩ := hSLeUniv v
  exact t.finite_toSet.subset fun W hW => (ht W).2 (Set.mem_singleton_iff.1 hW)
/-- 改写后证明对数的上界。 -/
theorem logBound_300 {F : Type} [Field F] [NumberField F] {s : ℕ} (x₀ : F) (hx0 : x₀ ≠ 0)
    (hx1 : x₀ ≠ 1)
    (logA : FinitePlace F → ℝ) (P : Fin s → FinitePlace F) (m : Fin s → ℕ) {y : ℝ} (hy : 0 < y)
    (h : y ≤ ∏ a, (Real.exp (logA (P a)) * min (P a x₀) (P a (1 - x₀))) ^ m a) :
    Real.log y ≤ ∑ a, (m a : ℝ) * (logA (P a) + Real.log (min (P a x₀) (P a (1 - x₀)))) := by
  have hminAux : ∀ a, 0 < min (P a x₀) (P a (1 - x₀)) := fun a =>
    lt_min (FinitePlace.pos_iff.2 hx0) (FinitePlace.pos_iff.2 (sub_ne_zero.2 hx1.symm))
  refine (Real.log_le_log hy h).trans_eq ?_
  rw [Real.log_prod fun a _ => (pow_pos (mul_pos (Real.exp_pos _) (hminAux a)) _).ne']
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' (hminAux a).ne', Real.log_exp]
/-- 由线性关系推出对数的上界。 -/
theorem logBound_450 {L : Type} [Field L] (W : InfinitePlace L) {s : ℕ} (c : ℝ) (z : Fin s → L)
    (hz0Aux : ∀ a, z a ≠ 0) (hz1Aux : ∀ a, z a ≠ 1) {y : ℝ} (hy : 0 < y)
    (h : y ≤ c * ∏ a, min (W (z a)) (W (1 - z a))) :
    Real.log y ≤ Real.log c + ∑ a, Real.log (min (W (z a)) (W (1 - z a))) := by
  have hminAux : ∀ a, 0 < min (W (z a)) (W (1 - z a)) := fun a =>
    lt_min (InfinitePlace.pos_iff.2 (hz0Aux a)) (InfinitePlace.pos_iff.2 (sub_ne_zero.2 (hz1Aux a).symm))
  have hprodA : 0 < ∏ a, min (W (z a)) (W (1 - z a)) := Finset.prod_pos fun a _ => hminAux a
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h
    linarith
  rw [← Real.log_prod fun a _ => (hminAux a).ne', ← Real.log_mul hc hprodA.ne']
  exact Real.log_le_log hy h
/-- 整理多项式得对数恒等式。 -/
theorem logEq_61 (d s : ℕ) : Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s)) =
    Real.log s.factorial + (d * s : ℝ) * Real.log (4 * d * 4 ^ d) := by
  have hpowA : (4 * d * 4 ^ d : ℝ) ^ (d * s) ≠ 0 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · positivity
  rw [Real.log_mul (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero s)) hpowA, Real.log_pow]
  push_cast
  ring
end ArithVariantsCond_7
/-- 用反证法证明ArithVariantsCond_7。 -/
theorem finrankPosFintypeCardLeFinran : ArithVariantsCond_7 := by
  intro hx'UAux_2 hFieldEq lamAux_84 onePtD hclosedAux_5 wittVector_117 belowAux_64 iSupConstZero_3 k F ι _ _ _ _ _ d s e x₀ v x V hd hx0 hx1
      hlinAux hHeightOneSpectrumAsIdeal hsym
  have hyp : FinrankLinearIndependentCond_2 k d s e x₀ v x V := ⟨hd, hx0, hx1, hlinAux, hHeightOneSpectrumAsIdeal, hsym⟩
  have lmulCharpoly_4 : ∀ b, ∃ γ, PowerSeriesCoeffCond (lmulCharpoly k d x₀) (v b) γ := fun b => by
    obtain ⟨γ, hγ⟩ := hHeightOneSpectrumAsIdeal (Pi.single b 1)
    refine ⟨γ, ?_⟩
    convert hγ using 1
    ext l
    simp [Pi.single_apply]
  have hsdImpl : s ≤ d := by simpa using hlinAux.fintype_card_le_finrank
  obtain ⟨L, _, _, _, ψ, hM, hC⟩ := hx'UAux_2 k F d s x₀ v hd hlinAux lmulCharpoly_4
  have hValueNonneg_31 : ∀ C : Matrix (Fin s) (Fin s) k,
      matrixValEq x₀ ψ (C * v) = algebraMap k L C.det * matrixValEq x₀ ψ v := hC
  obtain ⟨S, logA, hS, hsum, hLogAux_8⟩ := lamAux_84 k F d x₀ hd hx0 hx1
  have mulLeAdd : FinitePlaceLmulCharpolyCond k d x₀ logA := hLogAux_8
  choose below m hbmImpl hSLeUniv using fun a : Fin s => (hFieldEq F L (ψ a).toRingHom).1
  have hBelowEq : ∀ a W, 0 < m a W ∧ ∀ z, W (ψ a z) = below a W z ^ m a W := hbmImpl
  obtain ⟨β, hβ⟩ : ∃ β : FinitePlace L → ℝ, ∀ W, β W =
      -∑ a, (m a W : ℝ) * (logA (below a W) + Real.log (min (below a W x₀) (below a W (1 - x₀)))) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨β', hβ'⟩ : ∃ β' : InfinitePlace L → ℝ, ∀ W, β' W =
      -Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s)) -
        ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) := ⟨_, fun _ => rfl⟩
  have hfin : (Function.support β).Finite := by
    have hT : ((S : Set (FinitePlace F)) ∪ Function.mulSupport (fun P : FinitePlace F => P x₀) ∪
        Function.mulSupport (fun P : FinitePlace F => P (1 - x₀))).Finite :=
      (S.finite_toSet.union (FinitePlace.hasFiniteMulSupport hx0)).union
        (FinitePlace.hasFiniteMulSupport (sub_ne_zero.2 hx1.symm))
    refine (Set.finite_iUnion fun a => ArithVariantsCond_7.belowAux_18 (below a)
      (fun w => (hSLeUniv a w).imp fun _ h => h.1) hT).subset ?_
    intro W hW
    rw [Function.mem_support] at hW
    simp only [Set.mem_iUnion, Set.mem_preimage]
    by_contra hno
    push Not at hno
    refine hW ?_
    rw [hβ, neg_eq_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h := hno a
    simp only [Set.mem_union, Finset.mem_coe, Function.mem_mulSupport, not_or, not_not] at h
    obtain ⟨⟨hIsRatBound, h0⟩, h1⟩ := h
    rw [hS _ hIsRatBound, h0, h1, min_self, Real.log_one]
    simp
  refine wittVector_117 k L (Fin s) ι x V (matrixValEq x₀ ψ v) β β' _ hM hfin (fun C hMatrixEq_23 => ?_) ?_
  · have hNeA : algebraMap k L C.det * matrixValEq x₀ ψ v ≠ 0 :=
        mul_ne_zero ((map_ne_zero _).2 hMatrixEq_23) hM
    refine ⟨fun w W hW smSpan52 => ?_, fun W smSpan52 => ?_⟩
    · have h := onePtD k F L ι d s e x₀ v x V ψ logA W w (fun a => below a W)
          (fun a => m a W) C hyp mulLeAdd hW
        (fun a z => (hBelowEq a W).2 z) smSpan52
      rw [hValueNonneg_31] at h
      rw [hβ]
      exact neg_le_neg (ArithVariantsCond_7.logBound_300 x₀ hx0 hx1 logA _ _ (FinitePlace.pos_iff.2 hNeA) h)
    · have h := hclosedAux_5 k F L ι d s e x₀ v x V ψ W C hyp smSpan52
      rw [hValueNonneg_31] at h
      have h' := ArithVariantsCond_7.logBound_450 W _ (fun a => ψ a x₀) (fun a => (map_ne_zero _).2 hx0)
        (fun a h1 => hx1 ((ψ a).toRingHom.injective (by simpa using h1)))
            (InfinitePlace.pos_iff.2 hNeA) h
      rw [hβ']
      linarith
  · have coeff52 := belowAux_64 k F L s x₀ ψ logA S _ below m hx0 hx1 hS hsum hBelowEq hSLeUniv
    have hfsImpl : ∑ᶠ W, β W = -∑ᶠ W, ∑ a, (m a W : ℝ) *
        (logA (below a W) + Real.log (min (below a W x₀) (below a W (1 - x₀)))) := by
      simp_rw [hβ]
      exact finsum_neg_distrib _
    have hmult : (∑ W : InfinitePlace L, (W.mult : ℝ)) = finrank ℚ L := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hinf : ∑ W : InfinitePlace L, (W.mult : ℝ) * β' W =
        -(finrank ℚ L * Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s))) -
          ∑ W : InfinitePlace L, (W.mult : ℝ) * ∑ a,
              Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) := by
      simp only [hβ', mul_sub, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib,
          ← Finset.sum_mul, hmult]
    have hF : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
    have hL : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 Module.finrank_pos
    have hB : finrank ℚ F * (logarithmicRadical x₀ + logRootDiscr F + 10 * (d + 1) ^ 3) / (finrank ℚ F : ℝ) =
        logarithmicRadical x₀ + logRootDiscr F + 10 * (d + 1) ^ 3 := mul_div_cancel_left₀ _ hF.ne'
    have hc := iSupConstZero_3 d s hsdImpl
    have key : (s * intCoeff x₀ - factorialAux_3 d : ℝ) ≤
        -(s * (logarithmicRadical x₀ + logRootDiscr F + 10 * (d + 1) ^ 3 + 2 - ht x₀)) -
          Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s)) := by
      rw [ArithVariantsCond_7.logEq_61, intCoeff]
      nlinarith
    rw [hB] at coeff52
    rw [hfsImpl, hinf]
    nlinarith [mul_le_mul_of_nonneg_left key hL.le]
end Arithmetic.RelativeForm
end
noncomputable section
namespace Arithmetic.RelativeForm
open Arithmetic.One
namespace LogFactorialCond_3
/-- 由线性关系推出对数的上界。 -/
theorem logLeMul_20 {d : ℕ} (hd : 1 ≤ d) : Real.log (4 * d * 4 ^ d) ≤ 5 * d := by
  have h4 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]
    linarith [Real.log_two_lt_d9]
  have hd0Aux : (0 : ℝ) < d := by exact_mod_cast hd
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
  have := Real.log_le_self (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have h4Impl : (d : ℝ) * Real.log 4 ≤ d * 2 := mul_le_mul_of_nonneg_left h4 hd0Aux.le
  linarith
/-- 由多项式不等式推出对数非负。 -/
theorem logNonneg_67 {d : ℕ} (hd : 1 ≤ d) : 0 ≤ Real.log (4 * d * 4 ^ d) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
  exact Real.log_nonneg (by nlinarith)
/-- 由多项式不等式推出幂的上界。 -/
theorem factorialBound_10 {d : ℕ} : d * (2 + 10 * (d + 1) ^ 3 + 5 * d ^ 2) + d.factorial ≤
    (d + 3).factorial ^ 6 := by
  have hFactorialEqBy_7 : 6 ≤ (d + 3).factorial := by
    have := Nat.factorial_le (show 3 ≤ d + 3 by omega)
    rwa [show Nat.factorial 3 = 6 by rfl] at this
  have hDLeN : d + 1 ≤ (d + 3).factorial := (by omega : d + 1 ≤ d + 3).trans (Nat.self_le_factorial _)
  have hfN : d.factorial ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  generalize (d + 3).factorial = N at hFactorialEqBy_7 hDLeN hfN ⊢
  have q1A : (d + 1) ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left hDLeN 3
  have q2A : d ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have q3A : 2 + 10 * (d + 1) ^ 3 + 5 * d ^ 2 ≤ 17 * N ^ 3 := by
    have : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ (by omega)
    have : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have q4A : d * (2 + 10 * (d + 1) ^ 3 + 5 * d ^ 2) ≤ N * (17 * N ^ 3) :=
    Nat.mul_le_mul (by omega) q3A
  have q5 : N ≤ N ^ 4 := Nat.le_self_pow (by norm_num) N
  have q6 : 18 * N ^ 4 ≤ N ^ 6 := by
    calc 18 * N ^ 4 ≤ (N * N) * N ^ 4 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = N ^ 6 := by ring
  have e : N * (17 * N ^ 3) = 17 * N ^ 4 := by ring
  omega
end LogFactorialCond_3
open LogFactorialCond_3 in
/-- 由多项式不等式推出LogFactorialCond_3。 -/
theorem eqZeroOrPosFactorial : LogFactorialCond_3 := by
  intro d s hs
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain rfl : s = 0 := by omega
    simp [factorialAux_3]
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs' : (s : ℝ) ≤ d := by exact_mod_cast hs
  have hK := logLeMul_20 hd
  have hK0 := logNonneg_67 hd
  have hA : 2 + 10 * ((d : ℝ) + 1) ^ 3 + d * Real.log (4 * d * 4 ^ d) ≤
      2 + 10 * ((d : ℝ) + 1) ^ 3 + 5 * d ^ 2 := by
    have := mul_le_mul_of_nonneg_left hK (by linarith : (0 : ℝ) ≤ d)
    nlinarith
  have hA0Aux : 0 ≤ 2 + 10 * ((d : ℝ) + 1) ^ 3 + d * Real.log (4 * d * 4 ^ d) :=
    (add_nonneg) (by positivity) (mul_nonneg (Nat.cast_nonneg d) hK0)
  have a1 := mul_le_mul hs' hA hA0Aux (by linarith)
  have hfac : Real.log s.factorial ≤ d.factorial := by
    refine (Real.log_le_self (Nat.cast_nonneg _)).trans ?_
    exact_mod_cast Nat.factorial_le hs
  have key : ((d * (2 + 10 * (d + 1) ^ 3 + 5 * d ^ 2) + d.factorial : ℕ) : ℝ) ≤
      (factorialAux_3 d : ℝ) := by
    unfold factorialAux_3
    exact_mod_cast factorialBound_10
  push_cast at key
  linarith
end Arithmetic.RelativeForm
end
noncomputable section
namespace Arithmetic.RelativeForm
open NumberField Module IsDedekindDomain
open AbcStatement (logarithmicRadical)
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明赋值恒等式。 -/
private theorem finitePlaceIffAsIdeal (P : FinitePlace F) (x : F) :
    P x = 1 ↔ P.maximalIdeal.valuation F x = 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding,
      NumberField.HeightOneSpectrum.adicAbv_def, NNReal.coe_eq_one]
  exact WithZeroMulInt.toNNReal_eq_one_iff _ (NumberField.HeightOneSpectrum.absNorm_ne_zero _)
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _).ne'
/-- 改写后证明x₀的等价刻画。 -/
private theorem subIffMaximalIdeal (P : FinitePlace F) (x₀ : F) :
    ¬ (P x₀ = 1 ∧ P (1 - x₀) = 1) ↔
      (P.maximalIdeal.valuation F x₀ ≠ 1 ∨ P.maximalIdeal.valuation F (x₀ - 1) ≠ 1) := by
  rw [finitePlaceIffAsIdeal, finitePlaceIffAsIdeal, Valuation.map_sub_swap]
  tauto
/-- 化简后证明HeightOneSpectrum。 -/
private theorem heightOneSpectrumNeVal {x₀ : F} (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x₀ ≠ 1 ∨ v.valuation F (x₀ - 1) ≠ 1}.Finite := by
  have h1 : (1 - x₀) ≠ 0 := sub_ne_zero.2 (Ne.symm hx1)
  have hfin := (FinitePlace.hasFiniteMulSupport hx0).union (FinitePlace.hasFiniteMulSupport h1)
  refine (hfin.preimage (fun a _ b _ h => FinitePlace.mk_eq_iff.1 h)).subset fun v hvAux => ?_
  have := (subIffMaximalIdeal (FinitePlace.mk v) x₀).2 (by rwa [FinitePlace.maximalIdeal_mk])
  simp only [Set.mem_preimage, Set.mem_union, Function.mem_mulSupport]
  tauto
/-- 逐步推得属于T.filter。 -/
private theorem filterLeFinrank {x₀ : F} (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1) (T : Finset (FinitePlace F)) :
    ∑ P ∈ T.filter (fun P => ¬ (P x₀ = 1 ∧ P (1 - x₀) = 1)),
      Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) ≤ finrank ℚ F * logarithmicRadical x₀ := by
  classical
  have hS := heightOneSpectrumNeVal hx0 hx1
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℚ) (M := F)).ne'
  have e : (finrank ℚ F : ℝ) * logarithmicRadical x₀ = ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F x₀ ≠ 1 ∨ v.valuation F (x₀ - 1) ≠ 1}, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [AbcStatement.logarithmicRadical, mul_div_cancel₀ _ hd]
    rfl
  rw [e, finsum_mem_eq_finite_toFinset_sum _ hS]
  calc _ = ∑ v ∈ (T.filter fun P => ¬ (P x₀ = 1 ∧ P (1 - x₀) = 1)).image FinitePlace.maximalIdeal,
        Real.log (Ideal.absNorm v.asIdeal) :=
        (Finset.sum_image fun a _ b _ h => FinitePlace.maximalIdeal_injective h).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun v hvAux => ?_) fun v _ _ =>
        Real.log_natCast_nonneg _
  obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hvAux
  rw [Set.Finite.mem_toFinset]
  exact (subIffMaximalIdeal P x₀).1 (Finset.mem_filter.1 hP).2
/-- 由线性关系推出ArithVariantsCond_18。 -/
theorem filterFactorial : ArithVariantsCond_18 := by
  intro hR k F _ _ _ _ _ d x₀ e s hx0 hx1 he
  classical
  set T := s.filter (fun P => P (d.factorial : F) = 1)
  have hT : ∀ P ∈ T, P (d.factorial : F) = 1 := fun P hP => (Finset.mem_filter.1 hP).2
  clear_value T
  have h1 := hR k F T e fun P _ => he P
  have h2 := filterLeFinrank hx0 hx1 T
  have h3 : ∑ P ∈ T, factorialLog d x₀ e P = ∑ P ∈ T,
      ((e P : ℝ) - 1) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) +
      ∑ P ∈ T.filter (fun P => ¬ (P x₀ = 1 ∧ P (1 - x₀) = 1)),
        Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun P hP => ?_
    unfold factorialLog
    split_ifs with hd hc <;> first | exact absurd (hT P hP) hd | ring
  rw [h3]
  linarith
end Arithmetic.RelativeForm
end
end

/- P.M53991 -/
/- 在相对扩张中比较根基、高度和判别式项。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm
open NumberField IsDedekindDomain Module
namespace NumFieldFinitePlaceCond_13
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明绝对范数恒等式。 -/
theorem idealEq_11 (P : FinitePlace F) {z : F} (hz : z ≠ 0) :
    P z = (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P z) := by
  have h0 : P.maximalIdeal.valuation F z ≠ 0 := (Valuation.ne_zero_iff _).mpr hz
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ h0, order, neg_neg]
  simp
/-- 由one_lt_absNorm推出绝对范数的上界。 -/
theorem idealStrictBound (P : FinitePlace F) : (1 : ℝ) < Ideal.absNorm P.maximalIdeal.asIdeal := by
  exact_mod_cast HeightOneSpectrum.one_lt_absNorm P.maximalIdeal
/-- 整理多项式得对数恒等式。 -/
theorem logEqOrder (P : FinitePlace F) {z : F} (hz : z ≠ 0) :
    -Real.log (P z) = order P z * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) := by
  rw [idealEq_11 P hz, Real.log_zpow]
  push_cast
  ring
/-- 用反证法证明order至少为一。 -/
theorem oneLeHahnSeries (P : FinitePlace F) {z : F} (hz : z ≠ 0) (h : P z < 1) : 1 ≤ order P z := by
  have h1 := logEqOrder P hz
  have h2 : Real.log (P z) < 0 := Real.log_neg (FinitePlace.pos_iff.2 hz) h
  have h3 : 0 < Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) := Real.log_pos (idealStrictBound P)
  have h4 : (0 : ℝ) < order P z := by
    by_contra hc
    push Not at hc
    nlinarith
  have h5 : 0 < order P z := by exact_mod_cast h4
  omega
/-- 改写后证明至多为一。 -/
theorem oneBound_61 (P : FinitePlace F) (n : ℕ) : P n ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  simpa using FinitePlace.norm_le_one F P.maximalIdeal (n : 𝓞 F)
/-- 用反证法证明所需的q存在。 -/
theorem primeLtOne (P : FinitePlace F) {m : ℕ} (hm : m ≠ 0) (h : P m < 1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ P q < 1 := by
  by_contra H
  push Not at H
  have hm1 : P m = 1 := by
    rw [← Nat.prod_primeFactorsList hm, Nat.cast_list_prod, map_list_prod, List.map_map]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    exact le_antisymm (oneBound_61 P q)
      (H q (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq))
  linarith
/-- 改写后证明绝对范数的上界。 -/
theorem idealBound_18 (P : FinitePlace F) {q : ℕ} (hq : q.Prime) (h : P q < 1) :
    (q : ℝ) ≤ Ideal.absNorm P.maximalIdeal.asIdeal := by
  have hmem : (q : 𝓞 F) ∈ P.maximalIdeal.asIdeal :=
    (FinitePlace.norm_lt_one_iff_mem F P.maximalIdeal (q : 𝓞 F)).1
        (by rw [FinitePlace.norm_embedding_eq]; simpa using h)
  have hdvd : Ideal.absNorm P.maximalIdeal.asIdeal ∣ q ^ finrank ℤ (𝓞 F) := by
    have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hmem)
    rwa [Ideal.absNorm_span_singleton, show (q : 𝓞 F) = algebraMap ℤ (𝓞 F) (q : ℤ) by simp,
      Algebra.norm_algebraMap, Int.natAbs_pow, Int.natAbs_natCast] at this
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hq).1 hdvd
  have h1 := HeightOneSpectrum.one_lt_absNorm P.maximalIdeal
  rw [hj] at h1 ⊢
  have hj0 : j ≠ 0 := by
    rintro rfl
    simp at h1
  exact_mod_cast Nat.le_self_pow hj0 q
/-- 整理多项式得属于Real.log。 -/
theorem logLeFinrank_5 (T : Finset (FinitePlace F)) {n : ℕ} (hn : n ≠ 0) :
    ∑ P ∈ T, -Real.log (P n) ≤ finrank ℚ F * Real.log n := by
  classical
  have hn' : (n : F) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hfin := FinitePlace.hasFiniteMulSupport hn'
  have hpos : ∀ P : FinitePlace F, 0 < P n := fun P => FinitePlace.pos_iff.2 hn'
  calc ∑ P ∈ T, -Real.log (P n) ≤ ∑ P ∈ T ∪ hfin.toFinset, -Real.log (P n) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun P _ _ =>
          neg_nonneg.2 (Real.log_nonpos (hpos P).le (oneBound_61 P n))
    _ = -Real.log (∏ᶠ P : FinitePlace F, P n) := by
        rw [finprod_eq_prod_of_mulSupport_subset _ (s := T ∪ hfin.toFinset)
          (fun P hP => Finset.mem_union_right _ (hfin.mem_toFinset.2 hP)),
          Real.log_prod fun P _ => (hpos P).ne', Finset.sum_neg_distrib]
    _ = finrank ℚ F * Real.log n := by
        rw [FinitePlace.prod_eq_inv_abs_norm hn', show (n : F) =
            algebraMap ℚ F n by simp, Algebra.norm_algebraMap]
        push_cast
        rw [abs_pow, Nat.abs_cast, Real.log_inv, Real.log_pow]
        ring
/-- 由线性关系推出对数的上界。 -/
theorem logLeMul_12 {d : ℕ} (hd : 1 ≤ d) : Real.log (4 * d * 4 ^ d) ≤ 5 * d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h4 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]
    linarith [Real.log_two_lt_d9]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
  have := Real.log_le_self (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have h4Impl : (d : ℝ) * Real.log 4 ≤ d * 2 := mul_le_mul_of_nonneg_left h4 (by positivity)
  linarith
/-- 用反证法证明factorialLog的上界。 -/
theorem logBound_345 {k : Type} [Field k] [NumberField k] [Algebra k F] {d : ℕ} (x₀ : F)
    {e : FinitePlace F → ℤ}
    (he : FinitePlaceOrderCond k e) (P : FinitePlace F) (hP : P (d.factorial : F) ≠ 1) :
    factorialLog d x₀ e P ≤ (d + 1) * -Real.log (P (d.factorial : F)) +
      d * Real.log (4 * d * 4 ^ d) *
        ∑ q ∈ (Finset.range (d + 1)).filter Nat.Prime, -Real.log (P q) / Real.log q := by
  obtain ⟨w, π, ⟨m, -, hMvPolyEqZero_2⟩, hπ, hEqnEqBy⟩ := he P
  have hlt : P (d.factorial : F) < 1 := lt_of_le_of_ne (oneBound_61 P _) hP
  obtain ⟨q, hq, hNatDegreeStrictBound, realAux_31⟩ := primeLtOne P (Nat.factorial_ne_zero d) hlt
  have hDvdFactorialEq : q ≤ d := hq.dvd_factorial.1 hNatDegreeStrictBound
  have hq0Aux : (q : F) ≠ 0 := Nat.cast_ne_zero.2 hq.ne_zero
  have hValueNeZero : π ≠ 0 := by
    rintro rfl
    simp [order] at hπ
  have cplx7 : 0 < Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := Real.log_pos (idealStrictBound w)
  have hPMembership : (e P : ℝ) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) =
      m * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
    have h1 := logEqOrder P ((map_ne_zero (algebraMap k F)).2 hValueNeZero)
    have h2 := logEqOrder w hValueNeZero
    rw [hEqnEqBy] at h1
    rw [hπ] at h2
    push_cast at h2
    rw [← h1, hMvPolyEqZero_2, Real.log_pow, show Real.log (w π) =
        -Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) by linarith]
    ring
  have hqw : P (q : F) = w q ^ m := by simpa using hMvPolyEqZero_2 q
  have hwq : w q < 1 := by
    by_contra hc
    push Not at hc
    have := one_le_pow₀ (n := m) hc
    linarith
  have hOrderBound_2 := oneLeHahnSeries w (Nat.cast_ne_zero.2 hq.ne_zero) hwq
  have hLogEqBy_187 : (m : ℝ) * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ -Real.log (P q) := by
    rw [hqw, Real.log_pow, neg_mul_eq_mul_neg, logEqOrder w (Nat.cast_ne_zero.2 hq.ne_zero)]
    have : (1 : ℝ) ≤ order w q := by exact_mod_cast hOrderBound_2
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left cplx7.le this) (Nat.cast_nonneg m)
  have hLogEqBy_135 : -Real.log (P q) ≤ -Real.log (P (d.factorial : F)) := by
    obtain ⟨r, hr⟩ := hNatDegreeStrictBound
    have hr0 : (r : F) ≠ 0 := by
      rintro h0
      have : r = 0 := by exact_mod_cast h0
      subst this
      simp at hr
      exact Nat.factorial_ne_zero d hr
    have hfac : P (d.factorial : F) = P q * P r := by rw [hr]; push_cast; exact map_mul P _ _
    have hle : P (d.factorial : F) ≤ P q := by
      rw [hfac]
      exact mul_le_of_le_one_right (apply_nonneg P _) (oneBound_61 P r)
    have hpos : 0 < P (d.factorial : F) :=
        FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d))
    linarith [Real.log_le_log hpos hle]
  have logAux_150 : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have honeA : 1 ≤ -Real.log (P q) / Real.log q := by
    rw [le_div_iff₀ logAux_150, one_mul, logEqOrder P hq0Aux]
    have h1 : (1 : ℝ) ≤ order P q := by exact_mod_cast oneLeHahnSeries P hq0Aux realAux_31
    have h2 : Real.log q ≤ Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) :=
      Real.log_le_log (by exact_mod_cast hq.pos) (idealBound_18 P hq realAux_31)
    have h3 : 0 ≤ Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) :=
        (Real.log_pos (idealStrictBound P)).le
    nlinarith
  have hsum : 1 ≤ ∑ q ∈ (Finset.range (d + 1)).filter Nat.Prime, -Real.log (P q) / Real.log q := by
    refine honeA.trans (Finset.single_le_sum (f := fun q : ℕ => -Real.log (P q) / Real.log q)
        (fun q' _ => ?_)
      (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hDvdFactorialEq), hq⟩))
    refine div_nonneg (neg_nonneg.2 ?_) (Real.log_natCast_nonneg q')
    rcases eq_or_ne q' 0 with rfl | hq'
    · simp
    · exact Real.log_nonpos (apply_nonneg P _) (oneBound_61 P q')
  have hc : 0 ≤ (d : ℝ) * Real.log (4 * d * 4 ^ d) := by
    have hd1Aux : (1 : ℝ) ≤ d := by exact_mod_cast (hq.two_le.trans hDvdFactorialEq).trans' (by norm_num)
    have : (1 : ℝ) ≤ 4 * d * 4 ^ d := by
      have : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
      nlinarith
    exact mul_nonneg (by positivity) (Real.log_nonneg this)
  have hcSImpl := le_mul_of_one_le_right hc hsum
  simp only [factorialLog, hP, ↓reduceIte]
  nlinarith
end NumFieldFinitePlaceCond_13
open NumFieldFinitePlaceCond_13 in
/-- 由多项式不等式推出该结论。 -/
theorem rangeFilter_20 : NumFieldFinitePlaceCond_13 := by
  intro k F _ _ _ _ _ d x₀ e s he
  set Q := (Finset.range (d + 1)).filter Nat.Prime
  set c : ℝ := d * Real.log (4 * d * 4 ^ d)
  set r : ℝ := (finrank ℚ F : ℝ)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hc : 0 ≤ c ∧ c ≤ 5 * d ^ 2 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [c]
    · have h := logLeMul_12 hd
      have h1 : (1 : ℝ) ≤ 4 * d * 4 ^ d := by
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd
        have : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
        nlinarith
      refine ⟨mul_nonneg (by positivity) (Real.log_nonneg h1), ?_⟩
      have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
      nlinarith
  have hL : Real.log (d.factorial : ℕ) ≤ (d : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have h1 : Real.log (d.factorial : ℕ) ≤ Real.log ((d : ℝ) ^ d) :=
        Real.log_le_log (by exact_mod_cast Nat.factorial_pos d)
            (by exact_mod_cast Nat.factorial_le_pow d)
      rw [Real.log_pow] at h1
      have h2 := Real.log_le_self (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
      have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
      nlinarith
  have hQ : (Q.card : ℝ) ≤ d + 1 := by
    have := (Finset.card_filter_le (Finset.range (d + 1)) Nat.Prime).trans
        (Finset.card_range (d + 1)).le
    exact_mod_cast this
  calc ∑ P ∈ s.filter (fun P => P (d.factorial : F) ≠ 1), factorialLog d x₀ e P
      ≤ ∑ P ∈ s.filter (fun P => P (d.factorial : F) ≠ 1),
          ((d + 1) * -Real.log (P (d.factorial : F)) + c * ∑ q ∈ Q, -Real.log (P q) / Real.log q) :=
        Finset.sum_le_sum fun P hP => logBound_345 x₀ he P (Finset.mem_filter.1 hP).2
    _ = (d + 1) * ∑ P ∈ s.filter (fun P => P (d.factorial : F) ≠ 1),
        -Real.log (P (d.factorial : F)) +
          c * ∑ q ∈ Q, (∑ P ∈ s.filter (fun P => P (d.factorial : F) ≠ 1), -Real.log (P q)) /
              Real.log q := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
        simp_rw [Finset.sum_div]
    _ ≤ (d + 1) * (r * Real.log (d.factorial : ℕ)) + c * ∑ q ∈ Q, r * Real.log q / Real.log q := by
        gcongr with q hq
        all_goals first
          | exact logLeFinrank_5 _ (Nat.factorial_ne_zero d)
          | exact hc.1
          | exact Real.log_natCast_nonneg _
          | exact logLeFinrank_5 _ (Finset.mem_filter.1 hq).2.ne_zero
    _ = (d + 1) * (r * Real.log (d.factorial : ℕ)) + c * (Q.card * r) := by
        congr 2
        rw [Finset.sum_congr rfl fun q hq => mul_div_cancel_right₀ r
          (Real.log_pos (by exact_mod_cast (Finset.mem_filter.1 hq).2.one_lt)).ne',
              Finset.sum_const, nsmul_eq_mul]
    _ ≤ r * (10 * (d + 1) ^ 3) := by
        have h1 : (d + 1) * (r * Real.log (d.factorial : ℕ)) ≤ (d + 1) * (r * d ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL hr) (by positivity)
        have h2 : c * (Q.card * r) ≤ 5 * d ^ 2 * ((d + 1) * r) :=
          mul_le_mul hc.2 (mul_le_mul_of_nonneg_right hQ hr) (by positivity) (by positivity)
        have h3 : (6 : ℝ) * d ^ 2 * (d + 1) ≤ 10 * (d + 1) ^ 3 := by
          have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          nlinarith
        have h4 := mul_le_mul_of_nonneg_left h3 hr
        nlinarith
end Arithmetic.RelativeForm
end
end

/- P.M83760 -/
/- 在相对扩张中比较根基、高度和判别式项。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm.PderivXSubstitutionTheory
open MvPolynomial Arithmetic.V
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
variable {k : Type} [CommRing k]
/-- 改写后证明derivationAux_2恒等式。 -/
theorem derivationEqAeval {γ ι : Type} (c : γ → k) (x : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    derivationAux_2 c x P = aeval (Sum.elim c x) P := by
  rw [derivationAux_2, aeval_def, algebraMap_int_eq]
  rfl
/-- 用归纳法证明求值恒等式。 -/
theorem aevalEq_52 {σ τ : Type} (y : τ → k) (Φ : σ → MvPolynomial τ ℤ) (P : MvPolynomial σ ℤ) :
    aeval y (aeval Φ P) = aeval (fun m => aeval y (Φ m)) P := by
  induction P using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h => simp only [map_mul, aeval_X, h]
/-- 用归纳法证明求值恒等式。 -/
theorem pderivEqPoly {σ τ R : Type} [Fintype σ] [DecidableEq σ] [CommRing R]
    (Φ : σ → MvPolynomial τ R)
    (P : MvPolynomial σ ℤ) (j : τ) : pderiv j (aeval Φ P) = ∑ m,
        aeval Φ (pderiv m P) * pderiv j (Φ m) := by
  induction P using MvPolynomial.induction_on with
  | C z =>
    rw [aeval_C, show algebraMap ℤ (MvPolynomial τ R) z = C (z : R) by simp, pderiv_C]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    rw [map_mul, aeval_X, Derivation.leibniz, h]
    simp only [Derivation.leibniz, pderiv_X, map_add, smul_eq_mul, map_mul, add_mul,
        Finset.sum_add_distrib]
    simp [Pi.single_apply, Finset.mul_sum, mul_comm]
    exact Finset.sum_congr rfl fun _ _ => by ring
section EtaleCoordinates_2
variable {γ ι : Type} [Fintype ι]
/-- 以求和定义derivationPderiv。 -/
def derivationPderiv (c : γ → k) (x w : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) : k :=
  ∑ l, derivationAux_2 c x (pderiv (.inr l) P) * w l
variable (c : γ → k) (x w : ι → k)
/-- 化简后证明差恒等式。 -/
theorem derivationPderivEq (P Q : MvPolynomial (γ ⊕ ι) ℤ) :
    derivationPderiv c x w (P - Q) = derivationPderiv c x w P - derivationPderiv c x w Q := by
  simp [derivationPderiv, sub_mul, Finset.sum_sub_distrib]
/-- 化简后证明derivationPderiv为零。 -/
theorem derivationPderivEqZero_3 : derivationPderiv c x w (1 : MvPolynomial (γ ⊕ ι) ℤ) = 0 := by
  simp [derivationPderiv]
/-- 化简后证明derivationPderiv为零。 -/
theorem derivationPderivEqZero_2 (g : γ) : derivationPderiv c x w (X (.inl g) : MvPolynomial (γ ⊕ ι) ℤ) = 0 := by
  classical
  simp [derivationPderiv, pderiv_X]
/-- 改写后证明derivationPderiv恒等式。 -/
theorem derivationPderivEqAeval_2 [DecidableEq ι] (Q : MvPolynomial ι ℤ) :
    derivationPderiv c x w (rename .inr Q : MvPolynomial (γ ⊕ ι) ℤ) = ∑ l,
        aeval x (pderiv l Q) * w l := by
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pderiv_rename Sum.inr_injective, derivationEqAeval, aeval_rename]
  rfl
/-- 化简后证明求值恒等式。 -/
theorem derivationPderivEqAeval {σ : Type} [Fintype σ] [DecidableEq σ] (Φ : σ → MvPolynomial (γ ⊕ ι) ℤ)
    (P : MvPolynomial σ ℤ) :
    derivationPderiv c x w (aeval Φ P) = ∑ m, aeval (fun n => derivationAux_2 c x (Φ n))
        (pderiv m P) * derivationPderiv c x w (Φ m) := by
  simp only [derivationPderiv, pderivEqPoly, map_sum, map_mul, derivationEqAeval, aevalEq_52,
      Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm
end EtaleCoordinates_2
section Substitution
variable {γ ι : Type} (c : γ → k)
/-- 用归纳法证明求值恒等式。 -/
theorem aevalEq_15 (x : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) : aeval x (subst c P) =
    derivationAux_2 c x P := by
  rw [subst, derivationEqAeval]
  induction P using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h =>
    simp only [map_mul, aeval_X, h]
    rcases m with g | l <;> simp
/-- 用归纳法证明pderiv恒等式。 -/
theorem pderivEqAeval_2 [DecidableEq ι] (P : MvPolynomial (γ ⊕ ι) ℤ) (l : ι) :
    pderiv l (subst c P) = subst c (pderiv (.inr l) P) := by
  classical
  rw [subst, subst]
  induction P using MvPolynomial.induction_on with
  | C z =>
    rw [aeval_C, show algebraMap ℤ (MvPolynomial ι k) z = C (z : k) by simp, pderiv_C]
    simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h =>
    rcases m with g | l'
    · simp [Derivation.leibniz, h, pderiv_X]
    · simp only [map_mul, aeval_X, Derivation.leibniz, h, pderiv_X, Pi.single_apply, Sum.elim_inr,
          smul_eq_mul,
        Sum.inr.injEq]
      split_ifs <;> simp
end Substitution
end Arithmetic.RelativeForm.PderivXSubstitutionTheory
end
noncomputable section
namespace Arithmetic.RelativeForm.PderivCInrInjectiveTheory
open MvPolynomial Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.RelativeForm.PderivXSubstitutionTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
variable {k : Type} [Field k] {d N : ℕ} (𝓛 : IsAlgClosedCharZeroCond_2 (Fin d) 0) (a : Fin d → k)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)
/-- 由比值定义UnivCarrier。 -/
abbrev UnivCarrier : Type := {l : Fin d // l ∉ Finset.univ.map 𝓛.e}
/-- 由比值定义AevalCarrier。 -/
abbrev AevalCarrier : Type := {i : Fin N // aeval a (ξ i) ≠ 0}
/-- 给出Fintype的实例。 -/
instance : Fintype (AevalCarrier a ξ) := Fintype.ofFinite _
/-- 由UnivCarrier构造Variants。 -/
abbrev Variants : Type := UnivCarrier 𝓛 ⊕ (Unit ⊕ AevalCarrier a ξ)
/-- 由Fintype.card构造uNeRk。 -/
abbrev uNeRk : ℕ := Fintype.card (Variants 𝓛 a ξ)
/-- 取cardOnePt2为(Fintype.equivFin _).symm。 -/
def cardOnePt2 : Fin (uNeRk 𝓛 a ξ) ≃ Variants 𝓛 a ξ := (Fintype.equivFin _).symm
/-- 由Fin构造ArRelativeCarrier。 -/
abbrev ArRelativeCarrier : Type := Fin 𝓛.s ⊕ Fin (uNeRk 𝓛 a ξ)
variable {𝓛} in
/-- 取memMap为(Finset.mem_map.1 h).choose。 -/
def memMap {l : Fin d} (h : l ∈ Finset.univ.map 𝓛.e) : Fin 𝓛.s := (Finset.mem_map.1 h).choose
variable {𝓛} in
/-- 由1推出memMap恒等式。 -/
theorem memMapEqL {l : Fin d} (h : l ∈ Finset.univ.map 𝓛.e) : 𝓛.e (memMap h) = l :=
  (Finset.mem_map.1 h).choose_spec.2
/-- 由mem_map_of_mem推出属于Finset.univ.map。 -/
theorem univMem2 (j : Fin 𝓛.s) : 𝓛.e j ∈ Finset.univ.map 𝓛.e :=
  Finset.mem_map_of_mem _ (Finset.mem_univ j)
/-- 按条件分段定义shift。 -/
def shift (l : Fin d) : ℤ := by
  classical
  exact if a l = 0 then 1 else 0
/-- 化简后证明和式非零。 -/
theorem shiftNeZero_2 (l : Fin d) : a l + shift a l ≠ 0 := by
  unfold shift
  split_ifs with h <;> simp [h]
/-- 化简后证明shift至多为一。 -/
theorem shiftLeOne (l : Fin d) : (shift a l).natAbs ≤ 1 := by
  unfold shift
  split_ifs <;> simp
/-- 由inr构造mvPolyAux_197。 -/
def mvPolyAux_197 (δ : Variants 𝓛 a ξ) : MvPolynomial (ArRelativeCarrier 𝓛 a ξ) ℤ := X (.inr ((cardOnePt2 𝓛 a ξ).symm δ))
/-- 按条件分段定义coordA。 -/
def coordA (l : Fin d) : MvPolynomial (ArRelativeCarrier 𝓛 a ξ) ℤ :=
  if h : l ∈ Finset.univ.map 𝓛.e then X (.inl (memMap h)) else mvPolyAux_197 𝓛 a ξ
      (.inl ⟨l, h⟩) - C (shift a l)
omit [Field k] in
/-- 由e.injective推出memMap恒等式。 -/
theorem memMapEqJ (j : Fin 𝓛.s) (h : 𝓛.e j ∈ Finset.univ.map 𝓛.e) : memMap h = j :=
  𝓛.e.injective (memMapEqL h)
/-- 化简后证明coordA恒等式。 -/
theorem coordEqInl (j : Fin 𝓛.s) : coordA 𝓛 a ξ (𝓛.e j) = X (.inl j) := by
  simp only [coordA, univMem2, ↓reduceDIte, memMapEqJ]
/-- 化简后证明coordA恒等式。 -/
theorem coordEqMvPoly (u : UnivCarrier 𝓛) : coordA 𝓛 a ξ u.1 =
    mvPolyAux_197 𝓛 a ξ (.inl u) - C (shift a u.1) := by
  simp only [coordA, u.2, ↓reduceDIte]
/-- 逐点定义lift。 -/
def lift (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) : MvPolynomial (𝓛.γ ⊕ ArRelativeCarrier 𝓛 a ξ) ℤ :=
  aeval (Sum.elim (fun g => X (.inl g)) fun l => rename .inr (coordA 𝓛 a ξ l)) P
/-- 定义matrixCard的取值规则。 -/
def matrixCard : Variants 𝓛 a ξ → MvPolynomial (𝓛.γ ⊕ ArRelativeCarrier 𝓛 a ξ) ℤ
  | .inl u => lift 𝓛 a ξ (𝓛.R u.1)
  | .inr (.inl _) => rename .inr (mvPolyAux_197 𝓛 a ξ (.inr (.inl ()))) - 1
  | .inr (.inr z) => rename .inr (mvPolyAux_197 𝓛 a ξ (.inr (.inr z))) - lift 𝓛 a ξ
                       (rename .inr (ξ z.1))
/-- 逐点定义supportMatrix。 -/
def supportMatrix : IsAlgClosedCharZeroCond_2 (Fin 𝓛.s) (uNeRk 𝓛 a ξ) where
  γ := 𝓛.γ
  c := 𝓛.c
  s := 𝓛.s
  e := Function.Embedding.refl _
  R := fun _ => 0
  ρ := fun j => matrixCard 𝓛 a ξ (cardOnePt2 𝓛 a ξ j)
/-- 定义variantsAux_2的取值规则。 -/
def variantsAux_2 : Variants 𝓛 a ξ → k
  | .inl u => a u.1 + shift a u.1
  | .inr (.inl _) => 1
  | .inr (.inr z) => aeval a (ξ z.1)
/-- 逐点定义val4。 -/
def val4 : ArRelativeCarrier 𝓛 a ξ → k := Sum.elim (a ∘ 𝓛.e) fun j => variantsAux_2 𝓛 a ξ (cardOnePt2 𝓛 a ξ j)
/-- 定义variantsAux的取值规则。 -/
def variantsAux (v : Matrix (Fin 𝓛.s) (Fin d) k) (i : Fin 𝓛.s) : Variants 𝓛 a ξ → k
  | .inl u => v i u.1
  | .inr (.inl _) => 0
  | .inr (.inr z) => ∑ l, aeval a (pderiv l (ξ z.1)) * v i l
/-- 按条件分段定义tangent。 -/
def tangent (v : Matrix (Fin 𝓛.s) (Fin d) k) : Matrix (Fin 𝓛.s) (ArRelativeCarrier 𝓛 a ξ) k :=
  fun i => Sum.elim (fun j => if i = j then 1 else 0) fun j => variantsAux 𝓛 a ξ v i (cardOnePt2 𝓛 a ξ j)
/-- 化简后证明求值恒等式。 -/
theorem aevalEqVariants (δ : Variants 𝓛 a ξ) : aeval (val4 𝓛 a ξ) (mvPolyAux_197 𝓛 a ξ δ) =
    variantsAux_2 𝓛 a ξ δ := by
  simp [mvPolyAux_197, val4]
/-- 分情形证明求值恒等式。 -/
theorem aevalEqAlgebraMap_7 (l : Fin d) : aeval (val4 𝓛 a ξ) (coordA 𝓛 a ξ l) = a l := by
  by_cases h : l ∈ Finset.univ.map 𝓛.e
  · simp only [coordA, h, ↓reduceDIte]
    simp [val4, memMapEqL h]
  · rw [coordEqMvPoly 𝓛 a ξ ⟨l, h⟩, map_sub, aevalEqVariants]
    simp [variantsAux_2]
/-- 逐点验证求值恒等式。 -/
theorem aevalEqElim (c : 𝓛.γ → k) :
    (fun m => aeval (Sum.elim c (val4 𝓛 a ξ))
      (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (coordA 𝓛 a ξ l)) m :
          MvPolynomial _ ℤ)) =
      Sum.elim c a := by
  funext m
  rcases m with g | l
  · simp
  · simp only [Sum.elim_inr, aeval_rename]
    exact aevalEqAlgebraMap_7 𝓛 a ξ l
/-- 改写后证明derivationAux_2恒等式。 -/
theorem derivationEq_8 (c : 𝓛.γ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    derivationAux_2 c (val4 𝓛 a ξ) (lift 𝓛 a ξ P) = derivationAux_2 c a P := by
  rw [derivationEqAeval, derivationEqAeval, lift, aevalEq_52, aevalEqElim]
variable {𝓛 a}
/-- 改写后证明derivationAux_2为零。 -/
theorem derivationEqZero_3 (c : 𝓛.γ → k) (hS : LamAevalCond 𝓛 c a) (δ : Variants 𝓛 a ξ) :
    derivationAux_2 c (val4 𝓛 a ξ) (matrixCard 𝓛 a ξ δ) = 0 := by
  rcases δ with u | _ | z
  · rw [matrixCard, derivationEq_8, ← aevalEq_15]
    exact hS.1 u.1 u.2
  · simp [matrixCard, derivationEqAeval, aeval_rename, aevalEqVariants, variantsAux_2]
  · rw [matrixCard, map_sub, derivationEq_8, derivationEqAeval, derivationEqAeval, aeval_rename, aeval_rename]
    simp [Function.comp_def, aevalEqVariants, variantsAux_2]
/-- 化简后证明val4非零。 -/
theorem valuationEqNeZero (ha : ∀ i, a (𝓛.e i) ≠ 0) (l : ArRelativeCarrier 𝓛 a ξ) : val4 𝓛 a ξ l ≠ 0 := by
  rcases l with j | j
  · exact ha j
  · simp only [val4, Sum.elim_inr]
    rcases cardOnePt2 𝓛 a ξ j with u | _ | z
    · exact shiftNeZero_2 a u.1
    · exact one_ne_zero
    · exact z.2
end Arithmetic.RelativeForm.PderivCInrInjectiveTheory
end
end

/- P.M78993 -/
/- 在相对扩张中比较根基、高度和判别式项。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm.PderivCInrInjectiveTheory
open MvPolynomial Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.RelativeForm.PderivXSubstitutionTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
variable {k : Type} [Field k] {d N : ℕ} {𝓛 : IsAlgClosedCharZeroCond_2 (Fin d) 0} {a : Fin d → k}
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)
omit [Field k] in
/-- 化简后证明和式恒等式。 -/
theorem aevalEq_152 {ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (x w : ι → k) (n : ι) :
    ∑ l, aeval x (pderiv l (X n : MvPolynomial ι ℤ)) * w l = w n := by
  simp [pderiv_X, Pi.single_apply]
omit [Field k] in
/-- 化简后证明derivationPderiv恒等式。 -/
theorem derivationPderivEq_2 {γ ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (c : γ → k)
    (x w : ι → k) (n : ι) :
    derivationPderiv c x w (X (.inr n) : MvPolynomial (γ ⊕ ι) ℤ) = w n := by
  classical
  simp [derivationPderiv, pderiv_X, Pi.single_apply]
/-- 改写后证明derivationPderiv恒等式。 -/
theorem derivationPderivEqDerivation (c : 𝓛.γ → k) (w : ArRelativeCarrier 𝓛 a ξ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    derivationPderiv c (val4 𝓛 a ξ) w (lift 𝓛 a ξ P) =
      ∑ m, derivationAux_2 c a (pderiv (.inr m) P) * ∑ l,
          aeval (val4 𝓛 a ξ) (pderiv l (coordA 𝓛 a ξ m)) * w l := by
  classical
  have hvAux : (fun n => derivationAux_2 c (val4 𝓛 a ξ)
      (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (coordA 𝓛 a ξ l)) n :
          MvPolynomial _ ℤ)) =
      Sum.elim c a := by
    simp only [derivationEqAeval]
    exact aevalEqElim 𝓛 a ξ c
  rw [lift, derivationPderivEqAeval, hvAux, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, derivationPderivEqZero_2, mul_zero, Finset.sum_const_zero,
      zero_add,
    derivationPderivEqAeval_2, derivationEqAeval]
/-- 分情形证明和式恒等式。 -/
theorem aevalEq_367 {v : Matrix (Fin 𝓛.s) (Fin d) k}
    (hvAux : ∀ i j, v i (𝓛.e j) = if i = j then 1 else 0)
    (i : Fin 𝓛.s) (m : Fin d) :
    ∑ l, aeval (val4 𝓛 a ξ) (pderiv l (coordA 𝓛 a ξ m)) * tangent 𝓛 a ξ v i l = v i m := by
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [coordEqInl, aevalEq_152, hvAux]
    rfl
  · rw [coordEqMvPoly 𝓛 a ξ ⟨m, h⟩]
    simp only [map_sub, pderiv_C, sub_zero, mvPolyAux_197, aevalEq_152, tangent, Sum.elim_inr,
      Equiv.apply_symm_apply, variantsAux]
/-- 改写后证明derivationAux_2恒等式。 -/
theorem derivationEqAeval_5 (c : 𝓛.γ → k) (Q : MvPolynomial (Fin d) ℤ) (m : Fin d) :
    derivationAux_2 c a (pderiv (.inr m) (rename .inr Q : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ)) =
        aeval a (pderiv m Q) := by
  rw [pderiv_rename Sum.inr_injective, derivationEqAeval, aeval_rename]
  rfl
/-- 改写后证明derivationPderiv为零。 -/
theorem derivationPderivEqZero (c : 𝓛.γ → k) {v : Matrix (Fin 𝓛.s) (Fin d) k}
    (hvAux : UnivDerivationCond 𝓛 c a v)
    (i : Fin 𝓛.s) (δ : Variants 𝓛 a ξ) : derivationPderiv c (val4 𝓛 a ξ) (tangent 𝓛 a ξ v i)
        (matrixCard 𝓛 a ξ δ) = 0 := by
  classical
  rcases δ with u | _ | z
  · rw [matrixCard, derivationPderivEqDerivation]
    simp only [aevalEq_367 ξ hvAux.1]
    exact hvAux.2 i u.1 u.2
  · rw [matrixCard, derivationPderivEq, derivationPderivEqZero_3, mvPolyAux_197, rename_X, derivationPderivEq_2]
    simp [tangent, variantsAux]
  · rw [matrixCard, derivationPderivEq, derivationPderivEqDerivation, mvPolyAux_197, rename_X, derivationPderivEq_2]
    simp only [aevalEq_367 ξ hvAux.1, derivationEqAeval_5]
    simp [tangent, variantsAux]
end Arithmetic.RelativeForm.PderivCInrInjectiveTheory
end
noncomputable section
namespace Arithmetic.RelativeForm.PderivCInrInjectiveTheory
open MvPolynomial Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.RelativeForm.PderivXSubstitutionTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
variable {k : Type} [Field k] {d N : ℕ} {𝓛 : IsAlgClosedCharZeroCond_2 (Fin d) 0} {a : Fin d → k}
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)
/-- 逐点定义matrixVariants。 -/
def matrixVariants (c : 𝓛.γ → k) : Matrix (Variants 𝓛 a ξ) (Variants 𝓛 a ξ) k :=
  fun δ δ' => derivationAux_2 c (val4 𝓛 a ξ) (pderiv (.inr (.inr ((cardOnePt2 𝓛 a ξ).symm δ'))) (matrixCard 𝓛 a ξ δ))
omit [Field k] in
/-- 化简后证明和式恒等式。 -/
theorem aevalEq_292 {ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (x : ι → k)
    (Q : MvPolynomial ι ℤ)
    (n : ι) : ∑ l, aeval x (pderiv l Q) * (if l = n then 1 else 0) = aeval x (pderiv n Q) := by
  simp
omit [Field k] in
/-- 化简后证明derivationPderiv恒等式。 -/
theorem derivationEq_72 {γ ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (c : γ → k)
    (x : ι → k) (n : ι)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : derivationPderiv c x (fun l => if l = n then 1 else 0) P =
        derivationAux_2 c x (pderiv (.inr n) P) := by
  simp [derivationPderiv]
/-- 分情形证明求值恒等式。 -/
theorem aevalEq_350 (m : Fin d) (u : UnivCarrier 𝓛) :
    aeval (val4 𝓛 a ξ) (pderiv (.inr ((cardOnePt2 𝓛 a ξ).symm (.inl u))) (coordA 𝓛 a ξ m)) = if m =
        u.1 then 1 else 0 := by
  classical
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    have hNeA : 𝓛.e j ≠ u.1 := fun he => u.2 (he ▸ univMem2 𝓛 j)
    rw [coordEqInl, pderiv_X, if_neg hNeA]
    simp [Pi.single_apply]
  · rw [coordEqMvPoly 𝓛 a ξ ⟨m, h⟩, mvPolyAux_197]
    simp only [map_sub, pderiv_C, sub_zero, pderiv_X, Pi.single_apply, Sum.inr.injEq,
        Equiv.apply_eq_iff_eq,
      Sum.inl.injEq, Subtype.ext_iff]
    split_ifs <;> simp_all
/-- 分情形证明求值为零。 -/
theorem aevalEqZero_45 (m : Fin d) (ε : Unit ⊕ AevalCarrier a ξ) :
    aeval (val4 𝓛 a ξ) (pderiv (.inr ((cardOnePt2 𝓛 a ξ).symm (.inr ε))) (coordA 𝓛 a ξ m)) = 0 := by
  classical
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [coordEqInl, pderiv_X]
    simp [Pi.single_apply]
  · rw [coordEqMvPoly 𝓛 a ξ ⟨m, h⟩, mvPolyAux_197]
    simp [pderiv_X, Pi.single_apply]
/-- 改写后证明derivationAux_2恒等式。 -/
theorem derivationEq_68 (c : 𝓛.γ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) (δ : Variants 𝓛 a ξ) :
    derivationAux_2 c (val4 𝓛 a ξ) (pderiv (.inr (.inr ((cardOnePt2 𝓛 a ξ).symm δ))) (lift 𝓛 a ξ P)) =
      ∑ m, derivationAux_2 c a (pderiv (.inr m) P) *
        aeval (val4 𝓛 a ξ) (pderiv (.inr ((cardOnePt2 𝓛 a ξ).symm δ)) (coordA 𝓛 a ξ m)) := by
  classical
  rw [← derivationEq_72, derivationPderivEqDerivation]
  simp only [aevalEq_292]
/-- 改写后证明matrixVariants恒等式。 -/
theorem matrixVariants_5 (c : 𝓛.γ → k) (u u' : UnivCarrier 𝓛) :
    matrixVariants (a := a) ξ c (.inl u) (.inl u') = derivationAux_2 c a (pderiv (.inr u'.1) (𝓛.R u.1)) := by
  rw [matrixVariants, matrixCard, derivationEq_68]
  simp only [aevalEq_350, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
/-- 改写后证明matrixVariants为零。 -/
theorem matrixVariants_4 (c : 𝓛.γ → k) (u : UnivCarrier 𝓛) (ε : Unit ⊕ AevalCarrier a ξ) :
    matrixVariants (a := a) ξ c (.inl u) (.inr ε) = 0 := by
  rw [matrixVariants, matrixCard, derivationEq_68]
  simp [aevalEqZero_45]
/-- 改写后证明matrixVariants恒等式。 -/
theorem matrixVariants_3 (c : 𝓛.γ → k) (ε ε' : Unit ⊕ AevalCarrier a ξ) :
    matrixVariants (a := a) ξ c (.inr ε) (.inr ε') = if ε = ε' then 1 else 0 := by
  classical
  rcases ε with _ | z
  · simp only [matrixVariants, matrixCard, mvPolyAux_197, rename_X, map_sub, pderiv_X, Pi.single_apply,
        Sum.inr.injEq,
      Equiv.apply_eq_iff_eq, map_one, Derivation.map_one_eq_zero, sub_zero]
    split_ifs <;> simp_all [eq_comm]
  · rw [matrixVariants, matrixCard, map_sub, map_sub, derivationEq_68]
    simp only [aevalEqZero_45, mul_zero, Finset.sum_const_zero, sub_zero, mvPolyAux_197,
        rename_X, pderiv_X,
      Pi.single_apply, Sum.inr.injEq, Equiv.apply_eq_iff_eq]
    split_ifs <;> simp_all [eq_comm]
/-- 逐点验证Matrix.of非零。 -/
theorem matrixNeZero_58 (c : 𝓛.γ → k) (hS : LamAevalCond 𝓛 c a) :
    (Matrix.of fun u u' : UnivCarrier 𝓛 => derivationAux_2 c a (pderiv (.inr u'.1) (𝓛.R u.1))).det ≠ 0 := by
  classical
  intro h0
  obtain ⟨w, hw, hInlEq_3⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply hw
  have key := hS.2 (fun l => if h : l ∈ Finset.univ.map 𝓛.e then 0 else w ⟨l, h⟩)
      (fun l hl => by simp [hl])
    (fun i hi => ?_)
  · funext u
    simpa [u.2] using congrFun key u.1
  · have h1 := congrFun hInlEq_3 ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h1
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ Finset.univ.map 𝓛.e)]
    rw [Finset.sum_eq_zero (fun l _ => by simp [l.2]), zero_add, ← h1]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [PderivXSubstitutionTheory.pderivEqAeval_2, PderivXSubstitutionTheory.aevalEq_15, dif_neg u.2, mul_comm]
/-- 用外延性验证matrixVariants非零。 -/
theorem matrixVariants_2 (c : 𝓛.γ → k) (hS : LamAevalCond 𝓛 c a) :
    (matrixVariants (a := a) ξ c).det ≠ 0 := by
  classical
  have h12 : (matrixVariants (a := a) ξ c).toBlocks₁₂ = 0 := by
    ext u ε
    exact matrixVariants_4 ξ c u ε
  have memComplSingletonIff_2 : (matrixVariants (a := a) ξ c).toBlocks₂₂ = 1 := by
    ext ε ε'
    rw [Matrix.toBlocks₂₂, Matrix.of_apply, matrixVariants_3, Matrix.one_apply]
  have h11Aux : (matrixVariants (a := a) ξ c).toBlocks₁₁ = Matrix.of fun u u' : UnivCarrier 𝓛 =>
      derivationAux_2 c a (pderiv (.inr u'.1) (𝓛.R u.1)) := by
    ext u u'
    exact matrixVariants_5 ξ c u u'
  rw [← Matrix.fromBlocks_toBlocks (matrixVariants (a := a) ξ c), h12, Matrix.det_fromBlocks_zero₁₂,
      memComplSingletonIff_2, Matrix.det_one, mul_one,
    h11Aux]
  exact matrixNeZero_58 c hS
/-- 改写后证明求值恒等式。 -/
theorem aevalEqDerivation_5 (c : 𝓛.γ → k) (i j : Fin (uNeRk 𝓛 a ξ)) :
    aeval (val4 𝓛 a ξ) (pderiv (Sum.inr j : ArRelativeCarrier 𝓛 a ξ)
        (subst c (matrixCard 𝓛 a ξ (cardOnePt2 𝓛 a ξ i)))) =
      derivationAux_2 c (val4 𝓛 a ξ) (pderiv (.inr (.inr j)) (matrixCard 𝓛 a ξ (cardOnePt2 𝓛 a ξ i))) := by
  classical
  rw [PderivXSubstitutionTheory.pderivEqAeval_2, PderivXSubstitutionTheory.aevalEq_15]
/-- 用外延性验证求值非零。 -/
theorem aevalNeZero_13 (c : 𝓛.γ → k) (hS : LamAevalCond 𝓛 c a) :
    aeval (val4 𝓛 a ξ) (Arithmetic.V.SubIffFam.matrixDependent fun j => subst c ((supportMatrix 𝓛 a ξ).ρ j)) ≠ 0 := by
  classical
  rw [Arithmetic.V.SubIffFam.matrixDependent, AlgHom.map_det]
  have hE : (aeval (val4 𝓛 a ξ)).mapMatrix
      (Matrix.of fun i j => pderiv (.inr j) (subst c ((supportMatrix 𝓛 a ξ).ρ i))) =
      (matrixVariants (a := a) ξ c).submatrix (cardOnePt2 𝓛 a ξ) (cardOnePt2 𝓛 a ξ) := by
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
        matrixVariants,
      Equiv.symm_apply_apply]
    exact aevalEqDerivation_5 ξ c i j
  rw [hE, Matrix.det_submatrix_equiv_self]
  exact matrixVariants_2 ξ c hS
end Arithmetic.RelativeForm.PderivCInrInjectiveTheory
end
noncomputable section
namespace Arithmetic.RelativeForm.PderivCInrInjectiveTheory
open MvPolynomial Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm Arithmetic.submoduleMatrix.NumberFieldSide
/-- 改写后证明supportCoeff恒等式。 -/
theorem renameEq_3 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) :
    supportCoeff (rename f P) = supportCoeff P := by
  classical
  unfold supportCoeff
  rw [support_rename_of_injective hf, Finset.sum_image fun m _ m' _ h =>
      Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]
/-- 改写后证明差的上界。 -/
theorem subLeAdd_3 {σ : Type} (P Q : MvPolynomial σ ℤ) : supportCoeff (P - Q) ≤
    supportCoeff P + supportCoeff Q := by
  rw [sub_eq_add_neg]
  exact (supportCoeffBound_3 _ _).trans (by rw [supportCoeffEq])
/-- 改写后证明MatDer。 -/
theorem mvPolyAux_78 {σ : Type} (n : σ) : MatDer 2 1 (X n : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X n).le, ?_⟩
  rw [X, supportCoeffLeNatAbs]
  norm_num
/-- 由整数约束推出MatDer。 -/
theorem mvPolyAux_523 {σ : Type} (n : σ) {t : ℤ} (ht : t.natAbs ≤ 1) :
    MatDer 2 1 (X n - C t : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X n).le (by rw [totalDegree_C]; omega)),
    (subLeAdd_3 _ _).trans ?_⟩
  rw [X, C_apply, supportCoeffLeNatAbs, supportCoeffLeNatAbs]
  norm_num
  omega
/-- 逐步推得求值的上界。 -/
theorem aevalLeSupportCoeff {σ τ : Type} {b : ℕ} (Φ : σ → MvPolynomial τ ℤ) (hΦ : ∀ m, MatDer 2 1 (Φ m))
    {P : MvPolynomial σ ℤ} (hP : BddDegA b P) :
    (aeval Φ P).totalDegree ≤ b ∧ supportCoeff (aeval Φ P) ≤ 2 ^ b * 2 ^ b := by
  have hm : ∀ m ∈ P.support, 1 * (m.sum fun _ e => e) ≤ b := fun m hm => by
    rw [one_mul]
    exact (le_totalDegree hm).trans hP.1
  rw [P.as_sum, map_sum]
  constructor
  · exact (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun m hm' => (aevalLeSum Φ hΦ m _).1.trans (hm m hm'))
  · refine (supportCoeffBound _ _).trans ?_
    calc ∑ m ∈ P.support, supportCoeff (aeval Φ (monomial m (P.coeff m)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * 2 ^ b := Finset.sum_le_sum fun m hm' =>
          (aevalLeSum Φ hΦ m _).2.trans
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (hm m hm')))
      _ = (∑ m ∈ P.support, (P.coeff m).natAbs) * 2 ^ b := by rw [Finset.sum_mul]
      _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul_right _ hP.2
variable {k : Type} [Field k] {d N : ℕ} (𝓛 : IsAlgClosedCharZeroCond_2 (Fin d) 0) (a : Fin d → k)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)
/-- 分情形证明MatDer。 -/
theorem coordAux_12 (l : Fin d) : MatDer 2 1 (coordA 𝓛 a ξ l) := by
  by_cases h : l ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [coordEqInl]
    exact mvPolyAux_78 _
  · rw [coordEqMvPoly 𝓛 a ξ ⟨l, h⟩, mvPolyAux_197]
    exact mvPolyAux_523 _ (shiftLeOne a l)
/-- 改写后证明MatDer。 -/
theorem elimGtInl (m : 𝓛.γ ⊕ Fin d) :
    MatDer 2 1 (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (coordA 𝓛 a ξ l)) m :
      MvPolynomial (𝓛.γ ⊕ ArRelativeCarrier 𝓛 a ξ) ℤ) := by
  rcases m with g | l
  · exact mvPolyAux_78 _
  · have h := coordAux_12 𝓛 a ξ l
    exact ⟨(totalDegree_rename_le _ _).trans
        h.1, by rw [Sum.elim_inr, renameEq_3 Sum.inr_injective]; exact h.2⟩
/-- 由elimGtInl推出lift的上界。 -/
theorem liftLeSupportCoeff {b : ℕ} {P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ} (hP : BddDegA b P) :
    (lift 𝓛 a ξ P).totalDegree ≤ b ∧ supportCoeff (lift 𝓛 a ξ P) ≤ 2 ^ b * 2 ^ b :=
  aevalLeSupportCoeff _ (elimGtInl 𝓛 a ξ) hP
/-- 由trans推出BddDegA。 -/
theorem boundedDegreeRename {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {b : ℕ}
    {P : MvPolynomial σ ℤ}
    (hP : BddDegA b P) : BddDegA b (rename f P) :=
  ⟨(totalDegree_rename_le _ _).trans hP.1, (renameEq_3 hf P).trans_le hP.2⟩
/-- 由整数约束推出BddDegA。 -/
theorem boundedDegreeMatrixCard {g e : ℕ} (hg : 𝓛.CardAbs g) (equivFin5 : e ≤ g) (hξ : ∀ i, BddDegA e (ξ i))
    (δ : Variants 𝓛 a ξ) :
    BddDegA (2 * g + 1) (matrixCard 𝓛 a ξ δ) := by
  have h2 : ∀ n : ℕ, n ≤ g → 2 ^ n * 2 ^ n ≤ 2 ^ (2 * g) := fun n hn => by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (2 * g + 1) = 2 ^ (2 * g) + 2 ^ (2 * g) := by ring
  have h4 : 1 ≤ 2 ^ (2 * g) := Nat.one_le_two_pow
  rcases δ with u | _ | z
  · have h := liftLeSupportCoeff 𝓛 a ξ (hg.2.1 u.1)
    exact ⟨h.1.trans (by omega), h.2.trans ((h2 g le_rfl).trans (by omega))⟩
  · rw [matrixCard, mvPolyAux_197, rename_X]
    refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega)) (by simp)),
      (subLeAdd_3 _ _).trans ?_⟩
    rw [X, supportCoeffLeNatAbs, supportCoeffEqOne]
    omega
  · have h := liftLeSupportCoeff 𝓛 a ξ (boundedDegreeRename Sum.inr_injective (hξ z.1))
    rw [matrixCard, mvPolyAux_197, rename_X]
    refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega))
        (h.1.trans (by omega))),
      (subLeAdd_3 _ _).trans ?_⟩
    rw [X, supportCoeffLeNatAbs]
    have := (h.2.trans (h2 e equivFin5))
    simp only [Int.natAbs_one]
    omega
/-- 由整数约束推出supportMatrix。 -/
theorem supportMatrix_2 {g e : ℕ} (hg : 𝓛.CardAbs g) (equivFin5 : e ≤ g) (hξ : ∀ i, BddDegA e (ξ i)) :
    (supportMatrix 𝓛 a ξ).CardAbs (2 * g + 1) :=
  ⟨hg.1.trans (by omega), fun _ => ⟨by simp [supportMatrix], by simp [supportMatrix]⟩,
    fun j => boundedDegreeMatrixCard 𝓛 a ξ hg equivFin5 hξ (cardOnePt2 𝓛 a ξ j)⟩
/-- 逐步推得所需的P存在。 -/
theorem boundedDegreeEqAeval_2 {e : ℕ} (he : 0 < e) (hξ : ∀ i, BddDegA e (ξ i)) (l : ArRelativeCarrier 𝓛 a ξ) :
    ∃ P : MvPolynomial (Fin d) ℤ, BddDegA e P ∧ val4 𝓛 a ξ l = aeval a P := by
  have h2 : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  rcases l with j | j
  · refine ⟨X (𝓛.e j), ⟨(totalDegree_X _).trans_le he, ?_⟩, by simp [val4]⟩
    have := (mvPolyAux_78 (𝓛.e j)).2
    exact this.trans (by simpa using h2)
  · simp only [val4, Sum.elim_inr]
    rcases cardOnePt2 𝓛 a ξ j with u | _ | z
    · have hs := mvPolyAux_523 u.1 (t := -shift a u.1) (by simpa using shiftLeOne a u.1)
      refine ⟨X u.1 - C (-shift a u.1), ⟨hs.1.trans he, hs.2.trans (by simpa using h2)⟩, ?_⟩
      simp [variantsAux_2]
    · exact ⟨1, ⟨by simp, by rw [← supportCoeff, supportCoeffEqOne]; exact Nat.one_le_two_pow⟩, by
          simp [variantsAux_2]⟩
    · exact ⟨ξ z.1, hξ z.1, rfl⟩
end Arithmetic.RelativeForm.PderivCInrInjectiveTheory
end
end

/- P.M21622 -/
/- 在相对扩张中比较根基、高度和判别式项。 -/
section
namespace Arithmetic.RelativeForm
open MvPolynomial Arithmetic.V Arithmetic.V.SubIffFam PderivCInrInjectiveTheory
/-- 逐点验证NumFieldMatrixCond_6。 -/
theorem totalDegreeCard : NumFieldMatrixCond_6 := by
  intro k _ _ d g e N 𝓛 c a v ξ he equivFin5 hg hS hvAux hξ ha
  have hr : 𝓛.s + uNeRk 𝓛 a ξ ≤ d + N + 1 := by
    have h1 : Fintype.card (UnivCarrier 𝓛) = d - 𝓛.s := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_map, Finset.card_univ,
          Fintype.card_fin,
        Fintype.card_fin]
    have h2 : 𝓛.s ≤ d := by simpa using Finset.card_le_univ (Finset.univ.map 𝓛.e)
    have h3 : Fintype.card (AevalCarrier a ξ) ≤ N := by
      simpa using Fintype.card_le_of_injective _
          (Subtype.val_injective (p := fun i => aeval a (ξ i) ≠ 0))
    simp only [uNeRk, Variants, Fintype.card_sum, Fintype.card_unit]
    omega
  have hT : ∀ j : Fin 𝓛.s, j ∈ Finset.univ.map (supportMatrix 𝓛 a ξ).e := fun j =>
    Finset.mem_map_of_mem (supportMatrix 𝓛 a ξ).e (Finset.mem_univ j)
  refine ⟨uNeRk 𝓛 a ξ, supportMatrix 𝓛 a ξ, c, val4 𝓛 a ξ, tangent 𝓛 a ξ v, tangent 𝓛 a ξ v,
    fun z => .inr ((cardOnePt2 𝓛 a ξ).symm (.inr (.inr z))), Fintype.card_pos_iff.2 ⟨.inr (.inl ())⟩,
        hr, rfl,
    supportMatrix_2 𝓛 a ξ hg equivFin5 hξ, rfl, ?_, rfl, fun z => ⟨by simp [val4, variantsAux_2], fun j => by
      simp [tangent, variantsAux]⟩, boundedDegreeEqAeval_2 𝓛 a ξ he hξ⟩
  exact
    { ne_zero := valuationEqNeZero ξ ha
      zero := fun i => derivationEqZero_3 ξ c hS (cardOnePt2 𝓛 a ξ i)
      hAevalNeZero := aevalNeZero_13 ξ c hS
      etale := ⟨fun i hi => absurd (hT i) hi, fun w hw _ => funext fun l => hw l (hT l)⟩
      dual := fun i j => rfl
      tangent := fun i m => derivationPderivEqZero ξ c hvAux i (cardOnePt2 𝓛 a ξ m)
      existsSubmodSpan := fun i j => rfl
      cAux := fun i => ⟨fun m => derivationPderivEqZero ξ c hvAux i (cardOnePt2 𝓛 a ξ m),
        fun j hj => absurd (hT j) hj⟩ }
end Arithmetic.RelativeForm
end

/- P.M64825 -/
/- 在相对扩张中比较根基、高度和判别式项。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm.BinGauss
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.One
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open Fintype (card)
open ArithVariantsCond (derivationEqAeval aevalEq_44 quotOfSize boundedDegreeMvPoly_3
  boundedDegreeMvPoly_5 boundedDegreeRename)
open Arithmetic.Variants.PrAxioms.MatFld
variable {F : Type} [Field F]
namespace MatrixCondCond_3
/-- 化简后证明BddDegA。 -/
theorem boundedDegreeMvPoly_2 (hB : MvPolyBddDegreeCond) {τ : Type} (g : ℕ) : BddDegA g (1 : MvPolynomial τ ℤ) := by
  simpa using (hB τ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
/-- 由hB推出BddDegA。 -/
theorem boundedDegreeMvPoly (hB : MvPolyBddDegreeCond) {τ : Type} (i : τ) : BddDegA 1 (X i : MvPolynomial τ ℤ) :=
  (hB τ Empty 1 1 0 0).2.2.1 i
/-- 由hB推出BddDegA。 -/
theorem boundedDegreeCard (hB : MvPolyBddDegreeCond) {τ ι : Type} [Fintype ι] [DecidableEq ι] {g : ℕ}
    (M : Matrix ι ι (MvPolynomial τ ℤ)) (h : ∀ i j, BddDegA g (M i j)) :
        BddDegA (card ι * (g + card ι)) M.det :=
  (hB τ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h
/-- 由整数约束推出和式的上界。 -/
theorem addBound_195 (N g W D l' : ℕ) :
    arithmeticVariants_2 N g + g + 1 ≤ arithmeticVariants_4 N g W D l' ∧ ∀ n ≤ N, n * (2 * g + n) ≤
        arithmeticVariants_4 N g W D l' := by
  have h1 : arithmeticVariants_2 N g + g + 1 ≤ arithmeticVariants_4 N g W D l' := by
    unfold arithmeticVariants_4
    have := Nat.le_mul_of_pos_left (arithmeticVariants_2 N g + g + 2)
      (by positivity : 0 < 100 * (arithmeticAbelianHeights_6 N W D l' + arithmeticVariants_2 N g + 3) * (N + 1) ^ 2)
    omega
  refine ⟨h1, fun n hn => ?_⟩
  have h2 : n * (2 * g + n) ≤ arithmeticVariants_2 N g := by
    unfold arithmeticVariants_2
    exact Nat.mul_le_mul (by omega) (by omega)
  omega
/-- 化简后证明QuotOfSize。 -/
theorem quotOfSizeAeval (hB : MvPolyBddDegreeCond) {τ : Type} {g : ℕ} (w : τ → F) {P : MvPolynomial τ ℤ}
    (hP : BddDegA g P) : QuotOfSize g w (aeval w P) :=
  ⟨P, 1, hP, boundedDegreeMvPoly_2 hB g, by simp, by simp⟩
/-- 改写后证明QuotOfSize。 -/
theorem quotOfSizeCard (hB : MvPolyBddDegreeCond) {τ τ' : Type} {g : ℕ} (w : τ' → F) (f : τ → τ') {y : F}
    (hy : QuotOfSize g (w ∘ f) y) : QuotOfSize g w y := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  exact ⟨rename f a, rename f b, boundedDegreeRename hB ha f,
      boundedDegreeRename hB hb f, by rwa [aeval_rename],
    by rw [aeval_rename, aeval_rename, hab]⟩
/-- 清分母后证明QuotOfSize。 -/
theorem quotOfSize_2 (hB : MvPolyBddDegreeCond) {τ : Type} {g : ℕ} {w : τ → F} {y : F}
    (hy : QuotOfSize g w y) (i : τ)
    (hi : w i ≠ 0) : QuotOfSize (g + 1) w (y / w i) := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  refine ⟨a, b * X i, (hB τ τ g (g + 1) a a).1 (by omega) ha,
    (hB τ τ g 1 b (X i)).2.2.2.2.2.2.1 hb ((hB τ τ 1 1 b b).2.2.1 i), ?_, ?_⟩
  · simp [h0, hi]
  · rw [map_mul, aeval_X, ← hab]
    field_simp
variable {σ γ' : Type} [Fintype σ] [DecidableEq σ] {s r r' g : ℕ} (𝓛 : IsAlgClosedCharZeroCond_2 σ r) {c₀ : 𝓛.γ → F}
  (ε : Fin s ≃ σ) (c' : γ' → F)
  (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F)
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F)
/-- 逐点验证QuotOfSize。 -/
theorem quotOfSizeCard_3 (hB : MvPolyBddDegreeCond) (hT : MatrixRelativeInequalityAtCond) (hS : 𝓛.CardAbs g)
    (isInt181 : RelativeTangentData 𝓛 c₀ x V A)
    (hν : ∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l)) (k : ArHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') :
    QuotOfSize (arithmeticVariants_2 (card σ + r) g + g + 1) (Sum.elim (Sum.elim c₀ c') x)
      (evalEqUniv (arithmeticRelativeForm ε x V A ν) k) := by
  have hc : Sum.elim c₀ x = Sum.elim (Sum.elim c₀ c') x ∘ Sum.map Sum.inl id := by
    funext k; rcases k with k | l <;> rfl
  have hc' : Sum.elim c' x = Sum.elim (Sum.elim c₀ c') x ∘ Sum.map Sum.inr id := by
    funext k; rcases k with k | l <;> rfl
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩
  · refine quotOfSize hB (g := 1) (by omega) ?_
    exact ⟨X (Sum.inr l), 1, (hB _ Empty 1 1 0 0).2.2.1 _,
        boundedDegreeMvPoly_2 hB 1, by simp, by simp [evalEqUniv, arithmeticRelativeForm]⟩
  · have h := (hT σ r g 𝓛 x V A hS isInt181 l).1 (ε a)
    rw [hc] at h
    exact quotOfSize hB (by omega) (quotOfSize_2 hB (quotOfSizeCard hB _ _ h) (Sum.inr l)
        (isInt181.ne_zero l))
  · have h := (hT σ r g 𝓛 x V A hS isInt181 l).2 a
    rw [hc] at h
    exact quotOfSize hB (by omega) (quotOfSize_2 hB (quotOfSizeCard hB _ _ h) (Sum.inr l)
        (isInt181.ne_zero l))
  · have h := hν a l
    rw [hc'] at h
    exact quotOfSize hB (by omega) (quotOfSize_2 hB (quotOfSizeCard hB _ _ h) (Sum.inr l)
        (isInt181.ne_zero l))
omit [DecidableEq σ] in
/-- 由多项式不等式推出card的上界。 -/
theorem cardBound_33 (hs : s = card σ) (hs' : 𝓛.s ≤ card σ) (hr' : r' ≤ card σ) :
    card (ArHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') ≤ 3 * (card σ + r + 1) ^ 2 := by
  simp only [ArHyperbolicCarrier, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h1 := Nat.mul_le_mul_left (card σ + r) hs'
  have h2 := Nat.mul_le_mul_left (card σ + r) hr'
  subst hs
  nlinarith
omit [DecidableEq σ] in
/-- 由多项式不等式推出card的上界。 -/
theorem cardBound_49 (hr' : r' ≤ card σ) :
    card (LeadCarrier (σ ⊕ Fin r) r' r) ≤ (card σ + r) * (card σ + r) + 4 * (card σ + r) + 2 := by
  simp only [LeadCarrier, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  have := Nat.mul_le_mul_left (card σ + r + 1) (show r' + r ≤ card σ + r by omega)
  nlinarith
/-- 由多项式不等式推出QuotOfSize。 -/
theorem quotOfSizeCard_5 (hB : MvPolyBddDegreeCond) (hT : MatrixRelativeInequalityAtCond) (hQ : MvPolyQuotOfSizeCond)
    (hS : 𝓛.CardAbs g)
    (isInt181 : RelativeTangentData 𝓛 c₀ x V A) (hν : ∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l)) (hr' : r' ≤ card σ)
    (W D l' b : ℕ)
    {y : F} (P Q : MvPolynomial (ArHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') ℤ) (hP : BddDegA b P)
    (hQb : BddDegA b Q)
    (hb : b ≤ arithmeticAbelianHeights_6 (card σ + r) W D l' + arithmeticVariants_2 (card σ + r) g)
    (hyP : y = aeval (evalEqUniv (arithmeticRelativeForm ε x V A ν)) P / aeval (evalEqUniv (arithmeticRelativeForm ε x V A ν)) Q)
    (hy : y ≠ 0) :
    QuotOfSize (arithmeticVariants_4 (card σ + r) g W D l') (Sum.elim (Sum.elim c₀ c') x) y := by
  subst hyP
  have h := hQ hB b (arithmeticVariants_2 (card σ + r) g + g + 1) _ (ArHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') F
    (Sum.elim (Sum.elim c₀ c') x) (evalEqUniv (arithmeticRelativeForm ε x V A ν)) (rename Sum.inr P) (rename Sum.inr Q)
    (quotOfSizeCard_3 𝓛 ε c' x V A ν hB hT hS isInt181 hν) (boundedDegreeRename hB hP _)
        (boundedDegreeRename hB hQb _)
    (by rw [aeval_rename, Sum.elim_comp_inr]; intro h0; exact hy (by rw [h0, div_zero]))
  rw [aeval_rename, aeval_rename, Sum.elim_comp_inr] at h
  refine quotOfSize hB ?_ h
  have hcard := cardBound_33 𝓛 (by simpa using Fintype.card_congr ε)
    (by simpa using Fintype.card_le_of_embedding 𝓛.e) hr'
  generalize card (ArHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') = m at hcard
  unfold arithmeticVariants_4
  generalize card σ + r = N at *
  generalize arithmeticAbelianHeights_6 N W D l' = C at *
  generalize arithmeticVariants_2 N g = t at *
  have hM : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h2 : m * (t + g + 1) + 1 ≤ 4 * (N + 1) ^ 2 * (t + g + 2) := by
    have := Nat.mul_le_mul_right (t + g + 1) hcard
    nlinarith
  have h3 : 2 * (b + 1) ≤ 2 * (C + t + 3) := by omega
  calc 2 * (b + 1) * (m * (t + g + 1) + 1) ≤ 2 * (C + t + 3) * (4 * (N + 1) ^ 2 * (t + g + 2)) :=
        Nat.mul_le_mul h3 h2
    _ = 8 * ((C + t + 3) * (N + 1) ^ 2 * (t + g + 2)) := by ring
    _ ≤ 100 * ((C + t + 3) * (N + 1) ^ 2 * (t + g + 2)) := Nat.mul_le_mul_right _ (by omega)
    _ = 100 * (C + t + 3) * (N + 1) ^ 2 * (t + g + 2) := by ring
/-- 改写后证明QuotOfSize。 -/
theorem quotOfSizeCard_4 (hB : MvPolyBddDegreeCond) (hT : MatrixRelativeInequalityAtCond) (hQ : MvPolyQuotOfSizeCond)
    (hN : EtaleCoordinatesEvalEq)
    (hC : EtaleCoordinatesCardCond_2) (hS : 𝓛.CardAbs g) (isInt181 : RelativeTangentData 𝓛 c₀ x V A)
    (hν : ∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l))
    (hr' : r' ≤ card σ) (D W l' : ℕ) (κ : EtaleCoord σ s 𝓛.s r)
    (hκ : κ.Regular (arithmeticRelativeForm ε x V A ν) W) {y : F}
    (hy0 : y ≠ 0) (hy : y = κ.algMap (arithmeticRelativeForm ε x V A ν) ∨
        (∃ i, y = κ.mvPolyAux_31 (arithmeticRelativeForm ε x V A ν) i) ∨
      y = (κ.mvP4 (arithmeticRelativeForm ε x V A ν) D W l').1 / (κ.mvP4 (arithmeticRelativeForm ε x V A ν) D W l').2.1 ∨
      ∃ i, y = (κ.evalE2 (arithmeticRelativeForm ε x V A ν) i).1 / (κ.evalE2 (arithmeticRelativeForm ε x V A ν) i).2.1) :
    QuotOfSize (arithmeticVariants_4 (card σ + r) g W D l') (Sum.elim (Sum.elim c₀ c') x) y := by
  set z := arithmeticRelativeForm ε x V A ν
  set gen := mvPolyAux_83 (σ ⊕ Fin r) s 𝓛.s r'
  have hgen : gen.map (aeval (evalEqUniv z) : MvPolynomial _ ℤ →ₐ[ℤ] F).toRingHom = z := by
    simp only [gen, PrimeSubfieldCond.map, mvPolyAux_83, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
    rfl
  obtain ⟨h1, h2, h3, h4⟩ := hN σ s 𝓛.s r r' D W l' κ _ F (aeval (evalEqUniv z)).toRingHom gen
  rw [hgen] at h1 h2 h3 h4
  obtain ⟨b1A, b2A, b3A, b4A, ptLePow⟩ :=
    hC hB σ s 𝓛.s r r' D W l' κ (by simpa using Fintype.card_le_of_embedding 𝓛.e) hκ.1
  have key := fun {y : F} P Q hP hQb => quotOfSizeCard_5 𝓛 ε c' x V A ν hB hT hQ hS isInt181 hν hr' W D
      l' _ (y := y)
    P Q hP hQb (Nat.le_add_right _ _)
  rcases hy with rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩
  · exact key _ 1 b2A (boundedDegreeMvPoly_2 hB _) (by rw [map_one, div_one]; exact h2) hy0
  · exact key _ 1 (b1A i) (boundedDegreeMvPoly_2 hB _) (by rw [map_one, div_one]; exact h1 i) hy0
  · exact key _ _ b4A ptLePow (by rw [h4]; rfl) hy0
  · exact key _ _ (b3A i).1 (b3A i).2 (by rw [h3 i]; rfl) hy0
end MatrixCondCond_3
open MatrixCondCond_3 in
/-- 逐点验证MatrixCondCond_3。 -/
theorem spanHr : MatrixCondCond_3 := by
  intro hT hQ hN hC hL hB σ γ' _ _ _ s r r' g D W l' 𝓛 F _ c₀
    ε c' x V A ν span hS isInt181 hr' hν P
  have hs : s = card σ := by simpa using Fintype.card_congr ε
  have hs' : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  obtain ⟨hAddBoundCard, hAddBoundCard_2⟩ := addBound_195 (card σ + r) g W D l'
  set z := arithmeticRelativeForm ε x V A ν with hz
  set w := Sum.elim (Sum.elim c₀ c') x with hw
  have hc : Sum.elim c₀ x = w ∘ Sum.map Sum.inl id := by
    funext k; rcases k with k | l <;> rfl
  have hcR : Sum.elim c₀ (x ∘ Sum.inl) = w ∘ Sum.map Sum.inl Sum.inl := by
    funext k; rcases k with k | l <;> rfl
  have poly : ∀ {n : ℕ} {y : F} (sm12 : MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ), BddDegA n sm12 →
      n ≤ arithmeticVariants_4 (card σ + r) g W D l' → y = aeval w sm12 →
          QuotOfSize (arithmeticVariants_4 (card σ + r) g W D l') w y := by
    rintro n y sm12 hP hn rfl
    exact quotOfSize hB hn (quotOfSizeAeval hB w hP)
  classical
  obtain ⟨hfin, hcountA⟩ := hL σ s 𝓛.s r W
  let T : EtaleCoord σ s 𝓛.s r → Finset F := fun κ => insert (κ.algMap z)
    (insert ((κ.mvP4 z D W l').1 / (κ.mvP4 z D W l').2.1)
      (Finset.univ.image (κ.mvPolyAux_31 z) ∪ Finset.univ.image fun i =>
          (κ.evalE2 z i).1 / (κ.evalE2 z i).2.1))
  let U : Finset F := (Finset.univ.image (evalEqUniv z) ∪ {aeval x (matrixDependent fun i => subst c₀ (𝓛.ρ i)),
      (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
        else derivationAux_2 c₀ (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det,
      (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (span j)).det}) ∪
          hfin.toFinset.biUnion T
  have hsub : P ⊆ ↑U := by
    rintro y ⟨-, ⟨k, rfl⟩ | rfl | rfl | rfl | ⟨κ, hκ, hy⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨κ, hfin.mem_toFinset.2 hκ.1, ?_⟩)
      rcases hy with rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem
              (fun i => (κ.evalE2 z i).1 / (κ.evalE2 z i).2.1)
            (Finset.mem_univ i))))
  have isPreconnected12 : ∀ κ, (T κ).card ≤ card σ + r + 3 + card (LeadCarrier (σ ⊕ Fin r) r' r) := by
    intro κ
    refine (Finset.card_insert_le _ _).trans ((Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_union_le _ _).trans
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le))))).trans ?_)
    simp only [Finset.card_univ, Fintype.card_fin, hs]
    omega
  have hFc : U.card ≤ card (ArHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') + 3 +
      hfin.toFinset.card * (card σ + r + 3 + card (LeadCarrier (σ ⊕ Fin r) r' r)) :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_le_three))
      (Finset.card_biUnion_le_card_mul _ _ _ fun κ _ => isPreconnected12 κ))
  refine ⟨U.finite_toSet.subset hsub, ?_, ?_⟩
  · refine (Set.ncard_le_ncard hsub U.finite_toSet).trans ?_
    rw [Set.ncard_coe_finset]
    refine hFc.trans ?_
    have hK : hfin.toFinset.card ≤ arithmeticVariants_3 (card σ + r) 𝓛.s W := by
      rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hcountA
    have h1 := cardBound_33 𝓛 hs hs' hr'
    have h2 := cardBound_49 (r := r) hr'
    have h3 : card σ + r + 3 + card (LeadCarrier (σ ⊕ Fin r) r' r) ≤ 8 * (card σ + r + 1) ^ 2 := by
      nlinarith
    have h4 := Nat.mul_le_mul hK h3
    unfold arithmeticVariants_5
    generalize (card σ + r + 1) ^ 2 = M at *
    generalize arithmeticVariants_3 (card σ + r) 𝓛.s W = K at *
    have h5 : 8 * M * (K + 1) = K * (8 * M) + 8 * M := by ring
    have h6Aux : 1 ≤ M := by
      rcases Nat.eq_zero_or_pos M with h | h
      · simp [h] at h3
      · exact h
    omega
  · rintro y ⟨hy0, ⟨k, rfl⟩ | rfl | rfl | rfl | ⟨κ, hκ, hy⟩⟩
    · exact quotOfSize hB hAddBoundCard (quotOfSizeCard_3 𝓛 ε c' x V A ν hB hT hS isInt181 hν k)
    · refine poly (Matrix.of fun i j : Fin r =>
        rename (Sum.map Sum.inl id) (pderiv (Sum.inr (Sum.inr j)) (𝓛.ρ i))).det
        (boundedDegreeCard hB _ fun i j => boundedDegreeRename hB (boundedDegreeMvPoly_5 hB (hS.2.2 i) _) _)
        (by simpa using hAddBoundCard_2 r (by omega)) ?_
      rw [matrixDependent, AlgHom.map_det, AlgHom.map_det]
      congr 1
      ext i j
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_rename,
          aevalEq_44, ← hc]
    · refine poly (Matrix.of fun i j : σ => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
        else rename (Sum.map Sum.inl Sum.inl) (pderiv (Sum.inr j) (𝓛.R i)) :
          Matrix σ σ (MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)).det
        (boundedDegreeCard hB _ fun i j => ?_) (hAddBoundCard_2 _ (by omega)) ?_
      · dsimp only [Matrix.of_apply]
        split_ifs
        · exact boundedDegreeMvPoly_2 hB _
        · exact boundedDegreeMvPoly_3 hB _
        · exact boundedDegreeRename hB (boundedDegreeMvPoly_5 hB (hS.2.1 i) _) _
      · rw [AlgHom.map_det]
        congr 1
        ext i j
        simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
        split_ifs <;> simp [aeval_rename, derivationEqAeval, ← hcR]
    · refine quotOfSizeCard_5 𝓛 ε c' x V A ν hB hT hQ hS isInt181 hν hr' W D l' _
        (Matrix.of fun i j : σ => Sum.elim (fun a => X (Sum.inr (Sum.inr (Sum.inl (Sum.inl i, a)))))
          (fun b => X (Sum.inr (Sum.inr (Sum.inr (Sum.inl i, b))))) (span j) :
            Matrix σ σ (MvPolynomial (ArHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') ℤ)).det 1
        (boundedDegreeCard hB (g := 1) _ fun i j => ?_) (boundedDegreeMvPoly_2 hB _) ?_ ?_ hy0
      · dsimp only [Matrix.of_apply]
        cases span j <;> exact boundedDegreeMvPoly hB _
      · have := Nat.mul_le_mul (show card σ ≤ card σ + r + 1 by omega)
          (show 1 + card σ ≤ 2 * g + (card σ + r) + 2 by omega)
        unfold arithmeticVariants_2
        omega
      · rw [map_one, div_one, AlgHom.map_det]
        congr 1
        ext i j
        simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
        cases span j <;> simp [evalEqUniv]
    · exact quotOfSizeCard_4 𝓛 ε c' x V A ν hB hT hQ hN hC hS isInt181 hν hr' D W l' κ hκ hy0 hy
end Arithmetic.RelativeForm.BinGauss
end
end

/- P.M17868 -/
/- 在相对扩张中比较根基、高度和判别式项。 -/
section
namespace Arithmetic.RelativeForm
open Polynomial Arithmetic.One Arithmetic.Variants.PrAxioms.SymbolBound
/-- 用归纳法证明该结论。 -/
private theorem hcongStep (hU : PowerSeriesMonicCond) (hT : PowerSeriesEvalCond) (hN : AbsValEvalCond)
    (hP : ArithVariantsCond_5)
    (hC : AbsValPrimeCond) (h₂ : AbsValPrimeCond_3) (h₃ : CharZeroAbsValCond_5) (hS : ArithRelativeFormCond_14) :
        ArithRelativeFormCond_13 := by
  intro subfieldInvFun hSp hB L _ _ _ w d n q N ρ g x hn hg hdegAux hx hx0 hsym hq hDLtQ hna hwq hN1 hρ hcong
  have step := hS hC hB hU hT hN (hP hSp subfieldInvFun hU) h₂ h₃
  have base : PowerSeriesMonicCond_2 w q N ρ 0 := by
    intro g hg hd _ _ x hx _
    rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
    exact absurd hx one_ne_zero
  have all : ∀ m ≤ d, PowerSeriesMonicCond_2 w q N ρ m := by
    intro m
    induction m with
    | zero => intro _; exact base
    | succ m ih => intro hm; exact step L w q m N ρ hq (by omega) hna hwq hN1 hρ (ih (by omega))
  exact all n hn g hg hdegAux (fun s hs => hsym s hs) (fun s hs h => hcong s hs h) x hx hx0
/-- 由hcongStep推出该结论。 -/
theorem hcongStepHunitOrder : ArithRelativeFormCond_13 :=
  hcongStep hunitOrder powerSeriesCoeff_2 subNeZeroPos hasseDerivEval applyIntCastLeOneMapNeg inlInrLtTrans
      rangeHGdef_2 inlInrOnePos
end Arithmetic.RelativeForm
noncomputable section
namespace Arithmetic.RelativeForm
open Polynomial Arithmetic.One
open Arithmetic.One.ArithRelativeFormCond_4 (monicEqD polynomialMapSumGt_2 rootsEqMultiset univEqMultiset
  existsCardCardSubtype powerSeriesDualNumber trivSqZeroExtEq evalEqDerivative_4 trivSqZeroExtEqDualNumber)
namespace ArithRelativeFormCond_4
/-- 改写后证明arithmeticOne_3恒等式。 -/
theorem lmulCharpolyEqLmul_2 {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
    {d : ℕ} (x₀ : F) (hd : Module.finrank k F = d) :
    arithmeticOne_3 (lmulCharpoly k d x₀) = (Algebra.lmul k F x₀).charpoly := by
  have hm := LinearMap.charpoly_monic (Algebra.lmul k F x₀)
  have hn : (Algebra.lmul k F x₀).charpoly.natDegree = d := by
    rw [LinearMap.charpoly_natDegree, hd]
  conv_rhs => rw [hm.as_sum, hn]
  rw [arithmeticOne_3, ← Fin.sum_univ_eq_sum_range
      (fun i => C ((Algebra.lmul k F x₀).charpoly.coeff i) * X ^ i) d]
  rfl
/-- 用外延性验证乘积恒等式。 -/
theorem matrixEq_170 {k F L : Type} [Field k] [Field F] [Algebra k F] [Field L]
    [Algebra k L]
    {d : ℕ} (σ : Fin d → (F →ₐ[k] L)) (e : Module.Basis (Fin d) k F) (x : F) :
    (Matrix.of fun i j => σ i (e j)) * (Algebra.leftMulMatrix e x).map (algebraMap k L) =
      Matrix.diagonal (fun i => σ i x) * Matrix.of fun i j => σ i (e j) := by
  ext i j
  have h : σ i (x * e j) = ∑ l, σ i (e l) * algebraMap k L (e.repr (x * e j) l) := by
    conv_lhs => rw [← e.sum_repr (x * e j)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, mul_comm]
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.of_apply, ← map_mul, h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  rfl
/-- 用外延性验证Matrix.of非零。 -/
theorem matrixNeZero_9 {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
    [Field L] [Algebra k L] [IsAlgClosed L] {d : ℕ} (σ : Fin d ≃ (F →ₐ[k] L))
    (e : Module.Basis (Fin d) k F) :
    (Matrix.of fun i j => σ i (e j)).det ≠ 0 := by
  have hT : (Matrix.of fun i j => σ i (e j)) =
      (Algebra.embeddingsMatrixReindex k L e σ).transpose := by
    ext i j
    rfl
  rw [hT, Matrix.det_transpose]
  intro h0
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two k L e σ
  rw [h0, zero_pow two_ne_zero, ← map_zero (algebraMap k L)] at h
  exact Algebra.discr_not_zero_of_basis k e ((algebraMap k L).injective h)
/-- 改写后证明Algebra.lmul恒等式。 -/
theorem lmulEqProd {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
    [Field L] [Algebra k L] [IsAlgClosed L] {d : ℕ} (σ : Fin d ≃ (F →ₐ[k] L)) (x : F)
    (hd : Module.finrank k F = d) :
    (Algebra.lmul k F x).charpoly.map (algebraMap k L) = ∏ i, (X - C (σ i x)) := by
  let e : Module.Basis (Fin d) k F := Module.finBasisOfFinrankEq k F hd
  have hQ : IsUnit (Matrix.of fun i j => σ i (e j)).det := (matrixNeZero_9 σ e).isUnit
  have hM : (Algebra.leftMulMatrix e x).map (algebraMap k L) =
      (Matrix.of fun i j => σ i (e j))⁻¹ *
        (Matrix.diagonal (fun i => σ i x) * Matrix.of fun i j => σ i (e j)) := by
    rw [← matrixEq_170 (fun i => σ i) e x, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hQ, Matrix.one_mul]
  rw [← LinearMap.charpoly_toMatrix (Algebra.lmul k F x) e, ← Algebra.leftMulMatrix_apply,
    ← Matrix.charpoly_map, hM, Matrix.charpoly_mul_comm, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hQ,
    Matrix.mul_one, Matrix.charpoly_diagonal]
end ArithRelativeFormCond_4
set_option maxHeartbeats 350000 in
open ArithRelativeFormCond_4 in
/-- 先将左乘特征多项式分解为共轭根的乘积，再通过常数项比较形式幂级数的根。 -/
theorem lmulCharpolyPowerSeries : ArithRelativeFormCond_4 := by
  intro ext4 hRootAux_3 k F L _ _ _ _ _ _ _ _ _ d x₀ σ u γ hd subgroupSubgroupEquiv_5
  classical
  set t := lmulCharpoly k d x₀ with ht
  set U : k[X] := ∑ l, C (u l) * X ^ (l : ℕ) with hU
  set G : (PowerSeries L)[X] := arithmeticOne_3 (fun l => PowerSeries.map (algebraMap k L) (γ l)) with hG
  have hGLeSize : (arithmeticOne_3 t).map (algebraMap k L) = ∏ i, (X - C (σ i x₀)) := by
    rw [ht, lmulCharpolyEqLmul_2 x₀ hd]
    exact Arithmetic.RelativeForm.ArithRelativeFormCond_4.lmulEqProd (k := k) (F := F) (L := L) σ x₀ hd
  have hsym : ∀ s ∈ rangeCoeff_2 d G, PowerSeries.coeff 0 s = 0 → s = 0 := by
    intro s hs h0
    let φ : PowerSeries k →ₐ[ℚ] PowerSeries L := (PowerSeries.map (algebraMap k L)).toRatAlgHom
    have hmem : s ∈ rangeCoeffSymbols (φ ∘ γ) := List.mem_append_left _ hs
    rw [ext4.1 _ _ φ d γ] at hmem
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hmem
    have rEqZero : PowerSeries.coeff 0 f = 0 := by
      apply (algebraMap k L).injective
      simpa [φ] using h0
    rw [subgroupSubgroupEquiv_5.2 f hf rEqZero, map_zero]
  obtain ⟨a, hPolyEqZero_2, -, hValIff⟩ := hRootAux_3 L d G (monicEqD _).1 (monicEqD _).2 hsym
  have hconst : ∏ j, (X - C (PowerSeries.coeff 0 (a j))) = ∏ i, (X - C (σ i x₀)) := by
    have h := congrArg (Polynomial.map (PowerSeries.constantCoeff (R := L))) hPolyEqZero_2
    have h1 : ∀ l, PowerSeries.constantCoeff (PowerSeries.map (algebraMap k L) (γ l)) =
        algebraMap k L (t l) :=
      fun l => by rw [← (subgroupSubgroupEquiv_5.1 l).1, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
                    PowerSeries.coeff_map]
    rw [hG, polynomialMapSumGt_2] at h
    simp only [h1] at h
    rw [← hGLeSize, polynomialMapSumGt_2, h]
    simp [Polynomial.map_prod]
  have hroots : Multiset.map (fun j => PowerSeries.coeff 0 (a j)) Finset.univ.val =
      Multiset.map (fun i => σ i x₀) Finset.univ.val := by
    rw [← rootsEqMultiset, hconst, rootsEqMultiset]
  obtain ⟨e, he⟩ := existsCardCardSubtype _ _ hroots.symm
  refine ⟨fun i => a (e i), ?_, fun i => ⟨he i, ?_⟩⟩
  · rw [hPolyEqZero_2]
    exact (Equiv.prod_comp e fun j => X - C (a j)).symm
  set y := σ i x₀ with hy
  set m := rootMultiplicity x₀ ((arithmeticOne_3 t).map (algebraMap k F)) with hm
  have hLogLeL : m = Multiset.count y (Multiset.map (fun i => σ i x₀) Finset.univ.val) := by
    rw [← rootsEqMultiset, ← hGLeSize, count_roots, hm,
      eq_rootMultiplicity_map (σ i : F →+* L).injective x₀, Polynomial.map_map]
    congr 2
    exact (σ i).comp_algebraMap
  have hm1 : 1 ≤ m := by
    rw [hLogLeL]
    exact Multiset.one_le_count_iff_mem.2 (Multiset.mem_map_of_mem _ (Finset.mem_univ i))
  have hdvd : (X - C (a (e i))) ^ m ∣ G := by
    rw [hPolyEqZero_2, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun j => PowerSeries.coeff 0 (a j) = y)]
    refine Dvd.dvd.mul_right (dvd_of_eq ?_) _
    have h : ∀ j ∈ Finset.univ.filter (fun j => PowerSeries.coeff 0 (a j) = y),
        X - C (a j) = X - C (a (e i)) := fun j hj => by
      rw [hValIff j (e i) ((Finset.mem_filter.1 hj).2.trans (he i).symm)]
    rw [Finset.prod_congr rfl h, Finset.prod_const,
        univEqMultiset (fun j => PowerSeries.coeff 0 (a j)) y,
      hroots, ← hLogLeL]
  have oneLeExpExp : eval (a (e i)) (hasseDeriv (m - 1) G) = 0 := by
    have hG0Aux : G ≠ 0 := (monicEqD _).1.ne_zero
    have hlt : m - 1 < rootMultiplicity (a (e i)) G := by
      have := (le_rootMultiplicity_iff hG0Aux).2 hdvd
      omega
    have h1 := isRoot_iterate_derivative_of_lt_rootMultiplicity hlt
    rw [← factorial_smul_hasseDeriv, IsRoot.def, LinearMap.smul_apply, eval_smul,
        nsmul_eq_mul] at h1
    have hNeA : ((m - 1).factorial : PowerSeries L) ≠ 0 := fun h => by
      have h2 := congrArg (PowerSeries.coeff 0) h
      simp [Nat.factorial_ne_zero] at h2
    exact (mul_eq_zero.1 h1).resolve_left hNeA
  have hGEqMvPoly : G.map (powerSeriesDualNumber L) =
      ((arithmeticOne_3 t).map (algebraMap k L)).map (TrivSqZeroExt.inlHom L L) +
        C DualNumber.eps * (U.map (algebraMap k L)).map (TrivSqZeroExt.inlHom L L) := by
    have h1 : ∀ l, powerSeriesDualNumber L (PowerSeries.map (algebraMap k L) (γ l)) =
        TrivSqZeroExt.inl (algebraMap k L (t l)) + DualNumber.eps * TrivSqZeroExt.inl
            (algebraMap k L (u l)) :=
      fun l => by rw [trivSqZeroExtEq, PowerSeries.coeff_map, PowerSeries.coeff_map, (subgroupSubgroupEquiv_5.1 l).1,
                    (subgroupSubgroupEquiv_5.1 l).2,
        trivSqZeroExtEqDualNumber]
    rw [hG, polynomialMapSumGt_2, polynomialMapSumGt_2, polynomialMapSumGt_2, hU]
    simp only [h1, arithmeticOne_3, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_X,
        map_C, C_add, C_mul,
      Finset.mul_sum]
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [TrivSqZeroExt.inlHom_apply]
    ring
  have hfo := congrArg (fun z => (powerSeriesDualNumber L z).snd) oneLeExpExp
  simp only [map_zero, TrivSqZeroExt.snd_zero] at hfo
  rw [← eval_map_apply, ← hasseDeriv_map, hGEqMvPoly, trivSqZeroExtEq, he i, map_add, ← smul_eq_C_mul,
      map_smul,
    smul_eq_C_mul, hasseDeriv_map (TrivSqZeroExt.inlHom L L),
        hasseDeriv_map (TrivSqZeroExt.inlHom L L), evalEqDerivative_4,
    hasseDeriv_map, hasseDeriv_map, derivative_map,
    eval_map_algebraMap, eval_map_algebraMap] at hfo
  have hσ : ∀ P : k[X], aeval (σ i x₀) P = σ i (aeval x₀ P) :=
      fun P => aeval_algHom_apply (σ i) x₀ P
  rw [hσ, hσ] at hfo
  have hF0 : (arithmeticOne_3 t).map (algebraMap k F) ≠ 0 := ((monicEqD t).1.map _).ne_zero
  have hD : aeval x₀ (derivative (hasseDeriv (m - 1) (arithmeticOne_3 t))) ≠ 0 := by
    intro h0
    rw [← eval_map_algebraMap, ← derivative_map, ← hasseDeriv_map] at h0
    have hcomp := LinearMap.congr_fun (hasseDeriv_comp (R := F) 1 (m - 1))
        ((arithmeticOne_3 t).map (algebraMap k F))
    rw [LinearMap.comp_apply, hasseDeriv_one', show 1 + (m - 1) = m by omega, Nat.choose_one_right,
      LinearMap.smul_apply] at hcomp
    rw [hcomp, eval_smul, smul_eq_zero] at h0
    have h3 := eval_iterate_derivative_rootMultiplicity (p := (arithmeticOne_3 t).map (algebraMap k F))
        (t := x₀)
    rw [← hm, ← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul] at h3
    have h4 := eval_divByMonic_pow_rootMultiplicity_ne_zero x₀ hF0
    rw [← hm] at h4
    rcases h0 with h0 | h0
    · omega
    · rw [h0, smul_zero] at h3
      exact h4 (by simpa [Nat.factorial_ne_zero] using h3.symm)
  show PowerSeries.coeff 1 (a (e i)) =
    σ i (-aeval x₀ (hasseDeriv (m - 1) U) / aeval x₀ (derivative (hasseDeriv (m - 1) (arithmeticOne_3 t))))
  rw [map_div₀, map_neg, eq_div_iff ((map_ne_zero (σ i)).2 hD)]
  linear_combination hfo
end Arithmetic.RelativeForm
end
noncomputable section
namespace Arithmetic.RelativeForm
open Polynomial NumberField Arithmetic.One
namespace ArithRelativeFormCond_10
/-- 用归纳法证明求值恒等式。 -/
theorem powerSeriesEqMvPoly_2 {k : Type} [Field k] [CharZero k] {d : ℕ} (γ : Fin d → PowerSeries k)
    (f : MvPolynomial (Fin d) ℚ) :
    PowerSeries.constantCoeff (MvPolynomial.aeval γ f) =
      MvPolynomial.aeval (fun l => PowerSeries.constantCoeff (γ l)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]
/-- 用归纳法证明系数恒等式。 -/
theorem powerSeriesEqMvPoly_3 {k : Type} [Field k] [CharZero k] {d : ℕ} (γ : Fin d → PowerSeries k)
    (f : MvPolynomial (Fin d) ℚ) :
    PowerSeries.coeff 1 (MvPolynomial.aeval γ f) =
      ∑ l, MvPolynomial.aeval (fun l => PowerSeries.constantCoeff (γ l)) (MvPolynomial.pderiv l f) *
        PowerSeries.coeff 1 (γ l) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    simp [PowerSeries.coeff_one]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, PowerSeries.coeff_mul]
    simp only [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.map_singleton,
      Finset.sum_cons, Finset.sum_singleton, PowerSeries.coeff_zero_eq_constantCoeff_apply,
          powerSeriesEqMvPoly_2]
    simp [hp, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, mul_comm]
    simp only [mul_add, Finset.sum_add_distrib, apply_ite (MvPolynomial.aeval _), map_zero, mul_ite,
        mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    ring_nf
/-- 逐点验证所需的f存在。 -/
theorem sEqPowerSeries (hS : MvPolyFactorialCond) {k L : Type} [Field k] [NumberField k] [Field L]
    [CharZero L] [Algebra k L]
    {d : ℕ} {t u : Fin d → k} {γ : Fin d → PowerSeries k} (hγ : PowerSeriesCoeffCond t u γ) {s : PowerSeries L}
    (hs : s ∈ rangeCoeffSymbols (fun l => PowerSeries.map (algebraMap k L) (γ l))) :
    ∃ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      (PowerSeries.coeff 0 s = 0 → s = 0) ∧ PowerSeries.coeff 0 s =
          algebraMap k L (MvPolynomial.aeval t f) ∧
        powerSeriesCoeff s = algebraMap k L (valuationEq_9 t u f) := by
  have h₁ := hS.1 _ _ (PowerSeries.map (algebraMap k L)).toRatAlgHom d γ
  have h₂ := hS.1 (MvPolynomial (Fin d) ℚ) (PowerSeries k) (MvPolynomial.aeval γ) d MvPolynomial.X
  have hX : ⇑(MvPolynomial.aeval γ) ∘ (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ) = γ :=
    funext fun l => MvPolynomial.aeval_X γ l
  rw [hX] at h₂
  have hγ' : ((PowerSeries.map (algebraMap k L)).toRatAlgHom ∘ γ) =
      fun l => PowerSeries.map (algebraMap k L) (γ l) := rfl
  rw [← hγ', h₁] at hs
  obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.1 hs
  have hs₁ := hs₀
  rw [h₂] at hs₁
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hs₁
  have hc : (fun l => PowerSeries.constantCoeff (γ l)) = t :=
    funext fun l => by simpa using (hγ.1 l).1
  have hu : ∀ l, PowerSeries.coeff 1 (γ l) = u l := fun l => (hγ.1 l).2
  have h0Aux : PowerSeries.coeff 0 (MvPolynomial.aeval γ f) = MvPolynomial.aeval t f := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, powerSeriesEqMvPoly_2, hc]
  have h1Impl : PowerSeries.coeff 1 (MvPolynomial.aeval γ f) =
      ∑ l, MvPolynomial.aeval t (MvPolynomial.pderiv l f) * u l := by
    rw [powerSeriesEqMvPoly_3, hc]
    simp only [hu]
  have hm : ∀ n, PowerSeries.coeff n ((PowerSeries.map (algebraMap k L)).toRatAlgHom
      (MvPolynomial.aeval γ f)) =
      algebraMap k L (PowerSeries.coeff n (MvPolynomial.aeval γ f)) :=
          fun n => PowerSeries.coeff_map _ _ _
  refine ⟨f, hf, fun h0 => ?_, ?_, ?_⟩
  · rw [hm, h0Aux, map_eq_zero_iff _ (algebraMap k L).injective] at h0
    rw [hγ.2 _ hs₀ (h0Aux.trans h0), map_zero]
  · rw [hm, h0Aux]
  · rw [powerSeriesCoeff, hm, hm, h0Aux, h1Impl, valuationEq_9, map_div₀]
/-- 改写后证明Monic等条件同时成立。 -/
theorem monicEqEval {R : Type} [CommRing R] [IsDomain R] {d : ℕ} (a : Fin d → R) :
    (∏ i, (X - C (a i))).Monic ∧ (∏ i, (X - C (a i))).natDegree = d ∧
      ∀ i, (∏ j, (X - C (a j))).eval (a i) = 0 := by
  refine ⟨monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (a i), ?_, fun i => ?_⟩
  · rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (a i)]
    simp
  · rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
/-- 整理多项式得乘积恒等式。 -/
theorem prodEq_25 {R : Type} [CommRing R] {d : ℕ} (a : Fin d → R) :
    (-1) ^ d * (∏ i, (X - C (a i))).comp (1 - X) = ∏ i, (X - C (1 - a i)) := by
  rw [prod_comp]
  have : ((-1) ^ d : R[X]) = ∏ _i : Fin d, (-1) := by simp
  rw [this, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [sub_comp, X_comp, C_comp, map_sub, map_one]
  ring
/-- 改写后证明所需的L存在。 -/
theorem algebraMapDistinct (hE : Arithmetic.Variants.PrAxioms.SymbolBound.NumFieldAbsValCond_3) {F : Type} [Field F]
    [NumberField F]
    (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L)
        (w' : AbsoluteValue L ℝ),
      (∀ z, w' (ι z) = w z) ∧ (IsNonarchimedean w' ∨ ∀ n : ℕ, w (n : F) = n) := by
  rcases hw with hw | ⟨τ, hτ⟩
  · obtain ⟨L, i₁, i₂, i₃, ι, w', hw', h⟩ := hE F w hw
    exact ⟨L, i₁, i₂, i₃, ι, w', h, Or.inl hw'⟩
  · refine ⟨ℂ, inferInstance, inferInstance, inferInstance, τ, NormedField.toAbsoluteValue ℂ,
        fun z => ?_,
      Or.inr fun n => ?_⟩
    · rw [NormedField.toAbsoluteValue_apply, hτ]
    · rw [hτ, map_natCast]
      simp
/-- 由线性关系推出val5的上界。 -/
theorem normLeEval (hS : MvPolyFactorialCond) (hA : NumFieldCharZeroCond_3) (hR : CharZeroIsAlgClosedCond_19) (hT : CharZeroIsAlgClosedCond_18)
    (hC : CharZeroIsAlgClosedCond_57) {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F]
        [Algebra k F]
    (w : AbsoluteValue F ℝ) {d : ℕ} (x₀ : F) (u : Fin d → k) (γ : Fin d → PowerSeries k)
    (hd : Module.finrank k F = d) (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1)
    (lmulCharpoly_4 : PowerSeriesCoeffCond (lmulCharpoly k d x₀) u γ)
    {L : Type} [Field L] [CharZero L] [IsAlgClosed L] (ι : F →+* L) (w' : AbsoluteValue L ℝ)
    (fIdentity : ∀ z, w' (ι z) = w z) (hna : IsNonarchimedean w' ∨ ∀ n : ℕ, w (n : F) = n)
    (diffExp : ∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      w (algebraMap k F (valuationEq_9 (lmulCharpoly k d x₀) u f)) ≤ 1) :
    w (val5 x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → w q < 1 → w (val5 x₀ u) ≤ min (w x₀) (w (1 - x₀)) ∧
      ∀ (N : ℝ) (ρ : k), 1 < N → w (algebraMap k F ρ) ≤ 1 →
        (∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
          MvPolynomial.aeval (lmulCharpoly k d x₀) f ≠ 0 →
          ∃ e : ℤ, w (algebraMap k F (MvPolynomial.aeval (lmulCharpoly k d x₀) f)) = N ^ (-e) ∧
            w (algebraMap k F (valuationEq_9 (lmulCharpoly k d x₀) u f - ρ * e)) < 1) →
        w x₀ = 1 → w (val5 x₀ u) < 1 := by
  let : Algebra k L := (ι.comp (algebraMap k F)).toAlgebra
  have hk : ∀ z : k, w' (algebraMap k L z) = w (algebraMap k F z) := fun z => fIdentity _
  let hMap_305 : F →ₐ[k] L := { ι with commutes' := fun _ => rfl }
  have hcard : Fintype.card (F →ₐ[k] L) = d := (AlgHom.card k F L).trans hd
  obtain ⟨η, hη, hPowerSeriesEq_3⟩ := hA k F L d x₀ (Fintype.equivFinOfCardEq hcard).symm u γ hd lmulCharpoly_4
  set i₀ := Fintype.equivFinOfCardEq hcard hMap_305
  have hσ : ∀ z, (Fintype.equivFinOfCardEq hcard).symm i₀ z = ι z := fun z => by simp [i₀, hMap_305]
  have hValueNonneg_21 : PowerSeries.coeff 0 (η i₀) = ι x₀ := by rw [(hPowerSeriesEq_3 i₀).1, hσ]
  have hOneBd22 : PowerSeries.coeff 1 (η i₀) = ι (val5 x₀ u) := by rw [(hPowerSeriesEq_3 i₀).2, hσ]
  have hsym : ∀ s ∈ rangeCoeffSymbols (fun l => PowerSeries.map (algebraMap k L) (γ l)),
      (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w' (powerSeriesCoeff s) ≤ 1 := by
    intro s hs
    obtain ⟨f, hf, h0, -, hj⟩ := sEqPowerSeries hS lmulCharpoly_4 hs
    exact ⟨h0, by rw [hj, hk]; exact diffExp f hf⟩
  obtain ⟨hm₁, hn₁, he₁⟩ := monicEqEval η
  obtain ⟨hm₂, hn₂, he₂⟩ := monicEqEval fun i => 1 - η i
  rw [← hη] at hm₁ hn₁ he₁
  rw [← prodEq_25, ← hη] at hm₂ hn₂ he₂
  have hMemAppendLeftEq := fun s hs => hsym s (List.mem_append_left _ hs)
  have hMemAppendRightEq := fun s hs => hsym s (List.mem_append_right _ hs)
  have hy0 : PowerSeries.coeff 0 (1 - η i₀) = ι (1 - x₀) := by
    have h : PowerSeries.constantCoeff (η i₀) = ι x₀ := by simpa using hValueNonneg_21
    simp [h]
  have hy1 : PowerSeries.coeff 1 (1 - η i₀) = -ι (val5 x₀ u) := by
    simp [hOneBd22, PowerSeries.coeff_one]
  have hx : η i₀ ≠ 0 := fun h => hx0 (ι.injective (by rw [← hValueNonneg_21, h, map_zero, map_zero]))
  have hy : 1 - η i₀ ≠ 0 := fun h => sub_ne_zero.2 hx1.symm
      (ι.injective (by rw [← hy0, h, map_zero, map_zero]))
  have hj₁ : w' (powerSeriesCoeff (η i₀)) = w (val5 x₀ u) / w x₀ := by
    rw [powerSeriesCoeff, hValueNonneg_21, hOneBd22, map_div₀, fIdentity, fIdentity]
  have hj₂ : w' (powerSeriesCoeff (1 - η i₀)) = w (val5 x₀ u) / w (1 - x₀) := by
    rw [powerSeriesCoeff, hy0, hy1, map_div₀, AbsoluteValue.map_neg, fIdentity, fIdentity]
  have hw0 : 0 < w x₀ := w.pos hx0
  have hw1 : 0 < w (1 - x₀) := w.pos (sub_ne_zero.2 hx1.symm)
  have hfac : w' (d.factorial : L) = w (d.factorial : F) := by rw [← map_natCast ι, fIdentity]
  refine ⟨?_, fun q hq hDLtQ hwq => ?_⟩
  · have h₁ := (hR L w' d d _ (η i₀) le_rfl hm₁ hn₁ (he₁ i₀) hx hMemAppendLeftEq).1
    have h₂ := (hR L w' d d _ (1 - η i₀) le_rfl hm₂ hn₂ (he₂ i₀) hy hMemAppendRightEq).1
    rw [hj₁, hfac, div_le_iff₀ hw0] at h₁
    rw [hj₂, hfac, div_le_iff₀ hw1] at h₂
    exact (le_min h₁ h₂).trans_eq (mul_min_of_nonneg _ _ (by positivity)).symm
  have hMapNatCastEq_3 : w' (q : L) < 1 := by rw [← map_natCast ι, fIdentity]; exact hwq
  have hAbvEq : IsNonarchimedean w' := by
    refine hna.resolve_right fun h => ?_
    have h1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
    rw [h q] at hwq
    linarith
  have hfac1 : w' (d.factorial : L) = 1 :=
    applyIntCastLeOneMapNeg L w' q d.factorial hq hAbvEq hMapNatCastEq_3 fun h =>
        absurd (hq.dvd_factorial.1 h) (not_le.2 hDLtQ)
  have t₁ := hT L w' d d _ (η i₀) le_rfl hm₁ hn₁ (he₁ i₀) hAbvEq hfac1 hMemAppendLeftEq
  have t₂ := hT L w' d d _ (1 - η i₀) le_rfl hm₂ hn₂ (he₂ i₀) hAbvEq hfac1 hMemAppendRightEq
  rw [hj₁, div_le_one hw0] at t₁
  rw [hj₂, div_le_one hw1] at t₂
  refine ⟨le_min t₁ t₂, fun N ρ hN hρ hcong hMulNeZeroIffEq => ?_⟩
  have hLamBd4 : w' (algebraMap k L ρ) ≤ 1 := by rw [hk]; exact hρ
  have hc : ∀ s ∈ rangeCoeff_2 d (arithmeticOne_3 fun l => PowerSeries.map (algebraMap k L) (γ l)), s ≠ 0 →
      ∃ e : ℤ, w' (PowerSeries.coeff 0 s) = N ^ (-e) ∧
          w' (powerSeriesCoeff s - algebraMap k L ρ * e) < 1 := by
    intro s hs hs0
    obtain ⟨f, hf, h0, hc0, hj⟩ := sEqPowerSeries hS lmulCharpoly_4 (List.mem_append_left _ hs)
    have hvAux : MvPolynomial.aeval (lmulCharpoly k d x₀) f ≠ 0 :=
        fun hvAux => hs0 (h0 (by rw [hc0, hvAux, map_zero]))
    obtain ⟨e, he0, he1⟩ := hcong f hf hvAux
    refine ⟨e, by rw [hc0, hk]; exact he0, ?_⟩
    rw [hj, ← map_intCast (algebraMap k L), ← map_mul, ← map_sub, hk]
    exact he1
  obtain ⟨e, -, he0, he1⟩ := hC L w' d d q N (algebraMap k L ρ) _ (η i₀) le_rfl hm₁ hn₁
      (he₁ i₀) hx hMemAppendLeftEq hq hDLtQ
    hAbvEq hMapNatCastEq_3 hN hLamBd4 hc
  rw [hValueNonneg_21, fIdentity, hMulNeZeroIffEq] at he0
  have he : e = 0 := by
    have h := congrArg Real.log he0
    rw [Real.log_one, Real.log_rpow (by linarith)] at h
    have hGLeLam : Real.log N ≠ 0 := (Real.log_pos hN).ne'
    have : (e : ℝ) = 0 := by
      rcases mul_eq_zero.1 h.symm with h' | h'
      · exact neg_eq_zero.1 h'
      · exact absurd h' hGLeLam
    exact_mod_cast this
  rw [he, Rat.cast_zero, mul_zero, sub_zero, hj₁, hMulNeZeroIffEq, div_one] at he1
  exact he1
end ArithRelativeFormCond_10
/-- 由hS推出该结论。 -/
theorem fEqArith : ArithRelativeFormCond_10 := by
  intro hS hA hR hT hC k F _ _ _ _ _ w d x₀ u γ hd hx0 hx1 lmulCharpoly_4 hw 𝒮 diffExp
  obtain ⟨L, _, _, _, ι, w', fIdentity, hna⟩ :=
    ArithRelativeFormCond_10.algebraMapDistinct Arithmetic.Variants.PrAxioms.SymbolBound.isNontrivialAux w hw
  exact ArithRelativeFormCond_10.normLeEval hS hA hR hT hC w x₀ u γ hd hx0 hx1 lmulCharpoly_4 ι w' fIdentity hna diffExp
end Arithmetic.RelativeForm
end
end
