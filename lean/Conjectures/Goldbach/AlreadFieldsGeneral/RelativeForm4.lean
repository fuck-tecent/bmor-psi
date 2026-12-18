import Conjectures.Goldbach.AlreadFieldsGeneral.RelativeForm6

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

/- P.M29223 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm
open NumberField IsDedekindDomain NNReal
namespace NumberFieldFinitePlaceCond_11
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
  rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ (heightOneSpectrum_10 (A := A) Q).ne_bot]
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
end NumberFieldFinitePlaceCond_11
open NumberFieldFinitePlaceCond_11 in
/-- 改写后证明该结论。 -/
theorem finitePlace_3 : NumberFieldFinitePlaceCond_11 := by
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
namespace NumberFieldFinitePlaceCond_14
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
end NumberFieldFinitePlaceCond_14
open NumberFieldFinitePlaceCond_14 in
/-- 改写后证明该结论。 -/
theorem finitePlaceNormLtOneIffMem : NumberFieldFinitePlaceCond_14 := by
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
theorem submLeOne {F : Type} [Field F] [NumberField F] (P : FinitePlace F) (n : ℕ) :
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
    (valuationAlgebraMap_6 : FAux_3) (hRP : NumberFieldFinitePlaceCond_14) (d : ℕ) (x₀ y : F) (e : FinitePlace F → ℤ)
    (P : FinitePlace F) (π : k)
    (hπ : algebraMap k F π ≠ 0) (he : order P (algebraMap k F π) = e P)
    (hA : P y * P (algebraMap k F π) ≤
      (4 * d * 4 ^ d * max 1 (P (d.factorial : F))⁻¹) ^ d * min (P x₀) (P (1 - x₀)))
    (hB : ∀ q : ℕ, q.Prime → d < q → P q < 1 →
      P y * P (algebraMap k F π) ≤ min (P x₀) (P (1 - x₀)) ∧
          (P x₀ = 1 → P y * P (algebraMap k F π) < 1)) :
    P y ≤ Real.exp (factorialLog d x₀ e P) * min (P x₀) (P (1 - x₀)) := by
  obtain ⟨q, hq, realAux_31, -, hNatDegreeBound⟩ := hRP F P
  set N : ℝ := (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) with hXEq_2
  have hN : 0 < N := lt_of_lt_of_le (by exact_mod_cast hq.pos) hNatDegreeBound
  set E : ℝ := Real.exp (e P * Real.log N) with hBallEq_2
  have hEMembership : P (algebraMap k F π) * E = 1 := by
    rw [hBallEq_2, ← he]; exact expEqOne_8 valuationAlgebraMap_6 P hπ hN
  have hE : 0 < E := Real.exp_pos _
  have hy : P y = P y * P (algebraMap k F π) * E := by rw [mul_assoc, hEMembership, mul_one]
  by_cases h : P (d.factorial : F) = 1
  · have hDLtQ : d < q := by
      by_contra h'
      obtain ⟨m, hm⟩ := Nat.dvd_factorial hq.pos (not_lt.1 h')
      have hprodA : P (d.factorial : F) = P q * P m := by rw [hm]; push_cast; exact map_mul P _ _
      have := mul_le_of_le_one_right (apply_nonneg P (q : F)) (submLeOne P m)
      linarith
    obtain ⟨h1, h2⟩ := hB q hq hDLtQ realAux_31
    by_cases hc : P x₀ = 1 ∧ P (1 - x₀) = 1
    · have hlt := h2 hc.1
      have hstepA : P (y * algebraMap k F π) * N ≤ P 1 :=
        (valuationAlgebraMap_6 F P).2 _ 1 one_ne_zero (by rw [map_mul, map_one]; exact hlt)
      rw [map_mul, map_one] at hstepA
      have hPowLeJ_5 : Real.exp (factorialLog d x₀ e P) = E * N⁻¹ := by
        simp only [factorialLog, h, hc, and_self, ite_true]
        rw [← hXEq_2, hBallEq_2, ← Real.exp_log (inv_pos.2 hN), ← Real.exp_add, Real.log_inv]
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
      rw [hPowLeJ_5, ← hBallEq_2, hy, mul_comm E]
      exact mul_le_mul_of_nonneg_right h1 hE.le
  · have hpos : 0 < P (d.factorial : F) :=
      FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 d.factorial_ne_zero)
    have hlt : P (d.factorial : F) < 1 := lt_of_le_of_ne (submLeOne P _) h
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
        Real.exp_log hpos, ← hXEq_2, hBallEq_2]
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
    have hsplit : (finrank ℚ F : ℝ) * (logarithmicRadical x₀ + logRootDiscriminant F + 10 * ((d : ℝ) + 1) ^ 3) =
        finrank ℚ F * (logarithmicRadical x₀ + logRootDiscriminant F) + finrank ℚ F * (10 * ((d : ℝ) + 1) ^ 3) := by ring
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
  have hslCore : P (val5 x₀ u) * P (algebraMap k F π) = P (val5 x₀ (π • u)) := by
    rw [valuationEqEqAlgebraMap_3, map_mul, mul_comm]
  by_cases hValueNeZero : π = 0
  · have h0 : P (algebraMap k F π) = 0 := by simp [hValueNeZero]
    simp only [h0, mul_zero]
    have hb : 0 ≤ min (P x₀) (P (1 - x₀)) := le_min (hProdEqProdNonneg _) (hProdEqProdNonneg _)
    exact ⟨mul_nonneg (pow_nonneg (by positivity) _) hb, fun _ _ _ _ => ⟨hb, fun _ => zero_lt_one⟩⟩
  have hValuationDistinct_5 : w π = N⁻¹ := by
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
    rw [map_mul, hValuationDistinct_5]
    calc N⁻¹ * w L ≤ N⁻¹ * N := mul_le_mul_of_nonneg_left hL (inv_nonneg.2 inlInr.le)
      _ = 1 := inv_mul_cancel₀ inlInr.ne'
  obtain ⟨h1, h2⟩ := hSB k F P.1 d x₀ (π • u) γ hd hx0 hx1 hγ
      (Or.inl (isNonarchimedeanAux_6 P)) hbound
  refine ⟨by rw [hslCore]; exact h1, fun q hq hDLtQ realAux_31 => ?_⟩
  obtain ⟨h2aCore, h2b⟩ := h2 q hq hDLtQ realAux_31
  refine ⟨by rw [hslCore]; exact h2aCore, fun hx => ?_⟩
  rw [hslCore]
  have hFactorialEq_13 : P (d.factorial : F) = 1 :=
    Arithmetic.RelativeForm.applyIntCastLeOneMapNeg F P.1 q d.factorial hq (isNonarchimedeanAux_6 P) realAux_31
      (by rw [hq.dvd_factorial, not_le]; exact hDLtQ)
  have hFactorialEq_15 : w (d.factorial : k) = 1 := by
    have h := hMvPolyEqZero_2 (d.factorial : k)
    rw [map_natCast, hFactorialEq_13] at h
    exact (pow_eq_one_iff_of_nonneg (hInfinitePlace_5 _) hm.ne').1 h.symm
  refine h2b (N ^ m) (π * c) (one_lt_pow₀ hN1 hm.ne') ?_ ?_ hx
  · change P _ ≤ 1
    rw [hMvPolyEqZero_2, map_mul, hValuationDistinct_5]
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
      map_mul, hValuationDistinct_5]
    refine pow_lt_one₀ (mul_nonneg (inv_nonneg.2 inlInr.le) (hInfinitePlace_5 _)) ?_ hm.ne'
    calc N⁻¹ * w _ ≤ N⁻¹ * 1 := mul_le_mul_of_nonneg_left h (inv_nonneg.2 inlInr.le)
      _ = N⁻¹ := mul_one _
      _ < 1 := inv_lt_one_of_one_lt₀ hN1
end Arithmetic.RelativeForm
end
end

/- P.M87965 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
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
  have hsdCore : s ≤ d := by simpa using hlinAux.fintype_card_le_finrank
  obtain ⟨L, _, _, _, ψ, hM, hC⟩ := hx'UAux_2 k F d s x₀ v hd hlinAux lmulCharpoly_4
  have hValueNonneg_31 : ∀ C : Matrix (Fin s) (Fin s) k,
      matrixValuationEq x₀ ψ (C * v) = algebraMap k L C.det * matrixValuationEq x₀ ψ v := hC
  obtain ⟨S, logA, hS, hsum, hLogAux_8⟩ := lamAux_84 k F d x₀ hd hx0 hx1
  have mulLeAdd : FinitePlaceLmulCharpolyCond k d x₀ logA := hLogAux_8
  choose below m hbmCore hSLeUniv using fun a : Fin s => (hFieldEq F L (ψ a).toRingHom).1
  have hBelowEq : ∀ a W, 0 < m a W ∧ ∀ z, W (ψ a z) = below a W z ^ m a W := hbmCore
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
  refine wittVector_117 k L (Fin s) ι x V (matrixValuationEq x₀ ψ v) β β' _ hM hfin (fun C hMatrixEq_23 => ?_) ?_
  · have hNeA : algebraMap k L C.det * matrixValuationEq x₀ ψ v ≠ 0 :=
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
    have hfsCore : ∑ᶠ W, β W = -∑ᶠ W, ∑ a, (m a W : ℝ) *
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
    have hB : finrank ℚ F * (logarithmicRadical x₀ + logRootDiscriminant F + 10 * (d + 1) ^ 3) / (finrank ℚ F : ℝ) =
        logarithmicRadical x₀ + logRootDiscriminant F + 10 * (d + 1) ^ 3 := mul_div_cancel_left₀ _ hF.ne'
    have hc := iSupConstZero_3 d s hsdCore
    have key : (s * intCoeff x₀ - factorialAux_3 d : ℝ) ≤
        -(s * (logarithmicRadical x₀ + logRootDiscriminant F + 10 * (d + 1) ^ 3 + 2 - ht x₀)) -
          Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s)) := by
      rw [ArithVariantsCond_7.logEq_61, intCoeff]
      nlinarith
    rw [hB] at coeff52
    rw [hfsCore, hinf]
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
  have h4Core : (d : ℝ) * Real.log 4 ≤ d * 2 := mul_le_mul_of_nonneg_left h4 hd0Aux.le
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
  have hA0Core : 0 ≤ 2 + 10 * ((d : ℝ) + 1) ^ 3 + d * Real.log (4 * d * 4 ^ d) :=
    (add_nonneg) (by positivity) (mul_nonneg (Nat.cast_nonneg d) hK0)
  have a1 := mul_le_mul hs' hA hA0Core (by linarith)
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
private theorem heightOneSpectrumNeValuation {x₀ : F} (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1) :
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
  have hS := heightOneSpectrumNeValuation hx0 hx1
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
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm
open NumberField IsDedekindDomain Module
namespace NumberFieldFinitePlaceCond_13
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明绝对范数恒等式。 -/
theorem idealEq_11 (P : FinitePlace F) {z : F} (hz : z ≠ 0) :
    P z = (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P z) := by
  have hvAux : P.maximalIdeal.valuation F z ≠ 0 := by simpa using hz
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding, HeightOneSpectrum.adicAbv_def,
      order, neg_neg,
    WithZeroMulInt.toNNReal_neg_apply _ hvAux]
  push_cast
  congr 1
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
  have h4Core : (d : ℝ) * Real.log 4 ≤ d * 2 := mul_le_mul_of_nonneg_left h4 (by positivity)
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
  have complexAux_7 : 0 < Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := Real.log_pos (idealStrictBound w)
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
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left complexAux_7.le this) (Nat.cast_nonneg m)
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
    have hd1Core : (1 : ℝ) ≤ d := by exact_mod_cast (hq.two_le.trans hDvdFactorialEq).trans' (by norm_num)
    have : (1 : ℝ) ≤ 4 * d * 4 ^ d := by
      have : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
      nlinarith
    exact mul_nonneg (by positivity) (Real.log_nonneg this)
  have hcSCore := le_mul_of_one_le_right hc hsum
  simp only [factorialLog, hP, ↓reduceIte]
  nlinarith
end NumberFieldFinitePlaceCond_13
open NumberFieldFinitePlaceCond_13 in
/-- 由多项式不等式推出该结论。 -/
theorem rangeFilter_20 : NumberFieldFinitePlaceCond_13 := by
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
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm.PderivXSubstitution
open MvPolynomial Arithmetic.V
open Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond (subst)
variable {k : Type} [CommRing k]
/-- 改写后证明evalAt恒等式。 -/
theorem derivationEqAeval {γ ι : Type} (c : γ → k) (x : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    evalAt c x P = aeval (Sum.elim c x) P := by
  rw [evalAt, aeval_def, algebraMap_int_eq]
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
  ∑ l, evalAt c x (pderiv (.inr l) P) * w l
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
    derivationPderiv c x w (aeval Φ P) = ∑ m, aeval (fun n => evalAt c x (Φ n))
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
    evalAt c x P := by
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
end Arithmetic.RelativeForm.PderivXSubstitution
end
noncomputable section
namespace Arithmetic.RelativeForm.PderivCInrInjective
open MvPolynomial Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.RelativeForm.PderivXSubstitution
open Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond (subst)
variable {k : Type} [Field k] {d N : ℕ} (𝓛 : EliminationChart (Fin d) 0) (a : Fin d → k)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)
/-- 由比值定义UnivCarrier。 -/
abbrev UnivCarrier : Type := {l : Fin d // l ∉ Finset.univ.map 𝓛.e}
/-- 由比值定义AevalCarrier。 -/
abbrev AevalCarrier : Type := {i : Fin N // aeval a (ξ i) ≠ 0}
/-- 给出Fintype的实例。 -/
instance : Fintype (AevalCarrier a ξ) := Fintype.ofFinite _
/-- 由UnivCarrier构造VariantsCore。 -/
abbrev VariantsCore : Type := UnivCarrier 𝓛 ⊕ (Unit ⊕ AevalCarrier a ξ)
/-- 由Fintype.card构造uNeRk。 -/
abbrev uNeRk : ℕ := Fintype.card (VariantsCore 𝓛 a ξ)
/-- 取cardOnePt2为(Fintype.equivFin _).symm。 -/
def cardOnePt2 : Fin (uNeRk 𝓛 a ξ) ≃ VariantsCore 𝓛 a ξ := (Fintype.equivFin _).symm
/-- 由Fin构造该量。 -/
abbrev ArithRelativeFormCarrier : Type := Fin 𝓛.s ⊕ Fin (uNeRk 𝓛 a ξ)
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
def mvPolyAux_197 (δ : VariantsCore 𝓛 a ξ) : MvPolynomial (ArithRelativeFormCarrier 𝓛 a ξ) ℤ := X (.inr ((cardOnePt2 𝓛 a ξ).symm δ))
/-- 按条件分段定义coordA。 -/
def coordA (l : Fin d) : MvPolynomial (ArithRelativeFormCarrier 𝓛 a ξ) ℤ :=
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
def lift (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) : MvPolynomial (𝓛.γ ⊕ ArithRelativeFormCarrier 𝓛 a ξ) ℤ :=
  aeval (Sum.elim (fun g => X (.inl g)) fun l => rename .inr (coordA 𝓛 a ξ l)) P
/-- 定义matrixCard的取值规则。 -/
def matrixCard : VariantsCore 𝓛 a ξ → MvPolynomial (𝓛.γ ⊕ ArithRelativeFormCarrier 𝓛 a ξ) ℤ
  | .inl u => lift 𝓛 a ξ (𝓛.R u.1)
  | .inr (.inl _) => rename .inr (mvPolyAux_197 𝓛 a ξ (.inr (.inl ()))) - 1
  | .inr (.inr z) => rename .inr (mvPolyAux_197 𝓛 a ξ (.inr (.inr z))) - lift 𝓛 a ξ
                       (rename .inr (ξ z.1))
/-- 逐点定义supportMatrix。 -/
def supportMatrix : EliminationChart (Fin 𝓛.s) (uNeRk 𝓛 a ξ) where
  γ := 𝓛.γ
  c := 𝓛.c
  s := 𝓛.s
  e := Function.Embedding.refl _
  R := fun _ => 0
  ρ := fun j => matrixCard 𝓛 a ξ (cardOnePt2 𝓛 a ξ j)
/-- 定义variantsAux_2的取值规则。 -/
def variantsAux_2 : VariantsCore 𝓛 a ξ → k
  | .inl u => a u.1 + shift a u.1
  | .inr (.inl _) => 1
  | .inr (.inr z) => aeval a (ξ z.1)
/-- 逐点定义val4。 -/
def val4 : ArithRelativeFormCarrier 𝓛 a ξ → k := Sum.elim (a ∘ 𝓛.e) fun j => variantsAux_2 𝓛 a ξ (cardOnePt2 𝓛 a ξ j)
/-- 定义variantsAux的取值规则。 -/
def variantsAux (v : Matrix (Fin 𝓛.s) (Fin d) k) (i : Fin 𝓛.s) : VariantsCore 𝓛 a ξ → k
  | .inl u => v i u.1
  | .inr (.inl _) => 0
  | .inr (.inr z) => ∑ l, aeval a (pderiv l (ξ z.1)) * v i l
/-- 按条件分段定义tangentCore。 -/
def tangentCore (v : Matrix (Fin 𝓛.s) (Fin d) k) : Matrix (Fin 𝓛.s) (ArithRelativeFormCarrier 𝓛 a ξ) k :=
  fun i => Sum.elim (fun j => if i = j then 1 else 0) fun j => variantsAux 𝓛 a ξ v i (cardOnePt2 𝓛 a ξ j)
/-- 化简后证明求值恒等式。 -/
theorem aevalEqVariants (δ : VariantsCore 𝓛 a ξ) : aeval (val4 𝓛 a ξ) (mvPolyAux_197 𝓛 a ξ δ) =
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
/-- 改写后证明evalAt恒等式。 -/
theorem derivationEq_8 (c : 𝓛.γ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    evalAt c (val4 𝓛 a ξ) (lift 𝓛 a ξ P) = evalAt c a P := by
  rw [derivationEqAeval, derivationEqAeval, lift, aevalEq_52, aevalEqElim]
variable {𝓛 a}
/-- 改写后证明evalAt为零。 -/
theorem derivationEqZero_3 (c : 𝓛.γ → k) (hS : LamAevalCond 𝓛 c a) (δ : VariantsCore 𝓛 a ξ) :
    evalAt c (val4 𝓛 a ξ) (matrixCard 𝓛 a ξ δ) = 0 := by
  rcases δ with u | _ | z
  · rw [matrixCard, derivationEq_8, ← aevalEq_15]
    exact hS.1 u.1 u.2
  · simp [matrixCard, derivationEqAeval, aeval_rename, aevalEqVariants, variantsAux_2]
  · rw [matrixCard, map_sub, derivationEq_8, derivationEqAeval, derivationEqAeval, aeval_rename, aeval_rename]
    simp [Function.comp_def, aevalEqVariants, variantsAux_2]
/-- 化简后证明val4非零。 -/
theorem valuationEqNeZero (ha : ∀ i, a (𝓛.e i) ≠ 0) (l : ArithRelativeFormCarrier 𝓛 a ξ) : val4 𝓛 a ξ l ≠ 0 := by
  rcases l with j | j
  · exact ha j
  · simp only [val4, Sum.elim_inr]
    rcases cardOnePt2 𝓛 a ξ j with u | _ | z
    · exact shiftNeZero_2 a u.1
    · exact one_ne_zero
    · exact z.2
end Arithmetic.RelativeForm.PderivCInrInjective
end
end

/- P.M07078 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm
open NumberField Module Arithmetic.AllDegreesForm
namespace NumberFieldFinitePlaceCond_5
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明赋值的上界。 -/
theorem maximalIdealIff_7 (P : FinitePlace F) (x y : F) :
    P x ≤ P y ↔ P.maximalIdeal.valuation F x ≤ P.maximalIdeal.valuation F y := by
  rw [← FinitePlace.norm_embedding_eq P x, ← FinitePlace.norm_embedding_eq P y,
    FinitePlace.norm_embedding', FinitePlace.norm_embedding', NNReal.coe_le_coe]
  exact (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal P.maximalIdeal)).le_iff_le
/-- 化简后证明赋值的上界。 -/
theorem maximalIdealIff_9 (P : FinitePlace F) (x y : F) :
    P x < P y ↔ P.maximalIdeal.valuation F x < P.maximalIdeal.valuation F y := by
  simpa only [not_le] using (maximalIdealIff_7 P y x).not
/-- 改写后证明赋值恒等式。 -/
theorem maximalIdealEqWithZero (P : FinitePlace F) {x : F} {n : ℤ} (hx : x ≠ 0) (h : order P x = n) :
    P.maximalIdeal.valuation F x = WithZero.exp (-n) := by
  have hvAux : P.maximalIdeal.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  rw [← WithZero.exp_log hvAux, ← h, order, neg_neg]
/-- 化简后证明order为零。 -/
theorem hahnSeriesEqZero_2 (P : FinitePlace F) : order P (0 : F) = 0 := by
  simp [order]
variable {k : Type} [Field k] [NumberField k] [Algebra k F]
/-- 改写后证明小于一。 -/
theorem oneStrictBound_25 {w : FinitePlace k} {π : k} (hπ : order w π = 1) : w π < 1 := by
  have h0 : π ≠ 0 := by rintro rfl; simp [hahnSeriesEqZero_2] at hπ
  rw [← map_one w, maximalIdealIff_9, maximalIdealEqWithZero w h0 hπ, map_one, ← WithZero.exp_zero,
    WithZero.exp_lt_exp]
  norm_num
/-- 改写后证明大小关系。 -/
theorem hcastIsDedekindDomainLe {w : FinitePlace k} {π : k} (hπ : order w π = 1) (n : ℤ)
    (hn : w (n : k) < 1) : w (n : k) ≤ w π := by
  have h0 : π ≠ 0 := by rintro rfl; simp [hahnSeriesEqZero_2] at hπ
  have hcast : ((n : 𝓞 k) : k) = (n : k) := by simp
  rw [maximalIdealIff_7, maximalIdealEqWithZero w h0 hπ, ← hcast,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  have hmem : (n : 𝓞 k) ∈ w.maximalIdeal.asIdeal := by
    rw [← IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem (K := k), ← map_one
      (w.maximalIdeal.valuation k), ← maximalIdealIff_9, map_one]
    simpa using hn
  have := (IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_dvd w.maximalIdeal
      (n : 𝓞 k) 1).mpr
    (by rw [pow_one]; exact Ideal.dvd_span_singleton.mpr hmem)
  simpa using this
/-- 用反证法证明幂为正。 -/
theorem maximalIdealPos {P : FinitePlace F} {w : FinitePlace k} {π : k} {e : ℤ}
    (hP : AlgebraMapDefsCond P w) (hπ : order w π = 1) (he : order P (algebraMap k F π) = e) :
    0 < e ∧ P.maximalIdeal.asIdeal ^ (e.toNat - 1) ∣ differentIdeal ℤ (𝓞 F) := by
  obtain ⟨m, hm, hMvPolyEqZero_2⟩ := hP
  have h0 : π ≠ 0 := by rintro rfl; simp [hahnSeriesEqZero_2] at hπ
  have h0Aux : algebraMap k F π ≠ 0 := (map_ne_zero _).mpr h0
  have mvPolyAux_37 := maximalIdealEqWithZero P h0Aux he
  have hlt : P (algebraMap k F π) < 1 := by
    rw [hMvPolyEqZero_2]; exact pow_lt_one₀ (apply_nonneg w π) (oneStrictBound_25 hπ) hm.ne'
  have hEPos : 0 < e := by
    rw [← map_one P, maximalIdealIff_9, mvPolyAux_37, map_one, ← WithZero.exp_zero,
      WithZero.exp_lt_exp] at hlt
    omega
  refine ⟨hEPos, ?_⟩
  have hmax : (P.maximalIdeal.asIdeal.under ℤ).IsMaximal := Ideal.IsMaximal.under ℤ _
  have hdvd : P.maximalIdeal.asIdeal ^ e.toNat ∣
      (P.maximalIdeal.asIdeal.under ℤ).map (algebraMap ℤ (𝓞 F)) := by
    rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
    intro n hn
    rw [Ideal.under, Ideal.mem_comap] at hn
    rw [Ideal.mem_comap]
    simp only [algebraMap_int_eq, eq_intCast] at hn ⊢
    have hAddBound_16 : P (n : F) < 1 := by
      have := (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem (K := F)
        P.maximalIdeal (n : 𝓞 F)).mpr hn
      rw [← map_one P, maximalIdealIff_9, map_one]
      simpa using this
    have hInstFintypeNeZero : P (n : F) = w (n : k) ^ m := by
      rw [← hMvPolyEqZero_2, map_intCast (algebraMap k F)]
    have hwn : w (n : k) < 1 := by
      by_contra hc
      rw [not_lt] at hc
      exact absurd (hInstFintypeNeZero ▸ hAddBound_16) (not_lt.mpr (one_le_pow₀ hc))
    have hle : P (n : F) ≤ P (algebraMap k F π) := by
      rw [hInstFintypeNeZero, hMvPolyEqZero_2]
      exact pow_le_pow_left₀ (apply_nonneg w _) (hcastIsDedekindDomainLe hπ n hwn) m
    rw [maximalIdealIff_7, mvPolyAux_37] at hle
    have hcast : ((n : 𝓞 F) : F) = (n : F) := by simp
    rw [← hcast, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap] at hle
    have hle' : P.maximalIdeal.intValuation (n : 𝓞 F) ≤ WithZero.exp (-(e.toNat : ℤ)) := by
      rwa [Int.toNat_of_nonneg hEPos.le]
    exact Ideal.dvd_span_singleton.mp
      ((IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_dvd _ _ _).mp hle')
  exact pow_sub_one_dvd_differentIdeal ℤ P.maximalIdeal.asIdeal e.toNat
    (Ideal.under_ne_bot ℤ P.maximalIdeal.ne_bot) hdvd
/-- 用外延性验证IsCoprime。 -/
theorem isCoprimeMaximalIdeal {P Q : FinitePlace F} (h : P ≠ Q) (a b : ℕ) :
    IsCoprime (P.maximalIdeal.asIdeal ^ a) (Q.maximalIdeal.asIdeal ^ b) :=
  (Ideal.isCoprime_iff_sup_eq.mpr (Ideal.IsMaximal.coprime_of_ne P.maximalIdeal.isMaximal
    Q.maximalIdeal.isMaximal fun h' => h (FinitePlace.maximalIdeal_injective
      (IsDedekindDomain.HeightOneSpectrum.ext h')))).pow
/-- 逐步推得属于Real.log。 -/
theorem logBound_83 (s : Finset (FinitePlace F)) (a : FinitePlace F → ℕ)
    (hdvd : (∏ P ∈ s, P.maximalIdeal.asIdeal ^ a P) ∣ differentIdeal ℤ (𝓞 F)) :
    ∑ P ∈ s, (a P : ℝ) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) ≤
      Real.log |(discr F : ℝ)| := by
  have hpos : ∀ P : FinitePlace F, 0 < Ideal.absNorm P.maximalIdeal.asIdeal := fun P =>
    Nat.pos_of_ne_zero fun h => P.maximalIdeal.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have hle : ∏ P ∈ s, Ideal.absNorm P.maximalIdeal.asIdeal ^ a P ≤ (discr F).natAbs := by
    have h := map_dvd Ideal.absNorm hdvd
    rw [NumberField.absNorm_differentIdeal F (𝓞 F), map_prod] at h
    simp only [map_pow] at h
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero F)) h
  calc ∑ P ∈ s, (a P : ℝ) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal)
      = Real.log ((∏ P ∈ s, Ideal.absNorm P.maximalIdeal.asIdeal ^ a P : ℕ) : ℝ) := by
        rw [Nat.cast_prod, Real.log_prod]
        · exact Finset.sum_congr rfl fun P _ => by rw [Nat.cast_pow, Real.log_pow]
        · exact fun P _ => by exact_mod_cast (pow_pos (hpos P) _).ne'
    _ ≤ Real.log ((discr F).natAbs : ℝ) :=
        Real.log_le_log (by exact_mod_cast Finset.prod_pos fun P _ => pow_pos (hpos P) _)
          (by exact_mod_cast hle)
    _ = Real.log |(discr F : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
end NumberFieldFinitePlaceCond_5
open NumberFieldFinitePlaceCond_5 in
/-- 由整数约束推出该结论。 -/
theorem keyMaximalIdeal : NumberFieldFinitePlaceCond_5 := by
  intro k F _ _ _ _ _ s e h
  have key : ∀ P ∈ s,
      0 < e P ∧ P.maximalIdeal.asIdeal ^ ((e P).toNat - 1) ∣ differentIdeal ℤ (𝓞 F) := by
    intro P hP
    obtain ⟨w, π, hMvPolyEqZero_2, hπ, he⟩ := h P hP
    exact maximalIdealPos hMvPolyEqZero_2 hπ he
  have hdvd : (∏ P ∈ s, P.maximalIdeal.asIdeal ^ ((e P).toNat - 1)) ∣ differentIdeal ℤ (𝓞 F) :=
    Finset.prod_dvd_of_coprime (fun P _ Q _ hPQ => isCoprimeMaximalIdeal hPQ _ _) fun P hP => (key P hP).2
  have hsum := logBound_83 s (fun P => (e P).toNat - 1) hdvd
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [logRootDiscriminant, mul_div_cancel₀ _ hd]
  refine (Finset.sum_congr rfl fun P hP => ?_).trans_le hsum
  have h1 : 1 ≤ (e P).toNat := by have := (key P hP).1; omega
  rw [Nat.cast_sub h1, Nat.cast_one]
  congr 2
  exact_mod_cast (Int.toNat_of_nonneg (key P hP).1.le).symm
end Arithmetic.RelativeForm
end
noncomputable section
namespace Arithmetic.RelativeForm
open NumberField Real Module Function
open AbcStatement (ht)
namespace NumberFieldInfinitePlaceCond_8
variable {F : Type} [Field F] [NumberField F]
/-- 由线性关系推出log恒等式。 -/
theorem logEq_111 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log (min a b) = log a + log b - log (max a b) := by
  have h := congrArg log (min_mul_max a b)
  rw [log_mul (lt_min ha hb).ne' (lt_max_of_lt_left ha).ne', log_mul ha.ne' hb.ne'] at h
  linarith
omit [NumberField F] in
/-- 由线性关系推出商的上界。 -/
theorem maxBound_42 (w : InfinitePlace F) (y : F) :
    max 1 (w y) / 2 ≤ max (w y) (w (1 - y)) := by
  have h1 : w 1 ≤ w y + w (1 - y) := by
    have := w.1.add_le y (1 - y)
    rw [add_sub_cancel] at this
    exact this
  rw [map_one] at h1
  have hy := le_max_left (w y) (w (1 - y))
  have hy' := le_max_right (w y) (w (1 - y))
  rcases le_total 1 (w y) with h | h
  · rw [max_eq_right h]; linarith [(w.1.nonneg y : 0 ≤ w y)]
  · rw [max_eq_left h]; linarith
/-- 改写后证明max的上界。 -/
theorem maxBound_36 (P : FinitePlace F) (y : F) : max 1 (P y) ≤ max (P y) (P (1 - y)) := by
  have h := P.add_le y (1 - y)
  rw [add_sub_cancel, map_one] at h
  exact max_le h (le_max_left _ _)
/-- 改写后证明属于log。 -/
theorem infinitePlaceEqZero_2 {x : F} (hx : x ≠ 0) (S : Finset (FinitePlace F))
    (hS : mulSupport (fun P : FinitePlace F => P x) ⊆ S) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * log (w x) + ∑ P ∈ S, log (P x) = 0 := by
  have h := prod_abs_eq_one hx
  rw [finprod_eq_prod_of_mulSupport_subset _ hS] at h
  have hw : ∀ w : InfinitePlace F, w x ≠ 0 := fun w => (w.pos_iff.mpr hx).ne'
  have hP : ∀ P : FinitePlace F, P x ≠ 0 := fun P => (FinitePlace.pos_iff.mpr hx).ne'
  have h2 := congrArg log h
  rw [log_one, log_mul (Finset.prod_ne_zero_iff.mpr fun w _ => pow_ne_zero _ (hw w))
    (Finset.prod_ne_zero_iff.mpr fun P _ => hP P), log_prod (fun w _ => pow_ne_zero _ (hw w)),
    log_prod (fun P _ => hP P)] at h2
  simpa only [log_pow] using h2
end NumberFieldInfinitePlaceCond_8
open NumberFieldInfinitePlaceCond_8 in
/-- 用反证法证明该结论。 -/
theorem subNeZeroFinitePlace : NumberFieldInfinitePlaceCond_8 := by
  intro F _ _ y hy hy1
  classical
  have submSubfield_55 : (1 : F) - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
  set S : Finset (FinitePlace F) := (FinitePlace.hasFiniteMulSupport hy).toFinset ∪
    (FinitePlace.hasFiniteMulSupport submSubfield_55).toFinset with hSdef
  have hSubMembership : mulSupport (fun P : FinitePlace F => P y) ⊆ S := fun P hP =>
    Finset.mem_coe.mpr (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr hP))
  have hS1 : mulSupport (fun P : FinitePlace F => P (1 - y)) ⊆ S := fun P hP =>
    Finset.mem_coe.mpr (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hP))
  have hout : ∀ P, P ∉ S → P y = 1 ∧ P (1 - y) = 1 := fun P hP =>
    ⟨not_not.mp fun h => hP (hSubMembership h), not_not.mp fun h => hP (hS1 h)⟩
  have supportGtLog_2 : ∑ᶠ P : FinitePlace F, log (min (P y) (P (1 - y))) =
      ∑ P ∈ S, log (min (P y) (P (1 - y))) := by
    refine finsum_eq_sum_of_support_subset _ fun P hP => ?_
    by_contra h
    obtain ⟨a, b⟩ := hout P h
    exact hP (by simp [a, b])
  have expLeS : ∑ᶠ P : FinitePlace F, log⁺ (P y) = ∑ P ∈ S, log⁺ (P y) := by
    refine finsum_eq_sum_of_support_subset _ fun P hP => ?_
    by_contra h
    exact hP (by simp [(hout P h).1])
  have hh := logHeight₁_eq y
  rw [expLeS] at hh
  have pyA := infinitePlaceEqZero_2 hy S hSubMembership
  have p1 := infinitePlaceEqZero_2 submSubfield_55 S hS1
  have hinf : ∀ w : InfinitePlace F, (w.mult : ℝ) * log (min (w y) (w (1 - y))) ≤
      w.mult * log (w y) + w.mult * log (w (1 - y)) - w.mult * log⁺ (w y) + w.mult * log 2 := by
    intro w
    have ha : 0 < w y := w.pos_iff.mpr hy
    have hb : 0 < w (1 - y) := w.pos_iff.mpr submSubfield_55
    have hm : log⁺ (w y) - log 2 ≤ log (max (w y) (w (1 - y))) := by
      rw [posLog_eq_log_max_one ha.le, ← log_div (by positivity) two_ne_zero]
      exact log_le_log (by positivity) (maxBound_42 w y)
    rw [logEq_111 ha hb]
    nlinarith [InfinitePlace.one_le_mult (w := w)]
  have hfin : ∀ P : FinitePlace F, log (min (P y) (P (1 - y))) ≤
      log (P y) + log (P (1 - y)) - log⁺ (P y) := by
    intro P
    have ha : 0 < P y := FinitePlace.pos_iff.mpr hy
    have hb : 0 < P (1 - y) := FinitePlace.pos_iff.mpr submSubfield_55
    rw [logEq_111 ha hb, posLog_eq_log_max_one ha.le]
    have := log_le_log (by positivity) (maxBound_36 P y)
    linarith
  have siA := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hinf w
  have sf := Finset.sum_le_sum fun P (_ : P ∈ S) => hfin P
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul] at siA sf
  have hmult : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hFinrankEq : (finrank ℚ F : ℝ) * ht y = Height.logHeight₁ y := by
    simp only [AbcStatement.ht]; field_simp
  rw [supportGtLog_2, mul_sub, hFinrankEq, hh]
  rw [hmult] at siA
  nlinarith [log_two_lt_d9]
end Arithmetic.RelativeForm
end
noncomputable section
namespace Arithmetic.RelativeForm
open MvPolynomial Arithmetic.One Arithmetic.submoduleMatrix.CoreNatAbs
namespace ArithRelativeFormCond_8
/-- 改写后证明求值恒等式。 -/
theorem aevalEq_121 {A : Type} [CommRing A] [Algebra ℚ A] {d : ℕ} (y : Fin d → A)
    (q : MvPolynomial (Fin d) ℤ) :
    aeval y q = aeval y (q.map (Int.castRingHom ℚ)) := by
  rw [← algebraMap_int_eq, aeval_map_algebraMap]
/-- 改写后证明求值恒等式。 -/
theorem aevalEq_113 {A : Type} [CommRing A] [Algebra ℚ A] {d : ℕ} {c : ℚ}
    {f : MvPolynomial (Fin d) ℚ}
    {q : MvPolynomial (Fin d) ℤ} (h : q.map (Int.castRingHom ℚ) = c • f) (y : Fin d → A) :
    aeval y q = c • aeval y f := by
  rw [aevalEq_121, h, map_smul]
/-- 改写后证明求值恒等式。 -/
theorem aevalEq_285 {k : Type} [Field k] [CharZero k] {d n m : ℕ} {f : MvPolynomial (Fin d) ℚ}
    {q : MvPolynomial (Fin d) ℤ} (h : q.map (Int.castRingHom ℚ) = ((n : ℚ) ^ m) • f)
    (y : Fin d → k) :
    aeval y q = (n : k) ^ m * aeval y f := by
  rw [aevalEq_113 h, Algebra.smul_def, map_pow, map_natCast]
/-- 改写后证明pderiv恒等式。 -/
theorem pderivEq_6 {d : ℕ} {c : ℚ} {f : MvPolynomial (Fin d) ℚ} {q : MvPolynomial (Fin d) ℤ}
    (h : q.map (Int.castRingHom ℚ) = c • f) (l : Fin d) :
    (pderiv l q).map (Int.castRingHom ℚ) = c • pderiv l f := by
  rw [← pderiv_map, h, Derivation.map_smul]
/-- 逐点验证系数恒等式。 -/
theorem powerSeriesEqAeval_2 {k : Type} [Field k] [CharZero k] {d : ℕ} (γ : Fin d → PowerSeries k)
    (f : MvPolynomial (Fin d) ℚ) :
    PowerSeries.coeff 0 (aeval γ f) = aeval (fun l => PowerSeries.coeff 0 (γ l)) f := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  funext l
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
/-- 由整数约束推出乘积的上界。 -/
theorem factorialBound_13 (d : ℕ) : 2 * (d + 1).factorial ≤ factorialAux_3 d := by
  unfold factorialAux_3
  calc 2 * (d + 1).factorial ≤ (d + 2) * (d + 1).factorial := by gcongr; omega
    _ = (d + 2).factorial := (Nat.factorial_succ (d + 1)).symm
    _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
    _ ≤ (d + 3).factorial ^ 6 := Nat.le_self_pow (by norm_num) _
end ArithRelativeFormCond_8
open ArithRelativeFormCond_8 in
/-- 逐点验证该结论。 -/
theorem mvPolyFactorial : ArithRelativeFormCond_8 := by
  intro hS hG d
  set 𝒮 := rangeCoeffSymbols (X : Fin d → MvPolynomial (Fin d) ℚ) with hMem_30
  have htLeRk : 𝒮.length ≤ 2 * (d + 1).factorial ∧ ∀ f ∈ 𝒮, f.totalDegree ≤ d.factorial ^ 2 ∧
      ∃ F : MvPolynomial (Fin d) ℤ, MatDer 2 (factorialAux_3 d) F ∧
        F.map (Int.castRingHom ℚ) = (d.factorial ^ (d + 1).factorial ^ 2 : ℚ) • f := hS.2 d
  have hF : ∀ i : Fin 𝒮.length, ∃ F : MvPolynomial (Fin d) ℤ, MatDer 2 (factorialAux_3 d) F ∧
      F.map (Int.castRingHom ℚ) = ((d.factorial : ℚ) ^ (d + 1).factorial ^ 2) • 𝒮.get i :=
    fun i => by simpa using (htLeRk.2 _ (List.get_mem _ _)).2
  choose ξ hAlgOfSizeGt hξ using hF
  refine ⟨𝒮.length, ξ, htLeRk.1.trans (factorialBound_13 d), fun i => hAlgOfSizeGt i, ?_⟩
  intro k F _ _ _ _ _ x₀ s v hd h0 h1 hvAux hHeightOneSpectrumAsIdeal
  set a := lmulCharpoly k d x₀
  set c : k := (d.factorial : k) ^ (d + 1).factorial ^ 2
  have hc : c ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d))
  refine hG k F {i // aeval a (ξ i) ≠ 0} d s ((d + 1).factorial ^ 2) x₀ v (fun i => aeval a (ξ i.1))
    (Matrix.of fun b i => ∑ l, aeval a (pderiv l (ξ i.1)) * v b l) hd h0 h1 hvAux ?_ ?_
  · intro cc
    obtain ⟨γ, hValueNonneg_24, hγ⟩ := hHeightOneSpectrumAsIdeal cc
    refine ⟨γ, hValueNonneg_24, ?_⟩
    intro g hg hg0
    have hEval44 : γ = (aeval γ : MvPolynomial (Fin d) ℚ →ₐ[ℚ] PowerSeries k) ∘ X := by
      funext l; simp
    have hmem : g ∈ 𝒮.map (aeval γ) := by rw [hMem_30, ← hS.1, ← hEval44]; exact hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hmem
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hf
    have hptAux : a = fun l => PowerSeries.coeff 0 (γ l) := funext fun l => (hValueNonneg_24 l).1.symm
    have hzeroA : aeval a (ξ i) = 0 := by
      rw [aevalEq_285 (hξ i), hptAux, ← powerSeriesEqAeval_2, hg0, mul_zero]
    have h := hγ i hzeroA
    rw [show aeval γ (ξ i) = ((d.factorial : ℚ) ^ (d + 1).factorial ^ 2) • aeval γ (𝒮.get i) by
      convert aevalEq_113 (hξ i) γ <;> exact Subsingleton.elim _ _] at h
    exact (smul_eq_zero.1 h).resolve_left
        (pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d)))
  · intro f hf rEqZero
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hf
    have hx : aeval a (ξ i) = c * aeval a (𝒮.get i) := aevalEq_285 (hξ i) a
    refine ⟨⟨i, by rw [hx]; exact mul_ne_zero hc rEqZero⟩, hx, fun b => ?_⟩
    have hd' : ∀ l, aeval a (pderiv l (ξ i)) = c * aeval a (pderiv l (𝒮.get i)) := fun l =>
      aevalEq_285 (pderivEq_6 (hξ i) l) a
    simp only [Matrix.of_apply, hx, hd', valuationEq_9, mul_assoc, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ hc
end Arithmetic.RelativeForm
end
end

/- P.M03507 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
namespace Arithmetic.RelativeForm.NumberFieldLogHeightCond_6
open NumberField Module IntermediateField
open AbcStatement (ht)
/-- 改写后证明ht恒等式。 -/
theorem arithEq_4 {K : Type} [Field K] [NumberField K] (x : K) : ht x =
    Arithmetic.RothCore.SubspaceCore.affHt ![x, 1] := by
  have h1 : (![x, 1] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 1)
  rw [ht, Arithmetic.RothCore.SubspaceCore.affHt, Arithmetic.RothCore.SubspaceCore.relativeLogHeightEqHeight_2 h1,
      Height.logHeight₁_eq_log_mulHeight₁,
    Height.mulHeight₁_eq_mulHeight]
/-- 逐点验证ht恒等式。 -/
theorem finCasesArithEqEq {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (φ : K →+* L)
    (x : K) :
    ht (φ x) = ht x := by
  have hvAux : (fun i => φ ((![x, 1] : Fin 2 → K) i)) = ![φ x, 1] := by
    funext i
    fin_cases i <;> simp
  rw [arithEq_4, arithEq_4, ← hvAux, Arithmetic.RothCore.SubspaceCore.toAlgebraAux K L φ 2 ![x, 1]]
/-- 逐步推得ht恒等式。 -/
theorem isIntegralIsIntegralEq {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
    [Field L] [NumberField L] [Algebra k L] (x : F) (r : L)
    (hr : ((minpoly k x).map (algebraMap k L)).IsRoot r) : ht r = ht x := by
  have hx : IsIntegral k x := Algebra.IsIntegral.isIntegral x
  have hmem : r ∈ (minpoly k x).aroots L := by
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hx))]
    exact hr
  set φ := (algHomAdjoinIntegralEquiv k hx).symm ⟨r, hmem⟩
  have hφ : φ (AdjoinSimple.gen k x) = r := algHomAdjoinIntegralEquiv_symm_apply_gen k hx _
  have hvalAux : (k⟮x⟯).val (AdjoinSimple.gen k x) = x := rfl
  rw [← hφ]
  refine (finCasesArithEqEq (φ : k⟮x⟯ →+* L) (AdjoinSimple.gen k x)).trans ?_
  calc ht (AdjoinSimple.gen k x) = ht ((k⟮x⟯).val (AdjoinSimple.gen k x)) :=
        (finCasesArithEqEq ((k⟮x⟯).val : k⟮x⟯ →+* F) _).symm
    _ = ht x := by rw [hvalAux]
end Arithmetic.RelativeForm.NumberFieldLogHeightCond_6
end

/- P.M17998 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm
open MvPolynomial Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm
open Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond (subst)
open AbcStatement (ht)
namespace LangCond_7
variable {k γ ι : Type} [Field k]
/-- 由boundedDegree_2推出BddDegA。 -/
theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : BddDegA g P) :
    BddDegA g' P :=
  (boundedDegree_2 σ σ g g' P P).1 hg hP
/-- 由boundedDegree_2推出BddDegA。 -/
theorem boundedDegreeMvPoly {σ : Type} (i : σ) : BddDegA 1 (X i : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ 0 0 0 0).2.2.1 i
/-- 由boundedDegree_2推出BddDegA。 -/
theorem boundedDegreeRename {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P) (f : σ → τ) :
    BddDegA g (rename f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := boundedDegree_2 σ τ g 0 P 0
  exact h hP f
/-- 由boundedDegree_2推出PolyDegreeBound。 -/
theorem optionEquivLeftAux {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : BddDegA g R) :
    PolyDegreeBound g (optionEquivLeft ℤ σ R) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := boundedDegree_2 σ σ g 0 0 0
  exact h R hR
/-- 用归纳法证明求值恒等式。 -/
theorem aevalEq_15 (c : γ → k) (y : ι → k) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval y (subst c f) = aeval (Sum.elim c y) f := by
  induction f using MvPolynomial.induction_on with
  | C n => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases i with j | j <;> simp
/-- 用归纳法证明求值恒等式。 -/
theorem optionEquivLeftEqAeval_4 (c : γ → k) (y : k) (Q : MvPolynomial (Option γ) ℤ) :
    (optionEquivLeft ℤ γ Q).eval₂ (aeval c).toRingHom y = aeval (fun o => o.elim y c) Q := by
  induction Q using MvPolynomial.induction_on with
  | C n => rw [optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
             aeval_C, aeval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    rcases o with _ | j <;> simp
/-- 由div_nonneg推出ht非负。 -/
theorem valNonneg2 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
/-- 由线性关系推出heightCore至少为一。 -/
theorem oneLeHeight [NumberField k] [Fintype γ] (c : γ → k) : 1 ≤ heightCore c := by
  unfold heightCore
  have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => valNonneg2 (c j)
  linarith
/-- 由多项式不等式推出乘积的上界。 -/
theorem nLeAdd {b : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond b G) (n : ℕ) : n ≤ G n ∧ b * (n + 1) < G n := by
  have hpowA : (b + n + 2) ^ 2 ≤ arithAux b n :=
    Nat.pow_le_pow_right (by omega) ((by norm_num : 2 ≤ 10 ^ 2).trans
        (Nat.pow_le_pow_left (by omega) 2))
  have hsq : n ≤ (b + n + 2) ^ 2 := (by omega : n ≤ b + n + 2).trans (Nat.le_self_pow two_ne_zero _)
  have hlt : b * (n + 1) < (b + n + 2) ^ 2 := by nlinarith
  exact ⟨hsq.trans (hpowA.trans (hG.2 n)), hlt.trans_le (hpowA.trans (hG.2 n))⟩
/-- 用归纳法证明幂的上界。 -/
theorem bLePow {b : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond b G) (n m : ℕ) : m ≤ G^[n] m := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (nLeAdd hG _).1
/-- 用反证法证明ht的上界。 -/
theorem heightLogHeight [NumberField k] {b : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond b G) (oneLeExpExp : LangCore.NumberFieldPolyCond G)
    (hparA : CharZeroMvPolyCond_4 b G) {d g : ℕ} {𝓛 : EliminationChart (Fin d) 0} {c : 𝓛.γ → k} {a : Fin d → k}
    (hd : d ≤ b)
    (hsize : 𝓛.CardAbs g) (hst : LamAevalCond 𝓛 c a) (hs : 𝓛.s = 0) (l : Fin d) :
    ht (a l) ≤ G (G (G g)) * heightCore c := by
  have hg : 1 ≤ G g := by
    have hpos : 0 < arithAux b g := by unfold arithAux; positivity
    exact hpos.trans_le (hG.2 g)
  set T := Finset.univ.map 𝓛.e
  have hT : ∀ t : T, False := fun t => by
    obtain ⟨j, -, -⟩ := Finset.mem_map.1 t.2
    exact absurd j.2 (by omega)
  obtain ⟨P, hPb, hP0, hPx⟩ := hparA (G g) k k 𝓛.γ (Fin d) c T 𝓛.R (X (.inr l)) a
    (by simp; omega)
    (fun i => boundedDegree (nLeAdd hG g).1 (hsize.2.1 i))
    (boundedDegree hg (boundedDegreeMvPoly _)) hst
  set e : 𝓛.γ ⊕ Option T → Option 𝓛.γ := Sum.elim some fun _ => none
  have hunique : ∀ f : Option T → k, f = fun _ => f none := by
    intro f; funext o; rcases o with _ | t
    · rfl
    · exact (hT t).elim
  have heval : ∀ y, (optionEquivLeft ℤ 𝓛.γ (rename e P)).eval₂ (aeval c).toRingHom y =
      aeval (Sum.elim c fun _ => y) P := by
    intro y
    have hcomp : (fun o => o.elim y c) ∘ e = Sum.elim c fun _ => y := by
      funext o; rcases o with j | o <;> rfl
    rw [optionEquivLeftEqAeval_4, aeval_rename, hcomp]
  have hsub : ∀ f : Option T → k, aeval f (subst c P) = aeval (Sum.elim c fun _ => f none) P := by
    intro f; rw [aevalEq_15]; conv_lhs => rw [hunique f]
  have hbound := oneLeExpExp (G (G g)) k 𝓛.γ c (a l) _
      (optionEquivLeftAux (boundedDegreeRename hPb e))
    (by
      by_contra hallAux
      push Not at hallAux
      apply hP0
      refine MvPolynomial.funext fun f => ?_
      show aeval f (subst c P) = aeval f 0
      rw [map_zero, hsub, ← heval, Polynomial.eval₂_eq_sum_range]
      simp [hallAux])
    (by rw [heval]; rw [hsub] at hPx; simpa [subst] using hPx)
  simpa [heightCore] using hbound
end LangCond_7
open LangCond_7 in
/-- 由多项式不等式推出LangCond_7。 -/
theorem hstepHsize_2 : LangCond_7 := by
  intro b G G' hstepA oneLeExpExp hparA k _ _ d g 𝓛 c a hd hsize hst hs
  have hG := hstepA.1
  set N := G (G (G g))
  have hH := oneLeHeight c
  have hcoord : ∑ l, ht (a l) ≤ d * (N * heightCore c) := by
    calc ∑ l, ht (a l) ≤ ∑ _l : Fin d, N * heightCore c :=
          Finset.sum_le_sum fun l _ => heightLogHeight hG oneLeExpExp hparA hd hsize hst hs l
      _ = d * (N * heightCore c) := by simp [Finset.sum_const]
  have hconst : d * (N + 1) < G' g := by
    have h1 : d * (N + 1) < G N := ((Nat.mul_le_mul_right _ hd).trans_lt (nLeAdd hG N).2)
    have h4 : G N = G^[4] g := by simp only [N, Function.iterate_succ_apply',
                                    Function.iterate_zero_apply]
    have h9Aux : G^[4] g ≤ G^[9] g := by
      rw [show 9 = 5 + 4 from rfl, Function.iterate_add_apply]
      exact bLePow hG 5 _
    exact h1.trans_le ((h4 ▸ h9Aux).trans (hstepA.2 g))
  have hAddEqHconst : ((d * (N + 1) : ℕ) : ℝ) < G' g := by exact_mod_cast hconst
  have hpos : (0 : ℝ) < heightCore c := by linarith
  calc ∑ l, ht (a l) + d ≤ d * (N * heightCore c) + d * heightCore c := by
        gcongr
        nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    _ = ((d * (N + 1) : ℕ) : ℝ) * heightCore c := by push_cast; ring
    _ < G' g * heightCore c := mul_lt_mul_of_pos_right hAddEqHconst hpos
end Arithmetic.RelativeForm
end
namespace Arithmetic.RelativeForm
open Polynomial NumberField Module Height Height.AdmissibleAbsValues
open AbcStatement (ht)
namespace NumberFieldLogHeightCond_6
/-- 清分母后证明ht的上界。 -/
theorem logBound_302 {K : Type} [Field K] [NumberField K] {ι : Type} (s : Finset ι)
    (y : ι → K) (x : K)
    {C : ℝ} (hC : 0 < C) (e : ℕ) (h : mulHeight₁ x ≤ C ^ totalWeight K * ∏ i ∈ s,
        mulHeight₁ (y i) ^ e) :
    ht x ≤ Real.log C + e * ∑ i ∈ s, ht (y i) := by
  have hw : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  have diffExp : Real.log (mulHeight₁ x) ≤ totalWeight K * Real.log C + e * ∑ i ∈ s,
      Real.log (mulHeight₁ (y i)) := by
    have hpos : ∀ i ∈ s, 0 < mulHeight₁ (y i) ^ e := fun i _ => pow_pos (mulHeight₁_pos _) e
    refine (Real.log_le_log (mulHeight₁_pos x) h).trans (le_of_eq ?_)
    rw [Real.log_mul (pow_pos hC _).ne' (Finset.prod_pos hpos).ne', Real.log_pow,
      Real.log_prod (fun i hi => (hpos i hi).ne'), Finset.mul_sum]
    simp only [Real.log_pow]
  have hFinrankEq : ∀ z : K, ht z = Real.log (mulHeight₁ z) / finrank ℚ K := fun z => rfl
  have key : Real.log C + e * ∑ i ∈ s, ht (y i) =
      (totalWeight K * Real.log C + e * ∑ i ∈ s, Real.log (mulHeight₁ (y i))) / finrank ℚ K := by
    simp only [hFinrankEq, totalWeight_eq_finrank, ← Finset.sum_div]
    field_simp
  rw [key, hFinrankEq]
  exact div_le_div_of_nonneg_right diffExp hw.le
end NumberFieldLogHeightCond_6
open NumberFieldLogHeightCond_6 in
/-- 由多项式不等式推出该结论。 -/
theorem lmulCharpoly_2 : NumberFieldFinrankCond_26 := by
  intro k F _ _ _ _ _ d x₀ hd
  classical
  set p : k[X] := (Algebra.lmul k F x₀).charpoly with hp
  have hmonic : p.Monic := LinearMap.charpoly_monic _
  have hdegAux : p.natDegree = d := by rw [hp, LinearMap.charpoly_natDegree, hd]
  have hd0Aux : 0 < d := hd ▸ finrank_pos
  have hcoefCore : ∀ l : Fin d, lmulCharpoly k d x₀ l = p.coeff l := fun l => rfl
  have hLog3 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
  constructor
  ·
    set a : Fin d → F := fun l => algebraMap k F (lmulCharpoly k d x₀ l) with ha
    have oneLeExpExp : x₀ ^ d + ∑ l, a l * x₀ ^ (l : ℕ) = 0 := by
      have h0 := Algebra.aeval_self_charpoly_lmul (R := k) x₀
      rw [← hp, aeval_eq_sum_range, hdegAux, Finset.sum_range_succ, ← hdegAux, hmonic.coeff_natDegree,
          hdegAux, one_smul,
        ← Fin.sum_univ_eq_sum_range (fun i => p.coeff i • x₀ ^ i)] at h0
      rw [← h0, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Algebra.smul_def]
      rfl
    have hH : mulHeight₁ x₀ ≤ (d : ℝ) ^ totalWeight F * ∏ l ∈ Finset.univ,
        mulHeight₁ (a l) ^ 1 := by
      refine mulHeightLeTotalWeight Finset.univ a x₀ d 1 (Nat.cast_nonneg d) (fun v _ => ?_)
          (fun v hvAux => ?_)
      · simpa only [pow_one] using maxLeRange_2 v hd0Aux a x₀ oneLeExpExp
      · simpa only [pow_one] using maxLeRange_3
            (isNonarchimedean v hvAux) a x₀ oneLeExpExp
    have h := logBound_302 Finset.univ a x₀ (Nat.cast_pos.mpr hd0Aux) 1 hH
    have hinv : ∀ l, ht (a l) = ht (lmulCharpoly k d x₀ l) := fun l => finCasesArithEqEq (algebraMap k F) _
    simp only [hinv, Nat.cast_one, one_mul] at h
    have hLdNonneg : Real.log d ≤ d := (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hd0Aux)).trans
        (by linarith)
    linarith
  ·
    intro e P hP
    set L := p.SplittingField
    have : FiniteDimensional ℚ L := Module.Finite.trans k L
    have : NumberField L := ⟨⟩
    have hsplit : (p.map (algebraMap k L)).Splits := SplittingField.splits p
    set S := (p.map (algebraMap k L)).roots with hS
    have hprodA : p.map (algebraMap k L) = (S.map fun t => X - C t).prod :=
      hsplit.eq_prod_roots_of_monic (hmonic.map _)
    have hcard : Multiset.card S = d := by
      rw [← hdegAux, ← natDegree_map (f := algebraMap k L)]
      exact splits_iff_card_roots.mp hsplit
    set r : Fin S.toList.length → L := S.toList.get with hr
    have hMatrixZModEqZMod : Finset.univ.val.map r = S := by
      rw [Fin.univ_val_map, hr, List.ofFn_get, Multiset.coe_toList]
    have hι : Fintype.card (Fin S.toList.length) = d := by
      rw [Fintype.card_fin, Multiset.length_toList, hcard]
    have hMulHeight_3 : ∀ i, ht (r i) = ht x₀ := fun i => by
      refine isIntegralIsIntegralEq (k := k) x₀ (r i)
          (minpolyAlgebraMap (k := k) x₀ (r i) ?_)
      have hm : r i ∈ S := Multiset.mem_toList.mp (List.get_mem _ _)
      exact (mem_roots (hmonic.map (algebraMap k L)).ne_zero).mp hm
    set y : Fin d → L := fun l => algebraMap k L (lmulCharpoly k d x₀ l) with hy
    have hyS : ∀ l : Fin d, y l = (-1) ^ (d - l) * (Finset.univ.val.map r).esymm (d - l) :=
        fun l => by
      have h := congrArg (fun q : L[X] => q.coeff l) hprodA
      simp only [coeff_map] at h
      show algebraMap k L (p.coeff l) = _
      rw [h, Multiset.prod_X_sub_C_coeff S (by rw [hcard]; exact l.2.le), hcard, hMatrixZModEqZMod]
    have habs : ∀ (v : AbsoluteValue L ℝ) (l : Fin d), v (y l) =
        v ((Finset.univ.val.map r).esymm (d - l)) :=
      fun v l => by rw [hyS, v.map_mul, v.map_pow, v.map_neg, v.map_one, one_pow, one_mul]
    set N : ℝ := ∑ m ∈ P.support, ((P.coeff m).natAbs : ℝ) with hN
    have hN2 : max N 1 ≤ 2 ^ e := max_le (by rw [hN]; exact_mod_cast hP.2)
        (one_le_pow₀ (by norm_num))
    have hvalAux : MvPolynomial.aeval y P =
        algebraMap k L (MvPolynomial.aeval (lmulCharpoly k d x₀) P) := by
      exact (MvPolynomial.comp_aeval_apply (lmulCharpoly k d x₀) (algebraMap k L).toIntAlgHom P).symm
    have hH : mulHeight₁ (MvPolynomial.aeval y P) ≤ (max N 1 * 2 ^ (d * e)) ^ totalWeight L *
        ∏ i ∈ Finset.univ, mulHeight₁ (r i) ^ e := by
      refine mulHeightLeTotalWeight Finset.univ r _ _ e (by positivity) (fun v _ => ?_)
          (fun v hvAux => ?_)
      · have hB : ∀ l, max (v (y l)) 1 ≤ 2 ^ d * ∏ i, max (v (r i)) 1 := fun l => by
          have h := maxLeCard v r (d - l)
          rw [hι] at h
          rw [habs]
          exact h
        have hB1 : (1 : ℝ) ≤ 2 ^ d * ∏ i, max (v (r i)) 1 := by
          have h1 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
          have h2 : (1 : ℝ) ≤ ∏ i, max (v (r i)) 1 :=
              Finset.one_le_prod₀ fun i _ => le_max_right _ _
          nlinarith
        refine (maxBound_9 v P hP.1 y _ hB1 hB).trans (le_of_eq ?_)
        rw [mul_pow, ← pow_mul, Finset.prod_pow, mul_assoc]
      · have hna := isNonarchimedean v hvAux
        have hB : ∀ l, max (v (y l)) 1 ≤ ∏ i, max (v (r i)) 1 := fun l => by
          rw [habs]
          exact maxBound_16 hna r _
        have hB1 : (1 : ℝ) ≤ ∏ i, max (v (r i)) 1 := Finset.one_le_prod₀ fun i _ => le_max_right _ _
        refine (maxBound_10 hna P hP.1 y _ hB1 hB).trans (le_of_eq ?_)
        rw [Finset.prod_pow]
    have h := logBound_302 Finset.univ r _ (by positivity) e hH
    rw [hvalAux, finCasesArithEqEq] at h
    simp only [hMulHeight_3, Finset.sum_const, Finset.card_univ, hι, nsmul_eq_mul] at h
    have hLogDistinct : Real.log (max N 1 * 2 ^ (d * e)) ≤ e + d * e := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have h1 : Real.log (max N 1) ≤ e * Real.log 2 := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) hN2
      push_cast
      nlinarith [Real.log_pos (one_lt_two : (1 : ℝ) < 2), (Nat.cast_nonneg e : (0 : ℝ) ≤ e),
        mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
    have hd1Core : (1 : ℝ) ≤ d := by exact_mod_cast hd0Aux
    have hFinrankEq : 0 ≤ ht x₀ := div_nonneg (zero_le_logHeight₁ x₀) (Nat.cast_nonneg _)
    have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    nlinarith [mul_nonneg he hFinrankEq, mul_nonneg (mul_nonneg he hFinrankEq) (by linarith : (0 : ℝ) ≤ d - 1),
      mul_nonneg he (by nlinarith : (0 : ℝ) ≤ (d : ℝ) ^ 2 - d),
          mul_nonneg (mul_nonneg he hFinrankEq) (by linarith : (0 : ℝ) ≤ d)]
end Arithmetic.RelativeForm
namespace Arithmetic.RelativeForm
/-- 由ι'推出该结论。 -/
theorem leTransMulLeMulOfNonnegLeft : NumberFieldMatrixCond_3 := by
  intro k σ ι ι' _ _ _ _ f x V g g' hg ⟨S, o, o', hS, hsum, hC⟩
  refine ⟨S, o, o', hS, le_trans (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)) hsum,
      fun C hdetAux => ⟨?_, ?_⟩⟩
  · intro w hw
    refine (hC C hdetAux).1 w fun a => ?_
    obtain ⟨c, hc, hl⟩ := hw a
    exact ⟨c, hc, fun l => hl (f l)⟩
  · intro w hw
    exact (hC C hdetAux).2 w fun a l => hw a (f l)
end Arithmetic.RelativeForm
end

/- P.M26164 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm
open Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond (subst)
open AbcStatement (ht)
open Fintype (card)
/-- 以求和定义l1Aux。 -/
private def l1Aux {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs
/-- 化简后证明l1Aux恒等式。 -/
private theorem coeffEq_7 {σ : Type} (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ))
    (h : P.support ⊆ s) :
    l1Aux P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]
/-- 改写后证明和式的上界。 -/
private theorem supportBound {σ : Type} (P Q : MvPolynomial σ ℤ) : l1Aux (P + Q) ≤
    l1Aux P + l1Aux Q := by
  classical
  rw [coeffEq_7 (P + Q) _ support_add, coeffEq_7 P (P.support ∪ Q.support)
    Finset.subset_union_left, coeffEq_7 Q
        (P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
/-- 用归纳法证明和式的上界。 -/
private theorem supportBound_2 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    l1Aux (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1Aux (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1Aux]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportBound _ _).trans (Nat.add_le_add_left ih _)
/-- 分情形证明l1Aux恒等式。 -/
private theorem monomialEqNatAbs {σ : Type} (m : σ →₀ ℕ) (c : ℤ) : l1Aux (monomial m c) =
    c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, l1Aux]
  · simp [l1Aux, support_monomial, hc]
/-- 改写后证明l1Aux的上界。 -/
private theorem renameBound {σ τ : Type} (e : σ → τ) (P : MvPolynomial σ ℤ) :
    l1Aux (rename e P) ≤ l1Aux P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (supportBound_2 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial, monomialEqNatAbs]
/-- 改写后证明pderiv的上界。 -/
private theorem pderivEqZero {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  exact Finset.sum_le_sum_of_subset_of_nonneg Finsupp.support_tsub
      (fun _ _ _ => Nat.zero_le _) |>.trans'
    (Finset.sum_le_sum fun j _ => by simp)
/-- 改写后证明l1Aux的上界。 -/
private theorem pderivLeTotalDegree_4 {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    l1Aux (pderiv i P) ≤ P.totalDegree * l1Aux P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (supportBound_2 _ _).trans ?_
  rw [l1Aux, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [pderiv_monomial, monomialEqNatAbs, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree P i))
/-- 由hP.1.trans推出BddDegA。 -/
private theorem boundedDegree {σ : Type} {b b' : ℕ} {P : MvPolynomial σ ℤ} (h : b ≤ b')
    (hP : BddDegA b P) :
    BddDegA b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩
/-- 由trans推出BddDegA。 -/
private theorem boundedDegreeRename {σ τ : Type} {b : ℕ} (e : σ → τ) {P : MvPolynomial σ ℤ}
    (h : BddDegA b P) :
    BddDegA b (rename e P) :=
  ⟨(totalDegree_rename_le e P).trans h.1, (renameBound e P).trans h.2⟩
/-- 用归纳法证明foldr的上界。 -/
private theorem foldrLeBoundedDegree {σ : Type} {b D : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA b P)
    (hD : P.totalDegree ≤ D) (ℓ : List σ) :
    (ℓ.foldr (fun i Q => pderiv i Q) P).totalDegree ≤ D ∧
      BddDegA (b + ℓ.length * D) (ℓ.foldr (fun i Q => pderiv i Q) P) := by
  induction ℓ with
  | nil => exact ⟨hD, by simpa using hP⟩
  | cons i ℓ ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [List.foldr_cons, List.length_cons]
    refine ⟨(pderivEqZero _ i).trans h1, (pderivEqZero _ i).trans (h2.trans ?_),
      (pderivLeTotalDegree_4 _ i).trans ?_⟩
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _
    · calc _ ≤ 2 ^ D * 2 ^ (b + ℓ.length * D) := Nat.mul_le_mul (h1.trans Nat.lt_two_pow_self.le) h3
        _ = 2 ^ (b + (ℓ.length + 1) * D) := by rw [← pow_add]; congr 1; ring
/-- 逐点定义kindAux。 -/
private def kindAux {s g : ℕ} (E : Fin s → Fin (g + 1)) : Fin s →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (E i : ℕ)
/-- 以求和定义mvPolyAux_354。 -/
private def mvPolyAux_354 (γ : Type) {σ : Type} {s : ℕ} (e : Fin s → σ) (g : ℕ) :
    MvPolynomial ((γ ⊕ (Fin s → Fin (g + 1))) ⊕ σ) ℤ :=
  ∑ E, X (Sum.inl (Sum.inr E)) * rename (Sum.inr ∘ e) (monomial (kindAux E) 1)
/-- 逐点验证系数恒等式。 -/
private theorem monomialEqP {K : Type} [CommRing K] {s g : ℕ} (P : MvPolynomial (Fin s) K)
    (hP : P.totalDegree ≤ g) : ∑ E : Fin s → Fin (g + 1),
        monomial (kindAux E) (P.coeff (kindAux E)) = P := by
  classical
  have hinj : Function.Injective (kindAux (s := s) (g := g)) := fun E E' h =>
    funext fun i => Fin.ext (by simpa [kindAux] using DFunLike.congr_fun h i)
  rw [← Finset.sum_image (f := fun d => monomial d (P.coeff d)) fun E _ E' _ h => hinj h]
  conv_rhs => rw [P.as_sum]
  refine (Finset.sum_subset (fun d hd => ?_) fun d _ hd => ?_).symm
  · have hd' : ∀ i, d i < g + 1 := fun i =>
      Nat.lt_succ_of_le ((Finsupp.le_degree i d).trans ((le_totalDegree hd).trans hP))
    exact Finset.mem_image.2 ⟨fun i => ⟨d i, hd' i⟩, Finset.mem_univ _, by ext i; simp [kindAux]⟩
  · simp [notMem_support_iff.1 hd]
/-- 改写后证明系数恒等式。 -/
private theorem elimEqRename {K γ σ : Type} [CommRing K] {s g : ℕ} (c : γ → K)
    (e : Fin s → σ)
    (P : MvPolynomial (Fin s) K) (hP : P.totalDegree ≤ g) :
    subst (Sum.elim c fun E => P.coeff (kindAux E)) (mvPolyAux_354 γ e g) = rename e P := by
  conv_rhs => rw [← monomialEqP P hP]
  simp only [subst, mvPolyAux_354, map_sum, map_mul, aeval_X, aeval_rename, Sum.elim_inl,
      Sum.elim_inr]
  refine Finset.sum_congr rfl fun E _ => ?_
  simp [monomial_eq, Function.comp_def]
/-- 逐步推得mvPolyAux_354的上界。 -/
private theorem mvPolyLeAdd_9 {γ σ : Type} {s g : ℕ} (e : Fin s → σ) :
    (mvPolyAux_354 γ e g).totalDegree ≤ s * g + 1 := by
  refine totalDegree_finsetSum_le fun E _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X, add_comm]
  refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans
      ((totalDegree_monomial_le _ _).trans ?_)) 1
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ i, id (kindAux E i) ≤ ∑ _i : Fin s, g :=
        Finset.sum_le_sum fun i _ => by simpa [kindAux] using Nat.lt_succ_iff.1 (E i).2
    _ = s * g := by simp
/-- 逐步推得BddDegA。 -/
private theorem boundedDegreeMvPoly_26 {γ σ : Type} {s g : ℕ} (e : Fin s → σ) :
    BddDegA ((g + 1) ^ s + (s * g + 1)) (mvPolyAux_354 γ e g) := by
  refine ⟨(mvPolyLeAdd_9 e).trans (Nat.le_add_left _ _), ?_⟩
  have h : l1Aux (mvPolyAux_354 γ e g) ≤ (g + 1) ^ s :=
    calc _ ≤ ∑ toTAux : Fin s → Fin (g + 1), 1 :=
          (supportBound_2 _ _).trans (Finset.sum_le_sum fun E _ => by
            rw [rename_monomial, X, monomial_mul_monomial, one_mul, monomialEqNatAbs]; simp)
      _ = (g + 1) ^ s := by simp
  exact h.trans ((Nat.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)))
/-- 用归纳法证明subst恒等式。 -/
private theorem pderivEq_26 {α β F : Type} [CommRing F] (c : α → F) (i : β)
    (P : MvPolynomial (α ⊕ β) ℤ) :
    subst c (pderiv (Sum.inr i) P) = pderiv i (subst c P) := by
  classical
  simp only [subst]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rcases v with a | b
    · simp [hp]
    · by_cases hb : b = i
      · subst hb; simp [hp]
      · simp [hp, hb]
/-- 用归纳法证明subst恒等式。 -/
private theorem foldrEq_10 {α β F : Type} [CommRing F] (c : α → F) (ℓ : List β)
    (P : MvPolynomial (α ⊕ β) ℤ) :
    subst c (ℓ.foldr (fun i Q => pderiv (Sum.inr i) Q) P) =
        ℓ.foldr (fun i Q => pderiv i Q) (subst c P) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => simp only [List.foldr_cons]; rw [pderivEq_26, ih]
/-- 用归纳法证明rename恒等式。 -/
private theorem renameEqFoldr {α β R : Type} [CommRing R] {f : α → β}
    (hf : Function.Injective f)
    (ℓ : List α) (P : MvPolynomial α R) :
    rename f (ℓ.foldr (fun i Q => pderiv i Q) P) =
        (ℓ.map f).foldr (fun i Q => pderiv i Q) (rename f P) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => simp only [List.foldr_cons, List.map_cons]; rw [← ih, pderiv_rename hf]
/-- 逐点验证subst恒等式。 -/
private theorem elimEq_9 {γ δ ι F : Type} [CommRing F] (c : γ → F) (d : δ → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : subst (Sum.elim c d) (rename (Sum.map Sum.inl id) P) =
        subst c P := by
  simp only [subst, aeval_rename]
  congr 2
  funext k
  rcases k with k | k <;> rfl
/-- 由多项式不等式推出幂的上界。 -/
private theorem powLeLog {g s d : ℕ} (hs : 1 ≤ s) (hsdCore : s ≤ d) :
    g + (g + 1) ^ s ≤ (g + 2) ^ (d + 3) ∧ (g + 1) ^ s + (s * g + 1) * (g + 1) ≤
        (g + 2) ^ (d + 3) := by
  set m := g + 2 with hm
  have hm2Aux : 2 ≤ m := by omega
  have hM : m ^ (d + 3) = m ^ (d + 2) * m := pow_succ _ _
  have h1 : (g + 1) ^ s ≤ m ^ (d + 2) :=
    (Nat.pow_le_pow_left (by omega) s).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hsmCore : s ≤ m ^ s := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hm2Aux s)
  have h2 : (s * g + 1) * (g + 1) ≤ m ^ (d + 2) :=
    calc (s * g + 1) * (g + 1) ≤ (s * m) * m := Nat.mul_le_mul (by nlinarith) (by omega)
      _ ≤ (m ^ s * m) * m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsmCore)
      _ = m ^ (s + 2) := by ring
      _ ≤ m ^ (d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : g ≤ m ^ (d + 2) := (by omega : g ≤ m).trans (Nat.le_self_pow (by omega) m)
  have h4 : 2 * m ^ (d + 2) ≤ m ^ (d + 3) := by rw [hM, mul_comm]; exact Nat.mul_le_mul_left _ hm2Aux
  constructor <;> omega
/-- 由div_nonneg推出ht非负。 -/
private theorem valueNonneg_54 {k : Type} [Field k] [NumberField k] (x : k) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
/-- 逐点验证LiftCardCondCond。 -/
theorem cutUniv : LiftCardCondCond := by
  intro cut k _ _ d g 𝓛 c a h hS onePosInl_2 arithAllDegreesForm
  classical
  obtain ⟨H, hH0, coeffAux_60, hSumElim_2, cardFinset⟩ := arithAllDegreesForm
  set T := Finset.univ.map 𝓛.e with hT
  let toT : Fin 𝓛.s → T := fun i => ⟨𝓛.e i, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩
  have hInjectiveEq_20 : Function.Injective toT := fun i i' hii => 𝓛.e.injective (congrArg Subtype.val hii)
  obtain ⟨ℓ, j, hℓ, hCutEqMin⟩ := cut (Fin d) k k T (fun i => subst c (𝓛.R i)) a (rename toT H) onePosInl_2
    (by
      rw [Algebra.algebraMap_self, map_id]
      exact fun h' => hH0 (rename_injective _ hInjectiveEq_20 (by rw [h', map_zero])))
    (by rw [aeval_rename]; rw [← coe_aeval_eq_eval] at cardFinset; exact cardFinset)
  obtain ⟨j₀, -, hMulLeAdd⟩ := Finset.mem_map.1 j.2
  rw [← hMulLeAdd] at hCutEqMin
  have hlen : ℓ.length ≤ g := hℓ.trans ((totalDegree_rename_le _ _).trans coeffAux_60)
  have hs1 : 1 ≤ 𝓛.s := Fin.pos j₀
  have hsdCore : 𝓛.s ≤ d := by
    have := Fintype.card_le_of_embedding 𝓛.e
    rwa [Fintype.card_fin, Fintype.card_fin] at this
  obtain ⟨hOneLeSz, hPowEq_110⟩ := powLeLog (g := g) hs1 hsdCore
  set J := (Finset.univ : Finset (Fin 𝓛.s)).erase j₀
  let index : Fin J.card → Fin 𝓛.s := fun m => (J.equivFin.symm m : Fin 𝓛.s)
  have injectiveIndex_3 : Function.Injective index :=
      fun m m' hm => J.equivFin.symm.injective (Subtype.ext hm)
  have hNeA : ∀ m, index m ≠ j₀ := fun m => (Finset.mem_erase.1 (J.equivFin.symm m).2).1
  have hcover : ∀ m, m ≠ j₀ → ∃ m', index m' = m := fun m hm =>
    ⟨J.equivFin ⟨m, Finset.mem_erase.2 ⟨hm, Finset.mem_univ m⟩⟩, by simp [index]⟩
  let c' : 𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1)) → k := Sum.elim c fun E => H.coeff (kindAux E)
  let D := (ℓ.map Subtype.val).foldr (fun i P => pderiv (Sum.inr i) P) (mvPolyAux_354 𝓛.γ 𝓛.e g)
  let renameAux_8 : V.SubIffFam.EliminationChart (Fin d) 0 :=
    { γ := 𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1))
      c := fun _ => 0
      s := J.card
      e := ⟨fun m => 𝓛.e (index m), 𝓛.e.injective.comp injectiveIndex_3⟩
      R := Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D
      ρ := fun i => i.elim0 }
  have hmapAux : Finset.univ.map renameAux_8.e = T.erase (𝓛.e j₀) := by
    ext y
    simp only [hT, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨fun h' => hNeA m (𝓛.e.injective h'), index m, rfl⟩
    · rintro ⟨hy, m, rfl⟩
      obtain ⟨m', hm'⟩ := hcover m fun h' => hy (h' ▸ rfl)
      exact ⟨m', show 𝓛.e (index m') = 𝓛.e m by rw [hm']⟩
  have hR : (fun i => subst c' (renameAux_8.R i)) = Function.update (fun i => subst c (𝓛.R i)) (𝓛.e j₀)
      (rename Subtype.val (List.foldr (fun i P => pderiv i P) (rename toT H) ℓ)) := by
    funext i
    rcases eq_or_ne i (𝓛.e j₀) with rfl | hi
    · rw [Function.update_self]
      show subst c' (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D
          (𝓛.e j₀)) = _
      rw [Function.update_self, foldrEq_10, elimEqRename c 𝓛.e H coeffAux_60,
        renameEqFoldr Subtype.val_injective, rename_rename]
      rfl
    · rw [Function.update_of_ne hi]
      show subst c' (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i))
          (𝓛.e j₀) D i) = _
      rw [Function.update_of_ne hi, elimEq_9]
  have hetale : LamAevalCond renameAux_8 c' a := by
    show AevalPderivCond (Finset.univ.map renameAux_8.e) (fun i => subst c' (renameAux_8.R i)) a
    rw [hmapAux, hR]
    exact hCutEqMin
  have h0 : 0 ≤ h := (valueNonneg_54 _).trans (hSumElim_2 0)
  refine ⟨renameAux_8, c', ⟨?_, fun i => ?_, fun i => i.elim0⟩, hetale, ?_, ?_⟩
  · show card (𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1))) ≤ _
    rw [Fintype.card_sum, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact (Nat.add_le_add_right hS.1 _).trans hOneLeSz
  · show BddDegA _ (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D i)
    rcases eq_or_ne i (𝓛.e j₀) with rfl | hi
    · rw [Function.update_self]
      have hD := (foldrLeBoundedDegree (boundedDegreeMvPoly_26 (γ := 𝓛.γ) (g := g) 𝓛.e)
        (mvPolyLeAdd_9 𝓛.e) ((ℓ.map Subtype.val).map Sum.inr)).2
      rw [List.foldr_map] at hD
      refine boundedDegree ?_ hD
      simp only [List.length_map]
      have : (𝓛.s * g + 1) + ℓ.length * (𝓛.s * g + 1) ≤ (𝓛.s * g + 1) * (g + 1) :=
        calc _ = (𝓛.s * g + 1) * (ℓ.length + 1) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
      omega
    · rw [Function.update_of_ne hi]
      exact boundedDegree ((by omega : g ≤ g + (g + 1) ^ 𝓛.s).trans hOneLeSz)
          (boundedDegreeRename _ (hS.2.1 i))
  · show J.card + 1 = 𝓛.s
    rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
    omega
  · rw [heightCore, heightCore, Fintype.sum_sum_type]
    simp only [c', Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ E : Fin 𝓛.s → Fin (g + 1), ht (H.coeff (kindAux E)) ≤ ((g + 1 : ℝ)) ^ 𝓛.s * h := by
      refine (Finset.sum_le_sum fun E _ => hSumElim_2 _).trans ?_
      simp
    have h2 : ((g + 1 : ℝ)) ^ 𝓛.s * h ≤ ((g : ℝ) + 1) ^ d * h :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀
          (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]) hsdCore) h0
    linarith
end Arithmetic.RelativeForm
end
end

/- P.M33492 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm
open NumberField Module Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond BirationalData
open Arithmetic.V.EffectiveForm (BddDegA)
open Arithmetic.V.EffectiveForm.MatFld.FiniteOfDegreeEqTotalDegree (DegreeCarrier cardBound_61)
open Fintype (card)
/-- 要求幂的上界。 -/
def BirationalData.BGtAdmSub (Q z i x : ℕ) : Prop := x ≤ (Q + 2) ^ (z + 2) ^ i
namespace BirationalData.BGtAdmSub
variable {Q z i j x x' : ℕ}
/-- 由整数约束推出BGtAdmSub。 -/
theorem mono (h : BGtAdmSub Q z i x) (hij : i ≤ j) : BGtAdmSub Q z j x :=
  le_trans h (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) hij))
/-- 由整数约束推出BGtAdmSub。 -/
theorem lam2 (h : x ≤ z + 2) : BGtAdmSub Q z 1 x :=
  (Nat.lt_pow_self (by omega : 1 < Q + 2)).le.trans
      (Nat.pow_le_pow_right (by omega) (by rwa [pow_one]))
/-- 由整数约束推出BGtAdmSub。 -/
theorem pow (h : BGtAdmSub Q z i x) {e : ℕ} (he : e ≤ z + 2) : BGtAdmSub Q z (i + 1) (x ^ e) :=
  (Nat.pow_le_pow_left h e).trans ((pow_mul _ _ _).ge.trans
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ he)))
/-- 由整数约束推出BGtAdmSub。 -/
theorem mul (h : BGtAdmSub Q z i x) (h' : BGtAdmSub Q z j x') : BGtAdmSub Q z (max i j + 1) (x * x') :=
  (Nat.mul_le_mul (h.mono (le_max_left i j)) (h'.mono (le_max_right i j))).trans
    ((sq _).ge.trans (pow (i := max i j) le_rfl (by omega)))
/-- 由整数约束推出BGtAdmSub。 -/
theorem add (h : BGtAdmSub Q z i x) (h' : BGtAdmSub Q z j x') : BGtAdmSub Q z (max i j + 1) (x + x') :=
  (Nat.add_le_add (h.mono (le_max_left i j)) (h'.mono (le_max_right i j))).trans
      ((two_mul _).ge.trans
    ((Nat.mul_le_mul_right _ ((Nat.le_add_left 2 Q).trans
        (Nat.le_self_pow (by positivity) _))).trans
      ((sq _).ge.trans (pow (i := max i j) le_rfl (by omega)))))
/-- 由整数约束推出BGtAdmSub等条件同时成立。 -/
theorem constantsCore {G : ℕ → ℕ} {g₀ g n k b a' κ E m c₀ W Γ h k' y : ℕ}
    (matEqPlace : ∀ x, G x ≤ (x + 2) ^ G 0) (h₀ : G 0 ≤ z)
    (h₁ : 2 ≤ z) (h₂ : g₀ ≤ z) (h₃ : n + k + b + a' + κ + E ≤ g₀) (h₄ : m ≤ z) (h₅ : y ≤ z)
    (hg : g = g₀ + (Q + 1))
    (hc : c₀ ≤ G (g + n + k + b + a' + κ + E)) (hW : W = κ * k + G m + 2)
    (hΓ : Γ = 2 * g * (c₀ * k + a' * (W + 1) + 1))
    (hh : h = g * g + g + 4) (hk : k' = G (g + n + k + b + a' + κ + E + Γ) +
        (c₀ * k + 4 + E * (G g * (k + 1)) + 2 * W +
      G m + k + G g * (k + 1) + m * (W + G m) + m.factorial + h)) :
    BGtAdmSub Q z 100 (2 * g * (G m + 1)) ∧ BGtAdmSub Q z 100 (G h * (k' + 2) ^ y) := by
  have o : ∀ x, (h : x ≤ z + 2 := by omega) → BGtAdmSub Q z 1 x := fun _ => lam2
  have app : ∀ {i x}, BGtAdmSub Q z i x → BGtAdmSub Q z (max i 1 + 1 + 1) (G x) := fun h =>
    le_trans (matEqPlace _) ((h.add (o 2)).pow (by omega))
  have rank : BGtAdmSub Q z 2 g := hg ▸ ((o g₀).add (j := 0) ((Nat.le_succ _).trans (pow_one _).ge)).mono
      (by decide)
  have lm := (app (o m)).mono (j := 3) (by decide)
  have liftAux_8 := ((((((rank.add (o n)).add (o k)).add (o b)).add (o a')).add (o κ)).add (o E)).mono
      (j := 8) (by decide)
  have lc := (mul (le_trans hc (app liftAux_8)) (o k)).mono (j := 11) (by decide)
  have liftAux : BGtAdmSub Q z 5 W := hW ▸ ((((o κ).mul (o k)).add lm).add (o 2)).mono (by decide)
  have hLiftEq_2 : BGtAdmSub Q z 14 Γ := hΓ ▸ (((o 2).mul rank).mul
      ((lc.add ((o a').mul (liftAux.add (o 1)))).add (o 1))).mono (by decide)
  have prodEqZero := ((app rank).mul (o (k + 1))).mono (j := 5) (by decide)
  have localHeight : BGtAdmSub Q z 5 h := hh ▸ (((rank.mul rank).add rank).add (o 4)).mono (by decide)
  have natEqQ : BGtAdmSub Q z 2 m.factorial := (Nat.factorial_le_pow m).trans ((o m).pow (by omega))
  have l₁ := ((((lc.add (o 4)).add ((o E).mul prodEqZero)).add ((o 2).mul liftAux)).add lm).mono (j := 15)
      (by decide)
  have l₂ := (((((l₁.add (o k)).add prodEqZero).add ((o m).mul (liftAux.add lm))).add natEqQ).add localHeight).mono (j := 20)
      (by decide)
  have hAppEq_4 : BGtAdmSub Q z 21 k' := hk ▸ ((app (liftAux_8.add hLiftEq_2)).add l₂).mono (by decide)
  exact ⟨(((o 2).mul rank).mul (lm.add (o 1))).mono (by decide),
    ((app localHeight).mul ((hAppEq_4.add (o 2)).pow (by omega))).mono (by decide)⟩
end BirationalData.BGtAdmSub
set_option maxHeartbeats 800000 in
/-- 用反证法证明该结论。 -/
theorem bGtCancel : ExplicitInequalitiesEffectiveForm_3 := by
  intro bGt cancel a G G' step matEqPlace wide algebra short bound γ α β σ _ _ _ _ den num e u n k b a' κ
      E g₀ Q r hσ hn hsize
    hden hnum negYAux
  classical
  have poly : ∀ x c, c ≤ (a + 10) ^ 2 → (x + 2) ^ c ≤ G x := fun x c hc => le_trans
    ((Nat.pow_le_pow_left (by omega) c).trans (Nat.pow_le_pow_right (by omega) hc)) (step.1.2 x)
  have hundred : 100 ≤ (a + 10) ^ 2 := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2
  have up : ∀ x, x ≤ G x := fun x => le_trans (by omega)
      ((pow_one _).ge.trans (poly x 1 (by omega)))
  obtain ⟨g, hgdef⟩ : ∃ g, g = g₀ + (Q + 1) := ⟨_, rfl⟩
  have hg : 1 ≤ g := by omega
  have hMulBound_24 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hg0 : (0 : ℝ) < g := by linarith
  have hgr : 1 ≤ g * r := negYAux.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by omega : Q + 1 ≤ g))
    (pos_of_mul_pos_right (one_pos.trans_le negYAux) (by positivity)).le)
  have valLePow : ∀ {P : MvPolynomial (γ ⊕ α) ℤ}, BddDegA g₀ P → BddDegA g P := fun h =>
    ⟨h.1.trans (by omega), h.2.trans (Nat.pow_le_pow_right two_pos (by omega))⟩
  set μ := DegreeCarrier σ κ with hμ
  obtain ⟨c₀, hMinLeRightEq_2, hc₀⟩ := algebra g n k b a' κ E hn
  set m := card μ with hm
  set cs := G m with hcs
  set W := κ * k + cs + 2 with hW
  set Γ := 2 * g * (c₀ * k + a' * (W + 1) + 1) with hΓ
  set h := g * g + g + 4 with hh
  set k' := G (g + n + k + b + a' + κ + E + Γ) +
      (c₀ * k + 4 + E * (G g * (k + 1)) + 2 * W + cs + k +
    G g * (k + 1) + m * (W + cs) + m.factorial + h) with hk'
  obtain ⟨ρ', hWideArithCarrier, hLamBd4⟩ := wide (ArithCarrier_2 α β μ) (β ⊕ Unit ⊕ μ × μ) n 3 k' hn (by omega)
  set N := card (ArithCarrier_2 α β μ) + card (β ⊕ Unit ⊕ μ × μ) + n + 3 with hN
  have lm : m ≤ G g₀ := (cardBound_61 σ κ).trans
      (((Nat.pow_le_pow_left (by omega) _).trans
    (Nat.pow_le_pow_right (by omega) hσ)).trans
    (poly g₀ a ((Nat.le_add_right a 10).trans (Nat.le_self_pow two_ne_zero _))))
  have lamE : N ≤ G (G g₀) := by
    refine le_trans ?_ (poly _ 3 (by omega))
    have := up g₀
    have := Nat.mul_le_mul lm lm
    simp only [hN, ArithCarrier_2, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, Fintype.card_unit,
      ← hm]
    rw [show (G g₀ + 2) ^ 3 = G g₀ ^ 3 + 6 * (G g₀ * G g₀) + 12 * G g₀ + 8 by ring, ← mul_assoc]
    omega
  obtain ⟨z, hz⟩ : ∃ z, z = G (G (G g₀)) := ⟨_, rfl⟩
  have hStepEq_6 : G N ≤ z := hz ▸ step.1.1 lamE
  have z₁ : G g₀ ≤ z := hz ▸ (up _).trans (up _)
  have z₀ := up g₀
  have z₂ : 2 ≤ G g₀ := le_trans (by omega) ((pow_one _).ge.trans (poly g₀ 1 (by omega)))
  have top : G z ≤ G' g₀ := hz ▸ (Function.id_le_iterate_of_id_le up 5 _).trans (step.2 g₀)
  have containsSpecialLinearLog : G N ≤ G' g₀ := hStepEq_6.trans ((up z).trans top)
  have fin : ∀ {x}, BirationalData.BGtAdmSub Q z 100 x → x ≤ (Q + 2) ^ G' g₀ := fun h =>
    le_trans h (Nat.pow_le_pow_right (Nat.succ_pos _) ((poly z 100 hundred).trans top))
  obtain ⟨hL1Aux, hL2⟩ := (BirationalData.BGtAdmSub.constantsCore (fun x => by simpa using matEqPlace 0 x)
      ((step.1.1 (Nat.zero_le g₀)).trans z₁) (z₂.trans z₁)
    (z₀.trans z₁) (show n + k + b + a' + κ + E ≤ g₀ by omega)
        (lm.trans z₁) hStepEq_6 hgdef hMinLeRightEq_2 hW hΓ hh hk').imp fin fin
  clear hW hΓ hh hk' hN hcs
  have one : 1 ≤ G' g₀ := by
    have := up z
    omega
  have hTransEq : 1 ≤ G h := (up h).trans' (Nat.succ_pos _)
  have hCastNonnegEq_20 : (0 : ℝ) ≤ ((k' : ℝ) + 2) ^ G N := by positivity
  have hValuePos_38 : 0 < ρ' := by
    by_contra hle
    have := mul_nonpos_of_nonneg_of_nonpos hCastNonnegEq_20 (not_lt.1 hle)
    linarith
  have hPoly_2 : (1 : ℝ) ≤ G h := by exact_mod_cast hTransEq
  have hAddEq_82 : (0 : ℝ) < 2 * g * (cs + 1) := by positivity
  set ρ : ℝ := min (min 1 (1 / (2 * g * (cs + 1)))) (ρ' / G h) with hρ
  have kAux : 0 < ρ := lt_min (lt_min one_pos (by positivity)) (div_pos hValuePos_38 (by linarith))
  have algMap148 : ρ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have cardAux_139 : ρ * (2 * g * (cs + 1)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _) : ρ ≤
        1 / (2 * g * (cs + 1)))
      hAddEq_82.le
    rwa [one_div_mul_cancel hAddEq_82.ne'] at this
  have relsAux : ρ * G h ≤ ρ' := by
    have := mul_le_mul_of_nonneg_right (min_le_right _ _ : ρ ≤ ρ' / G h)
        (by linarith : (0 : ℝ) ≤ G h)
    rwa [div_mul_cancel₀ _ (by linarith)] at this
  have hLe_82 : ρ ≤ ρ' := by nlinarith
  have hOneBound_40 : (1 : ℝ) ≤ ((Q : ℝ) + 2) ^ G' g₀ := one_le_pow₀ (by linarith [Q.cast_nonneg (α := ℝ)])
  refine ⟨ρ, ?_, ?_⟩
  · have hMulZeroDistinct : (0 : ℝ) ≤ ((Q : ℝ) + 2) ^ G' g₀ := by linarith
    rw [hρ, mul_min_of_nonneg _ _ hMulZeroDistinct, mul_min_of_nonneg _ _ hMulZeroDistinct]
    refine le_min (le_min (by linarith) ?_) ?_
    · rw [mul_one_div, le_div_iff₀ hAddEq_82, one_mul]
      exact_mod_cast hL1Aux
    · rw [← mul_div_assoc, le_div_iff₀ (by linarith), one_mul]
      have h1 : ((G h * (k' + 2) ^ G N : ℕ) : ℝ) ≤ ((Q    + 2) ^ G' g₀ : ℕ) := Nat.cast_le.2 hL2
      push_cast at h1
      have h2 := mul_le_mul_of_nonneg_left hWideArithCarrier (by linarith : (0 : ℝ) ≤ G h)
      nlinarith
  intro F _ _ J γ' c z τ M hP hγ' hbig hkill
  have hJ0Aux : 0 ≤ J := by
    have h1 := ((bGt F).2 (G' g₀)).1
    exact (pos_of_mul_pos_right (lt_of_lt_of_le one_pos (h1.trans hP.logA)) kAux.le).le
  have hr₀ : (1 / g : ℝ) * g = 1 := one_div_mul_cancel hg0.ne'
  have hr₀r : (1 / g : ℝ) ≤ r := by rw [div_le_iff₀ hg0]; linarith [mul_comm (g : ℝ) r]
  obtain ⟨H, hH, hhom, hcoAux, htRank⟩ := numberFieldDen bGt cancel up bound short den num e u n k
      b a' κ E g c₀ W Γ
    k' (G' g₀) (1 / g) ρ ρ' hn hg (valLePow hden) (fun l => valLePow (hnum l)) (by omega)
        (by omega) hc₀ rfl rfl le_rfl hLamBd4
    (by omega) containsSpecialLinearLog kAux algMap148 cardAux_139 relsAux hLe_82 hr₀ F J γ' c z τ M hP hγ' hbig hkill
  exact ⟨H, hH, hhom, fun i => (hcoAux i).trans (mul_le_mul_of_nonneg_right hr₀r hJ0Aux), htRank⟩
end Arithmetic.RelativeForm
end
end
