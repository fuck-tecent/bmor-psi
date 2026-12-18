import Conjectures.Goldbach.AlreadFieldsGeneral.BinaryFormAbc2
import Conjectures.Goldbach.AlreadFieldsGeneral.CharPElimination
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives2
import Conjectures.Goldbach.AlreadFieldsGeneral.LipschitzStepBounds
import Conjectures.Goldbach.AlreadFieldsGeneral.RankDimensionComparison3Part2
import Conjectures.Goldbach.AlreadFieldsGeneral.Ultralimits6
import Conjectures.Goldbach.AlreadFieldsGeneral.UnipotentAveraging2
import Conjectures.Goldbach.AlreadFieldsGeneral.WittAuxiliaryPolynomials2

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

/- P.M35917 -/
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open Polynomial NumberField Arithmetic.modularCard
/-- 由map_mul'构造absoluteValueAux_5。 -/
private def absoluteValueAux_5 {K : Type} [Field K] (σ : K →+* ℂ) : AbsoluteValue K ℝ :=
  { toFun x := ‖σ x‖
    map_mul' x y := by simp
    nonneg' x := norm_nonneg _
    eq_zero' x := by simp, add_le' x y := by simpa using norm_add_le (σ x) (σ y) }
/-- 化简后证明abv的上界。 -/
private theorem abvLeX {K : Type} [Field K] (abv : AbsoluteValue K ℝ) (f g : K[X])
    (m n : ℕ)
    {x : ℝ} (hx : 0 ≤ x) (hf : ∀ k, abv (f.coeff k) ≤ x) (hg : ∀ k, abv (g.coeff k) ≤ x)
    (i j : Fin (m + n)) :
    abv (sylvester f g m n i j) ≤ x := by
  refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j <;>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;>
    split_ifs <;> simp [hf, hg, hx]
/-- 由hr推出共轭绝对值的上界。 -/
private theorem houseLeB {K : Type} [Field K] [NumberField K] (α : K) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ σ : K →+* ℂ, ‖σ α‖ ≤ r) : house α ≤ r :=
  (pi_norm_le_iff_of_nonneg hr).2 fun σ => h σ
/-- 由多项式不等式推出指数的上界。 -/
private theorem factorialLeExp_2 (q : ℕ) (B' : ℝ) (hq : 1 ≤ q) (hB : 0 ≤ B') :
    ((q + (q - 1)).factorial : ℝ) * (q * Real.exp B') ^ (q + (q - 1)) ≤
      Real.exp (8 * q ^ 2 * (B' + 1)) := by
  set N := q + (q - 1)
  have hN2 : (N : ℝ) ≤ 2 * q := by
    have : N ≤ 2 * q := by omega
    exact_mod_cast this
  have hMulLeM : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hfac : (N.factorial : ℝ) ≤ (2 * q : ℝ) ^ N := by
    calc (N.factorial : ℝ) ≤ ((N ^ N : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_le_pow N
      _ = (N : ℝ) ^ N := by push_cast; ring
      _ ≤ (2 * q : ℝ) ^ N := by gcongr
  have hMulEqValuation : (2 * q : ℝ) ≤ Real.exp (2 * q) := by linarith [Real.add_one_le_exp (2 * q : ℝ)]
  have hq' : (q : ℝ) ≤ Real.exp q := by linarith [Real.add_one_le_exp (q : ℝ)]
  calc ((N.factorial : ℕ) : ℝ) * (q * Real.exp B') ^ N
      ≤ (2 * q : ℝ) ^ N * (q * Real.exp B') ^ N := by gcongr
    _ = (2 * q * q * Real.exp B') ^ N := by rw [← mul_pow]; ring
    _ ≤ (Real.exp (2 * q) * Real.exp q * Real.exp B') ^ N := by gcongr
    _ = Real.exp (N * (3 * q + B')) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (8 * q ^ 2 * (B' + 1)) := by
        apply Real.exp_le_exp.2
        have h3 : 0 ≤ 3 * (q : ℝ) + B' := by positivity
        calc (N : ℝ) * (3 * q + B') ≤ 2 * q * (3 * q + B') := by gcongr
          _ ≤ 8 * q ^ 2 * (B' + 1) := by
            nlinarith [mul_nonneg (mul_nonneg hB (by positivity : (0 : ℝ) ≤ q))
                (by linarith : (0 : ℝ) ≤ 4 * q - 1)]
/-- 分情形证明该结论。 -/
theorem hcoefAlgebraMap : NumberFieldPolyCond_4 := by
  intro F _ _ q f B' hq hdegAux hsep hB hcoefCore
  set φ := algebraMap (𝓞 F) F
  have hφ : Function.Injective φ := RingOfIntegers.coe_injective
  set submoduleZMod_2 := f.map φ with hFMemIntermediateField
  have hNatDegreeEq_3 : submoduleZMod_2.natDegree = q := by rw [hFMemIntermediateField, natDegree_map_eq_of_injective hφ, hdegAux]
  have hDerivativeEqNatDegreeDerivative : (derivative submoduleZMod_2).natDegree = q - 1 := by rw [natDegree_derivative, hNatDegreeEq_3]
  obtain ⟨u, w, -, -, hidAux⟩ := exists_mul_add_mul_eq_C_resultant (m := q) (n := q - 1) f
      (derivative f)
    hdegAux.le ((natDegree_derivative_le f).trans (by rw [hdegAux])) (Or.inl (by omega))
  have hmapAux : φ (resultant f (derivative f) q (q - 1)) =
      resultant submoduleZMod_2 (derivative submoduleZMod_2) q (q - 1) := by
    rw [hFMemIntermediateField, derivative_map, resultant_map_map]
  refine ⟨resultant f (derivative f) q (q - 1), u, w, ?_, ?_, ?_⟩
  · intro h0
    have hNeA := resultant_ne_zero submoduleZMod_2 (derivative submoduleZMod_2) hsep
    rw [hNatDegreeEq_3, hDerivativeEqNatDegreeDerivative, ← hmapAux, h0, map_zero] at hNeA
    exact hNeA rfl
  · rw [← hidAux]; ring
  ·
    have hc : ∀ k, house (φ (f.coeff k)) ≤ Real.exp B' := by
      intro k
      have h1 := hcoefCore k
      rw [localHeight, Real.log_le_iff_le_exp (by positivity)] at h1
      exact (le_max_right _ _).trans h1
    set x : ℝ := q * Real.exp B' with hx
    have hMulLeM : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hx1 : 1 ≤ x := one_le_mul_of_one_le_of_one_le hMulLeM (Real.one_le_exp hB)
    have hcf : ∀ k, house (submoduleZMod_2.coeff k) ≤ x := by
      intro k
      rw [hFMemIntermediateField, coeff_map]
      calc house (φ (f.coeff k)) ≤ 1 * Real.exp B' := by rw [one_mul]; exact hc k
        _ ≤ x := mul_le_mul_of_nonneg_right hMulLeM (Real.exp_pos _).le
    have hcd : ∀ k, house ((derivative submoduleZMod_2).coeff k) ≤ x := by
      intro k
      rw [coeff_derivative]
      by_cases hk : k + 1 ≤ q
      · have hcast : ((k : F) + 1) = ((k + 1 : ℕ) : F) := by push_cast; ring
        rw [hcast, mul_comm, house_nat_mul]
        have hk' : ((k + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast hk
        calc ((k + 1 : ℕ) : ℝ) * house (submoduleZMod_2.coeff (k + 1)) ≤ q * Real.exp B' :=
              mul_le_mul hk' (by rw [hFMemIntermediateField, coeff_map]; exact hc (k + 1)) (house_nonneg _)
                  (by positivity)
          _ = x := rfl
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
        simp only [house, map_zero, norm_zero]
        linarith
    have logMax_18 : house (φ (resultant f (derivative f) q (q - 1))) ≤
        ((q + (q - 1)).factorial : ℝ) * x ^ (q + (q - 1)) := by
      rw [hmapAux]
      refine houseLeB _ (by positivity) fun σ => ?_
      have hdetAux := Matrix.det_le (abv := absoluteValueAux_5 σ)
          (A := sylvester submoduleZMod_2 (derivative submoduleZMod_2) q (q - 1)) (x := x)
        (abvLeX _ _ _ _ _ (by positivity)
          (fun k => (norm_embedding_le_house _ σ).trans (hcf k))
          (fun k => (norm_embedding_le_house _ σ).trans (hcd k)))
      simpa [absoluteValueAux_5, resultant, nsmul_eq_mul] using hdetAux
    have hpos : 0 < max 1 (house (φ (resultant f (derivative f) q (q - 1)))) := by positivity
    show Real.log (max 1 (house (φ _))) ≤ _
    rw [Real.log_le_iff_le_exp hpos]
    refine max_le ?_ ?_
    · exact Real.one_le_exp (by positivity)
    · exact logMax_18.trans (factorialLeExp_2 q B' hq hB)
end Arithmetic.HomogSquarefreeCond
end
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open MvPolynomial NumberField Arithmetic.modularCard
namespace NumberFieldMvPolyCond_17
variable {F : Type} [Field F]
/-- 改写后证明rangeCoeff恒等式。 -/
theorem rangeCoeffEqSupport (G : MvPolynomial (Fin 2) (𝓞 F)) (x y : 𝓞 F) :
    ((rangeCoeff G x y : 𝓞 F) : F) =
      ∑ m ∈ G.support, (G.coeff m : F) * ((x : F) ^ m 0 * (y : F) ^ m 1) := by
  rw [rangeCoeff, eval_eq']
  simp [Fin.prod_univ_two]
/-- 改写后证明和式恒等式。 -/
theorem addEqQ_2 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) {m : Fin 2 →₀ ℕ} (hm : m ∈ G.support) : m 0 + m 1 = q := by
  have h := hG.degree_eq_sum_deg_support hm
  rw [Finset.sum_subset (Finset.subset_univ _)
    (fun i _ hi => Finsupp.notMem_support_iff.mp hi)] at h
  simpa [Fin.sum_univ_two] using h.symm
/-- 用外延性验证基数的上界。 -/
theorem supportLeTotalDegree {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) : G.support.card ≤ q + 1 := by
  have h := Finset.card_le_card_of_injOn (fun m : Fin 2 →₀ ℕ => m 1) (t := Finset.range (q + 1))
    (fun m hm => by
      have := addEqQ_2 hG hm
      simp only [Finset.coe_range, Set.mem_Iio]
      omega)
    (fun m hm m' hm' hmm => by
      have h1 := addEqQ_2 hG hm
      have h2 := addEqQ_2 hG hm'
      simp only at hmm
      ext i
      fin_cases i <;> simp <;> omega)
  simpa using h
variable [NumberField F]
/-- 改写后证明共轭绝对值的上界。 -/
theorem houseLeExp_2 {c : 𝓞 F} {B : ℝ} (h : localHeight c ≤ B) : house (c : F) ≤ Real.exp B := by
  rw [localHeight, Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))] at h
  exact le_trans (le_max_right _ _) h
/-- 借助单调性证明共轭绝对值的上界。 -/
theorem houseLeExp_7 {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ} (x y : 𝓞 F)
    (hG : G.IsHomogeneous q) (hB : ∀ i, localHeight (G.coeff i) ≤ B) :
    house ((rangeCoeff G x y : 𝓞 F) : F) ≤
      (q + 1) * (Real.exp B * max 1 (max (house (x : F)) (house (y : F))) ^ q) := by
  set M := max 1 (max (house (x : F)) (house (y : F)))
  have hAevalEqRange : house (x : F) ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have toExtAux_19 : house (y : F) ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have htermA : ∀ m ∈ G.support,
      house ((G.coeff m : F) * ((x : F) ^ m 0 * (y : F) ^ m 1)) ≤ Real.exp B * M ^ q := by
    intro m hm
    rw [← NumberFieldMvPolyCond_17.addEqQ_2 hG hm, pow_add]
    refine le_trans (house_mul_le _ _) (mul_le_mul (houseLeExp_2 (hB m)) ?_
      (house_nonneg _) (Real.exp_pos B).le)
    refine le_trans (house_mul_le _ _) (mul_le_mul ?_ ?_ (house_nonneg _) (by positivity))
    · exact le_trans (house_pow _ _).le (pow_le_pow_left₀ (house_nonneg _) hAevalEqRange _)
    · exact le_trans (house_pow _ _).le (pow_le_pow_left₀ (house_nonneg _) toExtAux_19 _)
  rw [rangeCoeffEqSupport]
  refine le_trans (house_sum_le_sum_house _ _) (le_trans (Finset.sum_le_card_nsmul _ _ _ htermA) ?_)
  rw [nsmul_eq_mul]
  gcongr
  exact_mod_cast supportLeTotalDegree hG
/-- 改写后证明对数的上界。 -/
theorem logLeMax_3 (x y : 𝓞 F) :
    Real.log (max 1 (max (house (x : F)) (house (y : F)))) ≤ max (localHeight x) (localHeight y) := by
  rcases le_total (house (x : F)) (house (y : F)) with h | h
  · rw [max_eq_right h]
    exact le_max_right _ _
  · rw [max_eq_left h]
    exact le_max_left _ _
end NumberFieldMvPolyCond_17
open NumberFieldMvPolyCond_17 in
/-- 由线性关系推出该结论。 -/
theorem maxHouse_2 : NumberFieldMvPolyCond_17 := by
  intro F _ _ q G B x y hG hB0 hB
  set M := max 1 (max (house (x : F)) (house (y : F)))
  have hM : 1 ≤ M := le_max_left _ _
  have hq : (1 : ℝ) ≤ q + 1 := by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  have hbig : 1 ≤ (q + 1) * (Real.exp B * M ^ q) :=
    one_le_mul_of_one_le_of_one_le hq
      (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hB0) (one_le_pow₀ hM))
  have hle : max 1 (house ((rangeCoeff G x y : 𝓞 F) : F)) ≤ (q + 1) * (Real.exp B * M ^ q) :=
    max_le hbig (houseLeExp_7 x y hG hB)
  have diffExp := Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_pow] at diffExp
  have hMStrictBound : (q : ℝ) * Real.log M ≤ q * max (localHeight x) (localHeight y) :=
    mul_le_mul_of_nonneg_left (logLeMax_3 x y) (Nat.cast_nonneg q)
  have hvAux : localHeight (rangeCoeff G x y) = Real.log (max 1 (house ((rangeCoeff G x y : 𝓞 F) : F))) := rfl
  linarith
end Arithmetic.HomogSquarefreeCond
end
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open NumberField Module IsDedekindDomain Arithmetic.F
namespace NumberFieldMvPolyCond_23
variable {F : Type} [Field F] [NumberField F]
/-- 取对数定义expBd。 -/
def expBd (v : HeightOneSpectrum (𝓞 F)) : ℝ := Real.log (Ideal.absNorm v.asIdeal : ℝ)
/-- 验证expBd非负。 -/
theorem logNonneg5 (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ expBd v := Real.log_natCast_nonneg _
/-- 由Ideal.span推出所需的T存在。 -/
theorem vMemT {y : 𝓞 F} (hy : y ≠ 0) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 F)), ∀ v, y ∈ v.asIdeal → v ∈ T := by
  have h : (Ideal.span {y} : Ideal (𝓞 F)) ≠ 0 := mt Ideal.span_singleton_eq_bot.1 hy
  exact ⟨(Ideal.finite_factors h).toFinset, fun v hvAux =>
    (Set.Finite.mem_toFinset _).2 (Ideal.dvd_span_singleton.2 hvAux)⟩
open Classical in
/-- 用外延性验证Ideal.span的上界。 -/
theorem idealLeAsIdeal_2 {y : 𝓞 F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (h : ∀ v, y ∈ v.asIdeal → v ∈ T) :
    uniqueFactorizationMonoidAux (Ideal.span {y}) ≤ ∑ v ∈ T, if y ∈ v.asIdeal then expBd v else 0 := by
  have e : ∑ v ∈ T.filter (fun v => y ∈ v.asIdeal), expBd v =
      ∑ P ∈ (T.filter fun v => y ∈ v.asIdeal).image (fun v => v.asIdeal),
          Real.log (Ideal.absNorm P : ℝ) := by
    rw [Finset.sum_image fun v _ w _ e => HeightOneSpectrum.ext e]
    rfl
  rw [← Finset.sum_filter, e, uniqueFactorizationMonoidAux]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun P hP => ?_) fun P _ _ =>
      Real.log_natCast_nonneg _
  rw [Multiset.mem_toFinset] at hP
  have hp := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
  have hy : y ∈ P := Ideal.dvd_span_singleton.1
      (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP)
  exact Finset.mem_image.2 ⟨⟨P, Ideal.isPrime_of_prime hp, hp.ne_zero⟩,
      Finset.mem_filter.2 ⟨h _ hy, hy⟩, rfl⟩
open Classical in
/-- 用外延性验证属于expBd。 -/
theorem expBoundLeLog {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) (T : Finset (HeightOneSpectrum (𝓞 F)))
    {P : HeightOneSpectrum (𝓞 F) → Prop} (h : ∀ v, P v → I ≤ v.asIdeal) :
    ∑ v ∈ T, (if P v then expBd v else 0) ≤ Real.log (Ideal.absNorm I : ℝ) := by
  have h0 : ∀ {J : Ideal (𝓞 F)}, J ≠ ⊥ → Ideal.absNorm J ≠ 0 :=
      fun hJA => mt Ideal.absNorm_eq_zero_iff.1 hJA
  have h1 : ∏ v ∈ T.filter P, v.asIdeal ∣ I :=
    Finset.prod_dvd_of_coprime (fun v _ w _ ne => Ideal.isCoprime_iff_sup_eq.2
      (Ideal.IsMaximal.coprime_of_ne v.isMaximal w.isMaximal fun e => ne (HeightOneSpectrum.ext e)))
      fun v hvAux => Ideal.dvd_iff_le.2 (h v (Finset.mem_filter.1 hvAux).2)
  have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero (h0 hI)) (map_dvd Ideal.absNorm h1)
  rw [map_prod] at h2
  have h3 : ∀ v ∈ T.filter P, (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := fun v _ =>
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (h0 v.ne_bot))
  have h4 : ∑ v ∈ T.filter P, expBd v =
      Real.log (∏ v ∈ T.filter P, (Ideal.absNorm v.asIdeal : ℝ)) := by
    rw [Real.log_prod]
    · rfl
    · exact fun v hvAux => (h3 v hvAux).ne'
  rw [← Finset.sum_filter, h4]
  exact Real.log_le_log (Finset.prod_pos h3) (by exact_mod_cast h2)
/-- 由h.trans_le推出属于v.asIdeal。 -/
theorem rangeCoeffMemAsIdeal (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (x y : 𝓞 F)
    (v : HeightOneSpectrum (𝓞 F))
    (h : v.intValuation (rangeCoeff G x y) < max (v.intValuation x) (v.intValuation y) ^ q) :
    rangeCoeff G x y ∈ v.asIdeal := by
  refine (v.intValuation_lt_one_iff_mem _).1 (h.trans_le (pow_le_one₀ zero_le ?_))
  exact max_le (v.intValuation_le_one x) (v.intValuation_le_one y)
/-- 改写后证明Ideal.span的上界。 -/
theorem idealLeAsIdeal (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (x y : 𝓞 F)
    (v : HeightOneSpectrum (𝓞 F))
    (hvAux : rangeCoeff G x y ∈ v.asIdeal)
    (h : ¬ v.intValuation (rangeCoeff G x y) < max (v.intValuation x) (v.intValuation y) ^ q) :
    Ideal.span {x, y} ≤ v.asIdeal := by
  have h1 := (v.intValuation_lt_one_iff_mem _).2 hvAux
  have hm : max (v.intValuation x) (v.intValuation y) < 1 := by
    refine lt_of_le_of_ne (max_le (v.intValuation_le_one x) (v.intValuation_le_one y)) fun e => h ?_
    rw [e, one_pow]
    exact h1
  rw [Ideal.span_le]
  rintro _ (rfl | rfl)
  exacts [(v.intValuation_lt_one_iff_mem _).1 ((le_max_left _ _).trans_lt hm),
    (v.intValuation_lt_one_iff_mem _).1 ((le_max_right _ _).trans_lt hm)]
open Classical in
/-- 用反证法证明维数恒等式。 -/
theorem finrankEqIntValuation (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (x y : 𝓞 F)
    {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, v.intValuation (rangeCoeff G x y) < max (v.intValuation x) (v.intValuation y) ^ q →
        v ∈ T) :
    finrank ℚ F * heightOneSpectrumIntValuation q G x y = ∑ v ∈ T,
      if v.intValuation (rangeCoeff G x y) < max (v.intValuation x)
          (v.intValuation y) ^ q then expBd v else 0 := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  rw [heightOneSpectrumIntValuation, mul_div_cancel₀ _ hd, finsum_congr fun v => finsum_eq_if]
  refine finsum_eq_sum_of_support_subset _ fun v hvAux => hT v ?_
  by_contra hb
  exact hvAux (ite_eq_right hb)
end NumberFieldMvPolyCond_23
open NumberFieldMvPolyCond_23
/-- 分情形证明该结论。 -/
theorem idealSpan_10 : NumberFieldMvPolyCond_23 := by
  classical
  intro F _ _ q G x y hy h0
  obtain ⟨T, hT⟩ := vMemT h0
  have hJA : (Ideal.span {x, y} : Ideal (𝓞 F)) ≠ ⊥ := fun h => hy (Ideal.span_eq_bot.1 h y (by simp))
  have h1 := idealLeAsIdeal_2 hT
  have h2 := expBoundLeLog hJA T (P := fun v => Ideal.span {x, y} ≤ v.asIdeal) fun _ h => h
  rw [finrankEqIntValuation q G x y fun v h => hT v (rangeCoeffMemAsIdeal q G x y v h)]
  refine h1.trans (le_trans ?_ (add_le_add le_rfl h2))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have w := logNonneg5 v
  by_cases hvAux : rangeCoeff G x y ∈ v.asIdeal
  · rw [ite_eq_left hvAux]
    by_cases hp : v.intValuation (rangeCoeff G x y) < max (v.intValuation x) (v.intValuation y) ^ q
    · rw [ite_eq_left hp]
      split_ifs <;> linarith
    · rw [ite_eq_right hp, ite_eq_left (idealLeAsIdeal q G x y v hvAux hp)]
      linarith
  · rw [ite_eq_right hvAux]
    split_ifs <;> linarith
end Arithmetic.HomogSquarefreeCond
end
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open MvPolynomial NumberField IsDedekindDomain
namespace NumberFieldMvPolyCond_19
/-- 用外延性验证乘积恒等式。 -/
theorem rangeCoeffEq_11 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q)
    (c x y : R) : rangeCoeff G (c * x) (c * y) = c ^ q * rangeCoeff G x y := by
  have hptAux : (![c * x, c * y] : Fin 2 → R) = fun i => c * ![x, y] i := by
    ext i; fin_cases i <;> rfl
  unfold rangeCoeff
  rw [hptAux, eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegAux : ∑ i ∈ d.support, d i = q := by
    have := hG (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegAux]
  ring
/-- 改写后证明v.intValuation的上界。 -/
theorem intValuationIff {F : Type} [Field F] [NumberField F] {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)}
    (hG : G.IsHomogeneous q) {a b a₁ μ : 𝓞 F} (hb : b ≠ 0) (hμ : μ ≠ 0) (h : a₁ * b = μ * a)
    (v : HeightOneSpectrum (𝓞 F)) :
    v.intValuation (rangeCoeff G a₁ μ) < max (v.intValuation a₁) (v.intValuation μ) ^ q ↔
      v.intValuation (rangeCoeff G a b) < max (v.intValuation a) (v.intValuation b) ^ q := by
  have hvalAux : b ^ q * rangeCoeff G a₁ μ = μ ^ q * rangeCoeff G a b := by
    rw [← rangeCoeffEq_11 hG, ← rangeCoeffEq_11 hG, mul_comm b a₁, h, mul_comm b μ]
  have e1 : v.intValuation b ^ q * v.intValuation (rangeCoeff G a₁ μ) =
      v.intValuation μ ^ q * v.intValuation (rangeCoeff G a b) := by
    simpa only [map_mul, map_pow] using congrArg v.intValuation hvalAux
  have e2 : v.intValuation b * max (v.intValuation a₁) (v.intValuation μ) =
      v.intValuation μ * max (v.intValuation a) (v.intValuation b) := by
    rw [← max_mul_mul_left, ← max_mul_mul_left, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
        mul_comm b a₁, h,
      mul_comm b μ]
  have pb : 0 < v.intValuation b ^ q := zero_lt_iff.mpr
      (pow_ne_zero _ (v.intValuation_ne_zero _ hb))
  have hIntValuationEqZeroLtIff : 0 < v.intValuation μ ^ q := zero_lt_iff.mpr
      (pow_ne_zero _ (v.intValuation_ne_zero _ hμ))
  rw [← mul_lt_mul_iff_right₀ pb, e1, ← mul_pow, e2, mul_pow, mul_lt_mul_iff_right₀ hIntValuationEqZeroLtIff]
end NumberFieldMvPolyCond_19
/-- 改写后证明该结论。 -/
theorem unfoldFinsumCongr : NumberFieldMvPolyCond_19 := by
  intro F _ _ q G a b a₁ μ hG hb hμ h
  unfold heightOneSpectrumIntValuation
  congr 1
  refine finsum_congr fun v => ?_
  rw [propext (NumberFieldMvPolyCond_19.intValuationIff hG hb hμ h v)]
end Arithmetic.HomogSquarefreeCond
end
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open MvPolynomial NumberField IsDedekindDomain
namespace ArithCond_166
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明乘积的上界。 -/
theorem intValuationLeMax (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) (x y : 𝓞 F) :
    v.intValuation (x + j * y) ≤ max (v.intValuation x) (v.intValuation y) := by
  refine (Valuation.map_add _ _ _).trans (max_le_max le_rfl ?_)
  rw [map_mul]
  exact mul_le_of_le_one_left' (v.intValuation_le_one _)
/-- 改写后证明乘积恒等式。 -/
theorem maxEq_37 (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) (x y : 𝓞 F) :
    max (v.intValuation (x + j * y)) (v.intValuation y) =
        max (v.intValuation x) (v.intValuation y) := by
  refine le_antisymm (max_le (intValuationLeMax v j x y) (le_max_right _ _))
      (max_le ?_ (le_max_right _ _))
  have h := intValuationLeMax v j (x + j * y) (-y)
  rw [Valuation.map_neg] at h
  simpa using h
end ArithCond_166
open ArithCond_166 in
/-- 化简后证明ArithCond_166。 -/
theorem unfoldMaxEq : ArithCond_166 := by
  intro hS F _ _ q G j x y
  have hvalAux := (hS (𝓞 F) (j : 𝓞 F) G).2.1 x y
  unfold heightOneSpectrumIntValuation
  simp only [hvalAux, maxEq_37]
end Arithmetic.HomogSquarefreeCond
end
end

/- P.M47699 -/
/- 研究维特坐标多项式的求值及平移。 -/
section
section
noncomputable section
namespace Arithmetic.V
open APF APF.PPM.WCP MvPolynomial NumberField Module AbcStatement
open Arithmetic.submoduleMatrix.Core (BinGauss)
/-- 由eval₂Hom构造evalAt。 -/
def evalAt {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) : MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim c x)
/-- 取evalOver为a.eval₂ (evalAt c x) Θ。 -/
def evalOver {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S := a.eval₂ (evalAt c x) Θ
/-- 要求求值为零。 -/
def AevalCond_2 {γ S : Type} [CommRing S] (I : Ideal (MvPolynomial γ ℤ)) (c : γ → S) : Prop :=
  ∀ g ∈ I, aeval c g = 0
/-- 要求所需的H存在。 -/
def MvPolyAevalCond_2 {σ F : Type} [Field F] [NumberField F] (e : ℕ) (r : ℝ) (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ r) ∧ eval t H = 0
/-- 以求和定义infinitePlaceMult_2。 -/
def infinitePlaceMult_2 {F φ : Type} [Field F] [NumberField F] (β : φ → F) (a : InfinitePlace F → φ)
    (b : FinitePlace F → φ) :
    ℝ := -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) + ∑ᶠ w : FinitePlace F,
        Real.log (w (β (b w))))
/-- 汇集D、W等数据。 -/
structure UniformlyEncardCond (γ ι ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  z : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  β : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  monic : W.Monic
namespace UniformlyEncardCond
variable {γ σ ν ζ φ : Type} (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ)
/-- 要求evalOver非零。 -/
def CharZeroMvPolyCond_2 (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∀ (S : Type) [Field S] (c : γ → S) (x : σ ⊕ ν → S) (Θ : S),
  AevalCond_2 I c → evalAt c x 𝒜.D ≠ 0 → evalOver c x Θ 𝒜.W = 0 →
      evalOver c x Θ (Polynomial.derivative 𝒜.W) ≠ 0
/-- 要求ev恒等式。 -/
def FpDual (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (ResGeo.PFC p)) (f : φ)
    (Q₀ : psIdl (ResGeo.PFC p) fun _ : σ => n) (R : psIdl (ResGeo.PFC p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (ResGeo.PFC p) S] (x : Pt p (σ ⊕ ν) S)
      (Θ β : WittVector p S)
    (Z : Pt p ζ S), let c' := fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c g)
    (evalAt c' x 𝒜.D).coeff 0 ≠ 0 → evalOver c' x Θ 𝒜.W = 0 →
    (∀ i, evalAt c' x 𝒜.D * Z i = evalOver c' x Θ (𝒜.z f i)) → evalAt c' x 𝒜.D * β =
        evalOver c' x Θ (𝒜.β f) →
    ev (ResGeo.PFC p) _ (fun l => x (.inl l)) Q₀ =
        β.coeff 0 ^ p ^ (n - 1) * ev (ResGeo.PFC p) _ Z R
/-- 要求所需的m存在。 -/
def AlgebraMapRedCond (I : Ideal (MvPolynomial γ ℤ)) (n k e : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : γ → WittVector p (ResGeo.PFC p), AevalCond_2 I c →
    ∃ (m : ℕ) (Q A : Fin m → psIdl (ResGeo.PFC p) fun _ : σ => n)
        (R : Fin m → φ → psIdl (ResGeo.PFC p) fun _ : ζ => n)
      (h : MvPolynomial σ (ResGeo.PFC p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ grpOver p _ _ h = ∑ i,
          A i * Q i ∧
      ∀ i, A i ∈ smDep p _ _ 1 k ∧ ∀ f, R i f ∈ smDep p _ _ 1 k ∧ 𝒜.FpDual p n c f (Q i) (R i f)
end UniformlyEncardCond
/-- 要求IsUnit等条件同时成立。 -/
def AevalCondIsUnitCond {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S), AevalCond_2 I c →
    IsUnit (evalAt c T 𝓜.dl) → evalOver c T Θ 𝓜.W = 0 →
        (∀ f, evalAt c T 𝓜.dl * v f = evalOver c T Θ (𝓜.el f)) →
    IsUnit (evalOver c T Θ (Polynomial.derivative 𝓜.W)) ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.primrecGtUnpair2 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, evalAt c (𝓜.arg v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * evalAt c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) * evalAt c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      v (𝓜.primrecGtUnpair2 β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.primrecGtUnpair2 (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))
/-- 要求所需的a存在。 -/
def AevalCondIsUnitCond_2 {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∃ a a' b e : Φ, ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S),
      AevalCond_2 I c →
    IsUnit (evalAt c T 𝓜.dl) → evalOver c T Θ 𝓜.W = 0 →
        (∀ f, evalAt c T 𝓜.dl * v f = evalOver c T Θ (𝓜.el f)) →
    v a - v a' = Θ ∧ v b * evalAt c T 𝓜.dl = 1 ∧
        v e * evalOver c T Θ (Polynomial.derivative 𝓜.W) = 1
end Arithmetic.V
end
end
end

/- P.M14641 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.FinitePlaceCore
open APF APF.PPM.WCP NumberField Module AbcStatement Height
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Arithmetic.submoduleMatrix.SubgroupCoreCondCond (GenFrRootJacData)
/-- 汇集frame、top等数据。 -/
structure FrameTopSideSideData (Φ B : Type) (s : ℕ) where
  frame : B
  top : Φ
  side : Bool
  e : Fin s → ℤ
  ε : ℕ
  N : ℕ
/-- 由Option构造TowerConstsAux。 -/
abbrev TowerConstsAux (Φ : Type) (s : ℕ) : Type := Option Φ ⊕ Option (Fin s) ⊕ Fin s
namespace FrameTopSideSideData
variable {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) (κ : FrameTopSideSideData Φ B s)
/-- 逐点定义coordinateMap。 -/
def coordinateMap {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : TowerConstsAux Φ s → S :=
  Sum.elim (fun o => o.elim 1 v * v (𝓜.inv κ.top))
    (Sum.elim (fun o => o.elim (u κ.side : S) fun i =>
        v (𝓜.fr κ.frame i) * (u κ.side ^ (-κ.e i) : Sˣ))
      fun i => v (𝓜.inv (𝓜.fr κ.frame i)) * (u κ.side ^ (κ.e i + κ.ε) : Sˣ))
/-- 用幂运算定义mvP4。 -/
def mvP4 (l D : ℕ) {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : S :=
  v (𝓜.primrecGtUnpair2 κ.frame) ^ l * v κ.top ^ D * ((u κ.side)⁻¹ ^ κ.N : Sˣ)
/-- 要求ev恒等式。 -/
def FpDual (l D : ℕ) (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (ResGeo.PFC p))
    (Q : psIdl (ResGeo.PFC p) fun _ : Fin s => n)
    (R : psIdl (ResGeo.PFC p) fun _ : TowerConstsAux Φ s => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (ResGeo.PFC p) S] (T : Pt p (Fin s) S) (Θ : WittVector p S)
      (v : Pt p Φ S)
    (u : Bool → (WittVector p S)ˣ), let c' := fun g =>
                                          WittVector.map (algebraMap (ResGeo.PFC p) S) (c g)
    IsUnit (evalAt c' T 𝓜.dl) → evalOver c' T Θ 𝓜.W = 0 →
    (∀ f, evalAt c' T 𝓜.dl * v f = evalOver c' T Θ (𝓜.el f)) →
    ev (ResGeo.PFC p) _ T Q =
      (κ.mvP4 𝓜 l D v u).coeff 0 ^ p ^ (n - 1) * ev (ResGeo.PFC p) _ (κ.coordinateMap 𝓜 v u) R
end FrameTopSideSideData
/-- 要求Function.support等条件同时成立。 -/
def NumberFieldInfinitePlaceCond_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (Φ : Type) [Fintype Φ] (v : Φ → F)
  (a : InfinitePlace F → Φ) (b : FinitePlace F → Φ),
  (Function.support fun w : FinitePlace F => Real.posLog (w (v (b w)))).Finite ∧
    ∑ w : InfinitePlace F, w.mult * Real.posLog (w (v (a w))) + ∑ᶠ w : FinitePlace F,
        Real.posLog (w (v (b w))) ≤
      ∑ f, logHeight₁ (v f)
/-- 要求绝对范数的上界。 -/
def NumberFieldFinitePlaceCond_10 : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F),
  2 ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧
    ∀ x : F, x ≠ 0 → ∃ e : ℤ, w x = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ (-e)
/-- 要求所需的u存在。 -/
def NumberFieldFinitePlaceCond_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ)
    (A : ℕ), 0 < A →
  (Function.support n).Finite → (∀ w, n w = 0 ∨
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : ℕ) (S : Finset (FinitePlace F)), u ≠ 0 ∧ Real.log u ≤ 2 * ∑ᶠ w, n w ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ finrank ℚ F * (2 * (∑ᶠ w, n w) / A + Real.log |(discr F : ℝ)|)
/-- 要求ht的上界。 -/
def NumberFieldLogCond_9 : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ), m ≠ 0 →
  ht (m : F) ≤ Real.log m ∧ ht (m : F)⁻¹ ≤ Real.log m
end Arithmetic.V.FinitePlaceCore
end
end
section
noncomputable section
namespace Arithmetic.V.FinitePlaceCore
open NumberField Height
/-- 分情形证明Function.support。 -/
theorem supportGtPosLog_2 {F : Type} [Field F] [NumberField F] (x : F) :
    (Function.support fun w : FinitePlace F => Real.posLog (w x)).Finite := by
  by_cases hx : x = 0
  · simp [hx]
  · refine Set.Finite.subset (s := Function.mulSupport fun w : FinitePlace F => w x)
      (FinitePlace.hasFiniteMulSupport hx) fun w hw => ?_
    rw [Function.mem_support] at hw
    rw [Function.mem_mulSupport]
    intro h1
    exact hw (by rw [h1, Real.posLog_one])
/-- 由single_le_sum推出Real.posLog的上界。 -/
theorem posLogBound {Φ : Type} [Fintype Φ] (r : Φ → ℝ) (f : Φ) :
    Real.posLog (r f) ≤ ∑ g, Real.posLog (r g) :=
  Finset.single_le_sum (fun _ _ => Real.posLog_nonneg) (Finset.mem_univ f)
/-- 改写后证明该结论。 -/
theorem supportFinitePlace : NumberFieldInfinitePlaceCond_4 := by
  intro F _ _ Φ _ v a b
  classical
  have hfin : ∀ f, (Function.support fun w : FinitePlace F => Real.posLog (w (v f))).Finite :=
    fun f => supportGtPosLog_2 (v f)
  have hTfin : (⋃ f, Function.support fun w : FinitePlace F => Real.posLog (w (v f))).Finite :=
    Set.finite_iUnion hfin
  have hsub : (Function.support fun w : FinitePlace F => Real.posLog (w (v (b w)))) ⊆
      ⋃ f, Function.support fun w : FinitePlace F => Real.posLog (w (v f)) :=
    fun w hw => Set.mem_iUnion.2 ⟨b w, hw⟩
  have hs : (⋃ f, Function.support fun w : FinitePlace F => Real.posLog (w (v f))) ⊆
      (hTfin.toFinset : Set (FinitePlace F)) := by
    rw [Set.Finite.coe_toFinset]
  refine ⟨hTfin.subset hsub, ?_⟩
  have hh : ∀ f, logHeight₁ (v f) = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (v f)) +
      ∑ w ∈ hTfin.toFinset, Real.posLog (w (v f)) := by
    intro f
    rw [NumberField.logHeight₁_eq, finsum_eq_finsetSum_of_support_subset _
      ((Set.subset_iUnion (fun f => Function.support fun w : FinitePlace F => Real.posLog (w (v f)))
          f).trans hs)]
  rw [finsum_eq_finsetSum_of_support_subset _ (hsub.trans hs), Finset.sum_congr rfl fun f _ => hh f,
    Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (posLogBound (fun g => w (v g)) (a w))
        (Nat.cast_nonneg _)
  · rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun w _ => posLogBound (fun g => w (v g)) (b w)
end Arithmetic.V.FinitePlaceCore
end
end
section
noncomputable section
namespace Arithmetic.V.FinitePlaceCore
open NumberField Module
/-- 改写后证明对数高度的上界。 -/
theorem heightLeFinrank_2 (F : Type) [Field F] [NumberField F] (m : ℕ) (hm : m ≠ 0) :
    Height.logHeight₁ (m : F) ≤ finrank ℚ F * Real.log m := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  rw [NumberField.logHeight₁_eq]
  have hfin : ∑ᶠ w : FinitePlace F, Real.posLog (w (m : F)) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun w => ?_
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg w _)]
    exact IsNonarchimedean.apply_natCast_le_one (f := ⇑w) (by simp) (map_one w)
      (fun x y => map_add_le_max w x y)
  have hinf : ∀ w : InfinitePlace F, Real.posLog (w (m : F)) = Real.log m := fun w => by
    rw [InfinitePlace.map_natCast, Real.posLog_eq_log (by rwa [abs_of_nonneg (Nat.cast_nonneg m)])]
  simp only [hinf, hfin, add_zero, ← Finset.sum_mul]
  rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
/-- 由线性关系推出NumberFieldLogCond_9。 -/
theorem finrankFinrankPos_6 : NumberFieldLogCond_9 := by
  intro F _ _ m hm
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := heightLeFinrank_2 F m hm
  refine ⟨?_, ?_⟩ <;> simp only [AbcStatement.ht, Height.logHeight₁_inv] <;> rw [div_le_iff₀ hd] <;>
      linarith
end Arithmetic.V.FinitePlaceCore
end
end
end

/- P.M10357 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.TaylorExpansionCore
open APF APF.PPM.WCP MvPolynomial Arithmetic.V.FinitePlaceCore
open Arithmetic.submoduleMatrix.Core (BinGauss rowAux)
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier BallEtaleSizedIteratesData)
/-- 要求IsUnit等条件同时成立。 -/
def IsPointAux {γ Φ B S : Type} {s : ℕ} [CommRing S] (𝓜 : BinGauss γ s Φ B) (c : γ → S) (T : Fin s → S)
    (Θ : S) (v : Φ → S) :
    Prop := IsUnit (evalAt c T 𝓜.dl) ∧ evalOver c T Θ 𝓜.W = 0 ∧ ∀ f, evalAt c T 𝓜.dl * v f =
        evalOver c T Θ (𝓜.el f)
/-- 要求所需的η存在。 -/
def PrimeMvPolyCond : Prop := ∀ (p : ℕ) [Fact p.Prime] (S ν κ : Type) [CommRing S] [Fintype ν]
    [Fintype κ] [DecidableEq κ]
  (Φ : WVD.MulSubgroups S) (m c t : ℕ) (N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)), Monotone Φ.F →
  (∀ i a, WVD.AnalyticAtH Φ c m ((N i).coeff a)) →
  (∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l)) →
    ∃ η : Pt p ν (psIdl S fun _ : κ => m + 1), ∀ i, ∀ j ≤ m,
      (η i).coeff j ∈ smDep3 p _ S 1 ((p : ℝ) ^ j / p ^ m) ∧
      (∀ J, ((η i).coeff j).coeff J ∈ Φ.F (2 * c * ∑ k, (domDeg p J k : ℤ))) ∧
      (η i - eval₂ (WittVector.map C) (Sum.elim η (aevalId p _ S)) (N i)).coeff j ∈ smDep3 p _ S 1 t
/-- 要求所需的θ'存在。 -/
def PolyMonicCond_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [CharP A p] (n : ℕ)
  (g : Polynomial (WittVector p A)) (θ : WittVector p A), 0 < n → rowAux n (g.eval θ) 0 →
  IsUnit (((Polynomial.derivative g).eval θ).coeff 0) → ∃ θ', g.eval θ' = 0 ∧ rowAux n θ' θ
/-- 要求所需的R'存在。 -/
def PrimeCharPCond_8 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K ζ : Type) [Field K] [CharP K p] [Fintype ζ]
    (n k : ℕ)
  (R : MatCoeffCarrier K n ζ), 0 < n → R ∈ smDep p _ K 1 k → ∃ R' : MatCoeffCarrier K n (Option ζ),
      R' ∈ smDep2 p _ K 1 (n * k : ℕ) ∧
    ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : Pt p ζ S),
      ev K _ (fun o : Option ζ => o.elim 1 y * x) R' =
          (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R
/-- 要求PrimeCharPCond_8。 -/
def ArithTaylorExpansionCond : Prop := BallEtaleSizedIteratesData → PrimeCharPCond_8
end Arithmetic.V.TaylorExpansionCore
end
end
section
noncomputable section
namespace Arithmetic.V.TaylorExpansionCore.ToAlgHomApplyCoeToAlgHom
open APF.PPM.WCP MvPolynomial
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
section weights
/-- 取depAux_2为(p : ℤ) ^ v.1.2。 -/
def depAux_2 (p : ℕ) {ι : Type} {dep : ι → ℕ} (v : inrE dep) : ℤ := (p : ℤ) ^ v.1.2
/-- 整理多项式得乘积恒等式。 -/
theorem finsuppEq_19 {σ : Type} (γ : ℤ) (w : σ → ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => γ * w v) a = γ * Finsupp.weight w a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring
variable {p : ℕ} [Fact p.Prime]
/-- 改写后证明Finsupp.weight非负。 -/
theorem finsuppNonneg {ι : Type} {dep : ι → ℕ} (a : ProjH dep) :
    0 ≤ Finsupp.weight (depAux_2 p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonneg fun v _ => by simp only [depAux_2, nsmul_eq_mul]; positivity
/-- 由多项式不等式推出Finsupp.weight至少为一。 -/
theorem oneLeFinsupp {ι : Type} {dep : ι → ℕ} {a : ProjH dep} (ha : a ≠ 0) :
    1 ≤ Finsupp.weight (depAux_2 p) a := by
  obtain ⟨v, hmem⟩ := Finsupp.support_nonempty_iff.2 ha
  have hvAux := Finsupp.mem_support_iff.1 hmem
  rw [Finsupp.weight_apply, Finsupp.sum]
  have hnn : ∀ w ∈ a.support, 0 ≤ a w • depAux_2 p w := fun w _ => by
    simp only [depAux_2, nsmul_eq_mul]; positivity
  refine le_trans ?_ (Finset.single_le_sum hnn hmem)
  simp only [depAux_2, nsmul_eq_mul]
  have h1 : (1 : ℤ) ≤ a v := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hvAux
  have h2 : (1 : ℤ) ≤ (p : ℤ) ^ v.1.2 :=
      one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  nlinarith
/-- 用归纳法证明幂恒等式。 -/
theorem powEqFinsupp {ι : Type} {n : ℕ} (hn : 0 < n) (a : ProjH fun _ : ι => n) :
    idlEqP p 1 a * (p : ℝ) ^ (n - 1) = (Finsupp.weight (depAux_2 p) a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = p * p ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  induction a using Finsupp.induction_linear with
  | zero => simp [idlEqP]
  | add a b ha hb => rw [mLeAdd, add_mul, ha, hb, map_add, Int.cast_add]
  | single v k =>
    rw [idlEqP, Finsupp.weight_single, Finsupp.weight_single]
    simp only [Pi.one_apply, one_mul, natBd, depAux_2, nsmul_eq_mul]
    push_cast
    rw [hpn, pow_succ]
    field_simp
/-- 改写后证明Finsupp.weight的上界。 -/
theorem finsuppLePow {ι : Type} {n : ℕ} (hn : 0 < n) {a : ProjH fun _ : ι => n} {c : ℕ}
    (h : idlEqP p 1 a ≤ c) : Finsupp.weight (depAux_2 p) a ≤ c * (p : ℤ) ^ (n - 1) := by
  have h1 := powEqFinsupp (p := p) hn a
  have hp : (0 : ℝ) ≤ (p : ℝ) ^ (n - 1) := by positivity
  have h2 : (Finsupp.weight (depAux_2 p) a : ℝ) ≤ (c : ℝ) * (p : ℝ) ^ (n - 1) := by
    rw [← h1]; exact mul_le_mul_of_nonneg_right h hp
  exact_mod_cast h2
/-- 改写后证明idlEqP的上界。 -/
theorem cBound_3 {ι : Type} {n : ℕ} (hn : 0 < n) {a : ProjH fun _ : ι => n} {c : ℕ}
    (h : Finsupp.weight (depAux_2 p) a ≤ c * (p : ℤ) ^ (n - 1)) : idlEqP p 1 a ≤ c := by
  have h1 := powEqFinsupp (p := p) hn a
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) := by have := (Fact.out : p.Prime).pos; positivity
  have h2 : (Finsupp.weight (depAux_2 p) a : ℝ) ≤ (c : ℝ) * (p : ℝ) ^ (n - 1) := by
    exact_mod_cast h
  rw [← h1] at h2
  exact le_of_mul_le_mul_right h2 hp
/-- 由depIffSupp.2推出属于smDep。 -/
theorem fMemSubmDep {K : Type} [Field K] {ι : Type} {n : ℕ} (hn : 0 < n)
    {f : MatCoeffCarrier K n ι} {x : ℤ}
    {c : ℕ} (hf : f ∈ (WVD.mvP14 K (depAux_2 p)).F x) (hx : x ≤ c * (p : ℤ) ^ (n - 1)) :
    f ∈ smDep p _ K 1 c :=
  depIffSupp.2 fun a ha => cBound_3 hn ((WVD.mvPIffSupp.1 hf a ha).trans hx)
end weights
section mvPolyAux_29
variable {σ τ : Type} (K : Type) [CommRing K] (wz : τ → ℤ) (ws : σ → ℤ)
/-- 逐点定义mvPolyAux_29。 -/
def mvPolyAux_29 : WVD.MulSubgroups (MvPolynomial σ (MvPolynomial τ K)) where
  F x :=
    { carrier := {f | ∀ b, f.coeff b ∈ (WVD.mvP14 K wz).F (x - Finsupp.weight ws b)}
      zero_mem' := by
        intro b
        have h0 : (0 : MvPolynomial σ (MvPolynomial τ K)).coeff b = 0 := rfl
        rw [h0]
        exact zero_mem _, add_mem' := by
        intro f g hf hg b
        rw [MvPolynomial.coeff_add]
        exact add_mem (hf b) (hg b)
      neg_mem' := by
        intro f hf b
        rw [coeff_neg]
        exact neg_mem (hf b) }
  one := by
    intro b
    classical
    rw [coeff_one]
    split_ifs with h
    · rw [← h, map_zero, sub_zero]
      exact (WVD.mvP14 K wz).one
    · exact zero_mem _
  mul := by
    intro x y f g hf hg b
    classical
    rw [coeff_mul]
    refine sum_mem fun c hc => ?_
    have e : x + y - Finsupp.weight ws b =
        (x - Finsupp.weight ws c.1) + (y - Finsupp.weight ws c.2) := by
      have hb : c.1 + c.2 = b := Finset.HasAntidiagonal.mem_antidiagonal.1 hc
      rw [← hb, map_add]
      ring
    rw [e]
    exact (WVD.mvP14 K wz).mul (hf c.1) (hg c.2)
variable {K wz ws}
/-- 由hxy推出Monotone。 -/
theorem monotoneMvPoly_2 : Monotone (mvPolyAux_29 K wz ws).F := by
  intro x y hxy f hf b
  exact WVD.monotoneMvP wz (sub_le_sub_right hxy _) (hf b)
/-- 改写后证明属于mvPolyAux_29。 -/
theorem mvPolyMembership_4 {x : ℤ} {a : MvPolynomial τ K} (ha : a ∈ (WVD.mvP14 K wz).F x) :
    (C a : MvPolynomial σ (MvPolynomial τ K)) ∈ (mvPolyAux_29 K wz ws).F x := by
  intro b
  classical
  rw [coeff_C]
  split_ifs with h
  · rw [← h, map_zero, sub_zero]
    exact ha
  · exact zero_mem _
/-- 改写后证明属于mvPolyAux_29。 -/
theorem mvPolyMembership_3 (v : σ) : (X v : MvPolynomial σ (MvPolynomial τ K)) ∈ (mvPolyAux_29 K wz ws).F
    (ws v) := by
  intro b
  classical
  rw [coeff_X']
  split_ifs with h
  · rw [← h, Finsupp.weight_single, one_smul, sub_self]
    exact (WVD.mvP14 K wz).one
  · exact zero_mem _
end mvPolyAux_29
section taylor
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
/-- 改写后证明ev恒等式。 -/
theorem depEq_5 {ι σ : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (x : Pt p ι B)
    (R : psIdl K dep) : ev K dep (Pt.map (C : B →+* MvPolynomial σ B) x) R = C (ev K dep x R) := by
  have h := sfE (IsScalarTower.toAlgHom K B (MvPolynomial σ B)) x R
  rw [IsScalarTower.coe_toAlgHom, algebraMap_eq, IsScalarTower.toAlgHom_apply, algebraMap_eq] at h
  exact h.symm
/-- 化简后证明ev恒等式。 -/
theorem depEqMonomial {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B]
    (I : ProjH dep) :
    ev K dep (aevalId p dep B) (monomial I (1 : K)) = monomial I 1 := by
  have h := depEqQ (p := p) (K := B) (dep := dep) (monomial I (1 : B))
  simp only [ev, aeval_monomial, map_one, one_mul] at h ⊢
  exact h
/-- 改写后证明系数恒等式。 -/
theorem dep17 {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B]
    (x : Pt p ι B)
    (R : psIdl K dep) (I : ProjH dep) :
    (ev K dep (Pt.map (C : B →+* psIdl B dep) x + aevalId p dep B) R).coeff I = ev K dep x (D p K I R) := by
  classical
  rw [eval10 (Pt.map C x) (aevalId p dep B) R (s := insert I (isRelBind p dep K R).support)
      (Finset.subset_insert _ _),
    coeff_sum, Finset.sum_eq_single I]
  · rw [depEq_5, depEqMonomial, coeff_C_mul, coeff_monomial, if_pos rfl, mul_one]
  · intro J _ hJA
    rw [depEq_5, depEqMonomial, coeff_C_mul, coeff_monomial, if_neg hJA, mul_zero]
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h
/-- 分情形证明WVD.AnalyticAtH。 -/
theorem univGt {ι : Type} {dep : ι → ℕ} {R : Type} [CommRing R] (Φ : WVD.MulSubgroups (psIdl R dep))
    {γ : ℤ} (l : ι)
    (m : ℕ) (h : ∀ v : inrE dep, v.1.1 = l → X v ∈ Φ.F (γ * (p : ℤ) ^ v.1.2)) :
    WVD.AnalyticAtH Φ γ m (aevalId p dep R l) := by
  intro j _
  by_cases hj : j < dep l
  · have hc : (aevalId p dep R l).coeff j = X ⟨(l, j), hj⟩ := by simp [aevalId, hj]
    rw [hc]
    exact h ⟨(l, j), hj⟩ rfl
  · have hc : (aevalId p dep R l).coeff j = 0 := by simp [aevalId, hj]
    rw [hc]
    exact zero_mem _
/-- 改写后证明属于Φ.F。 -/
theorem depMemFinsupp {ι S : Type} {n : ℕ} [CommRing S] [Algebra K S] (Φ : WVD.MulSubgroups S)
    (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : Pt p ι S} {γ : ℤ}
    (hz : ∀ l, WVD.AnalyticAtH Φ γ (n - 1) (z l))
    (a : ProjH fun _ : ι => n) :
    ev K _ z (monomial a (1 : K)) ∈ Φ.F (γ * Finsupp.weight (depAux_2 p) a) := by
  unfold ev
  refine Φ.mvPLeSupp hm hK (fun v => γ * depAux_2 p v) _ _ _
    (fun v _ => hz v.1.1 v.1.2 (Nat.le_sub_one_of_lt v.2)) ?_
  intro b hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb), finsuppEq_19]
end taylor
end Arithmetic.V.TaylorExpansionCore.ToAlgHomApplyCoeToAlgHom
end
end
section
noncomputable section
namespace Arithmetic.V.TaylorExpansionCore
namespace PolyMonicCond_2
open Arithmetic.submoduleMatrix.Core (rowAux)
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]
/-- 用外延性验证rowAux的等价刻画。 -/
theorem addIffWittVector {n : ℕ} {a b : WittVector p A} :
    rowAux n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    exact TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]; exact h i i.isLt
  · intro h i hi
    have := congrArg (fun x => TruncatedWittVector.coeff ⟨i, hi⟩ x) h
    simpa only [WittVector.coeff_truncate] using this
/-- 改写后证明rowAux。 -/
theorem evalAux_17 (f : Polynomial (WittVector p A)) {m : ℕ} {a b : WittVector p A} (h : rowAux m a b) :
    rowAux m (f.eval a) (f.eval b) := by
  rw [addIffWittVector] at h ⊢
  rw [← Polynomial.eval₂_hom, ← Polynomial.eval₂_hom, h]
/-- 用归纳法证明幂恒等式。 -/
theorem wittVectorEq_16 (j : ℕ) (u w : WittVector p A) :
    (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (u + w) =
      (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] u +
        (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] w := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih, map_add]
/-- 用归纳法证明系数恒等式。 -/
theorem wittVectorEqCoeff_14 [CharP A p] (j : ℕ) (d : WittVector p A) :
    ((⇑(WittVector.frobenius (p := p) (R := A)))^[j] d).coeff 0 = d.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul,
                   pow_succ]
/-- 整理多项式得所需的k存在。 -/
theorem existsWittVectorEval (g : Polynomial (WittVector p A)) (j : ℕ)
    (θ t : WittVector p A)
    (h0 : ∀ i < j, (g.eval θ).coeff i = 0) : ∃ k : WittVector p A,
    g.eval (θ + (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t) =
      (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] ((g.eval θ).shift j +
        t * (⇑(WittVector.frobenius (p := p) (R := A)))^[j] ((Polynomial.derivative g).eval θ) +
        t * (⇑(WittVector.frobenius (p := p) (R := A)))^[j]
          ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[j] k) := by
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion g θ
      ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t)
  refine ⟨k, ?_⟩
  rw [hk, wittVectorEq_16, wittVectorEq_16,
      ← WittVector.eq_iterate_verschiebung h0,
    ← WittVector.iterate_verschiebung_mul_left, ← WittVector.iterate_verschiebung_mul_left,
    ← WittVector.iterate_verschiebung_mul_left]
  ring
/-- 用幂运算定义polyE2。 -/
def polyE2 (g : Polynomial (WittVector p A)) (j : ℕ) (θ : WittVector p A) : WittVector p A :=
  θ + (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (WittVector.teichmuller p
    (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j))
/-- 由整数约束推出rowAux等条件同时成立。 -/
theorem evalPolyEq [CharP A p] (g : Polynomial (WittVector p A)) {j : ℕ} (hj : 0 < j)
    {θ : WittVector p A}
    (h0 : rowAux j (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) :
    rowAux (j + 1) (g.eval (polyE2 g j θ)) 0 ∧ rowAux j (polyE2 g j θ) θ := by
  have h0Aux : ∀ i < j, (g.eval θ).coeff i = 0 := fun i hi => (h0 i hi).trans (by simp)
  obtain ⟨k, hk⟩ := existsWittVectorEval g j θ (WittVector.teichmuller p
    (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j)) h0Aux
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [polyE2, hk, WittVector.zero_coeff]
    rcases Nat.lt_or_ge i j with hij | hij
    · exact WittVector.iterate_verschiebung_coeff_eq_zero _ hij
    · obtain rfl : i = j := by omega
      have hc := WittVector.iterate_verschiebung_coeff (p := p) (R := A) ((g.eval θ).shift i +
        WittVector.teichmuller p (-(g.eval θ).coeff i *
          Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i] ((Polynomial.derivative g).eval θ) +
        WittVector.teichmuller p (-(g.eval θ).coeff i *
          Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i]
            ((⇑(WittVector.verschiebung (p := p) (R := A)))^[i] (WittVector.teichmuller p
              (-(g.eval θ).coeff i * Ring.inverse
                  (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i))) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i] k) i 0
      rw [zero_add] at hc
      rw [hc, WittVector.add_coeff_zero, WittVector.add_coeff_zero, WittVector.mul_coeff_zero,
        WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, WittVector.shift_coeff, add_zero,
        WittVector.teichmuller_coeff_zero, wittVectorEqCoeff_14,
            wittVectorEqCoeff_14,
        WittVector.iterate_verschiebung_coeff_eq_zero _ hj,
            zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero),
        mul_zero, zero_mul, add_zero, mul_assoc, ← mul_pow, Ring.inverse_mul_cancel _ hu, one_pow]
      ring
  · have hz : rowAux j ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (WittVector.teichmuller p
        (-(g.eval θ).coeff j * Ring.inverse
            (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j))) 0 :=
      fun i hi => by rw [WittVector.iterate_verschiebung_coeff_eq_zero _ hi, WittVector.zero_coeff]
    rw [addIffWittVector] at hz ⊢
    rw [polyE2, map_add, hz, map_zero, add_zero]
/-- 定义isHomEqMat的取值规则。 -/
def isHomEqMat (g : Polynomial (WittVector p A)) (n : ℕ) (θ : WittVector p A) : ℕ → WittVector p A
  | 0 => θ
  | k + 1 => polyE2 g (n + k) (isHomEqMat g n θ k)
/-- 用归纳法证明rowAux等条件同时成立。 -/
theorem evalEqPoly_2 [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ} (hn : 0 < n)
    {θ : WittVector p A}
    (h0 : rowAux n (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) (k : ℕ) :
    rowAux (n + k) (g.eval (isHomEqMat g n θ k)) 0 ∧ rowAux n (isHomEqMat g n θ k) θ ∧
      ((Polynomial.derivative g).eval (isHomEqMat g n θ k)).coeff 0 =
          ((Polynomial.derivative g).eval θ).coeff 0 := by
  induction k with
  | zero => exact ⟨h0, fun _ _ => rfl, rfl⟩
  | succ k ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    obtain ⟨s1, s2⟩ := evalPolyEq g (j := n + k) (by omega) ih1 (ih3 ▸ hu)
    refine ⟨by rw [← add_assoc]; exact s1, fun i hi => (s2 i (by omega)).trans (ih2 i hi), ?_⟩
    rw [← ih3]
    exact evalAux_17 (Polynomial.derivative g) (fun i hi => s2 i (by omega)) 0 Nat.one_pos
/-- 用归纳法证明rowAux。 -/
theorem leInductionBase [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ} (hn : 0 < n)
    {θ : WittVector p A}
    (h0 : rowAux n (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) {k l : ℕ}
    (existsDenCast : k ≤ l) : rowAux (n + k) (isHomEqMat g n θ l) (isHomEqMat g n θ k) := by
  induction l, existsDenCast using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ l existsDenCast ih =>
    have s := (evalPolyEq g (j := n + l) (by omega) (evalEqPoly_2 g hn h0 hu l).1
      ((evalEqPoly_2 g hn h0 hu l).2.2 ▸ hu)).2
    exact fun i hi => (s i (by omega)).trans (ih i hi)
/-- 用外延性验证PolyMonicCond_2。 -/
theorem natDegreeAux : Arithmetic.V.TaylorExpansionCore.PolyMonicCond_2 := by
  intro p _ A _ _ n g θ hn h0 hu
  refine ⟨WittVector.mk p fun i => (isHomEqMat g n θ (i + 1)).coeff i, ?_, fun i hi => ?_⟩
  · have hθ : ∀ m, rowAux (m + 1) (WittVector.mk p fun i => (isHomEqMat g n θ (i + 1)).coeff i)
        (isHomEqMat g n θ (m + 1)) :=
      fun m i hi => ((leInductionBase g hn h0 hu (k := i + 1) (l := m + 1) (by omega)) i
          (by omega)).symm
    refine WittVector.ext fun i => ?_
    rw [evalAux_17 g (hθ i) i (Nat.lt_succ_self i), (evalEqPoly_2 g hn h0 hu (i + 1)).1 i (by omega)]
  · exact (evalEqPoly_2 g hn h0 hu (i + 1)).2.1 i hi
end PolyMonicCond_2
end Arithmetic.V.TaylorExpansionCore
end
end
section
noncomputable section
namespace Arithmetic.V.TaylorExpansionCore
open APF APF.PPM.WCP MvPolynomial
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier BallEtaleSizedIteratesData AvoidsCenters)
/-- 改写后证明该结论。 -/
theorem aevalEq_54 : ArithTaylorExpansionCond := by
  intro hGGIndepHspanHsize p _ K ζ _ _ _ n k R hn hR
  obtain ⟨R', hdegAux, -, htRank⟩ := (hGGIndepHspanHsize p K n).2.2.2.2 k R hn hR
  refine ⟨R', hdegAux, ?_⟩
  let u : Pt p (Option ζ) (MatCoeffCarrier K n (Option ζ)) := aevalId p (fun _ : Option ζ => n) K
  let Y : Pt p ζ (MatCoeffCarrier K n (Option ζ)) := fun w => u (some w)
  let x' : Pt p (Option ζ) (MatCoeffCarrier K n (Option ζ)) := fun o => o.elim 1 Y * u none
  have hxn : x' none = u none := one_mul _
  have hu0 : (u none).coeff 0 = X (⟨(none, 0), hn⟩ : inrE fun _ : Option ζ => n) := by
    simp [u, aevalId, WittVector.coeff_mk, hn]
    rfl
  have key : ev K _ x' R' = ((u none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ Y R := by
    letI : Algebra K (FractionRing (MatCoeffCarrier K n (Option ζ))) :=
      ((algebraMap (MatCoeffCarrier K n (Option ζ)) (FractionRing (MatCoeffCarrier K n (Option ζ)))).comp
        (algebraMap K (MatCoeffCarrier K n (Option ζ)))).toAlgebra
    let φ : MatCoeffCarrier K n (Option ζ) →ₐ[K] FractionRing (MatCoeffCarrier K n (Option ζ)) :=
      { algebraMap (MatCoeffCarrier K n (Option ζ)) (FractionRing (MatCoeffCarrier K n (Option ζ))) with commutes' :=
          fun _ => rfl }
    have hφ : Function.Injective φ := fun a b h =>
      IsFractionRing.injective (MatCoeffCarrier K n (Option ζ)) (FractionRing (MatCoeffCarrier K n (Option ζ))) h
    have e0 :
        (Pt.map (φ : MatCoeffCarrier K n (Option ζ) →+* FractionRing (MatCoeffCarrier K n (Option ζ))) x' none).coeff 0 =
          φ ((u none).coeff 0) := by
      show (WittVector.map (φ : MatCoeffCarrier K n (Option ζ) →+* FractionRing (MatCoeffCarrier K n (Option ζ)))
          (x' none)).coeff 0 = _
      rw [WittVector.map_coeff, hxn]
      rfl
    have h0 : (Pt.map (φ : MatCoeffCarrier K n (Option ζ) →+* FractionRing (MatCoeffCarrier K n (Option ζ))) x' none).coeff
        0 ≠ 0 := by
      rw [e0, hu0]
      exact fun h => X_ne_zero _ (hφ (h.trans (map_zero φ).symm))
    have hx : ∀ w, Pt.map (φ : MatCoeffCarrier K n (Option ζ) →+* FractionRing (MatCoeffCarrier K n (Option ζ))) x'
        (some w) =
        Pt.map (φ : MatCoeffCarrier K n (Option ζ) →+* FractionRing (MatCoeffCarrier K n (Option ζ))) x' none *
          Pt.map (φ : MatCoeffCarrier K n (Option ζ) →+* FractionRing (MatCoeffCarrier K n (Option ζ))) Y w := by
      intro w
      show WittVector.map (φ : MatCoeffCarrier K n (Option ζ) →+* FractionRing (MatCoeffCarrier K n (Option ζ)))
          (Y w * u none) =
        WittVector.map (φ : MatCoeffCarrier K n (Option ζ) →+* FractionRing (MatCoeffCarrier K n (Option ζ))) (x' none) *
          WittVector.map (φ : MatCoeffCarrier K n (Option ζ) →+* FractionRing (MatCoeffCarrier K n (Option ζ))) (Y w)
      rw [hxn, map_mul, mul_comm]
    apply hφ
    rw [sfE, htRank _ _ _ h0 hx, e0, map_mul, map_pow, map_pow, sfE]
  intro S _ _ x y
  let z : Pt p (Option ζ) S := fun o => o.elim x y
  let ψ := ev K (fun _ : Option ζ => n) z
  have hu : ∀ o, WittVector.truncate n (WittVector.map (ψ : MatCoeffCarrier K n (Option ζ) →+* S) (u o)) =
      WittVector.truncate n (z o) :=
    fun o => by exact wittVecE2 (K := K) (S := S) (dep := fun _ : Option ζ => n) z o
  have h1 := congrArg ψ key
  rw [sfE, map_mul, map_pow, map_pow, sfE] at h1
  have e1 : ev K _ (Pt.map (ψ : MatCoeffCarrier K n (Option ζ) →+* S) x') R' =
      ev K _ (fun o : Option ζ => o.elim 1 y * x) R' := by
    refine congrArg (fun f : MatCoeffCarrier K n (Option ζ) →ₐ[K] S => f R') (evalId5L fun o => ?_)
    cases o with
    | none =>
      show WittVector.truncate n (WittVector.map (ψ : MatCoeffCarrier K n (Option ζ) →+* S) (x' none)) =
        WittVector.truncate n (1 * x)
      rw [hxn, one_mul]
      exact hu none
    | some w =>
      show WittVector.truncate n (WittVector.map (ψ : MatCoeffCarrier K n (Option ζ) →+* S)
          (u (some w) * u none)) =
        WittVector.truncate n (y w * x)
      rw [map_mul, map_mul, map_mul, hu (some w), hu none]
      rfl
  have e2 : ev K _ (Pt.map (ψ : MatCoeffCarrier K n (Option ζ) →+* S) Y) R = ev K _ y R :=
    congrArg (fun f : MatCoeffCarrier K n ζ →ₐ[K] S => f R) (evalId5L fun w => hu (some w))
  have e3A : ψ ((u none).coeff 0) = x.coeff 0 := by
    rw [hu0]
    exact depEqCoeff z _
  rw [e1, e2, e3A] at h1
  exact h1
end Arithmetic.V.TaylorExpansionCore
end
end
end

/- P.M19410 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.UniformlyEncardCond
open APF APF.PPM.WCP Polynomial
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ)
/-- 逐点定义submAux_17。 -/
def submAux_17 {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (k : ℝ) :
    Submodule K S :=
  (smDep p (fun _ : η => n) K 1 k).map (ev K _ x).toLinearMap
/-- 要求属于submAux_17。 -/
def OfEquivEquivCond {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (c : ℝ)
    (a : WittVector p S) : Prop :=
  ∀ j < n, a.coeff j ∈ submAux_17 p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n)
end
/-- 要求Monotone等条件同时成立。 -/
def PrimeCharPCond_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (η S : Type) [CommRing S]
  [Algebra K S] (x : η → WittVector p S),
    Monotone (submAux_17 p K n x) ∧ (1 : S) ∈ submAux_17 p K n x 0 ∧
    (∀ a b y z, y ∈ submAux_17 p K n x a → z ∈ submAux_17 p K n x b → y * z ∈ submAux_17 p K n x (a + b)) ∧
    (∀ l, OfEquivEquivCond p K n x 1 (x l)) ∧ (∀ m : ℤ, OfEquivEquivCond p K n x 0 m) ∧
    (∀ (c : ℕ) a b, OfEquivEquivCond p K n x c a → OfEquivEquivCond p K n x c b → OfEquivEquivCond p K n x c (a + b) ∧
        OfEquivEquivCond p K n x c (-a)) ∧
    (∀ (c c' : ℕ) a b, OfEquivEquivCond p K n x c a → OfEquivEquivCond p K n x c' b →
        OfEquivEquivCond p K n x (c + c' : ℕ) (a * b)) ∧
    ∀ (η' : Type) (y : η' → WittVector p S) (c : ℕ) (k : ℝ), (∀ l, OfEquivEquivCond p K n x c (y l)) →
      submAux_17 p K n y k ≤ submAux_17 p K n x (c * k)
/-- 要求属于submAux_17。 -/
def PrimeCharPCond_41 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (η S : Type) [CommRing S]
  [Algebra K S] (x : η → WittVector p S) (v u : S) (c k : ℕ), 0 < n → v * u = 1 →
    OfEquivEquivCond p K n x c (WittVector.teichmuller p v) →
    ∀ y ∈ submAux_17 p K n (fun o : Option η => o.elim (WittVector.teichmuller p u) x) k,
      v ^ (k * p ^ (n - 1)) * y ∈ submAux_17 p K n x ((c + 1) * k : ℕ)
/-- 要求属于submAux_17。 -/
def PrimeCharPCond_74 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n N : ℕ)
    (η S : Type) [CommRing S]
  [Algebra K S] (x : η → WittVector p S) (e : Fin N → S) (k : ℝ), 0 < n →
    (∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) →
    ∀ y ∈ submAux_17 p K n (fun o : Option η => o.elim (WittVector.teichmuller p e)
      fun l => WittVector.map (Pi.constRingHom (Fin N) S) (x l)) k, ∑ i, y i ∈ submAux_17 p K n x k
/-- 以乘积定义expBd。 -/
def expBd {S : Type} [CommRing S] {N : ℕ} (ε : Fin N → S) (i : Fin N) : S :=
  (derivative (∏ j, (X - C (ε j)))).eval (ε i) * ε i
/-- 要求两项条件等条件同时成立。 -/
def IsDomainEvalCond : Prop := ∀ (S : Type) [CommRing S] [IsDomain S] (N : ℕ) (Θ : Fin N → S) (ϑ u : S),
  let W := ∏ i, (X - C (Θ i))
  let η := W.eval ϑ * u
  let ε := fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u
  u * (derivative W).eval ϑ = 1 → η ≠ 0 → (∀ i, ε i * (ϑ - Θ i) = η) ∧
    (∀ j < N, (∏ i, (X - C (ε i))).coeff j =
        (-1) ^ (N - j) * (hasseDeriv (N - j) W).eval ϑ * η ^ (N - j - 1) * u) ∧
    ∀ (M : ℕ) (a : S[X]) (i : Fin N), a.natDegree ≤ M →
      ε i ^ M * a.eval (Θ i) = ∑ j : Fin (M + 1),
          (hasseDeriv j a).eval ϑ * (-η) ^ (j : ℕ) * ε i ^ (M - j)
/-- 要求所需的Θ存在。 -/
def PrimeCharPCond_36 : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [CharP Ω p] [IsAlgClosed Ω]
  (W : (WittVector p Ω)[X]), W.Monic → (W.map WittVector.constantCoeff).Separable →
    ∃ Θ : Fin W.natDegree → WittVector p Ω, W = ∏ i, (X - C (Θ i)) ∧ Function.Injective fun i =>
        (Θ i).coeff 0
/-- 要求所需的R存在。 -/
def PrimeWittVectorCond : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (p : ℕ)
    [Fact p.Prime] (n : ℕ)
  (c : γ → WittVector p (ResGeo.PFC p)) (f : φ) (Q₀ : psIdl (ResGeo.PFC p) fun _ : σ => n) (k : ℝ),
      0 < n → 𝒜.W = X →
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (ResGeo.PFC p) Ω] (x : Pt p (σ ⊕ ν) Ω)
        (β : WittVector p Ω)
      (Z : Pt p ζ Ω), let c' := fun g => WittVector.map (algebraMap (ResGeo.PFC p) Ω) (c g)
      Function.Injective (ev (ResGeo.PFC p) (fun _ : σ ⊕ ν => n) x) →
          (evalAt c' x 𝒜.D).coeff 0 ≠ 0 →
      (∀ i, evalAt c' x 𝒜.D * Z i = evalOver c' x 0 (𝒜.z f i)) → evalAt c' x 𝒜.D * β =
          evalOver c' x 0 (𝒜.β f) →
      ∃ y ∈ submAux_17 p (ResGeo.PFC p) n Z k,
        ev (ResGeo.PFC p) _ (fun l => x (.inl l)) Q₀ = β.coeff 0 ^ p ^ (n - 1) * y) →
    ∃ R ∈ smDep p _ (ResGeo.PFC p) 1 k, 𝒜.FpDual p n c f Q₀ R
/-- 由Fin构造Base。 -/
abbrev Base (N M : ℕ) (ζ : Type) : Type := Fin N ⊕ Option ζ × Fin (M + 1) ⊕ Unit
/-- 汇集trivial、values等数据。 -/
structure ElimInrH {γ σ ν ζ φ : Type} (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (M : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)
    (ℬ : UniformlyEncardCond γ (σ ⊕ Option ν) (Base 𝒜.W.natDegree M ζ) φ) : Prop where
  trivial : ℬ.W = X
  values : ∀ (S : Type) [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S), IsUnit (evalAt c x ℬ.D) →
    let χ := evalAt c (x ∘ Sum.map id some)
    let ϑ := x (.inr none)
    ∃ u : S, u * (derivative (𝒜.W.map χ)).eval ϑ = 1 ∧ IsUnit (χ 𝒜.D) ∧ ∀ f,
        IsUnit (((𝒜.β f).map χ).eval ϑ) ∧
      let η := (𝒜.W.map χ).eval ϑ * u
      (∀ β, evalAt c x ℬ.D * β = evalOver c x 0 (ℬ.β f) → χ 𝒜.D * β = ((𝒜.β f).map χ).eval ϑ) ∧
      ∀ Z : Base 𝒜.W.natDegree M ζ → S, (∀ w, evalAt c x ℬ.D * Z w = evalOver c x 0 (ℬ.z f w)) →
        (∀ j, Z (.inl j) = (-1) ^ (𝒜.W.natDegree - j) *
            (hasseDeriv (𝒜.W.natDegree - j) (𝒜.W.map χ)).eval ϑ *
          η ^ (𝒜.W.natDegree - j - 1) * u) ∧
        (∀ i j, χ 𝒜.D * Z (.inr (.inl (some i, j))) =
            (hasseDeriv j ((𝒜.z f i).map χ)).eval ϑ * (-η) ^ (j : ℕ)) ∧
        (∀ j, ((𝒜.β f).map χ).eval ϑ * Z (.inr (.inl (none, j))) =
          (hasseDeriv j ((𝒜.β f).map χ)).eval ϑ * (-η) ^ (j : ℕ)) ∧
        MvPolynomial.aeval (fun j => Z (.inl j)) τ * Z (.inr (.inr ())) = 1
  ne_zero : ∀ (F : Type) [Field F] (c : γ → F) (x : σ ⊕ Option ν → F),
    let χ := evalAt c (x ∘ Sum.map id some)
    let ϑ := x (.inr none)
    χ 𝒜.D ≠ 0 → (𝒜.W.map χ).eval ϑ = 0 → (derivative (𝒜.W.map χ)).eval ϑ ≠ 0 →
      (∀ f, ((𝒜.β f).map χ).eval ϑ ≠ 0) →
      MvPolynomial.aeval (fun j : Fin 𝒜.W.natDegree => if (j : ℕ) + 1 =
          𝒜.W.natDegree then (-1 : F) else 0) τ ≠ 0 →
      evalAt c x ℬ.D ≠ 0
/-- 要求乘积恒等式。 -/
def MvPolyAevalCond_6 {N : ℕ} (E : ℕ) (τ : MvPolynomial (Fin N) ℤ) : Prop :=
  ∀ (S : Type) [CommRing S] (ε : Fin N → S),
  MvPolynomial.aeval (fun j : Fin N => (∏ i, (X - C (ε i))).coeff j) τ = ∑ i, expBd ε i ^ E
end Arithmetic.V.UniformlyEncardCond
end
end
section
noncomputable section
namespace Arithmetic.V.UniformlyEncardCond
open APF APF.PPM.WCP MvPolynomial
/-- 化简后证明idlEqP恒等式。 -/
theorem finsuppEqMul_5 {ι : Type} {dep : ι → ℕ} (p : ℕ) (w : inrE dep) (e : ℕ) :
    idlEqP p (1 : ι → ℝ) (Finsupp.single w e) = e * natBd p w := by
  simp [idlEqP, Finsupp.weight_apply, Finsupp.sum_single_index]
/-- 改写后证明和式恒等式。 -/
theorem depEqCoeff_4 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι S : Type} [CommRing S]
    [Algebra K S]
    {dep : ι → ℕ} (z : ι → WittVector p S) (w : inrE dep) (e : ℕ) (a : ProjH dep) :
    ev K dep z (monomial (Finsupp.single w e + a) 1) =
        (z w.1.1).coeff w.1.2 ^ e * ev K dep z (monomial a 1) := by
  rw [show monomial (Finsupp.single w e + a) (1 : K) =
      monomial (Finsupp.single w e) 1 * monomial a 1 by
    rw [monomial_mul_monomial, one_mul], map_mul, ← X_pow_eq_monomial, map_pow]
  simp only [ev, aeval_X]
/-- 用归纳法证明ev恒等式。 -/
theorem elimEq_13 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {η S : Type}
    [CommRing S]
    [Algebra K S] (x : η → WittVector p S) (u : S) (a : ProjH fun _ : Option η => n) :
    ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x) (monomial a 1) = 0 ∨
      ∃ (m : ℕ) (b : ProjH fun _ : η => n),
        ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x) (monomial a 1) =
          u ^ m * ev K _ x (monomial b 1) ∧
        idlEqP p 1 a = m * ((p : ℝ) / p ^ n) + idlEqP p 1 b := by
  induction a using Finsupp.induction
  · exact Or.inr ⟨0, 0, by simp, by simp [idlEqP]⟩
  next w e a _ he ih =>
    rw [depEqCoeff_4, mLeAdd, finsuppEqMul_5]
    rcases ih with h | ⟨m, b, h, hd⟩
    · exact Or.inl (by rw [h, mul_zero])
    obtain ⟨⟨o, j⟩, hj⟩ := w
    have hj' : j < n := hj
    cases o with
    | none =>
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · refine Or.inr ⟨e + m, b, ?_, ?_⟩
        · show (WittVector.teichmuller p u).coeff 0 ^ e *
              ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x) (monomial a 1) =
            u ^ (e + m) * ev K _ x (monomial b 1)
          rw [h, WittVector.teichmuller_coeff_zero]
          ring
        · show (e : ℝ) * natBd (dep := fun _ : Option η => n) p ⟨(none, 0), hj'⟩ + idlEqP p 1 a =
            ((e + m : ℕ) : ℝ) * ((p : ℝ) / p ^ n) + idlEqP p 1 b
          rw [hd]
          simp only [natBd, zero_add, pow_one]
          push_cast
          ring
      · left
        show (WittVector.teichmuller p u).coeff j ^ e *
            ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x) (monomial a 1) = 0
        rw [WittVector.teichmuller_coeff_pos (p := p) u j hpos, zero_pow he, zero_mul]
    | some l =>
      refine Or.inr ⟨m, Finsupp.single (@id (inrE fun _ : η => n) ⟨(l, j), hj'⟩) e + b, ?_, ?_⟩
      · calc _ = (x l).coeff j ^ e * (u ^ m * ev K _ x (monomial b 1)) :=
              congrArg (fun t => (x l).coeff j ^ e * t) h
          _ = u ^ m * ((x l).coeff j ^ e * ev K _ x (monomial b 1)) := by ring
          _ = _ := congrArg (fun t => u ^ m * t)
              (depEqCoeff_4 p K x ⟨(l, j), hj'⟩ e b).symm
      · rw [mLeAdd, finsuppEqMul_5, hd]
        simp only [natBd, id]
        ring
/-- 清分母后证明PrimeCharPCond_41。 -/
theorem submMemMap : PrimeCharPCond_41 := by
  intro p _ K _ _ n η S _ _ x v u c k hn hvu hvAux y hy
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  obtain ⟨P, hP, hPv⟩ := Submodule.mem_map.1 (hvAux 0 hn)
  rw [AlgHom.toLinearMap_apply, WittVector.teichmuller_coeff_zero] at hPv
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) < (p : ℝ) / p ^ n := div_pos hp (pow_pos hp n)
  have hLogBound_45 : ((k * p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / p ^ n) = k := by
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    push_cast
    rw [pow_succ]
    field_simp
  rw [AlgHom.toLinearMap_apply, ← Q.support_sum_monomial_coeff, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hdegAux : idlEqP p 1 a ≤ k := (depIffSupp.1 hQ) a ha
  rw [show monomial a (Q.coeff a) = Q.coeff a • monomial a
      (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, mul_smul_comm]
  refine Submodule.smul_mem _ _ ?_
  rcases elimEq_13 p K n x u a with h | ⟨m, b, h, hd⟩
  · rw [h, mul_zero]
    exact Submodule.zero_mem _
  have hb : 0 ≤ idlEqP p 1 b := degNonneg (fun _ => zero_le_one) b
  have hmqCore : 0 ≤ (m : ℝ) * ((p : ℝ) / p ^ n) := mul_nonneg (Nat.cast_nonneg m) hq.le
  have hm : m ≤ k * p ^ (n - 1) := by
    have : (m : ℝ) * ((p : ℝ) / p ^ n) ≤ ((k * p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / p ^ n) := by
      rw [hLogBound_45]
      linarith
    exact_mod_cast le_of_mul_le_mul_right this hq
  rw [h, show v ^ (k * p ^ (n - 1)) * (u ^ m * ev K _ x (monomial b 1)) =
      v ^ (k * p ^ (n - 1) - m) * ev K _ x (monomial b 1) by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_add]
    rw [mul_assoc, ← mul_assoc (v ^ m), ← mul_pow, hvu, one_pow, one_mul]]
  have hmonAux : monomial b (1 : K) ∈ smDep p (fun _ : η => n) K 1 (idlEqP p 1 b) :=
      depIffSupp.2 fun a' ha' => by
    rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
  refine Submodule.mem_map.2 ⟨P ^ (k * p ^ (n - 1) - m) * monomial b 1,
      depIffSupp.2 fun a' ha' => ?_, by
    rw [AlgHom.toLinearMap_apply, map_mul, map_pow, hPv]⟩
  refine (depIffSupp.1 (mulDep (powDep hP (k * p ^ (n - 1) - m)) hmonAux) a' ha').trans ?_
  have e1 : (c : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ n = c * ((p : ℝ) / p ^ n) := by
    rw [zero_add, pow_one, mul_div_assoc]
  have e2 : (((k * p ^ (n - 1) : ℕ) : ℝ) - m) * (c * ((p : ℝ) / p ^ n)) =
      c * k - c * (m * ((p : ℝ) / p ^ n)) := by
    rw [← hLogBound_45]
    ring
  have e3A : (((c + 1) * k : ℕ) : ℝ) = c * k + k := by
    push_cast
    ring
  rw [e1, Nat.cast_sub hm, e2, e3A]
  nlinarith [mul_nonneg (Nat.cast_nonneg c : (0 : ℝ) ≤ c) hmqCore]
end Arithmetic.V.UniformlyEncardCond
end
end
section
noncomputable section
namespace Arithmetic.V.UniformlyEncardCond
open APF APF.PPM.WCP Polynomial
namespace HeightOneSpectrumValuationEq
/-- 用归纳法证明属于给定集合。 -/
theorem rootMembership {K R σ : Type} [Field K] [CommRing R] [Algebra K R]
    (F : ℝ → Submodule K R)
    (hF : Monotone F) (h1 : (1 : R) ∈ F 0)
    (hmul : ∀ a b (y z : R), y ∈ F a → z ∈ F b → y * z ∈ F (a + b))
    (w : σ → ℝ) (f : σ → R) (hf : ∀ v, f v ∈ F (w v)) (Q : MvPolynomial σ K) (γ : ℝ)
    (hQ : ∀ m ∈ Q.support, Finsupp.weight w m ≤ γ) : MvPolynomial.aeval f Q ∈ F γ := by
  have hpowA : ∀ v (k : ℕ), f v ^ k ∈ F (k * w v) := by
    intro v k
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      have e : ((k + 1 : ℕ) : ℝ) * w v = k * w v + w v := by push_cast; ring
      rw [pow_succ, e]
      exact hmul _ _ _ _ ih (hf v)
  have hmonAux : ∀ m : σ →₀ ℕ, m.prod (fun v k => f v ^ k) ∈ F (Finsupp.weight w m) := by
    intro m
    refine Finsupp.induction m ?_ ?_
    · simpa using h1
    · intro v k m _ _ ih
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        Finsupp.prod_single_index (h := fun x k => f x ^ k) (pow_zero _), map_add,
            Finsupp.weight_single,
        nsmul_eq_mul]
      exact hmul _ _ _ _ (hpowA v k) ih
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (hF (hQ m hm) (hmonAux m))
section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]
  (x : η → WittVector p S)
/-- 由定义得Monotone。 -/
theorem monotoneAux_3 : Monotone (submAux_17 p K n x) := by
  intro a b hab y hy
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨Q, depIffSupp.2 fun m hm => (depIffSupp.1 hQ m hm).trans hab, rfl⟩
/-- 化简后证明属于submAux_17。 -/
theorem mulMemAdd {a b : ℝ} {y z : S} (hy : y ∈ submAux_17 p K n x a)
    (hz : z ∈ submAux_17 p K n x b) :
    y * z ∈ submAux_17 p K n x (a + b) := by
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  obtain ⟨R, hR, rfl⟩ := Submodule.mem_map.1 hz
  exact Submodule.mem_map.2 ⟨Q * R, mulDep hQ hR, by simp⟩
/-- 改写后证明属于submAux_17。 -/
theorem submZeroMemMem : (1 : S) ∈ submAux_17 p K n x 0 := by
  classical
  refine Submodule.mem_map.2 ⟨1, depIffSupp.2 fun m hm => ?_, by simp⟩
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
  split_ifs at hm with h
  · subst h; simp [idlEqP]
  · exact absurd rfl hm
/-- 改写后证明属于submAux_17。 -/
theorem mulMembership_16 (m : ℤ) {γ : ℝ} {y : S} (hy : y ∈ submAux_17 p K n x γ) :
    (m : S) * y ∈ submAux_17 p K n x γ := by
  rw [← zsmul_eq_mul]
  exact zsmul_mem hy m
/-- 改写后证明属于submAux_17。 -/
theorem monomialMemPow (v : inrE fun _ : η => n) :
    (x v.1.1).coeff v.1.2 ∈ submAux_17 p K n x (natBd p v) := by
  classical
  refine Submodule.mem_map.2 ⟨MvPolynomial.X v, depIffSupp.2 fun m hm => ?_, by simp [ev]⟩
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm
  simp [idlEqP, Finsupp.weight_single]
/-- 由整数约束推出属于submAux_17。 -/
theorem mvPolyMemPow {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) {b : ℕ} (hb : 0 < b) :
    MvPolynomial.aeval e (MvPolynomial.esymm (Fin N) K b) ∈ submAux_17 p K n x ((p : ℝ) / p ^ n) := by
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  set s := Multiset.map e Finset.univ.val with hs
  have hcard : Multiset.card s = N := by simp [hs]
  rcases lt_or_ge N b with isIntAdj72 | isIntAdj72
  · rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by rw [hcard]; exact isIntAdj72)]
    simp
  · have hprodA : (s.map fun t => X - C t).prod = ∏ i, (X - C (e i)) := by
      rw [hs, Multiset.map_map]; rfl
    have hc := Multiset.prod_X_sub_C_coeff s (k := N - b) (by omega)
    rw [hprodA, hcard, Nat.sub_sub_self isIntAdj72] at hc
    obtain ⟨l, hl⟩ := he (N - b) (by omega)
    have hsbAux : s.esymm b = (-1) ^ b * (x l).coeff 0 := by
      rw [← hl, hc, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨b, rfl⟩, one_mul]
    rw [hsbAux]
    have hvAux : (x l).coeff 0 ∈ submAux_17 p K n x ((p : ℝ) / p ^ n) := by
      simpa [natBd] using monomialMemPow (K := K) x (⟨(l, 0), hn⟩ : inrE fun _ : η => n)
    rcases neg_one_pow_eq_or S b with h | h <;> rw [h]
    · simpa using hvAux
    · simpa using neg_mem hvAux
/-- 由多项式不等式推出属于submAux_17。 -/
theorem sumMemPow {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) (a : ℕ) :
    ∑ i, e i ^ a ∈ submAux_17 p K n x (a * ((p : ℝ) / p ^ n)) := by
  have hu : 0 ≤ (p : ℝ) / p ^ n := by positivity
  have key : ∀ a : ℕ, MvPolynomial.aeval e (MvPolynomial.psum (Fin N) K a) ∈
      submAux_17 p K n x (a * ((p : ℝ) / p ^ n)) := by
    intro a
    refine Nat.strong_induction_on a fun a ih => ?_
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have h := mulMembership_16 x (N : ℤ) (submZeroMemMem (K := K) (n := n) x)
      simpa [MvPolynomial.psum] using h
    · rw [MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) K a ha]
      simp only [map_sub, map_mul, map_sum, map_pow, map_neg, map_one, map_natCast]
      refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun c hc => ?_)
      · have h := mulMembership_16 x ((-1) ^ (a + 1) * a)
            (mvPolyMemPow (K := K) x e hn he ha)
        push_cast at h
        refine monotoneAux_3 (K := K) (n := n) x ?_ h
        have : (1 : ℝ) ≤ a := by exact_mod_cast ha
        nlinarith
      · obtain ⟨hc1, hc2Core⟩ := Finset.mem_filter.1 hc
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hc1
        have hC2NeNonZeroDivisors : 0 < c.1 ∧ c.1 < a := by simpa using hc2Core
        have h := mulMembership_16 x ((-1) ^ c.1)
          (mulMemAdd x (mvPolyMemPow (K := K) x e hn he hC2NeNonZeroDivisors.1) (ih c.2 (by omega)))
        push_cast at h
        rw [← mul_assoc] at h
        refine monotoneAux_3 (K := K) (n := n) x ?_ h
        have h1 : (1 : ℝ) + c.2 ≤ a := by exact_mod_cast (by omega : 1 + c.2 ≤ a)
        nlinarith [mul_nonneg (sub_nonneg.2 h1) hu]
  simpa [MvPolynomial.psum] using key a
variable (K n) in
/-- 逐点定义submAux_348。 -/
def submAux_348 {N : ℕ} (e : Fin N → S) (γ : ℝ) : Submodule K (Fin N → S) :=
  Submodule.span K {f | ∃ (a : ℕ) (s : S), s ∈ submAux_17 p K n x (γ - a * ((p : ℝ) / p ^ n)) ∧
    f = fun i => e i ^ a * s}
/-- 由线性关系推出Monotone。 -/
theorem monotoneSubm_3 {N : ℕ} (e : Fin N → S) : Monotone (submAux_348 K n x e) := by
  intro a b hab
  refine Submodule.span_mono ?_
  rintro f ⟨c, s, hs, rfl⟩
  exact ⟨c, s, monotoneAux_3 x (by linarith) hs, rfl⟩
/-- 逐点验证属于submAux_348。 -/
theorem submMembership_57 {N : ℕ} (e : Fin N → S) : (1 : Fin N → S) ∈ submAux_348 K n x e 0 :=
  Submodule.subset_span ⟨0, 1, by simpa using submZeroMemMem (K := K) (n := n) x, by
      funext i; simp⟩
/-- 逐点验证属于submAux_348。 -/
theorem mulMemSubm_8 {N : ℕ} (e : Fin N → S) {a b : ℝ} {f g : Fin N → S}
    (hf : f ∈ submAux_348 K n x e a) (hg : g ∈ submAux_348 K n x e b) :
        f * g ∈ submAux_348 K n x e (a + b) := by
  have h := Submodule.mul_mem_mul hf hg
  unfold submAux_348 at h
  rw [Submodule.span_mul_span] at h
  refine (Submodule.span_le.2 ?_) h
  rintro _ ⟨_, ⟨c, s, hs, rfl⟩, _, ⟨d, t, ht, rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨c + d, s * t,
      monotoneAux_3 x (le_of_eq ?_) (mulMemAdd x hs ht), ?_⟩
  · push_cast; ring
  · funext i; simp only [Pi.mul_apply]; ring
/-- 改写后证明属于submAux_17。 -/
theorem sumMembership_33 {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) {γ : ℝ} {f : Fin N → S}
    (hf : f ∈ submAux_348 K n x e γ) : ∑ i, f i ∈ submAux_17 p K n x γ := by
  let L : (Fin N → S) →ₗ[K] S :=
    { toFun := fun f => ∑ i, f i
      map_add' := fun f g => by simp [Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [Finset.smul_sum] }
  suffices h : submAux_348 K n x e γ ≤ (submAux_17 p K n x γ).comap L from h hf
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, s, hs, rfl⟩
  have h := mulMemAdd x hs (sumMemPow (K := K) x e hn he a)
  rw [sub_add_cancel] at h
  change ∑ i, e i ^ a * s ∈ submAux_17 p K n x γ
  rw [← Finset.sum_mul, mul_comm]
  exact h
end
end HeightOneSpectrumValuationEq
open HeightOneSpectrumValuationEq in
/-- 逐点验证PrimeCharPCond_74。 -/
theorem submMemMap_2 : PrimeCharPCond_74 := by
  intro p _ K _ _ n N η S _ _ x e k hn he y hy
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  refine sumMembership_33 x e hn he ?_
  simp only [AlgHom.toLinearMap_apply, ev]
  refine rootMembership (submAux_348 K n x e) (monotoneSubm_3 x e) (submMembership_57 x e)
    (fun a b f g => mulMemSubm_8 x e) (fun v => (1 : Option η → ℝ) v.1.1 * natBd p v) _ ?_ Q k
    fun m hm => depIffSupp.1 hQ m hm
  rintro ⟨⟨_ | l, j⟩, hj⟩
  · cases j with
    | zero => exact Submodule.subset_span ⟨1, 1, monotoneAux_3 x (le_of_eq (by simp [natBd]))
        (submZeroMemMem (K := K) (n := n) x), by funext i; simp⟩
    | succ j => simp [WittVector.teichmuller_coeff_pos]
  · exact Submodule.subset_span ⟨0, _, by
        simpa [natBd] using monomialMemPow (K := K) x ⟨(l, j), hj⟩,
      by funext i; simp⟩
end Arithmetic.V.UniformlyEncardCond
end
end
end

/- P.M69566 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
section
noncomputable section
namespace Arithmetic.V.AlgOfSizeQuotOfSizeCond
open APF APF.PPM.WCP MvPolynomial NumberField Module AbcStatement Arithmetic.submoduleMatrix.RationalPointAux
open Arithmetic.modularCard (localHeight logDiscr)
/-- 逐点定义specialize。 -/
def specialize {γ α R : Type} [CommRing R] (c : γ → R) (f : MvPolynomial (γ ⊕ α) ℤ) :
    MvPolynomial α R :=
  aeval (Sum.elim (fun g => C (c g)) X) f
/-- 要求所需的Submodule存在。 -/
def SubmDenCond (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type}
    (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ)
    (a a' κ E k : ℕ) : Prop :=
  ∃ 𝒳 : Submodule K (MatCoeffCarrier K n (α ⊕ β)), 𝒳 ≤ smDep p _ K 1 k ∧ 𝒳 ≤ smDep p _ K τ γ ∧
    (∀ Q ∈ 𝒳, ∃ B ∈ smDep p (fun _ : α ⊕ β => n) K 1 k,
        aevalEqInl p K n den ^ E * (Q - aevalEqInl_2 p K n u ^ a * B) ∈
      sm15 p K n k (rel p K n den num) * smDep p _ K 1 k) ∧
    ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
      aevalEqInl p K n den ^ E * grpOver p _ K (rename (fun s => Sum.inl (e s)) h) ^ a' ∈
        (𝒳 ⊔ sm15 p K n k (rel p K n den num)) * smDep p _ K 1 k
/-- 要求所需的m存在。 -/
def MvPDen (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type}
    (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ)
    (κ k : ℕ) : Prop :=
  ∃ (m : ℕ) (P R : Fin m → MatCoeffCarrier K n (α ⊕ β)) (A : Fin m → MatCoeffCarrier K n α) (h : MvPolynomial σ K),
    (∀ i, P i ∈ smDep p _ K τ γ ∧ P i ∈ smDep p _ K 1 k ∧ R i ∈ smDep p _ K 1 k ∧ A i ∈ smDep p _ K 1 k ∧
      EvalCond p K n den num (P i - aevalEqInl_2 p K n u * R i)) ∧ h ≠ 0 ∧ h.IsHomogeneous κ ∧
    EvalCond p K n den num (aevalEqInl p K n den * grpOver p _ K (rename (fun s => Sum.inl (e s)) h) -
      ∑ i, pull p K n .inl (A i) * P i)
/-- 汇集discr、small等数据。 -/
structure NumberFieldDenMvPolyCofData {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F)
    (τ : α ⊕ β → ℝ) (M : ℤ) :
    Prop where
  discr : logDiscr F ≤ ρ * J
  small : ∀ g, localHeight (c g) ≤ ρ * J
  size : ∀ l, localHeight (z l) ≤ τ l * J ∧ τ l ≤ k
  denNeZero : evalAt c (z ∘ .inl) den ≠ 0
  rel : ∀ l, evalAt c (z ∘ .inl) den * z (.inr l) = evalAt c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ intHt M ≤ k * J
/-- 要求所需的H存在。 -/
def MvPolyHomogCond_5 {σ F : Type} [Field F] [NumberField F] (κ : ℕ) (r : ℝ) (y : σ → 𝓞 F) : Prop :=
  ∃ H : MvPolynomial σ (𝓞 F), H ≠ 0 ∧ H.IsHomogeneous κ ∧ (∀ a, localHeight (H.coeff a) ≤ r) ∧ eval y H = 0
/-- 要求所需的ρ存在。 -/
def BirationalData : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
    (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d a a' κ E : ℕ), 0 < n →
      ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    NumberFieldDenMvPolyCofData den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤
        a * intHt (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (ResGeo.PFC p),
      aevalEqInl p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      SubmDenCond p _ n (specialize (s ∘ c) den)
          (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    MvPolyHomogCond_5 κ (r * J) fun i => z (.inl (e i))
/-- 要求所需的N存在。 -/
def NumberFieldLogCond_2 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (x : ι → F),
  ∃ (N : ℕ) (y : ι → 𝓞 F), 0 < N ∧ Real.log N ≤ finrank ℚ F * ∑ i, ht (x i) ∧
    ∀ i, (y i : F) = N * x i ∧ localHeight (y i) ≤ 2 * finrank ℚ F * ∑ i, ht (x i)
/-- 要求对数至少为一。 -/
def NumberFieldMaxCond : Prop := ∀ (F : Type) [Field F] [NumberField F], 1 ≤ logDiscr F ∧ ∀ x y : 𝓞 F,
  localHeight (x * y) ≤ localHeight x + localHeight y ∧ localHeight (x + y) ≤ max (localHeight x) (localHeight y) + 1 ∧ localHeight (-x) = localHeight x ∧ 0 ≤ localHeight x ∧
  (y ≠ 0 → localHeight x ≤ localHeight (x * y) + ((finrank ℚ F : ℝ) - 1) * localHeight y) ∧ ht (x : F) ≤ localHeight x ∧
  intHt (Algebra.norm ℤ x) ≤ finrank ℚ F * localHeight x ∧
  (x ≠ 0 → intHt (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F))) ∧
  (∀ L : ℝ, 0 ≤ L → (localHeight x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L)) ∧ ∀ n : ℤ,
      localHeight (n : 𝓞 F) = intHt n
/-- 由Fin构造ArithCarrier_2。 -/
abbrev ArithCarrier_2 (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 4 ⊕ μ ⊕ μ × μ × Bool
/-- 定义mvPolyAux_28的取值规则。 -/
def mvPolyAux_28 {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R)
    (num : β → MvPolynomial α R) (e : σ → α)
    (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) : β ⊕ Bool ⊕ μ × μ → MvPolynomial (ArithCarrier_2 α β μ) R
  | .inl l => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | .inr (.inl false) => X (.inr (.inl 1)) - X (.inr (.inl 0)) * rename (.inl ∘ .inl) den
  | .inr (.inl true) => X (.inr (.inl 2)) - X (.inl (.inl u)) ^ a * X (.inr (.inl 1)) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (b, i, true)))) -
      (X (.inr (.inr (.inl b))) * rename (.inl ∘ .inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inl 3)) * X (.inr (.inr (.inr (b, i, false)))))
/-- 由Option构造LeadInlCarrier。 -/
abbrev LeadInlCarrier (ι φ : Type) : Type := Option ι ⊕ φ × Fin 4 ⊕ Fin 2
/-- 取InrInlCarrier为Option (φ × Bool × ζ)。 -/
abbrev InrInlCarrier (ζ φ : Type) : Type := Option (φ × Bool × ζ)
/-- 按条件分段定义polynomialMvPoly_5。 -/
def LeadInlCarrier.polynomialMvPoly_5 {ι φ : Type} (f : φ) (s : Bool) : LeadInlCarrier ι φ :=
  .inr (.inl (f, if s then 1 else 0))
/-- 取该量为.inl (o.map .inl)。 -/
def LeadInlCarrier.isOfFinOrderEqValuationEq {σ ν φ : Type} (o : Option σ) : LeadInlCarrier (σ ⊕ ν) φ := .inl (o.map .inl)
open Classical in
/-- 以求和定义inrInl_2。 -/
def inrInl_2 {ι φ R : Type} [Fintype φ] [CommRing R] (A : ℕ) (x : LeadInlCarrier ι φ → R) (D : R)
    (β : φ → R) (j : Fin 4)
    (s : Bool) : R :=
  ∑ f, x (.inr (.inl (f, j))) * x (LeadInlCarrier.polynomialMvPoly_5 f s) ^ A * D * ∏ f' ∈ Finset.univ.erase f, β f'
/-- 要求IsUnit等条件同时成立。 -/
def XEqGetCond {γ ι ζ φ : Type} [Fintype φ] (𝒜 : UniformlyEncardCond γ ι ζ φ) (A e : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    (num : InrInlCarrier ζ φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ) : Prop :=
  ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R),
    (IsUnit (evalAt c' x den) → IsUnit (c' none) ∧ IsUnit (x (.inl none))) ∧
    ∀ (c : γ → R) (t : ι → R) (Θ : R), (∀ g, c' (some g) = c' none * c g) →
      (∀ l, x (.inl (some l)) = x (.inl none) * t l) → evalOver c t Θ 𝒜.W = 0 →
      let D := evalAt c t 𝒜.D
      let β := fun f => evalOver c t Θ (𝒜.β f)
      (IsUnit (evalAt c' x den) ↔ IsUnit (c' none) ∧ IsUnit (x (.inl none)) ∧ IsUnit D ∧
          (∀ f, IsUnit (β f)) ∧
        (∀ f s, IsUnit (x (LeadInlCarrier.polynomialMvPoly_5 f s))) ∧ (∀ j, IsUnit (x (.inr (.inr j)))) ∧
        IsUnit (inrInl_2 A x D β 2 true)) ∧
      evalAt c' x den * x (.inl none) ^ e * ∏ f, β f =
        evalAt c' x cof * x (.inl none) ^ A * x (.inr (.inr 1)) * inrInl_2 A x D β 2 true ∧
      (IsUnit (evalAt c' x den) → ∀ w : InrInlCarrier ζ φ → R,
          (∀ l, evalAt c' x den * w l = evalAt c' x (num l)) ↔
        (∀ f s i, D * w (some (f, s, i)) = x (LeadInlCarrier.polynomialMvPoly_5 f s) * evalOver c t Θ (𝒜.z f i)) ∧
        x (.inr (.inr 1)) * inrInl_2 A x D β 2 true =
          x (.inr (.inr 0)) * (inrInl_2 A x D β 3 false + w none * inrInl_2 A x D β 2 true))
end Arithmetic.V.AlgOfSizeQuotOfSizeCond
end
end
section
noncomputable section
namespace Arithmetic.V.AlgOfSizeQuotOfSizeCond.DenCofCond
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.V
variable {p : ℕ} [Fact p.Prime]
/-- 由iterateFrobenius构造wittVector_19。 -/
def wittVector_19 (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] :
    WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff
/-- 由定义得wittVector_19恒等式。 -/
theorem wittVectorEqCoeff_2 {n : ℕ} {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    wittVector_19 p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl
/-- 逐点定义grpOverInr。 -/
def grpOverInr (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : MatCoeffCarrier K n ι :=
  (aevalId p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)
variable {K : Type} [Field K] {n : ℕ}
/-- 取bottomCore为⟨(l, 0), hn⟩。 -/
def bottomCore {ι : Type} (hn : 0 < n) (l : ι) : inrE fun _ : ι => n := ⟨(l, 0), hn⟩
omit [Fact p.Prime] in
/-- 化简后证明系数恒等式。 -/
theorem aevalEqEqBottom {ι : Type} (hn : 0 < n) (l : ι) :
    (aevalId p (fun _ : ι => n) K l).coeff 0 = X (bottomCore hn l) := by
  simp [aevalId, hn, bottomCore]
omit [Fact p.Prime] in
/-- 改写后证明系数恒等式。 -/
theorem aevalEqEqCoeff_3 {ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (x : Pt p ι S)
    (l : ι) :
    ev K _ x ((aevalId p (fun _ : ι => n) K l).coeff 0) = (x l).coeff 0 := by
  rw [aevalEqEqBottom hn]
  exact depEqCoeff (K := K) x _
/-- 改写后证明ev恒等式。 -/
theorem coeffEq_9 {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : Pt p ι S)
    (l : ι) :
    ev K _ x (grpOverInr p K n l) = wittVector_19 p n S (x l) := by
  rw [grpOverInr, map_pow, aevalEqEqCoeff_3 hn, wittVectorEqCoeff_2]
/-- 清分母后证明属于smDep。 -/
theorem submDepMembership {ι : Type} (hn : 0 < n) (ω : ι → ℝ) (l : ι) :
    grpOverInr p K n l ∈ smDep p (fun _ : ι => n) K ω (ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [grpOverInr, aevalEqEqBottom hn, X_pow_eq_monomial]
  refine depIffSupp.2 fun a ha => le_of_eq ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), idlEqP, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  simp only [natBd, bottomCore, nsmul_eq_mul, add_tsub_cancel_right, zero_add, pow_one]
  push_cast
  field_simp
  ring
/-- 由hn推出属于smDep。 -/
theorem submDepMembership_2 {ι : Type} (hn : 0 < n) (l : ι) :
    grpOverInr p K n l ∈ smDep p (fun _ : ι => n) K 1 1 :=
  submDepMembership hn 1 l
/-- 由depIffSupp.2推出属于smDep。 -/
theorem qMemDep {ι : Type} {ω : ι → ℝ} {a b : ℝ} {A : MatCoeffCarrier K n ι} (h : A ∈ smDep p _ K ω a)
    (hab : a ≤ b) :
    A ∈ smDep p _ K ω b :=
  depIffSupp.2 fun c hc => (depIffSupp.1 h c hc).trans hab
/-- 整理多项式得属于smDep。 -/
theorem pMemSubmDep {ι : Type} {ω : ι → ℝ} {A : MatCoeffCarrier K n ι} {c t₀ : ℝ} (hω : ∀ l, ω l ≤ t₀)
    (h : A ∈ smDep2 p _ K 1 c) : A ∈ smDep p _ K ω (t₀ * c) := by
  refine SuppWt.qMemDep2 (ω' := fun _ => t₀) hω le_rfl (depIffSupp.2 fun a ha => le_of_eq ?_)
  rw [← depIffSupp2.1 h a ha]
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring
/-- 用归纳法证明属于smDep。 -/
theorem prodMemDep {ι α : Type} (s : Finset α) (A : α → MatCoeffCarrier K n ι) (d : α → ℝ)
    (h : ∀ a ∈ s, A a ∈ smDep p _ K 1 (d a)) : ∏ a ∈ s, A a ∈ smDep p _ K 1 (∑ a ∈ s, d a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using powDep (Submodule.zero_mem (smDep p (fun _ : ι => n) K 1 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mulDep (h a (Finset.mem_insert_self _ _))
        (ih fun b hb => h b (Finset.mem_insert_of_mem hb))
/-- 化简后证明系数恒等式。 -/
theorem aevalEqEqCoeff_2 {α ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (e : α → ι)
    (x : Pt p ι S)
    (F : MvPolynomial α (WittVector p K)) :
    ev K _ x ((mvPolyWittVector p K (fun a => aevalId p (fun _ : ι => n) K (e a)) F).coeff 0) =
      (mvPolyWittVector p K (x ∘ e) F).coeff 0 := by
  have h : ((ev K (fun _ : ι => n) x).toRingHom.comp WittVector.constantCoeff).comp
        (mvPolyWittVector p K (fun a => aevalId p (fun _ : ι => n) K (e a))) =
      WittVector.constantCoeff.comp (mvPolyWittVector p K (x ∘ e)) := by
    refine ringHom_ext (fun c => ?_) fun a => ?_
    · simp [mvPolyWittVector, WittVector.map_coeff]
    · simp [mvPolyWittVector, aevalEqEqCoeff_3 hn]
  exact DFunLike.congr_fun h F
/-- 化简后证明mvPolyWittVector恒等式。 -/
theorem derivationEq_4 {γ α S : Type} [CommRing S] [Algebra K S] (c : γ → WittVector p K)
    (x : α → WittVector p S) (F : MvPolynomial (γ ⊕ α) ℤ) :
    mvPolyWittVector p K x (specialize c F) = evalAt
        (fun g => WittVector.map (algebraMap K S) (c g)) x F := by
  have h : (mvPolyWittVector p K x).comp (aeval (Sum.elim (fun g => C (c g)) X) :
        MvPolynomial (γ ⊕ α) ℤ →ₐ[ℤ] MvPolynomial α (WittVector p K)).toRingHom =
      evalAt (fun g => WittVector.map (algebraMap K S) (c g)) x :=
    ringHom_ext (fun r => by simp) fun l => by cases l <;> simp [mvPolyWittVector, evalAt]
  exact DFunLike.congr_fun h F
/-- 改写后证明ev恒等式。 -/
theorem grpOverEqAeval {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : Pt p ι S)
    (h : MvPolynomial ι K) : ev K _ x (grpOver p (fun _ : ι => n) K h) =
        aeval (fun l => wittVector_19 p n S (x l)) h := by
  have : (ev K _ x).comp (grpOver p (fun _ : ι => n) K) = aeval fun l => wittVector_19 p n S (x l) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, grpOver, aeval_X, aeval_X]
    show ev K _ x (grpOverInr p K n l) = _
    exact coeffEq_9 hn x l
  exact DFunLike.congr_fun this h
/-- 改写后证明属于smDep。 -/
theorem aevalEqMemTotalDegree [CharP K p] {α : Type} (hn : 0 < n)
    (F : MvPolynomial α (WittVector p K)) :
    (mvPolyWittVector p K (fun a => aevalId p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) ∈
      smDep p (fun _ : α => n) K 1 F.totalDegree := by
  have h : (mvPolyWittVector p K (fun a => aevalId p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) =
      eval₂ ((wittVector_19 p n (MatCoeffCarrier K n α)).comp (WittVector.map (algebraMap K (MatCoeffCarrier K n α))))
        (fun a => grpOverInr p K n a) F := by
    rw [← wittVectorEqCoeff_2, mvPolyWittVector, coe_eval₂Hom, eval₂_comp_left]
    rfl
  rw [h, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hc : ((wittVector_19 p n (MatCoeffCarrier K n α)).comp (WittVector.map (algebraMap K (MatCoeffCarrier K n α))))
      (F.coeff a) =
      C ((F.coeff a).coeff 0 ^ p ^ (n - 1)) := by
    simp [wittVectorEqCoeff_2, WittVector.map_coeff]
  rw [hc, C_mul']
  refine Submodule.smul_mem _ _ (qMemDep (prodMemDep _ _ (fun l => (a l : ℝ) * 1)
    fun l _ => powDep (submDepMembership_2 hn l) _) ?_)
  simp only [mul_one]
  exact_mod_cast le_totalDegree ha
section Homogenize
variable {σ : Type}
/-- 以求和定义aevalEq_19。 -/
def aevalEq_19 (e : ℕ) (h : MvPolynomial σ K) : MvPolynomial (Option σ) K :=
  ∑ a ∈ h.support, monomial (a.mapDomain some + Finsupp.single none (e - a.degree)) (h.coeff a)
/-- 改写后证明a.degree的上界。 -/
theorem degreeLeE {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e)
    {a : σ →₀ ℕ}
    (ha : a ∈ h.support) : a.degree ≤ e := by
  rw [Finsupp.degree_apply]
  exact (le_totalDegree ha).trans he
/-- 由整数约束推出aevalEq_19。 -/
theorem aevalEqHomog {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) :
    (aevalEq_19 e h).IsHomogeneous e :=
  IsHomogeneous.sum _ _ _ fun a ha => isHomogeneous_monomial _ (by
    have := degreeLeE he ha
    rw [map_add, Finsupp.degree_mapDomain, Finsupp.degree_single]
    omega)
/-- 整理多项式得求值恒等式。 -/
theorem aevalEq_38 {S : Type} [CommRing S] [Algebra K S] {e : ℕ} {h : MvPolynomial σ K}
    (he : h.totalDegree ≤ e) (x : Option σ → S) (t : σ → S) (hx : ∀ l, x (some l) = x none * t l) :
    aeval x (aevalEq_19 e h) = x none ^ e * aeval t h := by
  conv_rhs => rw [h.as_sum]
  rw [aevalEq_19, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hd := degreeLeE he ha
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _)
      (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_mapDomain_index_inj (Option.some_injective σ),
        Finsupp.prod_single_index (h := fun i k => x i ^ k) (pow_zero _)]
  simp only [hx, mul_pow]
  rw [Finsupp.prod_mul]
  have hp : (a.prod fun _ k => x none ^ k) = x none ^ a.degree := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  rw [hp]
  calc _ = x none ^ (a.degree + (e - a.degree)) *
        ((algebraMap K S) (h.coeff a) * a.prod fun l k => t l ^ k) := by
        ring
    _ = _ := by rw [Nat.add_sub_cancel' hd]
/-- 化简后证明aevalEq_19非零。 -/
theorem aevalEqNeZero_2 {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) (h0 : h ≠ 0) :
    aevalEq_19 e h ≠ 0 := by
  intro H
  have := aevalEq_38 (S := MvPolynomial σ K) he (fun o => Option.elim o 1 X) X
      (fun l => by simp)
  simp only [H, map_zero, Option.elim_none, one_pow, one_mul, aeval_X_left_apply] at this
  exact h0 this.symm
end Homogenize
/-- 用外延性验证EvalCond。 -/
theorem evalCondDen {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)} {A : MatCoeffCarrier K n (α ⊕ β)}
    (h : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra K S] (x : Pt p (α ⊕ β) S),
      (mvPolyWittVector p K (x ∘ Sum.inl) den).coeff 0 ≠ 0 →
      (∀ l, mvPolyWittVector p K (x ∘ Sum.inl) den * x (.inr l) = mvPolyWittVector p K (x ∘ Sum.inl) (num l)) →
      ev K _ x A = 0) :
    EvalCond p K n den num A := by
  intro S _ _ x h0 hrel
  let j : S →ₐ[K] AlgebraicClosure S := IsScalarTower.toAlgHom K S (AlgebraicClosure S)
  have hj : Function.Injective j := j.toRingHom.injective
  have hmapAux : ∀ F, mvPolyWittVector p K (Pt.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) F =
      WittVector.map (j : S →+* AlgebraicClosure S) (mvPolyWittVector p K (x ∘ Sum.inl) F) := by
    intro F
    have : mvPolyWittVector p K (Pt.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) =
        (WittVector.map (j : S →+* AlgebraicClosure S)).comp (mvPolyWittVector p K (x ∘ Sum.inl)) := by
      refine ringHom_ext (fun c => ?_) fun a => ?_
      · ext i
        simp [mvPolyWittVector, WittVector.map_coeff]
      · simp [mvPolyWittVector, Pt.map]
    rw [this]
    rfl
  have key := h (AlgebraicClosure S) (Pt.map (j : S →+* AlgebraicClosure S) x)
    (by rw [hmapAux, WittVector.map_coeff]; exact (map_ne_zero_iff _ hj).2 h0)
    (fun l => by rw [hmapAux, hmapAux, ← hrel l, map_mul]; rfl)
  rw [← sfE] at key
  exact hj (by rw [key, map_zero])
/-- 改写后证明乘积恒等式。 -/
theorem mulEqY {R : Type} [CommRing R] {u v : R} (h : v * u = 1) (y : R) :
    u * (v * y) = y := by
  rw [← mul_assoc, mul_comm u v, h, one_mul]
/-- 由hy.map推出系数非零。 -/
theorem coeffNeZero {S : Type} [Field S] {y : WittVector p S} (hy : IsUnit y) :
    y.coeff 0 ≠ 0 :=
  (hy.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero
/-- 验证Function.Injective。 -/
theorem injectiveAux_22 {σ ν φ : Type} :
    Function.Injective (LeadInlCarrier.isOfFinOrderEqValuationEq (σ := σ) (ν := ν) (φ := φ)) := by
  rintro (_ | a) (_ | b) h <;> simp_all [LeadInlCarrier.isOfFinOrderEqValuationEq]
/-- 定义inlInr_26的取值规则。 -/
def inlInr_26 {ι ζ φ : Type} (s : Bool) (f : φ) : Option ζ → LeadInlCarrier ι φ ⊕ InrInlCarrier ζ φ
  | none => .inl (LeadInlCarrier.polynomialMvPoly_5 f s)
  | some i => .inr (some (f, s, i))
/-- 由inlInr_26推出Function.Injective。 -/
theorem injectiveInlInr {ι ζ φ : Type} (s : Bool) (f : φ) :
    Function.Injective (inlInr_26 (ι := ι) (ζ := ζ) s f) := by
  rintro (_ | a) (_ | b) h <;> simp_all [inlInr_26]
section SubgroupCoreCondCond
variable (p K n) {ι ζ φ : Type} [Fintype φ]
/-- 以求和定义cexpAux_3。 -/
def cexpAux_3 (j : Fin 4) (s : Bool) (R' : φ → MatCoeffCarrier K n (Option ζ)) :
    MatCoeffCarrier K n (LeadInlCarrier ι φ ⊕ InrInlCarrier ζ φ) :=
  ∑ f, grpOverInr p K n (.inl (.inr (.inl (f, j)))) * pull p K n (inlInr_26 s f) (R' f)
/-- 由grpOverInr构造inlInr_32。 -/
def inlInr_32 (R' : φ → MatCoeffCarrier K n (Option ζ)) : MatCoeffCarrier K n (LeadInlCarrier ι φ ⊕ InrInlCarrier ζ φ) :=
  grpOverInr p K n (.inl (.inr (.inr 1))) * cexpAux_3 p K n 2 true R'
/-- 由cexpAux_3构造cexpInr。 -/
def cexpInr (R' : φ → MatCoeffCarrier K n (Option ζ)) : MatCoeffCarrier K n (LeadInlCarrier ι φ ⊕ InrInlCarrier ζ φ) :=
  cexpAux_3 p K n 3 false R' + grpOverInr p K n (.inr none) * cexpAux_3 p K n 2 true R'
/-- 逐点定义aevalEqCof。 -/
def aevalEqCof {γ σ ν : Type} (c' : Option γ → WittVector p K)
    (cof : MvPolynomial (Option γ ⊕ LeadInlCarrier (σ ⊕ ν) φ) ℤ)
    (A' : MatCoeffCarrier K n (Option σ)) : MatCoeffCarrier K n (LeadInlCarrier (σ ⊕ ν) φ) :=
  (mvPolyWittVector p K (fun a => aevalId p _ K a) (specialize c' cof)).coeff 0 ^ p ^ (n - 1) *
    pull p K n LeadInlCarrier.isOfFinOrderEqValuationEq A'
end SubgroupCoreCondCond
end Arithmetic.V.AlgOfSizeQuotOfSizeCond.DenCofCond
namespace Arithmetic.V.AlgOfSizeQuotOfSizeCond
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.V DenCofCond
end Arithmetic.V.AlgOfSizeQuotOfSizeCond
end
end
section
noncomputable section
namespace Arithmetic.V.AlgOfSizeQuotOfSizeCond
open MvPolynomial
namespace AlgebraicNumbersPlaceCond_4
/-- 化简后证明evalAt恒等式。 -/
theorem derivationEqElim {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (v : γ ⊕ ι) :
    evalAt c x (X v) = Sum.elim c x v := by
  simp [evalAt]
/-- 改写后证明evalOver恒等式。 -/
theorem derivationEq_10 {γ ι ζ φ : Type} (𝒜 : UniformlyEncardCond γ ι ζ φ)
    (hW : 𝒜.W.natDegree = 1)
    {R : Type} [CommRing R] (c : γ → R) (t : ι → R) (Θ : R) (h : evalOver c t Θ 𝒜.W = 0)
    (q : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalOver c t Θ q = evalAt c t (q.eval (-𝒜.W.coeff 0)) := by
  have h1 : 𝒜.W.coeff 1 = 1 := by
    have := 𝒜.monic.leadingCoeff
    rwa [Polynomial.leadingCoeff, hW] at this
  have hΘ : Θ = evalAt c t (-𝒜.W.coeff 0) := by
    rw [evalOver, Polynomial.eq_X_add_C_of_natDegree_le_one hW.le, h1] at h
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_X, map_one,
      one_mul] at h
    rw [map_neg]
    linear_combination h
  rw [hΘ, evalOver, Polynomial.eval₂_at_apply]
/-- 由mul_left_cancel推出乘积恒等式。 -/
theorem mulIff_6 {R : Type} [CommRing R] {d u n a b : R} (hd : IsUnit d) (hu : IsUnit u)
    (hn : u * n = d * b) :
    d * a = n ↔ u * a = b := by
  constructor
  · intro h
    apply hd.mul_left_cancel
    linear_combination u * h + hn
  · intro h
    apply hu.mul_left_cancel
    linear_combination d * h - hn
/-- 改写后证明乘积恒等式。 -/
theorem mulIffAdd {R : Type} [CommRing R] {d u s n a m v : R} (hd : IsUnit d)
    (hus : IsUnit (u * s))
    (hn : u * s * n = d * (m * s - u * v)) : d * a = n ↔ m * s = u * (v + a * s) := by
  rw [mulIff_6 hd hus hn]
  constructor <;> intro h <;> linear_combination -h
end AlgebraicNumbersPlaceCond_4
end Arithmetic.V.AlgOfSizeQuotOfSizeCond
end
end
end

/- P.M58000 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
section
noncomputable section
namespace Arithmetic.V.EffectiveForm
open AbcStatement NumberField Height MvPolynomial Module
open Arithmetic.submoduleMatrix.Core (BinGauss)
/-- 要求基数的上界。 -/
def CardBoundedDegreeCond (g : ℕ) {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ}
    (𝓜 : BinGauss γ s Φ B) : Prop :=
  s + Fintype.card γ + Fintype.card Φ + Fintype.card B ≤ g ∧ BddDegA g 𝓜.dl ∧ PolyDegreeBound g 𝓜.W ∧
    (∀ f, PolyDegreeBound g (𝓜.el f)) ∧ ∀ β, BddDegA g (𝓜.P β)
/-- 汇集γ、U等数据。 -/
structure RationalChart (σ : Type) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  U : Finset γ
  H : γ → MvPolynomial γ ℤ
  T : Finset σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ
/-- 给出Fintype的实例。 -/
instance {σ : Type} (obj : RationalChart σ) : Fintype obj.γ := obj.fintype
/-- 要求基数的上界。 -/
def RationalChart.CardAbs {σ : Type} (S : RationalChart σ) (g : ℕ) : Prop :=
  Fintype.card S.γ ≤ g ∧ (∀ j, BddDegA g (S.H j)) ∧ ∀ i, BddDegA g (S.R i)
/-- 逐点定义该量。 -/
def RationalChart.vEqAlgebraicIndependent {σ F : Type} (S : RationalChart σ) (c : S.γ → F) (t : σ → F) : S.U ⊕ S.T → F :=
  Sum.elim (fun j => c j) fun i => t i
/-- 要求ht的上界。 -/
def NumberFieldQuotOfSizeCond (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι]
    (w : ι → F) (x : F),
  QuotOfSizeCore g w x → ht x ≤ G g * (1 + ∑ l, ht (w l))
end Arithmetic.V.EffectiveForm
end
end
end

/- P.M10859 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
section
noncomputable section
namespace Arithmetic.V.EffectiveForm.MatFld
open APF APF.PPM.WCP MvPolynomial NumberField Module AbcStatement Arithmetic.submoduleMatrix.RationalPointAux
  Arithmetic.V.AlgOfSizeQuotOfSizeCond
open Arithmetic.modularCard (localHeight logDiscr)
open Fintype (card)
variable (G : ℕ → ℕ)
/-- 要求BddDegA等条件同时成立。 -/
def BoundedDegreeCond_2 (g : ℕ) {γ ι ζ φ : Type} (𝒜 : UniformlyEncardCond γ ι ζ φ) : Prop :=
  BddDegA g 𝒜.D ∧ PolyDegreeBound g 𝒜.W ∧ (∀ f i, PolyDegreeBound g (𝒜.z f i)) ∧ ∀ f, PolyDegreeBound g (𝒜.β f)
/-- 要求MvPolyAevalCond_2。 -/
def NumberFieldInfinitePlaceCond_3 {γ σ ν ζ φ : Type} (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ))
    (d e : ℕ) (δ C r ρ : ℝ) :
    Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
      1 + Real.log |(discr F : ℝ)| ≤ ρ * J → AevalCond_2 I c → (∀ g, ht (c g) ≤ ρ * J) →
          (∀ l, ht (t l) ≤ C * J) →
      ht ϑ ≤ C * J → evalAt c t 𝒜.D ≠ 0 → evalOver c t ϑ 𝒜.W = 0 →
          (∀ f, evalOver c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i, w (evalOver c t ϑ (𝒜.z (b w) i) / evalAt c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i, v (evalOver c t ϑ (𝒜.z (a v) i) / evalAt c t 𝒜.D) ≤ 1) →
      δ * J ≤ infinitePlaceMult_2 (fun f => evalOver c t ϑ (𝒜.β f) / evalAt c t 𝒜.D) a b →
      MvPolyAevalCond_2 e (r * J) fun l => t (.inl l)
/-- 要求所需的ρ存在。 -/
def IdealMvPolyCond_22 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
      (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d g : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n →
        𝒜.CharZeroMvPolyCond_2 I →
    𝒜.AlgebraMapRedCond I n k e → n + k + e + d + card γ + card σ + card ν + card ζ + card φ ≤ g →
        BoundedDegreeCond_2 g 𝒜 →
    1 ≤ g * δ → C ≤ g → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ NumberFieldInfinitePlaceCond_3 𝒜 I d e δ C r ρ
/-- 要求所需的t存在。 -/
def PrimeCharPCond_23 : Prop := ∀ n N : ℕ, 0 < n → ∃ t ≤ G (n + N), ∀ k κ a : ℕ, ∃ E k' : ℕ,
  E + k' ≤ G (n + N + k + κ + a) ∧ ∀ (p : ℕ) [Fact p.Prime]
  (K α β σ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ),
      den.totalDegree ≤ N →
  (∀ l, (num l).totalDegree ≤ N) → aevalEqInl p K n (β := β) den ≠ 0 → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
  MvPDen p K n den num e u τ γ κ k → SubmDenCond p K n den num e u τ (a * γ + t₀ * t) a a κ E k'
/-- 要求所需的ρ存在。 -/
def DenMvPolyCond_7 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
  (n k d κ g : ℕ) (r : ℝ),
  0 < n → 0 < k → n + k + d + κ + card γ + card α + card β + card σ ≤ g → BddDegA g den →
  (∀ l, BddDegA g (num l)) → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    NumberFieldDenMvPolyCofData den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1 / k) * J ≤
        intHt (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (ResGeo.PFC p),
      MvPDen p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    MvPolyHomogCond_5 κ (r * J) fun i => z (.inl (e i))
/-- 要求所需的C存在。 -/
def CardNumberFieldCond_4 : Prop := ∀ (d : ℕ) (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ, C ≤
    G (d + card μ) ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L →
  (∀ i, localHeight (y i) ≤ Y) → L + Y + C * logDiscr F ≤ Real.log w →
  (∀ c : μ → 𝓞 F, (∀ i, localHeight (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠
        0 ∧ ∀ b i,
      localHeight (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * logDiscr F ∧
      localHeight (t b) ≤ 2 * Real.log w ∧ localHeight (v b i) ≤ 2 * Real.log w
/-- 要求CommRing等条件同时成立。 -/
def MvPolyBoundedDegreeCond_2 : Prop := ∀ (γ α : Type) (f : MvPolynomial (γ ⊕ α) ℤ) (g : ℕ), BddDegA g f →
  (∀ (R : Type) [CommRing R] (c : γ → R), (specialize c f).totalDegree ≤ g) ∧
  ∀ (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (L : ℝ), 1 ≤ L → (∀ j, localHeight (c j) ≤ L) →
    (∀ a, localHeight ((specialize c f).coeff a) ≤ G g * L) ∧ ∀ x : α → 𝓞 F, (∀ l, localHeight (x l) ≤ L) →
        localHeight (evalAt c x f) ≤ G g * L
/-- 要求所需的y存在。 -/
def NumberFieldFinrankCond_36 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F) (m : ℤ), m ≠ 0 →
  ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ localHeight y ≤ intHt m + G (finrank ℚ F) * logDiscr F
/-- 要求所需的c₀存在。 -/
def PrimeDenCond : Prop := ∀ (d N n k a a' κ E : ℕ), 0 < n → ∃ c₀ ≤
    G (d + N + n + k + a + a' + κ + E),
  ∀ Γ : ℕ → ℕ, ∀ k' ≥ G (d + N + n + k + a + a' + κ + E + ∑ j ∈ Finset.range d, Γ j),
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
      [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K))
    (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (mon : μ → σ →₀ ℕ) (τ : ArithCarrier_2 α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ),
    (∀ i, (den i).totalDegree ≤ N) → Function.Injective mon →
        (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ i, SubmDenCond p K n (den i) (num i) e u (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ γ 0 →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1),
        ((a' + Γ i) * s + Γ i * (d - 1) * τ (.inr (.inl 3))) ≤ γ (j + 1)) →
    ∀ x : Pt p (ArithCarrier_2 α β μ × Fin d) K,
      (∀ Q ∈ null (ι := ArithCarrier_2 α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d)
          (φ := Unit) p K n k'
        (fun q => eval₂ (WittVector.map C)
            (fun l => aevalId p (fun _ : ArithCarrier_2 α β μ × Fin d => n) K (l, q.2))
          (mvPolyAux_28 (den q.2) (num q.2) e u a E mon q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, grpOver p _ K (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^ (if j =
            0 then 1 else Γ (j - 1)))
        (d + 1), ev K _ x Q = 0) →
      ∃ i, (x (.inr (.inl 1), i) * eval (fun l => x (.inl (.inl l), i)) (den i) * x
          (.inr (.inl 3), i) *
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det).coeff 0 = 0
/-- 要求所需的N存在。 -/
def CardNumberFieldCond : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (d A g : ℕ) (C : ℝ),
    card ζ + card φ + d + A ≤ g →
  C ≤ g → ∃ N ≤ G g,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), logDiscr F ≤ J → (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ localHeight (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ localHeight (w f s i) ≤ ν) ∧
      (∀ f, localHeight (y f) ≤ ν' ∧ localHeight (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧ localHeight U ≤
          N * J ∧ M ≠ 0 ∧
      localHeight M ≤ N * logDiscr F ∧ localHeight μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      d * (ν' + A * ν) + infinitePlaceMult_2 β a b ≤ intHt (Algebra.norm ℤ U) + N * logDiscr F
/-- 要求所需的den存在。 -/
def NatDegreeCardCond : Prop := ∀ (γ ι ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : UniformlyEncardCond γ ι ζ φ)
    (A e g : ℕ),
  𝒜.W.natDegree = 1 → A + e + card ζ + card φ ≤ g → BoundedDegreeCond_2 g 𝒜 →
  ∃ den cof num, BddDegA (G g) den ∧ BddDegA (G g) cof ∧ (∀ l, BddDegA (G g) (num l)) ∧
      XEqGetCond 𝒜 A e den cof num
/-- 要求MvPDen。 -/
def DenCofCond_3 : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (n k e g : ℕ) den cof num, 0 < n → 𝒜.W.natDegree = 1 →
      XEqGetCond 𝒜 (n * k) e den cof num →
  n + k + e + card σ + card ν + card ζ + card φ ≤ g → BoundedDegreeCond_2 g 𝒜 → BddDegA g den →
      BddDegA g cof →
  (∀ l, BddDegA g (num l)) → ∀ (p : ℕ) [Fact p.Prime]
      (c' : Option γ → WittVector p (ResGeo.PFC p))
    (c : γ → WittVector p (ResGeo.PFC p)), (∀ g, c' (some g) = c' none * c g) →
    ∀ (m : ℕ) (Q A : Fin m → MatCoeffCarrier (ResGeo.PFC p) n σ) (R : Fin m → φ → MatCoeffCarrier (ResGeo.PFC p) n ζ)
      (h : MvPolynomial σ (ResGeo.PFC p)), h ≠ 0 → h.totalDegree ≤ e → grpOver p _ _ h = ∑ i,
          A i * Q i →
    (∀ i, A i ∈ smDep p _ _ 1 k ∧ ∀ f, R i f ∈ smDep p _ _ 1 k ∧ 𝒜.FpDual p n c f (Q i) (R i f)) →
    ∀ (τ : LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ → ℝ) (s s' : ℝ), 0 ≤ s →
        (∀ f, τ (.inl (LeadInlCarrier.polynomialMvPoly_5 f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ G g, MvPDen p _ n (specialize c' den) (fun l => specialize c' (num l)) LeadInlCarrier.isOfFinOrderEqValuationEq
        (.inr (.inr 0)) τ
      (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k''
/-- 要求IdealMvPolyCond_22。 -/
def EffectiveFormLiftCond : Prop := NumberFieldLogCond_2 → ∀ G G', Lift G G' → DenMvPolyCond_7 G → CardNumberFieldCond G →
  NatDegreeCardCond G → DenCofCond_3 G → MvPolyBoundedDegreeCond_2 G → NumberFieldQuotOfSizeCond G →
      IdealMvPolyCond_22 G' (· = 1)
end Arithmetic.V.EffectiveForm.MatFld
end
end
end

/- P.M46618 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
section
noncomputable section
namespace Arithmetic.V.FinitePlaceCore
open APF APF.PPM.WCP NumberField Module AbcStatement
open Arithmetic.submoduleMatrix.Core (BinGauss)
/-- 要求所需的Q存在。 -/
def PrimeWittVectorCond_4 {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (𝒞 : Set (FrameTopSideSideData Φ B s)) (l D n k p₀ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ c : γ → WittVector p (ResGeo.PFC p), AevalCond_2 I c →
    ∃ Q : psIdl (ResGeo.PFC p) fun _ : Fin s => n, Q ≠ 0 ∧ Q ∈ smDep p _ _ 1 k ∧
      ∀ κ ∈ 𝒞, ∃ R, R ∈ smDep p _ _ 1 k ∧ κ.FpDual 𝓜 l D p n c Q R
end Arithmetic.V.FinitePlaceCore
end
end
section
noncomputable section
namespace Arithmetic.V.FinitePlaceCore
open APF APF.PPM.WCP NumberField Module AbcStatement Height
/-- 改写后证明Function.support。 -/
theorem supportGtLog_6 {F φ : Type} [Field F] [NumberField F] [Finite φ] (x : φ → F)
    (hx : ∀ f, x f ≠ 0) (b : FinitePlace F → φ) :
    (Function.support fun w : FinitePlace F => Real.log (w (x (b w)))).Finite := by
  refine (Set.finite_iUnion (f := fun f => Function.mulSupport fun w : FinitePlace F => w (x f))
    fun f => FinitePlace.hasFiniteMulSupport (hx f)).subset fun w hw => Set.mem_iUnion.2 ⟨b w, ?_⟩
  rw [Function.mem_support] at hw
  rw [Function.mem_mulSupport]
  intro h1
  exact hw (by rw [h1, Real.log_one])
/-- 整理多项式得幂恒等式。 -/
theorem powEqAdd_2 {F φ : Type} [Field F] [NumberField F] [Finite φ] (x y : φ → F)
    (hx : ∀ f, x f ≠ 0)
    (hy : ∀ f, y f ≠ 0) (m k : ℕ) (a : InfinitePlace F → φ) (b : FinitePlace F → φ) :
    infinitePlaceMult_2 (fun f => x f ^ m * y f ^ k) a b = m * infinitePlaceMult_2 x a b + k * infinitePlaceMult_2 y a b := by
  have key : ∀ r t : ℝ, r ≠ 0 → t ≠ 0 → Real.log (r ^ m * t ^ k) =
      m * Real.log r + k * Real.log t :=
    fun r t hr ht0Aux => by rw [Real.log_mul (pow_ne_zero _ hr) (pow_ne_zero _ ht0Aux), Real.log_pow,
                               Real.log_pow]
  have e1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (x (a v) ^ m * y (a v) ^ k)) =
      m * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (x (a v))) +
        k * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (y (a v))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_mul, map_pow, map_pow, key _ _ (InfinitePlace.pos_iff.2 (hx _)).ne'
        (InfinitePlace.pos_iff.2 (hy _)).ne']
    ring
  have hs : ∀ (z : φ → F) (c : ℝ), (∀ f, z f ≠ 0) →
      (Function.support fun w : FinitePlace F => c * Real.log (w (z (b w)))).Finite := fun z c hz =>
    (supportGtLog_6 z hz b).subset fun w hw => by
      rw [Function.mem_support] at hw ⊢
      exact right_ne_zero_of_mul hw
  have e2 : ∑ᶠ w : FinitePlace F, Real.log (w (x (b w) ^ m * y (b w) ^ k)) =
      m * ∑ᶠ w : FinitePlace F, Real.log (w (x (b w))) + k * ∑ᶠ w : FinitePlace F,
          Real.log (w (y (b w))) := by
    rw [mul_finsum, mul_finsum, ← finsum_add_distrib (hs x m hx) (hs y k hy)]
    refine finsum_congr fun w => ?_
    rw [map_mul, map_pow, map_pow, key _ _ (FinitePlace.pos_iff.2 (hx _)).ne'
        (FinitePlace.pos_iff.2 (hy _)).ne']
  simp only [infinitePlaceMult_2]
  rw [e1, e2]
  ring
/-- 由hfin推出对数的上界。 -/
theorem infinitePlaceLeLogHeight_2 (sizes : NumberFieldInfinitePlaceCond_4) {F Φ : Type} [Field F] [NumberField F]
    [Fintype Φ]
    (v : Φ → F) (hvAux : ∀ g, v g ≠ 0) (a : InfinitePlace F → Φ) (b : FinitePlace F → Φ) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (v (a w))) + ∑ᶠ w : FinitePlace F,
        Real.log (w (v (b w))) ≤
      ∑ g, logHeight₁ (v g) := by
  obtain ⟨hfin, hle⟩ := sizes F Φ v a b
  have hlpAux : ∀ r : ℝ, Real.log r ≤ Real.posLog r :=
      fun r => show Real.log r ≤ max 0 (Real.log r) from le_max_right _ _
  refine le_trans (add_le_add ?_ ?_) hle
  · exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hlpAux _) (Nat.cast_nonneg _)
  · exact finsum_le_finsum (supportGtLog_6 v hvAux b) hfin fun w => hlpAux _
end Arithmetic.V.FinitePlaceCore
end
end
end

/- P.M06147 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
section
noncomputable section
namespace Arithmetic.V.EffectiveForm.MatFld
open APF APF.PPM.WCP NumberField Module AbcStatement Arithmetic.V.UniformlyEncardCond Arithmetic.V.FinitePlaceCore
  Arithmetic.V.TaylorExpansionCore
open Arithmetic.submoduleMatrix.Core (BinGauss rowAux)
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier BallEtaleSizedIteratesData)
open Arithmetic.submoduleMatrix.SubgroupCoreCondCond (GenFrRootJacData)
open Fintype (card)
variable (G : ℕ → ℕ)
section Covers
open Polynomial
/-- 要求所需的τ存在。 -/
def MvPolyBoundedDegreeCond_5 : Prop := ∀ N E : ℕ, ∃ τ : MvPolynomial (Fin N) ℤ, BddDegA (G (N + E)) τ ∧
    MvPolyAevalCond_6 E τ
/-- 要求存在性。 -/
def MvPolyNatDegreeCond : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ)
    (M g : ℕ)
  (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ), M + card ζ + card φ ≤ g → BoundedDegreeCond_2 g 𝒜 → BddDegA g τ →
    ∃ ℬ, BoundedDegreeCond_2 (G g) ℬ ∧ ElimInrH 𝒜 M τ ℬ
/-- 要求该结论。 -/
def IdealMvPolyCond_9 : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ))
  (M E : ℕ) τ ℬ (d e : ℕ) (δ C r ρ : ℝ), 0 < E → 𝒜.CharZeroMvPolyCond_2 I → MvPolyAevalCond_6 E τ → ElimInrH 𝒜 M τ ℬ →
    NumberFieldInfinitePlaceCond_3 ℬ I d e δ C r ρ → NumberFieldInfinitePlaceCond_3 𝒜 I d e δ C r ρ
end Covers
open MvPolynomial
/-- 要求所需的N存在。 -/
def ModelIdealCond : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ)
    (𝓜 : BinGauss γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), AevalCondIsUnitCond 𝓜 I → AevalCondIsUnitCond_2 𝓜 I → CardBoundedDegreeCond g 𝓜 →
      ∃ N ≤ G g,
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n t : ℕ)
    (c : γ → WittVector p K), 0 < n → AevalCond_2 I c → ∃ ρ :
        Pt p Φ (psIdl (MatCoeffCarrier K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧ ∀ J,
          ((ρ f).coeff j).coeff J ∈ smDep p _ K 1 (N * idlEqP p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : Pt p (Fin s) A) (Θ : WittVector p A)
          (v : Pt p Φ A),
        IsPointAux 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : ProjH fun _ : Fin s => n, t ≤ idlEqP p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (carrierA : WittVector p A) (v' : Pt p Φ A),
          IsPointAux 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) carrierA v' ∧ ∀ f,
              rowAux n (v' f) (v f *
            (1 + WittVector.map (eval₂Hom (ev K _ v).toRingHom fun x =>
                (ε x.1.1).coeff x.1.2) (ρ f)))
end Arithmetic.V.EffectiveForm.MatFld
end
end
end
