import Conjectures.Goldbach.AlreadFieldsDiscriminant.LipschitzStepBounds
import Conjectures.Goldbach.AlreadFieldsDiscriminant.BinaryFormAbc2

/-!
数域 abc 不等式，判别式项与次数项的分离。
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
移植至 4.36.0，沿用有理数证明中的公共结构，改写记号和实例，并补充中文说明。
原文件位于 Arithmetic/project-13/src 下，各节前的编号对应原路径。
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

/- P.M24989 -/
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open MvPolynomial NumberField Module
namespace NumberFieldMvPolyCond_26
variable {F : Type} [Field F]
/-- 化简后证明和式的上界。 -/
private theorem addBound_88 (w : InfinitePlace F) (a b : F) : w (a + b) ≤ w a + w b := by
  simpa only [InfinitePlace.coe_apply] using w.1.add_le a b
/-- 改写后证明差的上界。 -/
private theorem subLeMax (w : InfinitePlace F) (a b : F) : w (a - b) ≤ w a + w b := by
  have h := w.1.add_le a (-b)
  rw [AbsoluteValue.map_neg] at h
  simpa only [InfinitePlace.coe_apply, sub_eq_add_neg] using h
/-- 改写后证明乘积恒等式。 -/
private theorem mulEq_450 (w : InfinitePlace F) (k : ℕ) (a : F) : w (k * a) = k * w a := by
  rw [map_mul, InfinitePlace.map_natCast]
/-- 改写后证明乘积的上界。 -/
private theorem addBound_314 (w : InfinitePlace F) (j : ℕ) (x y : F) : w (x + j * y) ≤
    w x + j * w y :=
  (addBound_88 w x _).trans_eq (by rw [mulEq_450])
/-- 以求和定义polynomialAux_47。 -/
def polynomialAux_47 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) : Polynomial R :=
  ∑ m ∈ G.support, Polynomial.C (G.coeff m) * Polynomial.X ^ (m 0)
/-- 化简后证明求值恒等式。 -/
theorem polynomialEqRangeCoeff {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (c : R) :
    (polynomialAux_47 G).eval c = rangeCoeff G c 1 := by
  simp [polynomialAux_47, rangeCoeff, MvPolynomial.eval_eq', Polynomial.eval_finsetSum, Fin.prod_univ_two]
/-- 改写后证明Finsupp.degree恒等式。 -/
theorem finsuppEqAdd_5 (m : Fin 2 →₀ ℕ) : Finsupp.degree m = m 0 + m 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
/-- 用反证法证明和式恒等式。 -/
theorem addEqQ_4 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q)
    {m : Fin 2 →₀ ℕ} (hm : G.coeff m ≠ 0) : m 0 + m 1 = q := by
  rw [← finsuppEqAdd_5]
  by_contra h
  exact hm (hG.coeff_eq_zero h)
/-- 由整数约束推出polynomialAux_47的上界。 -/
theorem polynomialLeQ {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) : (polynomialAux_47 G).natDegree ≤ q := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  have h := addEqQ_4 hG (MvPolynomial.mem_support_iff.mp hm)
  omega
/-- 化简后证明系数恒等式。 -/
theorem polynomialEqSupport_3 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (k : ℕ) :
    (polynomialAux_47 G).coeff k = ∑ m ∈ G.support, if k = m 0 then G.coeff m else 0 := by
  simp [polynomialAux_47]
/-- 用外延性验证polynomialAux_47非零。 -/
theorem polynomialNeZero_6 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) (h0 : G ≠ 0) : polynomialAux_47 G ≠ 0 := by
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.ne_zero_iff.mp h0
  intro hP
  have hc := congrArg (fun P => AddMonoidAlgebra.coeff P (m₀ 0)) hP
  simp only [polynomialEqSupport_3, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single m₀] at hc
  · simp only [↓reduceIte] at hc
    exact hm₀ hc
  · intro m hm hNeA
    rw [ite_eq_right_iff]
    intro heq
    have h1 := addEqQ_4 hG (MvPolynomial.mem_support_iff.mp hm)
    have h2 := addEqQ_4 hG hm₀
    refine absurd ?_ hNeA
    ext i
    fin_cases i
    · exact heq.symm
    · simp only [Fin.mk_one]
      omega
  · intro hm
    exact absurd (MvPolynomial.mem_support_iff.mpr hm₀) hm
open Classical in
/-- 逐步推得基数的上界。 -/
theorem sumEqCard_5 [NumberField F] {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)}
    (hG : G.IsHomogeneous q) (h0 : G ≠ 0)
    (s : Finset ℕ) : (s.filter fun j : ℕ => rangeCoeff G (-(j : 𝓞 F)) 1 = 0).card ≤ q := by
  classical
  have hP := polynomialNeZero_6 hG h0
  calc _ ≤ (polynomialAux_47 G).roots.toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun j : ℕ => -(j : 𝓞 F)) ?_ ?_
        · intro j hj
          simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hj
          simp [Polynomial.mem_roots hP, polynomialEqRangeCoeff, hj.2]
        · intro a _ b _ hab
          simpa using hab
    _ ≤ (polynomialAux_47 G).roots.card := Multiset.toFinset_card_le _
    _ ≤ (polynomialAux_47 G).natDegree := Polynomial.card_roots' _
    _ ≤ q := polynomialLeQ hG
/-- 改写后证明基数的上界。 -/
theorem cardLeFinrank_5 [NumberField F] : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  rw [← InfinitePlace.sum_mult_eq, Fintype.card_eq_sum_ones]
  exact Finset.sum_le_sum fun w _ => InfinitePlace.mult_pos
/-- 由多项式不等式推出该结论。 -/
theorem castSubMulEq (w : InfinitePlace F) (x y : F) {n j j' : ℕ} (hj' : j' < n + 1) (hlt : j < j')
    (h : 2 * (n + 1) * w (x + j * y) < max (w x) (w y))
    (h' : 2 * (n + 1) * w (x + j' * y) < max (w x) (w y)) : False := by
  have hy : w y ≤ w (x + j' * y) + w (x + j * y) := by
    have e : (((j' - j : ℕ) : F)) * y = (x + j' * y) - (x + j * y) := by
      push_cast [Nat.cast_sub hlt.le]
      ring
    have h1 := subLeMax w (x + j' * y) (x + j * y)
    rw [← e, mulEq_450] at h1
    have h2 : (1 : ℝ) ≤ ((j' - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j' - j)
    nlinarith [apply_nonneg w y]
  have hx : w x ≤ w (x + j * y) + j * w y := by
    have h1 := subLeMax w (x + j * y) (j * y)
    rwa [add_sub_cancel_right, mulEq_450] at h1
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast (by omega : j ≤ n)
  have hA := apply_nonneg w (x + j * y)
  have hB := apply_nonneg w (x + j' * y)
  have hM : max (w x) (w y) ≤ (n + 1) * (w (x + j * y) + w (x + j' * y)) := by
    refine max_le ?_ ?_
    · nlinarith [apply_nonneg w y]
    · nlinarith
  nlinarith
/-- 用反证法证明基数至多为一。 -/
theorem rangeLeOne_2 (w : InfinitePlace F) (x y : F) (n : ℕ) :
    ((Finset.range (n + 1)).filter fun j : ℕ =>
        2 * (n + 1) * w (x + j * y) < max (w x) (w y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_range] at ha hb
  by_contra hNeA
  rcases lt_or_gt_of_ne hNeA with hab | hab
  · exact castSubMulEq w x y hb.1 hab ha.2 hb.2
  · exact castSubMulEq w x y ha.1 hab hb.2 ha.2
/-- 用反证法证明对数的上界。 -/
theorem logBound_277 {H M A c : ℝ} (hM0Aux : 0 ≤ M) (hA : M = 0 → A = 0) (hMc : M ≤ c * A) (hc : 1 ≤ c)
    (hH : H ≤ Real.log M) : H - Real.log c ≤ Real.log A := by
  rcases eq_or_lt_of_le hM0Aux with h0 | hpos
  · rw [hA h0.symm, Real.log_zero]
    rw [← h0, Real.log_zero] at hH
    linarith [Real.log_nonneg hc]
  · have hToRealEqENNReal : 0 < A := by
      by_contra hle
      nlinarith
    have := Real.log_le_log hpos hMc
    rw [Real.log_mul (by positivity) hToRealEqENNReal.ne'] at this
    linarith
end NumberFieldMvPolyCond_26
open NumberFieldMvPolyCond_26 in
/-- 由线性关系推出该结论。 -/
theorem finrankSmall : NumberFieldMvPolyCond_26 := by
  intro F _ _ q G hG0Aux hG x y H hH
  classical
  let n := finrank ℚ F + q
  let small : InfinitePlace F → Finset ℕ := fun w =>
    (Finset.range (n + 1)).filter fun j : ℕ =>
        2 * (n + 1) * w ((x : F) + j * y) < max (w (x : F)) (w (y : F))
  let zeros : Finset ℕ := (Finset.range (n + 1)).filter fun j : ℕ => rangeCoeff G (-(j : 𝓞 F)) 1 = 0
  have hcard : (zeros ∪ Finset.univ.biUnion small).card < (Finset.range (n + 1)).card := by
    rw [Finset.card_range]
    have h1 : (Finset.univ.biUnion small).card ≤ finrank ℚ F :=
      (Finset.card_biUnion_le).trans ((Finset.sum_le_sum fun w _ => rangeLeOne_2 w _ _ n).trans
        (by simpa using cardLeFinrank_5 (F := F)))
    have h2 : zeros.card ≤ q := sumEqCard_5 hG hG0Aux _
    have := Finset.card_union_le zeros (Finset.univ.biUnion small)
    omega
  obtain ⟨j, hj, hExistsMemNotMemOfCardLtCardHcard⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, not_or,
      not_exists] at hExistsMemNotMemOfCardLtCardHcard
  have hjn : j < n + 1 := Finset.mem_range.mp hj
  refine ⟨j, by omega, fun hz => hExistsMemNotMemOfCardLtCardHcard.1 (Finset.mem_filter.mpr ⟨hj, hz⟩), fun w => ?_⟩
  have hw : ¬ 2 * (n + 1) * w ((x : F) + j * y) < max (w (x : F)) (w (y : F)) :=
    fun hlt => hExistsMemNotMemOfCardLtCardHcard.2 w (Finset.mem_filter.mpr ⟨hj, hlt⟩)
  have hcast : ((n : ℕ) : ℝ) + 1 = (finrank ℚ F : ℝ) + q + 1 := by push_cast [n]; ring
  refine logBound_277 (le_max_of_le_left (apply_nonneg w _)) (fun h0 => ?_) ?_ ?_ (hH w)
  · have hx : w (x : F) = 0 := le_antisymm (h0 ▸ le_max_left _ _) (apply_nonneg w _)
    have hy : w (y : F) = 0 := le_antisymm (h0 ▸ le_max_right _ _) (apply_nonneg w _)
    have := addBound_314 w j x y
    rw [hx, hy, mul_zero, add_zero] at this
    exact le_antisymm this (apply_nonneg w _)
  · rw [← hcast]
    exact not_lt.mp hw
  · rw [← hcast]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
end Arithmetic.HomogSquarefreeCond
end
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open MvPolynomial NumberField Arithmetic.modularCard
variable {F : Type} [Field F] [NumberField F]
/-- 化简后证明共轭绝对值为零。 -/
private theorem houseEqZero_2 : house (((0 : 𝓞 F)) : F) = 0 := by
  have h := house_intCast (K := F) 0
  simp only [Int.cast_zero, abs_zero] at h
  simpa using h
/-- 以求和定义supportHouse。 -/
private def supportHouse (P : MvPolynomial (Fin 2) (𝓞 F)) : ℝ :=
  ∑ m ∈ P.support, house ((P.coeff m : 𝓞 F) : F)
/-- 由sum_nonneg推出supportHouse非负。 -/
private theorem supportHouseNonneg (P : MvPolynomial (Fin 2) (𝓞 F)) : 0 ≤ supportHouse P :=
  Finset.sum_nonneg fun _ _ => house_nonneg _
/-- 改写后证明supportHouse恒等式。 -/
private theorem supportHouseEqHouse_4 (P : MvPolynomial (Fin 2) (𝓞 F)) {s : Finset (Fin 2 →₀ ℕ)}
    (hs : P.support ⊆ s) : supportHouse P = ∑ m ∈ s, house ((P.coeff m : 𝓞 F) : F) := by
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [notMem_support_iff.mp hm]
  exact houseEqZero_2
/-- 分情形证明共轭绝对值的上界。 -/
private theorem houseLeSupportHouse (P : MvPolynomial (Fin 2) (𝓞 F)) (m : Fin 2 →₀ ℕ) :
    house ((P.coeff m : 𝓞 F) : F) ≤ supportHouse P := by
  by_cases hm : m ∈ P.support
  · exact Finset.single_le_sum (f := fun m => house ((P.coeff m : 𝓞 F) : F))
      (fun _ _ => house_nonneg _) hm
  · rw [notMem_support_iff.mp hm, houseEqZero_2]
    exact supportHouseNonneg P
/-- 改写后证明和式的上界。 -/
private theorem supportHouseBound_2 (P Q : MvPolynomial (Fin 2) (𝓞 F)) :
    supportHouse (P + Q) ≤ supportHouse P + supportHouse Q := by
  classical
  rw [supportHouseEqHouse_4 (P + Q) (support_add (p := P) (q := Q)),
    supportHouseEqHouse_4 P Finset.subset_union_left,
        supportHouseEqHouse_4 Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [show (P + Q).coeff m = P.coeff m + Q.coeff m from rfl]
  push_cast
  exact house_add_le _ _
/-- 化简后证明和式的上界。 -/
private theorem supportHouseBound_3 {ι : Type} (s : Finset ι) (P : ι → MvPolynomial (Fin 2) (𝓞 F)) :
    supportHouse (∑ i ∈ s, P i) ≤ ∑ i ∈ s, supportHouse (P i) :=
  Finset.le_sum_of_subadditive supportHouse (by simp [supportHouse]) supportHouseBound_2 s P
/-- 改写后证明supportHouse的上界。 -/
private theorem supportHouseLeHouse_4 (d : Fin 2 →₀ ℕ) (c : 𝓞 F) :
    supportHouse (monomial d c) ≤ house ((c : 𝓞 F) : F) := by
  classical
  rw [supportHouseEqHouse_4 _ support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp
/-- 改写后证明乘积的上界。 -/
private theorem supportHouseBound (P Q : MvPolynomial (Fin 2) (𝓞 F)) :
    supportHouse (P * Q) ≤ supportHouse P * supportHouse Q := by
  classical
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [as_sum P, as_sum Q]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul_monomial]
  have e : supportHouse P * supportHouse Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      house ((P.coeff a : 𝓞 F) : F) * house ((Q.coeff b : 𝓞 F) : F) := by
    unfold supportHouse
    exact Finset.sum_mul_sum _ _ _ _
  rw [h, e]
  refine (supportHouseBound_3 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (supportHouseBound_3 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (supportHouseLeHouse_4 _ _).trans ?_
  push_cast
  exact house_mul_le _ _
/-- 改写后证明supportHouse至多为一。 -/
private theorem supportHouseLeOne : supportHouse (1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ 1 := by
  refine (supportHouseLeHouse_4 0 1).trans ?_
  have h : (((1 : 𝓞 F) : F)) = ((1 : ℤ) : F) := by push_cast; rfl
  rw [h, house_intCast]
  simp
/-- 用归纳法证明幂的上界。 -/
private theorem supportHouseLeMax (P : MvPolynomial (Fin 2) (𝓞 F)) (n : ℕ) :
    supportHouse (P ^ n) ≤ supportHouse P ^ n := by
  induction n with
  | zero => simpa using supportHouseLeOne
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (supportHouseBound _ _).trans
      (mul_le_mul_of_nonneg_right ih (supportHouseNonneg P))
/-- 改写后证明共轭绝对值恒等式。 -/
private theorem houseEq_5 (n : ℤ) : house ((n : 𝓞 F) : F) = |(n : ℝ)| := by
  have h : ((n : 𝓞 F) : F) = ((n : ℤ) : F) := by simp
  rw [h, house_intCast]
  push_cast
  rfl
/-- 化简后证明supportHouse至多为一。 -/
private theorem supportHouseLeOne_5 : supportHouse (X 1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ 1 := by
  refine (supportHouseLeHouse_4 _ 1).trans ?_
  have := houseEq_5 (F := F) 1
  push_cast at this
  simp [this]
/-- 改写后证明乘积的上界。 -/
private theorem supportHouseLeAdd_5 (j : ℕ) :
    supportHouse (X 0 - C (j : 𝓞 F) * X 1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ j + 1 := by
  have h : (X 0 - C (j : 𝓞 F) * X 1 : MvPolynomial (Fin 2) (𝓞 F)) =
      monomial (Finsupp.single 0 1) ((1 : ℤ) : 𝓞 F) + monomial (Finsupp.single 1 1)
          ((-(j : ℤ) : ℤ) : 𝓞 F) := by
    rw [sub_eq_add_neg, C_mul_X_eq_monomial, ← map_neg]
    push_cast
    rfl
  rw [h]
  refine (supportHouseBound_2 _ _).trans ?_
  refine (add_le_add (supportHouseLeHouse_4 _ _) (supportHouseLeHouse_4 _ _)).trans ?_
  rw [houseEq_5, houseEq_5]
  push_cast
  rw [abs_neg, Nat.abs_cast]
  simp [add_comm]
omit [NumberField F] in
/-- 改写后证明mvPDvdEval恒等式。 -/
private theorem rangeEq_40 (j : 𝓞 F) (G : MvPolynomial (Fin 2) (𝓞 F)) :
    mvPDvdEval j G = ∑ d ∈ G.support, C (G.coeff d) * ((X 0 - C j * X 1) ^ d 0 * X 1 ^ d 1) := by
  rw [mvPDvdEval, aeval_def, eval₂_eq']
  simp [Fin.prod_univ_two, algebraMap_eq]
omit [NumberField F] in
/-- 化简后证明和式恒等式。 -/
private theorem addEqQ {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)}
    (hG : G.IsHomogeneous q)
    {d : Fin 2 →₀ ℕ} (hd : d ∈ G.support) : d 0 + d 1 = q := by
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hG (mem_support_iff.mp hd)
omit [NumberField F] in
/-- 用外延性验证基数的上界。 -/
private theorem supportLeTotalDegree {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} (hG : G.IsHomogeneous q) :
    G.support.card ≤ q + 1 := by
  calc G.support.card ≤ (Finset.range (q + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun d => d 0) (fun d hd => ?_)
            (fun d hd e he hde => ?_)
        · have := addEqQ hG hd
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · have h1 := addEqQ hG hd
          have h2 := addEqQ hG he
          simp only at hde
          ext i
          fin_cases i
          · exact hde
          · simp only [Fin.mk_one, Fin.isValue]
            omega
    _ = q + 1 := Finset.card_range _
/-- 逐步推得共轭绝对值的上界。 -/
private theorem houseLeExp_2 (c : 𝓞 F) {B : ℝ} (h : localHeight c ≤ B) : house ((c : 𝓞 F) : F) ≤
    Real.exp B := by
  have e : max 1 (house ((c : 𝓞 F) : F)) = Real.exp (localHeight c) := by
    unfold localHeight
    rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  calc house ((c : 𝓞 F) : F) ≤ max 1 (house ((c : 𝓞 F) : F)) := le_max_right _ _
    _ = Real.exp (localHeight c) := e
    _ ≤ Real.exp B := Real.exp_le_exp.mpr h
/-- 由线性关系推出supportHouse的上界。 -/
private theorem houseLeSupportHouse_3 {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ} (j : ℕ)
    (hG : G.IsHomogeneous q) (hc : ∀ i, localHeight (G.coeff i) ≤ B) :
    supportHouse (mvPDvdEval (j : 𝓞 F) G) ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) := by
  rw [rangeEq_40]
  refine (supportHouseBound_3 _ _).trans ?_
  have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have htermA : ∀ d ∈ G.support, supportHouse
      (C (G.coeff d) * ((X 0 - C (j : 𝓞 F) * X 1) ^ d 0 * X 1 ^ d 1)) ≤
      Real.exp B * ((j : ℝ) + 1) ^ q := by
    intro d hd
    have hq : d 0 ≤ q := by have := addEqQ hG hd; omega
    calc _ ≤ supportHouse (C (G.coeff d)) * supportHouse ((X 0 - C (j : 𝓞 F) * X 1) ^ d 0 * X 1 ^ d 1) :=
          supportHouseBound _ _
      _ ≤ Real.exp B * (((j : ℝ) + 1) ^ d 0 * 1) := by
          apply mul_le_mul ?_ ?_ (supportHouseNonneg _) (Real.exp_pos _).le
          · rw [C_apply]
            exact (supportHouseLeHouse_4 0 _).trans (houseLeExp_2 _ (hc d))
          · refine (supportHouseBound _ _).trans
                (mul_le_mul ?_ ?_ (supportHouseNonneg _) (by positivity))
            · exact (supportHouseLeMax _ _).trans
                  (pow_le_pow_left₀ (supportHouseNonneg _) (supportHouseLeAdd_5 j) _)
            · exact (supportHouseLeMax _ _).trans (pow_le_one₀ (supportHouseNonneg _) supportHouseLeOne_5)
      _ ≤ Real.exp B * ((j : ℝ) + 1) ^ q := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hj hq) (Real.exp_pos _).le
  calc ∑ d ∈ G.support, supportHouse (C (G.coeff d) * ((X 0 - C (j : 𝓞 F) * X 1) ^ d 0 * X 1 ^ d 1))
        ≤ ∑ _d ∈ G.support, Real.exp B * ((j : ℝ) + 1) ^ q := Finset.sum_le_sum htermA
    _ = G.support.card * (Real.exp B * ((j : ℝ) + 1) ^ q) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast supportLeTotalDegree hG) (by positivity)
/-- 由线性关系推出该结论。 -/
theorem castNonnegCoefficientNorm : NumberFieldMvPolyCond_27 := by
  intro F _ _ q G B j hG hB hc i
  have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hq : (1 : ℝ) ≤ (q : ℝ) + 1 := by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  have coefficientNormAux : (1 : ℝ) ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) :=
    one_le_mul_of_one_le_of_one_le hq (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hB)
        (one_le_pow₀ hj))
  have logMax_18 : house ((((mvPDvdEval (j : 𝓞 F) G).coeff i : 𝓞 F)) : F) ≤
      (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) :=
    (houseLeSupportHouse _ _).trans (houseLeSupportHouse_3 j hG hc)
  have diffExp : localHeight ((mvPDvdEval (j : 𝓞 F) G).coeff i) ≤
      Real.log ((q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q)) := by
    unfold localHeight
    exact Real.log_le_log (by positivity) (max_le coefficientNormAux logMax_18)
  have e : Real.log ((q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q)) =
      Real.log ((q : ℝ) + 1) + (B + q * Real.log ((j : ℝ) + 1)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_exp,
      Real.log_pow]
  have h2 : Real.log ((j : ℝ) + 1) ≤ Real.log (2 * ((j : ℝ) + 1)) :=
      Real.log_le_log (by positivity) (by linarith)
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  linarith
end Arithmetic.HomogSquarefreeCond
end
end

/- P.M10020 -/
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open MvPolynomial
namespace MvPolyHomogCond_17
variable {R : Type} [CommRing R]
/-- 化简后证明mvPDvdEval恒等式。 -/
lemma polynomialEq_22 (j : R) : mvPDvdEval j (X 0) = X 0 - C j * X 1 := by
  simp [mvPDvdEval]
/-- 化简后证明mvPDvdEval恒等式。 -/
lemma algebraMapEqEq (j : R) : mvPDvdEval j (X 1) = X 1 := by
  simp [mvPDvdEval]
/-- 化简后证明mvPDvdEval恒等式。 -/
lemma polynomialEq_15 (j a : R) : mvPDvdEval j (C a) = C a := by
  simp [mvPDvdEval, algebraMap_eq]
/-- 化简后证明和式恒等式。 -/
lemma addEq_500 (j : R) (p q : MvPolynomial (Fin 2) R) : mvPDvdEval j (p + q) =
    mvPDvdEval j p + mvPDvdEval j q := by
  simp [mvPDvdEval]
/-- 化简后证明乘积恒等式。 -/
lemma mulEq_251 (j : R) (p q : MvPolynomial (Fin 2) R) : mvPDvdEval j (p * q) =
    mvPDvdEval j p * mvPDvdEval j q := by
  simp [mvPDvdEval]
/-- 用归纳法证明求值恒等式。 -/
lemma mvPolyEq_23 (v : Fin 2 → R) (g : Fin 2 → MvPolynomial (Fin 2) R) (φ : MvPolynomial (Fin 2) R) :
    eval v (aeval g φ) = eval (fun i => eval v (g i)) φ := by
  induction φ using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]
/-- 逐点验证乘积恒等式。 -/
lemma rangeCoeffEq_13 (j : R) (G : MvPolynomial (Fin 2) R) (x y : R) :
    rangeCoeff (mvPDvdEval j G) (x + j * y) y = rangeCoeff G x y := by
  unfold rangeCoeff mvPDvdEval
  rw [mvPolyEq_23]
  congr 2
  funext i
  fin_cases i <;> simp
/-- 化简后证明rangeCoeff恒等式。 -/
lemma rangeCoeffEq_12 (j : R) (G : MvPolynomial (Fin 2) R) :
    rangeCoeff (mvPDvdEval j G) 0 1 = rangeCoeff G (-j) 1 := by
  have h := rangeCoeffEq_13 j G (-j) 1
  simpa using h
/-- 改写后证明mvPDvdEval。 -/
lemma mvPolyHomog_11 (j : R) (G : MvPolynomial (Fin 2) R) (q : ℕ) (hG : G.IsHomogeneous q) :
    (mvPDvdEval j G).IsHomogeneous q := by
  have h := hG.aeval (![X 0 - C j * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) R) (n := 1)
      (fun i => by
    fin_cases i
    · simpa using (isHomogeneous_X R 0).sub ((isHomogeneous_C_mul_X j 1))
    · simpa using isHomogeneous_X R 1)
  rw [one_mul] at h
  unfold mvPDvdEval
  exact h
/-- 用归纳法证明map恒等式。 -/
lemma mvPolyInductionOnEq_2 {S : Type} [CommRing S] (f : R →+* S) (j : R) (G : MvPolynomial (Fin 2) R) :
    map f (mvPDvdEval j G) = mvPDvdEval (f j) (map f G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [polynomialEq_15]
  | add p q hp hq => simp [addEq_500, hp, hq]
  | mul_X p n hp =>
    rw [mulEq_251, map_mul, hp, map_mul, mulEq_251, map_X]
    fin_cases n <;> simp [polynomialEq_22, algebraMapEqEq]
/-- 改写后证明mvPDvdEval恒等式。 -/
lemma polynomialEqAlgebraMapEqEq (j : R) : mvPDvdEval (-j) (mvPDvdEval j (X 0)) = X 0 := by
  rw [polynomialEq_22]
  simp [mvPDvdEval, algebraMap_eq]
/-- 用归纳法证明mvPDvdEval恒等式。 -/
lemma gEq_15 (j : R) (G : MvPolynomial (Fin 2) R) : mvPDvdEval (-j) (mvPDvdEval j G) = G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [polynomialEq_15]
  | add p q hp hq => simp [addEq_500, hp, hq]
  | mul_X p n hp =>
    rw [mulEq_251, mulEq_251, hp]
    fin_cases n
    · show p * mvPDvdEval (-j) (mvPDvdEval j (X 0)) = p * X 0
      rw [polynomialEqAlgebraMapEqEq]
    · simp [algebraMapEqEq]
end MvPolyHomogCond_17
open MvPolyHomogCond_17 in
/-- 由mvPolyHomog_11推出MvPolyHomogCond_17。 -/
theorem arithAux_47 : Arithmetic.HomogSquarefreeCond.MvPolyHomogCond_17 := by
  intro R _ j G
  exact ⟨mvPolyHomog_11 j G, rangeCoeffEq_13 j G, rangeCoeffEq_12 j G,
    fun S _ f => mvPolyInductionOnEq_2 f j G, gEq_15 j G⟩
end Arithmetic.HomogSquarefreeCond
end
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open MvPolynomial NumberField Module Arithmetic.modularCard Arithmetic.F
open APF.PPM.RadicalEqProdPrimeFactorsRadical (ex)
/-- 要求存在性。 -/
def NumberFieldMvPolyCond_108 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (B' : ℝ),
  1 ≤ q → G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) → rangeCoeff G 0 1 ≠ 0 →
      0 ≤ B' →
    (∀ i, localHeight (G.coeff i) ≤ B') →
    ∃ (wittVectorSubfield_16 : 𝓞 F) (u w : Polynomial (𝓞 F)), wittVectorSubfield_16 ≠ 0 ∧
      u * polynomialAux_7 G + w * Polynomial.derivative (polynomialAux_7 G) = Polynomial.C wittVectorSubfield_16 ∧
      localHeight wittVectorSubfield_16 ≤ 8 * q ^ 2 * (B' + 1)
/-- 要求该结论。 -/
def ArithCondCond_30 : Prop := MvPolyHomogCond_21 → CharZeroMvPolyCond_23 → NumberFieldPolyCond_4 → NumberFieldMvPolyCond_108
end Arithmetic.HomogSquarefreeCond
end
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open MvPolynomial NumberField Module Arithmetic.modularCard Arithmetic.F
namespace NumberFieldMvPolyCond_36
/-- 用外延性验证rangeCoeff恒等式。 -/
theorem rangeCoeffEqCoeff {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) : rangeCoeff G 0 1 = G.coeff (Finsupp.single 1 q) := by
  rw [rangeCoeff, eval_eq', Finset.sum_eq_single (Finsupp.single 1 q)]
  · simp [Fin.prod_univ_two]
  · intro m hm hNeA
    have hdegAux : m 0 + m 1 = q := by
      have := hG (mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
    have h0 : m 0 ≠ 0 := by
      intro h0
      apply hNeA
      ext j
      fin_cases j <;> simp <;> omega
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro h
    simp [notMem_support_iff.mp h]
end NumberFieldMvPolyCond_36
end Arithmetic.HomogSquarefreeCond
end
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open MvPolynomial
namespace ArithCond_184
/-- 由mvPDvdEval推出乘积恒等式。 -/
theorem mulEq_251 {R : Type} [CommRing R] (j : R) (a b : MvPolynomial (Fin 2) R) :
    mvPDvdEval j (a * b) = mvPDvdEval j a * mvPDvdEval j b := by
  unfold mvPDvdEval
  exact map_mul _ a b
/-- 由mvPDvdEval推出mvPDvdEval。 -/
theorem unfoldMapDvdDvd {R : Type} [CommRing R] (j : R) {a b : MvPolynomial (Fin 2) R} (h : a ∣ b) :
    mvPDvdEval j a ∣ mvPDvdEval j b := by
  unfold mvPDvdEval
  exact map_dvd _ h
/-- 由mvPDvdEval推出IsUnit。 -/
theorem isUnitAux_60 {R : Type} [CommRing R] (j : R) {a : MvPolynomial (Fin 2) R} (h : IsUnit a) :
    IsUnit (mvPDvdEval j a) := by
  unfold mvPDvdEval
  exact h.map _
end ArithCond_184
open ArithCond_184 in
/-- 改写后证明ArithCond_184。 -/
theorem hbackMulEq : ArithCond_184 := by
  intro hA K _ j G hG x hx
  have hinv : mvPDvdEval j (mvPDvdEval (-j) x) = x := by
    simpa using (hA K (-j) x).2.2.2.2
  have hback : mvPDvdEval (-j) (mvPDvdEval j G) = G := (hA K j G).2.2.2.2
  have hd : mvPDvdEval (-j) x * mvPDvdEval (-j) x ∣ G := by
    rw [← mulEq_251, ← hback]
    exact unfoldMapDvdDvd (-j) hx
  rw [← hinv]
  exact isUnitAux_60 j (hG _ hd)
end Arithmetic.HomogSquarefreeCond
end
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open MvPolynomial
namespace MvPolyHomogCond_21
/-- 改写后证明polynomialAux_7恒等式。 -/
theorem supportEq_12 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) :
    polynomialAux_7 G = ∑ m ∈ G.support, Polynomial.C (G.coeff m) * Polynomial.X ^ (m 1) := by
  rw [polynomialAux_7, aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two]
/-- 由整数约束推出系数恒等式。 -/
theorem coeffEqSupport_12 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (i : ℕ) :
    (polynomialAux_7 G).coeff i = ∑ m ∈ G.support, if m 1 = i then G.coeff m else 0 := by
  rw [supportEq_12, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h₁ h₂ h₂ <;> first | rfl | (exfalso; omega)
/-- 用外延性验证和式恒等式。 -/
theorem mEqFinsupp {q : ℕ} (m : Fin 2 →₀ ℕ) (h : m 0 + m 1 = q) :
    m = Finsupp.single 0 (q - m 1) + Finsupp.single 1 (m 1) := by
  ext j
  fin_cases j
  · simp; omega
  · simp
/-- 逐点验证polynomialAux_7恒等式。 -/
theorem polynomialEq_24 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) :
    polynomialAux_7 (map f G) = (polynomialAux_7 G).map f := by
  rw [polynomialAux_7, polynomialAux_7, aeval_def, aeval_def, eval₂_map, ← Polynomial.coe_mapRingHom,
      hom_eval₂]
  congr 1
  · ext a
    simp
  · funext j
    fin_cases j <;> simp
end MvPolyHomogCond_21
open MvPolyHomogCond_21 in
/-- 由整数约束推出MvPolyHomogCond_21。 -/
theorem polynomialEqSupport : MvPolyHomogCond_21 := by
  intro R _ q G hG
  refine ⟨fun i => ?_, fun S _ f => polynomialEq_24 f G⟩
  have hdegAux : ∀ m ∈ G.support, m 0 + m 1 = q := fun m hm => by
    have := hG (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [coeffEqSupport_12]
  split_ifs with hi
  · have key : ∀ m ∈ G.support, (if m 1 = i then G.coeff m else 0) =
        if Finsupp.single 0 (q - i) + Finsupp.single 1 i = m then G.coeff m else 0 := fun m hm => by
      refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · rw [mEqFinsupp m (hdegAux m hm), h]
      · simp [← h]
    rw [Finset.sum_congr rfl key, Finset.sum_ite_eq]
    split_ifs with hmem
    · rfl
    · exact (notMem_support_iff.mp hmem).symm
  · refine Finset.sum_eq_zero fun m hm => ?_
    have := hdegAux m hm
    simp [show m 1 ≠ i by omega]
end Arithmetic.HomogSquarefreeCond
end
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open MvPolynomial
/-- 逐点验证求值恒等式。 -/
private lemma aevalEqPoly_9 {K : Type} [Field K] (G : MvPolynomial (Fin 2) K) :
    aeval ![Polynomial.X, 1] (rename (Equiv.swap (0 : Fin 2) 1) G) = polynomialAux_7 G := by
  rw [polynomialAux_7, aeval_rename]
  congr 2
  funext i
  fin_cases i <;> simp
/-- 逐点验证rename恒等式。 -/
private lemma renameEqG_2 {K : Type} [Field K] (G : MvPolynomial (Fin 2) K) :
    rename (Equiv.swap (0 : Fin 2) 1) (rename (Equiv.swap (0 : Fin 2) 1) G) = G := by
  rw [rename_rename]
  have hidAux : ⇑(Equiv.swap (0 : Fin 2) 1) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = id := by
    funext i
    simp
  rw [hidAux, rename_id_apply]
/-- 由aevalEqPoly_9推出polynomialAux_7恒等式。 -/
private lemma polynomialEqRename_2 {K : Type} [Field K] {q : ℕ} {G : MvPolynomial (Fin 2) K}
    (hG : G.IsHomogeneous q) :
    (polynomialAux_7 G).homogenize q = rename (Equiv.swap (0 : Fin 2) 1) G :=
  Polynomial.homogenize_eq_of_isHomogeneous (hG.rename_isHomogeneous) (aevalEqPoly_9 G)
/-- 改写后证明求值恒等式。 -/
private lemma evalEqCoeff_12 {K : Type} [Field K] (p : Polynomial K) (n : ℕ) :
    eval ![1, 0] (p.homogenize n) = p.coeff n := by
  rw [Polynomial.homogenize, map_sum, Finset.sum_eq_single (n, 0)]
  · simp [eval_monomial, Finsupp.prod_fintype]
  · rintro ⟨k, l⟩ existsDenCast hNeA
    have hl : l ≠ 0 := by
      rintro rfl
      simp_all
    simp [eval_monomial, Finsupp.prod_fintype, hl]
  · simp
/-- 逐点验证该结论。 -/
theorem polynomialCoeff_2 : CharZeroMvPolyCond_23 := by
  intro K _ _ q G hG hsq h01Aux
  have hH := polynomialEqRename_2 hG
  have hc : (polynomialAux_7 G).coeff q ≠ 0 := by
    rw [← evalEqCoeff_12, hH]
    rw [rangeCoeff, ← renameEqG_2 G, eval_rename] at h01Aux
    convert h01Aux using 3
    funext i
    fin_cases i <;> simp
  have hG0Aux : G ≠ 0 := by
    rintro rfl
    simp [rangeCoeff] at h01Aux
  have hle : (polynomialAux_7 G).natDegree ≤ q := by
    have h := aeval_natDegree_le (n := 1) G (hG.totalDegree hG0Aux).le ![1, Polynomial.X]
      (fun i => by fin_cases i <;> simp)
    simpa [polynomialAux_7] using h
  have hdegAux : (polynomialAux_7 G).natDegree = q :=
      le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hc)
  refine ⟨hdegAux, ?_⟩
  rw [PerfectField.separable_iff_squarefree]
  rintro p ⟨g, hpg⟩
  have rEqZero : polynomialAux_7 G ≠ 0 := fun h => hc (by simp [h])
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp_all
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp_all
  have hsum : q = p.natDegree + p.natDegree + g.natDegree := by
    rw [← hdegAux, hpg, Polynomial.natDegree_mul (mul_ne_zero hp0 hp0) hg0,
        Polynomial.natDegree_mul hp0 hp0]
  have hprodA : G = rename (Equiv.swap (0 : Fin 2) 1) (p.homogenize p.natDegree) *
      rename (Equiv.swap (0 : Fin 2) 1) (p.homogenize p.natDegree) *
      rename (Equiv.swap (0 : Fin 2) 1) (g.homogenize g.natDegree) := by
    rw [← map_mul, ← map_mul, ← Polynomial.homogenize_mul _ _ le_rfl le_rfl,
      ← Polynomial.homogenize_mul _ _ Polynomial.natDegree_mul_le le_rfl, ← hsum, ← hpg, hH,
      renameEqG_2]
  have hunit := (hsq _ ⟨_, hprodA⟩).map (rename (Equiv.swap (0 : Fin 2) 1))
  rw [renameEqG_2] at hunit
  simpa [Polynomial.aeval_homogenize_X_one _ le_rfl] using hunit.map
      (aeval ![Polynomial.X, (1 : Polynomial K)])
end Arithmetic.HomogSquarefreeCond
end
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open MvPolynomial NumberField Arithmetic.modularCard Arithmetic.F
namespace ArithCondCond_30
/-- 逐点验证rangeCoeff恒等式。 -/
theorem rangeCoeffEq_5 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) : rangeCoeff (map f G) 0 1 = f (rangeCoeff G 0 1) := by
  have h : (f ∘ ![(0 : R), 1]) = ![0, 1] := by funext i; fin_cases i <;> simp
  rw [rangeCoeff, rangeCoeff, eval_map, eval, coe_eval₂Hom, eval₂_comp_left, h, RingHom.comp_id]
/-- 化简后证明localHeight为零。 -/
theorem valueEqZero_189 {F : Type} [Field F] [NumberField F] : localHeight (0 : 𝓞 F) = 0 := by
  simp [localHeight, house]
end ArithCondCond_30
open ArithCondCond_30 in
/-- 改写后证明ArithCondCond_30。 -/
theorem hBHcoef : ArithCondCond_30 := by
  intro hAC hASCore hRD F _ _ q G B' hq hG hsq h01Aux hB' hcoefCore
  obtain ⟨hHB, hPoint_4⟩ := hAC (𝓞 F) q G hG
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := RingOfIntegers.coe_injective
  have hMapDivEq : rangeCoeff (map (algebraMap (𝓞 F) F) G) 0 1 ≠ 0 := by
    rw [rangeCoeffEq_5]
    exact fun h => h01Aux (hinj (h.trans (map_zero _).symm))
  obtain ⟨hdegAux, hsep⟩ := hASCore F q _ (hG.map _) hsq hMapDivEq
  rw [hPoint_4] at hdegAux hsep
  rw [Polynomial.natDegree_map_eq_of_injective hinj] at hdegAux
  refine hRD F q (polynomialAux_7 G) B' hq hdegAux hsep hB' fun i => ?_
  rw [hHB i]
  split_ifs
  · exact hcoefCore _
  · rw [valueEqZero_189]; exact hB'
end Arithmetic.HomogSquarefreeCond
end
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open NumberField Module Arithmetic.modularCard Arithmetic.F
namespace ArithCond_86
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明对数恒等式。 -/
theorem infinitePlaceEqLog (y : 𝓞 F) (hy : y ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (y : F)) = normFinrank y := by
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  have h1 := InfinitePlace.prod_eq_abs_norm (y : F)
  have h2 : ((Algebra.norm ℤ y : ℤ) : ℚ) = Algebra.norm ℚ (y : F) := Algebra.coe_norm_int y
  rw [← h2] at h1
  push_cast at h1
  unfold normFinrank
  rw [← h1, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hy').ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]
omit [NumberField F] in
/-- 改写后证明对数恒等式。 -/
theorem logEq_144 (w : InfinitePlace F) (x y : F) (hy : y ≠ 0) :
    Real.log (w y) + Real.log (max 1 (w (x / y))) = Real.log (max (w x) (w y)) := by
  have hwy : 0 < w y := InfinitePlace.pos_iff.2 hy
  rw [← Real.log_mul hwy.ne' (lt_of_lt_of_le one_pos (le_max_left _ _)).ne', map_div₀,
    mul_max_of_nonneg _ _ hwy.le, mul_one, mul_div_cancel₀ _ hwy.ne', max_comm]
end ArithCond_86
open ArithCond_86 in
/-- 改写后证明ArithCond_86。 -/
theorem hySumAddDistrib : ArithCond_86 := by
  intro hunitAux_7 F _ _ x y hy
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  rw [hunitAux_7 F x y hy, ← infinitePlaceEqLog y hy, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← mul_add, logEq_144 w _ _ hy']
end Arithmetic.HomogSquarefreeCond
end
end

/- P.M95293 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
variable {A : AGG} (d : ArakDeg A) {k : ℕ} (E : SuppDeg A k)
/-- 由整数约束推出属于Finset.range。 -/
theorem rangeEqIoc (y : A.M.F) (R : ℕ) :
    ∑ e ∈ Finset.range (2 * R), d.deg (y.step ((R : ℝ) - e)) =
      ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.deg (y.step i) := by
  refine Finset.sum_nbij' (fun e => (R : ℤ) - e) (fun i => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_range] at he
    simp only [Finset.mem_Ioc]
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    simp only [Finset.mem_range]
    omega
  · intro e _
    show ((R : ℤ) - ((R : ℤ) - e)).toNat = e
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    show (R : ℤ) - ((((R : ℤ) - i).toNat : ℕ) : ℤ) = i
    omega
  · intro e _
    push_cast
    rfl
/-- 由线性关系推出属于A.localDefect。 -/
theorem logLeDeg_2 (h₀ : E.saMvP (0, 1)) (s : Finset Nat.Primes) (e : ℕ) :
    ∑ ℓ ∈ s, A.localDefect ℓ (PadicPure.ev 0 (e + 1)) (E.sections (e + 1)) * Real.log ℓ ≤
      d.deg (E.sections e) - d.deg (E.sections (e + 1)) + d.deg ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - e)) +
        4 * lamBinEnt (2 * e + 2) := by
  have word := finA E.toData E.fin
  have part : ∑ ℓ ∈ s, Real.log ℓ * A.localDefect ℓ (PadicPure.ev 0 (e + 1)) (E.sections (e + 1)) ≤
      A.globalDefect (PadicPure.ev 0 (e + 1)) (E.sections (e + 1)) :=
    (summGtLog (d.summable (PadicPure.ev 0 (e + 1)) _ (word (e + 1)))).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hq : atTopElim (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [atTopElim]
  have im : ratIm (PadicPure.ev 0 (e + 1)) (E.sections (e + 1)) = (E.rHBd (0, 1)).step ((E.sumR : ℝ) - e) := by
    have h := IsCoprimeInt.evalNeEqStep (p := (0, 1)) E (by rw [hq]; exact h₀) e
    rw [hq] at h
    exact h
  have h₁ := PadicPure.intLeAdd d (word (e + 1))
  have h₂ := PadicPure.degBd5 d (word e)
  have h₄ : lamBinEnt (e + 1 + 1) ≤ lamBinEnt (2 * e + 2) := monotone4 (by omega)
  have h₅ : lamBinEnt (2 * e + 1) ≤ lamBinEnt (2 * e + 2) := monotone4 (by omega)
  rw [ArakDeg.intDefect, PadicPure.addEqEvalNe2 E h₀, im] at h₁
  simp only [mul_comm _ (Real.log _)]
  linarith
/-- 由多项式不等式推出该结论。 -/
theorem wordFin : MvPolyAlgebraicNumbers := by
  intro A d k E h₀ s
  have word := finA E.toData E.fin
  have hq : atTopElim (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [atTopElim]
  have lab : BinFm.IntStep (E.rHBd (0, 1)) E.sumR := by
    have h := IsCoprimeInt.oneInfty (p := (0, 1)) E (by rw [hq]; exact h₀)
    rw [hq] at h
    exact h
  have hD := d.ioc2 (CharZeroInj.triv A) (imSubset E.toData E.fin (0, 1)) lab
  simp only [d.trivE, d.trivEqDeg] at hD
  have lhs : ∑ ℓ ∈ s, PadicPure.rangeA2 E ℓ * Real.log ℓ =
      ∑ e ∈ Finset.range (2 * E.sumR), ∑ ℓ ∈ s,
          A.localDefect ℓ (PadicPure.ev 0 (e + 1)) (E.sections (e + 1)) * Real.log ℓ := by
    simp only [PadicPure.rangeA2, Finset.sum_mul]
    exact Finset.sum_comm
  have hz : 0 ≤ ∑ v, d.D (E.z v) := Finset.sum_nonneg fun v _ => d.valNonneg4 (E.fin v)
  unfold inrEqSubm
  rw [lhs]
  rcases Nat.eq_zero_or_pos E.sumR with hR | hR
  · have hSLeUniv : d.D (E.rHBd (0, 1)) = 0 := by
      rw [hD, hR]
      simp
    rw [hSLeUniv, hR]
    simp only [mul_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    nlinarith
  · have one : ∀ e ∈ Finset.range (2 * E.sumR),
        ∑ ℓ ∈ s, A.localDefect ℓ (PadicPure.ev 0 (e + 1)) (E.sections (e + 1)) * Real.log ℓ ≤
          (d.deg (E.sections e) - d.deg (E.sections (e + 1))) + d.deg ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - e)) +
            4 * lamBinEnt (4 * E.sumR) := fun e he => by
      have step := logLeDeg_2 d E h₀ s e
      have powLeAdd : lamBinEnt (2 * e + 2) ≤ lamBinEnt (4 * E.sumR) :=
          monotone4 (by have := Finset.mem_range.1 he; omega)
      linarith
    have addLeMultiplicative : ∑ e ∈ Finset.range (2 * E.sumR), (d.deg (E.sections e) - d.deg (E.sections (e + 1))) =
        d.deg (E.sections 0) - d.deg (E.sections (2 * E.sumR)) := Finset.sum_range_sub' _ _
    have steps : ∑ e ∈ Finset.range (2 * E.sumR), d.deg ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - e)) =
        -d.D (E.rHBd (0, 1)) := by
      rw [rangeEqIoc, hD, neg_neg]
    have sum := Finset.sum_le_sum one
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, addLeMultiplicative, steps, Finset.sum_const,
        Finset.card_range,
      nsmul_eq_mul] at sum
    push_cast at sum
    have gam := RedEmptyLeft.logLeDeg E d hR (e := 2 * E.sumR) (by omega) ∅
    simp only [Finset.sum_empty, add_zero, Finset.sum_neg_distrib] at gam
    have top := d.nonpos _ (word 0)
    have powLeAdd := PadicPure.logBd9 hR (PadicPure.oneBd4 E hR)
    linarith
end Arithmetic.E.ValMvP
end
end

/- P.M28645 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
/-- 逐点验证A.pl恒等式。 -/
theorem stepIocEq_2 {A : AGG} (q : Nat.Primes) (T : A.M.Sub Unit) {n : A.X q}
    (hn : (A.pl q).intE n = 0) :
    (A.pl q).b (L2F.ofLatEl T) n = A.grpPrimes q T n := by
  have e : (fun a => A.grpPrimes q ((L2F.ofLatEl T).step a) n) = (Set.Ioc 0 1).indicator fun _ =>
      A.grpPrimes q T n := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [L2F.stepEqTop T h₀, subEqZero4 q hn, Set.indicator_of_notMem fun (h : a ∈ Set.Ioc (0 : ℝ) 1) => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [L2F.stepEqS T h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [L2F.stepEqBot3 T h₁, subEqZero5 q n, Set.indicator_of_notMem fun (h : a ∈ Set.Ioc (0 : ℝ) 1) => h.2.not_gt h₁]
  have fin : (Set.range (L2F.ofLatEl T).step).Finite := by
    refine (Set.toFinite ({⊤, T, ⊥} : Set (A.M.Sub Unit))).subset ?_
    rintro _ ⟨a, rfl⟩
    rcases le_or_gt a 0 with h₀ | h₀
    · simp [L2F.stepEqTop T h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · simp [L2F.stepEqS T h₀ h₁]
    · simp [L2F.stepEqBot3 T h₁]
  rw [stepE5 q fin hn, e, integral_indicator_const _ measurableSet_Ioc]
  simp
/-- 由A.pl推出A.pl为零。 -/
theorem boundedDegreeMvPoly_7 {A : AGG} (q : Nat.Primes) (n : A.X q) : (A.pl q).b 0 n = 0 := by
  have h := (A.pl q).natAbsEqMul 0 0 (0 : A.M.F) n
  rwa [L2F.natAbsEqX, RMA.zero_smul', NNReal.coe_zero, zero_mul] at h
/-- 由多项式不等式推出T2Core。 -/
theorem hnLog : T2Core := by
  intro A d q n n' hn hn'
  have diffExp : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  refine ⟨fun T => ?_, fun y => ?_, fun S T => ?_, fun y hy => ?_, fun y w => ?_⟩
  · have h := CSys.ClCmp.distUnit (T := (A.pl q).T) (A.isPurerank q T).1 n n'
    simp only [poly2, grpPrimes]
    rw [show d.deg T + Real.log q * (A.pl q).T.limTop2 (A.realize q T) n.pt.1 -
        (d.deg T + Real.log q * (A.pl q).T.limTop2 (A.realize q T) n'.pt.1) =
        Real.log q * ((A.pl q).T.limTop2 (A.realize q T) n.pt.1 - (A.pl q).T.limTop2
            (A.realize q T) n'.pt.1) by ring,
      abs_mul, abs_of_nonneg diffExp]
    exact mul_le_mul_of_nonneg_left h diffExp
  · have h := ((A.pl q).intgIdL y 0).2.2.2.2 n n' hn hn'
    rw [boundedDegreeMvPoly_7, boundedDegreeMvPoly_7, sub_zero, sub_zero, L2F.valEqZero42] at h
    simp only [logAux_2]
    rw [show d.D y - Real.log q * (A.pl q).b y n - (d.D y - Real.log q * (A.pl q).b y n') =
        -(Real.log q * ((A.pl q).b y n - (A.pl q).b y n')) by
          ring, abs_neg, abs_mul, abs_of_nonneg diffExp]
    exact mul_le_mul_of_nonneg_left h diffExp
  · have h := ((A.pl q).intgIdL (L2F.ofLatEl S) (L2F.ofLatEl T)).2.2.2.2 n L2Pt.o hn (A.pl q).intEqZero
    rw [(A.pl q).valEqZero16, (A.pl q).valEqZero16, sub_zero, sub_zero, stepIocEq_2 q S hn,
        stepIocEq_2 q T hn] at h
    have hc : dist (L2F.ofLatEl S).negShift (L2F.ofLatEl T).negShift ≤ √(RLat.rkDist S T) := by
      refine (L2F.distBd2 (A.pl q).totalRank_eq_one _ _).trans_eq ?_
      rw [← L2F.dist19, Real.sqrt_sq dist_nonneg]
    exact h.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)
  · have h₁ := d.valNonneg4 hy
    have h₂ := (le_abs_self _).trans ((A.pl q).distBd13 y n)
    have h₃ := mul_le_mul_of_nonneg_left h₂ diffExp
    simp only [logAux_2]
    nlinarith
  · have h := mul_le_mul_of_nonneg_left ((A.pl q).matEqDist y w).1 diffExp
    simp only [logAux_2]
    linarith
/-- 由线性关系推出该结论。 -/
theorem logLogNatCastNonneg_2 : SpanBoundArithActionCond := by
  intro A d q n hn
  have diffExp : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  refine ⟨fun T c => ?_, fun C y z R hC hR xEqZero sr8 hy hz => ?_⟩
  · have hD := d.natAbsEqMul2 c 0 (L2F.ofLatEl T)
    have hb := (A.pl q).natAbsEqMul c 0 (L2F.ofLatEl T) n
    rw [L2F.natAbsEqX] at hD hb
    simp only [logAux_2, poly2, hD, hb, d.degE, stepIocEq_2 q T hn]
    ring
  · have hy' : StepLog y 1 R := suppMonomialIff.2 hy
    have hz' : StepLog z 1 R := suppMonomialIff.2 hz
    have box := hC y z 1 R one_pos (by exact_mod_cast hR) xEqZero sr8 hy' hz'
    rw [div_one] at box
    have col := mul_le_mul_of_nonneg_left (d.scalarBd3 one_pos xEqZero sr8 hy' hz' q n hn) diffExp
    have part := (d.summGtLog2 one_pos xEqZero sr8 hy' hz').sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (scalarNonneg ℓ y z)
    rw [Finset.sum_singleton] at part
    simp only [ArakDeg.primesLog] at box
    simp only [mul_add, mul_sub] at col
    simp only [logAux_2]
    linarith
end Arithmetic.E.ValMvP
end
end

/- P.M94310 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA RLat
open APF.Ultralimits.IndepH (valEqZero7)
/-- 由toReal_mono推出relOver5的上界。 -/
theorem eNNRealToRealMonoLe_3 {A : AGG} (ℓ : Nat.Primes) {φ φ' : ℝ} (hφ : 0 ≤ φ) (h : φ ≤ φ')
    (U U' : A.M.Sub Unit) : AddNeTopLeAdd.relOver5 ℓ φ U U' ≤ AddNeTopLeAdd.relOver5 ℓ φ' U U' :=
  ENNReal.toReal_mono (AddNeTopLeAdd.relNe4 (A.isPurerank ℓ U).1.2.1 (hφ.trans h) _)
    ((A.pl ℓ).T.relBd _ (StrictSupLeSupRight.shiftMonotoneLe h _))
/-- 由hq推出不属于valEqZero7。 -/
theorem qNotMem {q : Nat.Primes} {m : ℕ} (h : ¬ (q : ℕ) ∣ m) : q ∉ valEqZero7 m := fun hq =>
  h (Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 hq))
/-- 由线性关系推出属于Real.log。 -/
theorem logBound_430 {A : AGG} (d : ArakDeg A) (q : Nat.Primes) {U U' : A.M.Sub Unit}
    (hU : A.StepGen U)
    (hU' : A.StepGen U') {s : Finset Nat.Primes} (hs : q ∉ s) :
    ∑ ℓ ∈ s, Real.log ℓ * A.locJoinDefect ℓ U U' ≤ boundCondPrimesLog A q U U' := by
  have h : Real.log q * A.locJoinDefect q U U' + ∑ ℓ ∈ s, Real.log ℓ * A.locJoinDefect ℓ U U' ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * A.locJoinDefect ℓ U U' := by
    have h' := (AddNeTopLeAdd.summGtLog3 d hU hU').sum_le_tsum (insert q s) fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rw [Finset.sum_insert hs] at h'
    exact h'
  unfold boundCondPrimesLog BoundCond.primesLog_3
  linarith
/-- 改写后证明对数的上界。 -/
theorem logBound_231 {A : AGG} (d : ArakDeg A) {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ)
    {U U' : A.M.Sub Unit}
    (hU : A.StepGen U) (hU' : A.StepGen U') :
    Real.log m * φ * rel U U' - BoundCond.logRel A m φ U U' ≤ ∑ ℓ ∈ valEqZero7 m,
        Real.log ℓ * A.locJoinDefect ℓ U U' := by
  rw [sub_le_iff_le_add', BoundCond.SumSubtypeOfMemLogNatEqSum.logEq_13]
  simp only [BoundCond.logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact BoundCond.SumSubtypeOfMemLogNatEqSum.infLeC fun ℓ =>
    AddNeTopLeAdd.relLeAdd ℓ d (BoundCond.SumSubtypeOfMemLogNatEqSum.factorizationNonneg hφ ℓ) hU hU'
/-- 由线性关系推出PrimesSubCond。 -/
theorem hUUnfold : PrimesSubCond := by
  intro A d q U U' hU hU'
  refine ⟨fun m φ φ' hφ hle => ?_, fun m φ V hφ hq => ?_, fun ι _ m φ hφ hq hcop => ?_⟩
  · unfold BoundCond.logRel
    exact BoundCond.SumSubtypeOfMemLogNatEqSum.infLeC fun ℓ => eNNRealToRealMonoLe_3 ℓ (BoundCond.SumSubtypeOfMemLogNatEqSum.factorizationNonneg hφ ℓ)
      (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)) U U'
  · have hs := logBound_430 d q hU hU' (qNotMem hq)
    have hsup : BoundCond.logRel A m φ (U ⊔ U') V ≤
        BoundCond.logRel A m φ U V + BoundCond.logRel A m φ U' V + ∑ ℓ ∈ valEqZero7 m,
            Real.log ℓ * A.locJoinDefect ℓ U U' := by
      simp only [BoundCond.logRel, ← Finset.sum_add_distrib, ← mul_add]
      exact BoundCond.SumSubtypeOfMemLogNatEqSum.infLeC fun ℓ =>
        AddNeTopLeAdd.addBd76 ℓ d (BoundCond.SumSubtypeOfMemLogNatEqSum.factorizationNonneg hφ ℓ) hU hU' V
    have hinf : BoundCond.logRel A m φ V (U ⊓ U') ≤
        BoundCond.logRel A m φ V U + BoundCond.logRel A m φ V U' + ∑ ℓ ∈ valEqZero7 m,
            Real.log ℓ * A.locJoinDefect ℓ U U' := by
      simp only [BoundCond.logRel, ← Finset.sum_add_distrib, ← mul_add]
      exact BoundCond.SumSubtypeOfMemLogNatEqSum.infLeC fun ℓ =>
        AddNeTopLeAdd.addBd75 ℓ d (BoundCond.SumSubtypeOfMemLogNatEqSum.factorizationNonneg hφ ℓ) hU hU' V
    exact ⟨by linarith, by linarith⟩
  · classical
    have disjointSpan : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) fun f => valEqZero7 (m f) :=
        fun f _ f' _ ne =>
      Finset.disjoint_left.2 fun ℓ hℓ hDecEq => Finset.disjoint_left.1 (hcop ne).disjoint_primeFactors
        (Finset.mem_subtype.1 hℓ) (Finset.mem_subtype.1 hDecEq)
    have hq' : q ∉ Finset.univ.biUnion fun f => valEqZero7 (m f) := by
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
      exact fun f => qNotMem (hq f)
    refine (Finset.sum_le_sum fun f _ => logBound_231 d (hφ f) hU hU').trans ?_
    rw [← Finset.sum_biUnion disjointSpan]
    exact logBound_430 d q hU hU' hq'
end Arithmetic.E.ValMvP
end
end

/- P.M75175 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.BoundCond
open APF APF.Ultralimits APF.PPM RMA RLat
/-- 由A.rank_red推出val恒等式。 -/
private theorem redEq_13 (A : AGG) (P : Nat.Primes) (U : A.M.Sub Unit) : val (A.red P U) =
    val U := A.rank_red P U
/-- 用外延性验证并的上界。 -/
private theorem redBound_4 (A : AGG) (d : ArakDeg A) (P : Nat.Primes) {U U' : A.M.Sub Unit}
    (h : A.StepGen U) (h' : A.StepGen U') :
    val (A.red P (U ⊔ U')) - val (A.red P U ⊔ A.red P U') ≤ A.locJoinDefect P U U' := by
  have fin := AGG.matNe P
    (d.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) _ (AGG.smsSubmodules h h'))
  have cast : ∀ (K : Type) [CommRing K],
      matZ K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
          Matrix.fromCols 1 1 :=
    fun K _ => by ext i (j | j) <;> simp
  obtain ⟨le, index⟩ := A.map_red_le_and_rel_le P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (AGG.dirSp U U')
  have bound := ENNReal.toReal_mono fin index
  rw [FMS.relEqSub le, ← AGG.toRealE, ← AGG.mat86] at bound
  simpa only [AGG.dirSp, cast, A.red_directSum, SMS.Sub.directSumSubmsId, SMS.Sub.matEqS, FMS.subCardEq]
      using bound
/-- 由线性关系推出R1A。 -/
theorem boundRedBound : R1A := by
  intro A d P U U' h h'
  have bound := redBound_4 A d P h h'
  rw [supInfCommEq, subE3 ((A.red P).mono.le_map_sup U U'), subE3 ((A.red P).mono.map_inf_le U U')]
  refine ⟨bound, ?_⟩
  have above := val_sup_add_val_inf U U'
  have below := val_sup_add_val_inf (A.red P U) (A.red P U')
  simp only [redEq_13] at bound below ⊢
  linarith
/-- 由线性关系推出并的上界。 -/
private theorem addBd39 {L : Type*} [Lattice L] [RLat L] (a a' b b' : L) :
    rkDist (a ⊔ a') (b ⊔ b') ≤ rkDist a b + rkDist a' b' := by
  have right := relLeAddLe2 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [relBd4 (a ⊔ a') (b ⊔ a') (b ⊔ b'), relLeAddLe2 a b a']
/-- 由线性关系推出交的上界。 -/
private theorem addBd31 {L : Type*} [Lattice L] [RLat L] (a a' b b' : L) :
    rkDist (a ⊓ a') (b ⊓ b') ≤ rkDist a b + rkDist a' b' := by
  have right := relLeAddLe a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [relBd4 (a ⊓ a') (b ⊓ a') (b ⊓ b'), relLeAddLe a b a']
/-- 用归纳法证明A.StepGen。 -/
private theorem evalLeLevel (A : AGG) {α : Type} (f : α → A.M.Sub Unit) (x : sm6 α)
    (hx : x.ForAllA (fun a => A.StepGen (f a))) : A.StepGen (x.eval f) := by
  induction x with
  | atom a => exact hx
  | sup x y ih ih' => exact AGG.smsSup (ih hx.1) (ih' hx.2)
  | inf x y ih ih' => exact AGG.smsInf (ih hx.1) (ih' hx.2)
/-- 用归纳法证明该结论。 -/
theorem atomRed : CoefficientNormFamCond := by
  intro hR1 A d P α f V x hx
  induction x with
  | atom a =>
    show rkDist (A.red P (f a)) (V a) ≤ rkDist (A.red P (f a)) (V a) + 0
    linarith
  | sup x y ih ih' =>
    have e := hR1 A d P (x.eval f) (y.eval f) (evalLeLevel A f x hx.1) (evalLeLevel A f y hx.2)
    have t := relBd4 (A.red P (x.eval f ⊔ y.eval f)) (A.red P (x.eval f) ⊔ A.red P (y.eval f))
      (x.eval V ⊔ y.eval V)
    have s := addBd39 (A.red P (x.eval f)) (A.red P (y.eval f)) (x.eval V) (y.eval V)
    have i1A := ih hx.1
    have i2A := ih' hx.2
    show rkDist (A.red P (x.eval f ⊔ y.eval f)) (x.eval V ⊔ y.eval V) ≤
      (submAux_183 (fun a => rkDist (A.red P (f a)) (V a)) x + submAux_183 (fun a => rkDist (A.red P (f a)) (V a)) y) +
      (submAux_191 A P f x + submAux_191 A P f y + A.locJoinDefect P (x.eval f) (y.eval f))
    linarith [e.1]
  | inf x y ih ih' =>
    have e := hR1 A d P (x.eval f) (y.eval f) (evalLeLevel A f x hx.1) (evalLeLevel A f y hx.2)
    have t := relBd4 (A.red P (x.eval f ⊓ y.eval f)) (A.red P (x.eval f) ⊓ A.red P (y.eval f))
      (x.eval V ⊓ y.eval V)
    have s := addBd31 (A.red P (x.eval f)) (A.red P (y.eval f)) (x.eval V) (y.eval V)
    have i1A := ih hx.1
    have i2A := ih' hx.2
    show rkDist (A.red P (x.eval f ⊓ y.eval f)) (x.eval V ⊓ y.eval V) ≤
      (submAux_183 (fun a => rkDist (A.red P (f a)) (V a)) x + submAux_183 (fun a => rkDist (A.red P (f a)) (V a)) y) +
      (submAux_191 A P f x + submAux_191 A P f y + A.locJoinDefect P (x.eval f) (y.eval f))
    linarith [e.2]
end Arithmetic.E.BoundCond
end
end
end

/- P.M93672 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG APF.BinFm RMA APF.SMS.Sub APF.CSys
/-- 由多项式不等式推出ArithCond_191。 -/
theorem hsSub_2 : ArithCond_191 := by
  intro c2 A k E ℓ s u j G hk hs hus h₀ hs'
  have := Fact.mk ℓ.2
  set T := (A.pl ℓ).T
  set V : Fin (j + 1) → A.M.Sub Unit := fun i =>
      (E.rHBd ((s : ℚ), 1)).step ((E.sumR : ℝ) - j - (i : ℕ) * k)
  set Z := T.subA ((G : ℝ) * padicValInt ℓ u)
      (A.realize ℓ ((E.rHBd ((s : ℚ), 1)).step ((E.sumR : ℝ) - j - G * k)))
  have e0 : ratIm (PadicPure.ev 0 (j + 1)) (E.sections (j + 1)) = (E.rHBd (0, 1)).step ((E.sumR : ℝ) - j) := by
    have q : atTopElim ((0 : ℤ), (1 : ℤ)) = ((0 : ℚ), 1) := by simp [atTopElim]
    have := IsCoprimeInt.evalNeEqStep E (p := ((0 : ℤ), (1 : ℤ))) (q ▸ h₀) j
    rw [q] at this
    simpa using this
  have hPadicValIntEqBy_2 : (padicValInt ℓ u : ℝ) ≤ padicValInt ℓ s := by
    have h := (padicValInt_dvd_iff (p := ℓ) (padicValInt ℓ u) s).1 ((padicValInt_dvd u).trans hus)
    exact_mod_cast h.resolve_left hs
  have term : ∀ i : Fin (j + 1), T.scale ((i : ℕ) * padicValInt ℓ s) (A.realize ℓ (V i)) ≤ Z := by
    intro i
    have hC := (A.isPurerank ℓ (V i)).1
    rcases lt_or_ge (i : ℕ) G with hi | hi
    · refine le_trans ?_ le_sup_left
      have h1 : T.scale ((i : ℕ) * padicValInt ℓ s) (A.realize ℓ (V i)) ≤ A.realize ℓ (V i) := by
        have := subNonnegLe (T := T) (mul_nonneg (Nat.cast_nonneg (i : ℕ))
            (Nat.cast_nonneg (padicValInt ℓ s))) hC.1
        rwa [sId hC.1] at this
      refine h1.trans ((A.realize ℓ).mono (L2F.anti _ ?_))
      have : ((i : ℕ) : ℝ) ≤ G := by exact_mod_cast hi.le
      have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    · refine le_trans ?_ le_sup_right
      refine ((monotoneA _ hC.1 hSSIdMem).2 hC.2.1).trans (subNonnegLe ?_ hSSIdMem)
      have : (G : ℝ) ≤ (i : ℕ) := by exact_mod_cast hi
      have h0 : (0 : ℝ) ≤ padicValInt ℓ u := Nat.cast_nonneg _
      have h1 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      nlinarith
  have key : (A.realize ℓ (E.sections (j + 1))).map (PadicPure.ev 0 (j + 1)) ≤ Z := by
    have split := IsCoprimeInt.adjugateEqOne (g := !![1, -s; 0, 1])
        (by simp [Matrix.det_fin_two]) (j + 1)
    refine (monoE _ ((A.realize ℓ).mono (c2 A k E s j hk hs'))).trans ?_
    rw [grpOver3 ℓ split, SMS.Sub.hIdL, PadicPure.ev, mat38]
    have ev : (((!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * 0 +
        (!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * 1,
        (!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * 0 +
        (!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * 1)) =
        (-s, 1) := by simp
    rw [ev, ← PadicPure.ev, grpEqUniv]
    refine PadicPure.univLeZ _ _ fun i => ?_
    rw [PadicPure.dep2, A.map_smul_eq_scale_padicValInt ℓ _ (A.isPurerank ℓ _).1.1 _ (pow_ne_zero _ (neg_ne_zero.2 hs)),
      PadicPure.padicInt2 ℓ, show padicValInt ℓ (-s) = padicValInt ℓ s by simp [padicValInt]]
    exact term i
  calc T.rel (A.realize ℓ ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - j))) Z
      ≤ T.rel (A.realize ℓ (ratIm (PadicPure.ev 0 (j + 1)) (E.sections (j + 1))))
          ((A.realize ℓ (E.sections (j + 1))).map (PadicPure.ev 0 (j + 1))) +
        T.rel ((A.realize ℓ (E.sections (j + 1))).map (PadicPure.ev 0 (j + 1))) Z := by
        rw [e0]
        exact MSys.relBd2 _ _ _ _
    _ = A.localReal ℓ (PadicPure.ev 0 (j + 1)) (E.sections (j + 1)) := by
        rw [T.rel_eq_zero_of_le key, add_zero]
        rfl
end Arithmetic.E.ValMvP
end
end

/- P.M56371 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
open scoped NNReal
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
/-- 改写后证明APF.RMA.box恒等式。 -/
theorem negAddRevEq {L : Type*} [CRL L] (u v : L2F L) : (APF.RMA.box (u.negShift) (v.negShift)) = ((APF.RMA.box (u) (v))).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2, RMA.boxMidEqL,
    L2F.natAbsE, L2F.addE, neg_add_rev]
/-- 清分母后证明乘积的上界。 -/
theorem mulLePow_26 {W B I T N : ℝ} (hN : 0 < N)
    (h : B ^ 2 = (N * W) ^ 2 + T ^ 2 + 2 * (N * I)) :
    W * B ≤ N * W ^ 2 + I + T ^ 2 / (2 * N) := by
  have key : N * (W * B) ≤ N * (N * W ^ 2 + I + T ^ 2 / (2 * N)) := by
    have e : N * (T ^ 2 / (2 * N)) = T ^ 2 / 2 := by field_simp
    rw [mul_add, mul_add, e]
    nlinarith [sq_nonneg (N * W - B)]
  exact le_of_mul_le_mul_left key hN
/-- 由多项式不等式推出idealMvPowerSeries_3。 -/
theorem submHN_3 : idealMvPowerSeries_3 := by
  intro A d q w Θ R N m sm37 hMvPolyEq_24 hw hΘ hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hvol : (A.pl q).intE ((A.pl q).isUnitIffEval (m • w)) = 0 := ((A.pl q).intgIdL (m • w) (m • w)).2.1
  have toSm3 : StepLog ((N : ℝ≥0) • w) 1 ((N * R : ℕ) : ℝ) := suppMonomialIff.2 (by simpa using hw.smul N)
  have mΘ : StepLog Θ 1 ((N * R : ℕ) : ℝ) :=
    (suppMonomialIff.2 hΘ).lowNegLeNeg (by exact_mod_cast Nat.le_mul_of_pos_left R hN)
  have hcol := d.scalarBd3 one_pos (sm37.smul _) hMvPolyEq_24 toSm3 mΘ q _ hvol
  have h1 := ((A.pl q).matEqDist ((N : ℝ≥0) • w) (m • w)).1
  rw [L2F.eqNeSimpEq, L2F.eqNeSimpEq, mat9, matEqPow] at h1
  have h2 := (abs_le.1 ((A.pl q).distBd13 ((APF.RMA.box ((N : ℝ≥0) • w) (Θ))) ((A.pl q).isUnitIffEval (m • w)))).2
  rw [(A.pl q).dist5, L2F.eqNeSimpEq, val3] at h2
  have h3 := (A.pl q).natAbsEqMul m 0 Θ ((A.pl q).isUnitIffEval (m • w))
  rw [L2F.natAbsEqX] at h3
  have hsq := powEqMat ((N : ℝ≥0) • w.negShift) Θ.negShift
  rw [← L2F.eqNeSimpEq, negAddRevEq, L2F.eqNeSimpEq, val3, mat4] at hsq
  simp only [NNReal.coe_natCast] at h1 hsq
  have hMatrixEq_28 := mulLePow_26 (W := radius w.negShift) (B := radius ((APF.RMA.box ((N : ℝ≥0) • w) (Θ))).negShift)
      (I := cPair w.negShift Θ.negShift)
    (T := radius Θ.negShift) hN' hsq
  unfold contEqFderiv
  rw [h3, L2F.eqNeSimpEq, L2F.eqNeSimpEq, mat9]
  have hm : (0 : ℝ) ≤ m := m.2
  have hb : (A.pl q).b Θ ((A.pl q).isUnitIffEval (m • w)) ≤ A.scalarIm q ((N : ℝ≥0) • w) Θ
      + m * radius w.negShift * radius ((APF.RMA.box ((N : ℝ≥0) • w) (Θ))).negShift - N * m * radius w.negShift ^ 2 := by
    nlinarith
  have hm2Aux := mul_le_mul_of_nonneg_left hMatrixEq_28 (mul_nonneg hm hm)
  have := mul_le_mul_of_nonneg_left hb hm
  have e : (m : ℝ) * (m * radius Θ.negShift ^ 2 / (2 * N)) = m * m * (radius Θ.negShift ^ 2 / (2 * N)) := by ring
  rw [mul_add, e]
  linarith
end Arithmetic.E.ValMvP
end
end

/- P.M08191 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
section appAux_7
variable {T : CSys} {Γ : Type} [Group Γ] (a : T.Action Γ) (g : Γ)
/-- 逐点验证T.limTop2恒等式。 -/
theorem appEq_56 {S n : T.Sub Unit} (hS : S ∈ T.C Unit) (hn : n ∈ T.C Unit) :
    T.limTop2 (a.app g S) (a.app g n) = T.limTop2 S n := by
  unfold CSys.limTop2
  congr 1
  funext φ
  simp only [SMS.Sub.nId]
  have hp : T.scale (-φ) S ∈ T.C Unit := T.scaleC _ _ hS
  have hi : n ⊓ T.scale (-φ) S ∈ T.C Unit := (T.C Unit).inf_mem hn hp
  rw [← a.scale g (-φ) S hS, ← a.degLeN g hn hp]
  unfold CSys.comapNe
  rw [a.rel g _ hi _ hS, a.rel g _ hS _ hi]
/-- 用归纳法证明s.sup恒等式。 -/
theorem supEqApp {α : Type} (s : Finset α) (f : α → T.Sub Unit) (hf : ∀ i, f i ∈ T.C Unit) :
    s.sup (fun i => a.app g (f i)) = a.app g (s.sup f) ∧ s.sup f ∈ T.C Unit := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty]
    exact ⟨(a.numEqOne g).symm, T.bot_mem' Unit⟩
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ih.1, a.sup g _ (hf i) _ ih.2]
    exact ⟨rfl, (T.C Unit).sup_mem (hf i) ih.2⟩
end appAux_7
/-- 由A.isPurerank推出属于A.pl。 -/
theorem grpOverMembership_4 (A : AGG) (q : Nat.Primes) (S : A.M.Sub Unit) : A.realize q S ∈ (A.pl q).T.C Unit :=
  (A.isPurerank q S).1.1
/-- 改写后证明A.grpPrimes恒等式。 -/
theorem unfoldAppEqEq_2 (A : AGG) (q : Nat.Primes) (g : renamingGroup MAI) (n : A.X q) (S : A.M.Sub Unit) :
    A.grpPrimes q (cardPos2 A g S) (g • n) = A.grpPrimes q S n := by
  unfold AGG.grpPrimes cardPos2
  rw [← A.localAct_realize q g Unit S]
  exact appEq_56 (A.localAct q) g (grpOverMembership_4 A q S) ((A.pl q).T.L_le_C Unit n.pt.2)
/-- 逐点验证A.scalarIm恒等式。 -/
theorem scalarColumnImageEq_13 (A : AGG) (q : Nat.Primes) (g : renamingGroup MAI) (y z : A.M.F) :
    A.scalarIm q (A.toGsGeo.actFil g y) (A.toGsGeo.actFil g z) = A.scalarIm q y z := by
  unfold AGG.scalarIm
  refine congrArg (fun f : ℝ → ℝ => ∫ x, f x) ?_
  funext c
  refine congrArg ENNReal.toReal (iInf_congr fun s => ?_)
  rw [← A.toGsGeo.sgAbsEq2]
  simp only [GsGeo.stepEqAct, ← map_inf, ← A.localAct_realize q g Unit]
  have h := supEqApp (A.localAct q) g s (fun a => A.realize q (y.step a ⊓ z.step (c - a))) fun a =>
      grpOverMembership_4 A q _
  rw [h.1, (A.localAct q).rel g _ (grpOverMembership_4 A q _) _ h.2]
/-- 改写后证明LieCastCond。 -/
theorem unfoldAct : LieCastCond := by
  intro A d q g n
  refine ⟨fun S => unfoldAppEqEq_2 A q g n S, fun S hS => ?_, fun y hy => ?_, fun y z =>
      scalarColumnImageEq_13 A q g y z⟩
  · unfold poly2
    rw [unfoldAppEqEq_2, cardPos2, d.act g S hS]
  · unfold logAux_2
    rw [d.actAbsEq g hy, (A.placeEq q g y y n).2]
end Arithmetic.E.ValMvP
end
end

/- P.M94761 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
open MeasureTheory
open scoped NNReal
noncomputable section
namespace Arithmetic.E.BoundCond
open APF
/-- 用外延性验证乘积恒等式。 -/
private theorem stepEq_35 {L : Type*} [CRL L] {y : L2F L} {d t : ℝ} (pos : 0 < t)
    (law : y.rankMes = ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal) (c : ℝ) :
    val (y.step (c * t)) = gsReal (d / t) c := by
  have scale := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) d
  rw [mul_zero, mul_one, ← Real.toNNReal_of_nonneg (sq_nonneg d)] at scale
  rw [← L2F.rankstep, law, ← scale, map_measureReal_apply (by fun_prop) measurableSet_Ici,
      gsReal]
  congr 1
  ext a
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, div_mul_eq_mul_div, le_div_iff₀ pos]
open APF.RLat
/-- 改写后证明cardOnePt。 -/
theorem lawSqrt : cardOnePt := by
  intro L _ y v _ law c
  have hsq : ((Real.sqrt (v : ℝ)) ^ 2).toNNReal = v := by
    rw [Real.sq_sqrt (NNReal.coe_nonneg v), Real.toNNReal_coe]
  have h := stepEq_35 (y := y) (d := Real.sqrt v) (t := 1) one_pos
    (by rw [hsq]; exact law) c
  rwa [mul_one, div_one] at h
/-- 由线性关系推出该结论。 -/
theorem lawSqrt_2 : SubringSublatticeSubCond := by
  intro hT hV L _ x w v e r b hvAux hr law hd
  have hsvCore : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hvAux)
  have hvalAux := hV L w v hvAux law
  have e1 : Real.sqrt (2 * Real.pi * v) = Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [mul_comm (2 * Real.pi), Real.sqrt_mul (NNReal.coe_nonneg v)]
  have completionE : ∀ a : ℝ, rel (w.step (a - r)) (w.step a) ≤ r / Real.sqrt (2 * Real.pi * v) := by
    intro a
    have le : w.step a ≤ w.step (a - r) := w.anti (by linarith)
    rw [rel, inf_eq_right.2 le, hvalAux, hvalAux, e1]
    have h := hT (Real.sqrt v) (a - r) a hsvCore
    rw [show a - r - a = -r by ring, abs_neg, abs_of_pos hr] at h
    exact (le_abs_self _).trans h
  have traceBound_2 : ∀ (p q : L2F L) (a : ℝ), dist p q ≤ e → rel (p.step a) (q.step (a - r)) ≤
      (e / r) ^ 2 := by
    intro p q a h
    have c := L2F.relLeDist p q a hr
    have h0 : 0 ≤ dist p q := dist_nonneg
    have h2 : dist p q ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ h0 h 2
    rw [div_pow, le_div_iff₀ (by positivity)]
    linarith
  have h1 : rel (x.step b) (w.step b) ≤ (e / r) ^ 2 + r / Real.sqrt (2 * Real.pi * v) :=
    (relBd2 _ (w.step (b - r)) _).trans (add_le_add (traceBound_2 x w b hd) (completionE b))
  have h2 : rel (w.step b) (x.step b) ≤ (e / r) ^ 2 + r / Real.sqrt (2 * Real.pi * v) := by
    have t := relBd2 (w.step b) (w.step (b + r)) (x.step b)
    have c2 := traceBound_2 w x (b + r) (by rwa [dist_comm])
    have g2 := completionE (b + r)
    rw [add_sub_cancel_right] at c2 g2
    linarith
  rw [rel2, mul_div_assoc]
  linarith
end Arithmetic.E.BoundCond
end
end

/- P.M19531 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Arithmetic.E.BoundCond
/-- 逐步推得gaussianReal的上界。 -/
private theorem gaussianRealLeENNReal (a a' : ℝ) :
    gaussianReal 0 1 (Ico a a') ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * (a' - a)) := by
  rw [gaussianReal_apply 0 one_ne_zero]
  calc ∫⁻ x in Ico a a', gaussianPDF 0 1 x
      ≤ ∫⁻ _ in Ico a a', ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ := by
        refine lintegral_mono fun x => ?_
        simp only [gaussianPDF]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
        refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
        rw [neg_div]
        exact neg_nonpos.2 (by positivity)
    _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * (a' - a)) := by
        rw [setLIntegral_const, Real.volume_Ico, ← ENNReal.ofReal_mul (by positivity)]
/-- 用外延性验证差的上界。 -/
private theorem sqrtIci (d b b' : ℝ) (hd : 0 < d) (h : b ≤ b') :
    |APF.gsReal d b - APF.gsReal d b'| ≤ (b' - b) / (d * Real.sqrt (2 * Real.pi)) := by
  have hsetAux : ∀ c : ℝ, {z : ℝ | c ≤ d * z} = Ici (c / d) := fun c => by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_Ici, div_le_iff₀ hd, mul_comm z d]
  have hbdAux : b / d ≤ b' / d := div_le_div_of_nonneg_right h hd.le
  have split : gaussianReal 0 1 (Ici (b / d)) =
      gaussianReal 0 1 (Ico (b / d) (b' / d)) + gaussianReal 0 1 (Ici (b' / d)) := by
    rw [← Set.Ico_union_Ici_eq_Ici hbdAux]
    exact measure_union (Set.disjoint_left.2 fun z h1 h2 => (not_le.2 h1.2) h2) measurableSet_Ici
  have e : APF.gsReal d b - APF.gsReal d b' =
      (gaussianReal 0 1 (Ico (b / d) (b' / d))).toReal := by
    simp only [APF.gsReal, hsetAux, measureReal_def, split]
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    ring
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hnn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (b' / d - b / d) :=
    mul_nonneg (inv_nonneg.2 hs.le) (sub_nonneg.2 hbdAux)
  rw [e, abs_of_nonneg ENNReal.toReal_nonneg]
  refine (ENNReal.toReal_le_of_le_ofReal hnn (gaussianRealLeENNReal _ _)).trans (le_of_eq ?_)
  field_simp
/-- 改写后证明该结论。 -/
theorem leTotalAbsSubComm : NumberFieldMvPolyCond_2 := by
  intro d b b' hd
  rcases le_total b b' with h | h
  · rw [abs_sub_comm b b', abs_of_nonneg (sub_nonneg.2 h)]
    exact sqrtIci d b b' hd h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    exact sqrtIci d b' b hd h
end Arithmetic.E.BoundCond
end
end

/- P.M99827 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.BoundCond
open APF APF.Ultralimits APF.PPM RMA RLat
/-- 要求所需的B存在。 -/
def sr28 : Prop := ∀ (A : AGG) (d : ArakDeg A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ)
    (x : sm6 α),
  x.ForAllA (fun a => A.StepGen (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ submAux_177 x * (4 + submAux_177 x * (D + 4)) / (η * Real.log 2) ∧
    ∀ P, P ∉ B → ∀ V : α → (A.res P).M.Sub Unit,
      rkDist (A.red P (x.eval f)) (x.eval V) ≤ submAux_183 (fun a => rkDist (A.red P (f a)) (V a)) x + submAux_177 x * η
/-- 由hx推出sr28。 -/
theorem expPeriod (r2 : R2Core) (prodEqMul : AlgebraicNumbersIsCMCond) : sr28 := by
  intro A d α f D η x hx hη
  obtain ⟨B, hB, hP⟩ := prodEqMul A d α f D η x hx hη
  exact ⟨B, hB, fun P logHt8 V => (r2 A d P α f V x (sm6.ForAllA.mono (fun _ h => h.1) hx)).trans
    (add_le_add le_rfl (hP P logHt8))⟩
end Arithmetic.E.BoundCond
end
end
end
