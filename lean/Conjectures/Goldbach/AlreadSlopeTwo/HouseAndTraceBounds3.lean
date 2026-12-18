import Conjectures.Goldbach.AlreadSlopeTwo.FieldInequality
import Conjectures.Goldbach.AlreadSlopeTwo.WittExponentials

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

/-! 由各个共轭绝对值的上界估计代数整数的迹，并控制整系数关系中的变量。 -/

section -- P.M55978
noncomputable section
namespace Arithmetic.AllDegreesForm.GenerationCharNeOneTheory
open NumberField Module
/-- 以 (∏ i ∈ g, u i) * ∏ i ∈ gᶜ, (1 - u i) 定义此量。 -/ def oneLeVal {R : Type} [CommRing R] {D : ℕ} (u : Fin D → R) (g : Finset (Fin D)) : R :=
  (∏ i ∈ g, u i) * ∏ i ∈ gᶜ, (1 - u i)
/-- 要求存在 Q 使 x - Polynomial.aeval θ Q ∈ I。 -/ private def PolyAevalCond_3 {F : Type} [Field F] (θ : 𝓞 F) (I : Ideal (𝓞 F)) : Prop :=
  ∀ x : 𝓞 F, ∃ Q : Polynomial ℤ, x - Polynomial.aeval θ Q ∈ I
section Generation
variable {F : Type} [Field F] [NumberField F]
/-- 逐步推得 finrank ℚ F ≤ 2 ^ indicator2 F。 -/ theorem finrankLeIndicatorEq : finrank ℚ F ≤ 2 ^ indicator2 F := by
  have h := Nat.le_pow_clog (by norm_num : 1 < 2) (finrank ℚ F)
  calc finrank ℚ F ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := h
    _ ≤ 2 ^ indicator2 F := Nat.pow_le_pow_right (by norm_num) (by unfold indicator2; omega)
/-- 求出 ℤ, Polynomial.aeval θ Q 的等价表达式。 -/ private lemma polynomialEqRange (θ : 𝓞 F) (Q : Polynomial ℤ) :
    ∃ P : ℕ → ℤ, Polynomial.aeval θ Q = ∑ k ∈ Finset.range (finrank ℚ F), (P k : 𝓞 F) * θ ^ k := by
  classical
  set p := LinearMap.charpoly (Algebra.lmul ℤ (𝓞 F) θ) with hp
  have hmonAux : p.Monic := LinearMap.charpoly_monic _
  have hdegAux : p.natDegree = finrank ℚ F := by
    rw [hp, LinearMap.charpoly_natDegree, RingOfIntegers.rank]
  have h0 : Polynomial.aeval θ p = 0 := by
    have h1 := LinearMap.aeval_self_charpoly (Algebra.lmul ℤ (𝓞 F) θ)
    rw [← hp, Polynomial.aeval_algHom_apply] at h1
    have h3 := congrArg (fun g : Module.End ℤ (𝓞 F) => g 1) h1
    simpa using h3
  have hpos : 0 < finrank ℚ F := Module.finrank_pos
  have hNeA : p ≠ 1 := by
    intro h
    rw [h, Polynomial.natDegree_one] at hdegAux
    omega
  refine ⟨fun k => (Polynomial.modByMonic Q p).coeff k, ?_⟩
  have hmodAux : Polynomial.aeval θ Q = Polynomial.aeval θ (Polynomial.modByMonic Q p) := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div Q p]
    simp [h0]
  rw [hmodAux, Polynomial.aeval_eq_sum_range' (hdegAux ▸ Polynomial.natDegree_modByMonic_lt Q hmonAux hNeA)]
  simp [zsmul_eq_mul]
omit [NumberField F] in
/-- 改写后证明 PolyAevalCond_3 θ' I。 -/ private lemma PolyAevalCond_3.congr {θ θ' : 𝓞 F} {I : Ideal (𝓞 F)} (h : θ - θ' ∈ I)
    (hθ : PolyAevalCond_3 θ I) : PolyAevalCond_3 θ' I := by
  intro x
  obtain ⟨Q, hQ⟩ := hθ x
  refine ⟨Q, ?_⟩
  have e : Ideal.Quotient.mk I θ = Ideal.Quotient.mk I θ' := Ideal.Quotient.eq.mpr h
  have h1 := Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ ℤ I) θ Q
  have h2 := Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ ℤ I) θ' Q
  simp only [Ideal.Quotient.mkₐ_eq_mk] at h1 h2
  have h3 : Polynomial.aeval θ Q - Polynomial.aeval θ' Q ∈ I := by
    rw [← Ideal.Quotient.eq, ← h1, ← h2, e]
  have := I.add_mem hQ h3
  simpa using this
omit [NumberField F] in
/-- 改写后证明 PolyAevalCond_3 θ (I ⊓ J)。 -/ private lemma PolyAevalCond_3.degLeN {θ : 𝓞 F} {I J : Ideal (𝓞 F)} (hI : PolyAevalCond_3 θ I)
    (hJA : PolyAevalCond_3 θ J) (m : ℤ) (hm : (m : 𝓞 F) ∈ I) (hm' : (1 - m : 𝓞 F) ∈ J) : PolyAevalCond_3 θ (I ⊓ J) := by
  intro x
  obtain ⟨P, hP⟩ := hI x
  obtain ⟨Q, hQ⟩ := hJA x
  refine ⟨(1 - Polynomial.C m) * P + Polynomial.C m * Q, ?_⟩
  have e : x - Polynomial.aeval θ ((1 - Polynomial.C m) * P + Polynomial.C m * Q) = (1 - m) * (x - Polynomial.aeval θ P) + m * (x - Polynomial.aeval θ Q) := by
    simp only [map_add, map_mul, map_sub, map_one, eq_intCast, map_intCast]
    ring
  rw [e, Ideal.mem_inf]
  exact ⟨I.add_mem (I.mul_mem_left _ hP) (I.mul_mem_right _ hm), J.add_mem (J.mul_mem_right _ hm') (J.mul_mem_left _ hQ)⟩
/-- 改写后证明 (ringChar (𝓞 F ⧸ P)).Prime 等条件。 -/ private lemma ringCharMemP (P : Ideal (𝓞 F)) (hP : P.IsMaximal ∧ P ≠ ⊥) :
    (ringChar (𝓞 F ⧸ P)).Prime ∧ ((ringChar (𝓞 F ⧸ P) : ℕ) : 𝓞 F) ∈ P := by
  have := hP.1
  have hNeA : ringChar (𝓞 F ⧸ P) ≠ 0 := CharP.char_ne_zero_of_finite (𝓞 F ⧸ P) _
  refine ⟨CharP.char_prime_of_ne_zero (𝓞 F ⧸ P) hNeA, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact ringChar.Nat.cast_ringChar
/-- 用归纳法证明乘方的等式。 -/ private lemma PolyAevalCond_3.infGtPow (T : Finset (Ideal (𝓞 F))) (n : Ideal (𝓞 F) → ℕ)
    (θ : 𝓞 F) (hT : ∀ P ∈ T, P.IsMaximal ∧ P ≠ ⊥)
    (hchar : Set.InjOn (fun P : Ideal (𝓞 F) => ringChar (𝓞 F ⧸ P)) T)
    (hgen : ∀ P ∈ T, PolyAevalCond_3 θ (P ^ n P)) : PolyAevalCond_3 θ (T.inf fun P => P ^ n P) := by
  classical
  -- 对 T 作归纳，分别处理初始情形与归纳步骤。
  induction T using Finset.induction_on with
  | empty => intro x; exact ⟨0, by simp⟩
  | insert P T hPdimT ih =>
    rw [Finset.inf_insert]
    have hT' : ∀ Q ∈ T, Q.IsMaximal ∧ Q ≠ ⊥ := fun Q hQ => hT Q (Finset.mem_insert_of_mem hQ)
    have hInjOnEq : Set.InjOn (fun P : Ideal (𝓞 F) => ringChar (𝓞 F ⧸ P)) T := hchar.mono (by simp [Finset.coe_insert])
    have hrestA := ih hT' hInjOnEq (fun Q hQ => hgen Q (Finset.mem_insert_of_mem hQ))
    obtain ⟨hp, hpP⟩ := ringCharMemP P (hT P (Finset.mem_insert_self P T))
    set N : ℕ := ∏ Q ∈ T, ringChar (𝓞 F ⧸ Q) ^ n Q with hN
    have hcop : Nat.Coprime (ringChar (𝓞 F ⧸ P) ^ n P) N := by
      refine Nat.Coprime.pow_left _ (Nat.Coprime.prod_right fun Q hQ => Nat.Coprime.pow_right _ ?_)
      have hq := (ringCharMemP Q (hT' Q hQ)).1
      refine (Nat.coprime_primes hp hq).mpr fun h => hPdimT ?_
      have := hchar (by simp) (by simp [hQ]) h
      exact this ▸ hQ
    obtain ⟨α, β, hαβ⟩ := Nat.isCoprime_iff_coprime.mpr hcop
    refine PolyAevalCond_3.degLeN (hgen P (Finset.mem_insert_self P T)) hrestA
      (α * ((ringChar (𝓞 F ⧸ P) ^ n P : ℕ) : ℤ)) ?_ ?_
    · push_cast
      exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hpP _)
    · have e : (1 - ((α * ((ringChar (𝓞 F ⧸ P) ^ n P : ℕ) : ℤ) : ℤ) : 𝓞 F)) = ((β : ℤ) : 𝓞 F) * ((N : ℕ) : 𝓞 F) := by
        have := congrArg (fun z : ℤ => (z : 𝓞 F)) hαβ
        push_cast at this ⊢
        linear_combination -this
      rw [e]
      refine Ideal.mul_mem_left _ _ (Submodule.mem_finsetInf.mpr fun Q hQ => ?_)
      rw [hN, Nat.cast_prod, ← Finset.mul_prod_erase T _ hQ]
      refine Ideal.mul_mem_right _ _ ?_
      push_cast
      exact Ideal.pow_mem_pow (ringCharMemP Q (hT' Q hQ)).2 _
/-- 改写后证明 π ^ j ∉ P ^ (j + 1)。 -/ private lemma powNotMem {A : Type} [CommRing A] [IsDedekindDomain A] {P : Ideal A}
    [P.IsPrime] (hP : P ≠ ⊥) {π : A} (hπ : π ∈ P) (hAsIdealNotMem : π ∉ P ^ 2) (j : ℕ) : π ^ j ∉ P ^ (j + 1) := by
  intro h
  have hprime : Prime P := Ideal.prime_of_isPrime hP inferInstance
  obtain ⟨J, hJA⟩ : P ∣ Ideal.span {π} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hπ)
  have hJP : ¬ P ∣ J := by
    rintro ⟨K, rfl⟩
    apply hAsIdealNotMem
    rw [← Ideal.span_singleton_le_iff_mem, hJA, pow_two, ← mul_assoc]
    exact Ideal.mul_le_left
  apply hJP
  have h1 : P ^ (j + 1) ∣ Ideal.span {π} ^ j := by
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
    exact h
  rw [hJA, mul_pow, pow_succ] at h1
  exact hprime.dvd_of_dvd_pow ((mul_dvd_mul_iff_left (pow_ne_zero j hP)).mp h1)
/-- 给出 P ^ j 的上界。 -/ private lemma powLeIdeal {A : Type} [CommRing A] [IsDedekindDomain A] {P : Ideal A}
    [P.IsPrime] (hP : P ≠ ⊥) {π : A} (hπ : π ∈ P) (hAsIdealNotMem : π ∉ P ^ 2) (j : ℕ) : P ^ j ≤ Ideal.span {π ^ j} ⊔ P ^ (j + 1) := by
  have hle : Ideal.span {π ^ j} ⊔ P ^ (j + 1) ≤ P ^ j := sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_mem_pow hπ j))
      (Ideal.pow_le_pow_right (Nat.le_succ j))
  have hlt : P ^ (j + 1) < Ideal.span {π ^ j} ⊔ P ^ (j + 1) := lt_of_le_of_ne le_sup_right fun h => powNotMem hP hπ hAsIdealNotMem j (by
      rw [h]; exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  exact (Ideal.eq_prime_pow_of_succ_lt_of_le hP hlt hle).ge
/-- 选取 θ 使 PolyAevalCond_3 θ (P ^ n)。 -/ private lemma existsIdealQuotient_3 (P : Ideal (𝓞 F)) [P.IsMaximal] (hP : P ≠ ⊥) (n : ℕ) :
    ∃ θ, PolyAevalCond_3 θ (P ^ n) := by
  classical
  let _ := Ideal.Quotient.field P
  let _ := Fintype.ofFinite (𝓞 F ⧸ P)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (𝓞 F ⧸ P)ˣ)
  obtain ⟨ζ, hζ⟩ := Ideal.Quotient.mk_surjective (g : 𝓞 F ⧸ P)
  have hpowA : ∀ y : 𝓞 F, y ^ Fintype.card (𝓞 F ⧸ P) - y ∈ P := fun y => by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, FiniteField.pow_card, sub_self]
  have hq : (Fintype.card (𝓞 F ⧸ P) : 𝓞 F) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact FiniteField.cast_card_eq_zero _
  obtain ⟨hAlgebraMapNeZero_2, hValueNeZero, hAlgebraMapNeRoot_4⟩ : ∃ x ∈ P, x ∉ P ^ 2 := by
    by_contra h
    have hle : P ≤ P ^ 2 := fun x hx => by_contra fun h' => h ⟨x, hx, h'⟩
    have h2 : P * P = P * 1 := by
      rw [mul_one, ← pow_two]
      exact le_antisymm (Ideal.pow_le_self two_ne_zero) hle
    have h1 : P = 1 := mul_left_cancel₀ hP h2
    exact (‹P.IsMaximal›).ne_top (by rw [h1, Ideal.one_eq_top])
  set q := Fintype.card (𝓞 F ⧸ P) with rangePoly_2
  obtain ⟨θ, hRingChar_2, hIsNonarchimedeanBound⟩ : ∃ θ : 𝓞 F, θ - ζ ∈ P ∧ θ ^ q - θ ∉ P ^ 2 := by
    by_cases h : ζ ^ q - ζ ∈ P ^ 2
    · refine ⟨ζ + hAlgebraMapNeZero_2, by simpa using hValueNeZero, fun h' => hAlgebraMapNeRoot_4 ?_⟩
      obtain ⟨k, hk⟩ := Polynomial.binomExpansion
        (Polynomial.X ^ q - Polynomial.X : Polynomial (𝓞 F)) ζ hAlgebraMapNeZero_2
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one] at hk
      have e : hAlgebraMapNeZero_2 = (ζ ^ q - ζ) + (q : 𝓞 F) * ζ ^ (q - 1) * hAlgebraMapNeZero_2 + k * hAlgebraMapNeZero_2 ^ 2 -
          ((ζ + hAlgebraMapNeZero_2) ^ q - (ζ + hAlgebraMapNeZero_2)) := by
        rw [hk]; ring
      rw [e]
      refine Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.add_mem _ h ?_) ?_) h'
      · rw [pow_two]
        exact Ideal.mul_mem_mul (Ideal.mul_mem_right _ P hq) hValueNeZero
      · exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hValueNeZero 2)
    · exact ⟨ζ, by simp, h⟩
  have hres : ∀ z : 𝓞 F, ∃ Q : Polynomial ℤ, z - Polynomial.aeval θ Q ∈ P := by
    intro z
    by_cases hz : Ideal.Quotient.mk P z = 0
    · exact ⟨0, by simpa [Ideal.Quotient.eq_zero_iff_mem] using hz⟩
    · obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 _ hz))
      refine ⟨Polynomial.X ^ k, ?_⟩
      have hθ : Ideal.Quotient.mk P θ = Ideal.Quotient.mk P ζ := Ideal.Quotient.eq.mpr hRingChar_2
      have hk' := congrArg Units.val hk
      simp only [Units.val_pow_eq_pow_val, Units.val_mk0] at hk'
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, Polynomial.aeval_X, map_pow, hθ, hζ, hk', sub_self]
  refine ⟨θ, fun x => ?_⟩
  have hPMembership : θ ^ q - θ ∈ P := hpowA θ
  have key : ∀ j, ∃ Q : Polynomial ℤ, x - Polynomial.aeval θ Q ∈ P ^ j := by
    intro j
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨Q, hQ⟩ := ih
      obtain ⟨z, hz, w, hw, hzw⟩ := Submodule.mem_sup.mp (powLeIdeal hP hPMembership hIsNonarchimedeanBound j hQ)
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      obtain ⟨R, hR⟩ := hres r
      refine ⟨Q + R * (Polynomial.X ^ q - Polynomial.X) ^ j, ?_⟩
      have e : x - Polynomial.aeval θ (Q + R * (Polynomial.X ^ q - Polynomial.X) ^ j) = (θ ^ q - θ) ^ j * (r - Polynomial.aeval θ R) + w := by
        simp only [map_add, map_mul, map_pow, map_sub, Polynomial.aeval_X]
        linear_combination (-1 : 𝓞 F) * hzw
      rw [e, pow_succ]
      exact Ideal.add_mem _ (Ideal.mul_mem_mul (Ideal.pow_mem_pow hPMembership j) hR) hw
  exact key n
/-- 逐步推得 T.card ≤ finrank ℚ F。 -/ private lemma cardLeFinrank_16 (p : ℕ) (T : Finset (Ideal (𝓞 F)))
    (hT : ∀ P ∈ T, P.IsMaximal ∧ P ≠ ⊥ ∧ ringChar (𝓞 F ⧸ P) = p) : T.card ≤ finrank ℚ F := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨P₀, hP₀⟩
  · simp
  have hfin : ∀ P ∈ T, Finite (𝓞 F ⧸ P) := by
    intro P hP
    apply Nat.finite_of_card_ne_zero
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    exact fun h => (hT P hP).2.1 (Ideal.absNorm_eq_zero_iff.mp h)
  have hchar : ∀ P ∈ T, CharP (𝓞 F ⧸ P) p := fun P hP => (hT P hP).2.2 ▸ ringChar.charP _
  have hmem : ∀ P ∈ T, ((p : ℕ) : 𝓞 F) ∈ P := by
    intro P hP
    have := hchar P hP
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact CharP.cast_eq_zero _ p
  have hcard : ∀ P ∈ T, p ≤ Ideal.absNorm P := by
    intro P hP
    have := hchar P hP
    have := hfin P hP
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    have h := Nat.card_le_card_of_injective _ (ZMod.castHom_injective (R := 𝓞 F ⧸ P) (n := p))
    simpa [Nat.card_zmod] using h
  have hp2 : 1 < p := by
    have := hchar P₀ hP₀
    have := hfin P₀ hP₀
    have : P₀.IsMaximal := (hT P₀ hP₀).1
    have h0 := CharP.char_ne_zero_of_finite (𝓞 F ⧸ P₀) p
    have h1 := CharP.char_ne_one (𝓞 F ⧸ P₀) p
    omega
  have hle : Ideal.span {((p : ℕ) : 𝓞 F)} ≤ ∏ P ∈ T, P := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime]
    · simp only [le_iInf_iff]
      intro P hP
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact hmem P hP
    · intro P hP Q hQ hPQ
      have := (hT P hP).1
      have := (hT Q hQ).1
      exact Ideal.isCoprime_of_isMaximal hPQ
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [map_prod, Ideal.absNorm_span_singleton] at hdvd
  have hnorm : (Algebra.norm ℤ ((p : ℕ) : 𝓞 F)).natAbs = p ^ finrank ℚ F := by
    have : ((p : ℕ) : 𝓞 F) = algebraMap ℤ (𝓞 F) (p : ℤ) := by simp
    rw [this, Algebra.norm_algebraMap, RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]
  rw [hnorm] at hdvd
  have hpos : 0 < p ^ finrank ℚ F := pow_pos (by omega) _
  have h1 : p ^ T.card ≤ ∏ P ∈ T, Ideal.absNorm P := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun P hP => hcard P hP
  exact (Nat.pow_le_pow_iff_right hp2).mp (h1.trans (Nat.le_of_dvd hpos hdvd))
/-- 逐步推得 P = Q。 -/ private lemma dLeLam (S : Finset (Ideal (𝓞 F))) (hS : ∀ P ∈ S, P.IsMaximal ∧ P ≠ ⊥) :
    ∃ ℓ : Ideal (𝓞 F) → Finset (Fin (indicator2 F)), ∀ P ∈ S, ∀ Q ∈ S, ℓ P = ℓ Q → ringChar (𝓞 F ⧸ P) = ringChar (𝓞 F ⧸ Q) → P = Q := by
  classical
  have hSLeUniv : ∀ p : ℕ, ∃ φ : Ideal (𝓞 F) → Finset (Fin (indicator2 F)), Set.InjOn φ (S.filter fun P => ringChar (𝓞 F ⧸ P) = p) := by
    intro p
    set T := S.filter fun P => ringChar (𝓞 F ⧸ P) = p
    have hT : T.card ≤ finrank ℚ F := cardLeFinrank_16 p T fun P hP => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hP
      exact ⟨(hS P h1).1, (hS P h1).2, h2⟩
    have hc : Fintype.card T ≤ Fintype.card (Finset (Fin (indicator2 F))) := by
      rw [Fintype.card_coe, Fintype.card_finset, Fintype.card_fin]
      exact hT.trans finrankLeIndicatorEq
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
    refine ⟨fun P => if h : P ∈ T then e ⟨P, h⟩ else ∅, ?_⟩
    intro P hP Q hQ hPQ
    have hP' : P ∈ T := Finset.mem_coe.mp hP
    have hQ' : Q ∈ T := Finset.mem_coe.mp hQ
    simp only [hP', hQ', ↓reduceDIte] at hPQ
    exact congrArg Subtype.val (e.injective hPQ)
  choose φ hφ using hSLeUniv
  refine ⟨fun P => φ (ringChar (𝓞 F ⧸ P)) P, ?_⟩
  intro P hP Q hQ hPQ hc
  simp only at hPQ
  rw [← hc] at hPQ
  exact hφ _ (Finset.mem_filter.mpr ⟨hP, rfl⟩) (Finset.mem_filter.mpr ⟨hQ, hc.symm⟩) hPQ
/-- 改写后证明 ‖φ x‖ ≤ house x。 -/ private lemma normLeHouse_5 {F : Type} [Field F] [NumberField F] (φ : F →+* ℂ) (x : F) :
    ‖φ x‖ ≤ house x := by
  rw [house_eq_sup']
  exact_mod_cast Finset.le_sup' (fun φ : F →+* ℂ ↦ ‖φ x‖₊) (Finset.mem_univ φ)
/-- 改写后证明 house x ≤ B。 -/ private lemma houseLeB {F : Type} [Field F] [NumberField F] (x : F) (B : ℝ)
    (h : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) : house x ≤ B := by
  obtain ⟨φ, -, hφ⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun φ : F →+* ℂ ↦ ‖φ x‖₊)
  rw [house_eq_sup', hφ]
  exact h φ
/-- 改写后证明 w x ≤ house x。 -/ private lemma houseBound {F : Type} [Field F] [NumberField F] (w : InfinitePlace F) (x : F) :
    w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact normLeHouse_5 _ x
/-- 构造满足理想条件的 S。 -/ private lemma isMaximalLeIdeal (a : 𝓞 F) (ha : a ≠ 0) :
    ∃ (S : Finset (Ideal (𝓞 F))) (n : Ideal (𝓞 F) → ℕ), (∀ P ∈ S, P.IsMaximal ∧ P ≠ ⊥) ∧ (S.inf fun P => P ^ n P) ≤ Ideal.span {a} := by
  classical
  have hI : Ideal.span {a} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  set N := UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a})
  have hprime : ∀ P ∈ N.toFinset, Prime P := fun P hP =>
    UniqueFactorizationMonoid.prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
  refine ⟨N.toFinset, fun P => N.count P, fun P hP => ?_, ?_⟩
  · have hP0 : P ≠ ⊥ := (hprime P hP).ne_zero
    exact ⟨Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime (hprime P hP)) hP0, hP0⟩
  · have h := IsDedekindDomain.inf_pow_eq_prod_of_prime N.toFinset (fun P => P)
      (fun P => N.count P) hprime (fun P _ Q _ h => h)
    rw [h, ← Finset.prod_multiset_count, Ideal.prod_normalizedFactors_eq_self hI]
/-- 选取 z 使 a ∣ y - z。 -/ theorem houseBound_9 (a y : 𝓞 F) (ha : a ≠ 0) :
    ∃ z : 𝓞 F, a ∣ y - z ∧ house (z : F) ≤ finrankExp F * house (a : F) := by
  obtain ⟨c, hc⟩ := huFractionalIdeal F y a ha
  refine ⟨y - c * a, ⟨c, by ring⟩, houseLeB _ _ fun φ => ?_⟩
  have h := hc (InfinitePlace.mk φ)
  rw [InfinitePlace.apply, InfinitePlace.apply] at h
  refine h.trans (mul_le_mul_of_nonneg_left (normLeHouse_5 φ _) ?_)
  unfold finrankExp
  positivity
/-- 选取 M 使 0 < M。 -/ theorem housePos (a : 𝓞 F) (ha : a ≠ 0) :
    ∃ M : ℕ, 0 < M ∧ a ∣ (M : 𝓞 F) ∧ (M : ℝ) ≤ house (a : F) ^ finrank ℚ F := by
  have hI : Ideal.span {a} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  refine ⟨Ideal.absNorm (Ideal.span {a}), Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff]), Ideal.mem_span_singleton.mp (Ideal.absNorm_mem _), ?_⟩
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
  have h1 : ((Algebra.norm ℤ a : ℤ) : ℝ) = ((Algebra.norm ℚ (a : F) : ℚ) : ℝ) := by
    rw [← Algebra.coe_norm_int]; norm_cast
  rw [h1, ← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun w _ => by positivity)
    (fun w _ => pow_le_pow_left₀ (by positivity) (houseBound w _) _)
/-- 求出 f (oneLeVal u g) 的等价表达式。 -/ private lemma mapMulMapProdGt {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {D : ℕ}
    (u : Fin D → R) (g : Finset (Fin D)) : f (oneLeVal u g) = oneLeVal (fun i => f (u i)) g := by
  simp [oneLeVal, map_mul, map_prod, map_sub, map_one]
/-- 用反证法证明oneLeVal的归属条件。 -/ private lemma unfoldProdEqOneMem {R : Type} [CommRing R] {D : ℕ} (g h : Finset (Fin D)) :
    oneLeVal (fun i => if i ∈ h then (1 : R) else 0) g = if g = h then 1 else 0 := by
  classical
  unfold oneLeVal
  by_cases hgh : g = h
  · subst hgh
    have h1 : ∏ i ∈ g, (fun i => if i ∈ g then (1 : R) else 0) i = 1 := Finset.prod_eq_one fun i hi => by simp [hi]
    have h2 : ∏ i ∈ gᶜ, (1 - (fun i => if i ∈ g then (1 : R) else 0) i) = 1 := Finset.prod_eq_one fun i hi => by simp [Finset.mem_compl.mp hi]
    rw [h1, h2]
    simp
  · simp only [hgh, ↓reduceIte]
    by_cases hsub : g ⊆ h
    · obtain ⟨i, hihImpl, hig⟩ : ∃ i ∈ h, i ∉ g := by
        by_contra hNeA
        exact hgh (Finset.Subset.antisymm hsub fun i hi => by
          by_contra hig
          exact hNeA ⟨i, hi, hig⟩)
      rw [Finset.prod_eq_zero (i := i) (Finset.mem_compl.mpr hig) (by simp [hihImpl]), mul_zero]
    · obtain ⟨i, hig, hihImpl⟩ := Finset.not_subset.mp hsub
      rw [Finset.prod_eq_zero (i := i) hig (by simp [hihImpl]), zero_mul]
/-- 构造满足维数条件的 u。 -/ theorem sumMemRange (a : 𝓞 F) (ha : a ≠ 0) :
    ∃ (u : Fin (indicator2 F) → 𝓞 F) (θ : 𝓞 F), ∀ x : 𝓞 F, ∃ P : Finset (Fin (indicator2 F)) → ℕ → ℤ,
        x - ∑ g, oneLeVal u g * ∑ k ∈ Finset.range (finrank ℚ F), (P g k : 𝓞 F) * θ ^ k ∈ Ideal.span {a} := by
  classical
  obtain ⟨S, n, hS, hle⟩ := isMaximalLeIdeal a ha
  obtain ⟨ℓ, hℓ⟩ := dLeLam S hS
  have hprime : ∀ P ∈ S, Prime (id P : Ideal (𝓞 F)) := fun P hP =>
    Ideal.prime_of_isPrime (hS P hP).2 (hS P hP).1.isPrime
  have hcop : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → (id P : Ideal (𝓞 F)) ≠ id Q := fun _ _ _ _ h => h
  have hu : ∀ i : Fin (indicator2 F), ∃ y : 𝓞 F, ∀ (P) (hP : P ∈ S), y - (fun Q : S => if i ∈ ℓ Q.1 then (1 : 𝓞 F) else 0) ⟨P, hP⟩ ∈ id P ^ n P :=
    fun i => IsDedekindDomain.exists_forall_sub_mem_ideal id n hprime hcop
      (fun Q : S => if i ∈ ℓ Q.1 then (1 : 𝓞 F) else 0)
  choose u hu using hu
  have hPMem2 : ∀ P ∈ S, ∃ θ : 𝓞 F, PolyAevalCond_3 θ (P ^ n P) := fun P hP => by
    have := (hS P hP).1
    exact existsIdealQuotient_3 P (hS P hP).2 (n P)
  choose ringCharAux hPMem2 using hPMem2
  obtain ⟨θ, hθ⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal id n hprime hcop
    (fun Q : S => ringCharAux Q.1 Q.2)
  have hPowEq_114 : ∀ P (hP : P ∈ S), PolyAevalCond_3 θ (P ^ n P) := fun P hP =>
    (hPMem2 P hP).congr (by rw [← neg_sub]; exact neg_mem (hθ P hP))
  have hgen : ∀ g : Finset (Fin (indicator2 F)), PolyAevalCond_3 θ ((S.filter fun P => ℓ P = g).inf fun P => P ^ n P) := fun g =>
    PolyAevalCond_3.infGtPow _ n θ (fun P hP => hS P (Finset.mem_filter.mp hP).1)
      (fun P hP Q hQ hPQ => hℓ P (Finset.mem_filter.mp hP).1 Q (Finset.mem_filter.mp hQ).1
        ((Finset.mem_filter.mp hP).2.trans (Finset.mem_filter.mp hQ).2.symm) hPQ)
      (fun P hP => hPowEq_114 P (Finset.mem_filter.mp hP).1)
  refine ⟨u, θ, fun x => ?_⟩
  choose Q hQ using fun g => hgen g x
  choose P hP using fun g => polynomialEqRange θ (Q g)
  refine ⟨P, ?_⟩
  have hsum : (∑ g, oneLeVal u g * ∑ k ∈ Finset.range (finrank ℚ F), (P g k : 𝓞 F) * θ ^ k) = ∑ g, oneLeVal u g * Polynomial.aeval θ (Q g) :=
    Finset.sum_congr rfl fun g _ => by rw [hP g]
  rw [hsum]
  refine hle (Submodule.mem_finsetInf.mpr fun R hR => ?_)
  have hcell : ∀ g, Ideal.Quotient.mk (R ^ n R) (oneLeVal u g) = if g = ℓ R then 1 else 0 := by
    intro g
    rw [mapMulMapProdGt]
    have hfunAux : (fun i => Ideal.Quotient.mk (R ^ n R) (u i)) = fun i => if i ∈ ℓ R then 1 else 0 := by
      funext i
      have h := hu i R hR
      simp only [id] at h
      rw [Ideal.Quotient.eq.mpr h]
      split_ifs <;> simp
    rw [hfunAux, unfoldProdEqOneMem]
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum]
  simp only [map_mul, hcell, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  have hR' : ((S.filter fun P => ℓ P = ℓ R).inf fun P => P ^ n P) ≤ R ^ n R := Finset.inf_le (f := fun P => P ^ n P) (Finset.mem_filter.mpr ⟨hR, rfl⟩)
  exact hR' (hQ (ℓ R))
end Generation
end Arithmetic.AllDegreesForm.GenerationCharNeOneTheory
end
end

section -- P.M66776
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module GenerationCharNeOneTheory
/-- 给出 detGtBlocks 的逐点定义。 -/ private def detGtBlocks {R : Type} {D : ℕ} (s : Fin 3 → Fin D → R) : Fin (3 * D) → R :=
  fun i => s (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
section Combinatorics
variable {R : Type} [CommRing R]
/-- 选取 e 使 (e B : ℕ) = ∑ j ∈ B, 2 ^ (j : ℕ)。 -/ private lemma sumEq_309 (D : ℕ) :
    ∃ e : Finset (Fin D) ≃ Fin (2 ^ D), ∀ B, (e B : ℕ) = ∑ j ∈ B, 2 ^ (j : ℕ) := by
  let ind : Finset (Fin D) ≃ (Fin D → Fin 2) :=
    { toFun := fun B i => if i ∈ B then 1 else 0
      invFun := fun f => Finset.univ.filter fun i => f i = 1
      left_inv := fun B => by ext i; by_cases h : i ∈ B <;> simp [h]
      right_inv := fun f => by
        funext i
        by_cases h : f i = 1
        · simp [h]
        · have h0 : f i = 0 := by omega
          simp [h0] }
  refine ⟨ind.trans finFunctionFinEquiv, fun B => ?_⟩
  rw [Equiv.trans_apply, finFunctionFinEquiv_apply]
  simp only [ind, Equiv.coe_fn_mk]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ B)]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter (· ∉ B)), add_zero]
  · exact Finset.sum_congr rfl fun i hi => by simp [hi]
  · intro i hi
    simp only [Finset.mem_filter] at hi
    simp [hi.2]
/-- 逐点验证 ℤ, (∀ J, ∃ f, c J = C f) 等条件。 -/ private lemma valueEqSum_3 {D : ℕ} (s : Fin 3 → Fin D → R)
    (C : (Fin 3 → Finset (Fin D)) → ℤ) : ∃ c : Finset (Fin (3 * D)) → ℤ, (∀ J, ∃ f, c J = C f) ∧
      valueAux (detGtBlocks s) c = ∑ f, (C f : R) * ∏ b, ∏ j ∈ f b, s b j := by
  let ψ : (Fin 3 → Finset (Fin D)) ≃ Finset (Fin (3 * D)) :=
    { toFun := fun f => Finset.univ.filter fun i =>
        (finProdFinEquiv.symm i).2 ∈ f (finProdFinEquiv.symm i).1
      invFun := fun J b => Finset.univ.filter fun j => finProdFinEquiv (b, j) ∈ J
      left_inv := fun f => by
        funext b; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
      right_inv := fun J => by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Prod.mk.eta, Equiv.apply_symm_apply] }
  refine ⟨fun J => C (ψ.symm J), fun J => ⟨_, rfl⟩, ?_⟩
  unfold valueAux
  rw [← ψ.sum_comp]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Equiv.symm_apply_apply]
  congr 1
  simp only [phaseAux, Finset.empty_subset, ite_true, Finset.sdiff_empty]
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc ∏ x ∈ ψ f, detGtBlocks s x = ∏ x, if x ∈ ψ f then detGtBlocks s x else 1 := by
        rw [Finset.prod_ite_mem, Finset.univ_inter]
    _ = ∏ p : Fin 3 × Fin D, if p.2 ∈ f p.1 then s p.1 p.2 else 1 := (Fintype.prod_equiv finProdFinEquiv _ _ fun p => by
          simp only [ψ, detGtBlocks, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]).symm
    _ = ∏ b, ∏ j, if j ∈ f b then s b j else 1 := Fintype.prod_prod_type _
    _ = ∏ b, ∏ j ∈ f b, s b j := by
        refine Finset.prod_congr rfl fun b _ => ?_
        rw [Finset.prod_ite_mem, Finset.univ_inter]
/-- 用toFun定义 toFunInvFun_15。 -/ private def toFunInvFun_15 (α : Type) : α × α × α ≃ (Fin 3 → α) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun f := (f 0, f 1, f 2)
  left_inv _ := rfl
  right_inv f := by ext i; fin_cases i <;> rfl
/-- 求出 oneLeVal u g 的等价表达式。 -/ private lemma univEq_54 {D : ℕ} (u : Fin D → R) (g : Finset (Fin D)) :
    oneLeVal u g = ∑ L ∈ Finset.univ.filter (g ⊆ ·), (-1 : R) ^ (L \ g).card * ∏ i ∈ L, u i := by
  have h1 : ∏ i ∈ gᶜ, (1 - u i) = ∑ t ∈ gᶜ.powerset, (-1 : R) ^ t.card * ∏ i ∈ t, u i := by
    have := Finset.prod_add (fun i => -u i) (fun _ => (1 : R)) gᶜ
    simp only [Finset.prod_const_one, mul_one] at this
    rw [show (∏ i ∈ gᶜ, (1 - u i)) = ∏ i ∈ gᶜ, (-u i + 1) from
      Finset.prod_congr rfl fun i _ => by ring, this]
    exact Finset.sum_congr rfl fun t _ => by rw [Finset.prod_neg]
  rw [oneLeVal, h1, Finset.mul_sum]
  refine Finset.sum_nbij' (fun t => g ∪ t) (fun L => L \ g) ?_ ?_ ?_ ?_ ?_
  · intro t _
    simp
  · intro L _
    simp [Finset.subset_compl_iff_disjoint_right, Finset.sdiff_disjoint]
  · intro t ht
    have hd : Disjoint g t := (Finset.subset_compl_iff_disjoint_right.mp (Finset.mem_powerset.mp ht)).symm
    exact Finset.union_sdiff_cancel_left hd
  · intro L hL
    exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hL).2
  · intro t ht
    have hd : Disjoint g t := (Finset.subset_compl_iff_disjoint_right.mp (Finset.mem_powerset.mp ht)).symm
    rw [Finset.union_sdiff_cancel_left hd, Finset.prod_union hd]
    ring
/-- 改写后证明基数的归属条件。 -/ private lemma powersetEqSum_2 {D : ℕ} (e : Finset (Fin D) ≃ Fin (2 ^ D))
    (u : Fin D → R) (θ h : R) (N : Finset (Fin D) → Fin (2 ^ D) → Fin (2 ^ D) → ℤ)
    (he : ∀ B, (e B : ℕ) = ∑ j ∈ B, 2 ^ (j : ℕ)) : ∑ f : Fin 3 → Finset (Fin D),
      ((∑ g ∈ (f 0).powerset, (-1) ^ (f 0 \ g).card * N g (e (f 1)) (e (f 2)) : ℤ) : R) *
        ((∏ j ∈ f 0, u j) * (∏ j ∈ f 1, θ ^ 2 ^ (j : ℕ)) * ∏ j ∈ f 2, h ^ 2 ^ (j : ℕ)) = ∑ g, oneLeVal u g * ∑ k : Fin (2 ^ D), ∑ l : Fin (2 ^ D),
        (N g k l : R) * θ ^ (k : ℕ) * h ^ (l : ℕ) := by
  have hpowA : ∀ (x : R) (B : Finset (Fin D)), ∏ j ∈ B, x ^ 2 ^ (j : ℕ) = x ^ (e B : ℕ) := by
    intro x B
    rw [Finset.prod_pow_eq_pow_sum, he]
  have hS : ∀ g, ∑ k : Fin (2 ^ D), ∑ l : Fin (2 ^ D), (N g k l : R) * θ ^ (k : ℕ) * h ^ (l : ℕ) =
      ∑ B, ∑ C, (N g (e B) (e C) : R) * θ ^ (e B : ℕ) * h ^ (e C : ℕ) := by
    intro g
    rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun B _ => (e.sum_comp _).symm
  simp_rw [hS, univEq_54, Finset.sum_mul]
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun L => L.powerset) (fun g L => by simp)]
  rw [← (toFunInvFun_15 (Finset (Fin D))).sum_comp]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp only [hpowA]
  push_cast
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := A.powerset)]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Finset.sum_comm (s := A.powerset)]
  refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun g _ => ?_
  have h0 : toFunInvFun_15 (Finset (Fin D)) (A, B, C) 0 = A := rfl
  have h1 : toFunInvFun_15 (Finset (Fin D)) (A, B, C) 1 = B := rfl
  have h2 : toFunInvFun_15 (Finset (Fin D)) (A, B, C) 2 = C := rfl
  rw [h0, h1, h2]
  ring
/-- 改写后证明和式的等式。 -/ private lemma sumEqN_2 (H K n : ℕ) (hn : n < H ^ K) :
    ∑ l : Fin K, n / H ^ (l : ℕ) % H * H ^ (l : ℕ) = n := by
  have h := finFunctionFinEquiv_apply (finFunctionFinEquiv.symm (⟨n, hn⟩ : Fin (H ^ K)))
  rw [Equiv.apply_symm_apply] at h
  exact h.symm
/-- 改写后证明基数的归属条件。 -/ private lemma powersetEqSum {R : Type} [CommRing R] {D H : ℕ} (e : Finset (Fin D) ≃ Fin (2 ^ D))
    (he : ∀ B, (e B : ℕ) = ∑ j ∈ B, 2 ^ (j : ℕ)) (u : Fin D → R) (θ : R)
    (P' : Finset (Fin D) → ℕ → ℕ) (hlt : ∀ g k, P' g k < H ^ 2 ^ D) : ∑ f : Fin 3 → Finset (Fin D), ((∑ g ∈ (f 0).powerset, (-1) ^ (f 0 \ g).card *
        ((P' g (e (f 1)) / H ^ (e (f 2) : ℕ) % H : ℕ) : ℤ) : ℤ) : R) * ((∏ j ∈ f 0, u j) * (∏ j ∈ f 1, θ ^ 2 ^ (j : ℕ)) * ∏ j ∈ f 2, (H : R) ^ 2 ^ (j : ℕ)) =
      ∑ g, oneLeVal u g * ∑ k : Fin (2 ^ D), (P' g k : R) * θ ^ (k : ℕ) := by
  rw [powersetEqSum_2 e u θ (H : R) (fun g k l => ((P' g k / H ^ (l : ℕ) % H : ℕ) : ℤ)) he]
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h' : ((∑ l : Fin (2 ^ D), P' g k / H ^ (l : ℕ) % H * H ^ (l : ℕ) : ℕ) : R) = (P' g k : R) := by
    rw [sumEqN_2 H (2 ^ D) _ (hlt g k)]
  rw [← h', Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_pow]
  ring
end Combinatorics
/-- 逐步推得条件 NumFieldHouseCond_2。 -/ theorem housePosSumEq : NumFieldHouseCond_2 := by
  intro F _ _ a A ha hA
  obtain ⟨u, θ, hgen⟩ := sumMemRange a ha
  obtain ⟨M, hM0Aux, haM, hMle⟩ := housePos a ha
  obtain ⟨e, he⟩ := sumEq_309 (indicator2 F)
  set H : ℕ := ⌊Real.exp A⌋₊ + 1 with hH
  have zeroRe_2 : Real.exp A < H := by rw [hH]; push_cast; exact Nat.lt_floor_add_one _
  have realAux_55 : (H : ℝ) - 1 ≤ Real.exp A := by
    rw [hH]; push_cast; simpa using Nat.floor_le (Real.exp_pos A).le
  have hd2Impl : (finrank ℚ F) ≤ 2 ^ (indicator2 F) := finrankLeIndicatorEq
  have hd0Aux : (finrank ℚ F) ≠ 0 := (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have infinitePlaceAux_45 : M < H ^ 2 ^ (indicator2 F) := by
    have h1 : (M : ℝ) < (H : ℝ) ^ (finrank ℚ F) := by
      refine hMle.trans_lt ?_
      have h0 : 0 ≤ house (a : F) := house_nonneg _
      exact (pow_le_pow_left₀ h0 hA (finrank ℚ F)).trans_lt
        (pow_lt_pow_left₀ zeroRe_2 (Real.exp_pos A).le hd0Aux)
    have h2 : (H : ℝ) ^ (finrank ℚ F) ≤ (H : ℝ) ^ 2 ^ (indicator2 F) := pow_le_pow_right₀
        (by rw [hH]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌊Real.exp A⌋₊]) hd2Impl
    exact_mod_cast h1.trans_le h2
  let s' : Fin 3 → Fin (indicator2 F) → 𝓞 F := ![u, fun j => θ ^ 2 ^ (j : ℕ), fun j => (H : 𝓞 F) ^ 2 ^ (j : ℕ)]
  have finsuppSingle_53 : ∀ b j, ∃ z : 𝓞 F, a ∣ s' b j - z ∧ house (z : F) ≤ finrankExp F * house (a : F) := fun b j => houseBound_9 a (s' b j) ha
  choose s powersetAux_2 powersetAux using finsuppSingle_53
  have hμ : 0 ≤ finrankExp F := by unfold finrankExp; positivity
  refine ⟨detGtBlocks s, fun i => (powersetAux _ _).trans (mul_le_mul_of_nonneg_left hA hμ), ?_⟩
  intro x
  obtain ⟨P, hP⟩ := hgen x
  let MatrixRootCond : Finset (Fin (indicator2 F)) → ℕ → ℤ := fun g k => if k < (finrank ℚ F) then P g k else 0
  let P' : Finset (Fin (indicator2 F)) → ℕ → ℕ := fun g k => (MatrixRootCond g k % (M : ℤ)).toNat
  have hIndicatorEqEqBy_4 : ∀ g k, P' g k < H ^ 2 ^ (indicator2 F) := by
    intro g k
    have h1 : MatrixRootCond g k % (M : ℤ) < M := Int.emod_lt_of_pos _ (by exact_mod_cast hM0Aux)
    have h2 : 0 ≤ MatrixRootCond g k % (M : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hM0Aux.ne')
    refine lt_trans ?_ infinitePlaceAux_45
    simp only [P']
    omega
  let C : (Fin 3 → Finset (Fin (indicator2 F))) → ℤ := fun f =>
    ∑ g ∈ (f 0).powerset, (-1) ^ (f 0 \ g).card * ((P' g (e (f 1)) / H ^ (e (f 2) : ℕ) % H : ℕ) : ℤ)
  obtain ⟨c, hcCImpl, hvalAux⟩ := valueEqSum_3 s C
  refine ⟨c, ?_, ?_⟩
  · have hq : ∀ y z : 𝓞 F, a ∣ y - z ↔ Ideal.Quotient.mk (Ideal.span {a}) y = Ideal.Quotient.mk (Ideal.span {a}) z := by
      intro y z; rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    have hP' : ∀ g k, Ideal.Quotient.mk (Ideal.span {a}) (P' g k : 𝓞 F) = Ideal.Quotient.mk (Ideal.span {a}) (MatrixRootCond g k : 𝓞 F) := by
      intro g k
      rw [← hq]
      have h2 : 0 ≤ MatrixRootCond g k % (M : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hM0Aux.ne')
      have h3 : ((P' g k : ℕ) : ℤ) = MatrixRootCond g k % (M : ℤ) := Int.toNat_of_nonneg h2
      have h5 : ((P' g k : ℕ) : 𝓞 F) = ((MatrixRootCond g k % (M : ℤ) : ℤ) : 𝓞 F) := by
        rw [← h3]; push_cast; rfl
      have h4 : (P' g k : 𝓞 F) - (MatrixRootCond g k : 𝓞 F) = (M : 𝓞 F) * ((-(MatrixRootCond g k / (M : ℤ)) : ℤ) : 𝓞 F) := by
        rw [h5, Int.emod_def]; push_cast; ring
      rw [h4]; exact Dvd.dvd.mul_right haM _
    have hs' : ∀ b j, Ideal.Quotient.mk (Ideal.span {a}) (s b j) = Ideal.Quotient.mk (Ideal.span {a}) (s' b j) :=
      fun b j => ((hq _ _).mp (powersetAux_2 b j)).symm
    have h2 : ∀ f : Fin 3 → Finset (Fin (indicator2 F)), ∏ b, ∏ j ∈ f b, s' b j = (∏ j ∈ f 0, u j) * (∏ j ∈ f 1, θ ^ 2 ^ (j : ℕ)) *
          ∏ j ∈ f 2, (H : 𝓞 F) ^ 2 ^ (j : ℕ) := by
      intro f; rw [Fin.prod_univ_three]; rfl
    have h4 : ∀ g, ∑ k : Fin (2 ^ (indicator2 F)), (MatrixRootCond g k : 𝓞 F) * θ ^ (k : ℕ) = ∑ k ∈ Finset.range (finrank ℚ F), (P g k : 𝓞 F) * θ ^ k := by
      intro g
      rw [Fin.sum_univ_eq_sum_range (fun k => (MatrixRootCond g k : 𝓞 F) * θ ^ k) (2 ^ (indicator2 F))]
      rw [← Finset.sum_subset (Finset.range_subset_range.mpr hd2Impl)]
      · refine Finset.sum_congr rfl fun k hk => ?_
        simp [MatrixRootCond, Finset.mem_range.mp hk]
      · intro k _ hk
        have : ¬ k < (finrank ℚ F) := fun h => hk (Finset.mem_range.mpr h)
        simp [MatrixRootCond, this]
    have hsum := powersetEqSum e he u θ P' hIndicatorEqEqBy_4
    have h6Aux : Ideal.Quotient.mk (Ideal.span {a})
        (∑ f : Fin 3 → Finset (Fin (indicator2 F)), (C f : 𝓞 F) * ∏ b, ∏ j ∈ f b, s b j) = Ideal.Quotient.mk (Ideal.span {a})
          (∑ g, oneLeVal u g * ∑ k ∈ Finset.range (finrank ℚ F), (P g k : 𝓞 F) * θ ^ k) := by
      have h7 : Ideal.Quotient.mk (Ideal.span {a})
          (∑ f : Fin 3 → Finset (Fin (indicator2 F)), (C f : 𝓞 F) * ∏ b, ∏ j ∈ f b, s b j) = Ideal.Quotient.mk (Ideal.span {a})
            (∑ f : Fin 3 → Finset (Fin (indicator2 F)), (C f : 𝓞 F) * ∏ b, ∏ j ∈ f b, s' b j) := by
        simp only [map_sum, map_mul, map_prod, hs']
      rw [h7]
      simp only [h2]
      rw [hsum]
      simp only [← h4]
      simp only [map_sum, map_mul, map_pow, hP']
    rw [hq, hvalAux, h6Aux]
    exact (Ideal.Quotient.eq.mpr hP)
  · intro J
    obtain ⟨f, hf⟩ := hcCImpl J
    rw [hf]
    have hH0 : 0 < H := by rw [hH]; omega
    have htermA : ∀ g ∈ (f 0).powerset,
        |(((-1) ^ (f 0 \ g).card * ((P' g (e (f 1)) / H ^ (e (f 2) : ℕ) % H : ℕ) : ℤ) : ℤ) : ℝ)|
          ≤ Real.exp A := by
      intro g _
      have hlt : P' g (e (f 1)) / H ^ (e (f 2) : ℕ) % H + 1 ≤ H := Nat.mod_lt _ hH0
      have h' : ((P' g (e (f 1)) / H ^ (e (f 2) : ℕ) % H : ℕ) : ℝ) + 1 ≤ H := by
        exact_mod_cast hlt
      rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Int.cast_natCast, Nat.abs_cast]
      linarith
    have hsum : |((C f : ℤ) : ℝ)| ≤ 2 ^ (indicator2 F) * Real.exp A := by
      simp only [C]; push_cast
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ (fun g hg => by
        have := htermA g hg; push_cast at this; exact this)).trans ?_
      rw [Finset.card_powerset, nsmul_eq_mul]; push_cast
      have hc : (f 0).card ≤ (indicator2 F) := (Finset.card_le_univ _).trans (by simp)
      have : (2 : ℝ) ^ (f 0).card ≤ 2 ^ (indicator2 F) := pow_le_pow_right₀ (by norm_num) hc
      exact mul_le_mul_of_nonneg_right this (Real.exp_pos A).le
    have h2 : (0 : ℝ) ≤ 2 ^ (indicator2 F) := by positivity
    calc |((C f : ℤ) : ℝ)| ≤ 2 ^ (indicator2 F) * Real.exp A := hsum
      _ ≤ 2 ^ (indicator2 F) * (Real.exp A + 2) := by nlinarith
/-- 由 housePosSumEq 推出 NumFieldHouseCond_2。 -/ theorem arithmeticAllDegreesForm_24 : NumFieldHouseCond_2 := housePosSumEq
end Arithmetic.AllDegreesForm
end
end

section -- P.M71110
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module NumberField.InfinitePlace NumberField.mixedEmbedding Finset
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明 house x ≤ B。 -/ private lemma houseLeB (x : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  change ‖canonicalEmbedding F x‖ ≤ B
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _
/-- 求出 ((Algebra.trace ℚ F x : ℚ) : ℝ) 的等价表达式。 -/ private lemma traceEqInfinitePlace (x : F) :
    ((Algebra.trace ℚ F x : ℚ) : ℝ) = ∑ w : InfinitePlace F, (mult w : ℝ) * (w.embedding x).re := by
  classical
  have h := congr_arg Complex.re (trace_eq_sum_embeddings (E := ℂ) (K := ℚ) (L := F) (x := x))
  rw [eq_ratCast, Complex.ratCast_re] at h
  rw [h, Complex.re_sum, ← Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun f => (f x).re)
      (fun φ => (φ x).re) fun _ => by simp [RingHom.equivRatAlgHom_apply]]
  rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk (fun φ => (φ x).re)]
  refine Finset.sum_congr rfl fun w _ => ?_
  have key : ∀ φ ∈ ({φ | InfinitePlace.mk φ = w} : Finset (F →+* ℂ)), (φ x).re = (w.embedding x).re := by
    intro φ hφ
    rw [← (Finset.mem_filter.mp hφ).2]
    rcases embedding_mk_eq φ with h | h <;> rw [h]
    simp [NumberField.ComplexEmbedding.conjugate_coe_eq]
  rw [Finset.sum_congr rfl key, Finset.sum_const, card_filter_mk_eq, nsmul_eq_mul]
omit [NumberField F] in
/-- 改写后证明 (w.embedding x).im = 0。 -/ private lemma embeddingEqZero_2 {w : InfinitePlace F} (hw : IsReal w) (x : F) :
    (w.embedding x).im = 0 := by
  rw [← embedding_of_isReal_apply hw x, Complex.ofReal_im]
/-- 构造满足维数条件的 a。 -/ private lemma genEqEval (τ : InfinitePlace F → ℂ) (hτ : ∀ w, IsReal w → (τ w).im = 0) :
    ∃ a : 𝓞 F, ∀ w : InfinitePlace F, ‖w.embedding (a : F) - τ w‖ ≤ finrankExp F := by
  obtain ⟨u, hu, aevalAux_80⟩ := hnormUnits F 1 (fun _ => 1) one_ne_zero (fun _ => one_pos)
    (by simp) (((fun w => (τ w.1).re), fun w => τ w.1) : mixedSpace F)
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hu
  refine ⟨a, fun w => ?_⟩
  have h := aevalAux_80 w
  rw [mul_one] at h
  by_cases hw : IsReal w
  · rw [normAtPlace_apply_of_isReal hw] at h
    have e1 : τ w = ((τ w).re : ℂ) := Complex.ext (by simp) (by simp [hτ w hw])
    rw [e1, ← embedding_of_isReal_apply hw, ← Complex.ofReal_sub, Complex.norm_real, norm_sub_rev]
    simpa [mixedEmbedding_apply_isReal] using h
  · have hc := not_isReal_iff_isComplex.mp hw
    rw [normAtPlace_apply_of_isComplex hc] at h
    rw [norm_sub_rev]
    simpa [mixedEmbedding_apply_isComplex] using h
/-- 根据条件分段定义 equivFinInfinitePlace_2。 -/ private def equivFinInfinitePlace_2 (w : InfinitePlace F) (j : ℕ) : ℤ :=
  if ((Fintype.equivFin (InfinitePlace F)) w : ℕ).testBit j then -1 else 1
/-- 分情况证明积的等式。 -/ private lemma mulEqOne_84 (w : InfinitePlace F) (j : ℕ) :
    equivFinInfinitePlace_2 w j * equivFinInfinitePlace_2 w j = 1 := by
  unfold equivFinInfinitePlace_2; split_ifs <;> norm_num
/-- 分情况证明范数的等式。 -/ private lemma normEqOne_18 (w : InfinitePlace F) (j : ℕ) : ‖((equivFinInfinitePlace_2 w j : ℤ) : ℂ)‖ = 1 := by
  unfold equivFinInfinitePlace_2; split_ifs <;> simp
/-- 给出 Fintype.card (InfinitePlace F) 的上界。 -/ private lemma cardLtIndicatorEq : Fintype.card (InfinitePlace F) < 2 ^ indicator2 F := by
  have h1 : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
    rw [← sum_mult_eq]
    calc Fintype.card (InfinitePlace F) = ∑ _w : InfinitePlace F, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun w _ => mult_pos
  have h2 : finrank ℚ F ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.le_pow_clog (by norm_num) _
  calc _ ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := h1.trans h2
    _ < 2 ^ indicator2 F := Nat.pow_lt_pow_right (by norm_num) (by unfold indicator2; omega)
/-- 用反证法证明与i有关的存在性结论。 -/ private lemma existsIndicatorEq {w v : InfinitePlace F} (h : w ≠ v) :
    ∃ i : Fin (indicator2 F), equivFinInfinitePlace_2 w i ≠ equivFinInfinitePlace_2 v i := by
  by_contra hNeA
  simp only [not_exists, not_not] at hNeA
  apply h
  apply (Fintype.equivFin (InfinitePlace F)).injective
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < indicator2 F
  · have := hNeA ⟨i, hi⟩
    simp only [equivFinInfinitePlace_2] at this
    rcases Bool.eq_false_or_eq_true (((Fintype.equivFin (InfinitePlace F)) w : ℕ).testBit i)
      with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (((Fintype.equivFin (InfinitePlace F)) v : ℕ).testBit i)
      with h2 | h2 <;> simp_all
  · have h2 : 2 ^ indicator2 F ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le
        (((Fintype.equivFin _) w).2.trans cardLtIndicatorEq) h2), Nat.testBit_eq_false_of_lt (lt_of_lt_of_le
        (((Fintype.equivFin _) v).2.trans cardLtIndicatorEq) h2)]
/-- 用线性估计证明 (1 + t) ^ n ≤ 1 + 2 * n * t。 -/ private lemma sizeBound_8 {t : ℝ} (n : ℕ) (ht : 0 ≤ t) (hnt : n * t ≤ 1) :
    (1 + t) ^ n ≤ 1 + 2 * n * t := by
  have h1 : (1 + t) ^ n ≤ Real.exp (n * t) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp t]) n
  have h0 : (0 : ℝ) ≤ n * t := by positivity
  have h2 := Real.abs_exp_sub_one_le (x := n * t) (by rw [abs_of_nonneg h0]; exact hnt)
  rw [abs_of_nonneg h0] at h2
  linarith [le_abs_self (Real.exp (n * t) - 1)]
/-- 给出 ‖∏ j, z j - ∏ j, c j‖ 的上界。 -/ private lemma prodLeCard6 {n : ℕ} (z c : Fin n → ℂ) {a : ℝ} (ha : 0 ≤ a)
    (hc : ∀ j, ‖c j‖ ≤ 1) (hz : ∀ j, ‖z j - c j‖ ≤ a) : ‖∏ j, z j - ∏ j, c j‖ ≤ (1 + a) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have h1 := ih (fun j => z j.succ) (fun j => c j.succ) (fun j => hc _) (fun j => hz _)
    have hc1 : ‖∏ j : Fin n, c j.succ‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hc _)
    have h2 : ‖∏ j : Fin n, z j.succ‖ ≤ (1 + a) ^ n := by
      have := norm_sub_norm_le (∏ j : Fin n, z j.succ) (∏ j : Fin n, c j.succ)
      linarith
    have e : z 0 * ∏ j : Fin n, z j.succ - c 0 * ∏ j : Fin n, c j.succ = (z 0 - c 0) * ∏ j : Fin n, z j.succ +
          c 0 * (∏ j : Fin n, z j.succ - ∏ j : Fin n, c j.succ) := by ring
    rw [e]
    calc _ ≤ ‖z 0 - c 0‖ * ‖∏ j : Fin n, z j.succ‖ + ‖c 0‖ * ‖∏ j : Fin n, z j.succ - ∏ j : Fin n, c j.succ‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ a * (1 + a) ^ n + 1 * ((1 + a) ^ n - 1) := (add_le_add) (mul_le_mul (hz 0) h2 (norm_nonneg _) ha)
            (mul_le_mul (hc 0) h1 (norm_nonneg _) zero_le_one)
      _ = (1 + a) ^ (n + 1) - 1 := by ring
/-- 改写后证明左端表达式等于 ∏ j, ((a j : R) * s j + b j)。 -/ private lemma valueEqProd_2 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (a b : Fin r → ℤ) :
    valueAux s (fun J => (∏ j ∈ J, a j) * ∏ j ∈ Jᶜ, b j) = ∏ j, ((a j : R) * s j + b j) := by
  unfold valueAux phaseAux
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [Finset.empty_subset, ↓reduceIte, Finset.sdiff_empty, Finset.compl_eq_univ_sdiff]
  push_cast
  rw [Finset.prod_mul_distrib]
  ring
open Classical in
/-- 根据条件分段定义 arithmeticAllDegreesForm_44。 -/ private def arithmeticAllDegreesForm_44 (k : Σ w : InfinitePlace F, Fin (mult w)) (v : InfinitePlace F) : ℂ :=
  if v = k.1 then (if (k.2 : ℕ) = 0 then 1 else Complex.I) else 0
/-- 分情况证明代数迹的比较关系。 -/ private lemma infinitePlaceLeTrace (b : (Σ w : InfinitePlace F, Fin (mult w)) → F) {G : ℝ} (hG : 0 < G)
    (hErrBd : ∀ v : InfinitePlace F, ∑ k, ‖v.embedding (b k) - G * arithmeticAllDegreesForm_44 k v‖ ≤ 3 / 4 * G) (x : F) :
    G / 4 * ∑ w : InfinitePlace F, (mult w : ℝ) * w x ≤ ∑ k, |((Algebra.trace ℚ F (x * b k) : ℚ) : ℝ)| := by
  set S := ∑ w : InfinitePlace F, (mult w : ℝ) * w x with hSdef
  set M : (Σ w : InfinitePlace F, Fin (mult w)) → ℝ := fun k => (mult k.1 : ℝ) * (k.1.embedding x * arithmeticAllDegreesForm_44 k k.1).re with hMdefA
  set R : (Σ w : InfinitePlace F, Fin (mult w)) → ℝ := fun k => ∑ v, (mult v : ℝ) *
    (v.embedding x * (v.embedding (b k) - G * arithmeticAllDegreesForm_44 k v)).re with hSmEqMaxSm
  have htrAux : ∀ k, ((Algebra.trace ℚ F (x * b k) : ℚ) : ℝ) = G * M k + R k := by
    intro k
    rw [traceEqInfinitePlace]
    have hGLeMul : G * M k = ∑ v, (mult v : ℝ) * (v.embedding x * (G * arithmeticAllDegreesForm_44 k v)).re := by
      rw [Finset.sum_eq_single k.1]
      · simp only [hMdefA]
        rw [mul_left_comm _ (G : ℂ), Complex.re_ofReal_mul]; ring
      · intro v _ hvAux; simp [arithmeticAllDegreesForm_44, hvAux]
      · simp
    rw [hGLeMul, hSmEqMaxSm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_mul, show v.embedding x * v.embedding (b k) = v.embedding x * (G * arithmeticAllDegreesForm_44 k v) +
      v.embedding x * (v.embedding (b k) - G * arithmeticAllDegreesForm_44 k v) by ring, Complex.add_re]
    ring
  have hmainA : S ≤ ∑ k, |M k| := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_le_sum fun w _ => ?_
    have hM : ∀ t : Fin (mult w), |M ⟨w, t⟩| = (fun n : ℕ => |(mult w : ℝ) * (w.embedding x * (if n = 0 then 1 else Complex.I)).re|) t := fun t => by
      simp only [hMdefA, arithmeticAllDegreesForm_44, ite_true]
    rw [Finset.sum_congr rfl fun t _ => hM t, Fin.sum_univ_eq_sum_range (fun n : ℕ =>
        |(mult w : ℝ) * (w.embedding x * (if n = 0 then 1 else Complex.I)).re|) (mult w),
      ← norm_embedding_eq]
    by_cases hw : IsReal w
    · have hm : mult w = 1 := mult_isReal ⟨w, hw⟩
      rw [hm]
      simp only [Finset.range_one, Finset.sum_singleton, ↓reduceIte, mul_one, Nat.cast_one, one_mul]
      exact le_of_eq (Complex.abs_re_eq_norm.2 (embeddingEqZero_2 hw x)).symm
    · have hm : mult w = 2 := mult_isComplex ⟨w, not_isReal_iff_isComplex.mp hw⟩
      rw [hm]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, ↓reduceIte, mul_one,
        one_ne_zero, zero_add, Complex.mul_I_re, Nat.cast_ofNat, abs_mul, abs_neg]
      have := Complex.norm_le_abs_re_add_abs_im (w.embedding x)
      norm_num
      linarith
  have hR : ∀ k, |R k| ≤ ∑ v, (mult v : ℝ) * (v x * ‖v.embedding (b k) - G * arithmeticAllDegreesForm_44 k v‖) := by
    intro k
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [abs_mul, Nat.abs_cast, ← norm_embedding_eq v x, ← norm_mul]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (Nat.cast_nonneg _)
  have hErrLePow : ∑ k, |R k| ≤ 3 / 4 * G * S := by
    refine (Finset.sum_le_sum fun k _ => hR k).trans ?_
    rw [Finset.sum_comm, hSdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    simp_rw [← mul_assoc, ← Finset.mul_sum]
    have h0 : (0 : ℝ) ≤ (mult v : ℝ) * v x := by positivity
    calc (mult v : ℝ) * v x * ∑ k, ‖v.embedding (b k) - G * arithmeticAllDegreesForm_44 k v‖
        ≤ (mult v : ℝ) * v x * (3 / 4 * G) := mul_le_mul_of_nonneg_left (hErrBd v) h0
      _ = 3 / 4 * G * (mult v : ℝ) * v x := by ring
  have hk : ∀ k, G * |M k| - |R k| ≤ |((Algebra.trace ℚ F (x * b k) : ℚ) : ℝ)| := by
    intro k
    rw [htrAux, ← abs_of_pos hG, ← abs_mul, abs_of_pos hG]
    have := abs_sub (G * M k + R k) (R k)
    rw [add_sub_cancel_right] at this
    linarith
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc G / 4 * S = G * S - 3 / 4 * G * S := by ring
    _ ≤ G * ∑ k, |M k| - ∑ k, |R k| := by
        have := mul_le_mul_of_nonneg_left hmainA hG.le
        linarith
    _ = ∑ k, (G * |M k| - |R k|) := by rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun k _ => hk k
/-- 给出 house x 的上界。 -/ private lemma houseLeInfinitePlace (x : F) : house x ≤ ∑ w : InfinitePlace F, (mult w : ℝ) * w x :=
  houseLeB x (Finset.sum_nonneg fun w _ => by positivity) fun w =>
    calc w x ≤ (mult w : ℝ) * w x := le_mul_of_one_le_left (apply_nonneg w x) one_le_mult
      _ ≤ _ := Finset.single_le_sum (f := fun w => (mult w : ℝ) * w x)
          (fun w _ => by positivity) (Finset.mem_univ w)
/-- 用反证法证明 HouseFinrankCond_2 (fun i => b (κ i)) G。 -/ private lemma finrankToFunGt (b : (Σ w : InfinitePlace F, Fin (mult w)) → 𝓞 F) {G : ℝ}
    (hG : 0 < G) (logMax_18 : ∀ k, house ((b k : 𝓞 F) : F) ≤ 2 * G)
    (hErrBd : ∀ v : InfinitePlace F, ∑ k, ‖v.embedding (b k : F) - G * arithmeticAllDegreesForm_44 k v‖ ≤ 3 / 4 * G)
    (κ : Fin (finrank ℚ F) ≃ (Σ w : InfinitePlace F, Fin (mult w))) : HouseFinrankCond_2 (fun i => b (κ i)) G := by
  refine ⟨fun i => logMax_18 _, ?_⟩
  have hlowAux := infinitePlaceLeTrace (fun k => (b k : F)) hG hErrBd
  let Φ : F →ₗ[ℚ] (Fin (finrank ℚ F) → ℚ) :=
    { toFun := fun x i => Algebra.trace ℚ F (x * b (κ i))
      map_add' := fun x y => by ext i; simp [add_mul]
      map_smul' := fun c x => by ext i; simp }
  have hsum : ∀ x : F, ∑ k, |((Algebra.trace ℚ F (x * b k) : ℚ) : ℝ)| = ∑ i, |((Φ x i : ℚ) : ℝ)| := fun x =>
    (Fintype.sum_equiv κ _ _ fun i => rfl).symm
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h0 := hlowAux x
    rw [hsum, hx] at h0
    simp only [Pi.zero_apply, Rat.cast_zero, abs_zero, Finset.sum_const_zero] at h0
    have hS : ∑ w : InfinitePlace F, (mult w : ℝ) * w x ≤ 0 := by
      by_contra hneg
      have : 0 < G / 4 * ∑ w : InfinitePlace F, (mult w : ℝ) * w x := by
        have := not_le.1 hneg; positivity
      linarith
    obtain ⟨φ⟩ := (inferInstance : Nonempty (F →+* ℂ))
    have hw : InfinitePlace.mk φ x ≤ 0 := (le_mul_of_one_le_left (apply_nonneg _ x) one_le_mult).trans
        ((Finset.single_le_sum (f := fun w => (mult w : ℝ) * w x) (fun w _ => by positivity)
          (Finset.mem_univ (InfinitePlace.mk φ))).trans hS)
    rw [InfinitePlace.apply] at hw
    exact (map_eq_zero φ).1 (norm_le_zero_iff.1 hw)
  have hdim : finrank ℚ F = finrank ℚ (Fin (finrank ℚ F) → ℚ) := by simp
  let e := LinearMap.linearEquivOfInjective Φ hinj hdim
  have he : ∀ y, Φ (e.symm y) = y := fun y => e.apply_symm_apply y
  refine ⟨fun i => e.symm (Pi.single i 1), fun i j => ?_, fun i => ?_⟩
  · have := congr_fun (he (Pi.single i 1)) j
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at this
    rw [this, Pi.single_apply]
    simp [eq_comm]
  · have h := hlowAux (e.symm (Pi.single i 1))
    rw [hsum, he] at h
    have h1 : ∑ j, |(((Pi.single i (1 : ℚ) : Fin (finrank ℚ F) → ℚ) j : ℚ) : ℝ)| = 1 := by
      simp only [Pi.single_apply, apply_ite (fun q : ℚ => |(q : ℝ)|), Rat.cast_one, abs_one,
        Rat.cast_zero, abs_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [h1] at h
    calc house (e.symm (Pi.single i 1)) * G ≤ (∑ w : InfinitePlace F, (mult w : ℝ) * w (e.symm (Pi.single i 1))) * G :=
          mul_le_mul_of_nonneg_right (houseLeInfinitePlace _) hG.le
      _ ≤ 4 := by nlinarith
/-- 分情况证明积的等式。 -/ private lemma mulEq_525 {w v : InfinitePlace F} {j : ℕ}
    (h : equivFinInfinitePlace_2 w j ≠ equivFinInfinitePlace_2 v j) : equivFinInfinitePlace_2 w j * equivFinInfinitePlace_2 v j = -1 := by
  unfold equivFinInfinitePlace_2 at *; split_ifs at * <;> simp_all
/-- 以 1 为上界。 -/ private lemma normLeOneAux_17 (w v : InfinitePlace F) (j : ℕ) :
    ‖(((equivFinInfinitePlace_2 w j * equivFinInfinitePlace_2 v j : ℤ) : ℂ) + 1) / 2‖ ≤ 1 := by
  unfold equivFinInfinitePlace_2; split_ifs <;> norm_num
/-- 根据条件分段定义 indicatorEq_17。 -/ private def indicatorEq_17 (k : Σ w : InfinitePlace F, Fin (mult w)) : Fin (indicator2 F + 1) → ℤ :=
  Fin.lastCases (if (k.2 : ℕ) = 0 then 0 else 1) (fun j => equivFinInfinitePlace_2 k.1 j)
/-- 根据条件分段定义 indicatorEq_15。 -/ private def indicatorEq_15 (g : ℕ) (k : Σ w : InfinitePlace F, Fin (mult w)) :
    Fin (indicator2 F + 1) → ℤ := Fin.lastCases (if (k.2 : ℕ) = 0 then (g : ℤ) else 0) (fun _ => (g : ℤ))
/-- 给出 indicatorEq_24 的逐点定义。 -/ private def indicatorEq_24 (g : ℕ) (k : Σ w : InfinitePlace F, Fin (mult w)) :
    Finset (Fin (indicator2 F + 1)) → ℤ := fun J => (∏ j ∈ J, indicatorEq_17 k j) * ∏ j ∈ Jᶜ, indicatorEq_15 g k j
open Classical in
/-- 根据条件分段定义 lastCasesMotive_2。 -/ private def lastCasesMotive_2 (g : ℕ) (j : Fin (indicator2 F + 1)) (v : InfinitePlace F) : ℂ :=
  Fin.lastCases (motive := fun _ => ℂ) (if IsReal v then (g : ℂ) else g * Complex.I)
    (fun i => (equivFinInfinitePlace_2 v i : ℂ) * g) j
/-- 用归纳法证明 ‖lastCasesMotive_2 g j v‖ = g。 -/ private lemma normEqG (g : ℕ) (j : Fin (indicator2 F + 1)) (v : InfinitePlace F) :
    ‖lastCasesMotive_2 g j v‖ = g := by
  induction j using Fin.lastCases with
  | last => simp only [lastCasesMotive_2, Fin.lastCases_last]; split_ifs <;> simp
  | cast i =>
    have : |((equivFinInfinitePlace_2 v i : ℤ) : ℝ)| = 1 := by unfold equivFinInfinitePlace_2; split_ifs <;> simp
    simp [lastCasesMotive_2, this]
/-- 改写后证明左端表达式等于 ∏ j, ((a j : ℂ) * φ (s j) + b j)。 -/ private lemma valueEqProd {r : ℕ} (s : Fin r → 𝓞 F) (a b : Fin r → ℤ) (φ : F →+* ℂ) :
    φ ((valueAux s (fun J => (∏ j ∈ J, a j) * ∏ j ∈ Jᶜ, b j) : 𝓞 F) : F) = ∏ j, ((a j : ℂ) * φ (s j) + b j) := by
  rw [valueEqProd_2]; simp [map_prod]
/-- 用归纳法证明维数的比较关系。 -/ private lemma valuationEq_55 {g : ℕ} (hg : 0 < g) (s : Fin (indicator2 F + 1) → 𝓞 F)
    (hs : ∀ j v, ‖v.embedding (s j : F) - lastCasesMotive_2 g j v‖ ≤ finrankExp F)
    (k : Σ w : InfinitePlace F, Fin (mult w)) (v : InfinitePlace F) : ‖v.embedding ((valueAux s (indicatorEq_24 g k) : 𝓞 F) : F) -
        (((2 * g) ^ indicator2 F * g : ℝ) : ℂ) * arithmeticAllDegreesForm_44 k v‖ ≤
      ((2 * g) ^ indicator2 F * g : ℝ) * ((1 + finrankExp F / g) ^ (indicator2 F + 1) - 1) := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hgcImpl : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have hμ : 0 ≤ finrankExp F := (norm_nonneg _).trans (hs 0 v)
  let sc : Fin (indicator2 F + 1) → ℂ := Fin.lastCases (motive := fun _ => ℂ) (g : ℂ)
    (fun _ => 2 * (g : ℂ))
  have hscAux : ∀ j, sc j ≠ 0 := by
    intro j; induction j using Fin.lastCases with
    | last => simpa [sc] using hgcImpl
    | cast i => simpa [sc] using hgcImpl
  let Z : Fin (indicator2 F + 1) → ℂ := fun j =>
    ((indicatorEq_17 k j : ℂ) * v.embedding (s j) + indicatorEq_15 g k j) / sc j
  let C : Fin (indicator2 F + 1) → ℂ := Fin.lastCases (motive := fun _ => ℂ)
    (if (k.2 : ℕ) = 0 then 1 else lastCasesMotive_2 g (Fin.last _) v / g)
    (fun i => (((equivFinInfinitePlace_2 k.1 i * equivFinInfinitePlace_2 v i : ℤ) : ℂ) + 1) / 2)
  have hembAux : v.embedding ((valueAux s (indicatorEq_24 g k) : 𝓞 F) : F) = (((2 * g) ^ indicator2 F * g : ℝ) : ℂ) * ∏ j, Z j := by
    unfold indicatorEq_24
    rw [valueEqProd]
    have h1 : ∀ j, (indicatorEq_17 k j : ℂ) * v.embedding (s j) + indicatorEq_15 g k j = sc j * Z j := fun j => (mul_div_cancel₀ _ (hscAux j)).symm
    rw [Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_mul_distrib, Fin.prod_univ_castSucc]
    simp [sc]
  have hT : arithmeticAllDegreesForm_44 k v = ∏ j, C j := by
    by_cases hvAux : v = k.1
    · rw [arithmeticAllDegreesForm_44, Fin.prod_univ_castSucc]
      simp only [hvAux, ↓reduceIte]
      have h1 : ∀ i : Fin (indicator2 F), C i.castSucc = 1 := by
        intro i
        simp only [C, Fin.lastCases_castSucc, hvAux, mulEqOne_84]
        norm_num
      simp only [h1, Finset.prod_const_one, one_mul, C, Fin.lastCases_last]
      split_ifs with ht
      · rfl
      · have hnr : ¬ IsReal v := by
          intro hr
          have hm : mult k.1 = 1 := mult_isReal ⟨k.1, hvAux ▸ hr⟩
          have := k.2.2
          omega
        simp only [lastCasesMotive_2, Fin.lastCases_last, hnr, ↓reduceIte]
        field_simp
    · obtain ⟨i, hi⟩ := existsIndicatorEq (Ne.symm hvAux)
      rw [arithmeticAllDegreesForm_44]
      simp only [hvAux, ↓reduceIte]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i.castSucc)
      have h' : ((equivFinInfinitePlace_2 k.1 i : ℂ) * equivFinInfinitePlace_2 v i) = -1 := by
        exact_mod_cast mulEq_525 hi
      simp only [C, Fin.lastCases_castSucc, Int.cast_mul, h']
      ring
  have hC : ∀ j, ‖C j‖ ≤ 1 := by
    intro j; induction j using Fin.lastCases with
    | last =>
      simp only [C, Fin.lastCases_last]
      split_ifs with ht
      · simp
      · rw [norm_div, normEqG, Complex.norm_natCast, div_self hg'.ne']
    | cast i =>
      simp only [C, Fin.lastCases_castSucc]
      exact normLeOneAux_17 _ _ _
  have hZImpl : ∀ j, ‖Z j - C j‖ ≤ finrankExp F / g := by
    intro j; induction j using Fin.lastCases with
    | last =>
      have h := hs (Fin.last _) v
      simp only [Z, C, sc, indicatorEq_17, indicatorEq_15, Fin.lastCases_last]
      split_ifs with ht
      · simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_natCast, div_self hgcImpl, sub_self, norm_zero]
        positivity
      · simp only [Int.cast_one, one_mul, Int.cast_zero, add_zero]
        rw [← sub_div, norm_div, Complex.norm_natCast]
        exact div_le_div_of_nonneg_right h hg'.le
    | cast i =>
      have h := hs i.castSucc v
      simp only [lastCasesMotive_2, Fin.lastCases_castSucc] at h
      simp only [Z, C, sc, indicatorEq_17, indicatorEq_15, Fin.lastCases_castSucc]
      have e : ((equivFinInfinitePlace_2 k.1 i : ℂ) * v.embedding (s i.castSucc) + ((g : ℤ) : ℂ)) / (2 * g) -
          (((equivFinInfinitePlace_2 k.1 i * equivFinInfinitePlace_2 v i : ℤ) : ℂ) + 1) / 2 = (equivFinInfinitePlace_2 k.1 i : ℂ) *
            (v.embedding (s i.castSucc) - (equivFinInfinitePlace_2 v i : ℂ) * g) / (2 * g) := by
        field_simp; push_cast; ring
      rw [e, norm_div, norm_mul, normEqOne_18, one_mul, norm_mul, Complex.norm_natCast, Complex.norm_ofNat]
      calc _ ≤ finrankExp F / (2 * g) := div_le_div_of_nonneg_right h (by positivity)
        _ ≤ finrankExp F / g := div_le_div_of_nonneg_left hμ hg' (by linarith)
  rw [hembAux, hT, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (prodLeCard6 Z C (by positivity) hC hZImpl)
    (by positivity)
/-- 用归纳法证明 |(indicatorEq_17 k j : ℝ)| ≤ 1。 -/ private lemma indicatorEqLastCases (k : Σ w : InfinitePlace F, Fin (mult w)) (j : Fin (indicator2 F + 1)) :
    |(indicatorEq_17 k j : ℝ)| ≤ 1 := by
  induction j using Fin.lastCases with
  | last => simp only [indicatorEq_17, Fin.lastCases_last]; split_ifs <;> simp
  | cast i => simp only [indicatorEq_17, Fin.lastCases_castSucc]; unfold equivFinInfinitePlace_2; split_ifs <;> simp
/-- 用归纳法证明 |(indicatorEq_15 g k j : ℝ)| ≤ g。 -/ private lemma indicatorEqLeG (g : ℕ) (k : Σ w : InfinitePlace F, Fin (mult w))
    (j : Fin (indicator2 F + 1)) : |(indicatorEq_15 g k j : ℝ)| ≤ g := by
  induction j using Fin.lastCases with
  | last => simp only [indicatorEq_15, Fin.lastCases_last]; split_ifs <;> simp
  | cast i => simp [indicatorEq_15]
/-- 用归纳法证明条件 NumFieldIndicatorEq_2。 -/ theorem finrankFinrankPos_11 : NumFieldIndicatorEq_2 := by
  intro F _ _ g hg
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hD : (2 : ℝ) ≤ indicator2 F := by
    have : 2 ≤ indicator2 F := by unfold indicator2; omega
    exact_mod_cast this
  have hμ : 0 < finrankExp F := by unfold finrankExp; positivity
  have hg0 : (0 : ℝ) < g := lt_of_lt_of_le (by positivity) hg
  have hCoeffLeN : 0 < g := by exact_mod_cast hg0
  have hDd : 2 ≤ (indicator2 F : ℝ) * finrank ℚ F := by nlinarith
  have hμg : 16 * finrankExp F ≤ g := by nlinarith [mul_le_mul_of_nonneg_right hDd hμ.le]
  set t := finrankExp F / g with ht
  have ht0Aux : 0 ≤ t := by positivity
  have eqnCutSubIff : 8 * indicator2 F * finrank ℚ F * t ≤ 1 := by
    have : 8 * (indicator2 F : ℝ) * finrank ℚ F * t = 8 * indicator2 F * finrank ℚ F * finrankExp F / g := by
      rw [ht]; ring
    rw [this, div_le_one hg0]
    exact hg
  have hpowA : (1 + t) ^ (indicator2 F + 1) - 1 ≤ 3 / (8 * finrank ℚ F) := by
    have hdt : 0 ≤ (finrank ℚ F : ℝ) * t := by positivity
    have h1 := sizeBound_8 (indicator2 F + 1) ht0Aux (by
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 hD) hdt, mul_nonneg (sub_nonneg.2 hd) ht0Aux])
    push_cast at h1
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hD) hdt]
  have hex : ∀ j, ∃ a : 𝓞 F, ∀ v : InfinitePlace F, ‖v.embedding (a : F) - lastCasesMotive_2 g j v‖ ≤ finrankExp F := by
    intro j
    apply genEqEval
    intro w hw
    induction j using Fin.lastCases with
    | last => simp [lastCasesMotive_2, hw]
    | cast i => simp [lastCasesMotive_2]
  choose s hs using hex
  have hcard : Fintype.card (Σ w : InfinitePlace F, Fin (mult w)) = finrank ℚ F := by
    simp [Fintype.card_sigma, sum_mult_eq]
  let κ := (Fintype.equivFinOfCardEq hcard).symm
  have valuationAlgebraMap_5 := valuationEq_55 hCoeffLeN s hs
  set G : ℝ := (2 * g) ^ indicator2 F * g with hG
  have hG0Aux : 0 < G := by positivity
  have hX : G * ((1 + t) ^ (indicator2 F + 1) - 1) ≤ 3 / 8 * G / finrank ℚ F := by
    rw [mul_comm, div_eq_mul_inv]
    calc ((1 + t) ^ (indicator2 F + 1) - 1) * G ≤ 3 / (8 * finrank ℚ F) * G := mul_le_mul_of_nonneg_right hpowA hG0Aux.le
      _ = 3 / 8 * G * (finrank ℚ F : ℝ)⁻¹ := by field_simp
  have hX1 : G * ((1 + t) ^ (indicator2 F + 1) - 1) ≤ G := by
    refine hX.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨s, fun i => indicatorEq_24 g (κ i), fun i => ⟨?_, fun w => ?_⟩, ?_, fun i J => ?_⟩
  · refine houseLeB _ (by positivity) fun w => ?_
    rw [← norm_embedding_eq]
    have h1 := norm_sub_norm_le (w.embedding (s i : F)) (lastCasesMotive_2 g i w)
    rw [normEqG] at h1
    linarith [hs i w]
  · rw [← norm_embedding_eq]
    have h1 := norm_sub_norm_le (lastCasesMotive_2 g i w) (w.embedding (s i : F))
    rw [norm_sub_rev, normEqG] at h1
    linarith [hs i w]
  · apply finrankToFunGt (fun k => valueAux s (indicatorEq_24 g k)) hG0Aux _ _ κ
    · intro k
      refine houseLeB _ (by positivity) fun v => ?_
      rw [← norm_embedding_eq]
      have h1 := valuationAlgebraMap_5 k v
      have h2 : ‖arithmeticAllDegreesForm_44 k v‖ ≤ 1 := by unfold arithmeticAllDegreesForm_44; split_ifs <;> simp
      have h3 := norm_sub_norm_le (v.embedding ((valueAux s (indicatorEq_24 g k) : 𝓞 F) : F))
        ((G : ℂ) * arithmeticAllDegreesForm_44 k v)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hG0Aux.le] at h3
      nlinarith
    · intro v
      calc ∑ k, ‖v.embedding ((valueAux s (indicatorEq_24 g k) : 𝓞 F) : F) - (G : ℂ) * arithmeticAllDegreesForm_44 k v‖
          ≤ ∑ _k : (Σ w : InfinitePlace F, Fin (mult w)), G * ((1 + t) ^ (indicator2 F + 1) - 1) := Finset.sum_le_sum fun k _ => valuationAlgebraMap_5 k v
        _ = finrank ℚ F * (G * ((1 + t) ^ (indicator2 F + 1) - 1)) := by
            rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
        _ ≤ finrank ℚ F * (3 / 8 * G / finrank ℚ F) := mul_le_mul_of_nonneg_left hX (by positivity)
        _ ≤ 3 / 4 * G := by
            rw [mul_div_cancel₀ _ (by positivity)]
            linarith
  · have e1 : Real.exp (Real.log (2 * g) * J.card) = (2 * g) ^ J.card := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by positivity)]
    have e2 : (2 * (g : ℝ)) ^ J.card = ∏ _j ∈ J, (2 * (g : ℝ)) := (Finset.prod_const _).symm
    rw [e1]
    simp only [indicatorEq_24]
    push_cast
    rw [e2, abs_mul, Finset.abs_prod, Finset.abs_prod]
    calc (∏ j ∈ J, |(indicatorEq_17 (κ i) j : ℝ)|) * (∏ j ∈ Jᶜ, |(indicatorEq_15 g (κ i) j : ℝ)|) * ∏ _j ∈ J, (2 * (g : ℝ))
        = (∏ j ∈ J, (|(indicatorEq_17 (κ i) j : ℝ)| * (2 * g))) * ∏ j ∈ Jᶜ, |(indicatorEq_15 g (κ i) j : ℝ)| := by
          rw [Finset.prod_mul_distrib (s := J) (f := fun j => |(indicatorEq_17 (κ i) j : ℝ)|)
            (g := fun _ => 2 * (g : ℝ))]
          ring
      _ ≤ (∏ _j ∈ J, (2 * (g : ℝ))) * ∏ _j ∈ Jᶜ, (2 * (g : ℝ)) := by
          refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_)
            (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ?_)
            (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
          · nlinarith [indicatorEqLastCases (κ i) j]
          · linarith [indicatorEqLeG g (κ i) j]
      _ = 2 * ((2 * g) ^ indicator2 F * g) := by
          rw [Finset.prod_mul_prod_compl, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          ring
end Arithmetic.AllDegreesForm
end
end

section -- P.M06470
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module
/-- 化简后得到 phaseAux s ∅ J = ∏ i ∈ J, s i。 -/ private lemma phaseEqProd_2 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (J : Finset (Fin r)) :
    phaseAux s ∅ J = ∏ i ∈ J, s i := by
  simp [phaseAux]
/-- 根据条件分段定义 preimageInjective_2。 -/ private def preimageInjective_2 {a b : ℕ} (f : Fin a ↪ Fin b) (c : Finset (Fin a) → ℤ)
    (J : Finset (Fin b)) : ℤ := if (J.preimage f f.injective.injOn).map f = J then c (J.preimage f f.injective.injOn) else 0
/-- 化简后得到 preimageInjective_2 f c (J.map f) = c J。 -/ private lemma preimageInjectiveEq {a b : ℕ} (f : Fin a ↪ Fin b) (c : Finset (Fin a) → ℤ)
    (J : Finset (Fin a)) : preimageInjective_2 f c (J.map f) = c J := by
  simp [preimageInjective_2, Finset.preimage_map]
/-- 分情况证明 preimageInjective_2 f c J = 0。 -/ private lemma preimageInjectiveEqZero {a b : ℕ} (f : Fin a ↪ Fin b) (c : Finset (Fin a) → ℤ)
    (J : Finset (Fin b)) (hJA : ¬ ∃ J₀ : Finset (Fin a), J₀.map f = J) : preimageInjective_2 f c J = 0 := by
  unfold preimageInjective_2
  split_ifs with h
  · exact absurd ⟨_, h⟩ hJA
  · rfl
/-- 求出 valueAux s (preimageInjective_2 f c) 的等价表达式。 -/ private lemma valueEq_29 {R : Type} [CommRing R] {a b : ℕ} (f : Fin a ↪ Fin b)
    (s : Fin b → R) (c : Finset (Fin a) → ℤ) : valueAux s (preimageInjective_2 f c) = valueAux (s ∘ f) c := by
  unfold valueAux
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.map (Finset.mapEmbedding f).toEmbedding))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, preimageInjectiveEq, phaseEqProd_2, Finset.prod_map, Function.comp_apply]
  · intro J _ hJA
    rw [preimageInjectiveEqZero f c J, Int.cast_zero, zero_mul]
    rintro ⟨J₀, rfl⟩
    exact hJA (Finset.mem_map_of_mem _ (Finset.mem_univ J₀))
/-- 分情况证明 ExpCard ℓ (preimageInjective_2 f c) B。 -/ private lemma preimageInjective {a b : ℕ} (f : Fin a ↪ Fin b) {c : Finset (Fin a) → ℤ}
    {ℓ B : ℝ} (hB : 0 ≤ B) (h : ExpCard ℓ c B) : ExpCard ℓ (preimageInjective_2 f c) B := by
  intro J
  by_cases hJA : ∃ J₀ : Finset (Fin a), J₀.map f = J
  · obtain ⟨J₀, rfl⟩ := hJA
    rw [preimageInjectiveEq, Finset.card_map]
    exact h J₀
  · rw [preimageInjectiveEqZero f c J hJA]
    simpa using hB
/-- 利用单调性证明 NumFieldLiftValueHouseData s Λ'。 -/ private lemma expExpLeExp_2 {F : Type} [Field F] [NumberField F] {r : ℕ}
    {s : Fin r → 𝓞 F} {Λ Λ' : ℝ} (h : NumFieldLiftValueHouseData s Λ) (hΛ : Λ ≤ Λ') : NumFieldLiftValueHouseData s Λ' := by
  have he : Real.exp Λ ≤ Real.exp Λ' := Real.exp_le_exp.mpr hΛ
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨c, hc, hle⟩ := h.lift x
    refine ⟨c, hc, fun J => (hle J).trans ?_⟩
    have : 0 ≤ 1 + house (x : F) := by linarith [house_nonneg (x : F)]
    gcongr
  · obtain ⟨c, hc, hle⟩ := h.opTgt x hx
    exact ⟨c, hc, fun J => (hle J).trans he⟩
/-- 改写后证明 ((u : 𝓞 F) : F) = (u : F)。 -/ private lemma ringOfIntegersCoeEqAlgebraMapEq {F : Type} [Field F] (u : ℤ) :
    ((u : 𝓞 F) : F) = (u : F) := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_intCast]
/-- 改写后证明 ((x + u : 𝓞 F) : F) = (x : F) + u。 -/ private lemma addEq_577 {F : Type} [Field F] (x : 𝓞 F) (u : ℤ) :
    ((x + u : 𝓞 F) : F) = (x : F) + u := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_add, map_intCast]
/-- 以 K + 1 + ⌈house (x : F)⌉ 定义此量。 -/ private def houseAux_2 {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) : ℤ :=
  K + 1 + ⌈house (x : F)⌉
/-- 用线性估计证明 x + (houseAux_2 K x : 𝓞 F) ≠ u。 -/ private lemma houseNeU {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) (u : ℤ)
    (hu : |u| ≤ K) : x + (houseAux_2 K x : 𝓞 F) ≠ u := by
  intro h
  have hF : (x : F) = ((u - houseAux_2 K x : ℤ) : F) := by
    have := congrArg (fun y : 𝓞 F => (y : F)) h
    rw [addEq_577, ringOfIntegersCoeEqAlgebraMapEq] at this
    push_cast
    linear_combination this
  have hh := congrArg house hF
  rw [house_intCast] at hh
  have hc : house (x : F) ≤ (⌈house (x : F)⌉ : ℝ) := Int.le_ceil _
  have hu' : (u : ℝ) ≤ K := by
    have : (|u| : ℝ) ≤ K := by exact_mod_cast hu
    linarith [le_abs_self (u : ℝ)]
  have habs : ((houseAux_2 K x : ℤ) : ℝ) - u ≤ |(u : ℝ) - houseAux_2 K x| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  push_cast at hh
  simp only [houseAux_2] at habs hh
  push_cast at habs hh
  linarith
/-- 给出 |(houseAux_2 K x : ℝ)| 的上界。 -/ private lemma houseHouseNonneg {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) :
    |(houseAux_2 K x : ℝ)| ≤ house (x : F) + K + 2 := by
  have h0 : 0 ≤ house (x : F) := house_nonneg _
  have hc0 : (0 : ℝ) ≤ ⌈house (x : F)⌉ := by exact_mod_cast Int.ceil_nonneg h0
  have hc1 : (⌈house (x : F)⌉ : ℝ) < house (x : F) + 1 := Int.ceil_lt_add_one _
  unfold houseAux_2
  push_cast
  rw [abs_of_nonneg (by positivity)]
  linarith
/-- 以 2 * house (x : F) + K + 2 为上界。 -/ private lemma houseBound_22 {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) :
    house (((x + (houseAux_2 K x : 𝓞 F) : 𝓞 F)) : F) ≤ 2 * house (x : F) + K + 2 := by
  have h := house_add_le (x : F) ((houseAux_2 K x : ℤ) : F)
  rw [house_intCast] at h
  have := houseHouseNonneg K x
  rw [addEq_577]
  push_cast at h
  linarith
/-- 用多项式估计证明 2 * H + Y + 1 ≤ 2 * g。 -/ private lemma addLeMul_30 {H X Y g : ℝ} (hH : H ≤ X) (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (hg : Real.exp 1 * X * Y ≤ g) : 2 * H + Y + 1 ≤ 2 * g := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hY), mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ X * Y)]
/-- 证明 logRootDiscr F 非负。 -/ private lemma rootDiscrNonnegForApproximation (F : Type) [Field F] [NumberField F] : 0 ≤ logRootDiscr F := by
  unfold logRootDiscr
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)
/-- 证明 (1 : ℝ) ≤ finrank ℚ F。 -/ private lemma finrankBound_31 (F : Type) [Field F] [NumberField F] : (1 : ℝ) ≤ finrank ℚ F := by
  exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
/-- 用多项式估计证明 1 ≤ logAux_4 F。 -/ private lemma oneBound_57 (F : Type) [Field F] [NumberField F] :
    1 ≤ logAux_4 F := by
  have hl := rootDiscrNonnegForApproximation F
  have hn := finrankBound_31 F
  have h6Aux : (6 : ℝ) ≤ 3 * finrankExp F := by
    unfold finrankExp
    nlinarith [Real.one_le_exp hl, mul_le_mul hn hn zero_le_one (by linarith)]
  have h1 : (1 : ℝ) < Real.log 6 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  unfold logAux_4
  linarith [Real.log_le_log (by norm_num) h6Aux]
/-- 用多项式估计证明维数的比较关系。 -/ private lemma finrankLeExp_6 (F : Type) [Field F] [NumberField F] :
    (finrank ℚ F : ℝ) ≤ Real.exp (logAux_4 F) ∧ finrankExp F ≤ Real.exp (logAux_4 F) := by
  have hl := rootDiscrNonnegForApproximation F
  have hn := finrankBound_31 F
  have hc : 0 < finrankExp F := by unfold finrankExp; positivity
  have he : Real.exp (logAux_4 F) = 3 * finrankExp F * Real.exp (logRootDiscr F) := by
    unfold logAux_4
    rw [Real.exp_add, Real.exp_log (by positivity)]
  have h1 := Real.one_le_exp hl
  have hcnAux : (finrank ℚ F : ℝ) ≤ finrankExp F := by
    unfold finrankExp
    nlinarith [mul_le_mul hn hn zero_le_one (by linarith)]
  constructor <;> nlinarith
/-- 给出 1 + Real.log (finrank ℚ F) 的上界。 -/ private lemma logLeIndicatorEq (F : Type) [Field F] [NumberField F] :
    1 + Real.log (finrank ℚ F) ≤ indicator2 F := by
  have hn := finrankBound_31 F
  have hp : (finrank ℚ F : ℝ) ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := by
    exact_mod_cast Nat.le_pow_clog (by norm_num) (finrank ℚ F)
  have hl : Real.log (finrank ℚ F) ≤ Nat.clog 2 (finrank ℚ F) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by linarith) hp
  have h2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have h0 : (0 : ℝ) ≤ Nat.clog 2 (finrank ℚ F) := Nat.cast_nonneg _
  unfold indicator2
  push_cast
  nlinarith
/-- 以 Real.exp (10 * indicator2 F * logAux_4 F) 为上界。 -/ private lemma indicatorEqLeExp (F : Type) [Field F] [NumberField F] :
    8 * indicator2 F * finrank ℚ F * finrankExp F ≤ Real.exp (10 * indicator2 F * logAux_4 F) := by
  obtain ⟨hn, hc⟩ := finrankLeExp_6 F
  have hD := oneBound_57 F
  have hd : (2 : ℝ) ≤ indicator2 F := by
    have : 2 ≤ indicator2 F := Nat.le_add_left 2 _
    exact_mod_cast this
  have h8Aux : (8 : ℝ) ≤ Real.exp 7 := by linarith [Real.add_one_le_exp (7 : ℝ)]
  have hdd : (indicator2 F : ℝ) ≤ Real.exp (indicator2 F * logAux_4 F) := by
    have := Real.add_one_le_exp ((indicator2 F : ℝ) * logAux_4 F)
    nlinarith
  calc 8 * (indicator2 F : ℝ) * finrank ℚ F * finrankExp F
      ≤ Real.exp 7 * Real.exp (indicator2 F * logAux_4 F) * Real.exp (logAux_4 F) * Real.exp (logAux_4 F) := by
        gcongr
        unfold finrankExp
        have := rootDiscrNonnegForApproximation F
        positivity
    _ = Real.exp (7 + indicator2 F * logAux_4 F + logAux_4 F + logAux_4 F) := by
        simp only [Real.exp_add]
    _ ≤ Real.exp (10 * indicator2 F * logAux_4 F) := by
        apply Real.exp_le_exp.mpr
        nlinarith
/-- 用多项式估计证明 1 + 200 * d * D + (L - D) ≤ 300 * d * L 等条件。 -/ private lemma addLeLam2 {d D L : ℝ} (hd : 2 ≤ d) (hD : 1 ≤ D) (hDL : D ≤ L) :
    1 + 200 * d * D + (L - D) ≤ 300 * d * L ∧ 10 * d * D ≤ 300 * d * L ∧ 3 * D ≤ 200 * d * D ∧ 1 ≤ 300 * d * L ∧
      (300 * d * L + 2) * (9 * d) ≤ 10 ^ 5 * d ^ 2 * L ∧ 10 ^ 5 * d ^ 2 * D ≤ 10 ^ 5 * d ^ 2 * L ∧ 10 * (10 ^ 5 * d ^ 2 * L) + 5 ≤ 2 * 10 ^ 6 * d ^ 2 * L ∧
      D + 4 * d ^ 2 + 9 * d ≤ 2 * 10 ^ 6 * d ^ 2 * L := by
  have h1 : 2 ≤ d * D := by nlinarith
  have h3 : d * D ≤ d * L := mul_le_mul_of_nonneg_left hDL (by linarith)
  have h4 : 4 ≤ d ^ 2 := by nlinarith
  have h5 : d ≤ d ^ 2 := by nlinarith
  have h6Aux : d ^ 2 ≤ d ^ 2 * L := le_mul_of_one_le_right (by positivity) (by linarith)
  have h7 : d ^ 2 * D ≤ d ^ 2 * L := mul_le_mul_of_nonneg_left hDL (by positivity)
  have h8Aux : d ≤ d * L := le_mul_of_one_le_right (by linarith) (by linarith)
  have h9Aux : d ^ 2 * L = d * (d * L) := by ring
  have h10Aux : d * L ≤ d * (d * L) := le_mul_of_one_le_left (by linarith) (by linarith)
  have h11Aux : L ≤ d * L := le_mul_of_one_le_left (by linarith) (by linarith)
  have h12 : D ≤ d * D := le_mul_of_one_le_left (by linarith) (by linarith)
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, by linarith, by linarith, by linarith⟩
  nlinarith
/-- 逐点验证条件 ArithAllDegreesFormCond_24。 -/ theorem indicatorEqLeAddLeft : ArithAllDegreesFormCond_24 := by
  intro hNS hCF hSE F _ _ K θ hθ
  obtain ⟨r₀, s₀, hr₀, hs₀, hHouse_21⟩ := hNS F
  have hd2Impl : 2 ≤ indicator2 F := Nat.le_add_left 2 _
  have hd : (2 : ℝ) ≤ indicator2 F := by exact_mod_cast hd2Impl
  have hD := oneBound_57 F
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have hK : 0 ≤ Real.log ((K : ℝ) + 1) := Real.log_nonneg hK1
  set L : ℝ := logAux_4 F + Real.log ((K : ℝ) + 1) with hL
  have hL1Aux : 1 ≤ L := by linarith
  obtain ⟨oneLeNorm, hTuple, hHouse_14, hHouse_19, hHouse_20, hHouse_22, hHouse_24, hHouse_18⟩ :=
    addLeLam2 (d := (indicator2 F : ℝ)) (D := logAux_4 F) (L := L) hd hD (by linarith)
  set A : ℝ := 300 * indicator2 F * L with hA
  set g : ℕ := ⌈Real.exp A⌉₊ with hg
  have hgA : Real.exp A ≤ g := Nat.le_ceil _
  have hExpEqCeilLtAddOne_3 : (g : ℝ) < Real.exp A + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have hbig : Real.exp 1 * Real.exp (200 * indicator2 F * logAux_4 F) * ((K : ℝ) + 1) ≤ g := by
    refine le_trans ?_ hgA
    rw [← Real.exp_log (by linarith : (0 : ℝ) < (K : ℝ) + 1), ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hX1 : 1 ≤ Real.exp (200 * indicator2 F * logAux_4 F) := Real.one_le_exp (by positivity)
  have he2Impl : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hXY : 1 ≤ Real.exp (200 * indicator2 F * logAux_4 F) * ((K : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hX1 hK1
  have he1 : Real.exp 1 ≤ g := by
    refine le_trans ?_ hbig
    rw [mul_assoc]
    exact le_mul_of_one_le_right (Real.exp_pos 1).le hXY
  have h2K : 2 * ((K : ℝ) + 1) ≤ g := by
    refine le_trans ?_ hbig
    have hZModEqLinearCombination : 2 ≤ Real.exp 1 * Real.exp (200 * indicator2 F * logAux_4 F) := by
      have := mul_le_mul he2Impl hX1 zero_le_one (Real.exp_pos 1).le
      linarith
    exact mul_le_mul_of_nonneg_right hZModEqLinearCombination (by linarith)
  have hToNatEq : 2 * (K : ℝ) < g := by linarith
  have hg1 : (1 : ℝ) ≤ g := by linarith
  have hFieldTermLeMul : 8 * indicator2 F * finrank ℚ F * finrankExp F ≤ (g : ℝ) := by
    refine (indicatorEqLeExp F).trans (le_trans ?_ hgA)
    apply Real.exp_le_exp.mpr
    linarith
  obtain ⟨t, c, ht, hframe, finrankAux_23⟩ := hCF F g hFieldTermLeMul
  set ℓ : ℝ := Real.log (2 * (g : ℝ)) with hℓ
  have hExpEqExpLog_3 : Real.exp ℓ = 2 * g := Real.exp_log (by positivity)
  have hLogEqLeTrans : 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le (by positivity)]
    linarith
  have hExpEqExpLeExp_3 : ℓ ≤ A + 2 := by
    rw [hℓ, Real.log_le_iff_le_exp (by positivity), Real.exp_add]
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have hA2 : (2 : ℝ) ≤ Real.exp A := by linarith [Real.add_one_le_exp A]
    have := mul_le_mul_of_nonneg_left h3 (Real.exp_pos A).le
    linarith
  let v₀ : Fin r₀ → ℤ := fun i => houseAux_2 K (s₀ i)
  let s' : Fin (r₀ + (indicator2 F + 1) + 1) → 𝓞 F := Fin.append (Fin.append (fun i => s₀ i + (v₀ i : 𝓞 F)) t)
      (fun _ : Fin 1 => θ + (houseAux_2 K θ : 𝓞 F))
  let e₀ : Fin r₀ ↪ Fin (r₀ + (indicator2 F + 1) + 1) := ⟨fun i => Fin.castAdd 1 (Fin.castAdd (indicator2 F + 1) i), fun a b h => by
      simpa [Fin.ext_iff] using h⟩
  let e₁ : Fin (indicator2 F + 1) ↪ Fin (r₀ + (indicator2 F + 1) + 1) := ⟨fun j => Fin.castAdd 1 (Fin.natAdd r₀ j), fun a b h => by
      simpa [Fin.ext_iff] using h⟩
  have hs'₀ : ∀ i, s' (Fin.castAdd 1 (Fin.castAdd (indicator2 F + 1) i)) = s₀ i + (v₀ i : 𝓞 F) := fun i => by simp only [s', Fin.append_left]
  have hCastAddEq : ∀ j, s' (Fin.castAdd 1 (Fin.natAdd r₀ j)) = t j := fun j => by
    simp only [s', Fin.append_left, Fin.append_right]
  have hNatAddEqHouse : s' (Fin.natAdd (r₀ + (indicator2 F + 1)) 0) = θ + (houseAux_2 K θ : 𝓞 F) := by
    simp [s', Fin.append_right]
  have hIcoMem : house ((θ : 𝓞 F) : F) ≤ Real.exp (200 * indicator2 F * logAux_4 F) := hθ.trans (Real.exp_le_exp.mpr (by linarith))
  have hAddLeFoldl : ∀ x : 𝓞 F, house (x : F) ≤ Real.exp (200 * indicator2 F * logAux_4 F) → 2 * house (x : F) + K + 2 ≤ 2 * g := fun x hx => by
    have := addLeMul_30 hx hX1 hK1 hbig
    linarith
  have logMax_18 : ∀ i, house ((s' i : 𝓞 F) : F) ≤ Real.exp ℓ := by
    intro i
    rw [hExpEqExpLog_3]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [hs'₀ i]
        exact (houseBound_22 K (s₀ i)).trans (hAddLeFoldl _ (hs₀ i))
      · rw [hCastAddEq j]
        exact (ht j).1
    · rw [Subsingleton.elim j 0, hNatAddEqHouse]
      exact (houseBound_22 K θ).trans (hAddLeFoldl _ hIcoMem)
  set Λ₁ : ℝ := 10 ^ 5 * (indicator2 F : ℝ) ^ 2 * L with cardAux_133
  have hr' : ((r₀ + (indicator2 F + 1) + 1 : ℕ) : ℝ) ≤ 9 * indicator2 F := by
    have : r₀ + (indicator2 F + 1) + 1 ≤ 9 * indicator2 F := by omega
    exact_mod_cast this
  have hMulBound_27 : ℓ * ((r₀ + (indicator2 F + 1) + 1 : ℕ) : ℝ) ≤ Λ₁ := by
    have h0 : (0 : ℝ) ≤ ((r₀ + (indicator2 F + 1) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    calc ℓ * ((r₀ + (indicator2 F + 1) + 1 : ℕ) : ℝ) ≤ (A + 2) * (9 * indicator2 F) := by
          gcongr
      _ ≤ Λ₁ := by rw [hA, cardAux_133]; exact hHouse_20
  have hHouse_9 : NumFieldLiftValueHouseData s₀ Λ₁ := expExpLeExp_2 hHouse_21 (by rw [cardAux_133]; exact hHouse_22)
  have hSysEq : NumFieldLiftValueHouseData s' (10 * Λ₁ + 5) := hSE F r₀ _ s₀ s' e₀ v₀ Λ₁ ℓ hHouse_9 (fun i => hs'₀ i) hLogEqLeTrans hMulBound_27
      (fun i => by
        rw [hExpEqExpLog_3]
        have := houseHouseNonneg K (s₀ i)
        have := hAddLeFoldl _ (hs₀ i)
        have := house_nonneg ((s₀ i : 𝓞 F) : F)
        simp only [v₀]
        linarith)
      logMax_18
  have hΛ : 10 * Λ₁ + 5 ≤ 2 * 10 ^ 6 * (indicator2 F : ℝ) ^ 2 * L := by rw [cardAux_133]; exact hHouse_24
  have hG : (0 : ℝ) < (2 * g) ^ indicator2 F * g := by positivity
  refine ⟨r₀ + (indicator2 F + 1) + 1, s', Fin.natAdd (r₀ + (indicator2 F + 1)) 0,
    Fin.castAdd 1 (Fin.natAdd r₀ 0), houseAux_2 K θ, ℓ, ?_, ?_, hNatAddEqHouse, ?_, ?_⟩
  · omega
  · intro h
    have h' := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at h'
    omega
  · intro i u hu
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [hs'₀ i]
        exact houseNeU K (s₀ i) u hu
      · rw [hCastAddEq j]
        intro h
        obtain w : InfinitePlace F := Classical.arbitrary _
        have hw := (ht j).2 w
        have hu' : w ((t j : 𝓞 F) : F) = |(u : ℝ)| := by
          rw [h, ← InfinitePlace.norm_embedding_eq]
          simp
        have : (|u| : ℝ) ≤ K := by exact_mod_cast hu
        rw [hu'] at hw
        linarith
    · rw [Subsingleton.elim j 0, hNatAddEqHouse]
      exact houseNeU K θ u hu
  · refine ⟨expExpLeExp_2 hSysEq hΛ, logMax_18, ⟨by linarith, ?_, ?_⟩, ?_⟩
    · linarith
    · have hb := logLeIndicatorEq F
      have hb0Aux : 0 ≤ 1 + Real.log (finrank ℚ F) := by
        linarith [Real.log_natCast_nonneg (finrank ℚ F)]
      have hsq : (1 + Real.log (finrank ℚ F)) ^ 2 ≤ (indicator2 F : ℝ) ^ 2 := by gcongr
      unfold expLog
      rw [Real.log_exp]
      linarith
    · refine ⟨fun i => preimageInjective_2 e₁ (c i), (2 * g) ^ indicator2 F * g, hG, ?_, fun i => ?_⟩
      · have : (fun i => valueAux s' (preimageInjective_2 e₁ (c i))) = fun i => valueAux t (c i) :=
          funext fun i => by rw [valueEq_29, show s' ∘ e₁ = t from funext hCastAddEq]
        rw [this]
        exact hframe
      · exact preimageInjective e₁ (by positivity) (finrankAux_23 i)
/-- 由 indicatorEqLeAddLeft 推出 ArithAllDegreesFormCond_24。 -/ theorem arithmeticAllDegreesForm_22 : ArithAllDegreesFormCond_24 := indicatorEqLeAddLeft
end Arithmetic.AllDegreesForm
end
end

section -- P.M14365
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField MvPolynomial
/-- 要求 y ∈ m ^ d 等条件。 -/ private def SuccH {R : Type} [CommRing R] (m : Ideal R) (d : ℕ) (x y : R) : Prop :=
  y ∈ m ^ d ∧ x - y ∈ m ^ (d + 1)
/-- 借助整数运算证明 SuccH m (d + e) (x * x') (y * y')。 -/ private theorem SuccH.mul {R : Type} [CommRing R] {m : Ideal R} {d e : ℕ} {x y x' y' : R}
    (h : SuccH m d x y) (h' : SuccH m e x' y') : SuccH m (d + e) (x * x') (y * y') := by
  refine ⟨by rw [pow_add]; exact Ideal.mul_mem_mul h.1 h'.1, ?_⟩
  have hx : x ∈ m ^ d := by
    have := Ideal.add_mem _ h.1 (Ideal.pow_le_pow_right (Nat.le_succ d) h.2)
    rwa [add_sub_cancel] at this
  have e1 : x * x' - y * y' = x * (x' - y') + (x - y) * y' := by ring
  rw [e1]
  refine Ideal.add_mem _ ?_ ?_
  · have := Ideal.mul_mem_mul hx h'.2
    rwa [← pow_add, show d + (e + 1) = d + e + 1 by omega] at this
  · have := Ideal.mul_mem_mul h.2 h'.1
    rwa [← pow_add, show d + 1 + e = d + e + 1 by omega] at this
/-- 化简后得到 SuccH m 0 (1 : R) 1。 -/ private theorem SuccH.ackMem {R : Type} [CommRing R] (m : Ideal R) : SuccH m 0 (1 : R) 1 :=
  ⟨by simp, by simp⟩
/-- 用归纳法证明 SuccH m (d * k) (x ^ k) (y ^ k)。 -/ private theorem SuccH.pow {R : Type} [CommRing R] {m : Ideal R} {d : ℕ} {x y : R}
    (h : SuccH m d x y) (k : ℕ) : SuccH m (d * k) (x ^ k) (y ^ k) := by
  induction k with
  | zero => simpa using SuccH.ackMem m
  | succ k ih => rw [Nat.mul_succ, pow_succ, pow_succ]; exact ih.mul h
/-- 用归纳法证明和式的归属条件。 -/ private theorem SuccH.inlMemInr {R ι : Type} [CommRing R] {m : Ideal R} (u : Finset ι) (d : ι → ℕ)
    (x y : ι → R) (h : ∀ i ∈ u, SuccH m (d i) (x i) (y i)) : SuccH m (∑ i ∈ u, d i) (∏ i ∈ u, x i) (∏ i ∈ u, y i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using SuccH.ackMem m
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a u)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- 用反证法证明 x = 0 ∨ ∃ k, x = Finsupp.single k 1。 -/ private theorem xEqFinsupp {r : ℕ} (x : Fin r →₀ ℕ) (hx : x.degree < 2) :
    x = 0 ∨ ∃ k, x = Finsupp.single k 1 := by
  by_cases h0 : x = 0
  · exact Or.inl h0
  right
  obtain ⟨k, hk⟩ := Finsupp.ne_iff.1 h0
  refine ⟨k, ?_⟩
  have hkx : x k ≤ x.degree := Finsupp.le_degree k x
  have hk1Aux : x k = 1 := by simp at hk; omega
  ext j
  by_cases hj : j = k
  · subst hj; simp [hk1Aux]
  · rw [Finsupp.single_apply, ite_eq_right_iff.2 (fun h => absurd h.symm hj)]
    by_contra hNeA
    have : x j + x k ≤ x.degree := by
      rw [Finsupp.degree_eq_sum]
      have := Finset.add_le_sum (f := fun i => x i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j) (Finset.mem_univ k) hj
      exact this
    omega
/-- 求出 (p * q).coeff (Finsupp.single k 1) 的等价表达式。 -/ private theorem coeffEq_117 {r : ℕ} {R : Type} [CommRing R] (k : Fin r)
    (p q : MvPolynomial (Fin r) R) : (p * q).coeff (Finsupp.single k 1) =
      p.coeff 0 * q.coeff (Finsupp.single k 1) + p.coeff (Finsupp.single k 1) * q.coeff 0 := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single]
  simp [Finset.Nat.antidiagonal_succ]
/-- 用归纳法证明 k (aeval v P) = aeval (k ∘ v) P。 -/ private theorem mvP7 {ι A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B]
    (k : A →+* B) (v : ι → A)
    (P : MvPolynomial ι ℤ) : k (aeval v P) = aeval (k ∘ v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]
section Expansion
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F)
/-- 给出 mvPolyAux_461 的逐点定义。 -/ private def mvPolyAux_461 : MvPolynomial (Fin r) ℤ →+* MvPolynomial (Fin r) F :=
  (aeval fun i => C ((s i : 𝓞 F) : F) + X i : MvPolynomial (Fin r) ℤ →ₐ[ℤ] _).toRingHom
/-- 给出 mvPolyAux_480 的逐点定义。 -/ private def mvPolyAux_480 : MvPolynomial (Fin r) ℤ →+* F :=
  (aeval fun i => ((s i : 𝓞 F) : F) : MvPolynomial (Fin r) ℤ →ₐ[ℤ] F).toRingHom
/-- 用系数定义 mvPolyAux_485。 -/ private def mvPolyAux_485 (g : MvPolynomial (Fin r) ℤ) : MvPolynomial (Fin r) F :=
  ∑ k, C ((mvPolyAux_461 s g).coeff (Finsupp.single k 1)) * X k
omit [NumberField F] in
/-- 求出 mvPolyAux_461 s P 的等价表达式。 -/ private theorem mvPolyEqAlgebraMap_14 (P : MvPolynomial (Fin r) ℤ) :
    mvPolyAux_461 s P = map (algebraMap (𝓞 F) F) (mvPolyAux_25 s P) := by
  rw [mvPolyAux_25, mvP7 (map (algebraMap (𝓞 F) F)) (fun i => C (s i) + X i) P]
  simp [mvPolyAux_461, Function.comp_def]
omit [NumberField F] in
/-- 求出 (mvPolyAux_461 s P).coeff 0 的等价表达式。 -/ private theorem mvPolyEq_237 (P : MvPolynomial (Fin r) ℤ) :
    (mvPolyAux_461 s P).coeff 0 = mvPolyAux_480 s P := by
  rw [← constantCoeff_eq]
  simp only [mvPolyAux_461, mvPolyAux_480, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [show (constantCoeff : MvPolynomial (Fin r) F →+* F)
      (aeval (fun i => C ((s i : 𝓞 F) : F) + X i) P)
    = _ from mvP7 _ _ P]
  simp [Function.comp_def]
/-- 改写后证明P的等价条件。 -/ private theorem mvPolyIff_15 (P : MvPolynomial (Fin r) ℤ) :
    P ∈ evalEqZero_4 s ↔ mvPolyAux_480 s P = 0 := by
  rw [evalEqZero_4, RingHom.mem_ker]
  simp only [mvPolyAux_480, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [show (aeval fun i => ((s i : 𝓞 F) : F)) P = algebraMap (𝓞 F) F (aeval s P) from
    (mvP7 (algebraMap (𝓞 F) F) s P).symm]
  exact ⟨fun h => by rw [h, map_zero], fun h => IsFractionRing.injective (𝓞 F) F (by simpa using h)⟩
omit [NumberField F] in
/-- 改写后证明左端元素属于 idealOfVars (Fin r) F ^ a。 -/ private theorem mvPolyMemIdealOfVars {a : ℕ} {P : MvPolynomial (Fin r) ℤ}
    (hP : DegreeCoeffCond a (mvPolyAux_25 s P) 0) : mvPolyAux_461 s P ∈ idealOfVars (Fin r) F ^ a := by
  rw [mem_pow_idealOfVars_iff']
  intro x hx
  rw [mvPolyEqAlgebraMap_14, coeff_map, hP x hx]
  simp
/-- 改写后证明左端元素属于 idealOfVars (Fin r) F ^ k。 -/ private theorem mvPolyMemIdealOfVars_2 {k : ℕ} {P : MvPolynomial (Fin r) ℤ} (hP : P ∈ evalEqZero_4 s ^ k) :
    mvPolyAux_461 s P ∈ idealOfVars (Fin r) F ^ k := by
  have hle : Ideal.map (mvPolyAux_461 s) (evalEqZero_4 s) ≤ idealOfVars (Fin r) F := by
    rw [Ideal.map_le_iff_le_comap]
    intro Q hQ
    rw [Ideal.mem_comap, ← pow_one (idealOfVars (Fin r) F), mem_pow_idealOfVars_iff']
    intro x hx
    have hx0 : x = 0 := by simpa [Finsupp.degree_eq_zero_iff] using Nat.lt_one_iff.1 hx
    rw [hx0, mvPolyEq_237, ← mvPolyIff_15]
    exact hQ
  have := Ideal.mem_map_of_mem (mvPolyAux_461 s) hP
  rw [Ideal.map_pow] at this
  exact Ideal.pow_right_mono hle k this
/-- 改写后证明关于SuccH的断言。 -/ private theorem idealOfVarsMvPoly {g : MvPolynomial (Fin r) ℤ} (hg : g ∈ evalEqZero_4 s) :
    SuccH (idealOfVars (Fin r) F) 1 (mvPolyAux_461 s g) (mvPolyAux_485 s g) := by
  classical
  constructor
  · rw [pow_one]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  · rw [mem_pow_idealOfVars_iff']
    intro x hx
    rcases xEqFinsupp x hx with rfl | ⟨k, rfl⟩
    · rw [coeff_sub, mvPolyEq_237, (mvPolyIff_15 s g).1 hg]
      simp [mvPolyAux_485, coeff_C_mul, coeff_X]
    · simp [mvPolyAux_485, coeff_C_mul, coeff_X, Finsupp.single_left_inj]
omit [NumberField F] in
/-- 改写后证明关于SuccH的断言。 -/ private theorem idealOfVarsMvPoly_2 (c : MvPolynomial (Fin r) ℤ) :
    SuccH (idealOfVars (Fin r) F) 0 (mvPolyAux_461 s c) (C (mvPolyAux_480 s c)) := by
  refine ⟨by simp, ?_⟩
  rw [zero_add, mem_pow_idealOfVars_iff']
  intro x hx
  have hx0 : x = 0 := by simpa [Finsupp.degree_eq_zero_iff] using Nat.lt_one_iff.1 hx
  rw [hx0, coeff_sub, mvPolyEq_237, coeff_zero_C, sub_self]
/-- 分情况证明与多元多项式有关的存在性结论。 -/ private theorem idealOfVarsEq {δ : 𝓞 F} (hδ : δ ≠ 0)
    (hdiff : ∀ i, ∃ P, DegreeCoeffCond 2 (mvPolyAux_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))))
    {f : Fin r → MvPolynomial (Fin r) ℤ} (hf : ∀ i, f i ∈ evalEqZero_4 s)
    {t : MvPolynomial (Fin r) ℤ} (ht : t ∉ evalEqZero_4 s)
    (htf : ∀ P ∈ evalEqZero_4 s, t * P ∈ Ideal.span (Set.range f)) : ∃ σ : MvPolynomial (Fin r) F →ₐ[F] MvPolynomial (Fin r) F,
      (∀ i, σ (X i) ∈ idealOfVars (Fin r) F) ∧ ∀ j, σ (mvPolyAux_485 s (f j)) = X j := by
  classical
  set c : F := mvPolyAux_480 s t * ((δ : 𝓞 F) : F) with submodAux_696
  have hc : c ≠ 0 := mul_ne_zero (fun h => ht ((mvPolyIff_15 s t).2 h)) (by simpa using hδ)
  have mulLeAdd : ∀ i, ∃ g : Fin r → MvPolynomial (Fin r) ℤ, ∀ k, ∑ j, mvPolyAux_480 s (g j) * (mvPolyAux_461 s (f j)).coeff (Finsupp.single k 1) =
        if i = k then c else 0 := by
    intro i
    obtain ⟨P, hP⟩ := hdiff i
    have hcoeff : ∀ μ : Fin r →₀ ℕ, μ.degree < 2 → (mvPolyAux_461 s P).coeff μ = (C ((δ : 𝓞 F) : F) * X i : MvPolynomial (Fin r) F).coeff μ := by
      intro μ hμ
      rw [mvPolyEqAlgebraMap_14, coeff_map, hP μ hμ, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X]
      split_ifs <;> simp
    have qParam5 : P ∈ evalEqZero_4 s := by
      rw [mvPolyIff_15, ← mvPolyEq_237, hcoeff 0 (by simp)]
      simp [coeff_C_mul, coeff_X]
    obtain ⟨g, hg⟩ := (Ideal.mem_span_range_iff_exists_fun).1 (htf P qParam5)
    refine ⟨g, fun k => ?_⟩
    have h1 := congrArg (fun Q => (mvPolyAux_461 s Q).coeff (Finsupp.single k 1)) hg
    simp only [map_sum, map_mul, coeff_sum, coeffEq_117, mvPolyEq_237, (mvPolyIff_15 s _).1 (hf _), (mvPolyIff_15 s P).1 qParam5, mul_zero, add_zero] at h1
    rw [h1, hcoeff _ (by simp), coeff_C_mul, coeff_X]
    by_cases hik : i = k
    · subst hik; simp [submodAux_696, mul_comm]
    · have hNeA : Finsupp.single i 1 ≠ Finsupp.single k 1 := fun h => hik (Finsupp.single_left_inj one_ne_zero |>.1 h)
      simp [hik, hNeA]
  choose g hg using mulLeAdd
  let B : Matrix (Fin r) (Fin r) F := Matrix.of fun j k => (mvPolyAux_461 s (f j)).coeff (Finsupp.single k 1)
  let H : Matrix (Fin r) (Fin r) F := Matrix.of fun i j => c⁻¹ * mvPolyAux_480 s (g i j)
  have independentAux_2 : H * B = 1 := by
    ext i k
    simp only [Matrix.mul_apply, H, B, Matrix.of_apply, mul_assoc, ← Finset.mul_sum, hg, Matrix.one_apply]
    split_ifs <;> simp [hc]
  have hCoeffBound : B * H = 1 := mul_eq_one_comm.1 independentAux_2
  refine ⟨aeval fun i => ∑ k, C (H i k) * X k, fun i => ?_, fun j => ?_⟩
  · rw [aeval_X]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  · have hSumEq_32 : ∀ k, ∑ i, B j i * H i k = if j = k then 1 else 0 := fun k => by
      have := congrFun (congrFun hCoeffBound j) k
      rwa [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [mvPolyAux_485, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]
    calc ∑ i, C (B j i) * ∑ k, C (H i k) * X k = ∑ k, C (∑ i, B j i * H i k) * X k := by
          simp only [Finset.mul_sum, map_sum, Finset.sum_mul, map_mul, mul_assoc]
          rw [Finset.sum_comm]
      _ = X j := by simp [hSumEq_32]
/-- 分情况证明 aeval f W ∈ evalEqZero_4 s ^ (n + 1)。 -/ private theorem aevalMemPow_2 {δ : 𝓞 F} (hδ : δ ≠ 0)
    (hdiff : ∀ i, ∃ P, DegreeCoeffCond 2 (mvPolyAux_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))))
    {f : Fin r → MvPolynomial (Fin r) ℤ} (hf : ∀ i, f i ∈ evalEqZero_4 s)
    {t : MvPolynomial (Fin r) ℤ} (ht : t ∉ evalEqZero_4 s)
    (htf : ∀ P ∈ evalEqZero_4 s, t * P ∈ Ideal.span (Set.range f)) (n : ℕ)
    (W : MvPolynomial (Fin r) (MvPolynomial (Fin r) ℤ)) (hW : ∀ d, W.coeff d ≠ 0 → d.degree = n)
    (hWt : mvPolyAux_461 s (aeval f W) ∈ idealOfVars (Fin r) F ^ (n + 1)) : aeval f W ∈ evalEqZero_4 s ^ (n + 1) := by
  classical
  obtain ⟨σ, locAux_67, hMatrixZModEqAdd⟩ := idealOfVarsEq s hδ hdiff hf ht htf
  set V : MvPolynomial (Fin r) F := map (mvPolyAux_480 s) W with aevalAppend
  have valuationAlgebraMap_5 : mvPolyAux_461 s (aeval f W) - aeval (mvPolyAux_485 s ∘ f) V ∈ idealOfVars (Fin r) F ^ (n + 1) := by
    have e1 : mvPolyAux_461 s (aeval f W) = ∑ d ∈ W.support, mvPolyAux_461 s (W.coeff d) * ∏ i, mvPolyAux_461 s (f i) ^ d i := by
      rw [aeval_def, eval₂_comp_left, eval₂_eq']
      simp
    have e2 : aeval (mvPolyAux_485 s ∘ f) V = ∑ d ∈ W.support, C (mvPolyAux_480 s (W.coeff d)) * ∏ i, mvPolyAux_485 s (f i) ^ d i := by
      rw [aevalAppend, aeval_def, eval₂_map, eval₂_eq']
      simp
    rw [e1, e2, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun d hd => ?_
    have hdegAux := hW d (mem_support_iff.1 hd)
    have h := (idealOfVarsMvPoly_2 s (W.coeff d)).mul (SuccH.inlMemInr Finset.univ d
      (fun i => mvPolyAux_461 s (f i) ^ d i) (fun i => mvPolyAux_485 s (f i) ^ d i)
      fun i _ => by simpa using (idealOfVarsMvPoly s (hf i)).pow (d i))
    rw [zero_add, ← Finsupp.degree_eq_sum, hdegAux] at h
    exact h.2
  have hV : aeval (mvPolyAux_485 s ∘ f) V ∈ idealOfVars (Fin r) F ^ (n + 1) := by
    have := Ideal.sub_mem _ hWt valuationAlgebraMap_5
    rwa [sub_sub_cancel] at this
  have hTEq : σ (aeval (mvPolyAux_485 s ∘ f) V) = V := by
    rw [← AlgHom.comp_apply, comp_aeval]
    simp only [Function.comp_apply, hMatrixZModEqAdd]
    exact aeval_X_left_apply V
  have hPowEqOne_2 : Ideal.map σ (idealOfVars (Fin r) F) ≤ idealOfVars (Fin r) F := by
    rw [Ideal.map_le_iff_le_comap, idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact locAux_67 i
  have hMonotoneEqMono : V ∈ idealOfVars (Fin r) F ^ (n + 1) := by
    have := Ideal.mem_map_of_mem σ hV
    rw [Ideal.map_pow, hTEq] at this
    exact Ideal.pow_right_mono hPowEqOne_2 _ this
  have hcoeff : ∀ d, W.coeff d ∈ evalEqZero_4 s := by
    intro d
    by_cases h0 : W.coeff d = 0
    · rw [h0]; exact Ideal.zero_mem _
    rw [mvPolyIff_15]
    have := (mem_pow_idealOfVars_iff' _ _).1 hMonotoneEqMono d (by rw [hW d h0]; omega)
    rwa [aevalAppend, coeff_map] at this
  rw [aeval_def, eval₂_eq']
  refine Ideal.sum_mem _ fun d hd => ?_
  rw [pow_succ', Algebra.algebraMap_self, RingHom.id_apply]
  refine Ideal.mul_mem_mul (hcoeff d) ?_
  rw [← hW d (mem_support_iff.1 hd), Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (hf i) _
/-- 用反证法证明 t ^ n * P ∈ evalEqZero_4 s ^ (n + 1)。 -/ private theorem powMembership_29 {δ : 𝓞 F} (hδ : δ ≠ 0)
    (hdiff : ∀ i, ∃ P, DegreeCoeffCond 2 (mvPolyAux_25 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))))
    {f : Fin r → MvPolynomial (Fin r) ℤ} (hf : ∀ i, f i ∈ evalEqZero_4 s)
    {t : MvPolynomial (Fin r) ℤ} (ht : t ∉ evalEqZero_4 s)
    (htf : ∀ P ∈ evalEqZero_4 s, t * P ∈ Ideal.span (Set.range f)) (n : ℕ)
    {P : MvPolynomial (Fin r) ℤ} (hP : P ∈ evalEqZero_4 s ^ n)
    (hEvalGtElim : mvPolyAux_461 s P ∈ idealOfVars (Fin r) F ^ (n + 1)) : t ^ n * P ∈ evalEqZero_4 s ^ (n + 1) := by
  classical
  let ψ : MvPolynomial (Fin r) (MvPolynomial (Fin r) ℤ) →ₐ[MvPolynomial (Fin r) ℤ]
    MvPolynomial (Fin r) ℤ := aeval f
  have hK : Ideal.map ψ (idealOfVars (Fin r) (MvPolynomial (Fin r) ℤ)) = Ideal.span (Set.range f) := by
    rw [idealOfVars, Ideal.map_span, ← Set.range_comp]
    congr 2
    funext i
    simp [ψ]
  have hKI : Ideal.span (Set.range f) ≤ evalEqZero_4 s := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hf i
  have subIff_4 : t ^ n * P ∈ Ideal.span (Set.range f) ^ n := by
    have h1 : Ideal.span {t} * evalEqZero_4 s ≤ Ideal.span (Set.range f) := Ideal.span_singleton_mul_le_iff.2 htf
    have h2 : t ^ n * P ∈ Ideal.span {t} ^ n * evalEqZero_4 s ^ n := Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self t) n) hP
    rw [← mul_pow] at h2
    exact Ideal.pow_right_mono h1 n h2
  rw [← hK, ← Ideal.map_pow] at subIff_4
  have hsurj : Function.Surjective ψ := fun a => ⟨C a, by simp [ψ]⟩
  obtain ⟨W, hW, hWP⟩ := (Ideal.mem_map_iff_of_surjective ψ hsurj).1 subIff_4
  set W' := homogeneousComponent n W with homogeneousComponentAux
  have hrestA : W - W' ∈ idealOfVars (Fin r) (MvPolynomial (Fin r) ℤ) ^ (n + 1) := by
    rw [mem_pow_idealOfVars_iff']
    intro x hx
    rw [coeff_sub, homogeneousComponentAux, coeff_homogeneousComponent]
    split_ifs with h
    · exact sub_self _
    · rw [(mem_pow_idealOfVars_iff' _ _).1 hW x (by omega), sub_zero]
  have hPowEqBy_315 : ψ (W - W') ∈ evalEqZero_4 s ^ (n + 1) := by
    have := Ideal.mem_map_of_mem ψ hrestA
    rw [Ideal.map_pow, hK] at this
    exact Ideal.pow_right_mono hKI _ this
  have hNatDegreeEqPoly_2 : ∀ d, W'.coeff d ≠ 0 → d.degree = n := by
    intro d hd
    rw [homogeneousComponentAux, coeff_homogeneousComponent] at hd
    by_contra h
    exact hd (by simp [h])
  have hsplit : ψ W = ψ W' + ψ (W - W') := by rw [← map_add, add_sub_cancel]
  have hDifferentiableAtEq_6 : mvPolyAux_461 s (ψ W') ∈ idealOfVars (Fin r) F ^ (n + 1) := by
    have e : ψ W' = t ^ n * P - ψ (W - W') := by rw [← hWP, hsplit, add_sub_cancel_right]
    rw [e, map_sub, map_mul]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hEvalGtElim) (mvPolyMemIdealOfVars_2 s hPowEqBy_315)
  rw [← hWP, hsplit]
  exact Ideal.add_mem _ (aevalMemPow_2 s hδ hdiff hf ht htf n W' hNatDegreeEqPoly_2 hDifferentiableAtEq_6) hPowEqBy_315
end Expansion
/-- 用归纳法证明条件 ArithAllDegreesFormCond_27。 -/ theorem hsurjHdiff : ArithAllDegreesFormCond_27 := by
  intro monicAux_37 F _ _ r a s δ hδ hsurj hdiff P hP
  induction a generalizing P with
  | zero => simp
  | succ n ih =>
    have hSumMemRange : P ∈ evalEqZero_4 s ^ n := ih P fun μ hμ => hP μ (by omega)
    have hEvalGtElim := mvPolyMemIdealOfVars s hP
    by_contra hnot
    have hJA : (evalEqZero_4 s ^ (n + 1)).colon {P} ≠ ⊤ := by
      intro h
      have h1 : (1 : MvPolynomial (Fin r) ℤ) ∈ (evalEqZero_4 s ^ (n + 1)).colon {P} := h ▸ Submodule.mem_top
      rw [Submodule.mem_colon_singleton, one_smul] at h1
      exact hnot h1
    obtain ⟨M, hM, argumentAux_8⟩ := Ideal.exists_le_maximal _ hJA
    by_cases hIM : evalEqZero_4 s ≤ M
    · obtain ⟨f, hf, t, htMImpl, htf⟩ := monicAux_37 F r s M hsurj hM hIM
      have hmem := powMembership_29 s hδ hdiff hf (fun h => htMImpl (hIM h)) htf n hSumMemRange hEvalGtElim
      have : t ^ n ∈ M := argumentAux_8 (Submodule.mem_colon_singleton.2 (by rwa [smul_eq_mul]))
      exact htMImpl (hM.isPrime.mem_of_pow_mem n this)
    · obtain ⟨u, hu, huM⟩ := Set.not_subset.1 hIM
      have : u ^ (n + 1) ∈ (evalEqZero_4 s ^ (n + 1)).colon {P} := Submodule.mem_colon_singleton.2
          (by rw [smul_eq_mul]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hu _))
      exact huM (hM.isPrime.mem_of_pow_mem _ (argumentAux_8 this))
end Arithmetic.AllDegreesForm
end
end
