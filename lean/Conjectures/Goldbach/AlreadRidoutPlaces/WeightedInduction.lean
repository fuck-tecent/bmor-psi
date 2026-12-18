import Mathlib
import Conjectures.Goldbach.AlreadRidoutPlaces.PrimeSpecialization

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本文移植自 project-03，已修改。详见入口的署名及许可说明。
-/

/-! 在有限权范围上归纳，逐步传递正性和坐标权。 -/

/- P.M05638 → P.AbcPolynomialMethod.WeightedBinaryForms.StrongInductionOnRangeFilter
   直接导入 P.M53251。-/
section
noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
/-- 加权次数增加两权之积后，指数对的数目至少增加一。 原名 w439130.v447140.w851393.w687920。-/
private theorem weightCountStep (a b v : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    weightCount a b v + 1 ≤ weightCount a b (v + a * b) := by
  obtain ⟨k, realInProof_126, hka, hkbImpl⟩ : ∃ k, k < a * b ∧ k ≡ 0 [MOD a] ∧ k ≡ v [MOD b] :=
    ⟨_, Nat.chineseRemainder_lt_mul hab 0 v ha.ne' hb.ne', (Nat.chineseRemainder hab 0 v).2⟩
  have hKaEqNegMem : k % a = 0 := by simpa [Nat.ModEq] using hka
  have hPowEqMulAssoc : k % b = v % b := hkbImpl
  obtain ⟨i0, hi0Impl⟩ : ∃ i0, a * i0 = k := ⟨k / a, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hKaEqNegMem)⟩
  obtain ⟨j0Impl, hj0⟩ : b ∣ v + a * b - k :=
    Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (by rw [Nat.add_mul_mod_self_right]; exact hPowEqMulAssoc.symm))
  have hib : i0 < b := by
    by_contra hc
    push_neg at hc
    have := Nat.mul_le_mul (le_refl a) hc
    omega
  have hb1 : b ≤ a * b := by nlinarith
  have hj1 : j0Impl ≤ b * j0Impl := by nlinarith
  let S : ℕ → Finset (ℕ × ℕ) := fun w =>
    (Finset.range (w + 1) ×ˢ Finset.range (w + 1)).filter fun q => a * q.1 + b * q.2 = w
  show (S v).card + 1 ≤ (S (v + a * b)).card
  have hinj : Function.Injective (fun q : ℕ × ℕ => (q.1 + b, q.2)) := by
    intro q r h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) h.2
  have hsub : (S v).image (fun q : ℕ × ℕ => (q.1 + b, q.2)) ⊆ S (v + a * b) := by
    intro q hq
    rw [Finset.mem_image] at hq
    obtain ⟨r, hr, rfl⟩ := hq
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hr ⊢
    have e1 : a * (r.1 + b) = a * r.1 + a * b := mul_add _ _ _
    have e2 : r.1 ≤ a * r.1 := by nlinarith
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega
  have hnew : (i0, j0Impl) ∈ S (v + a * b) := by
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega
  have hnot : (i0, j0Impl) ∉ (S v).image (fun q : ℕ × ℕ => (q.1 + b, q.2)) := by
    intro h
    rw [Finset.mem_image] at h
    obtain ⟨r, _, hr⟩ := h
    have := congrArg Prod.fst hr
    simp only at this
    omega
  have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ⟨(i0, j0Impl), hnew, hnot⟩)
  rw [Finset.card_image_of_injective _ hinj] at hlt
  exact hlt
/-- 按加权次数强归纳得到单项式数目的下界。 原名 w439130.v447140.w851393.w661362。-/
theorem countLowerByInduction : WeightCountLower := by
  intro a b w ha hb hab
  refine Nat.strong_induction_on w ?_
  intro w ih
  have e0 : a * b * (weightCount a b w + 1) = a * b * weightCount a b w + a * b := by ring
  by_cases hw : w < a * b
  · omega
  · push_neg at hw
    obtain ⟨v, rfl⟩ : ∃ v, w = v + a * b := ⟨w - a * b, by omega⟩
    have hpos : 0 < a * b := Nat.mul_pos ha hb
    have h1 := ih v (by omega)
    have h2 := weightCountStep a b v ha hb hab
    have h3 : a * b * (weightCount a b v + 1 + 1) ≤ a * b * (weightCount a b (v + a * b) + 1) :=
      Nat.mul_le_mul (le_refl _) (by omega)
    have h4 : a * b * (weightCount a b v + 1 + 1) = a * b * (weightCount a b v + 1) + a * b := by ring
    omega
end Arithmetic.Roth.WittDerivationOperator
end
end

/- P.M05866 → P.AbcPolynomialMethod.WeightedBinaryForms.WittVectorConstantCoeff
   直接导入 P.M53251。-/
section
noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open APF APF.PPM.WCP MvPolynomial
/-- 计算提升式的底层坐标，得到约化式的嵌入。 原名 w439130.v447140.w851393.w985668。-/
theorem baseCoordinate : BaseCoordinateLaw := by
  intro p _ Φ
  have hu : ∀ i : Fin 2, WittVector.constantCoeff (aevalId p twoDepths (PrimeClosure p) i) = X (coordIndex i 0) := fun i => by
    show (aevalId p twoDepths (PrimeClosure p) i).coeff 0 = _
    simp [aevalId, WittVector.coeff_mk, coordIndex]
  show WittVector.constantCoeff (aeval (aevalId p twoDepths (PrimeClosure p)) Φ) = lo p (reduceForm p Φ)
  induction Φ using MvPolynomial.induction_on with
  | C n => simp [lo, reduceForm]
  | add f g hf hg => simp only [map_add, reduceForm] at hf hg ⊢; rw [hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, reduceForm, aeval_X, hu] at hf ⊢
    rw [hf]
    simp [lo]
end Arithmetic.Roth.WittDerivationOperator
end
end

/- P.M06681 → P.AbcPolynomialMethod.WeightedBinaryForms.PosLtOfLtOfLe
   直接导入 P.M53251。-/
section
namespace Arithmetic.Roth.WittDerivationOperator
open MvPolynomial
section
variable {p : ℕ} [Fact p.Prime]
/-- 二元指数的权是两个分量与相应权的乘积之和。 原名 w439130.v447140.w851393.w611992。-/
private theorem binaryWeightFormula (a b : ℕ) (m : Fin 2 →₀ ℕ) :
    Finsupp.weight (Arithmetic.Roth.wt a b) m = m 0 * a + m 1 * b := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two, Arithmetic.Roth.wt]
/-- 模素数约化保留加权齐次性。 原名 w439130.v447140.w851393.w324784。-/
private theorem reduceHomogeneous {w : Fin 2 → ℕ} {d : ℕ} {Ψ : MvPolynomial (Fin 2) ℤ}
    (hΨ : IsWeightedHomogeneous w Ψ d) : (reduceForm p Ψ).IsWeightedHomogeneous w d := by
  intro m hm
  rw [reduceForm, coeff_map] at hm
  exact hΨ fun h0 => hm (by rw [h0, map_zero])
/-- 求偏导时从齐次次数中减去对应变量的权。 原名 w439130.v447140.w851393.w814287。-/
private theorem partialWeight {w : Fin 2 → ℕ} {φ : BinaryRing p} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro d hd
  rw [coeff_pderiv] at hd
  have h2 := h (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega
/-- 乘以域中的常数不改变齐次次数。 原名 w439130.v447140.w851393.w766588。-/
private theorem scaleHomogeneous {w : Fin 2 → ℕ} {φ : BinaryRing p} {n : ℕ} (c : PrimeClosure p)
    (h : φ.IsWeightedHomogeneous w n) : (C c * φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_C_mul] at hd
  exact h (right_ne_zero_of_mul hd)
/-- 两项偏导按变量及其权加权求和，等于原式乘以齐次次数。 原名 w439130.v447140.w851393.w571069。-/
private theorem weightedEuler {a b δ : ℕ} {f : BinaryRing p} (hf : f.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) δ) :
    C (a : PrimeClosure p) * (X 0 * pderiv 0 f) + C (b : PrimeClosure p) * (X 1 * pderiv 1 f) = C (δ : PrimeClosure p) * f := by
  have h := hf.sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_two, Arithmetic.Roth.wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    nsmul_eq_mul] at h
  simp only [map_natCast]
  linear_combination h
/-- 正整数小于特征时，在系数域中的像非零。 原名 w439130.v447140.w851393.w591855。-/
private theorem smallCastNonzero {n : ℕ} (h0 : 0 < n) (h : n < p) : (n : PrimeClosure p) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff (PrimeClosure p) p]
  intro hd
  have := Nat.le_of_dvd h0 hd
  omega
/-- 非零标量为单位，在整除关系中可以约去。 原名 w439130.v447140.w851393.w153238。-/
private theorem cancelScalar {c : PrimeClosure p} (hc : c ≠ 0) {π f : BinaryRing p} (h : π ∣ C c * f) : π ∣ f := by
  have e : f = C c⁻¹ * (C c * f) := by rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
  rw [e]
  exact dvd_mul_of_dvd_right h _
/-- 二元多项式环的第一个变量是素元。 原名 w439130.v447140.w851393.w315569。-/
private theorem firstVarPrime : Prime (X 0 : BinaryRing p) := by
  have h := Polynomial.prime_X (R := MvPolynomial (Fin 1) (PrimeClosure p))
  rw [← finSuccEquiv_X_zero (R := PrimeClosure p) (n := 1)] at h
  exact (MulEquiv.prime_iff (finSuccEquiv (PrimeClosure p) 1).toMulEquiv).mp h
/-- 排除共同素因子即可得到两式互素。 原名 w439130.v447140.w851393.w546866。-/
private theorem coprimeOfNoPrime {x y : BinaryRing p}
    (h : ∀ π : BinaryRing p, Prime π → π ∣ x → π ∣ y → False) : IsRelPrime x y := by
  intro d hdx hdy
  by_contra hd
  by_cases hd0Impl : d = 0
  · subst hd0Impl
    exact h _ firstVarPrime (by rw [zero_dvd_iff.1 hdx]; exact dvd_zero _)
      (by rw [zero_dvd_iff.1 hdy]; exact dvd_zero _)
  · obtain ⟨π, hπ, hPderivIdentity_3⟩ := WfDvdMonoid.exists_irreducible_factor hd hd0Impl
    exact h π (UniqueFactorizationMonoid.irreducible_iff_prime.1 hπ) (hPderivIdentity_3.trans hdx) (hPderivIdentity_3.trans hdy)
/-- 非零偏导次数下降，因此原式若整除自身偏导，该偏导必为零。 原名 w439130.v447140.w851393.w113817。-/
private theorem partialZeroOfDvd {q : BinaryRing p} (i : Fin 2) (h : q ∣ pderiv i q) : pderiv i q = 0 := by
  by_contra hd0Impl
  have hq0Impl : q ≠ 0 := by
    rintro rfl
    exact hd0Impl (by simp)
  obtain ⟨r, hr⟩ := h
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    exact hd0Impl hr
  obtain ⟨m, hm⟩ := ne_zero_iff.1 hd0Impl
  have hm1 : m i + 1 ≤ degreeOf i q := by
    rw [coeff_pderiv] at hm
    have h3 := monomial_le_degreeOf i (mem_support_iff.mpr (left_ne_zero_of_mul hm))
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at h3
    exact h3
  have hi : 0 < degreeOf i q := by omega
  have hlt : degreeOf i (pderiv i q) < degreeOf i q := by
    rw [degreeOf_lt_iff hi]
    intro m' hHmIdentity
    have h1 : (pderiv i q).coeff m' ≠ 0 := mem_support_iff.mp hHmIdentity
    rw [coeff_pderiv] at h1
    have h3 := monomial_le_degreeOf i (mem_support_iff.mpr (left_ne_zero_of_mul h1))
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at h3
    omega
  have h1 := degreeOf_mul_eq (n := i) hq0Impl hr0
  rw [← hr] at h1
  omega
/-- 无重因子且各指数低于特征时，素因子不能同时整除所有偏导。 原名 w439130.v447140.w851393.w510874。-/
private theorem noCommonGradient {f π : BinaryRing p} (hf : Squarefree f) (hlt : ∀ m ∈ f.support, ∀ i, m i < p)
    (hπ : Prime π) (h : π ∣ f) (hallImpl : ∀ i, π ∣ pderiv i f) : False := by
  obtain ⟨g, rfl⟩ := h
  have hg : ¬ π ∣ g := fun hg => hπ.not_unit (hf π (mul_dvd_mul_left π hg))
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hf.ne_zero (mul_zero π)
  have hValueNeZero := hπ.ne_zero
  have hd : ∀ i, pderiv i π = 0 := by
    intro i
    apply partialZeroOfDvd i
    have hi := hallImpl i
    simp only [Derivation.leibniz, smul_eq_mul] at hi
    have : π ∣ g * pderiv i π := (dvd_add_right (dvd_mul_right π _)).1 hi
    exact (hπ.dvd_or_dvd this).resolve_left hg
  have hexpImpl : ∀ n ∈ π.support, ∀ i, n i = 0 := by
    intro n hn i
    by_contra hni
    have hle : n i ≤ degreeOf i π := monomial_le_degreeOf i hn
    have hdegImpl : degreeOf i (π * g) = degreeOf i π + degreeOf i g := degreeOf_mul_eq hValueNeZero hg0
    have hDegreeOfIdentity_2 : degreeOf i (π * g) < p :=
      (degreeOf_lt_iff (Fact.out : p.Prime).pos).2 fun m hm => hlt m hm i
    have hc : (pderiv i π).coeff (n - Finsupp.single i 1) = 0 := by rw [hd i]; simp
    have hn' : n - Finsupp.single i 1 + Finsupp.single i 1 = n := by
      ext j
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; omega
      · omega
    rw [coeff_pderiv, hn'] at hc
    rcases mul_eq_zero.1 hc with h2 | h2
    · exact mem_support_iff.1 hn h2
    · have e : (n - Finsupp.single i 1 : Fin 2 →₀ ℕ) i + 1 = n i := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      have h3 : ((n i : ℕ) : PrimeClosure p) = 0 := by
        rw [← e]
        push_cast
        exact h2
      rw [CharP.cast_eq_zero_iff (PrimeClosure p) p] at h3
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hni) h3
      omega
  have hc : π = C (π.coeff 0) := by
    ext m
    rw [coeff_C]
    split_ifs with hm
    · subst hm; rfl
    · by_contra hc
      apply hm
      ext j
      show (0 : ℕ) = m j
      exact (hexpImpl m (mem_support_iff.2 hc) j).symm
  have h0 : π.coeff 0 ≠ 0 := fun h0 => hValueNeZero (by rw [hc, h0, map_zero])
  apply hπ.not_unit
  rw [hc]
  exact (Ne.isUnit h0).map C
/-- 一次式和另一式有共同素因子时，该一次式整除另一式。 原名 w439130.v447140.w851393.w741332。-/
private theorem commonLinearFactor {ℓ f π : BinaryRing p} (hℓ : ℓ ≠ 0)
    (hdegImpl : ℓ.totalDegree ≤ 1) (hπ : Prime π) (hDvd_5 : π ∣ ℓ) (hFDivisibility_2 : π ∣ f) : ℓ ∣ f := by
  obtain ⟨u, hu⟩ := hDvd_5
  obtain ⟨g, hg⟩ := hFDivisibility_2
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hu
    exact hℓ hu
  have coeffInProof_54 := totalDegree_mul_of_isDomain hπ.ne_zero hu0
  rw [← hu] at coeffInProof_54
  have hPderivIdentity_3 : π.totalDegree ≠ 0 := by
    intro h0
    have hc := totalDegree_eq_zero_iff_eq_C.1 h0
    have hc0 : π.coeff 0 ≠ 0 := fun h => hπ.ne_zero (by rw [hc, h, map_zero])
    apply hπ.not_unit
    rw [hc]
    exact (Ne.isUnit hc0).map C
  have hc := totalDegree_eq_zero_iff_eq_C.1 (show u.totalDegree = 0 by omega)
  have hc0 : u.coeff 0 ≠ 0 := fun h => hu0 (by rw [hc, h, map_zero])
  obtain ⟨c, hc', hcu⟩ : ∃ c, c ≠ 0 ∧ u = C c := ⟨_, hc0, hc⟩
  subst hcu
  refine ⟨C c⁻¹ * g, ?_⟩
  rw [hg, hu, mul_assoc, ← mul_assoc (C c), ← C_mul, mul_inv_cancel₀ hc', C_1, one_mul]
/-- 令第一变量等于一，得到非零且次数受控的一元切片。 原名 w439130.v447140.w851393.w051238。-/
private theorem affineSlice {f : BinaryRing p} {δ : ℕ} (hf : f.IsWeightedHomogeneous (Arithmetic.Roth.wt 1 1) δ)
    (rEqZero : f ≠ 0) : ∃ g : Polynomial (PrimeClosure p), g ≠ 0 ∧ g.natDegree ≤ δ ∧ ∀ s, g.eval s = eval ![1, s] f := by
  refine ⟨∑ m ∈ f.support, Polynomial.C (f.coeff m) * Polynomial.X ^ (m 1), ?_, ?_, ?_⟩
  · obtain ⟨m₀, hm₀⟩ := ne_zero_iff.1 rEqZero
    intro hg
    have h := congrArg (fun g => AddMonoidAlgebra.coeff g (m₀ 1)) hg
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at h
    rw [Finset.sum_eq_single m₀] at h
    · simp at h
      exact hm₀ h
    · intro m hm hNeInProof
      rw [if_neg, mul_zero]
      intro h1
      apply hNeInProof
      have e1 := hf (mem_support_iff.1 hm)
      have e2 := hf hm₀
      rw [binaryWeightFormula] at e1 e2
      exact Finsupp.ext (Fin.forall_fin_two.2 ⟨by omega, by omega⟩)
    · intro h
      exact absurd (mem_support_iff.2 hm₀) h
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have e := hf (mem_support_iff.1 hm)
    rw [binaryWeightFormula] at e
    omega
  · intro s
    rw [eval_eq', Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun m _ => by simp [Fin.prod_univ_two]
end
/-- 结合无重因子条件和次数整除关系，选取两个合适的偏导方向。 原名 w439130.v447140.w851393.w424287。-/
theorem chooseDirections (dvdMulOfDvdRight : WeightProductDvd) : GoodDirections := by
  intro p _ a b δ Φ hD hG hp
  have ha : 0 < a := hD.pos
  have hb : 0 < b := lt_of_lt_of_le hD.pos hD.le
  have hbig := hD.factorialBound
  have hiso : (reduceForm p Φ).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) δ := reduceHomogeneous hD.iso
  have hsq : Squarefree (reduceForm p Φ) := hG.1
  have hF0 : reduceForm p Φ ≠ 0 := hsq.ne_zero
  have hlt : ∀ m ∈ (reduceForm p Φ).support, ∀ i, m i < p := by
    intro m hm
    have h := hiso (mem_support_iff.1 hm)
    rw [binaryWeightFormula] at h
    have h0 : m 0 ≤ m 0 * a := le_mul_of_one_le_right (Nat.zero_le _) ha
    have h1 : m 1 ≤ m 1 * b := le_mul_of_one_le_right (Nat.zero_le _) hb
    exact Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  have hδ : (δ : PrimeClosure p) ≠ 0 := smallCastNonzero (by omega) (by omega)
  have hE := weightedEuler (p := p) hiso
  have hM : ∀ π : BinaryRing p, Prime π → π ∣ pderiv 0 (reduceForm p Φ) → π ∣ pderiv 1 (reduceForm p Φ) → False := by
    intro π hπ h0 h1
    have hF : π ∣ reduceForm p Φ := cancelScalar hδ (by
      rw [← hE]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h0 _) _)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h1 _) _))
    exact noCommonGradient hsq hlt hπ hF (Fin.forall_fin_two.2 ⟨h0, h1⟩)
  by_cases hab : a = b
  ·
    have ha1Impl : a = 1 := by
      have h := hD.isRelPrimeBind
      rw [← hab, Nat.coprime_self] at h
      exact h
    subst ha1Impl
    subst hab
    have hE1 := hE
    simp only [Nat.cast_one, map_one, one_mul] at hE1
    have hw : ∀ l m : ZMod p, (directional p l m Φ).IsWeightedHomogeneous (Arithmetic.Roth.wt 1 1) (δ - 1) := by
      intro l m
      have h0 : (pderiv 0 (reduceForm p Φ)).IsWeightedHomogeneous (Arithmetic.Roth.wt 1 1) (δ - 1) :=
        partialWeight hiso 0
      have h1 : (pderiv 1 (reduceForm p Φ)).IsWeightedHomogeneous (Arithmetic.Roth.wt 1 1) (δ - 1) :=
        partialWeight hiso 1
      unfold directional
      exact (scaleHomogeneous _ h0).add (scaleHomogeneous _ h1)
    have hgood : ∀ t : ZMod p, eval ![1, algebraMap (ZMod p) (PrimeClosure p) t] (reduceForm p Φ) ≠ 0 →
        ∀ π : BinaryRing p, Prime π → π ∣ directional p 1 t Φ → π ∣ reduceForm p Φ → False := by
      intro t logHeightLeFinrank π hπ hg hF
      obtain ⟨s, hs⟩ : ∃ s, algebraMap (ZMod p) (PrimeClosure p) t = s := ⟨_, rfl⟩
      rw [hs] at logHeightLeFinrank
      have hg' : directional p 1 t Φ = pderiv 0 (reduceForm p Φ) + C s * pderiv 1 (reduceForm p Φ) := by
        simp only [directional, map_one, one_mul, hs]
      rw [hg'] at hg
      have e : (C s * X 0 - X 1) * pderiv 1 (reduceForm p Φ) =
          X 0 * (pderiv 0 (reduceForm p Φ) + C s * pderiv 1 (reduceForm p Φ)) - C (δ : PrimeClosure p) * reduceForm p Φ := by
        linear_combination (-1 : BinaryRing p) * hE1
      have h' : π ∣ (C s * X 0 - X 1) * pderiv 1 (reduceForm p Φ) := by
        rw [e]
        exact dvd_sub (dvd_mul_of_dvd_right hg _) (dvd_mul_of_dvd_right hF _)
      rcases hπ.dvd_or_dvd h' with hl | h1
      · have hValueNonneg_25 : (C s * X 0 - X 1 : BinaryRing p) ≠ 0 := fun h => by
          simpa using congrArg (eval ![0, 1]) h
        have hHasDerivAtIdentity : (C s * X 0 - X 1 : BinaryRing p).totalDegree ≤ 1 :=
          (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp))
        obtain ⟨G, hG'⟩ := commonLinearFactor hValueNonneg_25 hHasDerivAtIdentity hπ hl hF
        apply logHeightLeFinrank
        rw [hG']
        simp
      · have h0 : π ∣ pderiv 0 (reduceForm p Φ) := by
          have := dvd_sub hg (dvd_mul_of_dvd_right h1 (C s))
          simpa using this
        exact hM π hπ h0 h1
    obtain ⟨g, hg0, hNatDegreeMapOfLeadingCoeffNeZero, hElimIdentity_17⟩ := affineSlice hiso hF0
    haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    classical
    let good : ZMod p → Prop := fun t => ∀ π : BinaryRing p, Prime π → π ∣ directional p 1 t Φ → π ∣ reduceForm p Φ → False
    have hUnivGtGood : (Finset.univ.filter fun t => ¬ good t).card ≤ δ := by
      have hsub : (Finset.univ.filter fun t => ¬ good t).image (algebraMap (ZMod p) (PrimeClosure p)) ⊆
          g.roots.toFinset := by
        intro s hs
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
        have ht' : ¬ good t := (Finset.mem_filter.1 ht).2
        have hz : eval ![1, algebraMap (ZMod p) (PrimeClosure p) t] (reduceForm p Φ) = 0 := by
          by_contra h
          exact ht' (hgood t h)
        refine Multiset.mem_toFinset.2 ((Polynomial.mem_roots hg0).2 ?_)
        show g.eval _ = 0
        rw [hElimIdentity_17]
        exact hz
      calc _ = ((Finset.univ.filter fun t => ¬ good t).image (algebraMap (ZMod p) (PrimeClosure p))).card :=
            (Finset.card_image_of_injective _ (algebraMap (ZMod p) (PrimeClosure p)).injective).symm
        _ ≤ g.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ Multiset.card g.roots := Multiset.toFinset_card_le _
        _ ≤ g.natDegree := Polynomial.card_roots' g
        _ ≤ δ := hNatDegreeMapOfLeadingCoeffNeZero
    have hcard : 1 < (Finset.univ \ Finset.univ.filter fun t => ¬ good t).card := by
      rw [Finset.card_univ_diff, ZMod.card]
      omega
    have hmem : ∀ t ∈ (Finset.univ \ Finset.univ.filter fun t => ¬ good t), good t := by
      intro t ht
      by_contra h
      exact (Finset.mem_sdiff.1 ht).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    obtain ⟨t₁, ht₁, t₂, ht₂, hNeInProof⟩ := Finset.one_lt_card.1 hcard
    refine ⟨1, t₁, 1, t₂, δ - 1, δ - 1, by omega, by omega, coprimeOfNoPrime (hmem t₁ ht₁),
      Or.inl rfl, hw 1 t₁, coprimeOfNoPrime (hmem t₂ ht₂), Or.inl rfl, hw 1 t₂,
      coprimeOfNoPrime fun π hπ h₁ h₂ => ?_⟩
    have mDifferentiableAt : ∀ t : ZMod p, directional p 1 t Φ =
        pderiv 0 (reduceForm p Φ) + C (algebraMap (ZMod p) (PrimeClosure p) t) * pderiv 1 (reduceForm p Φ) := by
      intro t
      simp only [directional, map_one, one_mul]
    rw [mDifferentiableAt] at h₁ h₂
    have hd : algebraMap (ZMod p) (PrimeClosure p) t₁ - algebraMap (ZMod p) (PrimeClosure p) t₂ ≠ 0 :=
      sub_ne_zero.2 fun h => hNeInProof ((algebraMap (ZMod p) (PrimeClosure p)).injective h)
    have h1 : π ∣ pderiv 1 (reduceForm p Φ) := cancelScalar hd (by
      have := dvd_sub h₁ h₂
      rw [map_sub, sub_mul]
      convert this using 1
      ring)
    have h0 : π ∣ pderiv 0 (reduceForm p Φ) := by
      have := dvd_sub h₁ (dvd_mul_of_dvd_right h1 (C (algebraMap (ZMod p) (PrimeClosure p) t₁)))
      simpa using this
    exact hM π hπ h0 h1
  ·
    have hnot : ¬ (a = 1 ∧ b = 1) := fun h => hab (h.1.trans h.2.symm)
    obtain ⟨hClosedBallMembership, hX1⟩ := hG.2.resolve_left hnot
    have haK : (a : PrimeClosure p) ≠ 0 := smallCastNonzero ha (by omega)
    have hValueEqZero_18 : (b : PrimeClosure p) ≠ 0 := smallCastNonzero hb (by omega)
    have hrel0 : IsRelPrime (pderiv 0 (reduceForm p Φ)) (reduceForm p Φ) := by
      refine coprimeOfNoPrime fun π hπ h0 hF => ?_
      have e : C (b : PrimeClosure p) * (X 1 * pderiv 1 (reduceForm p Φ)) =
          C (δ : PrimeClosure p) * reduceForm p Φ - C (a : PrimeClosure p) * (X 0 * pderiv 0 (reduceForm p Φ)) := by
        linear_combination hE
      have h' : π ∣ X 1 * pderiv 1 (reduceForm p Φ) := cancelScalar hValueEqZero_18 (by
        rw [e]
        exact dvd_sub (dvd_mul_of_dvd_right hF _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h0 _) _))
      rcases hπ.dvd_or_dvd h' with hx | hx
      · refine hX1 (commonLinearFactor (fun h => ?_) (totalDegree_X 1).le hπ hx hF)
        simpa using congrArg (eval ![0, 1]) h
      · exact hM π hπ h0 hx
    have hRelEqRelBound : IsRelPrime (pderiv 1 (reduceForm p Φ)) (reduceForm p Φ) := by
      refine coprimeOfNoPrime fun π hπ h1 hF => ?_
      have e : C (a : PrimeClosure p) * (X 0 * pderiv 0 (reduceForm p Φ)) =
          C (δ : PrimeClosure p) * reduceForm p Φ - C (b : PrimeClosure p) * (X 1 * pderiv 1 (reduceForm p Φ)) := by
        linear_combination hE
      have h' : π ∣ X 0 * pderiv 0 (reduceForm p Φ) := cancelScalar haK (by
        rw [e]
        exact dvd_sub (dvd_mul_of_dvd_right hF _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h1 _) _))
      rcases hπ.dvd_or_dvd h' with hx | hx
      · refine hClosedBallMembership (commonLinearFactor (fun h => ?_) (totalDegree_X 0).le hπ hx hF)
        simpa using congrArg (eval ![1, 0]) h
      · exact hM π hπ hx h1
    have hPderivIdentity_7 : directional p 1 0 Φ = pderiv 0 (reduceForm p Φ) := by
      simp only [directional, map_one, map_zero, one_mul, zero_mul, add_zero]
    have hPderivIdentity_10 : directional p 0 1 Φ = pderiv 1 (reduceForm p Φ) := by
      simp only [directional, map_one, map_zero, one_mul, zero_mul, zero_add]
    refine ⟨1, 0, 0, 1, δ - a, δ - b, by omega, by omega, ?_, Or.inr (by simp), ?_, ?_, Or.inr (by simp),
      ?_, ?_⟩
    · rw [hPderivIdentity_7]; exact hrel0
    · rw [hPderivIdentity_7]; exact partialWeight hiso 0
    · rw [hPderivIdentity_10]; exact hRelEqRelBound
    · rw [hPderivIdentity_10]; exact partialWeight hiso 1
    · rw [hPderivIdentity_7, hPderivIdentity_10]
      exact coprimeOfNoPrime hM
end Arithmetic.Roth.WittDerivationOperator
end

/- P.M08227 → P.AbcPolynomialMethod.WeightedBinaryForms.CharPCharPOfInjectiveAlgebraMap
   直接导入 P.M53251、P.M44118。-/
section
noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open APF APF.PPM.WCP MvPolynomial
section Weights
variable {k : Type*} [CommRing k] {w : Fin 2 → ℕ}
/-- 用次数等式改写齐次性条件。 原名 w439130.v447140.w851393.w370928。-/
private theorem transportWeight {φ : MvPolynomial (Fin 2) k} {n n' : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (e : n = n') : φ.IsWeightedHomogeneous w n' := e ▸ h
/-- 零多项式属于每个加权齐次分量。 原名 w439130.v447140.w851393.w138917。-/
private theorem zeroHomogeneous {φ : MvPolynomial (Fin 2) k} (hφ : φ = 0) (n : ℕ) :
    φ.IsWeightedHomogeneous w n := by
  subst hφ
  intro d hd
  simp at hd
/-- 同次加权齐次式的有限和仍属该分量。 原名 w439130.v447140.w851393.w706588。-/
private theorem sumHomogeneous {ι : Type*} (s : Finset ι) (φ : ι → MvPolynomial (Fin 2) k)
    {n : ℕ} (h : ∀ i ∈ s, (φ i).IsWeightedHomogeneous w n) : (∑ i ∈ s, φ i).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.sum_mem _ fun i hi => (mem_weightedHomogeneousSubmodule k w n (φ i)).2 (h i hi))
/-- 两个同次齐次式相减保持加权齐次性。 原名 w439130.v447140.w851393.w860570。-/
private theorem subHomogeneous {φ ψ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous w n) (hψ : ψ.IsWeightedHomogeneous w n) :
    (φ - ψ).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule k w n φ).2 hφ)
      ((mem_weightedHomogeneousSubmodule k w n ψ).2 hψ))
/-- 取负不改变加权齐次次数。 原名 w439130.v447140.w851393.w726848。-/
private theorem negHomogeneous {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous w n) : (-φ).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.neg_mem _ ((mem_weightedHomogeneousSubmodule k w n φ).2 hφ))
/-- 乘以常系数保留指定的加权次数。 原名 w439130.v447140.w851393.w925668。-/
private theorem constantHomogeneous {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (r : k) : (C r * φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_C_mul] at hd
  exact h (right_ne_zero_of_mul hd)
/-- 对系数施加环同态不改变指定的齐次次数。 原名 w439130.v447140.w851393.w696572。-/
private theorem mapHomogeneous {k' : Type*} [CommRing k'] (f : k →+* k')
    {φ : MvPolynomial (Fin 2) k} {n : ℕ} (h : φ.IsWeightedHomogeneous w n) :
    (map f φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_map] at hd
  exact h fun h0 => hd (by rw [h0, map_zero])
/-- 对齐次式求偏导时，次数减去所选变量的权。 原名 w439130.v447140.w851393.w468011。-/
private theorem differentiateHomogeneous {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro d hd
  rw [coeff_pderiv] at hd
  have h2 := h (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega
/-- 把各变量换成 q 次幂，齐次次数扩大 q 倍。 原名 w439130.v447140.w851393.w814171。-/
private theorem expandHomogeneous (q : ℕ) {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) : (expand q φ).IsWeightedHomogeneous w (q * n) := by
  rw [φ.as_sum, map_sum]
  refine sumHomogeneous _ _ fun d hd => ?_
  rw [expand_monomial]
  have hdn : Finsupp.weight w d = n := h (mem_support_iff.1 hd)
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [map_nsmul, hdn, smul_eq_mul]
end Weights
/-- 按两个坐标展开单项式的加权次数。 原名 w439130.v447140.w851393.w173535。-/
private theorem monomialWeight (a b : ℕ) (d : Fin 2 →₀ ℕ) :
    Finsupp.weight (Arithmetic.Roth.wt a b) d = d 0 * a + d 1 * b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two, Arithmetic.Roth.wt]
/-- 弗罗贝尼乌斯误差的齐次次数等于原次数的 p 倍。 原名 w439130.v447140.w851393.w734164。-/
private theorem errorHomogeneous (p : ℕ) {w : Fin 2 → ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {δ : ℕ}
    (h : Φ.IsWeightedHomogeneous w δ) : (frobeniusError p Φ).IsWeightedHomogeneous w (p * δ) := by
  have hD : (expand p Φ - Φ ^ p).IsWeightedHomogeneous w (p * δ) :=
    subHomogeneous (expandHomogeneous p h) (by simpa using h.pow p)
  unfold frobeniusError
  exact sumHomogeneous _ _ fun d hd =>
    isWeightedHomogeneous_monomial _ _ _ (hD (mem_support_iff.1 hd))
/-- 点二项式的两个单项式均有两权之积作为次数。 原名 w439130.v447140.w851393.w452749。-/
private theorem pointHomogeneous (a b : ℕ) (x : Fin 2 → ℤ) :
    IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (pointBinomial a b x) (a * b) := by
  have h1 : IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (C (x 1 ^ a) * X 0 ^ b : MvPolynomial (Fin 2) ℤ) (a * b) := by
    have := (isWeightedHomogeneous_C (Arithmetic.Roth.wt a b) (x 1 ^ a)).mul
      ((isWeightedHomogeneous_X ℤ (Arithmetic.Roth.wt a b) (0 : Fin 2)).pow b)
    convert this using 1
    simp [Arithmetic.Roth.wt, mul_comm]
  have h2 : IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (C (x 0 ^ b) * X 1 ^ a : MvPolynomial (Fin 2) ℤ) (a * b) := by
    have := (isWeightedHomogeneous_C (Arithmetic.Roth.wt a b) (x 0 ^ b)).mul
      ((isWeightedHomogeneous_X ℤ (Arithmetic.Roth.wt a b) (1 : Fin 2)).pow a)
    convert this using 1
    simp [Arithmetic.Roth.wt]
  rw [pointBinomial]
  exact subHomogeneous h1 h2
/-- 核对点二项式的偏导项与误差项的权相等。 原名 w439130.v447140.w851393.w143265。-/
private theorem pointDegreeBalance (p a b : ℕ) (hb : 0 < b) :
    p • b + p * (a * b) = p • ((b - 1) • a) + p * (a + b) := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [smul_eq_mul, Nat.add_sub_cancel]
  ring
/-- 同权指数对的第一分量模另一权同余，并有对应的商关系。 原名 w439130.v447140.w851393.w661509。-/
private theorem exponentCongruence {a b m0 m1 n0 n1 : ℕ} (hb : 0 < b) (hab : Nat.Coprime a b)
    (e : m0 * a + m1 * b = n0 * a + n1 * b) :
    m0 % b = n0 % b ∧ m1 + a * (m0 / b) = n1 + a * (n0 / b) := by
  have hmodImpl : m0 % b = n0 % b := by
    have h1 : a * m0 % b = a * n0 % b := by
      have : (m0 * a + m1 * b) % b = (n0 * a + n1 * b) % b := by rw [e]
      rwa [mul_comm m0, mul_comm n0, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at this
    exact Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hab) h1
  refine ⟨hmodImpl, Nat.eq_of_mul_eq_mul_left hb ?_⟩
  have h1 := Nat.mod_add_div m0 b
  have h2 := Nat.mod_add_div n0 b
  rw [← h1, ← h2, hmodImpl] at e
  nlinarith [e]
/-- 将二元单项式拆成常系数与两变量幂的乘积。 原名 w439130.v447140.w851393.w762310。-/
private theorem splitBinaryMonomial {R : Type*} [CommSemiring R] (m : Fin 2 →₀ ℕ) (c : R) :
    monomial m c = C c * X 0 ^ m 0 * X 1 ^ m 1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, mul_assoc]
/-- 齐次式在给定点为零时，点二项式整除该齐次式。 原名 w439130.v447140.w851393.w995220。-/
private theorem pointFactor {K : Type*} [Field K] {a b N : ℕ} (hb : 0 < b) (hab : Nat.Coprime a b)
    (z : Fin 2 → K) (h0 : z 0 ≠ 0) (h1 : z 1 ≠ 0) {f : MvPolynomial (Fin 2) K}
    (hf : f.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) N) (hz : eval z f = 0) :
    C (z 1 ^ a) * X 0 ^ b - C (z 0 ^ b) * X 1 ^ a ∣ f := by
  set lam : K := z 0 ^ b / z 1 ^ a with hlam
  have hza : z 1 ^ a ≠ 0 := pow_ne_zero _ h1
  have hl : C (z 1 ^ a) * X 0 ^ b - C (z 0 ^ b) * X 1 ^ a =
      C (z 1 ^ a) * (X 0 ^ b - C lam * X 1 ^ a : MvPolynomial (Fin 2) K) := by
    rw [mul_sub, ← mul_assoc, ← C_mul, hlam, mul_div_cancel₀ _ hza]
  rw [hl, (IsUnit.map C (Ne.isUnit hza)).mul_left_dvd]
  set h' : MvPolynomial (Fin 2) K := X 0 ^ b - C lam * X 1 ^ a with hh'
  by_cases rEqZero : f = 0
  · rw [rEqZero]; exact dvd_zero _
  obtain ⟨m₀, hm₀⟩ : f.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 fun h => rEqZero (support_eq_empty.1 h)
  let T : (Fin 2 →₀ ℕ) → MvPolynomial (Fin 2) K := fun m =>
    C (f.coeff m * lam ^ (m 0 / b)) * (X 0 ^ (m₀ 0 % b) * X 1 ^ (m₀ 1 + a * (m₀ 0 / b)))
  have hw : ∀ m ∈ f.support, m 0 * a + m 1 * b = m₀ 0 * a + m₀ 1 * b := fun m hm => by
    rw [← monomialWeight, ← monomialWeight, hf (mem_support_iff.1 hm), hf (mem_support_iff.1 hm₀)]
  have hstepImpl : ∀ m ∈ f.support, h' ∣ monomial m (f.coeff m) - T m := by
    intro m hm
    obtain ⟨e1, e2⟩ := exponentCongruence hb hab (hw m hm)
    have e : (X 0 ^ m 0 : MvPolynomial (Fin 2) K) = X 0 ^ (m 0 % b) * (X 0 ^ b) ^ (m 0 / b) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    have key : monomial m (f.coeff m) - T m = C (f.coeff m) * X 0 ^ (m 0 % b) * X 1 ^ m 1 *
        ((X 0 ^ b) ^ (m 0 / b) - (C lam * X 1 ^ a) ^ (m 0 / b)) := by
      simp only [T, ← e1, ← e2]
      rw [splitBinaryMonomial, e, map_mul, map_pow]
      ring
    rw [key]
    exact Dvd.dvd.mul_left (sub_dvd_pow_sub_pow _ _ _) _
  set κ : K := ∑ m ∈ f.support, f.coeff m * lam ^ (m 0 / b)
  have hsum : h' ∣ f - C κ * (X 0 ^ (m₀ 0 % b) * X 1 ^ (m₀ 1 + a * (m₀ 0 / b))) := by
    have hT : C κ * (X 0 ^ (m₀ 0 % b) * X 1 ^ (m₀ 1 + a * (m₀ 0 / b))) = ∑ m ∈ f.support, T m := by
      simp only [T, κ, map_sum, Finset.sum_mul]
    rw [show f - C κ * (X 0 ^ (m₀ 0 % b) * X 1 ^ (m₀ 1 + a * (m₀ 0 / b))) =
        ∑ m ∈ f.support, (monomial m (f.coeff m) - T m) by
      rw [hT, Finset.sum_sub_distrib, support_sum_monomial_coeff]]
    exact Finset.dvd_sum hstepImpl
  have houseInProof_9 : eval z h' = 0 := by
    simp only [hh', map_sub, map_mul, map_pow, eval_X, eval_C, hlam, div_mul_cancel₀ _ hza, sub_self]
  obtain ⟨t, ht⟩ := hsum
  have logHeightLeFinrank := congrArg (eval z) ht
  simp only [map_sub, map_mul, map_pow, hz, houseInProof_9, zero_mul, zero_sub, neg_eq_zero, eval_C, eval_X] at logHeightLeFinrank
  have hκ : κ = 0 := by
    rcases mul_eq_zero.1 logHeightLeFinrank with h | h
    · exact h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd (pow_eq_zero_iff'.1 h).1 h0
      · exact absurd (pow_eq_zero_iff'.1 h).1 h1
  rw [hκ, C_0, zero_mul, sub_zero] at ht
  exact ⟨t, ht⟩
/-- 除式不含第一变量因子时，可约去被除式中的该变量幂。 原名 w439130.v447140.w851393.w444727。-/
private theorem cancelFirstPower {K : Type*} [Field K] {h y : MvPolynomial (Fin 2) K}
    (hX : ¬ X 0 ∣ h) : ∀ e : ℕ, h ∣ X 0 ^ e * y → h ∣ y
  | 0, hd => by simpa using hd
  | e + 1, ⟨t, ht⟩ => by
    have hp : Prime (X 0 : MvPolynomial (Fin 2) K) := by
      have hq := Polynomial.prime_X (R := MvPolynomial (Fin 1) K)
      rw [← finSuccEquiv_X_zero (R := K) (n := 1)] at hq
      exact (MulEquiv.prime_iff (finSuccEquiv K 1).toMulEquiv).mp hq
    have hRangeNotMem : X 0 ∣ h * t := ⟨X 0 ^ e * y, by rw [← ht]; ring⟩
    obtain ⟨t', rfl⟩ := (hp.dvd_or_dvd hRangeNotMem).resolve_left hX
    refine cancelFirstPower hX e ⟨t', mul_left_cancel₀ hp.ne_zero ?_⟩
    linear_combination ht
/-- 清除斜率的幂后，用原系数求出一次式展开的常数项。 原名 w439130.v447140.w851393.w064735。-/
private theorem shiftedConstant {R : Type*} [CommRing R] [IsDomain R] (u v : R) (hu : u ≠ 0)
    (F : Polynomial R) (n : ℕ) (c : ℕ → R)
    (hF : F = ∑ j ∈ Finset.range (n + 1), Polynomial.C (c j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j) :
    u ^ F.natDegree * c 0 =
      ∑ k ∈ Finset.range (F.natDegree + 1), F.coeff k * (-v) ^ k * u ^ (F.natDegree - k) := by
  have hφ : Function.Injective (algebraMap R (FractionRing R)) := IsFractionRing.injective R (FractionRing R)
  set φ := algebraMap R (FractionRing R)
  have hu' : φ u ≠ 0 := (map_ne_zero_iff _ hφ).2 hu
  set t : FractionRing R := -(φ v) / φ u with htdef
  have ht : t * φ u = -(φ v) := div_mul_cancel₀ _ hu'
  have hom : Polynomial.eval₂ φ t (Polynomial.C u * Polynomial.X + Polynomial.C v) = 0 := by
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
    rw [mul_comm, ht]; ring
  have h1 : Polynomial.eval₂ φ t F = φ (c 0) := by
    rw [hF, Polynomial.eval₂_finsetSum, Finset.sum_range_succ']
    simp [Polynomial.eval₂_mul, Polynomial.eval₂_pow, hom]
  have h2 : Polynomial.eval₂ φ t F = ∑ k ∈ Finset.range (F.natDegree + 1), φ (F.coeff k) * t ^ k :=
    Polynomial.eval₂_eq_sum_range _ _
  apply hφ
  rw [map_mul, map_pow, ← h1, h2, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ F.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hpowImpl : φ u ^ F.natDegree = φ u ^ (F.natDegree - k) * φ u ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk']
  simp only [map_mul, map_pow, map_neg]
  rw [hpowImpl, ← ht]
  ring
section isWeightedHomogeneous_56
variable {p : ℕ} [Fact p.Prime]
/-- 清除分母后的常数项有由系数权和斜率权确定的齐次次数。 原名 w439130.v447140.w851393.w804828。-/
private theorem shiftedSumWeight {a b E N isUnitInProof : ℕ} {u v : BinaryRing p} {Q : AuxPoly p} (hQ : WeightedCoeffs p a b E Q)
    (hu : u.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) isUnitInProof)
    (hvAux : v.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (isUnitInProof + p * (a + b))) :
    (∑ k ∈ Finset.range (N + 1), Q.coeff k * (-v) ^ k * u ^ (N - k)).IsWeightedHomogeneous
      (Arithmetic.Roth.wt a b) (E + N * isUnitInProof) := by
  refine sumHomogeneous _ _ fun k hk => ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  by_cases hE : p * (a + b) * k ≤ E
  swap
  · exact zeroHomogeneous (by rw [(hQ k).2 (not_le.mp hE)]; simp) _
  refine transportWeight
    (((hQ k).1.mul ((negHomogeneous hvAux).pow k)).mul (hu.pow (N - k))) ?_
  simp only [smul_eq_mul]
  have h1 : k * isUnitInProof ≤ N * isUnitInProof := Nat.mul_le_mul_right isUnitInProof hkN
  zify [hE, hkN, h1]
  ring
/-- 迭代第一偏导仍得到加权齐次式。 原名 w439130.v447140.w851393.w229196。-/
private theorem iteratedPartialWeight {w : Fin 2 → ℕ} (n : ℕ) :
    ∀ {φ : BinaryRing p} {e : ℕ}, φ.IsWeightedHomogeneous w e →
      ∃ e', ((⇑(pderiv 0 : Derivation (PrimeClosure p) (BinaryRing p) (BinaryRing p)))^[n] φ).IsWeightedHomogeneous w e' := by
  induction n with
  | zero => exact fun h => ⟨_, h⟩
  | succ n ih =>
    intro φ e h
    rw [Function.iterate_succ_apply]
    exact ih (differentiateHomogeneous h 0)
/-- 对带 m 重因子的乘积求 m 次偏导，模该因子仅余阶乘主项。 原名 w439130.v447140.w851393.w585901。-/
private theorem partialFactorial (h : BinaryRing p) : ∀ (m : ℕ) (F : BinaryRing p),
    h ∣ (⇑(pderiv 0 : Derivation (PrimeClosure p) (BinaryRing p) (BinaryRing p)))^[m] (h ^ m * F) -
      (m.factorial : BinaryRing p) * pderiv 0 h ^ m * F
  | 0, F => by simp
  | m + 1, F => by
    have key : pderiv 0 (h ^ (m + 1) * F) =
        h ^ m * (((m + 1 : ℕ) : BinaryRing p) * pderiv 0 h * F + h * pderiv 0 F) := by
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
      ring
    rw [Function.iterate_succ_apply, key]
    have ih := partialFactorial h m (((m + 1 : ℕ) : BinaryRing p) * pderiv 0 h * F + h * pderiv 0 F)
    have e : (⇑(pderiv 0 : Derivation (PrimeClosure p) (BinaryRing p) (BinaryRing p)))^[m]
          (h ^ m * (((m + 1 : ℕ) : BinaryRing p) * pderiv 0 h * F + h * pderiv 0 F)) -
        ((m + 1).factorial : BinaryRing p) * pderiv 0 h ^ (m + 1) * F =
        ((⇑(pderiv 0 : Derivation (PrimeClosure p) (BinaryRing p) (BinaryRing p)))^[m]
          (h ^ m * (((m + 1 : ℕ) : BinaryRing p) * pderiv 0 h * F + h * pderiv 0 F)) -
          (m.factorial : BinaryRing p) * pderiv 0 h ^ m * (((m + 1 : ℕ) : BinaryRing p) * pderiv 0 h * F + h * pderiv 0 F)) +
        h * ((m.factorial : BinaryRing p) * pderiv 0 h ^ m * pderiv 0 F) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [e]
    exact dvd_add ih (dvd_mul_right _ _)
/-- 扭曲导数作用在常多项式上等于对其系数取第一偏导。 原名 w439130.v447140.w851393.w751648。-/
private theorem twistConstant (b : ℕ) (f : BinaryRing p) : twistedDeriv p b (Polynomial.C f) = Polynomial.C (pderiv 0 f) := by
  rw [twistedDeriv, Polynomial.sum_C_index (by simp), Polynomial.derivative_C, mul_zero, sub_zero,
    Polynomial.monomial_zero_left]
/-- 在常多项式上迭代扭曲导数，对应系数的迭代偏导。 原名 w439130.v447140.w851393.w303361。-/
private theorem twistConstantIterate (b n : ℕ) (f : BinaryRing p) :
    (twistedDeriv p b)^[n] (Polynomial.C f) =
      Polynomial.C ((⇑(pderiv 0 : Derivation (PrimeClosure p) (BinaryRing p) (BinaryRing p)))^[n] f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, twistConstant, ih]
/-- 由加法法则推出迭代扭曲导数分配于加法。 原名 w439130.v447140.w851393.w648932。-/
private theorem twistIterateAdd (isWeightedHomogeneous_35 : DerivationRules) (b n : ℕ) (f g : AuxPoly p) :
    (twistedDeriv p b)^[n] (f + g) = (twistedDeriv p b)^[n] f + (twistedDeriv p b)^[n] g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      (isWeightedHomogeneous_35 p 0 b 0 f g).2.2.2, ih]
/-- 对两个生成元的组合求导后，所需因子幂至多降低一阶。 原名 w439130.v447140.w851393.w574643。-/
private theorem twistIdealStep (isWeightedHomogeneous_35 : DerivationRules) (b m : ℕ) (h r : BinaryRing p) (om : AuxPoly p)
    (hom : twistedDeriv p b om = Polynomial.C (h ^ (p - 1) * r)) (hm : m + 1 ≤ p) (f : AuxPoly p)
    (hf : ∃ A B : AuxPoly p, f = Polynomial.C (h ^ (m + 1)) * A + om * B) :
    ∃ A B : AuxPoly p, twistedDeriv p b f = Polynomial.C (h ^ m) * A + om * B := by
  obtain ⟨A, B, rfl⟩ := hf
  have hmul : ∀ f g : AuxPoly p, twistedDeriv p b (f * g) = twistedDeriv p b f * g + f * twistedDeriv p b g :=
    fun f g => (isWeightedHomogeneous_35 p 0 b 0 f g).2.2.1
  have haddImpl : ∀ f g : AuxPoly p, twistedDeriv p b (f + g) = twistedDeriv p b f + twistedDeriv p b g :=
    fun f g => (isWeightedHomogeneous_35 p 0 b 0 f g).2.2.2
  obtain ⟨t, ht⟩ : ∃ t, p - 1 = m + t := ⟨p - 1 - m, by omega⟩
  refine ⟨Polynomial.C (((m + 1 : ℕ) : BinaryRing p) * pderiv 0 h) * A + Polynomial.C h * twistedDeriv p b A +
      Polynomial.C (h ^ t * r) * B, twistedDeriv p b B, ?_⟩
  rw [haddImpl, hmul, hmul, twistConstant, hom, ht, Derivation.leibniz_pow]
  simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, map_mul, map_pow, map_natCast, pow_add]
  ring
/-- 迭代扭曲导数时逐步累加因子幂的损失。 原名 w439130.v447140.w851393.w884024。-/
private theorem twistIdealIterate (isWeightedHomogeneous_35 : DerivationRules) (b : ℕ) (h r : BinaryRing p) (om : AuxPoly p)
    (hom : twistedDeriv p b om = Polynomial.C (h ^ (p - 1) * r)) (n : ℕ) :
    ∀ (m : ℕ), m + n ≤ p → ∀ f : AuxPoly p, (∃ A B : AuxPoly p, f = Polynomial.C (h ^ (m + n)) * A + om * B) →
      ∃ A B : AuxPoly p, (twistedDeriv p b)^[n] f = Polynomial.C (h ^ m) * A + om * B := by
  induction n with
  | zero => exact fun m _ f hf => hf
  | succ n ih =>
    intro m hmn f hf
    rw [Function.iterate_succ_apply]
    refine ih m (by omega) _ (twistIdealStep isWeightedHomogeneous_35 b (m + n) h r om hom (by omega) f ?_)
    rwa [show m + n + 1 = m + (n + 1) by omega]
/-- 两个生成元的像均为零时，它们的任意组合也映为零。 原名 w439130.v447140.w851393.w059421。-/
private theorem evalIdealZero (ε : AuxPoly p →+* PrimeClosure p) (z : Fin 2 → PrimeClosure p) (h : BinaryRing p) (om : AuxPoly p)
    (polynomialInProof_120 : ∀ f, ε (Polynomial.C f) = eval z f) (hh : eval z h = 0) (hom : ε om = 0) (m : ℕ) (f : AuxPoly p)
    (hf : ∃ A B : AuxPoly p, f = Polynomial.C (h ^ (m + 1)) * A + om * B) : ε f = 0 := by
  obtain ⟨A, B, rfl⟩ := hf
  rw [map_add, map_mul, map_mul, polynomialInProof_120, hom, map_pow, hh]
  simp
/-- 低阶导数求值均为零时，求乘积的首个可能非零的导数值。 原名 w439130.v447140.w851393.w598665。-/
private theorem leadingProductEval (isWeightedHomogeneous_35 : DerivationRules) (b : ℕ) (ε : AuxPoly p →+* PrimeClosure p) (z : Fin 2 → PrimeClosure p)
    (polynomialInProof_120 : ∀ f, ε (Polynomial.C f) = eval z f) :
    ∀ (m : ℕ) (c : BinaryRing p) (Q : AuxPoly p), (∀ j < m, ε ((twistedDeriv p b)^[j] Q) = 0) →
      ε ((twistedDeriv p b)^[m] (Polynomial.C c * Q)) = eval z c * ε ((twistedDeriv p b)^[m] Q)
  | 0, c, Q, _ => by simp [polynomialInProof_120]
  | m + 1, c, Q, hQ => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, (isWeightedHomogeneous_35 p 0 b 0 _ _).2.2.1, twistConstant,
      twistIterateAdd isWeightedHomogeneous_35, map_add,
      leadingProductEval isWeightedHomogeneous_35 b ε z polynomialInProof_120 m _ Q (fun j hj => hQ j (by omega)),
      leadingProductEval isWeightedHomogeneous_35 b ε z polynomialInProof_120 m c (twistedDeriv p b Q)
        (fun j hj => by rw [← Function.iterate_succ_apply]; exact hQ (j + 1) (by omega)),
      hQ m (by omega), mul_zero, zero_add]
/-- 整系数多项式的代入与环同态作用相容。 原名 w439130.v447140.w851393.w306758。-/
private theorem mapIntegerEval {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (g : Fin 2 → A)
    (Ψ : MvPolynomial (Fin 2) ℤ) : f (aeval g Ψ) = aeval (fun i => f (g i)) Ψ := by
  induction Ψ using MvPolynomial.induction_on
  · simp
  · simp_all
  · simp_all
/-- 整数点求值再映入目标环，等于以坐标的像代入。 原名 w439130.v447140.w851393.w295844。-/
private theorem castIntegerEval {B : Type*} [CommRing B] (x : Fin 2 → ℤ) (Ψ : MvPolynomial (Fin 2) ℤ) :
    ((eval x Ψ : ℤ) : B) = aeval (fun i => (x i : B)) Ψ := by
  induction Ψ using MvPolynomial.induction_on
  · simp
  · simp_all
  · simp_all
/-- 在整数点求提升式的坐标值，等于对整数求值结果取相应向量坐标。 原名 w439130.v447140.w851393.w987903。-/
private theorem pointWittCoord (x : Fin 2 → ℤ) (Ψ : MvPolynomial (Fin 2) ℤ) (j : ℕ) (hj : j < 2) :
    ev (PrimeClosure p) twoDepths (wittVec2 p (PrimeClosure p) x) ((liftBinaryForm p Ψ).coeff j) =
      ((eval x Ψ : ℤ) : WittVector p (PrimeClosure p)).coeff j := by
  have h1 : ev (PrimeClosure p) twoDepths (wittVec2 p (PrimeClosure p) x) ((liftBinaryForm p Ψ).coeff j) =
      (WittVector.map (ev (PrimeClosure p) twoDepths (wittVec2 p (PrimeClosure p) x) : psIdl (PrimeClosure p) twoDepths →+* PrimeClosure p) (liftBinaryForm p Ψ)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  have h2 : WittVector.truncate 2
      (WittVector.map (ev (PrimeClosure p) twoDepths (wittVec2 p (PrimeClosure p) x) : psIdl (PrimeClosure p) twoDepths →+* PrimeClosure p) (liftBinaryForm p Ψ)) =
      WittVector.truncate 2 ((eval x Ψ : ℤ) : WittVector p (PrimeClosure p)) := by
    rw [liftBinaryForm, mapIntegerEval, castIntegerEval, mapIntegerEval, mapIntegerEval]
    congr 2
    funext i
    exact wittVecE2 (K := PrimeClosure p) (dep := twoDepths) (wittVec2 p (PrimeClosure p) x) i
  rw [h1, ← WittVector.coeff_truncate _ (⟨j, hj⟩ : Fin 2), h2, WittVector.coeff_truncate]
end isWeightedHomogeneous_56
set_option maxHeartbeats 520000 in
/-- 用阶乘主项和互素条件证明恰好达到阶数时的导数值非零。 原名 w439130.v447140.w851393.w008713。-/
theorem exactOrderEvaluation (isWeightedHomogeneous_42 : EvalConstantLaw) (isWeightedHomogeneous_43 : LiftLinearLaw) (isWeightedHomogeneous_37 : BaseCoordinateLaw) (isWeightedHomogeneous_35 : DerivationRules) (isWeightedHomogeneous_40 : LinearDerivativeLaw)
    (primeCondition_29 : OrderDerivative) : ExactOrderNonzero := by
  intro p _ a b E i x Q ha hb hab hMulEqLtOfLeOfLt hx hQ hip hind hnot
  have : CharP (PrimeClosure p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeClosure p)).injective p
  have hp : p.Prime := Fact.out
  have hValueEqZero_18 : (b : PrimeClosure p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (PrimeClosure p) p]
    intro hdvd
    have h1 := Nat.le_of_dvd hb hdvd
    have h2 := Nat.le_mul_of_pos_left b ha
    omega
  have hToNNRealEqBy_5 : ((x 0 : ℤ) : PrimeClosure p) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff (PrimeClosure p) p]
    exact fun h => hx (h.mul_right (x 1))
  have hIsWeightedHomogeneous : ((x 1 : ℤ) : PrimeClosure p) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff (PrimeClosure p) p]
    exact fun h => hx (h.mul_left (x 0))
  have hMvPolynomialIdentity_71 : reduceForm p (pointBinomial a b x) =
      C (((x 1 : ℤ) : PrimeClosure p) ^ a) * X 0 ^ b - C (((x 0 : ℤ) : PrimeClosure p) ^ b) * X 1 ^ a := by
    simp [reduceForm, pointBinomial]
  have hpd : pderiv 0 (reduceForm p (pointBinomial a b x)) = C ((b : PrimeClosure p) * ((x 1 : ℤ) : PrimeClosure p) ^ a) * X 0 ^ (b - 1) := by
    rw [hMvPolynomialIdentity_71, map_sub, pderiv_C_mul, pderiv_C_mul, Derivation.leibniz_pow, Derivation.leibniz_pow,
      pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp only [smul_zero, mul_zero, sub_zero, nsmul_eq_mul, smul_eq_mul, mul_one, map_mul, map_natCast]
    ring
  have hc : (b : PrimeClosure p) * ((x 1 : ℤ) : PrimeClosure p) ^ a ≠ 0 := mul_ne_zero hValueEqZero_18 (pow_ne_zero _ hIsWeightedHomogeneous)
  have hX : ¬ (X 0 : BinaryRing p) ∣ reduceForm p (pointBinomial a b x) := by
    rintro ⟨e, he⟩
    have h := congrArg (eval (![0, 1] : Fin 2 → PrimeClosure p)) he
    rw [hMvPolynomialIdentity_71] at h
    simp [zero_pow hb.ne', hToNNRealEqBy_5] at h
  obtain ⟨z, hz⟩ : ∃ z : Fin 2 → PrimeClosure p, z = fun j => ((x j : ℤ) : PrimeClosure p) := ⟨_, rfl⟩
  have hMvPolynomialEqPow : reduceForm p (pointBinomial a b x) = C (z 1 ^ a) * X 0 ^ b - C (z 0 ^ b) * X 1 ^ a := by
    rw [hMvPolynomialIdentity_71, hz]
  obtain ⟨ε, hε⟩ : ∃ ε : AuxPoly p →+* PrimeClosure p, ∀ f, evalAux p a b x f = ε f :=
    ⟨(ev (PrimeClosure p) twoDepths (wittVec2 p (PrimeClosure p) x) : psIdl (PrimeClosure p) twoDepths →+* PrimeClosure p).comp (liftAux p a b), fun _ => rfl⟩
  have polynomialInProof_120 : ∀ f, ε (Polynomial.C f) = eval z f := fun f => by
    rw [← hε, hz]; exact isWeightedHomogeneous_42 p a b x f
  have houseInProof_9 : eval z (reduceForm p (pointBinomial a b x)) = 0 := by
    rw [hMvPolynomialEqPow]; simp only [map_sub, map_mul, map_pow, eval_C, eval_X]; ring
  have hNormStrictBound := pointHomogeneous a b x
  have hEvalIdentity_59 : eval x (pointBinomial a b x) = 0 := by
    simp only [pointBinomial, map_sub, map_mul, map_pow, eval_C, eval_X]; ring
  have hMvPolynomialIdentity_92 : ε (firstLinear p b (pointBinomial a b x)) = 0 := by
    rw [← hε]
    show ev (PrimeClosure p) twoDepths (wittVec2 p (PrimeClosure p) x) (liftAux p a b (firstLinear p b (pointBinomial a b x))) = 0
    rw [(isWeightedHomogeneous_43 p a b (a * b) (pointBinomial a b x) hNormStrictBound).1]
    simp only [map_sub, map_mul, map_pow]
    rw [pointWittCoord x _ 1 (by norm_num), pointWittCoord x _ 0 (by norm_num), hEvalIdentity_59]
    simp [hp.ne_zero]
  have hMvPolynomialEqPolynomial_2 : twistedDeriv p b (firstLinear p b (pointBinomial a b x)) = Polynomial.C (reduceForm p (pointBinomial a b x) ^ (p - 1) *
      -(C (b : PrimeClosure p) * X 1 ^ p * pderiv 0 (reduceForm p (pointBinomial a b x)))) := by
    rw [(isWeightedHomogeneous_40 p a b 0 (pointBinomial a b x)).1, ← map_neg]
    congr 1
    ring
  obtain ⟨s, w, n, c, hs, hrel, hdivImpl, heq⟩ := hind
  obtain ⟨g, hg⟩ := hdivImpl 0
  have hg' : c 0 = reduceForm p (pointBinomial a b x) ^ i * g := by simpa using hg
  have hsplit : Polynomial.C s * Q = Polynomial.C (reduceForm p (pointBinomial a b x) ^ i * g) +
      firstLinear p b (pointBinomial a b x) * ∑ j ∈ Finset.range n, Polynomial.C (c (j + 1)) * firstLinear p b (pointBinomial a b x) ^ j := by
    rw [heq, Finset.sum_range_succ', hg', Finset.mul_sum, add_comm, pow_zero, mul_one]
    apply congrArg (Polynomial.C (reduceForm p (pointBinomial a b x) ^ i * g) + ·)
    exact Finset.sum_congr rfl fun j _ => by rw [pow_succ, ← mul_assoc, mul_comm _ (firstLinear p b (pointBinomial a b x))]
  have heightLeFinrank : eval z s ≠ 0 := by
    intro h0
    have hdvd : reduceForm p (pointBinomial a b x) ∣ s := by
      rw [hMvPolynomialEqPow]
      exact pointFactor hb hab z (by rw [hz]; exact hToNNRealEqBy_5) (by rw [hz]; exact hIsWeightedHomogeneous) hs h0
    have hu := (hrel hdvd dvd_rfl).map (eval z)
    rw [houseInProof_9] at hu
    exact not_isUnit_zero hu
  have hvan : ∀ m < i, ε ((twistedDeriv p b)^[m] (Polynomial.C s * Q)) = 0 := by
    intro m hm
    obtain ⟨A, B', hAB⟩ := twistIdealIterate isWeightedHomogeneous_35 b (reduceForm p (pointBinomial a b x)) _ _ hMvPolynomialEqPolynomial_2 m (i - m)
      (by omega) (Polynomial.C s * Q)
      ⟨Polynomial.C g, _, by rw [hsplit, show i - m + m = i by omega, map_mul]⟩
    refine evalIdealZero ε z _ _ polynomialInProof_120 houseInProof_9 hMvPolynomialIdentity_92 (i - m - 1) _ ⟨A, B', ?_⟩
    rw [hAB, show i - m - 1 + 1 = i - m by omega]
  have hlowImpl : ∀ m < i, ε ((twistedDeriv p b)^[m] Q) = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m hHdiff =>
      intro hm
      have h1 := leadingProductEval isWeightedHomogeneous_35 b ε z polynomialInProof_120 m s Q (fun j hj => hHdiff j hj (by omega))
      rw [hvan m hm] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left heightLeFinrank
  have hvalImpl : ε ((twistedDeriv p b)^[i] (Polynomial.C s * Q)) =
      eval z ((i.factorial : BinaryRing p) * pderiv 0 (reduceForm p (pointBinomial a b x)) ^ i * g) := by
    rw [hsplit, twistIterateAdd isWeightedHomogeneous_35, map_add, twistConstantIterate, polynomialInProof_120]
    have hB0 : ε ((twistedDeriv p b)^[i] (firstLinear p b (pointBinomial a b x) *
        ∑ j ∈ Finset.range n, Polynomial.C (c (j + 1)) * firstLinear p b (pointBinomial a b x) ^ j)) = 0 := by
      obtain ⟨A, B', hAB⟩ := twistIdealIterate isWeightedHomogeneous_35 b (reduceForm p (pointBinomial a b x)) _ _ hMvPolynomialEqPolynomial_2 i
        (p - i - 1 + 1) (by omega)
        (firstLinear p b (pointBinomial a b x) * ∑ j ∈ Finset.range n, Polynomial.C (c (j + 1)) * firstLinear p b (pointBinomial a b x) ^ j)
        ⟨0, _, by rw [mul_zero, zero_add]⟩
      exact evalIdealZero ε z _ _ polynomialInProof_120 houseInProof_9 hMvPolynomialIdentity_92 _ _ ⟨A, B', hAB⟩
    rw [hB0, add_zero]
    obtain ⟨t, ht⟩ := partialFactorial (reduceForm p (pointBinomial a b x)) i g
    rw [eq_add_of_sub_eq ht, map_add, map_mul, houseInProof_9, zero_mul, zero_add]
  have htop := leadingProductEval isWeightedHomogeneous_35 b ε z polynomialInProof_120 i s Q hlowImpl
  rw [hε]
  intro h0
  rw [h0, mul_zero, hvalImpl] at htop
  obtain ⟨u, hu⟩ : ∃ u : BinaryRing p, u = pderiv 0 (reduceForm p (pointBinomial a b x)) ^ p := ⟨_, rfl⟩
  obtain ⟨v, hvAux⟩ : ∃ v : BinaryRing p, v = C (b : PrimeClosure p) * X 1 ^ p * reduceError p (pointBinomial a b x) := ⟨_, rfl⟩
  have hMvPolynomialEqPolynomial_3 : firstLinear p b (pointBinomial a b x) = Polynomial.C u * Polynomial.X + Polynomial.C v := by
    rw [hu, hvAux]; rfl
  have hu0 : u ≠ 0 := by
    rw [hu, hpd]
    exact pow_ne_zero _ (mul_ne_zero (fun h0 => hc (C_eq_zero.1 h0)) (pow_ne_zero _ (X_ne_zero _)))
  have huw : u.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (p • ((b - 1) • Arithmetic.Roth.wt a b 0)) := by
    rw [hu, hpd]
    exact (constantHomogeneous
      ((isWeightedHomogeneous_X (PrimeClosure p) (Arithmetic.Roth.wt a b) 0).pow (b - 1)) _).pow p
  have hvw : v.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (p • ((b - 1) • Arithmetic.Roth.wt a b 0) + p * (a + b)) := by
    rw [hvAux]
    refine transportWeight ((constantHomogeneous
      ((isWeightedHomogeneous_X (PrimeClosure p) (Arithmetic.Roth.wt a b) 1).pow p) _).mul
      (mapHomogeneous _ (errorHomogeneous p hNormStrictBound))) ?_
    exact pointDegreeBalance p a b hb
  obtain ⟨N, hN⟩ : ∃ N, N = (Polynomial.C s * Q).natDegree := ⟨_, rfl⟩
  have hexpImpl := shiftedConstant u v hu0 (Polynomial.C s * Q) n c (by rw [heq, hMvPolynomialEqPolynomial_3])
  rw [← hN] at hexpImpl
  have hG : s * ∑ k ∈ Finset.range (N + 1), Q.coeff k * (-v) ^ k * u ^ (N - k) =
      reduceForm p (pointBinomial a b x) ^ i * (u ^ N * g) := by
    have e1 : s * ∑ k ∈ Finset.range (N + 1), Q.coeff k * (-v) ^ k * u ^ (N - k) =
        ∑ k ∈ Finset.range (N + 1), (Polynomial.C s * Q).coeff k * (-v) ^ k * u ^ (N - k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [Polynomial.coeff_C_mul]; ring
    rw [e1, ← hexpImpl, hg']
    ring
  have submoduleInProof_679 := hs.mul (shiftedSumWeight (N := N) hQ huw hvw)
  rw [hG] at submoduleInProof_679
  obtain ⟨e', hContinuousIdentity⟩ := iteratedPartialWeight i submoduleInProof_679
  obtain ⟨t, ht⟩ := partialFactorial (reduceForm p (pointBinomial a b x)) i (u ^ N * g)
  have hFMemDep : eval z ((⇑(pderiv 0 : Derivation (PrimeClosure p) (BinaryRing p) (BinaryRing p)))^[i]
      (reduceForm p (pointBinomial a b x) ^ i * (u ^ N * g))) = 0 := by
    rw [eq_add_of_sub_eq ht, map_add, map_mul, houseInProof_9, zero_mul, zero_add,
      show (i.factorial : BinaryRing p) * pderiv 0 (reduceForm p (pointBinomial a b x)) ^ i * (u ^ N * g) =
        (i.factorial : BinaryRing p) * pderiv 0 (reduceForm p (pointBinomial a b x)) ^ i * g * u ^ N by ring,
      map_mul, htop, zero_mul]
  have hF : reduceForm p (pointBinomial a b x) ∣ (⇑(pderiv 0 : Derivation (PrimeClosure p) (BinaryRing p) (BinaryRing p)))^[i]
      (reduceForm p (pointBinomial a b x) ^ i * (u ^ N * g)) := by
    rw [hMvPolynomialEqPow]
    rw [hMvPolynomialEqPow] at hFMemDep hContinuousIdentity
    exact pointFactor hb hab z (by rw [hz]; exact hToNNRealEqBy_5) (by rw [hz]; exact hIsWeightedHomogeneous) hContinuousIdentity hFMemDep
  have hmainImpl : reduceForm p (pointBinomial a b x) ∣ (i.factorial : BinaryRing p) * pderiv 0 (reduceForm p (pointBinomial a b x)) ^ i * (u ^ N * g) := by
    have := dvd_sub hF ⟨t, ht⟩
    rwa [sub_sub_cancel] at this
  have hshapeImpl : (i.factorial : BinaryRing p) * pderiv 0 (reduceForm p (pointBinomial a b x)) ^ i * (u ^ N * g) =
      X 0 ^ ((b - 1) * (i + p * N)) *
        (C ((i.factorial : PrimeClosure p) * ((b : PrimeClosure p) * ((x 1 : ℤ) : PrimeClosure p) ^ a) ^ (i + p * N)) * g) := by
    obtain ⟨k, hk⟩ : ∃ k, k = i + p * N := ⟨_, rfl⟩
    have e1 : pderiv 0 (reduceForm p (pointBinomial a b x)) ^ i * u ^ N =
        (C ((b : PrimeClosure p) * ((x 1 : ℤ) : PrimeClosure p) ^ a) * X 0 ^ (b - 1)) ^ k := by
      rw [hu, hpd, ← pow_mul, ← pow_add, hk]
    have e2 : (C ((b : PrimeClosure p) * ((x 1 : ℤ) : PrimeClosure p) ^ a) * X 0 ^ (b - 1) : BinaryRing p) ^ k =
        C (((b : PrimeClosure p) * ((x 1 : ℤ) : PrimeClosure p) ^ a) ^ k) * X 0 ^ ((b - 1) * k) := by
      rw [mul_pow, ← map_pow, ← pow_mul]
    rw [← hk, map_mul, map_natCast]
    calc (i.factorial : BinaryRing p) * pderiv 0 (reduceForm p (pointBinomial a b x)) ^ i * (u ^ N * g)
        = (i.factorial : BinaryRing p) * (pderiv 0 (reduceForm p (pointBinomial a b x)) ^ i * u ^ N) * g := by ring
      _ = (i.factorial : BinaryRing p) * (C (((b : PrimeClosure p) * ((x 1 : ℤ) : PrimeClosure p) ^ a) ^ k) * X 0 ^ ((b - 1) * k)) * g := by
        rw [e1, e2]
      _ = _ := by ring
  rw [hshapeImpl] at hmainImpl
  have hfac : (i.factorial : PrimeClosure p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (PrimeClosure p) p, hp.dvd_factorial]
    omega
  have hSuccIdentity_4 : reduceForm p (pointBinomial a b x) ∣ g := by
    have h1 := cancelFirstPower hX _ hmainImpl
    exact (IsUnit.dvd_mul_left ((Ne.isUnit (mul_ne_zero hfac (pow_ne_zero _ hc))).map C)).1 h1
  apply hnot
  refine ⟨s, w, n, c, hs, hrel, fun j => ?_, heq⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [Nat.mul_zero, Nat.sub_zero, pow_succ, hg']
    exact mul_dvd_mul_left _ hSuccIdentity_4
  · have hpj : p ≤ p * j := Nat.le_mul_of_pos_right p hj
    rw [show i + 1 - p * j = 0 by omega, pow_zero]
    exact one_dvd _
end Arithmetic.Roth.WittDerivationOperator
end
end

/- P.M09549 → P.AbcPolynomialMethod.WeightedBinaryForms.MapAddMapMul
   直接导入 P.M53251。-/
section
noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open APF APF.PPM.WCP MvPolynomial
/-- 在交换环上由加权齐次性推出二元欧拉恒等式。 原名 w439130.v447140.w851393.w041815。-/
theorem binaryEuler {R : Type*} [CommRing R] (a b δ : ℕ) (f : MvPolynomial (Fin 2) R)
    (hf : f.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) δ) :
    (a : MvPolynomial (Fin 2) R) * X 0 * pderiv 0 f + (b : MvPolynomial (Fin 2) R) * X 1 * pderiv 1 f =
      (δ : MvPolynomial (Fin 2) R) * f := by
  have key : ∀ m ∈ f.support,
      (a : MvPolynomial (Fin 2) R) * X 0 * pderiv 0 (monomial m (f.coeff m)) +
        (b : MvPolynomial (Fin 2) R) * X 1 * pderiv 1 (monomial m (f.coeff m)) =
      (δ : MvPolynomial (Fin 2) R) * monomial m (f.coeff m) := by
    intro m hm
    have hw : Finsupp.weight (Arithmetic.Roth.wt a b) m = δ := hf (mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hw
    simp only [Arithmetic.Roth.wt, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hw
    rw [mul_assoc, mul_assoc, X_mul_pderiv_monomial, X_mul_pderiv_monomial, nsmul_eq_mul, nsmul_eq_mul, ← hw]
    push_cast
    ring
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  simp only [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl key
/-- 在特征 p 下对欧拉恒等式取 p 次幂。 原名 w439130.v447140.w851393.w403090。-/
theorem eulerFrobenius (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ)
    (hΨ : IsWeightedHomogeneous (Arithmetic.Roth.wt a b) Ψ δ) :
    (a : BinaryRing p) * X 0 ^ p * pderiv 0 (reduceForm p Ψ) ^ p + (b : BinaryRing p) * X 1 ^ p * pderiv 1 (reduceForm p Ψ) ^ p =
      (δ : BinaryRing p) * reduceForm p Ψ ^ p := by
  haveI : CharP (PrimeClosure p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeClosure p)).injective p
  haveI : CharP (BinaryRing p) p := charP_of_injective_algebraMap (algebraMap (PrimeClosure p) (BinaryRing p)).injective p
  have hn : ∀ n : ℕ, (n : BinaryRing p) ^ p = n := fun n => by rw [← frobenius_def, map_natCast]
  have hf : (reduceForm p Ψ).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) δ := by
    intro d hd
    apply hΨ
    intro h0
    apply hd
    rw [reduceForm, coeff_map, h0, map_zero]
  calc (a : BinaryRing p) * X 0 ^ p * pderiv 0 (reduceForm p Ψ) ^ p + (b : BinaryRing p) * X 1 ^ p * pderiv 1 (reduceForm p Ψ) ^ p
      = ((a : BinaryRing p) * X 0 * pderiv 0 (reduceForm p Ψ) + (b : BinaryRing p) * X 1 * pderiv 1 (reduceForm p Ψ)) ^ p := by
        rw [add_pow_char, mul_pow, mul_pow, mul_pow, mul_pow, hn, hn]
    _ = ((δ : BinaryRing p) * reduceForm p Ψ) ^ p := by rw [binaryEuler a b δ _ hf]
    _ = (δ : BinaryRing p) * reduceForm p Ψ ^ p := by rw [mul_pow, hn]
/-- 底层嵌入把每个变量送到对应列的首坐标。 原名 w439130.v447140.w851393.w776824。-/
theorem lowVariable (p : ℕ) [Fact p.Prime] (i : Fin 2) : lo p (X i) = X (coordIndex i 0) := by
  simp [lo]
/-- 用头两个坐标公式与欧拉恒等式计算辅助一次式的提升。 原名 w439130.v447140.w851393.w465300。-/
theorem linearLiftIdentity (isWeightedHomogeneous_37 : BaseCoordinateLaw) (xMulPderivMonomial : NextCoordinateLaw) : LiftLinearLaw := by
  intro p _ a b δ Ψ hΨ
  have hE := congrArg (lo p) (eulerFrobenius p a b δ Ψ hΨ)
  simp only [map_add, map_mul, map_pow, map_natCast, lowVariable] at hE
  rw [xMulPderivMonomial p Ψ, isWeightedHomogeneous_37 p Ψ]
  simp only [liftAux, firstLinear, secondLinear, crossCoordinate, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_neg, Polynomial.eval₂_pow, Polynomial.eval₂_natCast, Polynomial.eval₂_C, Polynomial.eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    map_mul, map_pow, map_natCast, lowVariable]
  constructor
  · linear_combination (-(X (coordIndex 1 1) : psIdl (PrimeClosure p) twoDepths)) * hE
  · linear_combination (-(X (coordIndex 0 1) : psIdl (PrimeClosure p) twoDepths)) * hE
end Arithmetic.Roth.WittDerivationOperator
end
end

/- P.M23865 → P.AbcPolynomialMethod.WeightedBinaryForms.OutPrimeAddIdentity
   直接导入 P.M53251。-/
section
noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open APF APF.PPM.WCP MvPolynomial
section
variable {p : ℕ} [Fact p.Prime]
/-- 逐系数偏导后取系数，等于对原系数求偏导。 原名 w439130.v447140.w851393.w650343。-/
theorem coefficientPartial (f : AuxPoly p) (n : ℕ) :
    (f.sum fun j q => Polynomial.monomial j (pderiv 0 q)).coeff n = pderiv 0 (f.coeff n) := by
  rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq', Polynomial.mem_support_iff, ne_eq, ite_not]
  split_ifs with h <;> first | rfl | simp [h] | simp_all
/-- 用相邻两个系数写出扭曲导数的第 n 个系数。 原名 w439130.v447140.w851393.w686998。-/
theorem twistCoefficient (b : ℕ) (f : AuxPoly p) (n : ℕ) :
    (twistedDeriv p b f).coeff n = pderiv 0 (f.coeff n) -
      C (b : PrimeClosure p) * X 1 ^ p * X 0 ^ (p - 1) * (f.coeff (n + 1) * ((n : BinaryRing p) + 1)) := by
  rw [twistedDeriv, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_derivative, coefficientPartial]
/-- 扭曲导数对加法具有可加性。 原名 w439130.v447140.w851393.w572957。-/
theorem twistAdd (b : ℕ) (f g : AuxPoly p) : twistedDeriv p b (f + g) = twistedDeriv p b f + twistedDeriv p b g := by
  refine Polynomial.ext fun n => ?_
  simp only [twistCoefficient, Polynomial.coeff_add, map_add]
  ring
/-- 扭曲导数满足乘积求导法则。 原名 w439130.v447140.w851393.w116441。-/
theorem twistMul (b : ℕ) (f g : AuxPoly p) : twistedDeriv p b (f * g) = twistedDeriv p b f * g + f * twistedDeriv p b g := by
  have hD : ((f * g).sum fun j q => Polynomial.monomial j (pderiv 0 q)) =
      (f.sum fun j q => Polynomial.monomial j (pderiv 0 q)) * g +
        f * (g.sum fun j q => Polynomial.monomial j (pderiv 0 q)) := by
    refine Polynomial.ext fun n => ?_
    simp only [Polynomial.coeff_add, Polynomial.coeff_mul, coefficientPartial, map_sum, Derivation.leibniz,
      smul_eq_mul, Finset.sum_add_distrib]
    refine (add_comm _ _).trans ?_
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  simp only [twistedDeriv]
  rw [hD, Polynomial.derivative_mul]
  ring
/-- 扭曲求导不会增加一元次数。 原名 w439130.v447140.w851393.w854916。-/
theorem twistDegree (b : ℕ) (f : AuxPoly p) : (twistedDeriv p b f).natDegree ≤ f.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [twistCoefficient, Polynomial.coeff_eq_zero_of_natDegree_lt hN,
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < N + 1)]
  simp
end
/-- 由偏导的系数公式计算其加权次数。 原名 w439130.v447140.w851393.w960278。-/
theorem partialDegree {R : Type*} [CommRing R] {w : Fin 2 → ℕ} {n : ℕ}
    {φ : MvPolynomial (Fin 2) R} (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) :
    (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro m hm
  rw [coeff_pderiv] at hm
  have h2 := h (left_ne_zero_of_mul hm)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega
/-- 原次数小于变量的权时，对该变量的偏导为零。 原名 w439130.v447140.w851393.w851479。-/
theorem partialBelow {R : Type*} [CommRing R] {w : Fin 2 → ℕ} {n : ℕ}
    {φ : MvPolynomial (Fin 2) R} (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) (hn : n < w i) :
    pderiv i φ = 0 := by
  ext m
  rw [coeff_pderiv, MvPolynomial.coeff_zero]
  by_contra hm
  have h2 := h (left_ne_zero_of_mul hm)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega
section
variable {p : ℕ} [Fact p.Prime]
/-- 扭曲求导把逐系数的总权参数减去第一变量的权。 原名 w439130.v447140.w851393.w662621。-/
theorem twistWeight {a b E : ℕ} {f : AuxPoly p} (hf : WeightedCoeffs p a b E f) : WeightedCoeffs p a b (E - a) (twistedDeriv p b f) := by
  have hp := (Fact.out : p.Prime).pos
  have hw0 : Arithmetic.Roth.wt a b 0 = a := rfl
  intro j
  obtain ⟨h1, h2⟩ := hf j
  obtain ⟨h3, h4⟩ := hf (j + 1)
  have hsplit : p * (a + b) * (j + 1) = p * (a + b) * j + p * a + p * b := by ring
  have hpa : a ≤ p * a := Nat.le_mul_of_pos_left a hp
  rw [twistCoefficient]
  constructor
  · have hd : (pderiv 0 (f.coeff j)).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (E - a - p * (a + b) * j) := by
      have := partialDegree h1 0
      rwa [hw0, Nat.sub_right_comm] at this
    by_cases hE : p * (a + b) * (j + 1) ≤ E
    · have hB : (C (b : PrimeClosure p) * X 1 ^ p * X 0 ^ (p - 1) : BinaryRing p).IsWeightedHomogeneous (Arithmetic.Roth.wt a b)
          (p * b + (p - 1) * a) := by
        have := ((isWeightedHomogeneous_C (Arithmetic.Roth.wt a b) (b : PrimeClosure p)).mul
          ((isWeightedHomogeneous_X (PrimeClosure p) (Arithmetic.Roth.wt a b) 1).pow p)).mul
          ((isWeightedHomogeneous_X (PrimeClosure p) (Arithmetic.Roth.wt a b) 0).pow (p - 1))
        simpa [Arithmetic.Roth.wt, smul_eq_mul] using this
      have hn : ((j : BinaryRing p) + 1) = C ((j : PrimeClosure p) + 1) := by simp
      have hc : (f.coeff (j + 1) * ((j : BinaryRing p) + 1)).IsWeightedHomogeneous (Arithmetic.Roth.wt a b)
          (E - p * (a + b) * (j + 1)) := by
        rw [hn]
        simpa using h3.mul (isWeightedHomogeneous_C (Arithmetic.Roth.wt a b) ((j : PrimeClosure p) + 1))
      have hprodImpl := hB.mul hc
      have hwt : p * b + (p - 1) * a + (E - p * (a + b) * (j + 1)) = E - a - p * (a + b) * j := by
        obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
        have e1 : (q + 1) * (a + b) * (j + 1) = (q + 1) * (a + b) * j + (q + 1) * b + (q + 1 - 1) * a + a := by
          simp only [Nat.add_sub_cancel]; ring
        omega
      rw [hwt] at hprodImpl
      exact (mem_weightedHomogeneousSubmodule _ _ _ _).1
        (Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2 hd)
          ((mem_weightedHomogeneousSubmodule _ _ _ _).2 hprodImpl))
    · rw [h4 (by omega), zero_mul, mul_zero, sub_zero]
      exact hd
  · intro hlt
    have hz1Impl : f.coeff (j + 1) = 0 := h4 (by omega)
    have hz0Impl : pderiv 0 (f.coeff j) = 0 := by
      by_cases hE : E < p * (a + b) * j
      · rw [h2 hE, map_zero]
      · exact partialBelow h1 0 (by rw [hw0]; omega)
    rw [hz0Impl, hz1Impl]
    simp
end
/-- 汇总扭曲求导的权、次数、加法和乘积公式。 原名 w439130.v447140.w851393.w793110。-/
theorem derivationRules : DerivationRules := fun _ _ _ b _ f g =>
  ⟨twistWeight, twistDegree b f, twistMul b f g, twistAdd b f g⟩
end Arithmetic.Roth.WittDerivationOperator
end
end

/- P.M24534 → P.AbcPolynomialMethod.WeightedBinaryForms.PosLtOfLtOfLe2
   直接导入 P.M53251、Q.M18194。-/
section
noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open MvPolynomial WVD.WtEqZero
/-- 两个变量的加权次数分别按指数计算后相加。 原名 w439130.v447140.w851393.w173535。-/
private theorem exponentWeight (a b : ℕ) (u : Fin 2 →₀ ℕ) :
    Finsupp.weight (Arithmetic.Roth.wt a b) u = u 0 * a + u 1 * b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp [Fin.sum_univ_two, Arithmetic.Roth.wt]
/-- 非零齐次多项式的每个因子本身也齐次。 原名 w439130.v447140.w851393.w354750。-/
private theorem homogeneousFactor {σ K : Type*} [Field K] {w : σ → ℕ}
    {P Q : MvPolynomial σ K} {n : ℕ} (h : (P * Q).IsWeightedHomogeneous w n) (h0 : P * Q ≠ 0) :
    ∃ k, P.IsWeightedHomogeneous w k := by
  classical
  have hP : P ≠ 0 := left_ne_zero_of_mul h0
  have hQ : Q ≠ 0 := right_ne_zero_of_mul h0
  have hzPImpl : eval26 w P ≠ 0 := fun e => hP (pEqZero8 e)
  have hzQ : eval26 w Q ≠ 0 := fun e => hQ (pEqZero8 e)
  have hmonImpl : eval26 w P * eval26 w Q = Polynomial.monomial n (P * Q) := by
    rw [← map_mul]
    refine Polynomial.ext fun j => ?_
    rw [evalEqHom, Polynomial.coeff_monomial_apply]
    split_ifs with hj
    · subst hj
      exact h.weightedHomogeneousComponent_same
    · exact h.weightedHomogeneousComponent_ne j (fun e => hj e.symm)
  have hdegImpl : (eval26 w P).natDegree + (eval26 w Q).natDegree = n := by
    rw [← Polynomial.natDegree_mul hzPImpl hzQ, hmonImpl, Polynomial.natDegree_monomial, if_neg h0]
  have htrImpl : (eval26 w P).natTrailingDegree + (eval26 w Q).natTrailingDegree = n := by
    rw [← Polynomial.natTrailingDegree_mul hzPImpl hzQ, hmonImpl, Polynomial.natTrailingDegree_monomial h0]
  have h1 := Polynomial.natTrailingDegree_le_natDegree (p := eval26 w P)
  have h2 := Polynomial.natTrailingDegree_le_natDegree (p := eval26 w Q)
  refine ⟨(eval26 w P).natDegree, fun d hd => ?_⟩
  have hc : (eval26 w P).coeff (Finsupp.weight w d) ≠ 0 := by
    rw [evalEqHom]
    intro e
    have e' := WVD.coeff35 d e
    rw [coeff_weightedHomogeneousComponent, if_pos rfl, WVD.hahnEqPS] at e'
    exact hd e'
  have h3 := Polynomial.natTrailingDegree_le_of_ne_zero hc
  have h4 := Polynomial.le_natDegree_of_ne_zero hc
  omega
/-- 两个权均为正时，零次齐次式只能是常数。 原名 w439130.v447140.w851393.w264014。-/
private theorem degreeZeroConstant {K : Type*} [CommRing K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {P : MvPolynomial (Fin 2) K} (hP : P.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) 0) :
    P = C (P.coeff 0) := by
  classical
  ext u
  rw [coeff_C]
  split_ifs with hu
  · rw [hu]
  · by_contra hNeInProof
    have hw := hP hNeInProof
    rw [exponentWeight] at hw
    have h0 : u 0 = 0 := by
      rcases Nat.eq_zero_or_pos (u 0) with h | h
      · exact h
      · have := Nat.mul_pos h ha
        omega
    have h1 : u 1 = 0 := by
      rcases Nat.eq_zero_or_pos (u 1) with h | h
      · exact h
      · have := Nat.mul_pos h hb
        omega
    exact hu (Finsupp.ext (Fin.forall_fin_two.2 ⟨by simp [h0], by simp [h1]⟩))
/-- 先约化系数再在整数点求值，等于约化整数点值。 原名 w439130.v447140.w851393.w518747。-/
private theorem reduceEval {K : Type*} [CommRing K] (x : Fin 2 → ℤ) (P : MvPolynomial (Fin 2) ℤ) :
    eval (fun i => (x i : K)) (map (Int.castRingHom K) P) = ((eval x P : ℤ) : K) := by
  induction P using MvPolynomial.induction_on <;> simp_all
/-- 由点值非零和齐次因子的次数证明点二项式与原式互素。 原名 w439130.v447140.w851393.w314833。-/
theorem pointCoprime : PointCoprime := by
  intro p _ a b δ Φ x hD _ _ hx
  classical
  have ha : 0 < a := hD.pos
  have hb : 0 < b := lt_of_lt_of_le hD.pos hD.le
  have hxK : ((x 0 : PrimeClosure p) * (x 1 : PrimeClosure p)) * ((eval x Φ : ℤ) : PrimeClosure p) ≠ 0 := by
    intro h0
    apply hx
    rw [← CharP.intCast_eq_zero_iff (PrimeClosure p) p]
    push_cast
    exact h0
  have hMulNeZeroIffIdentity := mul_ne_zero_iff.1 (mul_ne_zero_iff.1 hxK).1
  have polynomialAeval_27 := (mul_ne_zero_iff.1 hxK).2
  have c1 : ((x 1 : PrimeClosure p)) ^ a ≠ 0 := pow_ne_zero _ hMulNeZeroIffIdentity.2
  have c2 : ((x 0 : PrimeClosure p)) ^ b ≠ 0 := pow_ne_zero _ hMulNeZeroIffIdentity.1
  obtain ⟨L, hLdef⟩ : ∃ L, L = reduceForm p (pointBinomial a b x) := ⟨_, rfl⟩
  rw [← hLdef]
  have hL : L = C ((x 1 : PrimeClosure p) ^ a) * X 0 ^ b - C ((x 0 : PrimeClosure p) ^ b) * X 1 ^ a := by
    rw [hLdef]
    first
      | (simp only [reduceForm, pointBinomial, map_sub, map_mul, map_pow, map_C, map_X, eq_intCast]; done)
      | simp [reduceForm, pointBinomial]
  have hNeInProof : (Finsupp.single (1 : Fin 2) a) ≠ Finsupp.single 0 b := by
    intro h
    have := congrArg (fun f => f 0) h
    simp at this
    omega
  have hcoeff : ∀ u, L.coeff u =
      (x 1 : PrimeClosure p) ^ a * (if Finsupp.single 0 b = u then 1 else 0) -
        (x 0 : PrimeClosure p) ^ b * (if Finsupp.single 1 a = u then 1 else 0) := by
    intro u
    rw [hL, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_pow]
  have hcb : L.coeff (Finsupp.single 0 b) ≠ 0 := by
    rw [hcoeff, if_pos rfl, if_neg hNeInProof]
    simpa using c1
  have hca : L.coeff (Finsupp.single 1 a) ≠ 0 := by
    rw [hcoeff, if_pos rfl, if_neg (Ne.symm hNeInProof)]
    simpa using c2
  have hIsWeightedHomogeneousEqBy : L.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (a * b) := by
    intro u hu
    rw [hcoeff] at hu
    by_cases h1 : Finsupp.single 0 b = u
    · subst h1
      rw [exponentWeight]
      simp
      ring
    · by_cases h2 : Finsupp.single 1 a = u
      · subst h2
        rw [exponentWeight]
        simp
      · rw [if_neg h1, if_neg h2] at hu
        simp at hu
  have hEvalIdentity_75 : eval (fun i => (x i : PrimeClosure p)) L = 0 := by
    rw [hL]
    simp only [map_sub, map_mul, map_pow, eval_C, eval_X]
    ring
  have hL0Impl : L ≠ 0 := by
    intro h
    rw [h, WVD.hahnEqPS] at hcb
    exact hcb rfl
  intro d algebraMapInProof_150 hFderivIdentity_5
  obtain ⟨e, he⟩ := algebraMapInProof_150
  have hMulNonneg_5 : d * e ≠ 0 := he ▸ hL0Impl
  have hiso : (d * e).IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (a * b) := he ▸ hIsWeightedHomogeneousEqBy
  obtain ⟨k, hk⟩ := homogeneousFactor hiso hMulNonneg_5
  obtain ⟨k', hk'⟩ := homogeneousFactor (P := e) (Q := d)
    (by rw [mul_comm]; exact hiso) (by rw [mul_comm]; exact hMulNonneg_5)
  have hsum : k + k' = a * b := by
    obtain ⟨u, hu⟩ := MvPolynomial.ne_zero_iff.1 hMulNonneg_5
    rw [← (hk.mul hk') hu, hiso hu]
  have hCoeffDistinct_2 : (d * e).coeff (Finsupp.single 0 b) ≠ 0 := he ▸ hcb
  rw [coeff_mul] at hCoeffDistinct_2
  obtain ⟨q, hq, hPolynomialDistinct_2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hCoeffDistinct_2
  have hq1Impl : q.1 1 = 0 ∧ q.2 1 = 0 := by
    have hq' : q.1 + q.2 = Finsupp.single 0 b := by
      first | exact Finset.HasAntidiagonal.mem_antidiagonal.1 hq | exact Finset.mem_antidiagonal.1 hq | simpa using hq
    have := congrArg (fun f => f 1) hq'
    simp at this
    omega
  have hak : a ∣ k := ⟨q.1 0, by
    have hw := hk (left_ne_zero_of_mul hPolynomialDistinct_2)
    rw [exponentWeight, hq1Impl.1] at hw
    rw [← hw]
    ring⟩
  have hRels : a ∣ k' := ⟨q.2 0, by
    have hw := hk' (right_ne_zero_of_mul hPolynomialDistinct_2)
    rw [exponentWeight, hq1Impl.2] at hw
    rw [← hw]
    ring⟩
  have hCoeffDistinct : (d * e).coeff (Finsupp.single 1 a) ≠ 0 := he ▸ hca
  rw [coeff_mul] at hCoeffDistinct
  obtain ⟨r, hr, hFinrankNeNe⟩ := Finset.exists_ne_zero_of_sum_ne_zero hCoeffDistinct
  have hr0 : r.1 0 = 0 ∧ r.2 0 = 0 := by
    have hr' : r.1 + r.2 = Finsupp.single 1 a := by
      first | exact Finset.HasAntidiagonal.mem_antidiagonal.1 hr | exact Finset.mem_antidiagonal.1 hr | simpa using hr
    have := congrArg (fun f => f 0) hr'
    simp at this
    omega
  have hbkImpl : b ∣ k := ⟨r.1 1, by
    have hw := hk (left_ne_zero_of_mul hFinrankNeNe)
    rw [exponentWeight, hr0.1] at hw
    rw [← hw]
    ring⟩
  have hNatTrailingDegreeLeNatDegree : b ∣ k' := ⟨r.2 1, by
    have hw := hk' (right_ne_zero_of_mul hFinrankNeNe)
    rw [exponentWeight, hr0.2] at hw
    rw [← hw]
    ring⟩
  obtain ⟨i, hi⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hD.isRelPrimeBind hak hbkImpl
  obtain ⟨j, hj⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hD.isRelPrimeBind hRels hNatTrailingDegreeLeNatDegree
  have hpos : 0 < a * b := Nat.mul_pos ha hb
  have hij : i + j = 1 := by
    have h' : a * b * (i + j) = a * b * 1 := by rw [mul_add, ← hi, ← hj, hsum, mul_one]
    exact Nat.eq_of_mul_eq_mul_left hpos h'
  have hd0Impl : d ≠ 0 := left_ne_zero_of_mul hMulNonneg_5
  have he0 : e ≠ 0 := right_ne_zero_of_mul hMulNonneg_5
  rcases Nat.eq_zero_or_pos i with hi0Impl | hi0Impl
  ·
    have hk0Impl : k = 0 := by rw [hi, hi0Impl, mul_zero]
    rw [hk0Impl] at hk
    have hMvPolynomialIdentity_5 := degreeZeroConstant ha hb hk
    have hc : d.coeff 0 ≠ 0 := by
      intro h
      rw [h, C_0] at hMvPolynomialIdentity_5
      exact hd0Impl hMvPolynomialIdentity_5
    rw [hMvPolynomialIdentity_5]
    exact IsUnit.map MvPolynomial.C (isUnit_iff_ne_zero.2 hc)
  ·
    exfalso
    have hk0Impl : k' = 0 := by
      have : j = 0 := by omega
      rw [hj, this, mul_zero]
    rw [hk0Impl] at hk'
    have heC := degreeZeroConstant ha hb hk'
    have hc : e.coeff 0 ≠ 0 := by
      intro h
      rw [h, C_0] at heC
      exact he0 heC
    have hDerivativeEqEvalEval : eval (fun i => (x i : PrimeClosure p)) d = 0 := by
      have h' := hEvalIdentity_75
      rw [he, map_mul, heC, eval_C] at h'
      exact (mul_eq_zero.1 h').resolve_right hc
    obtain ⟨g, hg⟩ := hFderivIdentity_5
    have h' := congrArg (eval (fun i => (x i : PrimeClosure p))) hg
    rw [map_mul, hDerivativeEqEvalEval, zero_mul, reduceForm, reduceEval] at h'
    exact polynomialAeval_27 h'
end Arithmetic.Roth.WittDerivationOperator
end
end
