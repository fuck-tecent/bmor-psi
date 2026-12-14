import Conjectures.Goldbach.Ogp12SmallPrimes.Zeta
import Conjectures.Goldbach.Ogp12SmallPrimes.Lifts

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform

open NumberField NumberField.InfinitePlace Filter Finset Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
open CMGold MaynardClassOrbit MaynardFiniteRay
open scoped Classical nonZeroDivisors
noncomputable section

variable {D : ℕ} [NeZero D]

theorem basic_class (C : ClassGroup (𝓞 (ImagQuad D))) :
    ∃ J : (Ideal (𝓞 (ImagQuad D)))⁰, ClassGroup.mk0 J = C ∧ J.val.absNorm ≤ 4 * D := by
  obtain ⟨J, hJ, h⟩ := NumberField.exists_ideal_in_class_of_norm_le C
  have hdeg := imagQuad_finrank D
  have hplace := card_add_two_mul_card_eq_rank (ImagQuad D)
  have hnum : nrComplexPlaces (ImagQuad D) ≤ 1 := by omega
  have hpi : (4 / Real.pi) ^ nrComplexPlaces (ImagQuad D) ≤ 2 := by
    calc
      _ ≤ (2 : ℝ) ^ nrComplexPlaces (ImagQuad D) := by
        gcongr
        rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
      _ ≤ (2 : ℝ) ^ 1 := pow_le_pow_right₀ (by norm_num) hnum
      _ = _ := pow_one _
  have hD : 1 ≤ (D : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne D))
  have hs : Real.sqrt |(discr (ImagQuad D) : ℝ)| ≤ 4 * D := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, (discriminant_le D).trans (by nlinarith)⟩
  rw [hdeg] at h
  have h' : (J.val.absNorm : ℝ) ≤ 4 * D := by
    refine h.trans ?_
    norm_num [Nat.factorial]
    nlinarith [mul_le_mul hpi hs (Real.sqrt_nonneg _) (by norm_num)]
  exact ⟨J, hJ, by exact_mod_cast h'⟩

theorem class_bound (D : ℕ) [NeZero D] :
    (classNumber (ImagQuad D) : ℝ) ≤ (4 * D : ℝ) ^ 3 := by
  choose r hr hb using (basic_class (D := D))
  let f := fun C => (r C).val
  have hi : Function.Injective f := by
    intro C₁ C₂ he
    have he' : r C₁ = r C₂ := Subtype.ext he
    exact (hr C₁).symm.trans (by rw [he', hr])
  have hi' := card_le_card_of_injOn (s := univ) (t := idealBall (ImagQuad D) (4 * D)) f
    (fun C _ => mem_idealBall.mpr ⟨nonZeroDivisors.coe_ne_zero _, hb C⟩) hi.injOn
  rw [card_univ, card_idealBall_eq_sum_qRepCount] at hi'
  have hsum : ∑ k ∈ Icc 1 (4 * D), qRepCount (ImagQuad D) k ≤ (4 * D) ^ 3 := by
    refine (sum_le_card_nsmul _ _ ((4 * D) ^ 2) ?_).trans_eq ?_
    · intro k hk
      exact (repCount_divisors _ (imagQuad_finrank D) k).trans
        (Nat.pow_le_pow_left ((Nat.card_divisors_le_self k).trans (mem_Icc.mp hk).2) _)
    · rw [Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]; ring
  unfold classNumber
  exact_mod_cast hi'.trans hsum

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
private theorem sup_span_congr (L : Ideal (𝓞 K)) {x y : 𝓞 K} (h : x-y ∈ L) :
    L ⊔ Ideal.span {x} = L ⊔ Ideal.span {y} := by
  have hle (a b : 𝓞 K) (hab : a-b ∈ L) :
      L ⊔ Ideal.span {a} ≤ L ⊔ Ideal.span {b} := by
    refine sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    have h₁ : a-b ∈ L ⊔ Ideal.span {b} := le_sup_left (a:=L) (b:=Ideal.span {b}) hab
    have h₂ : b ∈ L ⊔ Ideal.span {b} :=
      (Ideal.span_singleton_le_iff_mem _).mp le_sup_right
    simpa only [sub_add_cancel] using add_mem h₁ h₂
  exact le_antisymm (hle _ _ h) (hle _ _ (by rw [←neg_sub]; exact neg_mem h))

theorem coprime_class (d : Ideal (𝓞 (ImagQuad D))) (hd : d ≠ 0)
    (C : ClassGroup (𝓞 (ImagQuad D))) :
    ∃ J : (Ideal (𝓞 (ImagQuad D)))⁰, ClassGroup.mk0 J = C ∧ IsCoprime J.val d ∧
      (J.val.absNorm : ℝ) ≤ (4 * D * d.absNorm * (2 * D) : ℝ) ^ 2 := by
  have hD : 1 ≤ (D : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne D))
  by_cases htop : d = ⊤
  · obtain ⟨J, hJ, h⟩ := basic_class C
    subst d
    refine ⟨J, hJ, Ideal.isCoprime_iff_sup_eq.mpr (sup_top_eq _), ?_⟩
    rw [Ideal.absNorm_top, Nat.cast_one, mul_one]
    have hh : 4 * (D : ℝ) ≤ 4 * D * (2 * D) := le_mul_of_one_le_right (by positivity) (by linarith)
    exact (show (J.val.absNorm : ℝ) ≤ 4 * D by exact_mod_cast h).trans
      (hh.trans (le_self_pow₀ (by linarith) (by decide)))
  obtain ⟨A, hclass, habs⟩ := basic_class C⁻¹
  let L := A.val * d
  have hA := nonZeroDivisors.coe_ne_zero A
  have hL : L ≠ 0 := mul_ne_zero hA hd
  obtain ⟨x, hx⟩ := IsDedekindDomain.exists_sup_span_eq (Ideal.mul_le_left : L ≤ A.val) hL
  obtain ⟨y, hdy, hheight⟩ := bounded_reduction x (CMGold.absNorm_pos hL)
  have hy : A.val * d ⊔ Ideal.span {y} = A.val :=
    (sup_span_congr L (L.mem_of_dvd hdy (Ideal.absNorm_mem L))).trans hx
  have hy0 : y ≠ 0 := by
    intro hz
    rw [hz, Ideal.span_singleton_eq_bot.mpr rfl, sup_bot_eq, mul_eq_left₀ hA, Ideal.one_eq_top] at hy
    exact htop hy
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr (le_sup_right.trans_eq hy)
  have hJ0 : J ≠ 0 := by
    intro hz
    exact hy0 (Ideal.span_singleton_eq_bot.mp (by simpa [hz] using hJ))
  have hcop : IsCoprime J d := by
    rw [hJ,←Ideal.mul_sup,mul_eq_left₀ hA,Ideal.one_eq_top,sup_comm] at hy
    exact Ideal.isCoprime_iff_sup_eq.mpr hy
  refine ⟨⟨J,mem_nonZeroDivisors_of_ne_zero hJ0⟩,?_,hcop,?_⟩
  · have he : (ClassGroup.mk0 A)⁻¹ = C := by rw [hclass, inv_inv]
    apply Eq.trans _ he
    exact ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨y,hy0,(mul_comm _ _).trans hJ.symm⟩
  · have hdiv : J ∣ spanI y := by rw [spanI,hJ]; exact dvd_mul_left _ _
    have hn : 0 < (spanI y).absNorm :=
      Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (mt spanI_eq_zero.mp hy0))
    have hle := Nat.le_of_dvd hn (map_dvd Ideal.absNorm hdiv)
    rw [absNorm_spanI] at hle
    unfold L at hheight
    rw [map_mul, Nat.cast_mul] at hheight
    refine (Nat.cast_le.mpr hle).trans ?_
    rw [← quad_norm_sq]
    have hsize : (A.val.absNorm : ℝ) ≤ 4 * D := by exact_mod_cast habs
    exact pow_le_pow_left₀ (norm_nonneg _) (hheight.trans (by gcongr)) _

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform
