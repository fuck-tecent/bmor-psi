import Conjectures.Goldbach.Anon16Fermat7p11.Part5Wild

/- Class group reduction adapted from the D0 builder's Part7QIdeal and
Part7QTests. For C the prime 7 cannot be discarded by this argument. -/
noncomputable section
namespace F711.Descent
open NumberField IsDedekindDomain
open D0 (trivial_iff ClTwo)
open scoped nonZeroDivisors

abbrev ClModTwo := D0.SC (ClassGroup O)
abbrev cls2 : (Ideal O)⁰ →* ClModTwo :=
  (QuotientGroup.mk' _).comp ClassGroup.mk0

theorem class_square_card {G : Type} [CommGroup G] [Finite G] :
    Nat.card {x : G // x^2 = 1} = Nat.card (D0.SC G) := by
  let f : G →* G := powMonoidHom 2
  have h := f.ker.card_eq_card_quotient_mul_card_subgroup
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv, Nat.mul_comm] at h
  have h' := f.range.card_eq_card_quotient_mul_card_subgroup
  exact mul_right_cancel₀ (Nat.card_pos (α := f.range)).ne' (h.symm.trans h')

theorem class_square_of_odd (I : (Ideal O)⁰) {n : ℕ} (hn : Odd n)
    (h : Submodule.IsPrincipal (I.val^n : Ideal O)) : cls2 I = 1 := by
  have he : ClassGroup.mk0 I ^ n = 1 := by
    rw [← map_pow,ClassGroup.mk0_eq_one_iff]
    exact h
  obtain ⟨k,hk⟩ := hn
  apply (trivial_iff (ClassGroup.mk0 I)).mpr
  refine ⟨ClassGroup.mk0 I ^ (k+1), ?_⟩
  rw [← pow_mul, show (k+1)*2 = n+1 by omega, pow_succ,he,one_mul]

theorem class_bad (I : (Ideal O)⁰) (hi : I.val.IsPrime) (h : (22:O) ∈ I.val) :
    cls2 I = 1 := by
  let v : HeightOneSpectrum O := ⟨I.val,hi,nonZeroDivisors.coe_ne_zero I⟩
  obtain ⟨p,hr,hv⟩ : ∃ p : ℕ, (p = 2 ∨ p = 11) ∧ (p:O) ∈ v.asIdeal := by
    rw [show (22:O) = 2*11 by norm_num] at h
    rcases hi.mem_or_mem h with h₂|h₁₁
    · exact ⟨2,by decide,by simpa [v] using h₂⟩
    · exact ⟨11,by decide,by simpa [v] using h₁₁⟩
  have hnorm := (unique_above v hr hv).2
  have hd : v.asIdeal^11 ∣ Ideal.span {(p:O)} := by
    rcases hr with rfl|rfl
    · exact ramified_two v (by simpa using hv)
    · exact ramified_eleven v (by simpa using hv)
  obtain ⟨J,hJ⟩ := hd
  have hn : Ideal.absNorm (Ideal.span {(p:O)}) = Ideal.absNorm (v.asIdeal^11) := by
    rw [Ideal.absNorm_span_singleton,Algebra.norm_natCast,NumberField.RingOfIntegers.rank,
      absolute_degree,Int.natAbs_pow,Int.natAbs_natCast,map_pow,hnorm,← pow_mul]
  rw [hJ,map_mul] at hn
  have hp : Ideal.absNorm (v.asIdeal^11) ≠ 0 := by
    rw [map_pow,hnorm]
    rcases hr with rfl|rfl <;> norm_num
  have hj : J = ⊤ := Ideal.absNorm_eq_one_iff.mp (mul_left_cancel₀ hp
    (hn.trans (mul_one _).symm))
  rw [hj,Ideal.mul_top] at hJ
  exact class_square_of_odd I (n := 11) (by decide) ⟨p,hJ.symm⟩

def minkowski : ℝ :=
  (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces L *
    ((Nat.factorial (Module.finrank ℚ L) : ℝ) / (Module.finrank ℚ L : ℝ) ^
      Module.finrank ℚ L * Real.sqrt |(NumberField.discr L : ℝ)|)

/-- To bound the class contribution, only prime ideals away from 22
with norm at most the Minkowski bound need be tested modulo squares. -/
theorem class_cover (H : Subgroup ClModTwo)
    (h : ∀ I : (Ideal O)⁰, I.val.IsPrime → (22:O) ∉ I.val →
      (Ideal.absNorm I.val : ℝ) ≤ minkowski → cls2 I ∈ H) : H = ⊤ := by
  have bound (I : Ideal O) : ∀ hi : I ∈ (Ideal O)⁰,
      (Ideal.absNorm I : ℝ) ≤ minkowski → cls2 ⟨I,hi⟩ ∈ H := by
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ =>
      intro hi
      exact False.elim (nonZeroDivisors.ne_zero hi rfl)
    | h₂ I hu =>
      intro hi _
      have ht : (⟨I,hi⟩ : (Ideal O)⁰) = 1 :=
        Subtype.ext ((Ideal.isUnit_iff.mp hu).trans Ideal.one_eq_top.symm)
      rw [ht,map_one]
      exact H.one_mem
    | h₃ I P hi hp ih =>
      intro hm hn
      let A : (Ideal O)⁰ := ⟨I,mem_nonZeroDivisors_of_ne_zero hi⟩
      let B : (Ideal O)⁰ := ⟨P,mem_nonZeroDivisors_of_ne_zero hp.ne_zero⟩
      have hlo : 0 < Ideal.absNorm (P*I) := Ideal.absNorm_pos_of_nonZeroDivisors ⟨_,hm⟩
      have hb (J : Ideal O) (hj : J ∣ P*I) : (Ideal.absNorm J : ℝ) ≤ minkowski :=
        (Nat.cast_le.mpr (Nat.le_of_dvd hlo (map_dvd Ideal.absNorm hj))).trans hn
      have hA : cls2 A ∈ H := ih A.prop (hb _ (dvd_mul_left _ _))
      have hB : cls2 B ∈ H := by
        have hP : B.val.IsPrime := Ideal.isPrime_of_prime hp
        by_cases hbad : (22:O) ∈ B.val
        · rw [class_bad B hP hbad]; exact H.one_mem
        exact h B hP hbad (hb _ (dvd_mul_right _ _))
      change cls2 (B*A) ∈ H
      rw [map_mul]
      exact H.mul_mem hB hA
  apply top_unique
  intro c _
  obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective _ c
  obtain ⟨I,hI,hb⟩ := NumberField.exists_ideal_in_class_of_norm_le x
  rw [← hx, ← hI]
  exact bound I.val I.prop hb

theorem class_two_card (H : Subgroup ClModTwo)
    (h : ∀ I : (Ideal O)⁰, I.val.IsPrime → (22:O) ∉ I.val →
      (Ideal.absNorm I.val : ℝ) ≤ minkowski → cls2 I ∈ H) :
    Nat.card (ClTwo L) = Nat.card H := by
  rw [class_cover H h, Subgroup.card_top]
  exact class_square_card

/-- The small-prime check can use a square multiple of the ideal. -/
theorem class_of_principal_multiple (I J : (Ideal O)⁰)
    (h : Submodule.IsPrincipal (I.val * J.val ^ 2 : Ideal O)) :
    cls2 I = 1 := by
  have he : ClassGroup.mk0 (I*J^2) = 1 := (ClassGroup.mk0_eq_one_iff _).mpr h
  rw [map_mul,map_pow] at he
  apply (trivial_iff (ClassGroup.mk0 I)).mpr
  exact ⟨(ClassGroup.mk0 J)⁻¹, by rw [inv_pow]; exact (eq_inv_of_mul_eq_one_left he).symm⟩

theorem class_two_of_principal_multiples
    (h : ∀ I : (Ideal O)⁰, I.val.IsPrime → (22:O) ∉ I.val →
      (Ideal.absNorm I.val : ℝ) ≤ minkowski →
      ∃ J : (Ideal O)⁰, Submodule.IsPrincipal (I.val * J.val ^ 2 : Ideal O)) :
    Nat.card (ClTwo L) = 1 := by
  have h' : Nat.card (ClTwo L) = Nat.card (⊥ : Subgroup ClModTwo) := by
    apply class_two_card
    intro I hi hp hn
    obtain ⟨J,hJ⟩ := h I hi hp hn
    exact Subgroup.mem_bot.mpr (class_of_principal_multiple I J hJ)
  rw [h',Subgroup.card_bot]

end F711.Descent
end
