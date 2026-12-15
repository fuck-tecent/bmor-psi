import Conjectures.Goldbach.Anon16Fermat7p11.Part7QBad

noncomputable section
namespace F711.D0
open NumberField IsDedekindDomain
open scoped nonZeroDivisors
local instance : Fact (Irreducible d0) := ⟨Descent.d0_irreducible⟩
local instance : Module.Finite K L := (AdjoinRoot.powerBasis Descent.d0_irreducible.ne_zero).finite
local instance : NumberField L := NumberField.of_module_finite K L

abbrev ClModTwo := SC (ClassGroup O)
abbrev cls2 : (Ideal O)⁰ →* ClModTwo :=
  (QuotientGroup.mk' _).comp ClassGroup.mk0

theorem class_square_card {G : Type} [CommGroup G] [Finite G] :
    Nat.card {x : G // x^2 = 1} = Nat.card (SC G) := by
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

/-- The ideals over 2, 7 and 11 are trivial modulo squares, independently
of the class number. -/
theorem class_bad (I : (Ideal O)⁰) (hi : I.val.IsPrime) (h : (154:O) ∈ I.val) :
    cls2 I = 1 := by
  let v : HeightOneSpectrum O := ⟨I.val,hi,nonZeroDivisors.coe_ne_zero I⟩
  obtain ⟨p,hr,hv⟩ : ∃ p : ℕ, (p = 2 ∨ p = 7 ∨ p = 11) ∧ (p:O) ∈ v.asIdeal := by
    rw [show (154:O) = 2*(7*11) by norm_num] at h
    rcases hi.mem_or_mem h with h₂|h'
    · exact ⟨2,by decide,by simpa [v] using h₂⟩
    rcases hi.mem_or_mem h' with h₇|h₁₁
    · exact ⟨7,by decide,by simpa [v] using h₇⟩
    · exact ⟨11,by decide,by simpa [v] using h₁₁⟩
  apply class_square_of_odd I (n := if p = 7 then 33 else 11) (by split <;> decide)
  exact ⟨p, (factor_above v hr hv).1⟩

def minkowski : ℝ :=
  (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces L *
    ((Nat.factorial (Module.finrank ℚ L) : ℝ) / (Module.finrank ℚ L : ℝ) ^
      Module.finrank ℚ L * Real.sqrt |(NumberField.discr L : ℝ)|)

/-- To bound the class contribution, only prime ideals away from 154
with norm at most the Minkowski bound need be tested modulo squares. -/
theorem class_cover (H : Subgroup ClModTwo)
    (h : ∀ I : (Ideal O)⁰, I.val.IsPrime → (154:O) ∉ I.val →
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
        by_cases hbad : (154:O) ∈ B.val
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
    (h : ∀ I : (Ideal O)⁰, I.val.IsPrime → (154:O) ∉ I.val →
      (Ideal.absNorm I.val : ℝ) ≤ minkowski → cls2 I ∈ H) :
    Nat.card (ClTwo L) = Nat.card H := by
  rw [class_cover H h, Subgroup.card_top]
  exact class_square_card

end F711.D0
end
