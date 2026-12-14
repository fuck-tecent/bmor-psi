import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYPrincipalAngular
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYRayPrimeTheorem
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYHeckeStrip
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYRayShortInterval

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

namespace MaynardFiniteRay

open NumberField CMGold MaynardClassOrbit MaynardClassChar Filter Finset
open scoped Classical Topology nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K] {d : Ideal (𝓞 K)}
variable {χ : MulChar (𝓞 K ⧸ d) ℂ} {ξ : Ideal (𝓞 K) →*₀ ℂ}

theorem Realizes.twist (h : Realizes χ ξ) (ψ : Character K) : Realizes χ (idealTwist ψ * ξ) := by
  intro x hx
  have hn := mt spanI_eq_zero.mp hx
  have he : idealClass (spanI x) = 1 := by
    rw [idealClass_eq hn, ClassGroup.mk0_eq_one_iff]
    exact ⟨⟨x,rfl⟩⟩
  change idealTwist ψ (spanI x) * ξ (spanI x) = _
  rw [idealTwist_apply _ hn, he, map_one, one_mul,h x hx]

theorem class_fourier_weight (ξ : Ideal (𝓞 K) →*₀ ℂ) (C : ClassGroup (𝓞 K)) (X : ℕ) :
    (∑ D, dual K D C⁻¹ * ∑ J ∈ idealBall K X with J.absNorm.Prime,
      (idealTwist (dual K D) * ξ) J) =
        (classNumber K:ℂ) * ∑ J ∈ degreeOneClass C X, ξ J := by
  simp only [mul_sum,degreeOneClass]
  rw [sum_comm,sum_filter (p := fun J => idealClass J = C)]
  apply sum_congr rfl
  intro J hJ
  have hj := (mem_idealBall.mp (mem_filter.mp hJ).1).1
  have he (D : ClassGroup (𝓞 K)) : dual K D C⁻¹ * (idealTwist (dual K D) * ξ) J =
      dual K D (C⁻¹ * idealClass J) * ξ J := by
    change dual K D C⁻¹ * (idealTwist (dual K D) J * ξ J) = _
    rw [idealTwist_apply _ hj, ← mul_assoc, ← map_mul]
  rw [sum_congr rfl (fun D _ => he D),← sum_mul,sum_dual,inv_mul_eq_one]
  by_cases hc : idealClass J = C
  · simp [hc]
  simp [hc,Ne.symm hc]

theorem ray_class_mean (h : Realizes χ ξ) (hd : d ≠ 0) (hχ : χ ≠ 1)
    (C : ClassGroup (𝓞 K)) :
    Tendsto (fun x : ℝ =>
      (∑ J ∈ degreeOneClass C ⌊x⌋₊, ξ J) * (Real.log x:ℂ) / (x:ℂ)) atTop (𝓝 0) := by
  have ht := (tendsto_finsetSum univ (fun D _ =>
    (finite_ray_prime (h.twist (dual K D)) hd hχ).const_mul (dual K D C⁻¹))).div_const (classNumber K:ℂ)
  simp only [mul_zero,sum_const_zero,zero_div] at ht
  apply ht.congr
  intro x
  have hn : (classNumber K:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (classNumber_ne_zero K)
  simp_rw [← mul_div_assoc, ← mul_assoc, ← sum_div, ← sum_mul, class_fourier_weight]
  rw [mul_assoc, mul_div_assoc, mul_div_cancel_left₀ _ hn]

def generatorResidue (J : (Ideal (𝓞 K))⁰) (a : (𝓞 K ⧸ d)ˣ) (I : Ideal (𝓞 K)) : Prop :=
  ∃ z : 𝓞 K, I * J.val = spanI z ∧ Ideal.Quotient.mk d z = a.val

def primeGeneratorSet (J : (Ideal (𝓞 K))⁰) (a : (𝓞 K ⧸ d)ˣ) (X : ℕ) :
    Finset (Ideal (𝓞 K)) :=
  (idealBall K X).filter (fun I => I.absNorm.Prime ∧ generatorResidue J a I)

omit [NumberField K] in
theorem generator_iff_unit (J : (Ideal (𝓞 K))⁰) (a : (𝓞 K ⧸ d)ˣ) {I : Ideal (𝓞 K)}
    {z : 𝓞 K} (hz : I * J.val = spanI z) :
    generatorResidue J a I ↔ ∃ u : (𝓞 K)ˣ, Ideal.Quotient.mk d (z*u) = a.val := by
  constructor
  · rintro ⟨y,hy,ha⟩
    obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (hz.symm.trans hy)
    exact ⟨u,by rw [hu,ha]⟩
  · rintro ⟨u,hu⟩
    exact ⟨z*u,hz.trans (Ideal.span_singleton_eq_span_singleton.mpr ⟨u,rfl⟩),hu⟩

theorem primeGeneratorSet_eq (J : (Ideal (𝓞 K))⁰) (a : (𝓞 K ⧸ d)ˣ) (X : ℕ) :
    primeGeneratorSet J a X =
      (degreeOneClass (ClassGroup.mk0 J)⁻¹ X).filter (generatorResidue J a) := by
  ext I
  simp only [primeGeneratorSet,degreeOneClass,mem_filter]
  constructor
  · rintro ⟨hi,hp,hg⟩
    refine ⟨⟨⟨hi,hp⟩,?_⟩,hg⟩
    have hn := (mem_idealBall.mp hi).1
    rw [idealClass_eq hn]
    obtain ⟨z,hz,_⟩ := hg
    refine ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨z,?_,hz⟩
    exact fun h => mul_ne_zero hn (nonZeroDivisors.coe_ne_zero J) (hz.trans (spanI_eq_zero.mpr h))
  · exact fun h => ⟨h.1.1.1,h.1.1.2,h.2⟩

end
end MaynardFiniteRay

namespace MaynardFiniteRay

open NumberField CMGold MaynardClassOrbit MaynardClassChar Finset Filter
open scoped Classical nonZeroDivisors Topology

variable {K : Type} [Field K] [NumberField K] {d : Ideal (𝓞 K)}
  {ξ : Ideal (𝓞 K) →*₀ ℂ}

private theorem principal_ray_term (h : Realizes (1 : MulChar (𝓞 K ⧸ d) ℂ) ξ)
    (J : (Ideal (𝓞 K))⁰) (hc : IsCoprime J.val d) {N : ℕ} {I : Ideal (𝓞 K)}
    (hi : I ∈ degreeOneClass (ClassGroup.mk0 J)⁻¹ N) :
    1 - ξ J.val * ξ I = if I ∣ d then 1 else 0 := by
  obtain ⟨hi',he⟩ := mem_filter.mp hi
  obtain ⟨hb,hp⟩ := mem_filter.mp hi'
  have h0 := (mem_idealBall.mp hb).1
  have hI := UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (Ideal.irreducible_of_irreducible_absNorm ((Nat.irreducible_iff_nat_prime _).mpr hp))
  by_cases hd : I ∣ d
  · have hz : ξ I = 0 := by
      by_contra hne
      exact hI.not_isUnit (((h.support h0).mp hne).isUnit_of_dvd hd)
    simp [hd,hz]
  have hcop : IsCoprime I d := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hne
    have hm := (Ideal.isPrime_of_prime hI).isMaximal h0
    have heq : I = I ⊔ d := hm.eq_of_le hne le_sup_left
    exact hd (Ideal.dvd_iff_le.mpr (le_sup_right.trans_eq heq.symm))
  rw [idealClass_eq h0] at he
  obtain ⟨x,hx,hm⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp he
  change I * J.val = spanI x at hm
  have hxunit := (unit_residue x (d:=d)).mpr (hm ▸ hcop.mul_left hc)
  rw [mul_comm,←map_mul,hm,h x hx,MulChar.one_apply hxunit,sub_self,ite_eq_right hd]

theorem principal_ray_class_error_eq (h : Realizes (1 : MulChar (𝓞 K ⧸ d) ℂ) ξ)
    (J : (Ideal (𝓞 K))⁰) (hc : IsCoprime J.val d) (N : ℕ) :
    let S := degreeOneClass (ClassGroup.mk0 J)⁻¹ N
    (S.card:ℂ) - ξ J.val * (∑ I ∈ S, ξ I) = ((S.filter fun I => I ∣ d).card:ℂ) := by
  intro S
  have hone : (S.card:ℂ) = ∑ _I ∈ S, (1:ℂ) := by simp
  rw [hone,mul_sum,← sum_sub_distrib,← sum_boole]
  exact sum_congr rfl fun _ hi => principal_ray_term h J hc hi

theorem principal_ray_class_error (hd : d ≠ 0)
    (h : Realizes (1 : MulChar (𝓞 K ⧸ d) ℂ) ξ)
    (J : (Ideal (𝓞 K))⁰) (hc : IsCoprime J.val d) (N : ℕ) :
    let S := degreeOneClass (ClassGroup.mk0 J)⁻¹ N
    ‖(S.card:ℂ) - ξ J.val * (∑ I ∈ S, ξ I)‖ ≤ ((idealDivisors d).card:ℝ) := by
  intro S
  rw [principal_ray_class_error_eq h J hc N,Complex.norm_natCast]
  apply Nat.cast_le.mpr
  exact card_le_card (fun _ hi => (mem_idealDivisors hd).mpr (mem_filter.mp hi).2)

theorem principal_ray_class_mean (hd : d ≠ 0)
    (h : Realizes (1 : MulChar (𝓞 K ⧸ d) ℂ) ξ)
    (J : (Ideal (𝓞 K))⁰) (hc : IsCoprime J.val d) :
    Tendsto (fun x : ℝ => (ξ J.val * (∑ I ∈ degreeOneClass (ClassGroup.mk0 J)⁻¹ ⌊x⌋₊, ξ I)) *
      (Real.log x:ℂ) / (x:ℂ)) atTop (𝓝 ((classNumber K:ℂ)⁻¹)) := by
  let S := fun x : ℝ => degreeOneClass (ClassGroup.mk0 J)⁻¹ ⌊x⌋₊
  have hl : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
  have ht := hl.const_mul ((idealDivisors d).card:ℝ)
  rw [mul_zero] at ht
  have he : Tendsto (fun x : ℝ => (((S x).card:ℂ) - ξ J.val * ∑ I ∈ S x, ξ I) *
      (Real.log x : ℂ) / x) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ ht
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    have hlog := Real.log_nonneg hx
    have hx0 := zero_le_one.trans hx
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg hlog,
      Complex.norm_real,Real.norm_of_nonneg hx0, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (principal_ray_class_error hd h J hc ⌊x⌋₊) (div_nonneg hlog hx0)
  have hcount := (prime_class_count (ClassGroup.mk0 J)⁻¹).ofReal
  rw [Complex.ofReal_inv,Complex.ofReal_natCast] at hcount
  have hfinal := hcount.sub he
  rw [sub_zero] at hfinal
  apply hfinal.congr
  intro x
  rw [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,← sub_div,← sub_mul,
    sub_sub_cancel]

end MaynardFiniteRay

namespace MaynardFiniteRay

open NumberField Finset
open scoped Classical

noncomputable section

variable {K : Type} [Field K] (d : Ideal (𝓞 K))

def unitImage : Subgroup (𝓞 K ⧸ d)ˣ :=
  (Units.map (Ideal.Quotient.mk d).toMonoidHom).range

abbrev Residues := (𝓞 K ⧸ d)ˣ ⧸ unitImage d

variable [Fintype (𝓞 K ⧸ d)]

def residueDual : Residues d ≃* (Residues d →* ℂ) :=
  let : NeZero (Monoid.exponent (Residues d)) := ⟨Monoid.exponent_ne_zero_of_finite (G:=Residues d)⟩
  (MonoidHom.toHomUnitsMulEquiv.trans
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (Residues d) ℂ).some).symm

def residueCharacter (T : Residues d) : MulChar (𝓞 K ⧸ d) ℂ :=
  MulChar.ofUnitHom ((MonoidHom.toHomUnitsMulEquiv (residueDual d T)).comp
    (QuotientGroup.mk' (unitImage d)))

theorem residueCharacter_apply (T : Residues d) (x : (𝓞 K ⧸ d)ˣ) :
    residueCharacter d T x = residueDual d T (QuotientGroup.mk' (unitImage d) x) := by
  rw [residueCharacter,MulChar.ofUnitHom_coe]
  rfl

theorem residueCharacter_unit (T : Residues d) (u : (𝓞 K)ˣ) :
    residueCharacter d T (Ideal.Quotient.mk d (u : 𝓞 K)) = 1 := by
  let v := Units.map (Ideal.Quotient.mk d).toMonoidHom u
  have hv : QuotientGroup.mk' (unitImage d) v = 1 :=
    (QuotientGroup.eq_one_iff v).mpr (MonoidHom.mem_range.mpr ⟨u,rfl⟩)
  change residueCharacter d T (v : 𝓞 K ⧸ d) = 1
  rw [residueCharacter_apply,hv,map_one]

theorem residueCharacter_one : residueCharacter d 1 = 1 := by
  apply MulChar.ext
  intro x
  rw [residueCharacter_apply,map_one,MonoidHom.one_apply,MulChar.one_apply_coe]

theorem residueCharacter_ne_one {T : Residues d} (hT : T ≠ 1) : residueCharacter d T ≠ 1 := by
  intro ht
  apply hT
  apply (residueDual d).injective
  rw [map_one]
  apply MonoidHom.ext
  intro c
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (unitImage d) c
  rw [← residueCharacter_apply,ht,MulChar.one_apply_coe,MonoidHom.one_apply]

theorem sum_residueDual (C : Residues d) :
    ∑ T, residueDual d T C = if C = 1 then (Fintype.card (Residues d) : ℂ) else 0 := by
  by_cases h : C = 1
  · simp [h]
  rw [ite_eq_right h]
  let : NeZero (Monoid.exponent (Residues d)) := ⟨Monoid.exponent_ne_zero_of_finite (G:=Residues d)⟩
  obtain ⟨χ,hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ ℂ h
  let D := (residueDual d).symm ((Units.coeHom ℂ).comp χ)
  have hd : residueDual d D C ≠ 1 := by
    dsimp only [D]
    rw [MulEquiv.apply_symm_apply]
    exact fun he => hχ (Units.ext he)
  apply eq_zero_of_mul_eq_self_left hd
  rw [mul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft D)
  intro T
  rw [Equiv.coe_mulLeft,map_mul,MonoidHom.mul_apply]

omit [Fintype (𝓞 K ⧸ d)] in
theorem residue_eq_iff (a b : (𝓞 K ⧸ d)ˣ) :
    QuotientGroup.mk' (unitImage d) b = QuotientGroup.mk' (unitImage d) a ↔
      ∃ u : (𝓞 K)ˣ, (b : 𝓞 K ⧸ d) * Ideal.Quotient.mk d (u : 𝓞 K) = (a : 𝓞 K ⧸ d) := by
  change (QuotientGroup.mk b : Residues d) = QuotientGroup.mk a ↔ _
  rw [QuotientGroup.eq,unitImage,MonoidHom.mem_range]
  apply exists_congr
  intro u
  rw [eq_inv_mul_iff_mul_eq, Units.ext_iff]
  rfl

theorem residue_orthogonality (a : (𝓞 K ⧸ d)ˣ) (x : 𝓞 K) :
    ∑ T, residueCharacter d T (↑(a⁻¹)) * residueCharacter d T (Ideal.Quotient.mk d x) =
      if (∃ u : (𝓞 K)ˣ, Ideal.Quotient.mk d (x*u) = (a : 𝓞 K ⧸ d))
      then (Fintype.card (Residues d):ℂ) else 0 := by
  by_cases h : IsUnit (Ideal.Quotient.mk d x)
  · obtain ⟨b,hb⟩ := h
    have he : QuotientGroup.mk' (unitImage d) (a⁻¹ * b) = 1 ↔
        ∃ u : (𝓞 K)ˣ, Ideal.Quotient.mk d (x*u) = (a : 𝓞 K ⧸ d) := by
      rw [map_mul,map_inv,inv_mul_eq_one,eq_comm,residue_eq_iff]
      simp only [map_mul,hb]
    calc
      _ = ∑ T, residueDual d T (QuotientGroup.mk' (unitImage d) (a⁻¹*b)) := by
        apply sum_congr rfl
        intro T _
        rw [←hb,residueCharacter_apply,residueCharacter_apply,map_mul,map_mul]
      _ = _ := by rw [sum_residueDual]; simp only [he]
  · have he : ¬∃ u : (𝓞 K)ˣ, Ideal.Quotient.mk d (x*u) = (a : 𝓞 K ⧸ d) := by
      rintro ⟨u,hu⟩
      rw [map_mul] at hu
      exact h (isUnit_of_mul_isUnit_left (hu.symm ▸ a.isUnit))
    rw [ite_eq_right he]
    exact sum_eq_zero fun T _ => by rw [MulChar.map_nonunit _ h,mul_zero]

end
end MaynardFiniteRay

namespace MaynardFiniteRay

open NumberField CMGold MaynardClassOrbit MaynardClassChar Filter Finset
open scoped Classical Topology nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K] {d : Ideal (𝓞 K)}

section Characters
variable [Fintype (𝓞 K ⧸ d)]

theorem residue_fourier_sum (ξ : Residues d → Ideal (𝓞 K) →*₀ ℂ)
    (hξ : ∀ T, Realizes (residueCharacter d T) (ξ T)) (J : (Ideal (𝓞 K))⁰)
    (a : (𝓞 K ⧸ d)ˣ) (X : ℕ) :
    (∑ T, residueCharacter d T (↑(a⁻¹)) * (ξ T J.val *
      ∑ I ∈ degreeOneClass (ClassGroup.mk0 J)⁻¹ X, ξ T I)) =
        (Fintype.card (Residues d):ℂ) * (primeGeneratorSet J a X).card := by
  rw [primeGeneratorSet_eq,← sum_boole]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro I hI
  obtain ⟨hi,hc⟩ := mem_filter.mp hI
  have hn := (mem_idealBall.mp (mem_filter.mp hi).1).1
  rw [idealClass_eq hn] at hc
  obtain ⟨z,hz,he⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp hc
  have hw (T : Residues d) : ξ T J.val * ξ T I = residueCharacter d T (Ideal.Quotient.mk d z) := by
    rw [mul_comm,← map_mul]
    change I * J.val = spanI z at he
    rw [he,hξ T z hz]
  simp_rw [hw]
  rw [residue_orthogonality, generator_iff_unit J a he]
  split <;> simp

private theorem residue_single_mean (hd : d ≠ 0) (J : (Ideal (𝓞 K))⁰) (hc : IsCoprime J.val d)
    (a : (𝓞 K ⧸ d)ˣ) (T : Residues d) (ξ : Ideal (𝓞 K) →*₀ ℂ)
    (hξ : Realizes (residueCharacter d T) ξ) :
    Tendsto (fun x : ℝ => residueCharacter d T (↑(a⁻¹)) * (ξ J.val *
      ∑ I ∈ degreeOneClass (ClassGroup.mk0 J)⁻¹ ⌊x⌋₊, ξ I) * (Real.log x:ℂ) / (x:ℂ))
      atTop (𝓝 (if T=1 then (classNumber K:ℂ)⁻¹ else 0)) := by
  by_cases hT : T = 1
  · subst T
    rw [residueCharacter_one] at hξ
    simp only [residueCharacter_one, MulChar.one_apply_coe,one_mul,↓reduceIte]
    exact principal_ray_class_mean hd hξ J hc
  have h := (ray_class_mean hξ hd (residueCharacter_ne_one d hT) (ClassGroup.mk0 J)⁻¹).const_mul
    (residueCharacter d T (↑(a⁻¹)) * ξ J.val)
  rw [mul_zero] at h
  rw [ite_eq_right hT]
  exact h.congr fun x => by ring

theorem prime_generator_limit_complex (hd : d ≠ 0) (J : (Ideal (𝓞 K))⁰)
    (hc : IsCoprime J.val d) (a : (𝓞 K ⧸ d)ˣ) :
    Tendsto (fun x : ℝ => ((primeGeneratorSet J a ⌊x⌋₊).card:ℂ) * (Real.log x:ℂ) / (x:ℂ))
      atTop (𝓝 ((classNumber K:ℂ)⁻¹ / Fintype.card (Residues d))) := by
  choose ξ hξ using fun T => exists_realizing (residueCharacter d T) (residueCharacter_unit d T)
  have ht := (tendsto_finsetSum univ (fun T _ =>
    residue_single_mean hd J hc a T (ξ T) (hξ T))).div_const (Fintype.card (Residues d):ℂ)
  rw [Fintype.sum_ite_eq' 1 (fun _ => (classNumber K:ℂ)⁻¹)] at ht
  apply ht.congr
  intro x
  have hn : (Fintype.card (Residues d):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [← sum_div, ← sum_mul, residue_fourier_sum ξ hξ J a, mul_assoc, mul_div_assoc,
    mul_div_cancel_left₀ _ hn]

end Characters

theorem prime_generator_limit (hd : d ≠ 0) (J : (Ideal (𝓞 K))⁰)
    (hc : IsCoprime J.val d) (a : (𝓞 K ⧸ d)ˣ) :
    Tendsto (fun x : ℝ => ((primeGeneratorSet J a ⌊x⌋₊).card:ℝ) * Real.log x / x)
      atTop (𝓝 (((classNumber K:ℝ) * Nat.card (Residues d))⁻¹)) := by
  let : Finite (𝓞 K ⧸ d) := Ring.HasFiniteQuotients.finiteQuotient hd
  let : Fintype (𝓞 K ⧸ d) := Fintype.ofFinite _
  apply tendsto_ofReal_iff.mp
  rw [Nat.card_eq_fintype_card]
  have he : (((((classNumber K:ℝ) * Fintype.card (Residues d))⁻¹):ℝ):ℂ) =
      (classNumber K:ℂ)⁻¹ / Fintype.card (Residues d) := by
    push_cast
    rw [mul_inv, div_eq_mul_inv]
  rw [he]
  simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast] using
    prime_generator_limit_complex hd J hc a

theorem principal_residue_prime_count (hd : d ≠ 0) (a : (𝓞 K ⧸ d)ˣ) :
    Tendsto (fun x : ℝ =>
      (((idealBall K ⌊x⌋₊).filter (fun I : Ideal (𝓞 K) => I.absNorm.Prime ∧
        ∃ z : 𝓞 K, I = Ideal.span {z} ∧ Ideal.Quotient.mk d z = a.val)).card:ℝ) * Real.log x / x)
      atTop (𝓝 (((classNumber K:ℝ) * Nat.card (Residues d))⁻¹)) := by
  have h := prime_generator_limit hd (1 : (Ideal (𝓞 K))⁰) isCoprime_one_left a
  apply h.congr
  intro x
  have he (I : Ideal (𝓞 K)) : generatorResidue (1 : (Ideal (𝓞 K))⁰) a I ↔
      ∃ z : 𝓞 K, I = Ideal.span {z} ∧ Ideal.Quotient.mk d z = a.val := by
    change (∃ z : 𝓞 K, I*1 = Ideal.span {z} ∧ Ideal.Quotient.mk d z = a.val) ↔ _
    rw [mul_one]
  simp only [primeGeneratorSet,he]

end
end MaynardFiniteRay

namespace MaynardFiniteRay

open NumberField CMGold MaynardClassOrbit MaynardClassChar Finset
open scoped Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {d : Ideal (𝓞 K)}

theorem class_fourier_vm (ξ : Ideal (𝓞 K) →*₀ ℂ) (C : ClassGroup (𝓞 K)) (X : ℕ) :
    (∑ D, dual K D C⁻¹ * ∑ J ∈ idealBall K X, (vm J : ℂ) * (idealTwist (dual K D) * ξ) J) =
      (classNumber K:ℂ) * ∑ J ∈ idealBall K X with idealClass J = C, (vm J : ℂ) * ξ J := by
  simp only [mul_sum]
  rw [sum_comm,sum_filter]
  apply sum_congr rfl
  intro J hJ
  have hj := (mem_idealBall.mp hJ).1
  have he (D : ClassGroup (𝓞 K)) :
      dual K D C⁻¹ * ((vm J : ℂ) * (idealTwist (dual K D) * ξ) J) =
      dual K D (C⁻¹ * idealClass J) * ((vm J : ℂ) * ξ J) := by
    change dual K D C⁻¹ * ((vm J : ℂ) * (idealTwist (dual K D) J * ξ J)) = _
    rw [idealTwist_apply _ hj,map_mul]
    ring
  rw [sum_congr rfl (fun D _ => he D),← sum_mul,sum_dual,inv_mul_eq_one]
  by_cases hc : idealClass J = C
  · simp [hc]
  simp [hc,Ne.symm hc]

theorem generator_filter_eq (J : (Ideal (𝓞 K))⁰) (a : (𝓞 K ⧸ d)ˣ) (X : ℕ) :
    (idealBall K X).filter (generatorResidue J a) =
      ((idealBall K X).filter (fun I => idealClass I = (ClassGroup.mk0 J)⁻¹)).filter
        (generatorResidue J a) := by
  ext I
  simp only [mem_filter]
  constructor
  · rintro ⟨hi,hg⟩
    refine ⟨⟨hi,?_⟩,hg⟩
    have hn := (mem_idealBall.mp hi).1
    rw [idealClass_eq hn]
    obtain ⟨z,hz,_⟩ := hg
    refine ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨z,?_,hz⟩
    exact fun h => mul_ne_zero hn (nonZeroDivisors.coe_ne_zero J) (hz.trans (spanI_eq_zero.mpr h))
  · exact fun h => ⟨h.1.1,h.2⟩

variable [Fintype (𝓞 K ⧸ d)]

theorem residue_fourier_vm (ξ : Residues d → Ideal (𝓞 K) →*₀ ℂ)
    (hξ : ∀ T, Realizes (residueCharacter d T) (ξ T)) (J : (Ideal (𝓞 K))⁰)
    (a : (𝓞 K ⧸ d)ˣ) (X : ℕ) :
    (∑ T, residueCharacter d T (↑(a⁻¹)) * (ξ T J.val *
      ∑ I ∈ idealBall K X with idealClass I = (ClassGroup.mk0 J)⁻¹, (vm I : ℂ) * ξ T I)) =
      (Fintype.card (Residues d):ℂ) * ∑ I ∈ idealBall K X with generatorResidue J a I, (vm I : ℂ) := by
  rw [generator_filter_eq, sum_filter (p := generatorResidue J a)]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro I hI
  obtain ⟨hi,hc⟩ := mem_filter.mp hI
  have hn := (mem_idealBall.mp hi).1
  rw [idealClass_eq hn] at hc
  obtain ⟨z,hz,he⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp hc
  change I * J.val = spanI z at he
  have hw (T : Residues d) : residueCharacter d T (↑(a⁻¹)) * (ξ T J.val * ((vm I : ℂ) * ξ T I)) =
      (residueCharacter d T (↑(a⁻¹)) * residueCharacter d T (Ideal.Quotient.mk d z)) * (vm I : ℂ) := by
    rw [← hξ T z hz,← he,map_mul]
    ring
  rw [sum_congr rfl (fun T _ => hw T),← sum_mul,residue_orthogonality, generator_iff_unit J a he]
  split <;> simp

end MaynardFiniteRay

namespace MaynardFiniteRay

open NumberField CMGold MaynardClassOrbit Finset Filter
open scoped Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {d : Ideal (𝓞 K)}
  {ξ : Ideal (𝓞 K) →*₀ ℂ}

private theorem noncoprime_power {P : Ideal (𝓞 K)} (hp : Prime P) {k N : ℕ}
    (hn : (P ^ k).absNorm ≤ N) (hm : ¬IsCoprime (P ^ k) d) :
    P ^ k ∣ d ^ ⌊Real.log (N:ℝ) / Real.log 2⌋₊ := by
  have hproper : P ⊔ d ≠ ⊤ := fun h => hm (Ideal.isCoprime_iff_sup_eq.mpr h).pow_left
  have he : P = P ⊔ d := ((Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero).eq_of_le
    hproper le_sup_left
  have hd : P ∣ d := Ideal.dvd_iff_le.mpr (le_sup_right.trans_eq he.symm)
  have hpow : 2^k ≤ N := by
    rw [map_pow] at hn
    exact (Nat.pow_le_pow_left (two_le_absNorm_of_prime hp) k).trans hn
  refine (pow_dvd_pow_of_dvd hd k).trans (pow_dvd_pow _ (Nat.le_floor ?_))
  rw [le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2)),←Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast hpow)

theorem vm_omitted_by_modulus (hd : d ≠ 0) {N : ℕ} (hN : 2 ≤ N)
    {S : Finset (Ideal (𝓞 K))} (hS : S ⊆ idealBall K N) :
    (∑ I ∈ S with ¬IsCoprime I d, vm I) ≤
      Real.log (N:ℝ) / Real.log 2 * Real.log (d.absNorm:ℝ) := by
  let m := ⌊Real.log (N:ℝ) / Real.log 2⌋₊
  let T := S.filter (fun I => ¬IsCoprime I d)
  have hm : d ^ m ≠ 0 := pow_ne_zero m hd
  have hs : T.filter IsPrimePow ⊆ idealDivisors (d ^ m) := by
    intro I hI
    obtain ⟨hT,P,k,hp,_,rfl⟩ := mem_filter.mp hI
    obtain ⟨hpS,hbad⟩ := mem_filter.mp hT
    exact (mem_idealDivisors hm).mpr (noncoprime_power hp (mem_idealBall.mp (hS hpS)).2 hbad)
  have hsupp (I) (_ : I ∈ T) (hv : vm I ≠ 0) : IsPrimePow I := by
    by_contra h
    exact hv (by rw [vm,dite_eq_right h])
  rw [←sum_filter_of_ne hsupp]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun I _ _ => vm_nonneg I)).trans ?_
  rw [sum_idealDivisors_vm hm,map_pow,Nat.cast_pow,Real.log_pow]
  have hlogN : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hlogd : 0 ≤ Real.log (d.absNorm:ℝ) := Real.log_nonneg (by exact_mod_cast absNorm_pos hd)
  exact mul_le_mul_of_nonneg_right (Nat.floor_le
    (div_nonneg hlogN (Real.log_nonneg (by norm_num)))) hlogd

theorem principal_ray_vm_error_eq (h : Realizes (1 : MulChar (𝓞 K ⧸ d) ℂ) ξ)
    (J : (Ideal (𝓞 K))⁰) (hc : IsCoprime J.val d) (N : ℕ) :
    let S := (idealBall K N).filter (fun I => idealClass I=(ClassGroup.mk0 J)⁻¹)
    (∑ I ∈ S, (vm I:ℂ)) - ξ J.val * (∑ I ∈ S, (vm I:ℂ) * ξ I) =
      ((∑ I ∈ S with ¬IsCoprime I d, vm I : ℝ):ℂ) := by
  intro S
  rw [mul_sum,←sum_sub_distrib,Complex.ofReal_sum,sum_filter (fun I => ¬IsCoprime I d)]
  apply sum_congr rfl
  intro I hi
  obtain ⟨hb,he⟩ := mem_filter.mp hi
  have hi0 := (mem_idealBall.mp hb).1
  by_cases hp : IsCoprime I d
  · rw [idealClass_eq hi0] at he
    obtain ⟨x,hx,hm⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp he
    change I*J.val = spanI x at hm
    have hu := (unit_residue x (d:=d)).mpr (hm ▸ hp.mul_left hc)
    have heq : ξ I * ξ J.val = 1 := by rw [←map_mul,hm,h x hx,MulChar.one_apply hu]
    rw [ite_eq_right (not_not.mpr hp),mul_comm (ξ J.val),mul_assoc,heq,mul_one,sub_self]
  · have hz : ξ I = 0 := by
      by_contra hne
      exact hp ((h.support hi0).mp hne)
    simp [hz,hp]

theorem principal_ray_vm_error (hd : d ≠ 0)
    (h : Realizes (1 : MulChar (𝓞 K ⧸ d) ℂ) ξ) (J : (Ideal (𝓞 K))⁰)
    (hc : IsCoprime J.val d) (N : ℕ) (hN : 2 ≤ N) :
    let S := (idealBall K N).filter (fun I => idealClass I=(ClassGroup.mk0 J)⁻¹)
    ‖(∑ I ∈ S, (vm I:ℂ)) - ξ J.val * (∑ I ∈ S, (vm I:ℂ) * ξ I)‖ ≤
      Real.log (N:ℝ) / Real.log 2 * Real.log (d.absNorm:ℝ) := by
  intro S
  rw [principal_ray_vm_error_eq h J hc N,Complex.norm_real,Real.norm_of_nonneg
    (sum_nonneg (fun I _ => vm_nonneg I))]
  exact vm_omitted_by_modulus hd hN (filter_subset ..)

theorem principal_ray_vm_log (hd : d ≠ 0)
    (h : Realizes (1 : MulChar (𝓞 K ⧸ d) ℂ) ξ) (J : (Ideal (𝓞 K))⁰)
    (hc : IsCoprime J.val d) (A : ℝ) (_hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop,
      let S := (idealBall K ⌊x⌋₊).filter (fun I => idealClass I=(ClassGroup.mk0 J)⁻¹)
      ‖(∑ I ∈ S, (vm I:ℂ)) - ξ J.val * (∑ I ∈ S, (vm I:ℂ) * ξ I)‖ ≤ B*x/(Real.log x)^A := by
  let c := Real.log (d.absNorm:ℝ) / Real.log 2
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hld : 0 ≤ Real.log (d.absNorm:ℝ) := Real.log_nonneg (by exact_mod_cast absNorm_pos hd)
  have hc0 : 0 ≤ c := div_nonneg hld hl.le
  refine ⟨c+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),OAI.LargePrimeGaps.eventually_log_rpow_le_rpow
    (A+1) zero_lt_one] with x hx hlog
  have hn : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hx0 : 0 < x := by linarith
  have hlx := Real.log_pos (show 1 < x by linarith)
  have hn0 : 0 < (⌊x⌋₊:ℝ) := by exact_mod_cast (show 0 < ⌊x⌋₊ by omega)
  have hm := Real.log_le_log hn0 (Nat.floor_le hx0.le)
  rw [Real.rpow_one, Real.rpow_add_one hlx.ne'] at hlog
  apply (principal_ray_vm_error hd h J hc _ hn).trans
  calc
    _ = c * Real.log (⌊x⌋₊:ℝ) := by unfold c; ring
    _ ≤ c * Real.log x := mul_le_mul_of_nonneg_left hm hc0
    _ ≤ _ := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlx A),mul_assoc,mul_comm (Real.log x)]
      exact mul_le_mul (by linarith) hlog (by positivity) (by positivity)

end MaynardFiniteRay

namespace MaynardFiniteRay

open NumberField CMGold MaynardClassOrbit MaynardClassChar MaynardHeckeBoundary
open Filter Finset Asymptotics MaynardIdealAnalytic
open scoped Classical Topology nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K] {d : Ideal (𝓞 K)}
variable {χ : MulChar (𝓞 K ⧸ d) ℂ} {ξ : Ideal (𝓞 K) →*₀ ℂ}

private def rate (A x : ℝ) := x / (Real.log x)^A

private theorem rate_iff (f : ℝ → ℂ) (A : ℝ) :
    f =O[atTop] rate A ↔ ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop,
      ‖f x‖ ≤ B*x/(Real.log x)^A := by
  rw [isBigO_iff']
  apply exists_congr
  intro B
  refine and_congr_right (fun _ => eventually_congr ?_)
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have hx0 := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  rw [rate,Real.norm_of_nonneg (by positivity),mul_div_assoc]

private theorem average_projection {ι : Type*} [Fintype ι] [One ι]
    {A : ℝ} {m : ℂ} (hm : m ≠ 0) (w : ι → ℂ) (F : ι → ℝ → ℂ)
    (f g : ℝ → ℂ) (hw : w 1 = 1)
    (hF : ∀ x : ℝ, (∑ i, w i * F i x) = m * f x)
    (h1 : (fun x => F 1 x - g x) =O[atTop] rate A)
    (h : ∀ i : ι, i ≠ 1 → F i =O[atTop] rate A) :
    (fun x => f x - g x / m) =O[atTop] rate A := by
  let H := fun i x => w i * F i x - if i=1 then g x else 0
  have hH (i : ι) : H i =O[atTop] rate A := by
    by_cases hi : i=1
    · subst i
      simpa only [H,hw,one_mul,↓reduceIte] using h1
    simpa only [H,ite_eq_right hi,sub_zero] using (h i hi).const_mul_left (w i)
  have hs := (IsBigO.sum (A:=H) (s:=univ) (fun i _ => hH i)).const_mul_left m⁻¹
  apply hs.congr _ (fun _ => rfl)
  intro x
  rw [Finset.sum_apply]
  simp only [H,sum_sub_distrib,hF,Fintype.sum_ite_eq' (1:ι) (fun _ => g x)]
  rw [mul_sub,inv_mul_cancel_left₀ hm,inv_mul_eq_div]

private theorem ray_class_nonprincipal (h : Realizes χ ξ) (hd : d ≠ 0) (hχ : χ ≠ 1)
    (C : ClassGroup (𝓞 K)) (A : ℝ) (hA : 0 < A) :
    (fun x : ℝ => ∑ J ∈ idealBall K ⌊x⌋₊ with idealClass J = C, (vm J:ℂ)*ξ J)
      =O[atTop] rate A := by
  let F (D : ClassGroup (𝓞 K)) (x : ℝ) :=
    ∑ J ∈ idealBall K ⌊x⌋₊, (vm J:ℂ) * (idealTwist (dual K D) * ξ) J
  have hf (D : ClassGroup (𝓞 K)) : F D =O[atTop] rate A :=
    (rate_iff _ _).mpr (finite_ray_log_saving (h.twist (dual K D)) hd hχ A hA)
  have hu : dual K 1 C⁻¹ = 1 := by rw [map_one, MonoidHom.one_apply]
  have hres := average_projection (Nat.cast_ne_zero.mpr (classNumber_ne_zero K))
    (fun D => dual K D C⁻¹) F _ (fun _ => 0) hu
    (fun x => class_fourier_vm ξ C ⌊x⌋₊) (by simpa using hf 1) (fun D _ => hf D)
  simpa only [zero_div,sub_zero] using hres

private theorem class_vm_error (C : ClassGroup (𝓞 K)) (A : ℝ) (hA : 0 < A) :
    (fun x : ℝ => (∑ J ∈ idealBall K ⌊x⌋₊ with idealClass J=C, (vm J:ℂ)) -
      (x:ℂ)/(classNumber K:ℂ)) =O[atTop] rate A := by
  let F (D : ClassGroup (𝓞 K)) (x : ℝ) :=
    ∑ J ∈ idealBall K ⌊x⌋₊, (vm J:ℂ) * idealTwist (dual K D) J
  have he (x : ℝ) : (∑ D, dual K D C⁻¹ * F D x) =
      (classNumber K:ℂ) * ∑ J ∈ idealBall K ⌊x⌋₊ with idealClass J=C, (vm J:ℂ) := by
    have hid (ψ : Character K) : idealTwist ψ * idealOne K = idealTwist ψ := by
      ext J
      change idealTwist ψ J * idealOne K J = idealTwist ψ J
      by_cases hj : J=0
      · rw [hj,map_zero,zero_mul]
      rw [idealOne_apply hj,mul_one]
    have h := class_fourier_vm (idealOne K) C ⌊x⌋₊
    simp_rw [hid] at h
    apply h.trans
    apply congrArg _
    exact sum_congr rfl fun J hJ => by rw [idealOne_apply (mem_idealBall.mp (mem_filter.mp hJ).1).1,mul_one]
  have hu : dual K 1 C⁻¹ = 1 := by rw [map_one,MonoidHom.one_apply]
  refine average_projection (Nat.cast_ne_zero.mpr (classNumber_ne_zero K))
    (fun D => dual K D C⁻¹) F _ (fun x => (x:ℂ)) hu he ?_ ?_
  · obtain ⟨B,hB,h⟩ := prime_ideal_log_saving K A hA
    apply (rate_iff _ _).mpr
    refine ⟨B,hB,?_⟩
    filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
    have hp : F 1 x = ((∑ J ∈ idealBall K ⌊x⌋₊, vm J:ℝ):ℂ) := by
      rw [Complex.ofReal_sum]
      apply sum_congr rfl
      intro J hJ
      rw [idealTwist_apply _ (mem_idealBall.mp hJ).1,map_one, MonoidHom.one_apply,mul_one]
    rw [hp,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact h x hx
  · intro D hD
    exact (rate_iff _ _).mpr (class_twist_log_saving
      ((map_ne_one_iff (dual K) (dual K).injective).mpr hD) A hA)

theorem class_vm_log_saving (C : ClassGroup (𝓞 K)) (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop,
      |(∑ J ∈ idealBall K ⌊x⌋₊ with idealClass J=C, vm J) -
        (classNumber K:ℝ)⁻¹*x| ≤ B*x/(Real.log x)^A := by
  obtain ⟨B,hB,h⟩ := (rate_iff _ _).mp (class_vm_error C A hA)
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with x hx
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_sum,
    Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast, inv_mul_eq_div]
  exact hx

private theorem principal_weight_error (hd : d ≠ 0)
    (h : Realizes (1 : MulChar (𝓞 K ⧸ d) ℂ) ξ) (J : (Ideal (𝓞 K))⁰)
    (hc : IsCoprime J.val d) (A : ℝ) (hA : 0 < A) :
    (fun x : ℝ => ξ J.val * (∑ I ∈ idealBall K ⌊x⌋₊ with
      idealClass I = (ClassGroup.mk0 J)⁻¹, (vm I:ℂ) * ξ I) -
      (x:ℂ)/(classNumber K:ℂ)) =O[atTop] rate A := by
  let S (x : ℝ) := (idealBall K ⌊x⌋₊).filter (fun I => idealClass I = (ClassGroup.mk0 J)⁻¹)
  have hu : (fun x : ℝ => (∑ I ∈ S x, (vm I:ℂ)) - ξ J.val * ∑ I ∈ S x, (vm I:ℂ) * ξ I)
      =O[atTop] rate A := (rate_iff _ _).mpr (principal_ray_vm_log hd h J hc A hA)
  have hb := (class_vm_error (ClassGroup.mk0 J)⁻¹ A hA).sub hu
  exact hb.congr (fun x => by dsimp only [S]; ring) (fun _ => rfl)

theorem generator_vm_log_saving (hd : d ≠ 0) (J : (Ideal (𝓞 K))⁰) (hc : IsCoprime J.val d)
    (a : (𝓞 K ⧸ d)ˣ) (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop,
      |(∑ I ∈ idealBall K ⌊x⌋₊ with generatorResidue J a I, vm I) -
        ((classNumber K:ℝ)*Nat.card (Residues d))⁻¹*x| ≤ B*x/(Real.log x)^A := by
  let : Finite (𝓞 K ⧸ d) := Ring.HasFiniteQuotients.finiteQuotient hd
  let : Fintype (𝓞 K ⧸ d) := Fintype.ofFinite _
  choose η hη using fun T => exists_realizing (residueCharacter d T) (residueCharacter_unit d T)
  let F (T : Residues d) (x : ℝ) := η T J.val * ∑ I ∈ idealBall K ⌊x⌋₊ with
    idealClass I = (ClassGroup.mk0 J)⁻¹, (vm I:ℂ) * η T I
  let w (T : Residues d) := residueCharacter d T (↑(a⁻¹))
  let f (x : ℝ) := ∑ I ∈ idealBall K ⌊x⌋₊ with generatorResidue J a I, (vm I:ℂ)
  have hw : w 1 = 1 := by unfold w; rw [residueCharacter_one,MulChar.one_apply_coe]
  have hm : (Fintype.card (Residues d):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have h1 : Realizes (1 : MulChar (𝓞 K ⧸ d) ℂ) (η 1) := by
    simpa only [residueCharacter_one] using hη 1
  have hne (T : Residues d) (hT : T≠1) : F T =O[atTop] rate A :=
    (ray_class_nonprincipal (hη T) hd (residueCharacter_ne_one d hT) (ClassGroup.mk0 J)⁻¹ A hA).const_mul_left _
  have h := average_projection hm w F f (fun x : ℝ => (x:ℂ)/(classNumber K:ℂ)) hw
    (fun x => residue_fourier_vm η hη J a ⌊x⌋₊) (principal_weight_error hd h1 J hc A hA) hne
  obtain ⟨B,hB,hu⟩ := (rate_iff _ _).mp h
  refine ⟨B,hB,?_⟩
  filter_upwards [hu] with x hx
  rw [Nat.card_eq_fintype_card,← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,
    Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_mul,
    Complex.ofReal_natCast,Complex.ofReal_natCast, inv_mul_eq_div, ← div_div]
  exact hx

end
end MaynardFiniteRay

namespace MaynardFiniteRay

open NumberField CMGold MaynardIdealAnalytic MaynardClassOrbit Filter Finset
open scoped Classical Topology nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K] {d : Ideal (𝓞 K)}

def residueDensity (d : Ideal (𝓞 K)) : ℝ :=
  ((classNumber K:ℝ) * Nat.card (Residues d))⁻¹

theorem residueDensity_bounds (hd : d ≠ 0) : 0 < residueDensity d ∧ residueDensity d ≤ 1 := by
  let : Finite (𝓞 K ⧸ d) := Ring.HasFiniteQuotients.finiteQuotient hd
  have hh : 1 ≤ (classNumber K:ℝ) := by exact_mod_cast classNumber_pos K
  have hu : 1 ≤ (Nat.card (Residues d):ℝ) := by exact_mod_cast Nat.card_pos (α:=Residues d)
  have hm := one_le_mul_of_one_le_of_one_le hh hu
  exact ⟨inv_pos.mpr (zero_lt_one.trans_le hm),inv_le_one_of_one_le₀ hm⟩

theorem finite_uniform_bound {ι : Type*} [Finite ι] {P : ι → ℝ → ℝ} {A : ℝ}
    (h : ∀ i : ι, ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop, P i x ≤ B*x/(Real.log x)^A) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop, ∀ i : ι, P i x ≤ B*x/(Real.log x)^A := by
  choose D _ hD using h
  obtain ⟨B,hB⟩ := Finite.bddAbove_range D
  refine ⟨max 1 B,zero_lt_one.trans_le (le_max_left ..),?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ), eventually_all.mpr hD] with x hx hDx
  intro i
  have hx0 := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  exact (hDx i).trans
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((hB (Set.mem_range_self i)).trans (le_max_right ..)) hx0.le)
      (by positivity))

theorem class_vm_uniform (K : Type) [Field K] [NumberField K] (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop, ∀ C : ClassGroup (𝓞 K),
      |(∑ J ∈ idealBall K ⌊x⌋₊ with idealClass J = C, vm J) -
        (classNumber K:ℝ)⁻¹*x| ≤ B*x/(Real.log x)^A := by
  exact finite_uniform_bound (fun C => class_vm_log_saving C A hA)

theorem class_window_count (K : Type) [Field K] [NumberField K] (B : ℝ) (hB : 0 < B) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ x : ℝ in atTop, ∀ C : ClassGroup (𝓞 K),
      |(((degreeOneWindow K x (x/(Real.log x)^B)).filter (fun I => idealClass I=C)).card:ℝ) -
        (classNumber K:ℝ)⁻¹*x/(Real.log x)^(B+1)| ≤ U*x/(Real.log x)^(2*B+2) := by
  have hh : 1 ≤ (classNumber K:ℝ) := by exact_mod_cast classNumber_pos K
  exact finite_uniform_bound (fun C =>
    ray_short_count K (fun I => idealClass I=C) (inv_nonneg.mpr (zero_le_one.trans hh))
      (inv_le_one_of_one_le₀ hh) (class_vm_log_saving C) B hB)

theorem principal_window_count (K : Type) [Field K] [NumberField K] (B : ℝ) (hB : 0 < B) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ x : ℝ in atTop,
      |(((degreeOneWindow K x (x/(Real.log x)^B)).filter
        (fun I : Ideal (𝓞 K) => Submodule.IsPrincipal I)).card:ℝ) -
        (classNumber K:ℝ)⁻¹*x/(Real.log x)^(B+1)| ≤ U*x/(Real.log x)^(2*B+2) := by
  obtain ⟨U,hU,h⟩ := class_window_count K B hB
  refine ⟨U,hU,?_⟩
  filter_upwards [h] with x hx
  let S := degreeOneWindow K x (x/(Real.log x)^B)
  have he : S.filter (fun I : Ideal (𝓞 K) => Submodule.IsPrincipal I) =
      S.filter (fun I => idealClass I = 1) := by
    ext I
    rw [mem_filter,mem_filter]
    apply and_congr_right
    intro hI
    have hi := (mem_idealBall.mp (mem_filter.mp (mem_sdiff.mp hI).1).1).1
    rw [idealClass_eq hi,ClassGroup.mk0_eq_one_iff]
  rw [he]
  exact hx 1

theorem generator_window_limit (hd : d ≠ 0) (J : (Ideal (𝓞 K))⁰) (hc : IsCoprime J.val d)
    (a : (𝓞 K ⧸ d)ˣ) (B : ℝ) (hB : 0 < B) :
    Tendsto (fun x : ℝ =>
      (((degreeOneWindow K x (x/(Real.log x)^B)).filter (generatorResidue J a)).card:ℝ) *
        (Real.log x)^(B+1)/x) atTop (𝓝 (residueDensity d)) :=
  ray_short_limit K (generatorResidue J a) (residueDensity_bounds hd).1.le
    (residueDensity_bounds hd).2 (generator_vm_log_saving hd J hc a) B hB

theorem generator_window_count (hd : d ≠ 0) (J : (Ideal (𝓞 K))⁰) (hc : IsCoprime J.val d)
    (a : (𝓞 K ⧸ d)ˣ) (B : ℝ) (hB : 0 < B) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ x : ℝ in atTop,
      |(((degreeOneWindow K x (x/(Real.log x)^B)).filter (generatorResidue J a)).card:ℝ) -
        residueDensity d * x/(Real.log x)^(B+1)| ≤ U*x/(Real.log x)^(2*B+2) :=
  ray_short_count K (generatorResidue J a) (residueDensity_bounds hd).1.le
    (residueDensity_bounds hd).2 (generator_vm_log_saving hd J hc a) B hB

end
end MaynardFiniteRay

namespace MaynardFiniteRay

open NumberField CMGold MaynardIdealAnalytic MaynardClassOrbit Filter Finset
open scoped Classical Topology nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K] {d : Ideal (𝓞 K)}

private theorem change_generator {J J' L : (Ideal (𝓞 K))⁰} {u v : 𝓞 K}
    (hu : J.val*L.val = spanI u) (hv : J'.val*L.val = spanI v)
    (hunit : IsUnit (Ideal.Quotient.mk d u)) {a b : (𝓞 K ⧸ d)ˣ}
    (hb : b.val * Ideal.Quotient.mk d u = a.val * Ideal.Quotient.mk d v)
    {I : Ideal (𝓞 K)} (hi : generatorResidue J a I) : generatorResidue J' b I := by
  obtain ⟨z,hz,ha⟩ := hi
  have hmul : spanI (z*v) = I*J'.val*spanI u := by
    rw [spanI_mul, ← hz, ← hv, ← hu]
    ac_rfl
  have hdiv : u ∣ z*v := by
    apply Ideal.mem_span_singleton.mp
    exact (Ideal.span_singleton_le_iff_mem (spanI u)).mp (hmul.le.trans Ideal.mul_le_right)
  obtain ⟨y,hy⟩ := hdiv
  rw [hy,spanI_mul,mul_comm (spanI u)] at hmul
  have hn : spanI u ≠ 0 := hu ▸ mul_ne_zero (nonZeroDivisors.coe_ne_zero J) (nonZeroDivisors.coe_ne_zero L)
  refine ⟨y,(mul_right_cancel₀ hn hmul).symm,?_⟩
  apply hunit.mul_left_inj.mp
  rw [← map_mul,mul_comm y,← hy,map_mul,ha,hb]

theorem transfer_generator (hd : d ≠ 0) (J J' : (Ideal (𝓞 K))⁰) (hc : IsCoprime J.val d)
    (hc' : IsCoprime J'.val d) (hclass : ClassGroup.mk0 J=ClassGroup.mk0 J')
    (a : (𝓞 K ⧸ d)ˣ) : ∃ b : (𝓞 K ⧸ d)ˣ, generatorResidue J a = generatorResidue J' b := by
  obtain ⟨L,hL,hcop⟩ := ClassGroup.exists_mk0_eq_and_isCoprime (ClassGroup.mk0 J)⁻¹ hd
  have h₁ : ClassGroup.mk0 J = (ClassGroup.mk0 L)⁻¹ := by rw [hL,inv_inv]
  obtain ⟨u,_,hu⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp h₁
  obtain ⟨v,_,hv⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp (hclass.symm.trans h₁)
  change J.val * L.val = spanI u at hu
  change J'.val * L.val = spanI v at hv
  have hu' : IsUnit (Ideal.Quotient.mk d u) := (unit_residue u).mpr (hu ▸ hc.mul_left hcop)
  have hv' : IsUnit (Ideal.Quotient.mk d v) := (unit_residue v).mpr (hv ▸ hc'.mul_left hcop)
  let b := a*hv'.unit*hu'.unit⁻¹
  have hb : b.val * Ideal.Quotient.mk d u = a.val * Ideal.Quotient.mk d v := by
    change (b * hu'.unit).val = (a * hv'.unit).val
    rw [show b * hu'.unit = a * hv'.unit by unfold b; group]
  exact ⟨b,funext (fun I => propext
    ⟨change_generator hu hv hu' hb,change_generator hv hu hv' hb.symm⟩)⟩

theorem finite_generators (hd : d ≠ 0) :
    {P : Ideal (𝓞 K) → Prop | ∃ J : (Ideal (𝓞 K))⁰, IsCoprime J.val d ∧
      ∃ a : (𝓞 K ⧸ d)ˣ, P = generatorResidue J a}.Finite := by
  let : Finite (𝓞 K ⧸ d) := Ring.HasFiniteQuotients.finiteQuotient hd
  choose rep hrep hcop using (fun C : ClassGroup (𝓞 K) =>
    ClassGroup.exists_mk0_eq_and_isCoprime C hd)
  let F := fun x : ClassGroup (𝓞 K) × (𝓞 K ⧸ d)ˣ => generatorResidue (rep x.1) x.2
  refine (Set.finite_range F).subset ?_
  rintro _ ⟨J,hc,a,rfl⟩
  obtain ⟨b,h⟩ := transfer_generator hd J (rep (ClassGroup.mk0 J)) hc
    (hcop _) (hrep _).symm a
  exact ⟨(ClassGroup.mk0 J,b),h.symm⟩

theorem generator_vm_uniform (hd : d ≠ 0) (A : ℝ) (hA : 0 < A) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ x : ℝ in atTop, ∀ J : (Ideal (𝓞 K))⁰,
      IsCoprime J.val d → ∀ a : (𝓞 K ⧸ d)ˣ,
      |(∑ I ∈ idealBall K ⌊x⌋₊ with generatorResidue J a I, vm I) - residueDensity d*x| ≤
        U*x/(Real.log x)^A := by
  let P := {P : Ideal (𝓞 K) → Prop | ∃ J : (Ideal (𝓞 K))⁰, IsCoprime J.val d ∧
      ∃ a : (𝓞 K ⧸ d)ˣ, P = generatorResidue J a}
  let : Finite P := (finite_generators hd).to_subtype
  let E (p : P) (x : ℝ) := |(∑ I ∈ (idealBall K ⌊x⌋₊).filter p.val, vm I) - residueDensity d*x|
  have he (p : P) : ∃ U : ℝ, 0 < U ∧ ∀ᶠ x : ℝ in atTop, E p x ≤ U*x/(Real.log x)^A := by
    obtain ⟨J,hc,a,hp⟩ := p.property
    unfold E
    rw [hp]
    exact generator_vm_log_saving hd J hc a A hA
  obtain ⟨U,hU,hu⟩ := finite_uniform_bound he
  refine ⟨U,hU,?_⟩
  filter_upwards [hu] with x hx
  exact fun J hc a => hx ⟨generatorResidue J a,J,hc,a,rfl⟩

theorem generator_window_uniform (hd : d ≠ 0) (B : ℝ) (hB : 0 < B) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ x : ℝ in atTop, ∀ J : (Ideal (𝓞 K))⁰,
      IsCoprime J.val d → ∀ a : (𝓞 K ⧸ d)ˣ,
      |(((degreeOneWindow K x (x/(Real.log x)^B)).filter (generatorResidue J a)).card:ℝ) -
        residueDensity d * x/(Real.log x)^(B+1)| ≤ U*x/(Real.log x)^(2*B+2) := by
  let P := {P : Ideal (𝓞 K) → Prop | ∃ J : (Ideal (𝓞 K))⁰, IsCoprime J.val d ∧
      ∃ a : (𝓞 K ⧸ d)ˣ, P = generatorResidue J a}
  let : Finite P := (finite_generators hd).to_subtype
  let E (p : P) (x : ℝ) := |(((degreeOneWindow K x (x/(Real.log x)^B)).filter p.val).card:ℝ) -
    residueDensity d*x/(Real.log x)^(B+1)|
  have he (p : P) : ∃ U : ℝ, 0 < U ∧ ∀ᶠ x : ℝ in atTop, E p x ≤ U*x/(Real.log x)^(2*B+2) := by
    obtain ⟨J,hc,a,hp⟩ := p.property
    unfold E
    rw [hp]
    exact generator_window_count hd J hc a B hB
  obtain ⟨U,hU,hu⟩ := finite_uniform_bound he
  refine ⟨U,hU,?_⟩
  filter_upwards [hu] with x hx
  exact fun J hc a => hx ⟨generatorResidue J a,J,hc,a,rfl⟩

end
end MaynardFiniteRay
