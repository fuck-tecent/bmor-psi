import Mathlib

/-! Pointwise Jacobian criterion with a global presentation. -/

open TensorProduct KaehlerDifferential

namespace ParshinFibre.Descent

variable {R A P L : Type} [CommRing R] [CommRing A] [CommRing P] [Field L]
  [Algebra R A] [Algebra R P] [Algebra P A] [IsScalarTower R P A]
  [Algebra A L] [Algebra P L] [IsScalarTower P A L]

set_option maxHeartbeats 800000 in
theorem isSmoothAt_iff_injective [Algebra.FormallySmooth R P] [Module.Free P Ω[P⁄R]]
    [Module.Finite P Ω[P⁄R]]
    (h₁ : Function.Surjective (algebraMap P A)) (h₂ : (RingHom.ker (algebraMap P A)).FG)
    (q : Ideal A) [q.IsPrime] (hq : RingHom.ker (algebraMap A L) = q) :
    Algebra.IsSmoothAt R q ↔ Function.Injective (cotangentComplexBaseChange R A P L) := by
  classical
  let p := q.comap (algebraMap P A)
  let Pq := Localization.AtPrime p
  let Aq := Localization.AtPrime q
  let φ : Pq →+* Aq := Localization.localRingHom p q (algebraMap P A) rfl
  have hunit : ∀ s : q.primeCompl, IsUnit (algebraMap A L s) := by
    intro s
    rw [isUnit_iff_ne_zero]
    intro h
    have h' : (s : A) ∈ RingHom.ker (algebraMap A L) := h
    rw [hq] at h'
    exact s.2 h'
  let ψ : Aq →+* L := IsLocalization.lift hunit
  algebraize [φ, ψ, ψ.comp φ]
  have hφ : ∀ x : P, φ (algebraMap P Pq x) = algebraMap A Aq (algebraMap P A x) := fun x =>
    Localization.localRingHom_to_map _ _ _ _ x
  have hψ : ∀ x : A, ψ (algebraMap A Aq x) = algebraMap A L x := fun x =>
    IsLocalization.lift_eq hunit x
  have : IsScalarTower R Pq Aq := .of_algebraMap_eq fun r => by
    change _ = φ (algebraMap R Pq r)
    rw [IsScalarTower.algebraMap_apply R P Pq, hφ, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  have : IsScalarTower P Pq Aq := .of_algebraMap_eq fun r => by
    change _ = φ (algebraMap P Pq r)
    rw [hφ, ← IsScalarTower.algebraMap_apply]
  have : IsScalarTower A Aq L := .of_algebraMap_eq fun r => (hψ r).symm
  have : IsScalarTower P Pq L := .of_algebraMap_eq fun r => by
    change _ = ψ (φ (algebraMap P Pq r))
    rw [hφ, hψ, ← IsScalarTower.algebraMap_apply]
  have : Algebra.FormallyEtale P Pq := .of_isLocalization p.primeCompl
  have : Algebra.FormallySmooth R Pq := .comp R P Pq
  let eΩ := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R P Pq
  have : Module.Free Pq Ω[Pq⁄R] := .of_equiv eΩ
  have : Module.Finite Pq Ω[Pq⁄R] := .equiv eΩ
  have hsurj : Function.Surjective (algebraMap Pq Aq) :=
    RingHom.surjective_localRingHom_of_surjective (algebraMap P A) h₁ q
  let I := RingHom.ker (algebraMap P A)
  let Iq := RingHom.ker (algebraMap Pq Aq)
  let fP := Algebra.linearMap P Pq
  let J : Ideal Pq := I.localized' Pq p.primeCompl fP
  have hIJ : Iq = J := by
    apply le_antisymm
    · intro x hx
      obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl x
      have hx' : algebraMap Pq Aq (algebraMap P Pq a) = 0 := by
        have : IsLocalization.mk' Pq a s * algebraMap P Pq s = algebraMap P Pq a :=
          IsLocalization.mk'_spec Pq a s
        rw [← this, map_mul, show algebraMap Pq Aq (IsLocalization.mk' Pq a s) = 0 from hx,
          zero_mul]
      change φ _ = 0 at hx'
      rw [hφ, IsLocalization.map_eq_zero_iff q.primeCompl] at hx'
      obtain ⟨⟨t, ht⟩, hta⟩ := hx'
      obtain ⟨t', rfl⟩ := h₁ t
      have ht' : t' ∈ p.primeCompl := ht
      have hmem : t' * a ∈ I := by
        change algebraMap P A (t' * a) = 0
        rw [map_mul]; exact hta
      have e1 : IsLocalization.mk' Pq a s =
          IsLocalization.mk' Pq (t' * a) (⟨t', ht'⟩ * s) := by
        rw [IsLocalization.mk'_eq_iff_eq]
        congr 1
        simp only [Submonoid.coe_mul]
        ring
      change IsLocalization.mk' Pq a s ∈ J
      rw [e1, IsLocalization.mk'_eq_mul_mk'_one]
      refine J.mul_mem_right _ ?_
      exact ⟨t' * a, hmem, 1, by simp [fP]⟩
    · refine ((Submodule.localized'gi Pq p.primeCompl fP).gc I Iq).mpr ?_
      intro m hm
      change φ (algebraMap P Pq m) = 0
      rw [hφ]
      change algebraMap A Aq (algebraMap P A m) = 0
      rw [show algebraMap P A m = 0 from hm, map_zero]
  have : Module.Finite P I := Module.Finite.iff_fg.mpr h₂
  let gI := I.toLocalized' Pq p.primeCompl fP
  have hbc : IsBaseChange Pq gI := IsLocalizedModule.isBaseChange p.primeCompl Pq gI
  let eI : Pq ⊗[P] I ≃ₗ[Pq] J := hbc.equiv
  have : Module.Finite Pq J := .equiv eI
  have hker : Iq.FG := by rw [hIJ]; exact Module.Finite.iff_fg.mp inferInstance
  have hmax : IsLocalRing.maximalIdeal Aq ≤ RingHom.ker (algebraMap Aq L) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
    intro a ha
    change ψ (algebraMap A Aq a) = 0
    rw [hψ, ← RingHom.mem_ker, hq]
    exact ha
  rw [Algebra.IsSmoothAt, Algebra.FormallySmooth.iff_injective_cotangentComplexBaseChange
    (R := R) (S := Aq) Pq L hsurj hker hmax]
  let α : L ⊗[P] I ≃ₗ[L] L ⊗[Pq] Iq :=
    (AlgebraTensorModule.cancelBaseChange P Pq L L I).symm ≪≫ₗ
      AlgebraTensorModule.congr (LinearEquiv.refl L L) (eI ≪≫ₗ LinearEquiv.ofEq J Iq hIJ.symm)
  let β : L ⊗[P] Ω[P⁄R] ≃ₗ[L] L ⊗[Pq] Ω[Pq⁄R] :=
    (AlgebraTensorModule.cancelBaseChange P Pq L L Ω[P⁄R]).symm ≪≫ₗ
      AlgebraTensorModule.congr (LinearEquiv.refl L L) eΩ
  have hsq : (cotangentComplexBaseChange R Aq Pq L).comp α.toLinearMap =
      β.toLinearMap.comp (cotangentComplexBaseChange R A P L) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro x i
    simp [α, β, eI, hbc.equiv_tmul, gI, fP]
    rw [cotangentComplexBaseChange_tmul, cotangentComplexBaseChange_tmul]
    simp [kerToTensor_apply, eΩ, mapBaseChange_tmul]
  constructor
  · intro h
    have h' : Function.Injective ((cotangentComplexBaseChange R Aq Pq L).comp α.toLinearMap) :=
      h.comp α.injective
    rw [hsq] at h'
    exact Function.Injective.of_comp (f := β) h'
  · intro h x y hxy
    obtain ⟨x, rfl⟩ := α.surjective x
    obtain ⟨y, rfl⟩ := α.surjective y
    have e : (β.toLinearMap.comp (cotangentComplexBaseChange R A P L)) x =
        (β.toLinearMap.comp (cotangentComplexBaseChange R A P L)) y := by
      rw [← hsq]; exact hxy
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe] at e
    rw [h (β.injective e)]

end ParshinFibre.Descent
