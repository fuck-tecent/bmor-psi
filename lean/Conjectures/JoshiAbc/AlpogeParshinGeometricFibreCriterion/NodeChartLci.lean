import Conjectures.JoshiAbc.AlpogeParshinGeometricFibreCriterion.NodeChartSpec
import Conjectures.JoshiAbc.AlpogeParshinGeometricFibreCriterion.NodeChartLift

/-!
# N2 from its fibre part (PG3)

`FibreGenStmt → LciStmt`: lift fibre generators by flatness, then present
`B[1/π r]` as `(A[x]/(f))[1/r]` with one more variable and relation.
-/

open MvPolynomial

namespace ParshinFibre.NodeSpec

section Away

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {m : ℕ}

/-- If `r` kills `ker π` modulo `K ≤ ker π`, then `B[1/π r]` is a localisation of
`A[x]/K` away from `r`. -/
theorem isLocalization_away_quot (π : MvPolynomial (Fin (m + 1)) A →ₐ[A] B)
    (hπ : Function.Surjective π) (K : Ideal (MvPolynomial (Fin (m + 1)) A))
    (hK : ∀ a ∈ K, π a = 0) (r : MvPolynomial (Fin (m + 1)) A)
    (hr : ∀ x, π x = 0 → r * x ∈ K) :
    letI : Algebra (MvPolynomial (Fin (m + 1)) A ⧸ K) (Localization.Away (π r)) :=
      ((algebraMap B (Localization.Away (π r))).comp
        (Ideal.Quotient.liftₐ K π hK).toRingHom).toAlgebra
    IsLocalization.Away (Ideal.Quotient.mk K r) (Localization.Away (π r)) := by
  letI : Algebra (MvPolynomial (Fin (m + 1)) A ⧸ K) (Localization.Away (π r)) :=
    ((algebraMap B (Localization.Away (π r))).comp
      (Ideal.Quotient.liftₐ K π hK).toRingHom).toAlgebra
  have hmk : ∀ x, algebraMap (MvPolynomial (Fin (m + 1)) A ⧸ K) (Localization.Away (π r))
      (Ideal.Quotient.mk K x) = algebraMap B (Localization.Away (π r)) (π x) := fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, k, rfl⟩
    change IsUnit (algebraMap _ _ ((Ideal.Quotient.mk K r) ^ k))
    rw [← map_pow, hmk, map_pow, map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (R := B) (π r)).pow k
  · intro z
    obtain ⟨⟨b, ⟨_, k, rfl⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers (π r)) z
    obtain ⟨x, rfl⟩ := hπ b
    refine ⟨⟨Ideal.Quotient.mk K x, ⟨Ideal.Quotient.mk K r ^ k, k, rfl⟩⟩, ?_⟩
    change z * algebraMap _ _ ((Ideal.Quotient.mk K r) ^ k) = algebraMap _ _ (Ideal.Quotient.mk K x)
    rw [← map_pow, hmk, hmk, map_pow]
    simpa using hz
  · intro x y hxy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [hmk, hmk] at hxy
    obtain ⟨⟨_, k, rfl⟩, hc⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (π r)) hxy
    refine ⟨⟨Ideal.Quotient.mk K r ^ (k + 1), k + 1, rfl⟩, ?_⟩
    change Ideal.Quotient.mk K r ^ (k + 1) * Ideal.Quotient.mk K x =
      Ideal.Quotient.mk K r ^ (k + 1) * Ideal.Quotient.mk K y
    rw [← map_pow, ← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub, pow_succ, mul_comm _ r,
      mul_assoc]
    apply hr
    simp only [map_mul, map_pow, map_sub] at hc ⊢
    rw [mul_sub, hc, sub_self]

end Away

theorem lci_of_fibreGen (h : FibreGenStmt) : LciStmt := by
  intro E A B _ _ _ _ _ _ _ _ hset P _ hns hnode
  obtain ⟨hflat, hfp⟩ := hset
  have : Algebra.FiniteType A B := inferInstance
  obtain ⟨n, f₀, hf₀⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp this
  let π : MvPolynomial (Fin (n + 1)) A →ₐ[A] B := aeval (Fin.cons 0 (fun i => f₀ (X i)))
  have hπ : Function.Surjective π := by
    intro b
    obtain ⟨p, rfl⟩ := hf₀ b
    refine ⟨rename Fin.succ p, ?_⟩
    have e1 : π (rename Fin.succ p) = aeval (fun i => f₀ (X i)) p := by
      simp only [π, aeval_rename]
      rfl
    rw [e1]
    exact (DFunLike.congr_fun (MvPolynomial.aeval_unique f₀) p).symm
  obtain ⟨h₀, f, hh₀, hf, hgen⟩ := h E A B ⟨hflat, hfp⟩ P hns hnode n π hπ
  have hKI : Ideal.span (Set.range f) ≤ RingHom.ker π := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact RingHom.mem_ker.mpr (hf i)
  have : Module.Flat A (MvPolynomial (Fin (n + 1)) A ⧸ RingHom.ker π) :=
    Module.Flat.of_linearEquiv (Ideal.quotientKerAlgEquivOfSurjective hπ).toLinearEquiv
  have hpq : (P.comap (algebraMap A B)).map (algebraMap A (MvPolynomial (Fin (n + 1)) A)) ≤
      P.comap π := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change π (algebraMap A _ a) ∈ P
    rw [AlgHom.commutes]
    exact ha
  obtain ⟨r, hr, hrK⟩ := NodeChartLift.lift_generators (A := A) (RingHom.ker π)
    (P.comap (algebraMap A B)) (P.comap π) hpq (Ideal.span (Set.range f)) hKI h₀ hh₀
    (fun x hx => hgen x (RingHom.mem_ker.mp hx))
  refine ⟨π r, hr, n + 1, ?_⟩
  have hK : ∀ a ∈ Ideal.span (Set.range f), π a = 0 := fun a ha => RingHom.mem_ker.mp (hKI ha)
  letI : Algebra (MvPolynomial (Fin (n + 1)) A ⧸ Ideal.span (Set.range f))
      (Localization.Away (π r)) :=
    ((algebraMap B (Localization.Away (π r))).comp
      (Ideal.Quotient.liftₐ _ π hK).toRingHom).toAlgebra
  have hloc := isLocalization_away_quot π hπ _ hK r (fun x hx => hrK x (RingHom.mem_ker.mpr hx))
  have : IsScalarTower A (MvPolynomial (Fin (n + 1)) A ⧸ Ideal.span (Set.range f))
      (Localization.Away (π r)) :=
    IsScalarTower.of_algebraMap_eq (R := A)
      (S := MvPolynomial (Fin (n + 1)) A ⧸ Ideal.span (Set.range f))
      (A := Localization.Away (π r)) (fun a => by
      change algebraMap A (Localization.Away (π r)) a =
        algebraMap B _ (Ideal.Quotient.liftₐ _ π hK (algebraMap A _ a))
      rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply])
  exact ⟨NodeChartAway.awayPresentation (T := Localization.Away (π r))
    (Algebra.Presentation.naive (v := f)) (Ideal.Quotient.mk _ r)⟩

end ParshinFibre.NodeSpec
