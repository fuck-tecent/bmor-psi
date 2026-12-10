import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Nakayama

open Algebra MvPolynomial
open scoped Pointwise

namespace ParshinThickness.Surface

variable {A T ι : Type} [CommRing A] [CommRing T] [Algebra A T]

private theorem lifts_equal_on_coordinates {V : Type} [CommRing V] [Algebra A V]
    (u : ι → T) (hu : (aeval (R := A) u).FormallyUnramified) (f g : T →ₐ[A] V)
    (hco : ∀ i, f (u i) = g (u i)) (I : Ideal V) (hI : IsNilpotent I)
    (hmod : ∀ x, f x - g x ∈ I) : f = g := by
  let φ := aeval (R := A) u
  letI := φ.toRingHom.toAlgebra
  letI := (f.comp φ).toRingHom.toAlgebra
  have hf : f.comp φ = g.comp φ := by
    ext i
    simpa [φ] using hco i
  let F : T →ₐ[MvPolynomial ι A] V := ⟨f.toRingHom, fun _ => rfl⟩
  let G : T →ₐ[MvPolynomial ι A] V := ⟨g.toRingHom, fun s => (AlgHom.congr_fun hf s).symm⟩
  have : FormallyUnramified (MvPolynomial ι A) T := hu
  have he : F = G := FormallyUnramified.ext I hI (fun x => Ideal.Quotient.eq.mpr (hmod x))
  exact AlgHom.ext (fun x => AlgHom.congr_fun he x)

noncomputable abbrev sectionCoordinates (s : T →ₐ[A] A) (u : ι → T) : Ideal T :=
  Ideal.span (Set.range (fun i => u i - algebraMap A T (s (u i))))

/-- Near a section, translated étale coordinates generate its ideal. The multiplier is
one all along the section, so its principal open contains the entire section. -/
theorem section_ideal_coordinates [FinitePresentation A T] (u : ι → T)
    (hu : (aeval (R := A) u).FormallyUnramified) (s : T →ₐ[A] A) :
    ∃ t : T, s t = 1 ∧ ∀ x : T, s x = 0 → t * x ∈ sectionCoordinates s u := by
  let I := RingHom.ker s.toRingHom
  let J := sectionCoordinates s u
  let L := J ⊔ I^2
  let π := Ideal.Quotient.mkₐ A L
  let back := (Algebra.ofId A (T ⧸ L)).comp s
  have diff : π = back := by
    refine lifts_equal_on_coordinates u hu π back ?_ (I.map (Ideal.Quotient.mk L)) ?_ ?_
    · intro i
      change Ideal.Quotient.mk L (u i) = Ideal.Quotient.mk L (algebraMap A T (s (u i)))
      exact Ideal.Quotient.eq.mpr ((le_sup_left : J ≤ L) (Ideal.subset_span (Set.mem_range_self i) :
        u i - algebraMap A T (s (u i)) ∈ J))
    · refine ⟨2, ?_⟩
      rw [← Ideal.map_pow]
      exact Ideal.map_mk_eq_bot_of_le le_sup_right
    · intro x
      change Ideal.Quotient.mk L x - Ideal.Quotient.mk L (algebraMap A T (s x)) ∈ _
      rw [← map_sub]
      apply Ideal.mem_map_of_mem
      change s (x - algebraMap A T (s x)) = 0
      simp
  have hI : I ≤ J ⊔ I • I := by
    intro x hx
    rw [Ideal.smul_eq_mul, ← pow_two]
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have e := AlgHom.congr_fun diff x
    change Ideal.Quotient.mk L x = algebraMap A (T ⧸ L) (s x) at e
    simpa [show s x = 0 from hx] using e
  have fg : I.FG := Algebra.FinitePresentation.ker_fG_of_surjective s (fun x =>
    ⟨algebraMap A T x, by simp⟩)
  obtain ⟨t, ht, hmul⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := I) (N := J) fg le_rfl hI
  refine ⟨t, ?_, fun x hx => hmul (Submodule.smul_mem_pointwise_smul x t I hx)⟩
  change s (t - 1) = 0 at ht
  exact sub_eq_zero.mp (by simpa only [map_sub, map_one] using ht)

theorem section_ideal_on_principal_open [FinitePresentation A T] (u : ι → T)
    (hu : (aeval (R := A) u).FormallyUnramified) (s : T →ₐ[A] A) :
    ∃ t : T, s t = 1 ∧
      (RingHom.ker s.toRingHom).map (algebraMap T (Localization.Away t)) =
        (sectionCoordinates s u).map (algebraMap T (Localization.Away t)) := by
  obtain ⟨t, ht, hm⟩ := section_ideal_coordinates u hu s
  refine ⟨t, ht, le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.map_mono ?_)⟩
  · intro x hx
    change algebraMap T (Localization.Away t) x ∈
      (sectionCoordinates s u).map (algebraMap T (Localization.Away t))
    apply (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.Away.algebraMap_isUnit t)).mp
    rw [← map_mul]
    exact Ideal.mem_map_of_mem _ (hm x hx)
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change s (u i - algebraMap A T (s (u i))) = 0
    simp

end ParshinThickness.Surface
