import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.Unramified.Basic
import Mathlib.Tactic.Ring

open MvPolynomial

namespace ParshinThickness.Plane

variable {R k : Type*} [CommRing R] [Field k] [Algebra R k]

abbrev Poly (R : Type*) [CommRing R] := MvPolynomial (Fin 2) R
noncomputable abbrev crit (F : Poly R) : Ideal (Poly R) :=
  Ideal.span {F, pderiv 0 F, pderiv 1 F}

noncomputable def tangent (s : Fin 2 → k) (u v : k) : Poly R →ₐ[R] TrivSqZeroExt k k where
  toFun p := ⟨aeval s p, aeval s (pderiv 0 p) * u + aeval s (pderiv 1 p) * v⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' p q := by
    apply TrivSqZeroExt.ext
    · exact map_add (aeval s) p q
    · change aeval s (pderiv 0 (p+q)) * u + aeval s (pderiv 1 (p+q)) * v =
        (aeval s (pderiv 0 p) * u + aeval s (pderiv 1 p) * v) +
        (aeval s (pderiv 0 q) * u + aeval s (pderiv 1 q) * v)
      simp only [map_add]
      ring
  map_mul' p q := by
    ext
    · exact map_mul (aeval s) p q
    · change _ = aeval s p * (aeval s (pderiv 0 q) * u + aeval s (pderiv 1 q) * v) +
          (aeval s (pderiv 0 p) * u + aeval s (pderiv 1 p) * v) * aeval s q
      simp
      ring
  commutes' r := by
    change (⟨aeval s (C r), aeval s (pderiv 0 (C r)) * u + aeval s (pderiv 1 (C r)) * v⟩ :
      TrivSqZeroExt k k) = _
    apply TrivSqZeroExt.ext
    · change aeval s (C r) = algebraMap R k r
      simp
    · change aeval s (pderiv 0 (C r)) * u + aeval s (pderiv 1 (C r)) * v = 0
      simp

private theorem tangent_kernel {s : Fin 2 → k} {u v : k} (F : Poly R)
    (hF : aeval s F = 0) (hD : ∀ i, aeval s (pderiv i F) = 0)
    (hH : ∀ i, aeval s (pderiv 0 (pderiv i F)) * u + aeval s (pderiv 1 (pderiv i F)) * v = 0) :
    crit F ≤ RingHom.ker (tangent (R := R) s u v).toRingHom := by
  apply Ideal.span_le.mpr
  intro p hp
  rcases hp with hp | hp | hp
  · rw [hp]
    apply TrivSqZeroExt.ext
    · exact hF
    · change aeval s (pderiv 0 F) * u + aeval s (pderiv 1 F) * v = 0
      simp [hD]
  · rw [hp]
    exact TrivSqZeroExt.ext (hD 0) (hH 0)
  · obtain hp := Set.mem_singleton_iff.mp hp
    rw [hp]
    exact TrivSqZeroExt.ext (hD 1) (hH 1)

theorem hessian_kernel_trivial (F : Poly R) [Algebra.FormallyUnramified R (Poly R ⧸ crit F)]
    (s : Fin 2 → k) (hF : aeval s F = 0) (hD : ∀ i, aeval s (pderiv i F) = 0)
    (u v : k) (hH : ∀ i, aeval s (pderiv 0 (pderiv i F)) * u +
      aeval s (pderiv 1 (pderiv i F)) * v = 0) : u = 0 ∧ v = 0 := by
  let g := Ideal.Quotient.liftₐ (crit F) (tangent s u v) (tangent_kernel F hF hD hH)
  let z := Ideal.Quotient.liftₐ (crit F) (tangent s 0 0) (tangent_kernel F hF hD (by simp))
  let I := TrivSqZeroExt.kerIdeal k k
  have eq : g = z := by
    apply Algebra.FormallyUnramified.comp_injective I (TrivSqZeroExt.kerIdeal_sq ..)
    apply AlgHom.ext
    intro a
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
    apply Ideal.Quotient.eq.mpr
    change aeval s p - aeval s p = 0
    exact sub_self _
  have he (i : Fin 2) := congrArg (fun h : Poly R ⧸ crit F →ₐ[R] TrivSqZeroExt k k =>
    (h (Ideal.Quotient.mk _ (X i))).snd) eq
  have hu := he 0
  have hv := he 1
  change aeval s (pderiv 0 (X 0 : Poly R)) * u + aeval s (pderiv 1 (X 0 : Poly R)) * v =
    aeval s (pderiv 0 (X 0 : Poly R)) * 0 + aeval s (pderiv 1 (X 0 : Poly R)) * 0 at hu
  change aeval s (pderiv 0 (X 1 : Poly R)) * u + aeval s (pderiv 1 (X 1 : Poly R)) * v =
    aeval s (pderiv 0 (X 1 : Poly R)) * 0 + aeval s (pderiv 1 (X 1 : Poly R)) * 0 at hv
  simpa [pderiv_X, Pi.single_apply] using And.intro hu hv

theorem hessian_det_ne_zero (F : Poly R) [Algebra.FormallyUnramified R (Poly R ⧸ crit F)]
    (s : Fin 2 → k) (hF : aeval s F = 0) (hD : ∀ i, aeval s (pderiv i F) = 0) :
    let h := fun i j : Fin 2 => aeval s (pderiv j (pderiv i F))
    h 0 0 * h 1 1 - h 0 1 * h 1 0 ≠ 0 := by
  let h := fun i j : Fin 2 => aeval s (pderiv j (pderiv i F))
  change h 0 0 * h 1 1 - h 0 1 * h 1 0 ≠ 0
  intro hd
  have inj (u v : k) (e : ∀ i, h i 0 * u + h i 1 * v = 0) :=
    hessian_kernel_trivial F s hF hD u v e
  have cases₂ (i : Fin 2) : i = 0 ∨ i = 1 := by omega
  have row := inj (-(h 0 1)) (h 0 0) (by
    intro i; rcases cases₂ i with rfl | rfl
    · ring
    · linear_combination hd)
  have row' := inj (-(h 1 1)) (h 1 0) (by
    intro i; rcases cases₂ i with rfl | rfl
    · linear_combination -hd
    · ring)
  have bad := inj 1 0 (by
    intro i; rcases cases₂ i with rfl | rfl <;> simp [row.2,row'.2])
  exact one_ne_zero bad.1

end ParshinThickness.Plane
