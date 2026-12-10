import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Gate27PlaneHessian

open Algebra

namespace ParshinThickness.Surface

variable {A S k : Type} [CommRing A] [CommRing S] [Field k] [Algebra A S] [Algebra A k]
variable (q : S →ₐ[A] k) (d₀ d₁ : Derivation A S S)

private def tangent (u v : k) : S →ₐ[A] TrivSqZeroExt k k where
  toFun s := ⟨q s, q (d₀ s)*u + q (d₁ s)*v⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · exact map_add q x y
    change q (d₀ (x+y))*u + q (d₁ (x+y))*v = _ + _
    simp only [map_add]
    ring
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul q x y
    change q (d₀ (x*y))*u + q (d₁ (x*y))*v =
      q x*(q (d₀ y)*u + q (d₁ y)*v) + (q (d₀ x)*u + q (d₁ x)*v)*q y
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
    ring
  commutes' x := by
    apply TrivSqZeroExt.ext
    · exact q.commutes x
    change q (d₀ (algebraMap A S x))*u + q (d₁ (algebraMap A S x))*v = 0
    simp

noncomputable abbrev criticalIdeal (F : S) := Ideal.span {F,d₀ F,d₁ F}

private theorem hessian_kernel (F x y : S)
    (hx₀ : d₀ x=1) (hy₀ : d₀ y=0) (hx₁ : d₁ x=0) (hy₁ : d₁ y=1)
    [FormallyUnramified A (S ⧸ criticalIdeal d₀ d₁ F)]
    (hF : q F=0) (h₀ : q (d₀ F)=0) (h₁ : q (d₁ F)=0)
    (u v : k) (e₀ : q (d₀ (d₀ F))*u + q (d₁ (d₀ F))*v=0)
    (e₁ : q (d₀ (d₁ F))*u + q (d₁ (d₁ F))*v=0) : u=0 ∧ v=0 := by
  let I := criticalIdeal d₀ d₁ F
  have vanish (a b : k) (e₀ : q (d₀ (d₀ F))*a + q (d₁ (d₀ F))*b=0)
      (e₁ : q (d₀ (d₁ F))*a + q (d₁ (d₁ F))*b=0) :
      I ≤ RingHom.ker (tangent q d₀ d₁ a b).toRingHom := by
    apply Ideal.span_le.mpr
    intro r hr
    rcases hr with hr | hr | hr
    · rw [hr]
      exact TrivSqZeroExt.ext hF (by change q (d₀ F)*a + q (d₁ F)*b=0; simp [h₀,h₁])
    · rw [hr]
      exact TrivSqZeroExt.ext h₀ e₀
    · rw [Set.mem_singleton_iff.mp hr]
      exact TrivSqZeroExt.ext h₁ e₁
  let g := Ideal.Quotient.liftₐ I (tangent q d₀ d₁ u v) (vanish u v e₀ e₁)
  let z := Ideal.Quotient.liftₐ I (tangent q d₀ d₁ 0 0) (vanish 0 0 (by simp) (by simp))
  have eq : g = z := by
    apply FormallyUnramified.comp_injective (TrivSqZeroExt.kerIdeal k k) (TrivSqZeroExt.kerIdeal_sq ..)
    apply AlgHom.ext
    intro b
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective b
    apply Ideal.Quotient.eq.mpr
    change q r - q r = 0
    exact sub_self _
  have he (r : S) : q (d₀ r)*u + q (d₁ r)*v = q (d₀ r)*0 + q (d₁ r)*0 :=
    congrArg (fun h : S ⧸ I →ₐ[A] TrivSqZeroExt k k => (h (Ideal.Quotient.mk _ r)).snd) eq
  exact ⟨by simpa [hx₀,hx₁] using he x, by simpa [hy₀,hy₁] using he y⟩

/-- In any characteristic the quadratic form cutting out the node has nonzero
discriminant, provided its critical locus is unramified and its two coordinates
have normalized ambient derivations. -/
theorem quad_discriminant_ne_zero (F x y a b c : S) (h : A)
    (hform : F = algebraMap A S h + a*x^2 + b*x*y + c*y^2)
    (ex : q x=0) (ey : q y=0) (eF : q F=0)
    (hx₀ : d₀ x=1) (hy₀ : d₀ y=0) (hx₁ : d₁ x=0) (hy₁ : d₁ y=1)
    [FormallyUnramified A (S ⧸ criticalIdeal d₀ d₁ F)] :
    (q b)^2 - 4*q a*q c ≠ 0 := by
  have H₀ : q (d₀ F) = 0 := by simp [hform, pow_two, Derivation.leibniz, ex, ey]
  have H₁ : q (d₁ F) = 0 := by simp [hform, pow_two, Derivation.leibniz, ex, ey]
  have H₀₀ : q (d₀ (d₀ F)) = 2*q a := by
    simp [hform, pow_two, Derivation.leibniz, hx₀, hy₀, ex, ey]; ring
  have H₀₁ : q (d₁ (d₀ F)) = q b := by
    simp [hform, pow_two, Derivation.leibniz, hx₀, hy₀, hx₁, hy₁, ex, ey]
  have H₁₀ : q (d₀ (d₁ F)) = q b := by
    simp [hform, pow_two, Derivation.leibniz, hx₁, hy₁, hx₀, hy₀, ex, ey]
  have H₁₁ : q (d₁ (d₁ F)) = 2*q c := by
    simp [hform, pow_two, Derivation.leibniz, hx₁, hy₁, ex, ey]; ring
  intro hd
  have inj (u v : k) (h0 : 2*q a*u + q b*v=0) (h1 : q b*u + 2*q c*v=0) : u=0 ∧ v=0 := by
    apply hessian_kernel q d₀ d₁ F x y hx₀ hy₀ hx₁ hy₁ eF H₀ H₁ u v <;> simp_all
  have kn := inj (-(q b)) (2*q a) (by ring) (by linear_combination -hd)
  have kn' := inj (-(2*q c)) (q b) (by linear_combination hd) (by ring)
  exact one_ne_zero (inj 1 0 (by simp [kn.2]) (by simp [kn'.2])).1

end ParshinThickness.Surface
