import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.LinearAlgebra.Basis.VectorSpace

open MvPolynomial

namespace PlanarInverseDescent

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
private abbrev Plane (R : Type*) [CommSemiring R] := MvPolynomial (Fin 2) R

private noncomputable def project (r : K →ₗ[k] k) (p : Plane K) : Plane k :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange r r.map_zero (AddMonoidAlgebra.coeff p))

private theorem proj_coeff (r : K →ₗ[k] k) (p : Plane K) (d : Fin 2 →₀ ℕ) :
    (project r p).coeff d = r (p.coeff d) := rfl

private theorem proj_add (r : K →ₗ[k] k) (p q : Plane K) :
    project r (p + q) = project r p + project r q := by
  ext d
  simp [proj_coeff]

private theorem proj_mon (r : K →ₗ[k] k) (d : Fin 2 →₀ ℕ) (a : K) :
    project r (monomial d a) = monomial d (r a) := by
  classical
  ext e
  simp only [proj_coeff, coeff_monomial]
  split <;> simp_all

private theorem proj_scaled (r : K →ₗ[k] k) (a : K) (p : Plane k) :
    project r (C a * map (algebraMap k K) p) = C (r a) * p := by
  ext d
  simp only [proj_coeff, coeff_C_mul, coeff_map]
  rw [mul_comm a, ← Algebra.smul_def, r.map_smul, smul_eq_mul, mul_comm]

private theorem proj_subst (r : K →ₗ[k] k) (F : Fin 2 → Plane k) (p : Plane K) :
    project r (bind₁ (fun i => map (algebraMap k K) (F i)) p) = bind₁ F (project r p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [proj_mon, bind₁_monomial, bind₁_monomial]
    simpa only [map_prod, map_pow] using
      proj_scaled r a (∏ i ∈ d.support, F i ^ d i)
  | add p q hp hq => simp only [map_add, proj_add, hp, hq]

end PlanarInverseDescent

open PlanarInverseDescent


theorem Conjectures.PlanarJacobian.InverseDescent : (by
  classical
  exact
    ∀ (k K : Type*) [Field k] [Field K] (f : k →+* K),
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let Inv : (Fin 2 → A) → Prop := fun F =>
      ∃ G : Fin 2 → A,
        (fun i => MvPolynomial.bind₁ F (G i)) = X ∧
        (fun i => MvPolynomial.bind₁ G (F i)) = X
    let B := MvPolynomial (Fin 2) K
    let Y : Fin 2 → B := MvPolynomial.X
    let InvK : (Fin 2 → B) → Prop := fun F =>
      ∃ G : Fin 2 → B,
        (fun i => MvPolynomial.bind₁ F (G i)) = Y ∧
        (fun i => MvPolynomial.bind₁ G (F i)) = Y
    ∀ F : Fin 2 → A, Inv F ↔ InvK (fun i => MvPolynomial.map f (F i))) := by
  classical
  intro k K _ _ f
  dsimp only
  intro F
  constructor
  · rintro ⟨G, hFG, hGF⟩
    refine ⟨fun i => map f (G i), ?_, ?_⟩ <;> funext i
    · simp only [← map_bind₁, congrFun hFG i, map_X]
    · simp only [← map_bind₁, congrFun hGF i, map_X]
  · letI := f.toAlgebra
    let ι := Algebra.linearMap k K
    obtain ⟨r, hr⟩ := ι.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (show Function.Injective ι from f.injective))
    have hr1 : r 1 = 1 := by
      simpa [ι] using LinearMap.congr_fun hr (1 : k)
    rintro ⟨G, hFG, hGF⟩
    let H := fun i => project r (G i)
    have hFH : (fun i => bind₁ F (H i)) = X := by
      funext i
      rw [show bind₁ F (H i) = _ from (proj_subst r F (G i)).symm]
      change project r (bind₁ (fun i => map f (F i)) (G i)) = X i
      rw [congrFun hFG i]
      change project r (monomial (Finsupp.single i 1) 1) = _
      rw [proj_mon, hr1]
      rfl
    refine ⟨H, hFH, ?_⟩
    funext i
    apply MvPolynomial.map_injective f f.injective
    have hGH (j : Fin 2) : map f (H j) = G j := by
      calc
        _ = bind₁ G (bind₁ (fun i => map f (F i)) (map f (H j))) := by
          rw [bind₁_bind₁, hGF, bind₁_X_left]; rfl
        _ = G j := by rw [← map_bind₁, congrFun hFH j, map_X, bind₁_X_right]
    simpa only [map_bind₁, hGH, map_X] using congrFun hGF i
