import Mathlib

namespace JacobianLayers
open MvPolynomial

abbrev A (k : Type*) [CommSemiring k] := MvPolynomial (Fin 2) k
variable {k : Type*} [Field k]

noncomputable def bracket (P Q : A k) : A k :=
  pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q

noncomputable def div (U : Fin 2 → A k) : A k := pderiv 0 (U 0) + pderiv 1 (U 1)

noncomputable def mixed (U V : Fin 2 → A k) : A k :=
  bracket (U 0) (V 1) + bracket (V 0) (U 1)

end JacobianLayers

namespace JacobianLayers

open MvPolynomial

variable {k : Type*} [Field k]

private theorem hom_deriv {d : ℕ} {P : A k} (h : P.IsHomogeneous (1 + d)) (i : Fin 2) :
    (pderiv i P).IsHomogeneous d := by
  simpa only [Nat.add_comm 1 d, Nat.add_sub_cancel] using h.pderiv (i := i)

theorem hom_div {d : ℕ} {U : Fin 2 → A k} (h : ∀ i, (U i).IsHomogeneous (1 + d)) :
    (div U).IsHomogeneous d :=
  (hom_deriv (h 0) 0).add (hom_deriv (h 1) 1)

theorem hom_bracket {a b : ℕ} {P Q : A k} (hP : P.IsHomogeneous (1 + a))
    (hQ : Q.IsHomogeneous (1 + b)) : (bracket P Q).IsHomogeneous (a + b) :=
  ((hom_deriv hP 0).mul (hom_deriv hQ 1)).sub ((hom_deriv hP 1).mul (hom_deriv hQ 0))

theorem hom_mixed {a b : ℕ} {U V : Fin 2 → A k}
    (hU : ∀ i, (U i).IsHomogeneous (1 + a)) (hV : ∀ i, (V i).IsHomogeneous (1 + b)) :
    (mixed U V).IsHomogeneous (a + b) :=
  (hom_bracket (hU 0) (hV 1)).add (by simpa only [Nat.add_comm b a] using hom_bracket (hV 0) (hU 1))

end JacobianLayers

namespace JacobianLayers

theorem expand_layers {k : Type*} [Field k] (U V W : Fin 2 → A k) :
    let F := fun i => (MvPolynomial.X i : A k) + U i + V i + W i
    bracket (F 0) (F 1) =
      1 + (div U + (div V + bracket (U 0) (U 1)) + (div W + mixed U V) +
        (bracket (V 0) (V 1) + mixed U W) + mixed V W + bracket (W 0) (W 1)) := by
  simp [mixed, div, bracket, MvPolynomial.pderiv_X]
  ring

end JacobianLayers

namespace JacobianLayers

open MvPolynomial

theorem separate_six {k : Type*} [Field k] {h : ℕ} (hh : 0 < h) {a b c d e f : A k}
    (ha : a.IsHomogeneous h) (hb : b.IsHomogeneous (2*h))
    (hc : c.IsHomogeneous (3*h)) (hd : d.IsHomogeneous (4*h))
    (he : e.IsHomogeneous (5*h)) (hf : f.IsHomogeneous (6*h))
    (hs : a+b+c+d+e+f = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  have component (m : ℕ) := congrArg (homogeneousComponent (σ := Fin 2) (R := k) m) hs
  simp only [map_add, map_zero, homogeneousComponent_of_mem ha,
    homogeneousComponent_of_mem hb, homogeneousComponent_of_mem hc, homogeneousComponent_of_mem hd,
    homogeneousComponent_of_mem he, homogeneousComponent_of_mem hf] at component
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa (disch := omega) [Nat.ne_of_gt hh] using component h
  · simpa (disch := omega) [Nat.ne_of_gt hh] using component (2*h)
  · simpa (disch := omega) [Nat.ne_of_gt hh] using component (3*h)
  · simpa (disch := omega) [Nat.ne_of_gt hh] using component (4*h)
  · simpa (disch := omega) [Nat.ne_of_gt hh] using component (5*h)
  · simpa (disch := omega) [Nat.ne_of_gt hh] using component (6*h)

end JacobianLayers

open JacobianLayers in
theorem Conjectures.PlanarJacobian.ThreeLayerEquations : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k],
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    ∀ (h : ℕ) (U V W : Fin 2 → A), 0 < h →
    (∀ i, (U i).IsHomogeneous (1 + h) ∧ (V i).IsHomogeneous (1 + 2 * h) ∧
      (W i).IsHomogeneous (1 + 3 * h)) →
    let F : Fin 2 → A := fun i => X i + U i + V i + W i
    let div : (Fin 2 → A) → A := fun H =>
      MvPolynomial.pderiv 0 (H 0) + MvPolynomial.pderiv 1 (H 1)
    let mixed : (Fin 2 → A) → (Fin 2 → A) → A := fun S T =>
      J (S 0) (T 1) + J (T 0) (S 1)
    J (F 0) (F 1) = 1 ↔
      div U = 0 ∧ div V + J (U 0) (U 1) = 0 ∧ div W + mixed U V = 0 ∧
      J (V 0) (V 1) + mixed U W = 0 ∧ mixed V W = 0 ∧ J (W 0) (W 1) = 0) := by
  intro k _ _
  dsimp only
  intro h U V W hh layers
  have hu (i) := (layers i).1
  have hv (i) := (layers i).2.1
  have hw (i) := (layers i).2.2
  have homogeneousB : (div V + bracket (U 0) (U 1)).IsHomogeneous (2*h) := by
    apply (hom_div hv).add
    simpa only [two_mul] using hom_bracket (hu 0) (hu 1)
  have homogeneousC : (div W + mixed U V).IsHomogeneous (3*h) := by
    apply (hom_div hw).add
    convert hom_mixed hu hv using 1
    omega
  have homogeneousD : (bracket (V 0) (V 1) + mixed U W).IsHomogeneous (4*h) := by
    apply MvPolynomial.IsHomogeneous.add
    · convert hom_bracket (hv 0) (hv 1) using 1
      omega
    · convert hom_mixed hu hw using 1
      omega
  have homogeneousE : (mixed V W).IsHomogeneous (5*h) := by
    convert hom_mixed hv hw using 1
    omega
  have homogeneousF : (bracket (W 0) (W 1)).IsHomogeneous (6*h) := by
    convert hom_bracket (hw 0) (hw 1) using 1
    omega
  change bracket (MvPolynomial.X 0 + U 0 + V 0 + W 0) (MvPolynomial.X 1 + U 1 + V 1 + W 1) = 1 ↔
    div U = 0 ∧ div V + bracket (U 0) (U 1) = 0 ∧ div W + mixed U V = 0 ∧
    bracket (V 0) (V 1) + mixed U W = 0 ∧ mixed V W = 0 ∧ bracket (W 0) (W 1) = 0
  rw [expand_layers U V W]
  constructor
  · intro total
    apply separate_six hh (hom_div hu) homogeneousB homogeneousC homogeneousD homogeneousE homogeneousF
    linear_combination total
  · rintro ⟨a,b,c,d,e,f⟩
    simp only [a,b,c,d,e,f,add_zero]
