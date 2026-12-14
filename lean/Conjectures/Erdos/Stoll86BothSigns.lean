import Conjectures.Erdos.Stoll86HalfExistence
import Conjectures.Erdos.Stoll86HalfDescent
import Conjectures.Erdos.Stoll86ProductTail

theorem Conjectures.Erdos.Stoll86BothSigns : (by
  classical
  exact
    ∀ g : ℕ, 1 ≤ g →
    let l := 2*g+1
    ∀ (K : Type) [NormedField K] [CompleteSpace K] [IsUltrametricDist K],
    ∀ (ι : Padic 2 →+* K), Isometry ι →
    ∀ w : K, w^l = 2 →
    let factors := fun n : ℕ =>
      if Odd (padicValNat 2 (n+1)) then 1 + w^(l+(n+1)) else (1 : K)
    ∃ P, HasProd factors P ∧ P ≠ 0 ∧
      let X := (Polynomial.X : Polynomial (Padic 2))
      let C := Polynomial.C (R := Padic 2)
      let f := 5*(4*X^l+1)
      let F := (Polynomial.X : Polynomial (Polynomial (Padic 2)))^2 - Polynomial.C f
      let I := fun (u v : Polynomial (Padic 2)) =>
        Ideal.span ({AdjoinRoot.of F u, AdjoinRoot.root F - AdjoinRoot.of F v} : Set (AdjoinRoot F))
      ∀ x : Padic 2, (x = 1+4 ∨ x = 1-4) →
      let good := fun y : Padic 2 => 5*y^2 = 4*x^l+1 ∧ ‖y-1‖ ≤ (1:ℝ)/4
      let half := fun (y : Padic 2) (u v : Polynomial (Padic 2)) =>
        u.Monic ∧ u.natDegree ≤ g ∧ v.natDegree < u.natDegree ∧ u ∣ f - v^2 ∧
        Submodule.IsPrincipal ((I u v)^2 * I (X-C x) (C (-5*y)) * I (X-1) (C 5))
      ((∃ y, good y) ∧ ∀ y, good y → ∃ u v, half y u v) ∧
      ∀ y u v, good y → half y u v →
      let d := (-5 : K)^u.natDegree * Polynomial.eval₂ ι (-(w^2)⁻¹) u
      d ≠ 0 ∧ IsSquare (d / P)) := by
  classical
  intro g hg
  dsimp only
  intro K _ _ _ ι hi w hw
  obtain ⟨P, hP_prod, hP_ne, hz_ne, hsq_zP⟩ :=
    Conjectures.Erdos.Stoll86ProductTail g hg K ι hi w hw
  refine ⟨P, hP_prod, hP_ne, ?_⟩
  intro x hx
  refine ⟨Conjectures.Erdos.Stoll86HalfExistence g hg x hx, ?_⟩
  intro y u v hgood hhalf
  obtain ⟨hd_ne, _, hsq_dz⟩ :=
    Conjectures.Erdos.Stoll86HalfDescent g hg K ι hi w hw x hx y u v hgood hhalf
  refine ⟨hd_ne, ?_⟩
  set z : K := 1 + 2 * ∑ j ∈ Finset.range g,
    if Even (padicValNat 2 (j + 1)) then w ^ (2 * (j + 1)) else (0 : K)
  set d : K := (-5 : K) ^ u.natDegree * Polynomial.eval₂ ι (-(w ^ 2)⁻¹) u
  have hmul : d / P = (d / z) * (z / P) := by
    field_simp [hz_ne, hP_ne]
  rw [hmul]
  exact hsq_dz.mul hsq_zP
