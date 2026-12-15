import Conjectures.Goldbach.Anon16Fermat7p11.Part13HeightSupport

noncomputable section
namespace F711.HeightData
open Polynomial

section
variable {G : Type} [AddCommGroup G] {n : ℕ}

theorem character_charts (k : G → Fin n → K)
    (hne : ∀ P i, k P i ≠ 0) (hm : ∀ P Q i, k (P + Q) i = k P i * k Q i)
    (g : G) : Charts k g := by
  let q (a : Fin n × Fin n) := if a.2 = a.1 then (k g a.1)⁻¹ else 0
  refine ⟨0, 1, fun _ a => MvPolynomial.C (q a),
    fun _ a => MvPolynomial.isHomogeneous_C _ _, fun P => ⟨0,1,one_ne_zero,?_⟩⟩
  intro i
  simp only [MvPolynomial.eval_C, one_mul, q, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, two_smul, hm, inv_mul_cancel_left₀ (hne g i), zero_add, sq]

def charCoord {A : Type} [AddCommGroup A] (e : G ≃+ (Fin n →₀ ℤ) × A)
    (P : G) (i : Fin (n+1)) : K := (2 : K) ^ (Fin.cons (α := fun _ => ℤ) 0 (fun j : Fin n => (e P).1 j) i)

theorem charCoord_finite {A : Type} [AddCommGroup A] [Finite A]
    (e : G ≃+ (Fin n →₀ ℤ) × A) (u : Fin (n+1) × Fin (n+1) → K) :
    {P | ratios (charCoord e P) = u}.Finite := by
  apply Set.Finite.of_injOn (f := fun P => (e P).2) (t := Set.univ)
      (Set.mapsTo_univ _ _) _ Set.finite_univ
  intro P hP Q hQ h
  apply e.injective
  refine Prod.ext ?_ h
  ext i
  have eq : ratios (charCoord e P) = ratios (charCoord e Q) :=
    Eq.trans hP (Eq.symm hQ)
  have h2 := congrFun eq (i.succ,0)
  simp only [ratios,charCoord,Fin.cons_succ,Fin.cons_zero,zpow_zero,div_one] at h2
  apply zpow_right_injective₀ (by norm_num : (0:ℚ) < 2) (by norm_num)
  apply (algebraMap ℚ K).injective
  simpa only [map_zpow₀,map_ofNat] using h2

theorem charCoord_charts {A : Type} [AddCommGroup A] (e : G ≃+ (Fin n →₀ ℤ) × A)
    (g : G) : Charts (charCoord e) g := by
  apply character_charts
  · exact fun P i => zpow_ne_zero _ (by norm_num : (2:K) ≠ 0)
  intro P Q i
  unfold charCoord
  rw [← zpow_add₀ (by norm_num : (2:K) ≠ 0), map_add]
  cases i using Fin.cases with
  | zero => simp
  | succ j => simp

end

/-- Coordinates from the free quotient give one diagonal constant chart for every
translate. The finite summand affects only the sizes of the fibers. -/
theorem model_of_fg {p : K[X]} (h : Module.Finite ℤ (Jac p)) : Nonempty (Model p) := by
  let := Module.Finite.iff_addGroup_fg.mp h
  obtain ⟨n,ι,fi,q,hq,r,⟨e⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod (Jac p)
  let A := fun i => ZMod (q i ^ r i)
  let : ∀ i, NeZero (q i ^ r i) := fun i => ⟨pow_ne_zero _ (hq i).ne_zero⟩
  let : Finite (DirectSum ι A) := Finite.of_injective _ (DirectSum.addEquivProd A).injective
  exact ⟨⟨n+1,charCoord e,charCoord_finite e,charCoord_charts e⟩⟩

theorem model_iff_fg {p : K[X]}
    (hw : (nsmulAddMonoidHom (α := Jac p) 2).range.FiniteIndex) :
    Nonempty (Model p) ↔ Module.Finite ℤ (Jac p) :=
  ⟨fun ⟨m⟩ => fg m hw, model_of_fg⟩

end F711.HeightData
end
