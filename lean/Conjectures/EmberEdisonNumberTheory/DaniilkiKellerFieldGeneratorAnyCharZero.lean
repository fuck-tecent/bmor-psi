import Mathlib
import Conjectures.PlanarJacobian.AuditFieldGeneratorInverse
import Conjectures.PlanarJacobian.InverseDescent

open MvPolynomial

private theorem fieldGenerator_baseChange {k K : Type} [Field k] [Field K]
    (f : k →+* K) (P : MvPolynomial (Fin 2) k)
    (t : FractionRing (MvPolynomial (Fin 2) k))
    (ht : IntermediateField.adjoin k
        {algebraMap (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k)) P, t} = ⊤) :
    ∃ u : FractionRing (MvPolynomial (Fin 2) K),
      IntermediateField.adjoin K
        {algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
          (MvPolynomial.map f P), u} = ⊤ := by
  let A := MvPolynomial (Fin 2) k
  let B := MvPolynomial (Fin 2) K
  let L := FractionRing A
  let M := FractionRing B
  let emb := algebraMap A L
  let emb' := algebraMap B M
  let g : A →+* B := MvPolynomial.map f
  let F : L →+* M := IsFractionRing.map (j := g) (MvPolynomial.map_injective f f.injective)
  have mapEmb (p : A) : F (emb p) = emb' (g p) := by
    exact IsLocalization.map_eq _ p
  let E := IntermediateField.adjoin K ({emb' (g P), F t} : Set M)
  let S := E.toSubfield.comap F
  have hbase : Set.range (algebraMap k L) ⊆ S := by
    rintro _ ⟨c, rfl⟩
    change F (algebraMap k L c) ∈ E
    rw [IsScalarTower.algebraMap_apply k A L]
    change F (emb (C c)) ∈ E
    rw [mapEmb]
    change emb' (MvPolynomial.map f (C c)) ∈ E
    rw [map_C]
    change algebraMap B M (algebraMap K B (f c)) ∈ E
    rw [← IsScalarTower.algebraMap_apply K B M]
    exact E.algebraMap_mem _
  have hgens : ({emb P, t} : Set L) ⊆ S := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · change F (emb P) ∈ E
      rw [mapEmb]
      exact IntermediateField.subset_adjoin K _ (by simp)
    · obtain rfl := Set.mem_singleton_iff.mp hx
      exact IntermediateField.subset_adjoin K _ (by simp)
  have hS : (IntermediateField.adjoin k ({emb P, t} : Set L)).toSubfield ≤ S :=
    IntermediateField.adjoin_le_subfield k {emb P, t} hbase hgens
  have hX (i : Fin 2) : emb' (X i) ∈ E := by
    have h : emb (X i) ∈ S := hS (by rw [ht]; trivial)
    change F (emb (X i)) ∈ E at h
    rwa [mapEmb, show g (X i) = X i from map_X f i] at h
  have hpoly (p : B) : emb' p ∈ E := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      change algebraMap B M (algebraMap K B c) ∈ E
      rw [← IsScalarTower.algebraMap_apply K B M]
      exact E.algebraMap_mem c
    | add p q hp hq =>
      rw [map_add]
      exact E.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      exact E.mul_mem hp (hX i)
  refine ⟨F t, top_unique ?_⟩
  change ⊤ ≤ E
  intro u _
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective B u
  exact E.div_mem (hpoly a) (hpoly b)

set_option maxHeartbeats 1200000 in
theorem Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorAnyCharZero :
    ∀ (k : Type) [Field k] [CharZero k],
      let A := MvPolynomial (Fin 2) k
      let L := FractionRing A
      ∀ P Q : A,
        IsUnit (MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
          MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q) →
        (∃ t : L, IntermediateField.adjoin k
          ({algebraMap A L P, t} : Set L) = ⊤) →
        ∃ G : Fin 2 → A,
          (fun i => MvPolynomial.bind₁ ![P, Q] (G i)) = MvPolynomial.X ∧
          (fun i => MvPolynomial.bind₁ G (![P, Q] i)) = MvPolynomial.X := by
  classical
  intro k _ _ A L P Q hj
  rintro ⟨t, ht⟩
  let K := AlgebraicClosure k
  let f : k →+* K := algebraMap k K
  have hjK : IsUnit (pderiv 0 (map f P) * pderiv 1 (map f Q) -
      pderiv 1 (map f P) * pderiv 0 (map f Q)) := by
    simpa only [map_sub, map_mul, pderiv_map] using hj.map (MvPolynomial.map f)
  have hK := Conjectures.PlanarJacobian.AuditFieldGeneratorInverse K (map f P) (map f Q) hjK (fieldGenerator_baseChange f P t ht)
  have hmap : (fun i : Fin 2 => map f (![P, Q] i)) = ![map f P, map f Q] := by
    funext i
    fin_cases i <;> rfl
  apply (Conjectures.PlanarJacobian.InverseDescent k K f ![P, Q]).mpr
  have hmap_apply (i : Fin 2) := congrFun hmap i
  simpa only [hmap, hmap_apply] using hK
