import Conjectures.PlanarJacobian.DegreeWindowReduction
import Conjectures.PlanarJacobian.BranchCoefficientEncoding
import Conjectures.PlanarJacobian.WindowBranch1Certificate
import Conjectures.PlanarJacobian.WindowBranch2Certificate

noncomputable section
namespace BlueWindowClass

open MvPolynomial

private def eOfNat (e : ℕ × ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 e.1 + Finsupp.single 1 e.2

private theorem eOfNat_coords (e : Fin 2 →₀ ℕ) : eOfNat (e 0, e 1) = e := by
  ext i
  fin_cases i <;> simp [eOfNat]

private theorem eOfNat_inj {a b : ℕ × ℕ} (h : eOfNat a = eOfNat b) : a = b := by
  have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
  have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
  simp [eOfNat] at h0 h1
  exact Prod.ext h0 h1

private theorem map_pderiv_eq {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (i : Fin 2) (p : MvPolynomial (Fin 2) R) :
    map φ (pderiv i p) = pderiv i (map φ p) := by
  classical
  ext d
  simp [coeff_map, coeff_pderiv, map_mul, map_natCast]

private theorem eval_univ_false {k : Type*} [Field k] [CharZero k]
    {a b : ℕ} {Vp Vq : List (ℕ × ℕ)}
    {P Q : MvPolynomial (Fin 2) k}
    (hP_supp : ∀ e ∈ P.support, e 0 ≤ a ∧ e 1 ≤ b ∧
      ((e 0 : ℚ), (e 1 : ℚ)) ∈ convexHull ℚ ((fun v : ℕ × ℕ => ((v.1 : ℚ), (v.2 : ℚ))) '' {v | v ∈ Vp}))
    (hP_vert : ∀ v ∈ Vp, P.coeff (eOfNat v) ≠ 0)
    {c d : ℕ}
    (hQ_supp : ∀ e ∈ Q.support, e 0 ≤ c ∧ e 1 ≤ d ∧
      ((e 0 : ℚ), (e 1 : ℚ)) ∈ convexHull ℚ ((fun v : ℕ × ℕ => ((v.1 : ℚ), (v.2 : ℚ))) '' {v | v ∈ Vq}))
    (hQ_vert : ∀ v ∈ Vq, Q.coeff (eOfNat v) ≠ 0)
    (hJ : pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q = X 0 ^ 2)
    (hcert : by
      classical
      exact
        let point : ℕ × ℕ → ℚ × ℚ := fun e => ((e.1 : ℚ), (e.2 : ℚ))
        let poly : List (ℕ × ℕ) → Set (ℚ × ℚ) := fun vertices =>
          convexHull ℚ (point '' {e | e ∈ vertices})
        let Ep := {e : Fin (a + 1) × Fin (b + 1) // point (e.1.val, e.2.val) ∈ poly Vp}
        let Eq := {e : Fin (c + 1) × Fin (d + 1) // point (e.1.val, e.2.val) ∈ poly Vq}
        let R := MvPolynomial ((Ep ⊕ Eq) ⊕ Unit) ℚ
        let A := MvPolynomial (Fin 2) R
        let Pu : A := Finset.univ.sum (fun e : Ep =>
          MvPolynomial.monomial (eOfNat (e.val.1.val, e.val.2.val))
            (MvPolynomial.X (Sum.inl (Sum.inl e)) : R))
        let Qu : A := Finset.univ.sum (fun e : Eq =>
          MvPolynomial.monomial (eOfNat (e.val.1.val, e.val.2.val))
            (MvPolynomial.X (Sum.inl (Sum.inr e)) : R))
        let vprod := (Vp.map (fun e => Pu.coeff (eOfNat e))).prod *
          (Vq.map (fun e => Qu.coeff (eOfNat e))).prod
        let z : R := MvPolynomial.X (Sum.inr ())
        let difference :=
          (pderiv 0 Pu * pderiv 1 Qu - pderiv 1 Pu * pderiv 0 Qu) - (MvPolynomial.X (0 : Fin 2) : A) ^ 2
        let I : Ideal R := Ideal.span
          (({z * vprod - 1} : Set R) ∪
            Set.range (fun e : Fin 2 →₀ ℕ => difference.coeff e))
        (1 : R) ∈ I) : False := by
  classical
  let point : ℕ × ℕ → ℚ × ℚ := fun e => ((e.1 : ℚ), (e.2 : ℚ))
  let poly : List (ℕ × ℕ) → Set (ℚ × ℚ) := fun vertices =>
    convexHull ℚ (point '' {e | e ∈ vertices})
  let Ep := {e : Fin (a + 1) × Fin (b + 1) // point (e.1.val, e.2.val) ∈ poly Vp}
  let Eq := {e : Fin (c + 1) × Fin (d + 1) // point (e.1.val, e.2.val) ∈ poly Vq}
  let R := MvPolynomial ((Ep ⊕ Eq) ⊕ Unit) ℚ
  let A := MvPolynomial (Fin 2) R
  let Pu : A := Finset.univ.sum (fun e : Ep =>
    MvPolynomial.monomial (eOfNat (e.val.1.val, e.val.2.val))
      (MvPolynomial.X (Sum.inl (Sum.inl e)) : R))
  let Qu : A := Finset.univ.sum (fun e : Eq =>
    MvPolynomial.monomial (eOfNat (e.val.1.val, e.val.2.val))
      (MvPolynomial.X (Sum.inl (Sum.inr e)) : R))
  let vprod := (Vp.map (fun e => Pu.coeff (eOfNat e))).prod *
    (Vq.map (fun e => Qu.coeff (eOfNat e))).prod
  let z : R := MvPolynomial.X (Sum.inr ())
  let difference :=
    (pderiv 0 Pu * pderiv 1 Qu - pderiv 1 Pu * pderiv 0 Qu) - (MvPolynomial.X (0 : Fin 2) : A) ^ 2
  let vprodK : k :=
    (Vp.map (fun e => P.coeff (eOfNat e))).prod *
    (Vq.map (fun e => Q.coeff (eOfNat e))).prod
  have hvprodK : vprodK ≠ 0 := by
    apply mul_ne_zero
    · exact List.prod_ne_zero (by
        intro hmem
        obtain ⟨v, hv, hv0⟩ := List.mem_map.mp hmem
        exact hP_vert v hv hv0)
    · exact List.prod_ne_zero (by
        intro hmem
        obtain ⟨v, hv, hv0⟩ := List.mem_map.mp hmem
        exact hQ_vert v hv hv0)
  let val : (Ep ⊕ Eq) ⊕ Unit → k
    | Sum.inl (Sum.inl e) => P.coeff (eOfNat (e.val.1.val, e.val.2.val))
    | Sum.inl (Sum.inr e) => Q.coeff (eOfNat (e.val.1.val, e.val.2.val))
    | Sum.inr () => vprodK⁻¹
  let φ : R →+* k := MvPolynomial.eval₂Hom (algebraMap ℚ k) val
  have hφX (u : (Ep ⊕ Eq) ⊕ Unit) : φ (MvPolynomial.X u) = val u := MvPolynomial.eval₂Hom_X' _ _ _
  have hPu : map φ Pu = P := by
    ext e
    rw [coeff_map, coeff_sum]
    simp only [coeff_monomial, map_sum]
    by_cases he : e ∈ P.support
    · obtain ⟨h0, h1, hpoly⟩ := hP_supp e he
      let idx : Ep := ⟨(⟨e 0, Nat.lt_succ_of_le h0⟩, ⟨e 1, Nat.lt_succ_of_le h1⟩), hpoly⟩
      rw [Finset.sum_eq_single idx]
      · simp only [idx, eOfNat_coords, ↓reduceIte, hφX, val]
      · intro x _ hne
        have hneq : eOfNat (x.val.1.val, x.val.2.val) ≠ e := by
          intro eq
          apply hne
          rw [← eOfNat_coords e] at eq
          have hpair := eOfNat_inj eq
          apply Subtype.ext
          exact Prod.ext (Fin.ext (congrArg Prod.fst hpair)) (Fin.ext (congrArg Prod.snd hpair))
        simp [hneq]
      · intro hnot; exact (hnot (Finset.mem_univ idx)).elim
    · have h0 : P.coeff e = 0 := notMem_support_iff.mp he
      rw [h0]
      apply Finset.sum_eq_zero
      intro x _
      by_cases hmatch : eOfNat (x.val.1.val, x.val.2.val) = e
      · simp only [hmatch, ↓reduceIte, hφX, val, h0]
      · simp [hmatch]
  have hQu : map φ Qu = Q := by
    ext e
    rw [coeff_map, coeff_sum]
    simp only [coeff_monomial, map_sum]
    by_cases he : e ∈ Q.support
    · obtain ⟨h0, h1, hpoly⟩ := hQ_supp e he
      let idx : Eq := ⟨(⟨e 0, Nat.lt_succ_of_le h0⟩, ⟨e 1, Nat.lt_succ_of_le h1⟩), hpoly⟩
      rw [Finset.sum_eq_single idx]
      · simp only [idx, eOfNat_coords, ↓reduceIte, hφX, val]
      · intro x _ hne
        have hneq : eOfNat (x.val.1.val, x.val.2.val) ≠ e := by
          intro eq
          apply hne
          rw [← eOfNat_coords e] at eq
          have hpair := eOfNat_inj eq
          apply Subtype.ext
          exact Prod.ext (Fin.ext (congrArg Prod.fst hpair)) (Fin.ext (congrArg Prod.snd hpair))
        simp [hneq]
      · intro hnot; exact (hnot (Finset.mem_univ idx)).elim
    · have h0 : Q.coeff e = 0 := notMem_support_iff.mp he
      rw [h0]
      apply Finset.sum_eq_zero
      intro x _
      by_cases hmatch : eOfNat (x.val.1.val, x.val.2.val) = e
      · simp only [hmatch, ↓reduceIte, hφX, val, h0]
      · simp [hmatch]
  have hdiff : map φ difference = 0 := by
    dsimp only [difference]
    simp only [map_sub, map_mul, map_pow, map_pderiv_eq, hPu, hQu, map_X, hJ, sub_self]
  have hvprod_map : φ vprod = vprodK := by
    dsimp only [vprod, vprodK]
    rw [map_mul, map_list_prod, map_list_prod, List.map_map, List.map_map]
    congr 1
    · congr 1
      apply List.map_congr_left
      intro v _
      change φ (Pu.coeff (eOfNat v)) = P.coeff (eOfNat v)
      rw [← coeff_map, hPu]
    · congr 1
      apply List.map_congr_left
      intro v _
      change φ (Qu.coeff (eOfNat v)) = Q.coeff (eOfNat v)
      rw [← coeff_map, hQu]
  have hker : Ideal.span
      (({z * vprod - 1} : Set R) ∪ Set.range (fun e : Fin 2 →₀ ℕ => difference.coeff e)) ≤
      RingHom.ker φ := by
    rw [Ideal.span_le]
    intro r hr
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases hr with h1 | ⟨e, rfl⟩
    · rw [Set.mem_singleton_iff] at h1
      subst r
      rw [map_sub, map_mul, map_one, hvprod_map, hφX]
      dsimp only [val]
      rw [inv_mul_cancel₀ hvprodK, sub_self]
    · rw [← coeff_map, hdiff]
      simp
  have h1 : φ 1 = 0 := hker hcert
  rw [map_one] at h1
  exact one_ne_zero h1

private theorem int_nat_hull_eq (L : List (ℕ × ℕ)) :
    convexHull ℚ ((fun e : ℤ × ℕ => ((e.1 : ℚ), (e.2 : ℚ))) ''
      {e | e ∈ L.map (fun v : ℕ × ℕ => ((v.1 : ℤ), v.2))}) =
    convexHull ℚ ((fun e : ℕ × ℕ => ((e.1 : ℚ), (e.2 : ℚ))) '' {e | e ∈ L}) := by
  congr 1
  ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v, hv, by simp⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨((v.1 : ℤ), v.2), ⟨v, hv, rfl⟩, by simp⟩

theorem exclude_72_108 {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    (U V : MvPolynomial (Fin 2) k)
    (hu : U.totalDegree = 72) (hv : V.totalDegree = 108)
    (hj : IsUnit (pderiv 0 U * pderiv 1 V - pderiv 1 U * pderiv 0 V))
    (hbad : ¬ ∃ G : Fin 2 → MvPolynomial (Fin 2) k,
      (fun i => bind₁ ![U, V] (G i)) = X ∧ (fun i => bind₁ G (![U, V] i)) = X) : False := by
  obtain ⟨P, Q, hJPQ, hbr⟩ :=
    Conjectures.PlanarJacobian.DegreeWindowReduction k U V hu hv hj hbad
  rcases hbr with ⟨hNP, hNQ⟩ | ⟨hNP, hNQ⟩
  · have henc := (Conjectures.PlanarJacobian.BranchCoefficientEncoding k true P Q).mp ⟨hNP, hNQ, hJPQ⟩
    let VpN : List (ℕ × ℕ) := [(0, 0), (1, 0), (8, 14), (8, 16), (0, 8)]
    let VqN : List (ℕ × ℕ) := [(0, 0), (2, 1), (12, 21), (12, 24), (0, 12)]
    have hVp_eq : convexHull ℚ ((fun e : ℤ × ℕ => ((e.1 : ℚ), (e.2 : ℚ))) ''
        {e | e ∈ ([(0, 0), (1, 0), (8, 14), (8, 16), (0, 8)] : List (ℤ × ℕ))}) =
      convexHull ℚ ((fun e : ℕ × ℕ => ((e.1 : ℚ), (e.2 : ℚ))) '' {e | e ∈ VpN}) :=
      int_nat_hull_eq VpN
    have hVq_eq : convexHull ℚ ((fun e : ℤ × ℕ => ((e.1 : ℚ), (e.2 : ℚ))) ''
        {e | e ∈ ([(0, 0), (2, 1), (12, 21), (12, 24), (0, 12)] : List (ℤ × ℕ))}) =
      convexHull ℚ ((fun e : ℕ × ℕ => ((e.1 : ℚ), (e.2 : ℚ))) '' {e | e ∈ VqN}) :=
      int_nat_hull_eq VqN
    refine eval_univ_false (a := 8) (b := 16) (c := 12) (d := 24) (Vp := VpN) (Vq := VqN)
      ?_ ?_ ?_ ?_ hJPQ Conjectures.PlanarJacobian.WindowBranch1Certificate
    · intro e he
      have h := henc.1.1 e he
      exact ⟨h.1, h.2.1, hVp_eq ▸ h.2.2⟩
    · intro v hv
      have hv' : ((v.1 : ℤ), v.2) ∈ ([(0, 0), (1, 0), (8, 14), (8, 16), (0, 8)] : List (ℤ × ℕ)) := by
        simpa [VpN] using List.mem_map_of_mem (f := fun u : ℕ × ℕ => ((u.1 : ℤ), u.2)) hv
      simpa [eOfNat] using henc.1.2 _ hv'
    · intro e he
      have h := henc.2.1.1 e he
      exact ⟨h.1, h.2.1, hVq_eq ▸ h.2.2⟩
    · intro v hv
      have hv' : ((v.1 : ℤ), v.2) ∈ ([(0, 0), (2, 1), (12, 21), (12, 24), (0, 12)] : List (ℤ × ℕ)) := by
        simpa [VqN] using List.mem_map_of_mem (f := fun u : ℕ × ℕ => ((u.1 : ℤ), u.2)) hv
      simpa [eOfNat] using henc.2.1.2 _ hv'
  · have henc := (Conjectures.PlanarJacobian.BranchCoefficientEncoding k false P Q).mp ⟨hNP, hNQ, hJPQ⟩
    let VpN : List (ℕ × ℕ) := [(0, 0), (1, 0), (8, 14), (8, 16)]
    let VqN : List (ℕ × ℕ) := [(0, 0), (2, 1), (12, 21), (12, 24)]
    have hVp_eq : convexHull ℚ ((fun e : ℤ × ℕ => ((e.1 : ℚ), (e.2 : ℚ))) ''
        {e | e ∈ ([(0, 0), (1, 0), (8, 14), (8, 16)] : List (ℤ × ℕ))}) =
      convexHull ℚ ((fun e : ℕ × ℕ => ((e.1 : ℚ), (e.2 : ℚ))) '' {e | e ∈ VpN}) :=
      int_nat_hull_eq VpN
    have hVq_eq : convexHull ℚ ((fun e : ℤ × ℕ => ((e.1 : ℚ), (e.2 : ℚ))) ''
        {e | e ∈ ([(0, 0), (2, 1), (12, 21), (12, 24)] : List (ℤ × ℕ))}) =
      convexHull ℚ ((fun e : ℕ × ℕ => ((e.1 : ℚ), (e.2 : ℚ))) '' {e | e ∈ VqN}) :=
      int_nat_hull_eq VqN
    refine eval_univ_false (a := 8) (b := 16) (c := 12) (d := 24) (Vp := VpN) (Vq := VqN)
      ?_ ?_ ?_ ?_ hJPQ Conjectures.PlanarJacobian.WindowBranch2Certificate
    · intro e he
      have h := henc.1.1 e he
      exact ⟨h.1, h.2.1, hVp_eq ▸ h.2.2⟩
    · intro v hv
      have hv' : ((v.1 : ℤ), v.2) ∈ ([(0, 0), (1, 0), (8, 14), (8, 16)] : List (ℤ × ℕ)) := by
        simpa [VpN] using List.mem_map_of_mem (f := fun u : ℕ × ℕ => ((u.1 : ℤ), u.2)) hv
      simpa [eOfNat] using henc.1.2 _ hv'
    · intro e he
      have h := henc.2.1.1 e he
      exact ⟨h.1, h.2.1, hVq_eq ▸ h.2.2⟩
    · intro v hv
      have hv' : ((v.1 : ℤ), v.2) ∈ ([(0, 0), (2, 1), (12, 21), (12, 24)] : List (ℤ × ℕ)) := by
        simpa [VqN] using List.mem_map_of_mem (f := fun u : ℕ × ℕ => ((u.1 : ℤ), u.2)) hv
      simpa [eOfNat] using henc.2.1.2 _ hv'

end BlueWindowClass
