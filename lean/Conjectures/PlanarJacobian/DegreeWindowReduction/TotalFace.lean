import Conjectures.PlanarJacobian.DegreeWindowReduction.TotalFaceRow
import Conjectures.PlanarJacobian.DegreeWindowReduction.LargeRoot
import Conjectures.PlanarJacobian.DegreeWindowReduction.TotalFaceShift

noncomputable section
namespace DegreeWindow
open LaurentAudit Polynomial
variable {k : Type*} [Field k] {P Q : Plane k}

/-- Interchanging the axes reverses the coefficients of the homogeneous row,
including the zeros at its endpoints. -/
theorem totalRow_flip_coeff (P : Plane k) {i j : ℕ} (h : i+j = P.totalDegree) :
    (topRow 1 1 (MvPolynomial.bind₁ flipXY P).totalDegree
      (embed (MvPolynomial.bind₁ flipXY P))).coeff i =
    (topRow 1 1 P.totalDegree (embed P)).coeff j := by
  let e : Exp := Finsupp.single 0 i + Finsupp.single 1 j
  have hx : e 0 = i := by simp [e]
  have hy : e 1 = j := by simp [e]
  have a := totalRow_coeff (P := P) (e := e) (by rw [hx,hy,h])
  rw [hy] at a
  obtain ⟨hu,hv⟩ := switchVar_coords e
  have b := totalRow_coeff (P := MvPolynomial.bind₁ flipXY P)
    (e := e.mapDomain switchVar) (by rw [hu,hv,hx,hy,flipXY_degree]; omega)
  rw [hv,hx] at b
  exact b.trans ((by rw [flipXY_bind, MvPolynomial.coeff_rename_mapDomain
    switchVar switchVar.injective] : (MvPolynomial.bind₁ flipXY P).coeff
    (e.mapDomain switchVar) = P.coeff e).trans a.symm)

theorem totalRow_flip_drop (hp : 0 < P.totalDegree)
    (hz : (topRow 1 1 P.totalDegree (embed P)).coeff 0 = 0) :
    let R := MvPolynomial.bind₁ flipXY P
    (topRow 1 1 R.totalDegree (embed R)).natDegree < R.totalDegree := by
  let R := MvPolynomial.bind₁ flipXY P
  let f := topRow 1 1 R.totalDegree (embed R)
  have hn : f ≠ 0 := totalRow_ne (P := R) (by unfold R; rwa [flipXY_degree])
  have hc : f.coeff R.totalDegree = 0 := by
    have hw : R.totalDegree = P.totalDegree := flipXY_degree P
    exact (totalRow_flip_coeff P (i := R.totalDegree) (j := 0) (by omega)).trans hz
  apply lt_of_le_of_ne (totalRow_degree_le R)
  intro eq
  change f.natDegree = R.totalDegree at eq
  rw [← eq] at hc
  exact (leadingCoeff_ne_zero.mpr hn) hc

variable [IsAlgClosed k]

theorem finite_root_of_degree {f : k[X]} (h : 0 < f.natDegree) : ∃ x : k, f.IsRoot x := by
  have nf := ne_zero_of_natDegree_gt h
  obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp
    (show 0 < f.roots.card by rwa [← (IsAlgClosed.splits f).natDegree_eq_card_roots])
  exact ⟨x,(mem_roots nf).mp hx⟩

private theorem only_root_power {f : k[X]} (hf : f ≠ 0)
    (unique : ∀ x y : k, f.IsRoot x → f.IsRoot y → x = y) :
    ∃ x : k, f = C f.leadingCoeff * (X-C x)^f.natDegree := by
  classical
  by_cases h : f.natDegree = 0
  · refine ⟨0,?_⟩
    rw [leadingCoeff, h, pow_zero, mul_one]
    exact eq_C_of_natDegree_eq_zero h
  obtain ⟨x,hx⟩ := finite_root_of_degree (Nat.pos_of_ne_zero h)
  have rep : f.roots = Multiset.replicate f.natDegree x := by
    rw [(IsAlgClosed.splits f).natDegree_eq_card_roots]
    apply Multiset.eq_replicate_card.mpr
    intro y hy
    exact unique y x ((mem_roots hf).mp hy) hx
  refine ⟨x,?_⟩
  conv_lhs => rw [(IsAlgClosed.splits f).eq_prod_roots, rep, Multiset.map_replicate,
    Multiset.prod_replicate]

variable [CharZero k]

/-- Two distinct finite roots force the full degree on the affine chart.
Indeed both must be roots of the companion, which has degree at least two. -/
theorem MinimalPair.finite_root_unique (s : MinimalPair P Q)
    (hd : (topRow 1 1 P.totalDegree (embed P)).natDegree < P.totalDegree)
    (x y : k) (hx : (topRow 1 1 P.totalDegree (embed P)).IsRoot x)
    (hy : (topRow 1 1 P.totalDegree (embed P)).IsRoot y) : x = y := by
  classical
  by_contra hxy
  obtain ⟨c,hc,hj⟩ := s.embed_jacobian
  have nf := totalRow_ne s.total_positive
  obtain ⟨w,eqn,_⟩ := exists_companion (ρ := 1) (σ := 1) (D := 2)
    (by decide) (by decide) s.total_positive (totalRow_cap P) nf c hc hj
  have bal := companion_balance nf (by decide) (by norm_num) hx hy hxy eqn
  have nw : w ≠ 0 := by
    rintro rfl
    norm_num at eqn
    exact nf eqn.symm
  have sub : ({x, y} : Finset k).val ⊆ w.roots := by
    intro u hu
    apply (mem_roots nw).mpr
    refine companion_root nf (by decide) ?_ eqn
    simp only [Finset.mem_val, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  have large : 2 ≤ w.natDegree := by
    simpa [hxy] using card_le_degree_of_subset_roots sub
  have hh := Nat.mul_le_mul_left P.totalDegree large
  rw [bal] at hh
  omega

theorem MinimalPair.reduced_total_power (s : MinimalPair P Q)
    (hd : (topRow 1 1 P.totalDegree (embed P)).natDegree < P.totalDegree) :
    let f := topRow 1 1 P.totalDegree (embed P)
    ∃ x : k, f = C f.leadingCoeff * (X-C x)^f.natDegree :=
  only_root_power (totalRow_ne s.total_positive) (s.finite_root_unique hd)

end DegreeWindow
end

noncomputable section
namespace DegreeWindow
open Polynomial
open MvPolynomial (bind₁ bind₁_bind₁)

variable {k : Type*} [Field k] {P Q : Plane k} {a b : ℕ}

theorem totalRow_monomial_of_support (hp : 0 < P.totalDegree)
    (hs : ∀ e ∈ P.support, e 0+e 1=P.totalDegree → e 0=a ∧ e 1=b) :
    ∃ u : k, u ≠ 0 ∧ topRow 1 1 P.totalDegree (embed P) = C u * X^b := by
  obtain ⟨e,he,h⟩ := totalRow_vertex hp
  have hz := (hs e he h).2
  have hc := totalRow_coeff (P := P) (e := e) h
  rw [hz] at hc
  refine ⟨P.coeff e, MvPolynomial.mem_support_iff.mp he, ?_⟩
  ext j
  rw [C_mul_X_pow_eq_monomial, coeff_monomial_apply]
  by_cases eq : b = j
  · rwa [ite_eq_left eq, ← eq]
  rw [ite_eq_right eq]
  by_contra hn
  obtain ⟨v,hv,ev,ht⟩ := totalRow_mem (P := P) (mem_support_iff.mpr hn)
  exact eq (((hs v hv ht).2).symm.trans ev)

theorem totalRow_support_of_monomial {u : k} (hab : a+b=P.totalDegree)
    (eq : topRow 1 1 P.totalDegree (embed P) = C u * X^b) :
    ∀ e ∈ P.support, e 0 + e 1 = P.totalDegree → e 0 = a ∧ e 1 = b := by
  intro e he h
  have hn := MvPolynomial.mem_support_iff.mp he
  rw [← totalRow_coeff (P := P) (e := e) h, eq, C_mul_X_pow_eq_monomial,
    coeff_monomial_apply] at hn
  have e₁ : b = e 1 := by
    by_contra ne
    exact hn (ite_eq_right ne)
  omega

theorem totalRow_support_flip
    (hs : ∀ e ∈ P.support, e 0+e 1=P.totalDegree → e 0=a ∧ e 1=b) :
    ∀ e ∈ (bind₁ flipXY P).support, e 0 + e 1 = (bind₁ flipXY P).totalDegree →
      e 0 = b ∧ e 1 = a := by
  rw [flipXY_support, flipXY_degree]
  intro e he h
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨l,r⟩ := switchVar_coords z
  obtain ⟨x,y⟩ := hs z hz (by omega)
  exact ⟨l.trans y, r.trans x⟩

variable [IsAlgClosed k]

/-- Place one projective zero at infinity. If the dehomogenization
already has degree strictly less than the total degree, keep the axes. -/
private theorem one_at_infinity (hp : 0 < P.totalDegree) :
    ∃ H J : Fin 2 → Plane k, Mutual H J ∧
      (∀ R, (bind₁ H R).totalDegree = R.totalDegree) ∧
      (topRow 1 1 (bind₁ H P).totalDegree (embed (bind₁ H P))).natDegree <
        (bind₁ H P).totalDegree := by
  let f := topRow 1 1 P.totalDegree (embed P)
  by_cases low : f.natDegree < P.totalDegree
  · refine ⟨MvPolynomial.X, MvPolynomial.X, Mutual.identity, ?_, ?_⟩
    · intro R; rw [MvPolynomial.bind₁_X_left, AlgHom.id_apply]
    · rw [MvPolynomial.bind₁_X_left, AlgHom.id_apply]; exact low
  obtain ⟨x,hx⟩ := finite_root_of_degree (f := f) (by omega)
  have hz :
      (topRow 1 1 (bind₁ (linearShift x) P).totalDegree
        (embed (bind₁ (linearShift x) P))).coeff 0 = 0 := by
    rw [linearShift_degree, linearShift_row, coeff_zero_eq_eval_zero, eval_comp]
    simpa only [eval_add, eval_X, eval_C, zero_add] using (show f.eval x = 0 from hx)
  refine ⟨_,_,flipXY_mutual.comp (linearShift_mutual x), ?_, ?_⟩
  · intro R
    rw [← bind₁_bind₁, flipXY_degree, linearShift_degree]
  · rw [← bind₁_bind₁]
    exact totalRow_flip_drop (P := bind₁ (linearShift x) P)
      (by rwa [linearShift_degree]) hz

variable [CharZero k]

private theorem reduced_singleton (s : MinimalPair P Q)
    (hd : (topRow 1 1 P.totalDegree (embed P)).natDegree < P.totalDegree) :
    ∃ (x : k) (a b : ℕ), a+b=P.totalDegree ∧
      ∀ e ∈ (bind₁ (linearShift x) P).support, e 0+e 1=P.totalDegree →
        e 0=a ∧ e 1=b := by
  let f := topRow 1 1 P.totalDegree (embed P)
  obtain ⟨x,hx⟩ := s.reduced_total_power hd
  have eq : topRow 1 1 P.totalDegree (embed (bind₁ (linearShift x) P)) =
      C f.leadingCoeff * X^f.natDegree := by
    rw [linearShift_row]
    change f.comp (X+C x) = _
    conv_lhs => rw [show f = C f.leadingCoeff*(X-C x)^f.natDegree from hx]
    rw [mul_comp, C_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right]
  let a := P.totalDegree - f.natDegree
  have hab : a+f.natDegree=P.totalDegree := Nat.sub_add_cancel (totalRow_degree_le P)
  refine ⟨x,a,f.natDegree,hab,?_⟩
  have h := totalRow_support_of_monomial (P := bind₁ (linearShift x) P)
    (a := a) (b := f.natDegree) (u := f.leadingCoeff)
    (by rw [linearShift_degree]; exact hab) (by rwa [linearShift_degree])
  rwa [linearShift_degree] at h

private theorem oriented_singleton (s : MinimalPair P Q) :
    ∃ (H J : Fin 2 → Plane k) (a b : ℕ), Mutual H J ∧
      (∀ R, (bind₁ H R).totalDegree = R.totalDegree) ∧ a ≤ b ∧ a+b=P.totalDegree ∧
      ∀ e ∈ (bind₁ H P).support, e 0+e 1=P.totalDegree → e 0=a ∧ e 1=b := by
  obtain ⟨U,V,m,d,hd⟩ := one_at_infinity s.total_positive
  obtain ⟨x,a,b,hab,hs⟩ := reduced_singleton (s.linear_preserve m (d P) (d Q)) hd
  let H := fun i => bind₁ (linearShift x) (U i)
  have deg (R : Plane k) : (bind₁ H R).totalDegree = R.totalDegree := by
    rw [show bind₁ H R = bind₁ (linearShift x) (bind₁ U R) from
      (bind₁_bind₁ U (linearShift x) R).symm, linearShift_degree, d]
  rw [d] at hab hs
  rw [bind₁_bind₁] at hs
  by_cases le : a ≤ b
  · exact ⟨H,_,a,b,(linearShift_mutual x).comp m, deg, le, hab, hs⟩
  refine ⟨_,_,b,a, flipXY_mutual.comp ((linearShift_mutual x).comp m),?_,by omega,by omega,?_⟩
  · intro R
    rw [← bind₁_bind₁, flipXY_degree]
    exact deg R
  · have swapped := totalRow_support_flip (P := bind₁ H P) (a := a) (b := b)
      (by rw [deg]; exact hs)
    rw [flipXY_degree, deg, bind₁_bind₁] at swapped
    exact swapped

/-- A minimal pair has a degree-preserving representative whose first
homogeneous row consists of one monomial, with the larger exponent on y. -/
theorem MinimalPair.total_corner (s : MinimalPair P Q) :
    ∃ (H J : Fin 2 → Plane k) (a b : ℕ), Mutual H J ∧
      (bind₁ H P).totalDegree = P.totalDegree ∧
      (bind₁ H Q).totalDegree = Q.totalDegree ∧
      MinimalPair (bind₁ H P) (bind₁ H Q) ∧ a ≤ b ∧ a+b=P.totalDegree ∧
      (∀ e ∈ (bind₁ H P).support, e 0+e 1=P.totalDegree → e 0=a ∧ e 1=b) ∧
      (∃ e ∈ (bind₁ H P).support, e 0=a ∧ e 1=b) := by
  obtain ⟨H,J,a,b,m,d,le,h,hs⟩ := oriented_singleton s
  have t := s.linear_preserve m (d P) (d Q)
  obtain ⟨e,he,ht⟩ := totalRow_vertex t.total_positive
  rw [d] at ht
  exact ⟨H,J,a,b,m,d P,d Q,t,le,h,hs,e,he,hs e he ht⟩

end DegreeWindow
end
