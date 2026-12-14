import Conjectures.PlanarJacobian.DegreeWindowReduction.Normalize9
import Conjectures.PlanarJacobian.LaurentWindowSubstitution

noncomputable section
namespace DegreeWindow
open LaurentAudit Polynomial AddMonoidAlgebra
variable {k : Type*} [Field k]

private def grid9 : (ℤ × ℕ) →+ (ℤ × ℕ) where
  toFun p := (3*(p.2 : ℤ)-p.1,p.2)
  map_zero' := by simp
  map_add' := by intro p q; simp; ring

private def turn9 : L k →+* L k := mapDomainRingHom k grid9

private theorem turnSingle9 (x : ℤ) (i : ℕ) (a : k) :
    turn9 (single (x,i) a) = single (3*(i:ℤ)-x,i) a := mapDomain_single

private theorem turnJacAtom9 (x y : ℤ) (i j : ℕ) (a b : k) :
    jac (turn9 (single (x,i) a)) (turn9 (single (y,j) b)) =
      single (1,0) (-1 : k) * turn9 (jac (single (x,i) a) (single (y,j) b)) := by
  rw [turnSingle9, turnSingle9, jac_two_terms, jac_two_terms, turnSingle9,
    single_mul_single]
  simp only [Prod.mk_add_mk, Nat.zero_add]
  by_cases h : i+j=0
  · obtain ⟨rfl,rfl⟩ : i=0 ∧ j=0 := by omega
    simp
  · congr 1
    · congr 1
      rw [Nat.cast_sub (show 1 ≤ i+j by omega)]
      push_cast
      ring
    · push_cast
      ring

private theorem turnJac9 (F G : L k) :
    jac (turn9 F) (turn9 G) = single (1,0) (-1 : k) * turn9 (jac F G) := by
  have left (A B D : L k) : jac (A+B) D = jac A D + jac B D := by
    simp only [jac, dx_add, dy_add, add_mul]
    abel
  have right (A B D : L k) : jac A (B+D) = jac A B + jac A D := by
    simp only [jac, dx_add, dy_add, mul_add]
    abel
  have dx0 : dx (0 : L k) = 0 := by simp [dx]
  have dy0 : dy (0 : L k) = 0 := by simp [dy]
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [jac, dx0, dy0]
  | add A B ihA ihB => rw [map_add, left, left, map_add, mul_add, ihA, ihB]
  | single e a =>
    induction G using AddMonoidAlgebra.induction_linear with
    | zero => simp [jac, dx0, dy0]
    | add A B ihA ihB => rw [map_add, right, right, map_add, mul_add, ihA, ihB]
    | single f b => exact turnJacAtom9 e.1 f.1 e.2 f.2 a b

private def insert9 : Polynomial (Polynomial k) →+* L k :=
  eval₂RingHom (eval₂RingHom singleZeroRingHom (single (0,1) 1)) (single (1,0) 1)

private theorem insertMono9 (i j : ℕ) (a : k) :
    insert9 (monomial i (monomial j a)) = single ((i:ℤ),j) a := by
  rw [insert9, coe_eval₂RingHom, eval₂_monomial, coe_eval₂RingHom, eval₂_monomial,
    single_pow, single_pow, show (singleZeroRingHom : k →+* L k) a = single 0 a from rfl,
    single_mul_single, single_mul_single]
  have e₁ : i • ((1,0) : ℤ × ℕ) = ((i:ℤ),0) := by
    change (i • (1 : ℤ), i • (0 : ℕ)) = _
    simp [nsmul_eq_mul]
  have e₂ : j • ((0,1) : ℤ × ℕ) = (0,j) := by
    change (j • (0 : ℤ), j • (1 : ℕ)) = _
    simp [nsmul_eq_mul]
  simp [e₁,e₂]

private theorem planeInd9 (R : Polynomial (Polynomial k) → Prop)
    (add : ∀ P Q, R P → R Q → R (P+Q))
    (mono : ∀ i j a, R (monomial i (monomial j a))) (P) : R P := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => exact add P Q hp hq
  | monomial i c =>
    induction c using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add _ _ hp hq
    | monomial j a => exact mono i j a

private theorem insertCoeff9 (P : Polynomial (Polynomial k)) (m n : ℕ) :
    (insert9 P).coeff ((m:ℤ),n) = (P.coeff m).coeff n := by
  induction P using planeInd9 with
  | add P Q hp hq => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      hp, hq]
  | mono i j a =>
    rw [insertMono9, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      coeff_monomial_apply]
    by_cases e : i = m
    · simp [e,Finsupp.single_apply]
    · simp [e]

private theorem insertJac9 (P Q : Polynomial (Polynomial k)) :
    insert9 (jac9 P Q) = jac (insert9 P) (insert9 Q) := by
  have d (p : Polynomial (Polynomial k)) :
      insert9 p.derivative = dx (insert9 p) ∧ insert9 (dy9 p) = dy (insert9 p) := by
    induction p using planeInd9 with
    | add p q hp hq =>
      have dadd : dy9 (p+q) = dy9 p + dy9 q := by
        ext n
        rw [dyCoeff9, Polynomial.coeff_add, Polynomial.coeff_add, dyCoeff9, dyCoeff9, map_add]
      simp only [dadd, map_add, dx_add, dy_add, hp, hq, and_self]
    | mono i j a =>
      have e : dy9 (monomial i (monomial j a)) = monomial i (derivative (monomial j a)) := by
        rw [dy9, sum_monomial_index]
        simp
      rw [e, derivative_monomial, derivative_monomial, ← C_eq_natCast, monomial_mul_C,
        insertMono9, insertMono9, insertMono9, dx_single, dy_single]
      by_cases h : i = 0
      · simp [h,mul_comm]
      · simp [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h), mul_comm]
  rw [jac9, map_sub, map_mul, map_mul, (d P).1, (d Q).1, (d P).2, (d Q).2, jac]

private theorem realize9 (F : L k)
    (pos : ∀ e ∈ F.coeff.support, e.1 ≤ 3*(e.2:ℤ)) :
    ∃ P : Polynomial (Polynomial k), insert9 P = turn9 F := by
  refine ⟨F.coeff.sum (fun e c => monomial (3*(e.2:ℤ)-e.1).toNat (monomial e.2 c)), ?_⟩
  conv_rhs => rw [← sum_coeff_single F]
  rw [Finsupp.sum, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl ?_
  rintro ⟨x,i⟩ hi
  rw [insertMono9, turnSingle9, Int.toNat_of_nonneg (sub_nonneg.mpr (pos _ hi))]

private theorem pullCoeff9 {F : L k} {P : Polynomial (Polynomial k)} (ep : insert9 P = turn9 F)
    (i j : ℕ) : (P.coeff i).coeff j = F.coeff (3*(j:ℤ)-i,j) := by
  have inj : Function.Injective grid9 := by
    rintro ⟨x,m⟩ ⟨y,n⟩ h
    change (3*(m:ℤ)-x,m) = (3*(n:ℤ)-y,n) at h
    obtain ⟨ee,rfl⟩ := Prod.mk.inj h
    exact Prod.ext (by dsimp; omega) rfl
  rw [← insertCoeff9, ep]
  have h : (turn9 F).coeff (grid9 (3*(j:ℤ)-i,j)) = F.coeff (3*(j:ℤ)-i,j) :=
    Finsupp.mapDomain_apply_of_injective inj F.coeff _
  have ee : grid9 (3*(j:ℤ)-i,j) = (↑i,j) := by
    change (3*(j:ℤ)-(3*(j:ℤ)-i),j) = _
    rw [sub_sub_cancel]
  rwa [ee] at h

private theorem pullBounds9 {F : L k} {P : Polynomial (Polynomial k)} (ep : insert9 P = turn9 F)
    {m n : ℕ} (bd : ∀ e ∈ F.coeff.support, 3*(e.2:ℤ)-e.1 ≤ m ∧ e.2 ≤ n) :
    P.natDegree ≤ m ∧ ∀ i, (P.coeff i).natDegree ≤ n := by
  constructor
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    ext j
    rw [pullCoeff9 ep, Polynomial.coeff_zero]
    by_contra hn
    have := (bd _ (Finsupp.mem_support_iff.mpr hn)).1
    dsimp at this
    omega
  · intro i
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [pullCoeff9 ep]
    exact Finsupp.notMem_support_iff.mp (fun h => hj.not_ge (bd _ h).2)

/-- The Laurent chart before inversion. Only the two top vertices and
the next vertex of the first polygon are needed. -/
theorem excludeLaurent9 [CharZero k] [IsAlgClosed k] {F G : L k} {c : k} (hc : c ≠ 0)
    (hj : jac F G = single (0,0) c)
    (hp : ∀ e ∈ F.coeff.support, e.1 ≤ 3*(e.2:ℤ) ∧ 3*(e.2:ℤ)-e.1 ≤ 6 ∧ e.2 ≤ 18 ∧
      8*(e.2:ℤ) ≤ 3*e.1+2)
    (hq : ∀ e ∈ G.coeff.support, e.1 ≤ 3*(e.2:ℤ) ∧ 3*(e.2:ℤ)-e.1 ≤ 9 ∧ e.2 ≤ 27)
    (ptop : F.coeff (48,18) ≠ 0) (qtop : G.coeff (72,27) ≠ 0)
    (pbot : F.coeff (42,16) ≠ 0) : False := by
  obtain ⟨P,ep⟩ := realize9 F (fun e h => (hp e h).1)
  obtain ⟨Q,eq⟩ := realize9 G (fun e h => (hq e h).1)
  obtain ⟨dxp,dyp⟩ := pullBounds9 ep (m := 6) (n := 18)
    (fun e h => ⟨(hp e h).2.1,(hp e h).2.2.1⟩)
  obtain ⟨dxq,dyq⟩ := pullBounds9 eq (m := 9) (n := 27) (fun e h => (hq e h).2)
  have low (i n : ℕ) (he : n+2 = 3*i) : X^n ∣ P.coeff i := by
    rw [X_pow_dvd_iff]
    intro j hj'
    rw [pullCoeff9 ep]
    by_contra hn
    have := (hp _ (Finsupp.mem_support_iff.mpr hn)).2.2.2
    dsimp at this
    omega
  refine excludePolygon9 P Q (neg_ne_zero.mpr hc) dxp dxq dyp dyq ?_ ?_ ?_
    (low 6 16 rfl) (low 5 13 rfl) (low 4 10 rfl) (low 3 7 rfl) ?_
  · rw [pullCoeff9 ep]; exact ptop
  · rw [pullCoeff9 eq]; exact qtop
  · rw [pullCoeff9 ep]; exact pbot
  · have h : insert9 (jac9 P Q) = insert9 (C (C (-c))*X) := by
      rw [insertJac9, ep, eq, turnJac9, hj, turnSingle9, single_mul_single,
        C_mul_X_eq_monomial, ← monomial_zero_left, insertMono9]
      simp
    ext i j
    rw [← insertCoeff9, ← insertCoeff9, h]

end DegreeWindow
