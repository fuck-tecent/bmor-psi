import Mathlib

namespace HankelGridBound

open MvPolynomial
open scoped NNRat

variable {k : Type*} [Field k]

-- Bounding by a predecessor also covers constant polynomials.
lemma deriv_bound (P : MvPolynomial (Fin 2) k) (i : Fin 2) :
    (pderiv i P).totalDegree ≤ P.totalDegree - 1 := by
  apply Finset.sup_le
  intro a ha
  rw [mem_support_iff, coeff_pderiv] at ha
  have hc : P.coeff (a + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul ha
  have hd := le_totalDegree (mem_support_iff.mpr hc)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at hd
  exact Nat.le_sub_one_of_lt hd

lemma sum_indices (m : ℕ) (σ : Equiv.Perm (Fin (m+1))) :
    (∑ i : Fin (m+1), ((σ i).val + i.val + 1)) = (m+1)^2 := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp σ Fin.val]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have h : (∑ i : Fin (m+1), i.val) * 2 = (m+1)*m := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i)]
    simpa using Finset.sum_range_id_mul_two (m+1)
  rw [← mul_two, h]
  ring

lemma sign_degree (u : ℤˣ) (P : MvPolynomial (Fin 2) k) :
    (u • P).totalDegree = P.totalDegree := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp [totalDegree_neg]

lemma matrix_bound {m : ℕ} (W : Matrix (Fin (m+1)) (Fin (m+1)) (MvPolynomial (Fin 2) k))
    (h : ∀ i j, (W i j).totalDegree ≤ 1 + (i.val + j.val + 1) * (m-2)) :
    W.det.totalDegree ≤ (m+1) + (m+1)^2*(m-2) := by
  classical
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro σ _
  rw [sign_degree]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_sum (fun i _ => h (σ i) i)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_indices]
  simp

-- Count zeros as assignments, then transfer the count to pairs.
lemma grid_bound [DecidableEq k] {P : MvPolynomial (Fin 2) k} (hp : P ≠ 0)
    {B : ℕ} (hd : P.totalDegree ≤ B) (S : Finset k) (hs : B < S.card) :
    (S.card-B)*S.card ≤ ((S ×ˢ S).filter fun z => eval ![z.1,z.2] P ≠ 0).card := by
  classical
  let Z := (Fintype.piFinset fun _ : Fin 2 => S).filter fun f => eval f P = 0
  have hpos : 0 < (S.card : ℚ≥0) := by exact_mod_cast Nat.zero_lt_of_lt hs
  have hz : Z.card ≤ P.totalDegree * S.card := by
    have hsZ := schwartz_zippel_totalDegree hp S
    have ht : (Z.card : ℚ≥0) ≤ (P.totalDegree : ℚ≥0) * S.card := by
      calc
        _ ≤ (P.totalDegree : ℚ≥0) / S.card * (S.card : ℚ≥0)^2 :=
          (div_le_iff₀ (pow_pos hpos 2)).mp hsZ
        _ = _ := by rw [sq, ← mul_assoc, div_mul_cancel₀ _ hpos.ne']
    exact_mod_cast ht
  have hpair : ((S ×ˢ S).filter fun z => eval ![z.1,z.2] P = 0).card ≤ Z.card := by
    apply Finset.card_le_card_of_injOn (fun z => ![z.1,z.2])
    · intro z hz'
      obtain ⟨hzS, he⟩ := Finset.mem_filter.mp hz'
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hzS
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, he⟩
      intro i
      fin_cases i
      · exact h1
      · exact h2
    · intro x _ y _ h
      exact Prod.ext (congrFun h 0) (congrFun h 1)
  have hzero := hpair.trans (hz.trans (Nat.mul_le_mul_right S.card hd))
  have hc := Finset.card_filter_add_card_filter_not (s := S ×ˢ S)
    (fun z => eval ![z.1,z.2] P = 0)
  rw [Finset.card_product] at hc
  rw [Nat.sub_mul, Nat.sub_le_iff_le_add, ← hc, Nat.add_comm _ (B * S.card)]
  exact Nat.add_le_add_right hzero _

end HankelGridBound

open HankelGridBound

theorem Conjectures.PlanarJacobian.HankelGridNonvanishing : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k],
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    ∀ P : A,
    let m := P.totalDegree
    3 ≤ m →
    let D : A → A := J P
    let W : Matrix (Fin (m+1)) (Fin (m+1)) A :=
      fun i j => (D^[i.val+j.val+1]) (X 0)
    let B := (m+1) + (m+1)^2*(m-2)
    W.det.totalDegree ≤ B ∧
    (W.det ≠ 0 → ∀ S : Finset k, B < S.card →
      (S.card-B)*S.card ≤ ((S ×ˢ S).filter fun z =>
        MvPolynomial.eval ![z.1,z.2] W.det ≠ 0).card)) := by
  classical
  intro k _ _ A X J P m hm D W B
  have hit (n : ℕ) : ((D^[n]) (X 0)).totalDegree ≤ 1 + n * (m-2) := by
    induction n with
    | zero => simp [X]
    | succ n ih =>
      let Q := (D^[n]) (X 0)
      have hp (i : Fin 2) : (MvPolynomial.pderiv i P).totalDegree ≤ m-1 :=
        deriv_bound P i
      have hq (i : Fin 2) : (MvPolynomial.pderiv i Q).totalDegree ≤ n * (m-2) :=
        (deriv_bound Q i).trans (by change Q.totalDegree ≤ 1 + n * (m-2) at ih; omega)
      have hmul (i j : Fin 2) :
          (MvPolynomial.pderiv i P * MvPolynomial.pderiv j Q).totalDegree ≤
            1 + (n+1) * (m-2) := by
        refine (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add (hp i) (hq j)).trans ?_)
        rw [Nat.succ_mul]
        omega
      rw [Function.iterate_succ_apply']
      exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (hmul 0 1) (hmul 1 0))
  have hdet : W.det.totalDegree ≤ B :=
    matrix_bound W fun i j => hit (i.val+j.val+1)
  exact ⟨hdet, fun h => grid_bound h hdet⟩
