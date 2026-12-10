import Mathlib

open Finset MvPolynomial

noncomputable section

private def ehIdx (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

private theorem ehIdx_degree (a b : ℕ) : (ehIdx a b).degree = a + b := by
  simp [ehIdx, map_add]

private theorem ehCoeff_sum_pow {R : Type} [CommSemiring R] (a b : ℕ) :
    (((X 0 : MvPolynomial (Fin 2) R) + X 1) ^ (a+b)).coeff (ehIdx a b) =
      ((a+b).choose a : R) := by
  simp [coeff_add_pow, ehIdx]

private theorem ehCoeff_high {R : Type} [CommRing R] (k : ℕ) :
    (((X 0 : MvPolynomial (Fin 2) R) - X 1) * (X 0 + X 1) ^ (2*k)).coeff
        (ehIdx (k+1) k) = ((2*k).choose k : R) - ((2*k).choose (k+1) : R) := by
  cases k with
  | zero =>
    have hne : Finsupp.single (0 : Fin 2) (1 : ℕ) ≠ Finsupp.single (1 : Fin 2) 1 := by
      intro he
      have hd := congrArg (fun f : Fin 2 →₀ ℕ => f 0) he
      simp at hd
    simp [ehIdx, coeff_X, Ne.symm hne]
  | succ k =>
    rw [sub_mul, coeff_sub]
    have ha : ehIdx (k+1+1) (k+1) = Finsupp.single 0 1 + ehIdx (k+1) (k+1) := by
      dsimp only [ehIdx]
      rw [← add_assoc, ← Finsupp.single_add]
      congr 2
      omega
    have hb : ehIdx (k+1+1) (k+1) = Finsupp.single 1 1 + ehIdx (k+1+1) k := by
      dsimp only [ehIdx]
      rw [add_left_comm, ← Finsupp.single_add]
      congr 2
      omega
    rw [show 2*(k+1)=(k+1)+(k+1) by omega]
    conv_lhs =>
      congr
      · rw [ha, coeff_X_mul, ehCoeff_sum_pow]
      · rw [hb, coeff_X_mul, show (k+1)+(k+1)=(k+1+1)+k by omega, ehCoeff_sum_pow]
    rw [show (k+1+1)+k=(k+1)+(k+1) by omega]

private theorem ehChoose_nonzero (p k : ℕ) (hp : p.Prime) (hk : 2*k < p) :
    ((2*k).choose k : ZMod p) - ((2*k).choose (k+1) : ZMod p) ≠ 0 := by
  have hn : ((2*k).choose k : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    intro hd
    have hfac := Nat.choose_mul_factorial_mul_factorial (n := 2*k) (k := k) (by omega)
    have hpF : p ∣ (2*k).factorial := hfac ▸ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)
    exact (not_le_of_gt hk) (hp.dvd_factorial.mp hpF)
  intro h
  have he := sub_eq_zero.mp h
  have hm := Nat.choose_succ_right_eq (2*k) k
  rw [show 2*k-k=k by omega] at hm
  have hcast := congrArg (fun n : ℕ => (n : ZMod p)) hm
  push_cast at hcast
  rw [← he, mul_add, mul_one] at hcast
  exact hn (add_left_cancel (hcast.trans (add_zero _).symm))

private def ehLin {R : Type} [CommRing R] : MvPolynomial (Fin 2) R := X 0 + X 1

private def ehDiff {R : Type} [CommRing R] : MvPolynomial (Fin 2) R := X 0 - X 1

private def ehProd {R : Type} [CommRing R] (s : Finset R) : MvPolynomial (Fin 2) R :=
  ∏ c ∈ s, (ehLin - C c)

private theorem ehLin_degree {R : Type} [CommRing R] [Nontrivial R] :
    (ehLin (R := R)).totalDegree ≤ 1 := by
  unfold ehLin
  exact (totalDegree_add _ _).trans (by simp [totalDegree_X])

private theorem ehDiff_degree {R : Type} [CommRing R] [Nontrivial R] :
    (ehDiff (R := R)).totalDegree ≤ 1 := by
  unfold ehDiff
  exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])

private theorem ehProd_degree {R : Type} [CommRing R] [Nontrivial R] (s : Finset R) :
    (ehProd s).totalDegree ≤ s.card := by
  unfold ehProd
  refine (totalDegree_finsetProd s (fun c : R => ehLin - C c)).trans ?_
  simpa using sum_le_sum (s := s) (fun c _ =>
    (totalDegree_sub_C_le (ehLin (R := R)) c).trans ehLin_degree)

private theorem ehProd_error {R : Type} [CommRing R] [Nontrivial R] (s : Finset R) :
    s.Nonempty → (ehProd s - ehLin ^ s.card).totalDegree < s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    intro _
    have he : ehProd (insert a s) - ehLin ^ (insert a s).card =
        ehLin * (ehProd s - ehLin ^ s.card) - C a * ehProd s := by
      rw [ehProd, prod_insert ha, card_insert_of_notMem ha, pow_succ]
      change (ehLin - C a) * ehProd s - ehLin ^ s.card * ehLin = _
      ring
    rw [he, card_insert_of_notMem ha]
    apply (totalDegree_sub _ _).trans_lt (max_lt_iff.mpr ⟨?_, ?_⟩)
    · by_cases hs : s.Nonempty
      · have h := ih hs
        have hle := totalDegree_mul (ehLin (R := R)) (ehProd s - ehLin ^ s.card)
        have hlin : (ehLin (R := R)).totalDegree ≤ 1 := ehLin_degree
        omega
      · have hzero : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        simp [hzero, ehProd]
    · have h := (totalDegree_mul (C a) (ehProd s)).trans (by
        simpa only [totalDegree_C, zero_add] using ehProd_degree s :
        (C a : MvPolynomial (Fin 2) R).totalDegree + (ehProd s).totalDegree ≤ s.card)
      omega

private def ehSumset {R : Type} [DecidableEq R] [Add R] (A : Finset R) : Finset R :=
  (((A ×ˢ A).filter (fun x : R × R => x.1 ≠ x.2)).image (fun x : R × R => x.1 + x.2))

private theorem ehSumset_mono {R : Type} [DecidableEq R] [Add R] {A B : Finset R} (h : A ⊆ B) :
    ehSumset A ⊆ ehSumset B := by
  exact image_subset_image (filter_subset_filter _ (product_subset_product h h))

/-- Polynomial method of Alon, Nathanson, and Ruzsa, with the unequal-exponent monomial. -/
private theorem ehSmall (p k : ℕ) [NeZero p] (hp : p.Prime) (hk : 2*k < p)
    (A : Finset (ZMod p)) (hA : A.card = k+2) : 2*k+1 ≤ (ehSumset A).card := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  by_contra! hs
  obtain ⟨S, hsub, _, hS⟩ := exists_subsuperset_card_eq (subset_univ (ehSumset A))
    (show (ehSumset A).card ≤ 2*k by omega) (show 2*k ≤ (univ : Finset (ZMod p)).card by
      simpa only [card_univ, ZMod.card] using hk.le)
  let P : MvPolynomial (Fin 2) (ZMod p) := ehDiff * ehProd S
  let i := ehIdx (k+1) k
  have hi : i.degree = 2*k+1 := (ehIdx_degree _ _).trans (by omega)
  have hdeg : P.totalDegree ≤ i.degree := by
    have hu := totalDegree_mul (ehDiff (R := ZMod p)) (ehProd S)
    have hv := ehProd_degree S
    have hw : (ehDiff (R := ZMod p)).totalDegree ≤ 1 := ehDiff_degree
    dsimp only [P]
    omega
  have hCoeff : P.coeff i ≠ 0 := by
    have hHigh : (ehDiff * (ehLin (R := ZMod p)) ^ (2*k)).coeff i ≠ 0 :=
      (ehCoeff_high (R := ZMod p) k) ▸ ehChoose_nonzero p k hp hk
    suffices P.coeff i = (ehDiff * (ehLin (R := ZMod p)) ^ (2*k)).coeff i by rwa [this]
    by_cases hSe : S.Nonempty
    · have he := ehProd_error S hSe
      apply sub_eq_zero.mp
      rw [← coeff_sub]
      change (ehDiff * ehProd S - ehDiff * ehLin ^ (2*k)).coeff i = 0
      rw [← mul_sub, ← hS]
      apply coeff_eq_zero_of_totalDegree_lt
      have hd := totalDegree_mul (ehDiff (R := ZMod p)) (ehProd S - ehLin ^ S.card)
      have hdiff : (ehDiff (R := ZMod p)).totalDegree ≤ 1 := ehDiff_degree
      rw [← Finsupp.degree_apply, hi]
      omega
    · have hEmpty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSe
      simp [P, ← hS, hEmpty, ehProd]
  have hExact : P.totalDegree = i.degree := hdeg.antisymm (by
    change i.sum (fun _ e => e) ≤ P.totalDegree
    exact le_totalDegree (mem_support_iff.mpr hCoeff))
  obtain ⟨x, hx, hEval⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero P i hCoeff hExact
    (fun _ => A) (by
      intro j
      fin_cases j <;> simp [i, ehIdx, hA])
  apply hEval
  by_cases hxy : x 0 = x 1
  · simp [P, ehDiff, hxy]
  · have hm : x 0 + x 1 ∈ ehSumset A := mem_image.mpr
      ⟨(x 0,x 1), mem_filter.mpr ⟨mem_product.mpr ⟨hx 0,hx 1⟩, hxy⟩, rfl⟩
    have hs0 : eval x (ehProd S) = 0 := by
      rw [ehProd, map_prod]
      exact prod_eq_zero (hsub hm) (by simp [ehLin])
    change eval x (ehDiff * ehProd S) = 0
    rw [map_mul, hs0, mul_zero]

private theorem ehAll (p : ℕ) [NeZero p] (hp : p.Prime) (A : Finset (ZMod p)) :
    min p (2*A.card-3) ≤ (ehSumset A).card := by
  classical
  by_cases hm : A.card < 2
  · have h : 2*A.card-3 = 0 := by omega
    simp [h]
  by_cases hsmall : 2*A.card-3 ≤ p
  · let k := A.card - 2
    have hA : A.card = k+2 := by dsimp [k]; omega
    have hd : 2*k < p := by omega
    rw [min_eq_right hsmall, hA, show 2*(k+2)-3=2*k+1 by omega]
    exact ehSmall p k hp hd A hA
  · have hp₂ : p ≠ 2 := fun e => by
      have hA := card_le_univ A
      rw [ZMod.card] at hA
      omega
    have ho := (hp.eq_two_or_odd).resolve_left hp₂
    let k := p / 2
    have hk : 2*k+1 = p := by dsimp [k]; omega
    obtain ⟨B, hBA, hB⟩ := exists_subset_card_eq (s := A) (n := k+2) (by omega)
    rw [min_eq_left (by omega)]
    calc
      p = 2*k+1 := hk.symm
      _ ≤ (ehSumset B).card := ehSmall p k hp (by omega) B hB
      _ ≤ (ehSumset A).card := card_le_card (ehSumset_mono hBA)

theorem Conjectures.Goldbach.R32QpEhBound : (by
    classical
    exact ∀ (p : ℕ) [NeZero p], p.Prime → ∀ A : Finset (ZMod p),
      min p (2 * A.card - 3) ≤
        (((A ×ˢ A).filter (fun x : ZMod p × ZMod p => x.1 ≠ x.2)).image
          (fun x : ZMod p × ZMod p => x.1 + x.2)).card) := by
  classical
  intro p _ hp A
  exact ehAll p hp A
