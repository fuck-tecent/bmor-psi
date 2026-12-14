import Mathlib

theorem Conjectures.Erdos.Ms19ResultantSpan : (by
  classical
  exact
    ∀ (K : Type) [CommRing K] (d : ℕ), 2 ≤ d →
    ∀ F : Fin 2 × Fin (d+1) → K,
    let p := fun i : Fin 2 => ∑ j : Fin (d+1), Polynomial.C (F (i,j)) * Polynomial.X ^ j.val
    let R := (Polynomial.sylvester (p 0) (p 1) d d).det
    let B := fun i : Fin 2 => ∑ j : Fin (d+1),
      MvPolynomial.C (F (i,j)) * MvPolynomial.X (0 : Fin 2) ^ j.val *
        MvPolynomial.X (1 : Fin 2) ^ (d-j.val)
    ∀ j : Fin (2*d), MvPolynomial.C R * MvPolynomial.X (0 : Fin 2) ^ j.val *
      MvPolynomial.X (1 : Fin 2) ^ (2*d-1-j.val) ∈
        Ideal.span ({B 0, B 1} : Set (MvPolynomial (Fin 2) K))) := by
  classical
  intro K _ d hd F p R B j
  let S := Polynomial.sylvester (p 0) (p 1) d d
  let I := Ideal.span ({B 0, B 1} : Set (MvPolynomial (Fin 2) K))
  let c : K →+* MvPolynomial (Fin 2) K := MvPolynomial.C
  let x : MvPolynomial (Fin 2) K := MvPolynomial.X 0
  let y : MvPolynomial (Fin 2) K := MvPolynomial.X 1
  let v := fun r : Fin (d+d) => x ^ r.val * y ^ (d+d-1-r.val)
  have hc (a : Fin 2) (t : Fin (d+1)) : (p a).coeff t.val = F (a,t) := by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, ← Fin.ext_iff]
    simp
  have block (a : Fin 2) (ha : B a ∈ I) (k : Fin d) :
      (∑ r : Fin (d+d), c (if r.val ∈ Set.Icc k.val (k.val+d)
        then (p a).coeff (r.val-k.val) else 0) * v r) ∈ I := by
    let e : Fin (d+1) → Fin (d+d) := fun t => ⟨k.val+t.val, by omega⟩
    have he : Function.Injective e := by
      intro s t h
      have h' : k.val+s.val = k.val+t.val := congrArg Fin.val h
      exact Fin.ext (Nat.add_left_cancel h')
    have hblock : (x ^ k.val * y ^ (d-1-k.val)) * B a =
        ∑ r : Fin (d+d), c (if r.val ∈ Set.Icc k.val (k.val+d)
          then (p a).coeff (r.val-k.val) else 0) * v r := by
      dsimp only [B]
      rw [Finset.mul_sum]
      refine Fintype.sum_of_injective e he _ _ ?_ ?_
      · intro r hr
        have hn : r.val ∉ Set.Icc k.val (k.val+d) := by
          intro h
          rw [Set.mem_Icc] at h
          apply hr
          refine ⟨⟨r.val-k.val, by omega⟩, Fin.ext ?_⟩
          change k.val + (r.val-k.val) = r.val
          omega
        rw [ite_eq_right hn, map_zero, zero_mul]
      · intro t
        have ht : (e t).val ∈ Set.Icc k.val (k.val+d) := by
          simp only [e, Set.mem_Icc]
          omega
        rw [ite_eq_left ht, show (e t).val - k.val = t.val by simp [e], hc]
        dsimp only [v, e, c, x, y]
        rw [show d+d-1-(k.val+t.val) = (d-1-k.val)+(d-t.val) by omega,
          pow_add, pow_add]
        ring
    rw [← hblock]
    exact I.mul_mem_left _ ha
  have col (q : Fin (d+d)) : (∑ r, c (S r q) * v r) ∈ I := by
    induction q using Fin.addCases with
    | left k =>
      simp only [S, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
      exact block 1 (Ideal.subset_span (by simp)) k
    | right k =>
      simp only [S, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
      exact block 0 (Ideal.subset_span (by simp)) k
  let l : Fin (d+d) := ⟨j.val, by omega⟩
  have hsum : (∑ q, c (S.adjugate q l) * (∑ r, c (S r q) * v r)) ∈ I :=
    I.sum_mem fun q _ => I.mul_mem_left _ (col q)
  have heq : (∑ q, c (S.adjugate q l) * (∑ r, c (S r q) * v r)) =
      ∑ r, c ((S * S.adjugate) r l) * v r := by
    simp only [Finset.mul_sum, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [heq, Matrix.mul_adjugate] at hsum
  have hdiag : (∑ r, c ((S.det • (1 : Matrix (Fin (d+d)) (Fin (d+d)) K)) r l) * v r) =
      c S.det * v l := by
    rw [Finset.sum_eq_single l]
    · simp [Matrix.smul_apply, smul_eq_mul]
    · intro r _ hrl
      simp [Matrix.smul_apply, Matrix.one_apply_ne hrl]
    · simp
  rw [hdiag] at hsum
  rw [mul_assoc, show 2*d-1-j.val = d+d-1-j.val by omega]
  exact hsum
