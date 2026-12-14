import Mathlib

namespace Od13

open Finset Matrix

/- A single monic relation works for all coordinates of the orbit. -/
private theorem orbit_rec {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (x : ℕ → ι → ℤ)
    (hx : ∀ n, x (n+1) = A *ᵥ x n) :
    ∃ c : List ℤ, c.length = Fintype.card ι ∧
      ∀ n j, x (n+c.length) j =
        ∑ i ∈ Finset.range c.length, c.getD i 0 * x (n+i) j := by
  have iterate (n i : ℕ) : (A ^ i) *ᵥ x n = x (n+i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, ← hx, Nat.add_assoc]
  let c := List.ofFn fun i : Fin A.charpoly.natDegree => -A.charpoly.coeff i.val
  have hc : c.length = A.charpoly.natDegree := List.length_ofFn
  refine ⟨c, hc.trans A.charpoly_natDegree_eq_dim, ?_⟩
  intro n j
  have ch := A.aeval_self_charpoly
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ,
    A.charpoly_monic.coeff_natDegree, one_smul] at ch
  have h := congrArg (fun B : Matrix ι ι ℤ => (B *ᵥ x n) j) ch
  simp only [Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec,
    Matrix.zero_mulVec, iterate, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Pi.zero_apply] at h
  rw [hc, eq_neg_of_add_eq_zero_right h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [List.getD_eq_getElem _ _ (hc.symm ▸ Finset.mem_range.mp hi)]
  simp [c]

theorem matrix_rec (D k : ℕ) (hk : k ≤ D) (_hd : 0 < D)
    (z a : ℕ → ℕ → ℤ)
    (hz : ∀ n i : ℕ, i < D → z (n+1) i = ∑ j ∈ Finset.range D, a i j * z n j) :
    let y := fun n => ∑ i ∈ Finset.range k, z n i * z n i
    ∃ c : List ℤ, c.length = D*D ∧ ∀ n, y (n+c.length) =
      ∑ i ∈ Finset.range c.length, c.getD i 0 * y (n+i) := by
  let x (n : ℕ) (p : Fin D × Fin D) := z n p.1.val * z n p.2.val
  let A : Matrix (Fin D × Fin D) (Fin D × Fin D) ℤ :=
    Matrix.of fun p q => a p.1.val q.1.val * a p.2.val q.2.val
  have hx : ∀ n, x (n+1) = A *ᵥ x n := by
    intro n
    funext p
    simp only [x, A, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [hz n _ p.1.isLt, hz n _ p.2.isLt,
      ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range,
      Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨c,hc,h⟩ := orbit_rec A x hx
  refine ⟨c, by simpa using hc, ?_⟩
  intro n
  dsimp only
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.range c.length)]
  refine Finset.sum_congr rfl fun i hi => ?_
  let j : Fin D := ⟨i, lt_of_lt_of_le (Finset.mem_range.mp hi) hk⟩
  exact h n (j,j)

/- The two recurrence operators commute. Hence checking the candidate at
   the first m indices suffices for a sequence already of order m. -/
theorem extend_rec (m : ℕ) (_hm : 0 < m) (y : ℕ → ℤ)
    (c b : List ℤ) (_hc : c.length = m) (_hb : b.length = m)
    (hy : ∀ n, y (n+m) = ∑ i ∈ Finset.range m, c.getD i 0 * y (n+i))
    (h : ∀ n, n < m → y (n+m) = ∑ i ∈ Finset.range m, b.getD i 0 * y (n+i)) :
    ∀ n, y (n+m) = ∑ i ∈ Finset.range m, b.getD i 0 * y (n+i) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases ht : t < m
    · exact h t ht
    obtain ⟨n, rfl⟩ : ∃ n, t = n + m := ⟨t-m, by omega⟩
    rw [hy]
    calc
      _ = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
            c.getD i 0 * (b.getD j 0 * y (n+i+j)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Nat.add_right_comm n m i, ih (n+i) (Nat.add_lt_add_left (mem_range.mp hi) n),
          Finset.mul_sum]
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.add_right_comm n m j, hy, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.add_right_comm n i j, mul_left_comm]

end Od13
