import Mathlib

theorem Conjectures.Erdos.Ms19BinaryEvaluation : (by
  classical
  exact
    ∀ (K : Type) [Field K] (q : ℕ), 1 ≤ q →
    ∀ F : Fin q → MvPolynomial (Fin 2) K,
    (∀ j, (F j).IsHomogeneous (q-1)) → LinearIndependent K F →
    let C : Matrix (Fin q) (Fin q) K := fun i j =>
      (F j).coeff (Finsupp.single 0 i.val + Finsupp.single 1 (q-1-i.val))
    C.det ≠ 0 ∧
    ∀ u : Fin q → Fin 2 → K,
      let M : Matrix (Fin q) (Fin q) K := fun i j => MvPolynomial.eval (u i) (F j)
      M.det = (Matrix.projVandermonde (fun i => u i 0) (fun i => u i 1)).det * C.det) := by
  classical
  intro K _ q hq F hF hlin C
  let D : Fin q → (Fin 2 →₀ ℕ) := fun i =>
    Finsupp.single 0 i.val + Finsupp.single 1 (q-1-i.val)
  have hD (i : Fin q) : D i 0 = i.val := by
    simp [D]
  have hinj : Function.Injective D := by
    intro i j hij
    apply Fin.ext
    rw [← hD i, ← hD j, hij]
  have hs (j : Fin q) : (F j).support ⊆ Finset.univ.image D := by
    intro d hd
    have he : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
      ext k
      fin_cases k <;> simp
    have hn : Finsupp.weight (1 : Fin 2 → ℕ) d = q-1 := by
      apply hF j
      exact MvPolynomial.mem_support_iff.mp hd
    have hsum : d 0 + d 1 = q-1 := by
      change (d.sum fun _ n => n • (1 : ℕ)) = q-1 at hn
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hn
      simpa using hn
    refine Finset.mem_image.mpr ⟨⟨d 0, by omega⟩, Finset.mem_univ _, ?_⟩
    change Finsupp.single 0 (d 0) + Finsupp.single 1 (q-1-d 0) = d
    rw [show q-1-d 0 = d 1 by omega]
    exact he.symm
  have hexp (j : Fin q) :
      F j = ∑ i : Fin q, MvPolynomial.monomial (D i) (C i j) := by
    calc
      F j = ∑ d ∈ (F j).support, MvPolynomial.monomial d ((F j).coeff d) :=
        MvPolynomial.as_sum (F j)
      _ = ∑ d ∈ Finset.univ.image D, MvPolynomial.monomial d ((F j).coeff d) := by
        apply Finset.sum_subset (hs j)
        intro d _ hd
        have hz : (F j).coeff d = 0 := by
          by_contra hn
          exact hd (MvPolynomial.mem_support_iff.mpr hn)
        rw [hz, map_zero]
      _ = _ := by rw [Finset.sum_image hinj.injOn]
  constructor
  · intro hdet
    obtain ⟨a, ha, hCa⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hrow (i : Fin q) : ∑ j, a j * C i j = 0 := by
      simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hCa i
    have hrel : ∑ j, a j • F j = 0 := by
      simp_rw [hexp, Finset.smul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i _
      simp only [MvPolynomial.smul_monomial, smul_eq_mul]
      rw [← map_sum, hrow, map_zero]
    exact ha (funext (Fintype.linearIndependent_iff.mp hlin a hrel))
  · intro u M
    let V := Matrix.projVandermonde (fun i => u i 0) (fun i => u i 1)
    have heval : M = V * C := by
      ext i j
      change MvPolynomial.eval (u i) (F j) = (V * C) i j
      rw [hexp j, map_sum, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      dsimp only [V]
      rw [MvPolynomial.eval_monomial, Matrix.projVandermonde_apply]
      rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
      simp [D, mul_comm, mul_assoc, Nat.sub_sub, Nat.add_comm]
    rw [heval, Matrix.det_mul]
