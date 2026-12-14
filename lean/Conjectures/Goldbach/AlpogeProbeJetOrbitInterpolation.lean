import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeJetOrbitInterpolation : (by
  classical
  exact
    ∀ N : ℚ,
    let X : Polynomial ℚ := Polynomial.X
    let r := Polynomial.C N - X
    let U := X*r
    ∀ (S : Finset ℚ) (w : ℚ → ℚ), S.Nonempty → (∀ x ∈ S, 2*x < N) →
      ∃ P : Polynomial ℚ, P.comp r = P ∧ P.natDegree ≤ 2*(S.card-1) ∧ ∀ x ∈ S, P.eval x = w x) := by
  intro N X r U S w _hSne hSlt
  let u : ℚ → ℚ := fun x => x * (N - x)
  have hu_inj : ∀ x ∈ S, ∀ y ∈ S, u x = u y → x = y := by
    intro x hx y hy heq
    have h1 : 2 * x < N := hSlt x hx
    have h2 : 2 * y < N := hSlt y hy
    have hfac : (x - y) * (N - x - y) = 0 := by
      dsimp [u] at heq; linarith
    rcases mul_eq_zero.mp hfac with h | h
    · linarith
    · linarith
  let term : ℚ → Polynomial ℚ := fun x =>
    Polynomial.C (w x) * ∏ y ∈ S.erase x, (Polynomial.C ((u x - u y)⁻¹) * (U - Polynomial.C (u y)))
  let P : Polynomial ℚ := ∑ x ∈ S, term x
  have hUr : U.comp r = U := by
    dsimp [U, r, X]
    rw [Polynomial.mul_comp, Polynomial.X_comp, Polynomial.sub_comp, Polynomial.C_comp, Polynomial.X_comp]
    ring
  refine ⟨P, ?_, ?_, ?_⟩
  · dsimp [P]
    change Polynomial.compRingHom r (∑ x ∈ S, term x) = ∑ x ∈ S, term x
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    change (term x).comp r = term x
    dsimp [term]
    rw [Polynomial.mul_comp, Polynomial.C_comp]
    congr 1
    change Polynomial.compRingHom r (∏ y ∈ S.erase x, _) = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun y _ => ?_
    change (Polynomial.C ((u x - u y)⁻¹) * (U - Polynomial.C (u y))).comp r = _
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp, Polynomial.C_comp, hUr]
  · have hU_deg : U.natDegree ≤ 2 := by
      dsimp [U, r, X]
      calc (Polynomial.X * (Polynomial.C N - Polynomial.X)).natDegree
          ≤ Polynomial.X.natDegree + (Polynomial.C N - Polynomial.X).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 1 + 1 := Nat.add_le_add Polynomial.natDegree_X_le
            ((Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le))
        _ = 2 := by norm_num
    dsimp [P]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun x hx => ?_
    dsimp [term]
    calc (Polynomial.C (w x) * ∏ y ∈ S.erase x, (Polynomial.C ((u x - u y)⁻¹) * (U - Polynomial.C (u y)))).natDegree
        ≤ (Polynomial.C (w x)).natDegree +
          (∏ y ∈ S.erase x, (Polynomial.C ((u x - u y)⁻¹) * (U - Polynomial.C (u y)))).natDegree :=
            Polynomial.natDegree_mul_le
      _ ≤ 0 + ∑ y ∈ S.erase x, (Polynomial.C ((u x - u y)⁻¹) * (U - Polynomial.C (u y))).natDegree := by
            rw [Polynomial.natDegree_C]
            exact Nat.add_le_add_left (Polynomial.natDegree_prod_le (S.erase x) _) 0
      _ ≤ ∑ _y ∈ S.erase x, 2 := by
            rw [zero_add]
            refine Finset.sum_le_sum fun y _ => ?_
            calc (Polynomial.C ((u x - u y)⁻¹) * (U - Polynomial.C (u y))).natDegree
                ≤ (Polynomial.C ((u x - u y)⁻¹)).natDegree + (U - Polynomial.C (u y)).natDegree :=
                  Polynomial.natDegree_mul_le
              _ ≤ 0 + 2 := by
                  rw [Polynomial.natDegree_C]
                  exact Nat.add_le_add_left ((Polynomial.natDegree_sub_le _ _).trans (max_le hU_deg (by simp))) 0
              _ = 2 := zero_add 2
      _ = 2 * (S.card - 1) := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hx, mul_comm]
  · intro x0 hx0
    dsimp [P]
    change Polynomial.evalRingHom x0 (∑ x ∈ S, term x) = w x0
    rw [map_sum]
    have hUeval : U.eval x0 = u x0 := by
      dsimp [U, r, X, u]; simp
    have hterm_eval : ∀ x ∈ S, Polynomial.evalRingHom x0 (term x) = if x = x0 then w x0 else 0 := by
      intro x hx
      change (term x).eval x0 = if x = x0 then w x0 else 0
      dsimp [term]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      by_cases hxx : x = x0
      · subst hxx
        simp only [↓reduceIte]
        have hprod1 : ∏ y ∈ S.erase x, (Polynomial.C ((u x - u y)⁻¹) * (U - Polynomial.C (u y))).eval x = 1 := by
          refine Finset.prod_eq_one fun y hy => ?_
          have hyS : y ∈ S := Finset.mem_of_mem_erase hy
          have hne : y ≠ x := Finset.ne_of_mem_erase hy
          have hune : u x - u y ≠ 0 := by
            intro h0
            exact hne (hu_inj y hyS x hx (by linarith))
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, hUeval]
          exact inv_mul_cancel₀ hune
        rw [hprod1, mul_one]
      · simp only [hxx, ↓reduceIte]
        have hx0_mem : x0 ∈ S.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxx, hx0⟩
        have hprod0 : ∏ y ∈ S.erase x, (Polynomial.C ((u x - u y)⁻¹) * (U - Polynomial.C (u y))).eval x0 = 0 := by
          refine Finset.prod_eq_zero hx0_mem ?_
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, hUeval, sub_self, mul_zero]
        rw [hprod0, mul_zero]
    rw [Finset.sum_congr rfl hterm_eval, Finset.sum_ite_eq' S x0 (fun _ => w x0)]
    simp [hx0]
