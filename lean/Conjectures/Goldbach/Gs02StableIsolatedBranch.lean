import Mathlib

theorem Conjectures.Goldbach.Gs02StableIsolatedBranch : (by
  classical
  exact
    ∀ (S : Finset ℕ) (A B : ℕ → ℝ), S.Nonempty →
      (∀ i ∈ S, 0 < A i ∧ 0 < B i) →
      let F := fun t : ℝ => ∑ i ∈ S, A i * Real.tanh (B i*t)
      ∀ D t : ℝ, 0 < D → 0 < t → D*t = F t →
        (∀ s : ℝ, 0 < s → D*s = F s → s=t) ∧
        ∃ c : ℝ, 0 < c ∧ c < 1 ∧ HasDerivAt (fun x => F x/D) c t) := by
  classical
  intro S A B hS h F D t hD ht et
  have tanhD (z : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh z ^ 2) z := by
    have q := (Real.hasDerivAt_sinh z).div (Real.hasDerivAt_cosh z)
      (Real.cosh_pos z).ne'
    simpa only [← sq, Real.cosh_sq_sub_sinh_sq]
      using (show HasDerivAt (fun x => Real.tanh x)
        ((Real.cosh z * Real.cosh z - Real.sinh z * Real.sinh z) / Real.cosh z ^ 2) z by
          simp only [Real.tanh_eq_sinh_div_cosh]
          exact q)
  let G := fun x : ℝ => ∑ i ∈ S, A i * (1 / Real.cosh (B i*x) ^ 2 * B i)
  have df (x : ℝ) : HasDerivAt F (G x) x := by
    unfold F G
    apply HasDerivAt.fun_sum
    intro i _
    have db : HasDerivAt (fun y => B i * y) (B i) x := by
      simpa using (hasDerivAt_id' x).const_mul (B i)
    exact ((tanhD (B i*x)).comp x db).const_mul (A i)
  have dec {x y : ℝ} (hx : 0 < x) (xy : x < y) : G y < G x := by
    apply Finset.sum_lt_sum_of_nonempty hS
    intro i hi
    obtain ⟨ha,hb⟩ := h i hi
    apply mul_lt_mul_of_pos_left _ ha
    apply mul_lt_mul_of_pos_right _ hb
    apply one_div_lt_one_div_of_lt (pow_pos (Real.cosh_pos _) 2)
    apply pow_lt_pow_left₀ _ (Real.cosh_pos _).le (by norm_num)
    rw [Real.cosh_lt_cosh, abs_of_pos (mul_pos hb hx),
      abs_of_pos (mul_pos hb (hx.trans xy))]
    exact mul_lt_mul_of_pos_left xy hb
  have mv {a b : ℝ} (ab : a < b) (ea : D*a = F a) (eb : D*b = F b) :
      ∃ u ∈ Set.Ioo a b, G u = D := by
    obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope F G ab
      (continuous_iff_continuousAt.mpr fun x => (df x).continuousAt).continuousOn
      (fun x _ => df x)
    refine ⟨u,hu,e.trans ?_⟩
    rw [← ea, ← eb, ← mul_sub, mul_div_cancel_right₀ _ (sub_ne_zero.mpr ab.ne')]
  have e0 : D*0 = F 0 := by simp [F, Real.tanh_eq_sinh_div_cosh]
  have bound {x : ℝ} (hx : 0 < x) (ex : D*x = F x) : G x < D := by
    obtain ⟨u,hu,e⟩ := mv hx e0 ex
    exact (dec hu.1 hu.2).trans_eq e
  have impossible {x y : ℝ} (hx : 0 < x) (xy : x < y)
      (ex : D*x = F x) (ey : D*y = F y) : False := by
    obtain ⟨u,hu,e⟩ := mv xy ex ey
    exact (lt_irrefl D) (e.symm.trans_lt ((dec hx hu.1).trans (bound hx ex)))
  constructor
  · intro s hs es
    exact le_antisymm (le_of_not_gt fun hst => impossible ht hst et es)
      (le_of_not_gt fun hst => impossible hs hst es et)
  · refine ⟨G t / D, div_pos ?_ hD, (div_lt_one hD).mpr (bound ht et), (df t).div_const D⟩
    apply Finset.sum_pos _ hS
    intro i hi
    exact mul_pos (h i hi).1 (mul_pos (one_div_pos.mpr
      (pow_pos (Real.cosh_pos _) 2)) (h i hi).2)
