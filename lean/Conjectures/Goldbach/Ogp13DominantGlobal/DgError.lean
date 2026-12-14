import Conjectures.Goldbach.Ogp13DominantTail.OgDefs

namespace DG

private def errB (p : ℕ × ℕ) :=
  p.1 * p.1 * p.2 * p.2 * (p.2 * (p.1+1)) ^ (p.1+1)

private theorem errB_pr : Primrec errB := by
  have hp : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
    Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact Primrec.nat_mul.comp
    (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp Primrec.fst Primrec.fst) Primrec.snd)
      Primrec.snd)
    (hp.comp (Primrec.nat_mul.comp Primrec.snd (Primrec.succ.comp Primrec.fst))
      (Primrec.succ.comp Primrec.fst))

private theorem exp_major (A D n : ℝ) (K : ℕ) (hD : 0 < D) (hn : 0 < n)
    (h : A * (D * ((K : ℝ) + 1)) ^ (K + 1) < n) :
    A * n^K < Real.exp (n / D) := by
  calc
    _ < (n / (D * ((K : ℝ) + 1))) ^ (K + 1) := by
      rw [div_pow, lt_div_iff₀ (by positivity), pow_succ n]
      rw [mul_right_comm A, mul_comm (n^K)]
      exact mul_lt_mul_of_pos_right h (pow_pos hn K)
    _ ≤ Real.exp (n / (D * ((K : ℝ) + 1))) ^ (K + 1) := by
      apply pow_le_pow_left₀ (by positivity)
      exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    _ = _ := by
      rw [← Real.exp_nat_mul, Nat.cast_succ]
      congr 1
      field_simp

private theorem poly_major (K n : ℕ) (D : ℝ) (Q : Polynomial ℂ)
    (hn : 1 ≤ (n : ℝ)) (hD : 0 ≤ D) (hd : Q.natDegree < K)
    (hb : ∀ j < K, ‖Q.coeff j‖ ≤ D) :
    ‖Q.eval (n : ℂ)‖ ≤ (K : ℝ) * (D * (n : ℝ)^K) := by
  rw [Polynomial.eval_eq_sum_range' hd]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Finset.range K, D * (n : ℝ)^K := by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul, norm_pow, Complex.norm_natCast]
      exact mul_le_mul (hb j (Finset.mem_range.mp hj))
        (pow_le_pow_right₀ hn (Finset.mem_range.mp hj).le) (by positivity) hD
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem exp_scale (K n : ℕ) (ρ D : ℝ) (hr : 0 < ρ) (hD : 0 < D)
    (h : (K : ℝ)*K*D*D * (n : ℝ)^K < Real.exp ((n : ℝ)/D)) :
    (K : ℝ) * (K * (D * (n : ℝ)^K) *
      (ρ^n * Real.exp ((n : ℝ) * (-2 / D)))) <
      ρ^n * ((1/D) * Real.exp (-(n : ℝ)/D)) := by
  calc
    _ = ((K : ℝ)*K*D*D * (n : ℝ)^K) *
        (ρ^n * ((1/D) * Real.exp ((n : ℝ) * (-2 / D)))) := by
      field_simp
    _ < Real.exp ((n : ℝ)/D) * (ρ^n * ((1/D) * Real.exp ((n : ℝ) * (-2 / D)))) :=
      mul_lt_mul_of_pos_right h (by positivity)
    _ = ρ^n * ((1/D) * (Real.exp ((n : ℝ)/D) * Real.exp ((n : ℝ) * (-2 / D)))) := by ring
    _ = _ := by
      rw [← Real.exp_add]
      congr 3
      ring

theorem error : ∃ B : ℕ × ℕ → ℕ, Computable B ∧
    ∀ (K D n d : ℕ) (ρ : ℝ) (y : Fin d → ℂ) (b : Fin d → Polynomial ℂ),
    0 < ρ → 4 ≤ D → d ≤ K →
    (∀ i, ‖y i‖ ≤ ρ*(1-2/(D : ℝ)) ∧ (b i).natDegree < K ∧
      ∀ j < K, ‖(b i).coeff j‖ ≤ (D : ℝ)) →
    B (K,D) < n →
    ‖OG.expSum y b n‖ < ρ^n * ((1/(D : ℝ))*Real.exp (-(n : ℝ)/D)) := by
  refine ⟨errB, errB_pr.to_comp, ?_⟩
  intro K D n d ρ y b hr hd hk h hn
  have hp : 0 < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hmaj : (K : ℝ)*K*D*D * (n : ℝ)^K < Real.exp ((n : ℝ)/D) := by
    apply exp_major _ _ _ _ hp (zero_lt_one.trans_le hn')
    unfold errB at hn
    exact_mod_cast hn
  apply lt_of_le_of_lt _ (exp_scale K n ρ D hr hp hmaj)
  unfold OG.expSum
  refine (norm_sum_le _ _).trans ?_
  let Z := (K : ℝ) * (D * (n : ℝ)^K) * (ρ^n * Real.exp ((n : ℝ) * (-2 / D)))
  calc
    _ ≤ ∑ _i : Fin d, Z := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨hy, hdeg, hb⟩ := h i
      have hy' : ‖y i‖ ≤ ρ * Real.exp (-2 / (D : ℝ)) := by
        refine hy.trans (mul_le_mul_of_nonneg_left ?_ hr.le)
        rw [sub_eq_add_neg, add_comm, ← neg_div]
        exact Real.add_one_le_exp _
      have hy'' := pow_le_pow_left₀ (norm_nonneg _) hy' n
      rw [mul_pow, ← Real.exp_nat_mul] at hy''
      rw [norm_mul, norm_pow]
      exact mul_le_mul (poly_major K n D (b i) hn' hp.le hdeg hb) hy''
        (by positivity) (by positivity)
    _ = (d : ℝ) * Z := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (K : ℝ) * Z := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by unfold Z; positivity)

end DG
