import Conjectures.Goldbach.Anon13Eventual.ApTail

namespace APos
open AP Finset Filter
open scoped Topology
variable {m : ℕ} {w : Fin m → ℂ}

-- Phase recurrence adapted from AP's ApTail.
private theorem revisit (a : Fin m → ℂ) (hm : 0 < m) (hw : ∀ i, ‖w i‖ = 1)
    (j N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, N < n ∧ ‖powerSum a w n - powerSum a w j‖ < ε := by
  let u := fun i => w i ^ j
  have hu : ∀ i, ‖u i‖ = 1 := by
    intro i
    dsimp [u]
    rw [norm_pow, hw, one_pow]
  have hrel : ∀ M, closeRel w u M := by
    intro _ e f _ _ hef
    have hp (k : Fin m → ℕ) (i : Fin m) : u i ^ k i = (w i ^ k i) ^ j := by
      dsimp [u]
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    simp_rw [hp e, hp f]
    rw [prod_pow, prod_pow, hef]
  let F := fun v : Fin m → ℂ => ∑ i, a i * v i
  have hc : Continuous F :=
    continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := u)) ε he
  obtain ⟨n, hn, hphase⟩ := torus w u hw hu hrel δ hδ (N + m)
  refine ⟨n, (Nat.lt_add_of_pos_right hm).trans_le hn, ?_⟩
  change ‖F (fun i => w i ^ n) - F u‖ < ε
  rw [← dist_eq_norm]
  apply hd
  rw [dist_pi_lt_iff hδ]
  intro i
  rw [dist_eq_norm]
  exact hphase i

private theorem dominance (a : Fin m → ℂ) (hm : 0 < m) (hw : ∀ i, ‖w i‖ = 1)
    (u : ℕ → ℤ) (he : ∃ N, ∀ n ≥ N, 0 ≤ u n)
    (C r ρ : ℝ) (hr : 0 ≤ r) (hr' : r < 1) (hρ : 0 < ρ)
    (hbound : ∀ n, ‖(u n : ℂ) - (ρ : ℂ)^n * powerSum a w n‖ ≤ C * r^n * ρ^n)
    (j : ℕ) : 0 ≤ (powerSum a w j).re := by
  by_contra! hneg
  let ε := -(powerSum a w j).re / 3
  have heps : 0 < ε := by dsimp [ε]; linarith
  have ht : Tendsto (fun n : ℕ => C * r^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul C
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((eventually_atTop.mpr he).and (ht.eventually_lt_const heps))
  obtain ⟨n,hn,hclose⟩ := revisit a hm hw j N heps
  obtain ⟨hu,hsmall⟩ := hN n hn.le
  have hdiff := (Complex.re_le_norm _).trans_lt hclose
  rw [Complex.sub_re] at hdiff
  have hleft : (powerSum a w n).re < -ε := by
    unfold ε at hdiff ⊢
    linarith
  have hright := (Complex.re_le_norm _).trans (hbound n)
  rw [Complex.sub_re, Complex.intCast_re, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hright
  have hu' : (0 : ℝ) ≤ (u n : ℝ) := by exact_mod_cast hu
  linarith only [hu', hright, mul_lt_mul_of_pos_left hleft (pow_pos hρ n),
    mul_lt_mul_of_pos_right hsmall (pow_pos hρ n)]

private theorem scalar_bound {n m D g : ℕ} (hg : 0 < g) (hD : 2*g ≤ D)
    (hn : D * (m + 2*D) ≤ n) :
    m * Real.exp D * Real.exp (-1 / (g : ℝ)) ^ n ≤ Real.exp (-(D : ℝ)) * Real.exp (-(n : ℝ) / D) := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hD' : (2 : ℝ)*g ≤ D := by exact_mod_cast hD
  have hpos : (0 : ℝ) < D := by linarith
  have hn' : (D : ℝ) * (m + 2*(D : ℝ)) ≤ n := by exact_mod_cast hn
  have hfirst : (m : ℝ) + 2*D ≤ (n : ℝ) / D := by
    rw [le_div_iff₀ hpos,mul_comm]; exact hn'
  have hsecond : 2 * ((n : ℝ)/D) ≤ (n : ℝ)/g := by
    rw [← mul_div_assoc, div_le_div_iff₀ hpos hg']
    nlinarith only [mul_le_mul_of_nonneg_right hD' (Nat.cast_nonneg (α := ℝ) n)]
  have hm : (m : ℝ) ≤ Real.exp m := by linarith [Real.add_one_le_exp (m : ℝ)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le)
    (pow_nonneg (Real.exp_pos _).le n)).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  rw [← mul_div_assoc, mul_neg_one, neg_div, neg_div]
  linarith only [hfirst,hsecond]

set_option maxHeartbeats 1200000 in
theorem compare {n D g : ℕ} (hm : 0 < m) (hg : 0 < g) (hD : 2*g ≤ D)
    (hn : D * (m + 2*D) ≤ n) (u : ℕ → ℤ) (a z : Fin m → ℂ)
    (he : ∃ N, ∀ j ≥ N, 0 ≤ u j) (hu : ∀ j, (u j : ℂ) = powerSum a z j)
    (ha : ∀ i, Real.exp (-(D : ℝ)) ≤ ‖a i‖ ∧ ‖a i‖ ≤ Real.exp D)
    (hz : z ⟨0,hm⟩ ≠ 0)
    (hgap : ∀ i, ‖z i‖ = ‖z ⟨0,hm⟩‖ ∨
      ‖z i‖ ≤ ‖z ⟨0,hm⟩‖ * Real.exp (-1/(g : ℝ)))
    (hlow : ‖a ⟨0,hm⟩ * z ⟨0,hm⟩ ^ n‖ * Real.exp (-(n : ℝ) / D) < ‖powerSum a z n‖) :
    0 ≤ u n := by
  classical
  let i₀ : Fin m := ⟨0,hm⟩
  let ρ := ‖z i₀‖
  have hρ : 0 < ρ := norm_pos_iff.mpr hz
  let r := Real.exp (-1 / (g : ℝ))
  have hr : 0 < r := Real.exp_pos _
  have hr' : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  let A := fun i => if ‖z i‖ = ρ then a i else 0
  let w := fun i => if ‖z i‖ = ρ then z i / (ρ : ℂ) else 1
  have hw (i) : ‖w i‖ = 1 := by
    unfold w
    split
    next heq => rw [norm_div,Complex.norm_of_nonneg hρ.le,heq,div_self hρ.ne']
    exact norm_one
  have hb (j : ℕ) :
      ‖(u j : ℂ) - (ρ : ℂ)^j * powerSum A w j‖ ≤ m * Real.exp D * r^j * ρ^j := by
    rw [hu, powerSum, powerSum, mul_sum, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin m, Real.exp D * (ρ * r)^j := by
        refine sum_le_sum fun i _ => ?_
        by_cases hi : ‖z i‖ = ρ
        · have hw' : (ρ : ℂ) * w i = z i := by
            simp only [w,ite_eq_left hi,mul_div_cancel₀ _ (show (ρ : ℂ) ≠ 0 by exact_mod_cast hρ.ne')]
          have heq : (ρ : ℂ)^j * (A i * w i ^ j) = a i * z i ^ j := by
            rw [mul_left_comm, ← mul_pow,hw',show A i = a i from ite_eq_left hi]
          rw [heq,sub_self,norm_zero]
          positivity
        · rw [show A i = 0 from ite_eq_right hi,zero_mul,mul_zero,sub_zero,norm_mul,norm_pow]
          exact mul_le_mul (ha i).2 (pow_le_pow_left₀ (norm_nonneg _) ((hgap i).resolve_left hi) j)
            (by positivity) (Real.exp_pos _).le
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_pow]; ring
  have hdom := dominance A hm hw u he (m * Real.exp D) r ρ hr.le hr' hρ hb n
  have htop := (hb n).trans (mul_le_mul_of_nonneg_right (scalar_bound hg hD hn) (pow_pos hρ n).le)
  have hcmp : ‖(u n : ℂ) - (ρ : ℂ)^n * powerSum A w n‖ < ‖(u n : ℂ)‖ := by
    refine htop.trans_lt (lt_of_le_of_lt ?_ (show ‖a i₀ * z i₀ ^ n‖ * Real.exp (-(n : ℝ) / D) <
      ‖(u n : ℂ)‖ by rw [hu]; exact hlow))
    rw [norm_mul,norm_pow, mul_right_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ha i₀).1 (pow_pos hρ n).le)
      (Real.exp_pos _).le
  by_contra! hneg
  have hlt : (u n : ℝ) < 0 := by exact_mod_cast hneg
  have hle := (Complex.abs_re_le_norm _).trans_lt hcmp
  rw [Complex.sub_re, Complex.intCast_re, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.norm_intCast, abs_of_neg hlt] at hle
  linarith only [(neg_le_abs _).trans_lt hle, mul_nonneg (pow_pos hρ n).le hdom]
end APos
