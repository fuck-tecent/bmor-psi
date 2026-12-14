import Conjectures.Goldbach.AntoQuatTwoSevenAllspaceOddprimeIffConjecture.Q27Base

-- Adapted from ji-jia, goldbach-proofs 9c332a37d, Q25FirstAbel.
-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,2,7,14).
-- Quadratic sums adapted from bowenzhu433-tech, goldbach-proofs 712a92994,
-- AgfQuatOneThreeMaximalAllspaceUniversalConjecture, Core and Tracks 1, 2 and 4.

namespace Q27.First
open Q27MaxCore Finset
private lemma h4_norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  have h : (2 : ℂ) * ↑Real.pi * Complex.I * ↑t = ↑(2 * Real.pi * t) * Complex.I := by
    push_cast; ring
  rw [h]; exact Complex.norm_exp_ofReal_mul_I _

private lemma h4_e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma h4_norm_exp_I_sub_one (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I) - 1
  have hre : z.re = Real.cos θ - 1 := by simp [z, Complex.exp_ofReal_mul_I_re]
  have him : z.im = Real.sin θ := by simp [z, Complex.exp_ofReal_mul_I_im]
  have hsq : ‖z‖ ^ 2 = 4 * (Real.sin (θ / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have h1 := Real.sin_sq_add_cos_sq θ
    have h2 : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
      have hc := Real.cos_two_mul (θ / 2)
      have hs := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at hc; linarith
    nlinarith
  have hsin : (Real.sin (θ / 2)) ^ 2 ≤ (θ / 2) ^ 2 := by
    have h1 := Real.abs_sin_le_abs (x := θ / 2)
    have h2 : |Real.sin (θ / 2)| ^ 2 ≤ |θ / 2| ^ 2 := by
      nlinarith [abs_nonneg (Real.sin (θ / 2)), abs_nonneg (θ / 2)]
    simpa [sq_abs] using h2
  have hle : ‖z‖ ^ 2 ≤ |θ| ^ 2 := by rw [sq_abs]; nlinarith
  nlinarith [norm_nonneg z, abs_nonneg θ]

private lemma h4_norm_e_sub_e (x y : ℝ) : ‖e x - e y‖ ≤ 2 * Real.pi * |x - y| := by
  have hfac : e x - e y = e y * (e (x - y) - 1) := by
    rw [mul_sub, mul_one, ← h4_e_add, add_sub_cancel]
  rw [hfac, norm_mul, h4_norm_e, one_mul]
  have heq : e (x - y) = Complex.exp (↑(2 * Real.pi * (x - y)) * Complex.I) := by
    unfold e; congr 1; push_cast; ring
  rw [heq]
  calc ‖Complex.exp (↑(2 * Real.pi * (x - y)) * Complex.I) - 1‖
      ≤ |2 * Real.pi * (x - y)| := h4_norm_exp_I_sub_one _
    _ = 2 * Real.pi * |x - y| := by rw [abs_mul, abs_of_pos (by positivity)]

private lemma h4_continuous_e : Continuous e := by unfold e; fun_prop

private lemma h4_abel_sum (E f : ℕ → ℂ) (hE0 : E 0 = 0) (N : ℕ) :
    ∑ k ∈ range N, (E (k + 1) - E k) * f (k + 1) =
      E N * f (N + 1) - ∑ k ∈ range N, E (k + 1) * (f (k + 2) - f (k + 1)) := by
  induction N with
  | zero => simp [hE0]
  | succ n ih => rw [sum_range_succ, ih, sum_range_succ]; ring

private lemma h4_interval_sum_split (g : ℝ → ℂ) (hg : Continuous g) (a : ℝ) (N : ℕ) :
    ∫ t in a..(a + (N : ℝ)), g t =
      ∑ k ∈ range N, ∫ t in (a + (k : ℝ))..(a + ((k + 1 : ℕ) : ℝ)), g t := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)).symm

noncomputable def mass (w : ℕ → ℝ) (s k : ℕ) : ℝ := ∑ n ∈ Ioc s (s+k), w n

lemma mass_step (w : ℕ → ℝ) (s k : ℕ) :
    mass w s (k+1) - mass w s k = w (s+(k+1)) := by
  have he : Ioc s (s+(k+1)) = insert (s+(k+1)) (Ioc s (s+k)) := by
    ext; simp only [mem_Ioc, mem_insert]; omega
  rw [mass, mass, he, sum_insert (by simp)]
  ring

lemma abelBound (w : ℕ → ℝ) (s U : ℕ) (β M_err δ : ℝ) (hM : 0 ≤ M_err)
    (herr : ∀ k ≤ U, |mass w s k - (k : ℝ) * δ| ≤ M_err) :
    ‖(∑ n ∈ Ioc s (s + U), (w n : ℂ) * e (-β * (n : ℝ))) -
      (δ:ℂ) * (∫ t in (s:ℝ)..((s:ℝ) + U), e (-β * t))‖ ≤
      M_err * (1 + 2 * Real.pi * |β| * U) + |δ| * (2 * Real.pi * |β| * U) := by
  set f : ℕ → ℂ := fun k => e (-β * ((s:ℝ)+(k:ℝ)))
  set E : ℕ → ℂ := fun k => ((mass w s k - (k : ℝ) * δ : ℝ) : ℂ)
  have hE0 : E 0 = 0 := by simp [E, mass]
  have hEnorm : ∀ k ≤ U, ‖E k‖ ≤ M_err := fun k hk => by
    dsimp [E]; rw [Complex.norm_real, Real.norm_eq_abs]; exact herr k hk
  have heq : (∑ n ∈ Ioc s (s + U), (w n : ℂ) * e (-β * (n : ℝ))) =
      ∑ k ∈ range U, ((mass w s (k + 1) - mass w s k : ℝ) : ℂ) * f (k + 1) := by
    symm
    apply sum_bij (fun k _ => s+(k+1))
    · intro k hk
      exact mem_Ioc.mpr (by have := mem_range.mp hk; omega)
    · intros; omega
    · intro n hn
      obtain ⟨h1,h2⟩ := mem_Ioc.mp hn
      exact ⟨n-s-1, mem_range.mpr (by omega), by omega⟩
    · intro k _
      rw [mass_step]
      simp only [f, Nat.cast_add]
  rw [heq]
  have hsplit : ∑ k ∈ range U, ((mass w s (k + 1) - mass w s k : ℝ) : ℂ) * f (k + 1) =
      (∑ k ∈ range U, (E (k + 1) - E k) * f (k + 1)) +
      ((δ:ℂ)) * (∑ k ∈ range U, f (k + 1)) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    have hinc : ((mass w s (k + 1) - mass w s k : ℝ) : ℂ) =
        (E (k + 1) - E k) + (δ:ℂ) := by
      dsimp [E]; push_cast; ring
    rw [hinc]; ring
  rw [hsplit, show (∑ k ∈ range U, (E (k + 1) - E k) * f (k + 1)) +
      ((δ:ℂ)) * (∑ k ∈ range U, f (k + 1)) -
      ((δ:ℂ)) * (∫ t in (s:ℝ)..((s:ℝ)+U), e (-β * t)) =
      (∑ k ∈ range U, (E (k + 1) - E k) * f (k + 1)) +
      ((δ:ℂ)) * ((∑ k ∈ range U, f (k + 1)) -
        ∫ t in (s:ℝ)..((s:ℝ)+U), e (-β * t)) by ring]
  have hA : ‖∑ k ∈ range U, (E (k + 1) - E k) * f (k + 1)‖ ≤
      M_err * (1 + 2 * Real.pi * |β| * U) := by
    rw [h4_abel_sum E f hE0 U]
    have ht1 : ‖E U * f (U + 1)‖ ≤ M_err := by
      rw [norm_mul, h4_norm_e, mul_one]; exact hEnorm U le_rfl
    have ht2 : ‖∑ k ∈ range U, E (k + 1) * (f (k + 2) - f (k + 1))‖ ≤
        M_err * (2 * Real.pi * |β| * U) := by
      calc ‖∑ k ∈ range U, E (k + 1) * (f (k + 2) - f (k + 1))‖
          ≤ ∑ k ∈ range U, ‖E (k + 1) * (f (k + 2) - f (k + 1))‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ range U, M_err * (2 * Real.pi * |β|) := sum_le_sum fun k hk => by
            rw [norm_mul]
            have hd : ‖f (k + 2) - f (k + 1)‖ ≤ 2 * Real.pi * |β| := by
              have h1 := h4_norm_e_sub_e (-β * ((s:ℝ) + ((k + 2 : ℕ) : ℝ))) (-β * ((s:ℝ) + ((k + 1 : ℕ) : ℝ)))
              rw [show -β * ((s:ℝ) + ((k + 2 : ℕ) : ℝ)) - -β * ((s:ℝ) + ((k + 1 : ℕ) : ℝ)) = -β by push_cast; ring,
                abs_neg] at h1
              exact h1
            exact mul_le_mul (hEnorm (k + 1) (mem_range.mp hk)) hd (norm_nonneg _) hM
        _ = M_err * (2 * Real.pi * |β| * U) := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    calc ‖E U * f (U + 1) - ∑ k ∈ range U, E (k + 1) * (f (k + 2) - f (k + 1))‖
        ≤ M_err + M_err * (2 * Real.pi * |β| * U) := (norm_sub_le _ _).trans (add_le_add ht1 ht2)
      _ = M_err * (1 + 2 * Real.pi * |β| * U) := by ring
  have hB : ‖((δ:ℂ)) * ((∑ k ∈ range U, f (k + 1)) -
      ∫ t in (s:ℝ)..((s:ℝ)+U), e (-β * t))‖ ≤ |δ| * (2 * Real.pi * |β| * U) := by
    have hcont : Continuous (fun t : ℝ => e (-β * t)) := h4_continuous_e.comp (by fun_prop)
    have hsplitI := h4_interval_sum_split (fun t => e (-β * t)) hcont (s:ℝ) U
    rw [hsplitI]
    have hsub : (∑ k ∈ range U, f (k + 1)) -
        ∑ k ∈ range U, ∫ t in ((s:ℝ)+(k : ℝ))..((s:ℝ) + ((k + 1 : ℕ) : ℝ)), e (-β * t) =
        ∑ k ∈ range U, ∫ t in ((s:ℝ)+(k : ℝ))..((s:ℝ) + ((k + 1 : ℕ) : ℝ)), (f (k + 1) - e (-β * t)) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      have hc : ∫ _t in ((s:ℝ)+(k : ℝ))..((s:ℝ) + ((k + 1 : ℕ) : ℝ)), f (k + 1) = f (k + 1) := by
        rw [intervalIntegral.integral_const,
          show ((s:ℝ) + ((k + 1 : ℕ) : ℝ)) - ((s:ℝ)+(k : ℝ)) = 1 by push_cast; ring, one_smul]
      conv_lhs => rw [← hc]
      rw [← intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable _ _)]
    rw [hsub, norm_mul]
    have hsum_le : ‖∑ k ∈ range U,
        ∫ t in ((s:ℝ)+(k : ℝ))..((s:ℝ) + ((k + 1 : ℕ) : ℝ)), (f (k + 1) - e (-β * t))‖ ≤ 2 * Real.pi * |β| * U := by
      calc ‖∑ k ∈ range U, ∫ t in ((s:ℝ)+(k : ℝ))..((s:ℝ) + ((k + 1 : ℕ) : ℝ)), (f (k + 1) - e (-β * t))‖
          ≤ ∑ k ∈ range U, ‖∫ t in ((s:ℝ)+(k : ℝ))..((s:ℝ) + ((k + 1 : ℕ) : ℝ)), (f (k + 1) - e (-β * t))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _k ∈ range U, (2 * Real.pi * |β|) := sum_le_sum fun k _ => by
            have hb : ∀ t ∈ Set.uIoc ((s:ℝ)+(k : ℝ)) ((s:ℝ) + ((k + 1 : ℕ) : ℝ)),
                ‖f (k + 1) - e (-β * t)‖ ≤ 2 * Real.pi * |β| := fun t ht => by
              rw [Set.uIoc_of_le (by push_cast; linarith)] at ht
              have h1 := h4_norm_e_sub_e (-β * ((s:ℝ) + ((k + 1 : ℕ) : ℝ))) (-β * t)
              have hdt : |((s:ℝ) + ((k + 1 : ℕ) : ℝ)) - t| ≤ 1 := by
                rw [abs_le]; have hk1 : ((s:ℝ) + ((k + 1 : ℕ) : ℝ)) = ((s:ℝ)+(k : ℝ)) + 1 := by push_cast; ring
                constructor <;> linarith [ht.1, ht.2]
              have h2 : |-β * ((s:ℝ) + ((k + 1 : ℕ) : ℝ)) - -β * t| ≤ |β| := by
                rw [show -β * ((s:ℝ) + ((k + 1 : ℕ) : ℝ)) - -β * t = -β * (((s:ℝ) + ((k + 1 : ℕ) : ℝ)) - t) by ring,
                  abs_mul, abs_neg]
                calc |β| * |((s:ℝ) + ((k + 1 : ℕ) : ℝ)) - t| ≤ |β| * 1 := mul_le_mul_of_nonneg_left hdt (abs_nonneg _)
                  _ = |β| := mul_one _
              exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
            have hint := intervalIntegral.norm_integral_le_of_norm_le_const hb
            have hlen : |((s:ℝ) + ((k + 1 : ℕ) : ℝ)) - ((s:ℝ)+(k : ℝ))| = 1 := by
              rw [show ((s:ℝ) + ((k + 1 : ℕ) : ℝ)) - ((s:ℝ)+(k : ℝ)) = 1 by push_cast; ring, abs_one]
            simpa [hlen] using hint
        _ = 2 * Real.pi * |β| * U := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
  exact (norm_add_le _ _).trans (add_le_add hA hB)

end Q27.First
