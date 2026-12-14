import Mathlib

theorem Conjectures.Goldbach.Ms02AbelianFourCornerAndApAbelReduction : (letI := Classical.propDecidable;
(∀ (R1 : Polynomial ℝ) (a a' b b' : ℝ),
  R1.eval (a * b) - R1.eval (a' * b) - R1.eval (a * b') + R1.eval (a' * b') =
    (Finset.Icc 1 R1.natDegree).sum
      (fun j => R1.coeff j * (a ^ j - (a') ^ j) * (b ^ j - (b') ^ j))) ∧
(∀ (U V : Finset ℕ) (alpha beta : ℕ → ℂ) (K : ℕ × ℕ → ℂ),
  (∀ a ∈ U, ‖alpha a‖ ≤ 1) → (∀ b ∈ V, ‖beta b‖ ≤ 1) →
  ‖U.sum (fun a => V.sum (fun b => alpha a * beta b * K (a, b)))‖ ^ 4 ≤
    ((U.card : ℝ) ^ 2) * ((V.card : ℝ) ^ 2) *
      (U.sum (fun a => U.sum (fun a' => V.sum (fun b => V.sum (fun b' =>
        (K (a, b) * star (K (a', b)) * star (K (a, b')) * K (a', b')).re)))))) ∧
(∀ (Z M : ℕ) (a psi : ℕ → ℂ) (E : ℕ → ℝ) (A_max : ℝ),
  1 ≤ Z → 1 ≤ M → 0 ≤ A_max →
  (∀ n : ℕ, psi (n + M) = psi n ∧ ‖psi n‖ ≤ 1) →
  (∀ (n0 K_len : ℕ), Z + 1 ≤ n0 → n0 + K_len * M ≤ 2 * Z →
    ‖(Finset.Icc 0 K_len).sum (fun k => a (n0 + k * M))‖ ≤ A_max) →
  let V_E : ℝ := (Finset.Ico (Z + 1) (2 * Z)).sum (fun n => |E (n + 1) - E n|)
  ‖(Finset.Icc (Z + 1) (2 * Z)).sum
    (fun n => a n * psi n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (E n : ℂ)))‖ ≤
    (M : ℝ) * (1 + 2 * Real.pi * V_E) * A_max)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro R1 a a' b b'
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range,
      Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    have hterm :
        ∀ j : ℕ,
          R1.coeff j * (a * b) ^ j - R1.coeff j * (a' * b) ^ j -
            R1.coeff j * (a * b') ^ j + R1.coeff j * (a' * b') ^ j =
            R1.coeff j * (a ^ j - a' ^ j) * (b ^ j - b' ^ j) := by
      intro j
      simp only [mul_pow]
      ring
    simp_rw [hterm]
    have hset : Finset.Icc 1 R1.natDegree = (Finset.range (R1.natDegree + 1)).erase 0 := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]
      omega
    rw [hset, Finset.sum_erase_eq_sub (Finset.mem_range.mpr (Nat.succ_pos _))]
    simp
  · intro U V alpha beta K halpha hbeta
    have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := by
      intro z
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [Complex.mul_re]
    let S : ℂ := U.sum (fun a => V.sum (fun b => alpha a * beta b * K (a, b)))
    let T : ℕ → ℂ := fun a => V.sum (fun b => beta b * K (a, b))
    let W : ℕ → ℕ → ℂ := fun b b' => U.sum (fun a => K (a, b) * star (K (a, b')))
    have hS_eq : S = U.sum (fun a => alpha a * T a) := by
      dsimp only [S, T]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    have hS_le_sum : ‖S‖ ≤ U.sum (fun a => ‖T a‖) := by
      rw [hS_eq]
      calc
        ‖U.sum (fun a => alpha a * T a)‖
            ≤ U.sum (fun a => ‖alpha a * T a‖) := norm_sum_le _ _
        _ ≤ U.sum (fun a => ‖T a‖) := by
            refine Finset.sum_le_sum fun a ha => ?_
            rw [norm_mul]
            calc
              ‖alpha a‖ * ‖T a‖ ≤ 1 * ‖T a‖ :=
                mul_le_mul_of_nonneg_right (halpha a ha) (norm_nonneg _)
              _ = ‖T a‖ := one_mul _
    have hS_sq : ‖S‖ ^ 2 ≤ (U.card : ℝ) * U.sum (fun a => ‖T a‖ ^ 2) := by
      calc
        ‖S‖ ^ 2 ≤ (U.sum (fun a => ‖T a‖)) ^ 2 := by
            nlinarith [norm_nonneg S, hS_le_sum]
        _ ≤ (U.card : ℝ) * U.sum (fun a => ‖T a‖ ^ 2) :=
            sq_sum_le_card_mul_sum_sq
    have hT_sq_expand :
        U.sum (fun a => ‖T a‖ ^ 2) =
          V.sum (fun b => V.sum (fun b' => ((beta b * star (beta b')) * W b b').re)) := by
      have h1 :
          ∀ a : ℕ, ‖T a‖ ^ 2 =
            V.sum (fun b => V.sum (fun b' =>
              (beta b * star (beta b') * (K (a, b) * star (K (a, b')))).re)) := by
        intro a
        rw [hnorm_sq (T a)]
        dsimp only [T]
        rw [star_sum, Finset.sum_mul]
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [star_mul']
        congr 1
        ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ => ?_
      dsimp only [W]
      rw [Finset.mul_sum, Complex.re_sum]
    have hT_sq_le :
        U.sum (fun a => ‖T a‖ ^ 2) ≤ V.sum (fun b => V.sum (fun b' => ‖W b b'‖)) := by
      rw [hT_sq_expand]
      refine Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun b' hb' => ?_
      calc
        ((beta b * star (beta b')) * W b b').re
            ≤ ‖(beta b * star (beta b')) * W b b'‖ := Complex.re_le_norm _
        _ = ‖beta b‖ * ‖beta b'‖ * ‖W b b'‖ := by
            simp
        _ ≤ 1 * 1 * ‖W b b'‖ := by
            have h1 : ‖beta b‖ * ‖beta b'‖ ≤ 1 * 1 :=
              mul_le_mul (hbeta b hb) (hbeta b' hb') (norm_nonneg _) zero_le_one
            exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = ‖W b b'‖ := by ring
    have hS_sq_W : ‖S‖ ^ 2 ≤ (U.card : ℝ) * V.sum (fun b => V.sum (fun b' => ‖W b b'‖)) := by
      calc
        ‖S‖ ^ 2 ≤ (U.card : ℝ) * U.sum (fun a => ‖T a‖ ^ 2) := hS_sq
        _ ≤ (U.card : ℝ) * V.sum (fun b => V.sum (fun b' => ‖W b b'‖)) :=
            mul_le_mul_of_nonneg_left hT_sq_le (Nat.cast_nonneg _)
    have hW_cs :
        (V.sum (fun b => V.sum (fun b' => ‖W b b'‖))) ^ 2 ≤
          (V.card : ℝ) ^ 2 * V.sum (fun b => V.sum (fun b' => ‖W b b'‖ ^ 2)) := by
      have h1 :
          (V.sum (fun b => V.sum (fun b' => ‖W b b'‖))) ^ 2 ≤
            (V.card : ℝ) * V.sum (fun b => (V.sum (fun b' => ‖W b b'‖)) ^ 2) :=
        sq_sum_le_card_mul_sum_sq
      have h2 :
          V.sum (fun b => (V.sum (fun b' => ‖W b b'‖)) ^ 2) ≤
            V.sum (fun b => (V.card : ℝ) * V.sum (fun b' => ‖W b b'‖ ^ 2)) := by
        refine Finset.sum_le_sum fun b _ => ?_
        exact sq_sum_le_card_mul_sum_sq
      calc
        (V.sum (fun b => V.sum (fun b' => ‖W b b'‖))) ^ 2
            ≤ (V.card : ℝ) * V.sum (fun b => (V.sum (fun b' => ‖W b b'‖)) ^ 2) := h1
        _ ≤ (V.card : ℝ) * V.sum (fun b => (V.card : ℝ) * V.sum (fun b' => ‖W b b'‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
        _ = (V.card : ℝ) ^ 2 * V.sum (fun b => V.sum (fun b' => ‖W b b'‖ ^ 2)) := by
            rw [← Finset.mul_sum]
            ring
    have hW_sq_expand :
        V.sum (fun b => V.sum (fun b' => ‖W b b'‖ ^ 2)) =
          U.sum (fun a => U.sum (fun a' => V.sum (fun b => V.sum (fun b' =>
            (K (a, b) * star (K (a', b)) * star (K (a, b')) * K (a', b')).re)))) := by
      have h1 :
          ∀ b b' : ℕ, ‖W b b'‖ ^ 2 =
            U.sum (fun a => U.sum (fun a' =>
              (K (a, b) * star (K (a', b)) * star (K (a, b')) * K (a', b')).re)) := by
        intro b b'
        rw [hnorm_sq (W b b')]
        dsimp only [W]
        rw [star_sum, Finset.sum_mul, Complex.re_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [star_mul', star_star]
        congr 1
        ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      trans V.sum (fun b' => U.sum (fun a => V.sum (fun b => U.sum (fun a' =>
        (K (a, b) * star (K (a', b)) * star (K (a, b')) * K (a', b')).re))))
      · refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        trans V.sum (fun b' => U.sum (fun a' => V.sum (fun b =>
          (K (a, b) * star (K (a', b)) * star (K (a, b')) * K (a', b')).re)))
        · refine Finset.sum_congr rfl fun b' _ => ?_
          rw [Finset.sum_comm]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.sum_comm]
    have hS4 :
        ‖S‖ ^ 4 ≤
          (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 *
            V.sum (fun b => V.sum (fun b' => ‖W b b'‖ ^ 2)) := by
      have hnonneg : 0 ≤ ‖S‖ ^ 2 := sq_nonneg _
      have hpow : ‖S‖ ^ 4 = (‖S‖ ^ 2) ^ 2 := by ring
      rw [hpow]
      calc
        (‖S‖ ^ 2) ^ 2
            ≤ ((U.card : ℝ) * V.sum (fun b => V.sum (fun b' => ‖W b b'‖))) ^ 2 := by
              nlinarith [hnonneg, hS_sq_W]
        _ = (U.card : ℝ) ^ 2 * (V.sum (fun b => V.sum (fun b' => ‖W b b'‖))) ^ 2 := by ring
        _ ≤ (U.card : ℝ) ^ 2 *
              ((V.card : ℝ) ^ 2 * V.sum (fun b => V.sum (fun b' => ‖W b b'‖ ^ 2))) :=
            mul_le_mul_of_nonneg_left hW_cs (sq_nonneg _)
        _ = (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 *
              V.sum (fun b => V.sum (fun b' => ‖W b b'‖ ^ 2)) := by ring
    rw [← hW_sq_expand]
    exact hS4
  · intro Z M a psi E A_max hZ hM hA_nonneg hpsi hA
    set V_E : ℝ := (Finset.Ico (Z + 1) (2 * Z)).sum (fun n => |E (n + 1) - E n|)
    have hV_nonneg : 0 ≤ V_E := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hbound_nonneg : 0 ≤ (1 + 2 * Real.pi * V_E) * A_max :=
      mul_nonneg (by positivity) hA_nonneg
    let g : ℕ → ℂ := fun n =>
      a n * psi n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (E n : ℂ))
    have hpart :
        (Finset.Icc (Z + 1) (2 * Z)).sum g =
          (Finset.range M).sum (fun r =>
            ((Finset.Icc (Z + 1) (2 * Z)).filter (fun n => (n - (Z + 1)) % M = r)).sum g) := by
      symm
      refine Finset.sum_fiberwise_of_maps_to (g := fun n => (n - (Z + 1)) % M) ?_ _
      intro n _
      exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    have hexp_norm : ∀ x : ℝ, ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))‖ = 1 := by
      intro x
      have harg :
          2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg]
      exact Complex.norm_exp_ofReal_mul_I _
    have hexp_diff :
        ∀ x y : ℝ,
          ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) -
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (y : ℂ))‖ ≤
            2 * Real.pi * |x - y| := by
      intro x y
      set t : ℝ := 2 * Real.pi * (x - y)
      have harg_x :
          2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      have harg_y :
          2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) = ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      have hfac :
          Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((2 * Real.pi * y : ℝ) : ℂ) * Complex.I) =
            Complex.exp (((2 * Real.pi * y : ℝ) : ℂ) * Complex.I) *
              (Complex.exp ((t : ℂ) * Complex.I) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]
        congr 2
        dsimp only [t]
        push_cast
        ring
      rw [harg_x, harg_y, hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      have hsq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 ≤ t ^ 2 := by
        have hre : (Complex.exp ((t : ℂ) * Complex.I) - 1).re = Real.cos t - 1 := by
          rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re]
        have him : (Complex.exp ((t : ℂ) * Complex.I) - 1).im = Real.sin t := by
          rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
        rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
        have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
          have ht : t = 2 * (t / 2) := by ring
          conv_lhs => rw [ht]
          rw [Real.cos_two_mul']
          have hsc := Real.sin_sq_add_cos_sq (t / 2)
          linarith
        have hsin_le : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
          have habs : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
          have hsq' : |Real.sin (t / 2)| ^ 2 ≤ |t / 2| ^ 2 := by nlinarith [abs_nonneg (Real.sin (t / 2))]
          simpa [sq_abs] using hsq'
        have hsc_t := Real.sin_sq_add_cos_sq t
        nlinarith [hcos, hsin_le, hsc_t]
      have hle_abs : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ |t| := by
        have h1 : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |t| ^ 2 := by
          simpa [sq_abs] using hsq
        nlinarith [norm_nonneg (Complex.exp ((t : ℂ) * Complex.I) - 1), abs_nonneg t]
      have ht_abs : |t| = 2 * Real.pi * |x - y| := by
        dsimp only [t]
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      linarith
    have hpsi_period : ∀ n0 k : ℕ, psi (n0 + k * M) = psi n0 := by
      intro n0 k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep : n0 + (k + 1) * M = (n0 + k * M) + M := by ring
        rw [hstep, (hpsi (n0 + k * M)).1, ih]
    have habel :
        ∀ (c f : ℕ → ℂ) (K : ℕ),
          (Finset.Icc 0 K).sum (fun k => c k * f k) =
            ((Finset.Icc 0 K).sum c) * f K -
              (Finset.range K).sum (fun k => ((Finset.Icc 0 k).sum c) * (f (k + 1) - f k)) := by
      intro c f K
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_Icc_succ_top (Nat.zero_le _), ih, Finset.sum_Icc_succ_top (Nat.zero_le _),
          Finset.sum_range_succ]
        ring
    have htelescope :
        ∀ (m d : ℕ),
          (Finset.Ico m (m + d)).sum (fun n => E (n + 1) - E n) = E (m + d) - E m := by
      intro m d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [show m + (d + 1) = (m + d) + 1 by omega]
        rw [Finset.sum_Ico_succ_top (by omega : m ≤ m + d), ih]
        ring
    have hclass :
        ∀ r ∈ Finset.range M,
          ‖((Finset.Icc (Z + 1) (2 * Z)).filter (fun n => (n - (Z + 1)) % M = r)).sum g‖ ≤
            (1 + 2 * Real.pi * V_E) * A_max := by
      intro r hr
      have hrM : r < M := Finset.mem_range.mp hr
      set n0 : ℕ := Z + 1 + r
      by_cases hle : n0 ≤ 2 * Z
      · set K_len : ℕ := (2 * Z - n0) / M
        have hK_bound : n0 + K_len * M ≤ 2 * Z := by
          have h1 : K_len * M ≤ 2 * Z - n0 := Nat.div_mul_le_self (2 * Z - n0) M
          omega
        have hfilter_eq :
            (Finset.Icc (Z + 1) (2 * Z)).filter (fun n => (n - (Z + 1)) % M = r) =
              (Finset.Icc 0 K_len).image (fun k => n0 + k * M) := by
          ext n
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
          constructor
          · rintro ⟨⟨h1, h2⟩, hmod⟩
            refine ⟨(n - (Z + 1)) / M, ⟨Nat.zero_le _, ?_⟩, ?_⟩
            · have hdiv : M * ((n - (Z + 1)) / M) + r = n - (Z + 1) := by
                have := Nat.div_add_mod (n - (Z + 1)) M
                omega
              have hmul_le : ((n - (Z + 1)) / M) * M ≤ 2 * Z - n0 := by
                have hcomm : ((n - (Z + 1)) / M) * M = M * ((n - (Z + 1)) / M) := mul_comm _ _
                omega
              exact (Nat.le_div_iff_mul_le (by omega : 0 < M)).mpr hmul_le
            · have hdiv : M * ((n - (Z + 1)) / M) + r = n - (Z + 1) := by
                have := Nat.div_add_mod (n - (Z + 1)) M
                omega
              have hcomm : ((n - (Z + 1)) / M) * M = M * ((n - (Z + 1)) / M) := mul_comm _ _
              omega
          · rintro ⟨k, ⟨_, hk⟩, rfl⟩
            have hkm : k * M ≤ K_len * M := Nat.mul_le_mul_right M hk
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            have hsub : n0 + k * M - (Z + 1) = r + k * M := by omega
            rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrM]
        have hinj : Function.Injective (fun k : ℕ => n0 + k * M) := by
          intro k1 k2 h
          have hmul : k1 * M = k2 * M := Nat.add_left_cancel h
          exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < M) hmul
        rw [hfilter_eq, Finset.sum_image (fun x _ y _ h => hinj h)]
        let c : ℕ → ℂ := fun k => a (n0 + k * M)
        let f : ℕ → ℂ := fun k =>
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (E (n0 + k * M) : ℂ))
        have hfactor :
            (Finset.Icc 0 K_len).sum (fun k => g (n0 + k * M)) =
              psi n0 * (Finset.Icc 0 K_len).sum (fun k => c k * f k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [g, c, f]
          rw [hpsi_period n0 k]
          ring
        rw [hfactor, norm_mul]
        have hpsi_le : ‖psi n0‖ ≤ 1 := (hpsi n0).2
        have hsum_bound :
            ‖(Finset.Icc 0 K_len).sum (fun k => c k * f k)‖ ≤
              (1 + 2 * Real.pi * V_E) * A_max := by
          rw [habel c f K_len]
          have hS_bound : ∀ k ≤ K_len, ‖(Finset.Icc 0 k).sum c‖ ≤ A_max := by
            intro k hk
            have hk_le : n0 + k * M ≤ 2 * Z := by
              have := Nat.mul_le_mul_right M hk
              omega
            exact hA n0 k (by omega) hk_le
          have hblock_sum :
              (Finset.range K_len).sum (fun k =>
                (Finset.Ico (n0 + k * M) (n0 + (k + 1) * M)).sum (fun n => |E (n + 1) - E n|)) =
                (Finset.Ico n0 (n0 + K_len * M)).sum (fun n => |E (n + 1) - E n|) := by
            clear hS_bound hfactor hinj hfilter_eq hK_bound hle
            induction K_len with
            | zero => simp
            | succ K ih =>
              rw [Finset.sum_range_succ, ih]
              exact Finset.sum_Ico_consecutive _ (Nat.le_add_right _ _)
                (Nat.add_le_add_left (Nat.mul_le_mul_right M (Nat.le_succ K)) n0)
          have hIco_le :
              (Finset.Ico n0 (n0 + K_len * M)).sum (fun n => |E (n + 1) - E n|) ≤ V_E := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
            intro n hn
            simp only [Finset.mem_Ico] at hn ⊢
            omega
          have hterm_le :
              ∀ k ∈ Finset.range K_len,
                ‖((Finset.Icc 0 k).sum c) * (f (k + 1) - f k)‖ ≤
                  A_max * (2 * Real.pi *
                    (Finset.Ico (n0 + k * M) (n0 + (k + 1) * M)).sum
                      (fun n => |E (n + 1) - E n|)) := by
            intro k hk
            have hk_lt : k < K_len := Finset.mem_range.mp hk
            rw [norm_mul]
            have hf_le :
                ‖f (k + 1) - f k‖ ≤
                  2 * Real.pi *
                    (Finset.Ico (n0 + k * M) (n0 + (k + 1) * M)).sum
                      (fun n => |E (n + 1) - E n|) := by
              have h1 := hexp_diff (E (n0 + (k + 1) * M)) (E (n0 + k * M))
              have h2 : n0 + (k + 1) * M = (n0 + k * M) + M := by ring
              have h3 :
                  |E (n0 + (k + 1) * M) - E (n0 + k * M)| ≤
                    (Finset.Ico (n0 + k * M) (n0 + (k + 1) * M)).sum
                      (fun n => |E (n + 1) - E n|) := by
                rw [h2, ← htelescope (n0 + k * M) M]
                exact Finset.abs_sum_le_sum_abs _ _
              calc
                ‖f (k + 1) - f k‖ ≤ 2 * Real.pi * |E (n0 + (k + 1) * M) - E (n0 + k * M)| := h1
                _ ≤ 2 * Real.pi *
                      (Finset.Ico (n0 + k * M) (n0 + (k + 1) * M)).sum
                        (fun n => |E (n + 1) - E n|) :=
                    mul_le_mul_of_nonneg_left h3 (by positivity)
            exact mul_le_mul (hS_bound k (Nat.le_of_lt hk_lt)) hf_le (norm_nonneg _) hA_nonneg
          calc
            ‖((Finset.Icc 0 K_len).sum c) * f K_len -
                (Finset.range K_len).sum (fun k => ((Finset.Icc 0 k).sum c) * (f (k + 1) - f k))‖
                ≤ ‖((Finset.Icc 0 K_len).sum c) * f K_len‖ +
                    ‖(Finset.range K_len).sum
                      (fun k => ((Finset.Icc 0 k).sum c) * (f (k + 1) - f k))‖ :=
                norm_sub_le _ _
            _ ≤ ‖(Finset.Icc 0 K_len).sum c‖ * ‖f K_len‖ +
                  (Finset.range K_len).sum
                    (fun k => ‖((Finset.Icc 0 k).sum c) * (f (k + 1) - f k)‖) := by
                rw [norm_mul]
                exact add_le_add le_rfl (norm_sum_le _ _)
            _ ≤ A_max * 1 +
                  (Finset.range K_len).sum (fun k =>
                    A_max * (2 * Real.pi *
                      (Finset.Ico (n0 + k * M) (n0 + (k + 1) * M)).sum
                        (fun n => |E (n + 1) - E n|))) := by
                have hfK : ‖f K_len‖ = 1 := hexp_norm (E (n0 + K_len * M))
                rw [hfK]
                exact add_le_add
                  (mul_le_mul_of_nonneg_right (hS_bound K_len le_rfl) zero_le_one)
                  (Finset.sum_le_sum hterm_le)
            _ = A_max + A_max * (2 * Real.pi) *
                  (Finset.range K_len).sum (fun k =>
                    (Finset.Ico (n0 + k * M) (n0 + (k + 1) * M)).sum
                      (fun n => |E (n + 1) - E n|)) := by
                have hpull :
                    (Finset.range K_len).sum (fun k =>
                      A_max * (2 * Real.pi *
                        (Finset.Ico (n0 + k * M) (n0 + (k + 1) * M)).sum
                          (fun n => |E (n + 1) - E n|))) =
                      A_max * (2 * Real.pi) *
                        (Finset.range K_len).sum (fun k =>
                          (Finset.Ico (n0 + k * M) (n0 + (k + 1) * M)).sum
                            (fun n => |E (n + 1) - E n|)) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  ring
                rw [hpull, mul_one]
            _ = A_max + A_max * (2 * Real.pi) *
                  (Finset.Ico n0 (n0 + K_len * M)).sum (fun n => |E (n + 1) - E n|) := by
                rw [hblock_sum]
            _ ≤ A_max + A_max * (2 * Real.pi) * V_E := by
                exact add_le_add le_rfl
                  (mul_le_mul_of_nonneg_left hIco_le (by positivity))
            _ = (1 + 2 * Real.pi * V_E) * A_max := by ring
        calc
          ‖psi n0‖ * ‖(Finset.Icc 0 K_len).sum (fun k => c k * f k)‖
              ≤ 1 * ((1 + 2 * Real.pi * V_E) * A_max) :=
              mul_le_mul hpsi_le hsum_bound (norm_nonneg _) zero_le_one
          _ = (1 + 2 * Real.pi * V_E) * A_max := one_mul _
      · have hempty :
            (Finset.Icc (Z + 1) (2 * Z)).filter (fun n => (n - (Z + 1)) % M = r) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro n hn hmod
          simp only [Finset.mem_Icc] at hn
          have hmod_le : (n - (Z + 1)) % M ≤ n - (Z + 1) := Nat.mod_le _ _
          omega
        rw [hempty, Finset.sum_empty, norm_zero]
        exact hbound_nonneg
    calc
      ‖(Finset.Icc (Z + 1) (2 * Z)).sum g‖
          = ‖(Finset.range M).sum (fun r =>
              ((Finset.Icc (Z + 1) (2 * Z)).filter (fun n => (n - (Z + 1)) % M = r)).sum g)‖ := by
            rw [hpart]
      _ ≤ (Finset.range M).sum (fun r =>
            ‖((Finset.Icc (Z + 1) (2 * Z)).filter (fun n => (n - (Z + 1)) % M = r)).sum g‖) :=
          norm_sum_le _ _
      _ ≤ (Finset.range M).sum (fun _ => (1 + 2 * Real.pi * V_E) * A_max) :=
          Finset.sum_le_sum hclass
      _ = (M : ℝ) * (1 + 2 * Real.pi * V_E) * A_max := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
