import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

private lemma exp_2pi_add (x y : ℝ) :
    Complex.exp (((2 * Real.pi * (x + y) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((2 * Real.pi * y : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma exp_2pi_int (m : ℤ) :
    Complex.exp (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
  have h : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
      (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma exp_2pi_neg (x : ℝ) :
    Complex.exp (((2 * Real.pi * (-x) : ℝ) : ℂ) * Complex.I) =
      starRingEnd ℂ (Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)) := by
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma norm_exp_2pi_sub_one (t : ℝ) :
    ‖Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) - 1‖ =
      2 * |Real.sin (Real.pi * t)| := by
  have hfac : Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) - 1 =
      Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I) -
         Complex.exp (((-(Real.pi * t) : ℝ) : ℂ) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have h1 : ((Real.pi * t : ℝ) : ℂ) * Complex.I + ((Real.pi * t : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : ((Real.pi * t : ℝ) : ℂ) * Complex.I + ((-(Real.pi * t) : ℝ) : ℂ) * Complex.I = 0 := by
      push_cast; ring
    rw [h1, h2, Complex.exp_zero]
  have hdiff : Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((-(Real.pi * t) : ℝ) : ℂ) * Complex.I) =
      ((2 * Real.sin (Real.pi * t) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hfac, hdiff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma fejer_lower_on_strip (M : ℕ) (hM : 0 < M) (x : ℝ)
    (hx : min (Int.fract x) (1 - Int.fract x) ≤ 1 / (2 * (M : ℝ))) :
    (4 : ℝ) / Real.pi ^ 2 ≤
      ‖∑ r ∈ Finset.range M,
        Complex.exp (((2 * Real.pi * ((r : ℝ) * x) : ℝ) : ℂ) * Complex.I)‖ ^ 2 / (M : ℝ) ^ 2 := by
  let e : ℝ → ℂ := fun y => Complex.exp (((2 * Real.pi * y : ℝ) : ℂ) * Complex.I)
  let t : ℝ := min (Int.fract x) (1 - Int.fract x)
  have ht_nonneg : 0 ≤ t := by
    exact le_min (Int.fract_nonneg x) (by linarith [Int.fract_lt_one x])
  have ht_le : t ≤ 1 / (2 * (M : ℝ)) := hx
  have hnorm_eq : ‖∑ r ∈ Finset.range M, e ((r : ℝ) * x)‖ =
      ‖∑ r ∈ Finset.range M, e ((r : ℝ) * t)‖ := by
    have hfract : ∀ r : ℕ, e ((r : ℝ) * x) = e ((r : ℝ) * Int.fract x) := by
      intro r
      have hdecomp : (r : ℝ) * x = (r : ℝ) * Int.fract x + ((r : ℤ) * ⌊x⌋ : ℤ) := by
        have hfl := Int.fract_add_floor x
        push_cast
        nlinarith
      dsimp only [e]
      rw [hdecomp, exp_2pi_add, exp_2pi_int, mul_one]
    have hsum_fr : (∑ r ∈ Finset.range M, e ((r : ℝ) * x)) =
        ∑ r ∈ Finset.range M, e ((r : ℝ) * Int.fract x) :=
      Finset.sum_congr rfl (fun r _ => hfract r)
    rw [hsum_fr]
    by_cases hle : Int.fract x ≤ 1 - Int.fract x
    · have ht_eq : t = Int.fract x := min_eq_left hle
      rw [ht_eq]
    · have ht_eq : t = 1 - Int.fract x := min_eq_right (le_of_not_ge hle)
      have hconj : (∑ r ∈ Finset.range M, e ((r : ℝ) * t)) =
          starRingEnd ℂ (∑ r ∈ Finset.range M, e ((r : ℝ) * Int.fract x)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        have heq : (r : ℝ) * t = -((r : ℝ) * Int.fract x) + ((r : ℤ) : ℝ) := by
          rw [ht_eq]; push_cast; ring
        dsimp only [e]
        rw [heq, exp_2pi_add, exp_2pi_int, mul_one, exp_2pi_neg]
      rw [hconj, Complex.norm_conj]
  rw [hnorm_eq]
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  by_cases ht0 : t = 0
  · rw [ht0]
    have hsum0 : (∑ r ∈ Finset.range M, e ((r : ℝ) * 0)) = (M : ℂ) := by
      simp [e]
    rw [hsum0, Complex.norm_natCast]
    have hdiv : (M : ℝ) ^ 2 / (M : ℝ) ^ 2 = 1 := div_self (by positivity)
    rw [hdiv]
    rw [div_le_one (by positivity)]
    have hpi : (2 : ℝ) ≤ Real.pi := by
      have h1 : Real.sin (Real.pi / 2) ≤ Real.pi / 2 := Real.sin_le (by positivity)
      rw [Real.sin_pi_div_two] at h1
      linarith
    nlinarith
  · have ht_pos : 0 < t := lt_of_le_of_ne ht_nonneg (Ne.symm ht0)
    have hgeom : (e t - 1) * (∑ r ∈ Finset.range M, e ((r : ℝ) * t)) = e ((M : ℝ) * t) - 1 := by
      have hpow : ∀ r : ℕ, e ((r : ℝ) * t) = (e t) ^ r := by
        intro r
        induction r with
        | zero => simp [e]
        | succ r ih =>
          rw [pow_succ, ← ih]
          have : ((r + 1 : ℕ) : ℝ) * t = (r : ℝ) * t + t := by push_cast; ring
          dsimp only [e]
          rw [this, exp_2pi_add]
      have hsum_pow : (∑ r ∈ Finset.range M, e ((r : ℝ) * t)) = ∑ r ∈ Finset.range M, (e t) ^ r :=
        Finset.sum_congr rfl (fun r _ => hpow r)
      rw [hsum_pow, mul_comm, geom_sum_mul, ← hpow M]
    have hnorm_eq2 : ‖e t - 1‖ * ‖∑ r ∈ Finset.range M, e ((r : ℝ) * t)‖ = ‖e ((M : ℝ) * t) - 1‖ := by
      rw [← norm_mul, hgeom]
    have h1 : ‖e t - 1‖ = 2 * |Real.sin (Real.pi * t)| := norm_exp_2pi_sub_one t
    have h2 : ‖e ((M : ℝ) * t) - 1‖ = 2 * |Real.sin (Real.pi * ((M : ℝ) * t))| :=
      norm_exp_2pi_sub_one ((M : ℝ) * t)
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hMt_le : Real.pi * ((M : ℝ) * t) ≤ Real.pi / 2 := by
      have hMt : (M : ℝ) * t ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_left ht_le (le_of_lt hMpos)
        have hcalc : (M : ℝ) * (1 / (2 * (M : ℝ))) = 1 / 2 := by field_simp
        linarith
      nlinarith
    have hMt_nonneg : 0 ≤ Real.pi * ((M : ℝ) * t) := by positivity
    have hsin_Mt_ge : (2 / Real.pi) * (Real.pi * ((M : ℝ) * t)) ≤ Real.sin (Real.pi * ((M : ℝ) * t)) :=
      Real.mul_le_sin hMt_nonneg hMt_le
    have hsin_Mt_nonneg : 0 ≤ Real.sin (Real.pi * ((M : ℝ) * t)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hMt_nonneg (by linarith)
    have hsin_t_nonneg : 0 ≤ Real.sin (Real.pi * t) := by
      have h1M : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have ht_pi : Real.pi * t ≤ Real.pi / 2 := by nlinarith
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
    have hsin_t_le : Real.sin (Real.pi * t) ≤ Real.pi * t := Real.sin_le (by positivity)
    have hLHS_le : ‖e t - 1‖ ≤ 2 * (Real.pi * t) := by
      rw [h1, abs_of_nonneg hsin_t_nonneg]
      linarith
    have hRHS_ge : 4 * ((M : ℝ) * t) ≤ ‖e ((M : ℝ) * t) - 1‖ := by
      rw [h2, abs_of_nonneg hsin_Mt_nonneg]
      have hsimp : (2 / Real.pi) * (Real.pi * ((M : ℝ) * t)) = 2 * ((M : ℝ) * t) := by
        field_simp
      linarith
    have hnorm_ge : 2 * (M : ℝ) / Real.pi ≤ ‖∑ r ∈ Finset.range M, e ((r : ℝ) * t)‖ := by
      have hprod : 4 * ((M : ℝ) * t) ≤ 2 * (Real.pi * t) * ‖∑ r ∈ Finset.range M, e ((r : ℝ) * t)‖ := by
        calc 4 * ((M : ℝ) * t)
            ≤ ‖e ((M : ℝ) * t) - 1‖ := hRHS_ge
          _ = ‖e t - 1‖ * ‖∑ r ∈ Finset.range M, e ((r : ℝ) * t)‖ := hnorm_eq2.symm
          _ ≤ 2 * (Real.pi * t) * ‖∑ r ∈ Finset.range M, e ((r : ℝ) * t)‖ :=
              mul_le_mul_of_nonneg_right hLHS_le (norm_nonneg _)
      have hden : 0 < 2 * (Real.pi * t) := by positivity
      rw [div_le_iff₀ hpi_pos]
      nlinarith
    have hsq : (2 * (M : ℝ) / Real.pi) ^ 2 ≤ ‖∑ r ∈ Finset.range M, e ((r : ℝ) * t)‖ ^ 2 := by
      have hpos : 0 ≤ 2 * (M : ℝ) / Real.pi := by positivity
      nlinarith
    rw [le_div_iff₀ (by positivity)]
    have hrew : (4 : ℝ) / Real.pi ^ 2 * (M : ℝ) ^ 2 = (2 * (M : ℝ) / Real.pi) ^ 2 := by
      ring
    linarith

private lemma fejer_expand (M : ℕ) (x : ℝ) :
    let e : ℝ → ℂ := fun y => Complex.exp (((2 * Real.pi * y : ℝ) : ℂ) * Complex.I)
    ‖∑ r ∈ Finset.range M, e ((r : ℝ) * x)‖ ^ 2 =
      (M : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 M, ((M - k : ℕ) : ℝ) * (e ((k : ℝ) * x)).re := by
  intro e
  have hsq : ‖∑ r ∈ Finset.range M, e ((r : ℝ) * x)‖ ^ 2 =
      ((∑ r ∈ Finset.range M, e ((r : ℝ) * x)) *
        starRingEnd ℂ (∑ s ∈ Finset.range M, e ((s : ℝ) * x))).re := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hsq, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Complex.re_sum]
  have hterm : ∀ r s : ℕ, (e ((r : ℝ) * x) * starRingEnd ℂ (e ((s : ℝ) * x))).re =
      (e (((r : ℝ) - (s : ℝ)) * x)).re := by
    intro r s
    rw [← exp_2pi_neg, ← exp_2pi_add]
    congr 2
    ring
  simp_rw [hterm]
  -- Split double sum into r = s, s < r, and r < s
  have hsplit : ∀ r ∈ Finset.range M,
      (∑ s ∈ Finset.range M, (e (((r : ℝ) - (s : ℝ)) * x)).re) =
        1 + (∑ s ∈ Finset.range r, (e (((r - s : ℕ) : ℝ) * x)).re) +
            (∑ s ∈ Finset.Ico (r + 1) M, (e (((s - r : ℕ) : ℝ) * x)).re) := by
    intro r hr
    have hrM : r < M := Finset.mem_range.mp hr
    have hpart1 : Finset.range M = Finset.range r ∪ Finset.Ico r M := by
      ext s; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj1 : Disjoint (Finset.range r) (Finset.Ico r M) := by
      rw [Finset.disjoint_left]; intro s h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    have hpart2 : Finset.Ico r M = insert r (Finset.Ico (r + 1) M) := by
      ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot2 : r ∉ Finset.Ico (r + 1) M := by simp
    rw [hpart1, Finset.sum_union hdisj1, hpart2, Finset.sum_insert hnot2]
    have hdiag : (e (((r : ℝ) - (r : ℝ)) * x)).re = 1 := by simp [e]
    have hlow : (∑ s ∈ Finset.range r, (e (((r : ℝ) - (s : ℝ)) * x)).re) =
        ∑ s ∈ Finset.range r, (e (((r - s : ℕ) : ℝ) * x)).re := by
      refine Finset.sum_congr rfl (fun s hs => ?_)
      have hslt : s < r := Finset.mem_range.mp hs
      rw [Nat.cast_sub (le_of_lt hslt)]
    have hhi : (∑ s ∈ Finset.Ico (r + 1) M, (e (((r : ℝ) - (s : ℝ)) * x)).re) =
        ∑ s ∈ Finset.Ico (r + 1) M, (e (((s - r : ℕ) : ℝ) * x)).re := by
      refine Finset.sum_congr rfl (fun s hs => ?_)
      have hsr : r < s := by simp only [Finset.mem_Ico] at hs; omega
      have hneg : ((r : ℝ) - (s : ℝ)) * x = -(((s - r : ℕ) : ℝ) * x) := by
        rw [Nat.cast_sub (le_of_lt hsr)]; ring
      dsimp only [e]
      rw [hneg, exp_2pi_neg, Complex.conj_re]
    rw [hdiag, hlow, hhi]
    ring
  rw [Finset.sum_congr rfl hsplit]
  simp_rw [Finset.sum_add_distrib]
  have hsum1 : (∑ _r ∈ Finset.range M, (1 : ℝ)) = (M : ℝ) := by simp
  -- Reindex lower triangle: ∑_{r < M} ∑_{s < r} f(r - s) = ∑_{k ∈ Ico 1 M} (M - k) * f(k)
  have hlower : (∑ r ∈ Finset.range M, ∑ s ∈ Finset.range r, (e (((r - s : ℕ) : ℝ) * x)).re) =
      ∑ k ∈ Finset.Ico 1 M, ((M - k : ℕ) : ℝ) * (e ((k : ℝ) * x)).re := by
    have h1 : ∀ r ∈ Finset.range M,
        (∑ s ∈ Finset.range r, (e (((r - s : ℕ) : ℝ) * x)).re) =
        ∑ k ∈ Finset.Ico 1 M, if k ≤ r then (e ((k : ℝ) * x)).re else 0 := by
      intro r hr
      have hrM : r < M := Finset.mem_range.mp hr
      rw [← Finset.sum_filter]
      have hfil : (Finset.Ico 1 M).filter (fun k => k ≤ r) = Finset.Ico 1 (r + 1) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
      rw [hfil]
      refine Finset.sum_bij (fun s _ => r - s) ?_ ?_ ?_ ?_
      · intro s hs; simp only [Finset.mem_range] at hs; simp only [Finset.mem_Ico]; omega
      · intro s₁ hs₁ s₂ hs₂ heq
        simp only [Finset.mem_range] at hs₁ hs₂; omega
      · intro k hk
        simp only [Finset.mem_Ico] at hk
        exact ⟨r - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro s _; rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk1 : 1 ≤ k ∧ k < M := Finset.mem_Ico.mp hk
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hfil : (Finset.range M).filter (fun r => k ≤ r) = Finset.Ico k M := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hfil, Nat.card_Ico]
  -- Reindex upper triangle: ∑_{r < M} ∑_{s ∈ Ico (r+1) M} f(s - r) = ∑_{k ∈ Ico 1 M} (M - k) * f(k)
  have hupper : (∑ r ∈ Finset.range M, ∑ s ∈ Finset.Ico (r + 1) M, (e (((s - r : ℕ) : ℝ) * x)).re) =
      ∑ k ∈ Finset.Ico 1 M, ((M - k : ℕ) : ℝ) * (e ((k : ℝ) * x)).re := by
    have h1 : ∀ r ∈ Finset.range M,
        (∑ s ∈ Finset.Ico (r + 1) M, (e (((s - r : ℕ) : ℝ) * x)).re) =
        ∑ k ∈ Finset.Ico 1 M, if r + k < M then (e ((k : ℝ) * x)).re else 0 := by
      intro r hr
      have hrM : r < M := Finset.mem_range.mp hr
      rw [← Finset.sum_filter]
      have hfil : (Finset.Ico 1 M).filter (fun k => r + k < M) = Finset.Ico 1 (M - r) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
      rw [hfil]
      refine Finset.sum_bij (fun s _ => s - r) ?_ ?_ ?_ ?_
      · intro s hs; simp only [Finset.mem_Ico] at hs ⊢; omega
      · intro s₁ hs₁ s₂ hs₂ heq
        simp only [Finset.mem_Ico] at hs₁ hs₂; omega
      · intro k hk
        simp only [Finset.mem_Ico] at hk
        exact ⟨r + k, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro s _; rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk1 : 1 ≤ k ∧ k < M := Finset.mem_Ico.mp hk
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hfil : (Finset.range M).filter (fun r => r + k < M) = Finset.range (M - k) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfil, Finset.card_range]
  rw [hsum1, hlower, hupper, ← Finset.mul_sum]
  ring

private lemma sum_Ico_sub_eq (M : ℕ) (hM : 0 < M) :
    (∑ k ∈ Finset.Ico 1 M, ((M - k : ℕ) : ℝ)) = (M : ℝ) * ((M : ℝ) - 1) / 2 := by
  have hnat : 2 * ∑ k ∈ Finset.Ico 1 M, (M - k) = M * (M - 1) := by
    have hbij : (∑ k ∈ Finset.Ico 1 M, (M - k)) = ∑ j ∈ Finset.range M, j := by
      have h0 : (∑ j ∈ Finset.range M, j) = ∑ j ∈ Finset.Ico 1 M, j := by
        have hpart : Finset.range M = insert 0 (Finset.Ico 1 M) := by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hpart, Finset.sum_insert (by simp), zero_add]
      rw [h0]
      refine Finset.sum_bij (fun k _ => M - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj
        exact ⟨M - j, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hbij, mul_comm, Finset.sum_range_id_mul_two]
  have hcast : (2 : ℝ) * (∑ k ∈ Finset.Ico 1 M, ((M - k : ℕ) : ℝ)) =
      (M : ℝ) * ((M : ℝ) - 1) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) hnat
    push_cast at h
    rw [Nat.cast_sub (by omega : 1 ≤ M)] at h
    push_cast at h
    exact h
  linarith

theorem Conjectures.Goldbach.GranvilleFejerStripVarianceBudget : (by
  classical
  exact ∀ (I : Finset ℕ) (u a : ℕ → ℝ) (M : ℕ) (B : ℝ),
    0 < M → 0 ≤ B → (∀ n ∈ I, 0 ≤ a n) →
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    let e : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
    (∀ k : ℕ, 1 ≤ k → k < M →
      ‖∑ n ∈ I, ((a n : ℝ) : ℂ) * e ((k : ℝ) * u n)‖ ≤ B) →
    (∑ n ∈ I.filter (fun n => ρ (u n) ≤ 1 / (2 * (M : ℝ))), a n) ≤
      (Real.pi ^ 2 / (4 * (M : ℝ))) * (∑ n ∈ I, a n) +
      (Real.pi ^ 2 / 4) * (1 - 1 / (M : ℝ)) * B) := by
  classical
  intro I u a M B hM hB ha ρ e hFourier
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let F : ℝ → ℝ := fun x =>
    ‖∑ r ∈ Finset.range M, e ((r : ℝ) * x)‖ ^ 2 / (M : ℝ) ^ 2
  have hF_nonneg : ∀ x : ℝ, 0 ≤ F x := fun x => by positivity
  have hstep1 : (4 / Real.pi ^ 2) *
      (∑ n ∈ I.filter (fun n => ρ (u n) ≤ 1 / (2 * (M : ℝ))), a n) ≤
      ∑ n ∈ I, a n * F (u n) := by
    rw [Finset.mul_sum]
    calc (∑ n ∈ I.filter (fun n => ρ (u n) ≤ 1 / (2 * (M : ℝ))), (4 / Real.pi ^ 2) * a n)
        ≤ ∑ n ∈ I.filter (fun n => ρ (u n) ≤ 1 / (2 * (M : ℝ))), a n * F (u n) := by
          refine Finset.sum_le_sum (fun n hn => ?_)
          have hmem := Finset.mem_filter.mp hn
          have hlo : 4 / Real.pi ^ 2 ≤ F (u n) := fejer_lower_on_strip M hM (u n) hmem.2
          have han : 0 ≤ a n := ha n hmem.1
          nlinarith
      _ ≤ ∑ n ∈ I, a n * F (u n) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro n hn _
          exact mul_nonneg (ha n hn) (hF_nonneg (u n))
  have hstep2 : (∑ n ∈ I, a n * F (u n)) ≤
      (1 / (M : ℝ)) * (∑ n ∈ I, a n) + (1 - 1 / (M : ℝ)) * B := by
    have hexp : ∀ n ∈ I, a n * F (u n) =
        (1 / (M : ℝ)) * a n +
        (2 / (M : ℝ) ^ 2) * ∑ k ∈ Finset.Ico 1 M,
          ((M - k : ℕ) : ℝ) * (a n * (e ((k : ℝ) * u n)).re) := by
      intro n _
      dsimp only [F]
      rw [fejer_expand M (u n)]
      have h1 : ∀ z : ℝ, a n * (((M : ℝ) + 2 * z) / (M : ℝ) ^ 2) =
          (1 / (M : ℝ)) * a n + (2 / (M : ℝ) ^ 2) * (a n * z) := fun z => by field_simp
      rw [h1, Finset.mul_sum]
      congr 2
      refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hmode_le : (∑ k ∈ Finset.Ico 1 M, ∑ n ∈ I, ((M - k : ℕ) : ℝ) * (a n * (e ((k : ℝ) * u n)).re)) ≤
        (∑ k ∈ Finset.Ico 1 M, ((M - k : ℕ) : ℝ)) * B := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun k hk => ?_)
      rw [← Finset.mul_sum]
      have hk1 : 1 ≤ k ∧ k < M := Finset.mem_Ico.mp hk
      have hre : (∑ n ∈ I, a n * (e ((k : ℝ) * u n)).re) =
          (∑ n ∈ I, ((a n : ℝ) : ℂ) * e ((k : ℝ) * u n)).re := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        simp [Complex.mul_re]
      have hleB : (∑ n ∈ I, a n * (e ((k : ℝ) * u n)).re) ≤ B := by
        rw [hre]
        exact le_trans (Complex.re_le_norm _) (hFourier k hk1.1 hk1.2)
      exact mul_le_mul_of_nonneg_left hleB (Nat.cast_nonneg _)
    have hcoeff : (2 / (M : ℝ) ^ 2) * ((∑ k ∈ Finset.Ico 1 M, ((M - k : ℕ) : ℝ)) * B) =
        (1 - 1 / (M : ℝ)) * B := by
      rw [sum_Ico_sub_eq M hM]
      field_simp
    have hmul := mul_le_mul_of_nonneg_left hmode_le (by positivity : (0 : ℝ) ≤ 2 / (M : ℝ) ^ 2)
    linarith
  have hcomb : (4 / Real.pi ^ 2) *
      (∑ n ∈ I.filter (fun n => ρ (u n) ≤ 1 / (2 * (M : ℝ))), a n) ≤
      (1 / (M : ℝ)) * (∑ n ∈ I, a n) + (1 - 1 / (M : ℝ)) * B :=
    le_trans hstep1 hstep2
  have hpi2 : 0 < Real.pi ^ 2 / 4 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt hpi2)
  have hLHS : ∀ S : ℝ, (Real.pi ^ 2 / 4) * ((4 / Real.pi ^ 2) * S) = S := fun S => by field_simp
  have hRHS : ∀ S : ℝ, (Real.pi ^ 2 / 4) * ((1 / (M : ℝ)) * S + (1 - 1 / (M : ℝ)) * B) =
      (Real.pi ^ 2 / (4 * (M : ℝ))) * S +
      (Real.pi ^ 2 / 4) * (1 - 1 / (M : ℝ)) * B := fun S => by field_simp
  rw [hLHS, hRHS] at hmul
  exact hmul
