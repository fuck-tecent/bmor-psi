import Mathlib

theorem Conjectures.Goldbach.GranvilleReciprocalShiftedIndicators : (by
  classical
  exact ∀ (F : ℝ → ℕ → ℝ) (k : ℤ), k ≠ 0 →
    (∀ (N : ℝ) (n : ℕ), F N n = 0 ∨ F N n = 1) →
    let e : ℝ → ℂ := fun y =>
      Complex.exp (((2 * Real.pi * y : ℝ) : ℂ) * Complex.I)
    let label : Bool → ℝ → ℕ → ℂ := fun bit N n =>
      if bit then (F N n : ℂ) else 1
    (∀ (h : ℕ), 0 < h → ∀ (p q : Bool) (a b : ℝ), 0 < a → a < b →
      ∀ φ : ℝ → ℂ, ContinuousOn φ (Set.Icc a b) →
        Filter.Tendsto (fun N : ℝ => (∑ n ∈ Finset.Ioc ⌊a * N⌋₊ ⌊b * N⌋₊,
          φ ((n : ℝ) / N) * label p N n * label q N (n + h) *
            e ((k : ℝ) * N ^ 2 / (n : ℝ))) / (N : ℂ))
          Filter.atTop (nhds 0)) →
    ∀ (i j : ℕ), 0 < i → 0 < j → ∀ (p q : Bool) (a b : ℝ),
      0 < a → a < b →
      Filter.Tendsto (fun N : ℝ => (∑ n ∈ Finset.Ioc ⌊a * N⌋₊ ⌊b * N⌋₊,
        label p N (n + i) * label q N (n + j) *
          e ((k : ℝ) * N ^ 2 / (n : ℝ))) / (N : ℂ))
        Filter.atTop (nhds 0)) := by
  intro F k hk hF e label hyp i j hi hj p q a b ha hab
  have e_norm : ∀ x : ℝ, ‖e x‖ = 1 := fun x => Complex.norm_exp_ofReal_mul_I _
  have e_add : ∀ x y : ℝ, e (x + y) = e x * e y := by
    intro x y
    show Complex.exp (((2 * Real.pi * (x + y) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((2 * Real.pi * y : ℝ) : ℂ) * Complex.I)
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have e_lip : ∀ x y : ℝ, ‖e x - e y‖ ≤ 2 * Real.pi * |x - y| := by
    intro x y
    have h1 : e x - e y =
        e y * (Complex.exp (Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ)) - 1) := by
      have hxy : e x = e y * e (x - y) := by rw [← e_add]; congr 1; ring
      rw [hxy, mul_comm Complex.I]
      show e y * e (x - y) - e y = e y * (e (x - y) - 1)
      ring
    rw [h1, norm_mul, e_norm, one_mul]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
  have lab_norm : ∀ (bit : Bool) (N : ℝ) (n : ℕ), ‖label bit N n‖ ≤ 1 := by
    intro bit N n
    cases bit
    · simp [label]
    · rcases hF N n with h0 | h0
      · simp [label, h0]
      · simp [label, h0]
  have red : ∃ (c h : ℕ) (p' q' : Bool), 0 < c ∧ 0 < h ∧ ∀ (N : ℝ) (n : ℕ),
      label p N (n + i) * label q N (n + j) = label p' N (n + c) * label q' N (n + c + h) := by
    rcases lt_trichotomy i j with hij | hij | hij
    · refine ⟨i, j - i, p, q, hi, Nat.sub_pos_of_lt hij, fun N n => ?_⟩
      rw [show n + i + (j - i) = n + j by omega]
    · subst hij
      refine ⟨i, 1, p || q, false, hi, Nat.one_pos, fun N n => ?_⟩
      rcases hF N (n + i) with h0 | h0 <;> cases p <;> cases q <;> simp [label, h0]
    · refine ⟨j, i - j, q, p, hj, Nat.sub_pos_of_lt hij, fun N n => ?_⟩
      rw [show n + j + (i - j) = n + i by omega, mul_comm]
  obtain ⟨c, h, p', q', hc, hh, hrw⟩ := red
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℂ, ∀ t, ψ t = e ((k : ℝ) * (c : ℝ) / t ^ 2) := ⟨_, fun t => rfl⟩
  have hψc : ContinuousOn ψ (Set.Icc a b) := by
    have hfun : ψ = fun t => e ((k : ℝ) * (c : ℝ) / t ^ 2) := funext hψ
    rw [hfun]
    have h1 : ContinuousOn (fun t : ℝ => (k : ℝ) * (c : ℝ) / t ^ 2) (Set.Icc a b) := by
      apply ContinuousOn.div continuousOn_const (continuous_pow 2).continuousOn
      intro t ht
      have : 0 < t := lt_of_lt_of_le ha ht.1
      positivity
    have h2 : Continuous e := by
      show Continuous (fun y : ℝ => Complex.exp (((2 * Real.pi * y : ℝ) : ℂ) * Complex.I))
      exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
    exact h2.comp_continuousOn h1
  have H := hyp h hh p' q' a b ha hab ψ hψc
  obtain ⟨T, hT⟩ : ∃ T : ℝ → ℂ, ∀ N, T N = ∑ n ∈ Finset.Ioc ⌊a * N⌋₊ ⌊b * N⌋₊,
      label p' N (n + c) * label q' N (n + c + h) * e ((k : ℝ) * N ^ 2 / (n : ℝ)) :=
    ⟨_, fun N => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℕ → ℂ, ∀ N m, g N m = ψ ((m : ℝ) / N) * label p' N m *
      label q' N (m + h) * e ((k : ℝ) * N ^ 2 / (m : ℝ)) := ⟨_, fun N m => rfl⟩
  have g_norm : ∀ N m, ‖g N m‖ ≤ 1 := by
    intro N m
    rw [hg, norm_mul, norm_mul, norm_mul, hψ, e_norm, e_norm]
    have := lab_norm p' N m
    have := lab_norm q' N (m + h)
    have := norm_nonneg (label p' N m)
    have := norm_nonneg (label q' N (m + h))
    nlinarith
  have H' : Filter.Tendsto (fun N : ℝ => (∑ n ∈ Finset.Ioc ⌊a * N⌋₊ ⌊b * N⌋₊, g N n) / (N : ℂ))
      Filter.atTop (nhds 0) := by
    simpa only [hg] using H
  have tele : ∀ (g : ℕ → ℂ), (∀ n, ‖g n‖ ≤ 1) → ∀ A B : ℕ,
      ‖∑ n ∈ Finset.Ioc A B, g (n + 1) - ∑ n ∈ Finset.Ioc A B, g n‖ ≤ 2 := by
    intro g hg A B
    rcases le_or_gt A B with hAB | hAB
    · have key : ∀ B', A ≤ B' → ∑ n ∈ Finset.Ioc A B', g (n + 1) -
          ∑ n ∈ Finset.Ioc A B', g n = g (B' + 1) - g (A + 1) := by
        intro B' hB'
        induction B', hB' using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          rw [Finset.sum_Ioc_succ_top hm, Finset.sum_Ioc_succ_top hm]
          linear_combination ih
      rw [key B hAB]
      calc ‖g (B + 1) - g (A + 1)‖ ≤ ‖g (B + 1)‖ + ‖g (A + 1)‖ := norm_sub_le _ _
        _ ≤ 2 := by linarith [hg (B + 1), hg (A + 1)]
    · rw [Finset.Ioc_eq_empty (by omega)]
      simp
  have shift : ∀ (g : ℕ → ℂ), (∀ n, ‖g n‖ ≤ 1) → ∀ A B c : ℕ,
      ‖∑ n ∈ Finset.Ioc A B, g (n + c) - ∑ n ∈ Finset.Ioc A B, g n‖ ≤ 2 * (c : ℝ) := by
    intro g hg A B c
    induction c with
    | zero => simp
    | succ c ih =>
      have h1 := tele (fun n => g (n + c)) (fun n => hg _) A B
      have e1 : ∀ n, n + 1 + c = n + (c + 1) := fun n => by omega
      simp only [e1] at h1
      calc ‖∑ n ∈ Finset.Ioc A B, g (n + (c + 1)) - ∑ n ∈ Finset.Ioc A B, g n‖
          = ‖(∑ n ∈ Finset.Ioc A B, g (n + (c + 1)) - ∑ n ∈ Finset.Ioc A B, g (n + c)) +
              (∑ n ∈ Finset.Ioc A B, g (n + c) - ∑ n ∈ Finset.Ioc A B, g n)‖ := by
            congr 1; ring
        _ ≤ _ := norm_add_le _ _
        _ ≤ 2 + 2 * (c : ℝ) := add_le_add h1 ih
        _ = 2 * ((c + 1 : ℕ) : ℝ) := by push_cast; ring
  have hb0 : 0 < b := ha.trans hab
  have bTU : ∀ N : ℝ, 0 < N → ‖T N - ∑ n ∈ Finset.Ioc ⌊a * N⌋₊ ⌊b * N⌋₊, g N (n + c)‖ ≤
      2 * Real.pi * (|(k : ℝ)| * (c : ℝ) ^ 2 / a ^ 3) * b := by
    intro N hN
    rw [hT, ← Finset.sum_sub_distrib]
    have hterm : ∀ n ∈ Finset.Ioc ⌊a * N⌋₊ ⌊b * N⌋₊,
        ‖label p' N (n + c) * label q' N (n + c + h) * e ((k : ℝ) * N ^ 2 / (n : ℝ)) -
          g N (n + c)‖ ≤ 2 * Real.pi * (|(k : ℝ)| * (c : ℝ) ^ 2 / (a ^ 3 * N)) := by
      intro n hn
      have hn1 : ⌊a * N⌋₊ + 1 ≤ n := (Finset.mem_Ioc.mp hn).1
      have haN : a * N < (n : ℝ) := by
        have h1 := Nat.lt_floor_add_one (a * N)
        have h2 : ((⌊a * N⌋₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn1
        push_cast at h2
        linarith
      have haN0 : 0 < a * N := mul_pos ha hN
      have hn0 : (0 : ℝ) < n := by linarith
      have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
      have hm : ((n + c : ℕ) : ℝ) = (n : ℝ) + c := by push_cast; ring
      have hne1 : (n : ℝ) ≠ 0 := hn0.ne'
      have hne2 : (n : ℝ) + c ≠ 0 := by positivity
      have hNe : N ≠ 0 := hN.ne'
      rw [hg, hψ, hm]
      have key : label p' N (n + c) * label q' N (n + c + h) * e ((k : ℝ) * N ^ 2 / (n : ℝ)) -
          e ((k : ℝ) * (c : ℝ) / (((n : ℝ) + c) / N) ^ 2) * label p' N (n + c) *
            label q' N (n + c + h) * e ((k : ℝ) * N ^ 2 / ((n : ℝ) + c)) =
          label p' N (n + c) * label q' N (n + c + h) * (e ((k : ℝ) * N ^ 2 / (n : ℝ)) -
            e ((k : ℝ) * (c : ℝ) / (((n : ℝ) + c) / N) ^ 2 + (k : ℝ) * N ^ 2 / ((n : ℝ) + c))) := by
        rw [e_add]; ring
      rw [key, norm_mul, norm_mul]
      have hdiff : (k : ℝ) * N ^ 2 / (n : ℝ) - ((k : ℝ) * (c : ℝ) / (((n : ℝ) + c) / N) ^ 2 +
          (k : ℝ) * N ^ 2 / ((n : ℝ) + c)) =
          (k : ℝ) * ((c : ℝ) ^ 2 * N ^ 2 / ((n : ℝ) * ((n : ℝ) + c) ^ 2)) := by
        field_simp
        ring
      have hbd : |(k : ℝ) * N ^ 2 / (n : ℝ) - ((k : ℝ) * (c : ℝ) / (((n : ℝ) + c) / N) ^ 2 +
          (k : ℝ) * N ^ 2 / ((n : ℝ) + c))| ≤ |(k : ℝ)| * (c : ℝ) ^ 2 / (a ^ 3 * N) := by
        have hX : (0 : ℝ) ≤ (c : ℝ) ^ 2 * N ^ 2 / ((n : ℝ) * ((n : ℝ) + c) ^ 2) := by positivity
        rw [hdiff, abs_mul, abs_of_nonneg hX, mul_div_assoc |(k : ℝ)|]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hcube : (a * N) ^ 3 ≤ (n : ℝ) * ((n : ℝ) + c) ^ 2 := by
          have h3 : (a * N) ^ 2 ≤ ((n : ℝ) + c) ^ 2 := pow_le_pow_left₀ haN0.le (by linarith) 2
          calc (a * N) ^ 3 = (a * N) * (a * N) ^ 2 := by ring
            _ ≤ (n : ℝ) * ((n : ℝ) + c) ^ 2 := mul_le_mul haN.le h3 (by positivity) hn0.le
        calc (c : ℝ) ^ 2 * N ^ 2 * (a ^ 3 * N) = (c : ℝ) ^ 2 * (a * N) ^ 3 := by ring
          _ ≤ (c : ℝ) ^ 2 * ((n : ℝ) * ((n : ℝ) + c) ^ 2) :=
            mul_le_mul_of_nonneg_left hcube (by positivity)
      have l1 := lab_norm p' N (n + c)
      have l2 := lab_norm q' N (n + c + h)
      have hel := e_lip ((k : ℝ) * N ^ 2 / (n : ℝ))
        ((k : ℝ) * (c : ℝ) / (((n : ℝ) + c) / N) ^ 2 + (k : ℝ) * N ^ 2 / ((n : ℝ) + c))
      have hel2 := hel.trans (mul_le_mul_of_nonneg_left hbd (by positivity))
      calc _ ≤ 1 * 1 * (2 * Real.pi * (|(k : ℝ)| * (c : ℝ) ^ 2 / (a ^ 3 * N))) :=
            mul_le_mul (mul_le_mul l1 l2 (norm_nonneg _) zero_le_one) hel2 (norm_nonneg _)
              (by norm_num)
        _ = _ := by ring
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
    have hcard : (((⌊b * N⌋₊ - ⌊a * N⌋₊ : ℕ)) : ℝ) ≤ b * N := by
      have h1 : (((⌊b * N⌋₊ - ⌊a * N⌋₊ : ℕ)) : ℝ) ≤ (⌊b * N⌋₊ : ℝ) := by
        exact_mod_cast Nat.sub_le _ _
      have h2 : (⌊b * N⌋₊ : ℝ) ≤ b * N := Nat.floor_le (mul_pos hb0 hN).le
      linarith
    calc (((⌊b * N⌋₊ - ⌊a * N⌋₊ : ℕ)) : ℝ) * (2 * Real.pi * (|(k : ℝ)| * (c : ℝ) ^ 2 / (a ^ 3 * N)))
        ≤ (b * N) * (2 * Real.pi * (|(k : ℝ)| * (c : ℝ) ^ 2 / (a ^ 3 * N))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * Real.pi * (|(k : ℝ)| * (c : ℝ) ^ 2 / a ^ 3) * b := by
          have hNe : N ≠ 0 := hN.ne'
          have hae : a ≠ 0 := ha.ne'
          field_simp
  have hev : ∀ᶠ N : ℝ in Filter.atTop,
      ‖(T N - ∑ n ∈ Finset.Ioc ⌊a * N⌋₊ ⌊b * N⌋₊, g N n) / (N : ℂ)‖ ≤
        (2 * Real.pi * (|(k : ℝ)| * (c : ℝ) ^ 2 / a ^ 3) * b + 2 * (c : ℝ)) / N := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with N hN
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hN.le]
    have hb := bTU N hN
    have hs := shift (g N) (g_norm N) ⌊a * N⌋₊ ⌊b * N⌋₊ c
    have htri : ‖T N - ∑ n ∈ Finset.Ioc ⌊a * N⌋₊ ⌊b * N⌋₊, g N n‖ ≤
        2 * Real.pi * (|(k : ℝ)| * (c : ℝ) ^ 2 / a ^ 3) * b + 2 * (c : ℝ) := by
      calc _ = ‖(T N - ∑ n ∈ Finset.Ioc ⌊a * N⌋₊ ⌊b * N⌋₊, g N (n + c)) +
            (∑ n ∈ Finset.Ioc ⌊a * N⌋₊ ⌊b * N⌋₊, g N (n + c) -
              ∑ n ∈ Finset.Ioc ⌊a * N⌋₊ ⌊b * N⌋₊, g N n)‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := add_le_add hb hs
    exact div_le_div_of_nonneg_right htri hN.le
  have hdiff := squeeze_zero_norm' hev (tendsto_const_nhds.div_atTop Filter.tendsto_id)
  have goal_eq : ∀ N : ℝ, (∑ n ∈ Finset.Ioc ⌊a * N⌋₊ ⌊b * N⌋₊,
      label p N (n + i) * label q N (n + j) * e ((k : ℝ) * N ^ 2 / (n : ℝ))) / (N : ℂ) =
      (∑ n ∈ Finset.Ioc ⌊a * N⌋₊ ⌊b * N⌋₊, g N n) / (N : ℂ) +
        (T N - ∑ n ∈ Finset.Ioc ⌊a * N⌋₊ ⌊b * N⌋₊, g N n) / (N : ℂ) := by
    intro N
    rw [hT]
    have hs : (∑ n ∈ Finset.Ioc ⌊a * N⌋₊ ⌊b * N⌋₊,
        label p N (n + i) * label q N (n + j) * e ((k : ℝ) * N ^ 2 / (n : ℝ))) =
        ∑ n ∈ Finset.Ioc ⌊a * N⌋₊ ⌊b * N⌋₊,
          label p' N (n + c) * label q' N (n + c + h) * e ((k : ℝ) * N ^ 2 / (n : ℝ)) :=
      Finset.sum_congr rfl (fun n _ => by rw [hrw])
    rw [hs]
    ring
  refine (Filter.tendsto_congr goal_eq).mpr ?_
  simpa using H'.add hdiff
