import Mathlib


/- SPDX-License-Identifier: Apache-2.0
Original source: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/8639aa2a71f44296f6514b2fbaf3464ba565a987/lean/Conjectures/Goldbach/BdgWooley2016VinogradovMeanValueMainConjecture/Iteration.lean
Relocated as a private standalone proof dependency; original source credit retained.
License terms: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/8639aa2a71f44296f6514b2fbaf3464ba565a987/LICENSE
-/
namespace GoldbachVMVT

/-- Iterating the logarithm of the monograde inequality. The condition on the
scale ensures that each factor contributed by the loss is at least the initial scale. -/
private theorem log_energy_iterate {State : Type*} (u b : State → ℝ)
    {q B c l : ℝ} (hq : 1 ≤ q) (hc : 0 ≤ c) (hl : 0 ≤ l)
    (step : ∀ x, q * b x ≤ B →
      ∃ y ρ, 0 < ρ ∧ ρ ≤ 1 ∧ b x ≤ ρ * b y ∧ b y ≤ q * b x ∧
        u x ≤ c + ρ * u y - l * b x)
    (n : ℕ) (x : State) (hbx : 0 < b x) (hbudget : q ^ n * b x ≤ B) :
    ∃ y α, 0 < α ∧ α ≤ 1 ∧ b x ≤ α * b y ∧ b y ≤ q ^ n * b x ∧
      u x ≤ (n : ℝ) * c + α * u y - (n : ℝ) * l * b x := by
  induction n generalizing x with
  | zero =>
    exact ⟨x, 1, zero_lt_one, le_rfl, by simp, by simp, by simp⟩
  | succ n ih =>
    have hqnonneg : 0 ≤ q := by linarith
    have hpow : 1 ≤ q ^ n := one_le_pow₀ hq
    have hstepbudget : q * b x ≤ B := by
      calc
        q * b x = 1 * (q * b x) := by ring
        _ ≤ q ^ n * (q * b x) :=
          mul_le_mul_of_nonneg_right hpow (mul_nonneg hqnonneg hbx.le)
        _ = q ^ (n + 1) * b x := by rw [pow_succ, mul_assoc]
        _ ≤ B := hbudget
    obtain ⟨y, ρ, hρ, hρone, hxy, hyq, hux⟩ := step x hstepbudget
    have hby : 0 < b y := by
      by_contra! hn
      have hnonpos : ρ * b y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρ.le hn
      exact hbx.not_ge (hxy.trans hnonpos)
    have hybudget : q ^ n * b y ≤ B := by
      calc
        q ^ n * b y ≤ q ^ n * (q * b x) :=
          mul_le_mul_of_nonneg_left hyq (pow_nonneg hqnonneg _)
        _ = q ^ (n + 1) * b x := by rw [pow_succ, mul_assoc]
        _ ≤ B := hbudget
    obtain ⟨z, α, hα, hαone, hyz, hzq, huy⟩ := ih y hby hybudget
    have hρα : ρ * α ≤ 1 := by
      simpa using mul_le_mul hρone hαone hα.le zero_le_one
    refine ⟨z, ρ * α, mul_pos hρ hα, hρα, ?_, ?_, ?_⟩
    · exact hxy.trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hyz hρ.le)
    · calc
        b z ≤ q ^ n * b y := hzq
        _ ≤ q ^ n * (q * b x) := mul_le_mul_of_nonneg_left hyq (pow_nonneg hqnonneg _)
        _ = q ^ (n + 1) * b x := by rw [pow_succ, mul_assoc]
    · have hcost : ρ * ((n : ℝ) * c) ≤ (n : ℝ) * c := by
        simpa using mul_le_mul_of_nonneg_right hρone
          (mul_nonneg (Nat.cast_nonneg n) hc)
      have hgain : ((n : ℝ) * l) * b x ≤ ((n : ℝ) * l) * (ρ * b y) :=
        mul_le_mul_of_nonneg_left hxy (mul_nonneg (Nat.cast_nonneg n) hl)
      have hscaled := mul_le_mul_of_nonneg_left huy hρ.le
      push_cast
      linarith only [hcost, hgain, hux, hscaled]

/-- Wooley (2019), equations (9.6) and (9.9) imply the iteration bound (10.6).
Here the step constant is explicit, with L = Λ / (2k) and q = k² in the application. -/
theorem nested_congruencing_iterate {State : Type*} (E b : State → ℝ)
    {q B C P L U : ℝ} (hq : 1 ≤ q) (hC : 1 ≤ C) (hP : 1 ≤ P)
    (hL : 0 ≤ L) (hU : 1 ≤ U) (hE : ∀ x, 0 < E x)
    (step : ∀ x, q * b x ≤ B →
      ∃ y ρ, 0 < ρ ∧ ρ ≤ 1 ∧ b x ≤ ρ * b y ∧ b y ≤ q * b x ∧
        E x ≤ C * E y ^ ρ * P ^ (-L * b x))
    (terminal : ∀ y, b y ≤ B → E y ≤ U)
    (n : ℕ) (x : State) (hbx : 0 < b x) (hbudget : q ^ n * b x ≤ B) :
    E x ≤ C ^ n * U * P ^ (-L * (n : ℝ) * b x) := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hPpos : 0 < P := zero_lt_one.trans_le hP
  have hUpos : 0 < U := zero_lt_one.trans_le hU
  have hlogP := Real.log_nonneg hP
  have hlogU := Real.log_nonneg hU
  have hlogStep (x : State) (hx : q * b x ≤ B) :
      ∃ y ρ, 0 < ρ ∧ ρ ≤ 1 ∧ b x ≤ ρ * b y ∧ b y ≤ q * b x ∧
        Real.log (E x) ≤ Real.log C + ρ * Real.log (E y) -
          (L * Real.log P) * b x := by
    obtain ⟨y, ρ, hρ, hρone, hxy, hyq, hstep⟩ := step x hx
    refine ⟨y, ρ, hρ, hρone, hxy, hyq, ?_⟩
    have hlog := Real.log_le_log (hE x) hstep
    rw [Real.log_mul (mul_ne_zero hCpos.ne' (Real.rpow_pos_of_pos (hE y) _).ne')
          (Real.rpow_pos_of_pos hPpos _).ne',
        Real.log_mul hCpos.ne' (Real.rpow_pos_of_pos (hE y) _).ne',
        Real.log_rpow (hE y), Real.log_rpow hPpos] at hlog
    linarith only [hlog]
  obtain ⟨y, α, hα, hαone, _, hy, hxy⟩ :=
    log_energy_iterate (fun z => Real.log (E z)) b hq (Real.log_nonneg hC)
      (mul_nonneg hL hlogP) hlogStep n x hbx hbudget
  have hlast : α * Real.log (E y) ≤ Real.log U := by
    calc
      α * Real.log (E y) ≤ α * Real.log U :=
        mul_le_mul_of_nonneg_left
          (Real.log_le_log (hE y) (terminal y (hy.trans hbudget))) hα.le
      _ ≤ Real.log U := by
        simpa using mul_le_mul_of_nonneg_right hαone hlogU
  apply (Real.log_le_log_iff (hE x) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hUpos.ne',
    Real.log_pow, Real.log_rpow hPpos]
  linarith only [hxy, hlast]

/-- The lower and terminal estimates in the final nested congruencing argument
are incompatible once the accumulated gain exceeds the initial loss and constants. -/
theorem nested_congruencing_contradiction {State : Type*} (E b : State → ℝ)
    {q B C P L A : ℝ} (hq : 1 ≤ q) (hC : 1 ≤ C) (hP : 1 < P)
    (hL : 0 ≤ L) (hE : ∀ x, 0 < E x)
    (step : ∀ x, q * b x ≤ B →
      ∃ y ρ, 0 < ρ ∧ ρ ≤ 1 ∧ b x ≤ ρ * b y ∧ b y ≤ q * b x ∧
        E x ≤ C * E y ^ ρ * P ^ (-L * b x))
    (n : ℕ) (x : State) (hbx : 0 < b x) (hbudget : q ^ n * b x ≤ B)
    (terminal : ∀ y, b y ≤ B → E y ≤ P ^ b x)
    (hinitial : P ^ (-A * b x) ≤ E x)
    (hgain : (n : ℝ) * Real.log C < (L * (n : ℝ) - A - 1) * b x * Real.log P) :
    False := by
  have hPpos : 0 < P := zero_lt_one.trans hP
  have hU : 1 ≤ P ^ b x := Real.one_le_rpow hP.le hbx.le
  have hcombined := hinitial.trans
    (nested_congruencing_iterate E b hq hC hP.le hL hU hE step terminal n x hbx hbudget)
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hPpos _) hcombined
  rw [Real.log_rpow hPpos, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_rpow hPpos, Real.log_rpow hPpos] at hlog
  linarith only [hlog, hgain]


/-- The power selected by the largest term in Wooley's Lemma 9.2. -/
noncomputable def congruencingGradeWeight (k j : ℕ) : ℝ :=
  (j : ℝ) / ((k : ℝ) - (j : ℝ) + 1)

private theorem gradeWeight_bounds {k j : ℕ} (hj : 1 ≤ j) (hjk : j < k) :
    0 < congruencingGradeWeight k j ∧ congruencingGradeWeight k j ≤ k := by
  have hjpos : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j from hj)
  have hjk' : (j : ℝ) < k := by exact_mod_cast hjk
  have hd : 0 < (k : ℝ) - j + 1 := by linarith
  refine ⟨div_pos hjpos hd, ?_⟩
  unfold congruencingGradeWeight
  apply (div_le_iff₀ hd).mpr
  have hm := mul_nonneg (show 0 ≤ (k : ℝ) by positivity) (sub_nonneg.mpr hjk'.le)
  linarith only [hm, hjk']

private theorem gradeWeight_mul_le_one {k i j : ℕ} (hij : i + j ≤ k) :
    congruencingGradeWeight k i * congruencingGradeWeight k j ≤ 1 := by
  have hij' : (i : ℝ) + (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hij
  have hi : 0 ≤ (i : ℝ) := by positivity
  have hj : 0 ≤ (j : ℝ) := by positivity
  have hki : 0 < (k : ℝ) - i + 1 := by linarith
  have hkj : 0 < (k : ℝ) - j + 1 := by linarith
  unfold congruencingGradeWeight
  rw [div_mul_div_comm, div_le_one₀ (mul_pos hki hkj)]
  simpa only [mul_comm (i : ℝ) (j : ℝ)] using
    (mul_le_mul (show (j : ℝ) ≤ (k : ℝ) - i + 1 by linarith)
      (show (i : ℝ) ≤ (k : ℝ) - j + 1 by linarith) hi hki.le)

/-- Combine two steps of the form (9.10) into the admissible recurrence (9.6)
of Wooley (2019). The lower bound relating successive scales is satisfied by
rounding each divided scale upward. -/
theorem nested_congruencing_two_steps (E : ℕ → ℕ → ℕ → ℝ)
    {k B : ℕ} {d C P L : ℝ} (hd : 0 ≤ d) (hC : 1 ≤ C) (hP : 1 ≤ P) (hL : 0 ≤ L)
    (hE : ∀ r a b, 0 < E r a b)
    (step : ∀ r a b : ℕ, 1 ≤ r → r < k → d < a → (k : ℝ) * d < b →
      r * a ≤ (k - r + 1) * b → k * b ≤ B →
      ∃ j b' : ℕ, 1 ≤ j ∧ j ≤ r ∧ (b : ℝ) ≤ congruencingGradeWeight k j * b' ∧
        b' ≤ k * b ∧
        E r a b ≤ C * E (k - j) b b' ^ congruencingGradeWeight k j * P ^ (-L * (b : ℝ)))
    (r a b : ℕ) (hr : 1 ≤ r) (hrk : r < k) (ha : d < a) (hb : (k : ℝ) ^ 2 * d < b)
    (hgrade : r * a ≤ (k - r + 1) * b) (hB : k ^ 2 * b ≤ B) :
    ∃ r' a' b' : ℕ, ∃ ρ : ℝ, 1 ≤ r' ∧ r' < k ∧ d < a' ∧
      (k : ℝ) ^ 2 * d < b' ∧ r' * a' ≤ (k - r' + 1) * b' ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      (b : ℝ) ≤ ρ * b' ∧ b' ≤ k ^ 2 * b ∧
      E r a b ≤ C ^ (k + 1) * E r' a' b' ^ ρ * P ^ (-L * (b : ℝ)) := by
  have hk : 1 ≤ k := by omega
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hkd : (k : ℝ) * d ≤ (k : ℝ) ^ 2 * d := by
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hk' (show 0 ≤ (k : ℝ) by positivity)) hd
    simpa [pow_two] using h
  have hbudget : k * b ≤ B := by
    calc
      k * b ≤ k * (k * b) := Nat.mul_le_mul_left k (by simpa using Nat.mul_le_mul_right b hk)
      _ = k ^ 2 * b := by ring
      _ ≤ B := hB
  have lowerScale {j x y : ℕ} (hjk : j < k)
      (hxy : (x : ℝ) ≤ congruencingGradeWeight k j * y) :
      (k - j) * x ≤ (j + 1) * y := by
    have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk.le
    have hdenom : 0 < (k : ℝ) - j + 1 := by linarith
    change (x : ℝ) ≤ ((j : ℝ) / ((k : ℝ) - j + 1)) * (y : ℝ) at hxy
    rw [div_mul_eq_mul_div] at hxy
    have hmul := (le_div_iff₀ hdenom).mp hxy
    have hx : 0 ≤ (x : ℝ) := by positivity
    have hy : 0 ≤ (y : ℝ) := by positivity
    have hreal : ((k - j : ℕ) : ℝ) * (x : ℝ) ≤ ((j : ℝ) + 1) * (y : ℝ) := by
      rw [Nat.cast_sub hjk.le]
      linarith only [hmul, hx, hy]
    exact_mod_cast hreal
  obtain ⟨i, a', hi, hir, hba', ha'up, hfirst⟩ :=
    step r a b hr hrk ha (hkd.trans_lt hb) hgrade hbudget
  have hik : i < k := hir.trans_lt hrk
  obtain ⟨hwi, hwik⟩ := gradeWeight_bounds hi hik
  have ha'low : (k : ℝ) * d < a' := by
    by_contra! hn
    have hmul := mul_le_mul hwik hn (show 0 ≤ (a' : ℝ) by positivity)
      (show 0 ≤ (k : ℝ) by positivity)
    nlinarith only [hmul, hba', hb]
  have hstepGrade : (k - i) * b ≤ (k - (k - i) + 1) * a' := by
    rw [Nat.sub_sub_self hik.le]
    exact lowerScale hik hba'
  have hstepBudget : k * a' ≤ B := by
    calc
      k * a' ≤ k * (k * b) := Nat.mul_le_mul_left k ha'up
      _ = k ^ 2 * b := by ring
      _ ≤ B := hB
  have hd' : d < (b : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hk' hd
    linarith only [h, hkd, hb]
  obtain ⟨j, b', hj, hjr, hab', hb'up, hsecond⟩ :=
    step (k - i) b a' (by omega) (by omega) hd' ha'low hstepGrade hstepBudget
  have hjk : j < k := by omega
  obtain ⟨hwj, _⟩ := gradeWeight_bounds hj hjk
  let ρ := congruencingGradeWeight k i * congruencingGradeWeight k j
  have hρ : 0 < ρ := mul_pos hwi hwj
  have hρone : ρ ≤ 1 := gradeWeight_mul_le_one (by omega)
  have hscale : (b : ℝ) ≤ ρ * (b' : ℝ) := hba'.trans (by
    dsimp [ρ]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hab' hwi.le)
  have hb'low : (k : ℝ) ^ 2 * d < b' := by
    have h := mul_le_mul_of_nonneg_right hρone (show 0 ≤ (b' : ℝ) by positivity)
    linarith only [h, hb, hscale]
  have hb'upper : b' ≤ k ^ 2 * b := by
    calc
      b' ≤ k * a' := hb'up
      _ ≤ k * (k * b) := Nat.mul_le_mul_left k ha'up
      _ = k ^ 2 * b := by ring
  have ha'd : d < (a' : ℝ) := (by
    simpa using mul_le_mul_of_nonneg_right hk' hd : d ≤ (k : ℝ) * d).trans_lt ha'low
  have hfinalGrade : (k - j) * a' ≤ (k - (k - j) + 1) * b' := by
    rw [Nat.sub_sub_self hjk.le]
    exact lowerScale hjk hab'
  refine ⟨k - j, a', b', ρ, by omega, by omega, ha'd, hb'low, hfinalGrade,
    hρ, hρone, hscale, hb'upper, ?_⟩
  have hCpos := zero_lt_one.trans_le hC
  have hPpos := zero_lt_one.trans_le hP
  have log_step {r a b j c : ℕ}
      (he : E r a b ≤ C * E (k - j) b c ^ congruencingGradeWeight k j * P ^ (-L * (b : ℝ))) :
      Real.log (E r a b) ≤ Real.log C +
        congruencingGradeWeight k j * Real.log (E (k - j) b c) - (L * Real.log P) * b := by
    have h := Real.log_le_log (hE r a b) he
    have hTail := hE (k - j) b c
    rw [Real.log_mul (mul_ne_zero hCpos.ne' (Real.rpow_pos_of_pos hTail _).ne')
          (Real.rpow_pos_of_pos hPpos _).ne',
        Real.log_mul hCpos.ne' (Real.rpow_pos_of_pos hTail _).ne',
        Real.log_rpow hTail, Real.log_rpow hPpos] at h
    linarith only [h]
  have hf := log_step hfirst
  have hs := mul_le_mul_of_nonneg_left (log_step hsecond) hwi.le
  have hc := mul_le_mul_of_nonneg_right hwik (Real.log_nonneg hC)
  have hnonneg : 0 ≤ congruencingGradeWeight k i * ((L * Real.log P) * (a' : ℝ)) :=
    mul_nonneg hwi.le (mul_nonneg (mul_nonneg hL (Real.log_nonneg hP)) (by positivity))
  have he := hE (k - j) a' b'
  have hrhs : 0 < C ^ (k + 1) * E (k - j) a' b' ^ ρ * P ^ (-L * (b : ℝ)) := by
    positivity
  apply (Real.log_le_log_iff (hE r a b) hrhs).mp
  rw [Real.log_mul (mul_ne_zero (pow_ne_zero _ hCpos.ne') (Real.rpow_pos_of_pos he _).ne')
        (Real.rpow_pos_of_pos hPpos _).ne',
      Real.log_mul (pow_ne_zero _ hCpos.ne') (Real.rpow_pos_of_pos he _).ne',
      Real.log_pow, Real.log_rpow he, Real.log_rpow hPpos]
  dsimp [ρ]
  push_cast
  linarith only [hf, hs, hc, hnonneg]


/-- Take logarithms in Wooley's (8.4) and (8.5) and multiply the first
inequality by the grade. Induction selects a largest term as in Lemma 9.2. -/
theorem log_congruencing_select_grade (u : ℕ → ℕ → ℕ → ℝ) (scale : ℕ → ℕ)
    {k b : ℕ} {d c gain : ℝ} (hc : 0 ≤ c)
    (base : ∀ a : ℕ, d < a → a ≤ k * b →
      u 1 a b ≤ 2 * c - gain + congruencingGradeWeight k 1 * u (k - 1) b (scale 1))
    (next : ∀ r a : ℕ, 2 ≤ r → r < k → d < a → r * a ≤ (k - r + 1) * b →
      (r : ℝ) * u r a b ≤ (r : ℝ) * c +
        congruencingGradeWeight k r * u (k - r) b (scale r) +
        ((r : ℝ) - 1) * u (r - 1) (scale r) b)
    (hscale : ∀ r : ℕ, 2 ≤ r → r < k →
      d < scale r ∧ (r - 1) * scale r ≤ (k - (r - 1) + 1) * b)
    (r a : ℕ) (hr : 1 ≤ r) (hrk : r < k) (ha : d < a)
    (hgrade : r * a ≤ (k - r + 1) * b) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ r ∧
      u r a b ≤ ((r : ℝ) + 1) * c - gain / (r : ℝ) +
        congruencingGradeWeight k j * u (k - j) b (scale j) := by
  suffices hscaled : ∃ j : ℕ, 1 ≤ j ∧ j ≤ r ∧
      (r : ℝ) * u r a b ≤ (r : ℝ) * ((r : ℝ) + 1) * c - gain +
        (r : ℝ) * (congruencingGradeWeight k j * u (k - j) b (scale j)) by
    obtain ⟨j, hj, hjr, hu⟩ := hscaled
    refine ⟨j, hj, hjr, ?_⟩
    have hrpos : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r from hr)
    have hcancel := div_mul_cancel₀ gain hrpos.ne'
    apply (mul_le_mul_iff_right₀ hrpos).mp
    linarith only [hu, hcancel]
  induction r using Nat.strong_induction_on generalizing a with
  | ind r ih =>
    by_cases h1 : r = 1
    · subst h1
      have hb : a ≤ k * b := by
        simpa [Nat.sub_add_cancel hrk.le] using hgrade
      exact ⟨1, le_rfl, le_rfl, by simpa [one_add_one_eq_two] using base a ha hb⟩
    · have hr2 : 2 ≤ r := by omega
      have hrpred : r - 1 < r := by omega
      obtain ⟨hsa, hsgrade⟩ := hscale r hr2 hrk
      obtain ⟨j, hj, hjr, hprev⟩ :=
        ih (r - 1) hrpred (scale r) (by omega) (hrpred.trans hrk) hsa hsgrade
      rw [Nat.cast_sub hr] at hprev
      norm_num only [Nat.cast_one] at hprev
      have hnext := next r a hr2 hrk ha hgrade
      have hrnonneg : 0 ≤ (r : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hr)
      have hcost := mul_nonneg (show 0 ≤ (r : ℝ) by positivity) hc
      by_cases hmax : congruencingGradeWeight k r * u (k - r) b (scale r) ≤
          congruencingGradeWeight k j * u (k - j) b (scale j)
      · refine ⟨j, hj, by omega, ?_⟩
        linarith only [hprev, hnext, hcost, hmax]
      · have hscaled := mul_le_mul_of_nonneg_left (le_of_not_ge hmax) hrnonneg
        refine ⟨r, hr, le_rfl, ?_⟩
        linarith only [hprev, hnext, hcost, hscaled]

end GoldbachVMVT

