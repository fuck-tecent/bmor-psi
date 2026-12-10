import Mathlib

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C1.MinContr.Num.
Source SHA256 3db0780148054cab6582e9071553eb18cdb2792773eef1d37e5cec9dfb899f7a; Git blob f33f36c3d88acc91dd9f974fc9c6f6df85bfa7a8.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-! H-C1, MinContrShift: numerical lemmas (real-variable inequalities in `L = log x`) used in the
assembly of Proposition 5.5 at the shift.  Partly forked from
KcTargetThm26BilinearV2/Minor/Contr.lean (`R_le`, `lam_sum_le`, `rpow_of_le_log`). -/

namespace KcThm26.CM.KSC

noncomputable section

theorem R_leS {ϱ L : ℝ} (hL : 1 ≤ L) (hϱ : 0 ≤ ϱ) :
    (((2 ^ ⌊ϱ * Real.log L / Real.log 2⌋₊ : ℕ) : ℝ)) ≤ L ^ ϱ := by
  have hp : 0 < L := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : 0 ≤ ϱ * Real.log L / Real.log 2 :=
    div_nonneg (mul_nonneg hϱ (Real.log_nonneg hL)) hl2.le
  push_cast
  calc (2 : ℝ) ^ ⌊ϱ * Real.log L / Real.log 2⌋₊
      = (2 : ℝ) ^ ((⌊ϱ * Real.log L / Real.log 2⌋₊ : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (2 : ℝ) ^ (ϱ * Real.log L / Real.log 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le ht)
    _ = L ^ ϱ := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hp]
      congr 1
      field_simp

theorem rpow_of_le_logS {L B x : ℝ} (hL : 0 < L) (hx : B * Real.log L ≤ x) (c : ℝ) (hc : 0 < c) :
    Real.exp (-x / c) ≤ L ^ (-B / c) := by
  rw [Real.rpow_def_of_pos hL]
  apply Real.exp_le_exp.mpr
  have : -x / c ≤ -(B * Real.log L) / c := div_le_div_of_nonneg_right (by linarith) hc.le
  calc -x / c ≤ -(B * Real.log L) / c := this
    _ = Real.log L * (-B / c) := by ring

/-- Facts on an admissible family: the first scale is large, the scales grow by a factor 7,
and their sum is at most twice the last one. -/
theorem fam_facts {k : ℕ} {lam : ℕ → ℝ} (hk : 1 ≤ k) (h40 : 40 ≤ lam 1)
    (h7 : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) :
    (∀ i, 1 ≤ i → i ≤ k → lam 1 ≤ lam i) ∧
    (∀ a b, 1 ≤ a → a < b → b ≤ k → 7 * lam a ≤ lam b) ∧
    ∑ j ∈ Finset.range k, lam (j + 1) ≤ 2 * lam k := by
  have hmono : ∀ i, 1 ≤ i → i ≤ k → lam 1 ≤ lam i := by
    intro i hi hik
    induction i with
    | zero => omega
    | succ i ih =>
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · simp
      · have h1 := ih hpos (by omega)
        have h2 := h7 i hpos (by omega)
        linarith
  have hseven : ∀ d a, 1 ≤ a → a + d + 1 ≤ k → 7 * lam a ≤ lam (a + d + 1) := by
    intro d
    induction d with
    | zero => intro a ha hk'; simpa using h7 a ha (by omega)
    | succ d ih =>
      intro a ha hk'
      have h1 := ih a ha (by omega)
      have h2 := h7 (a + d + 1) (by omega) (by omega)
      have h3 := hmono (a + d + 1) (by omega) (by omega)
      have : a + (d + 1) + 1 = a + d + 1 + 1 := by ring
      rw [this]
      linarith
  refine ⟨hmono, ?_, ?_⟩
  · intro a b ha hab hbk
    obtain ⟨d, rfl⟩ : ∃ d, b = a + d + 1 := ⟨b - a - 1, by omega⟩
    exact hseven d a ha hbk
  · have key : ∀ n, 1 ≤ n → n ≤ k → ∑ i ∈ Finset.range n, lam (i + 1) ≤ 2 * lam n := by
      intro n hn hnk
      induction n with
      | zero => omega
      | succ n ih =>
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · simp only [zero_add, Finset.range_one, Finset.sum_singleton]
          linarith
        · have ih' := ih hpos (by omega)
          have h7' := h7 n hpos (by omega)
          have hnn := hmono n hpos (by omega)
          rw [Finset.sum_range_succ]
          linarith
    exact key k hk le_rfl

/-- The unlinked step is absorbed: `C (L^(-A) + Y^(-1/10)) (log Y + 1) ≤ L^(-E)/3`. -/
theorem absorb_unlS {L Y Cu A E t : ℝ} (hL : 2 ≤ L) (hCu : 0 < Cu) (hA : t + 1 ≤ A) (hA0 : 0 ≤ A)
    (hYlo : L ^ (10 * A) ≤ Y) (hlog : Real.log Y + 1 ≤ L) (hK : 6 * Cu ≤ L ^ (t - E)) :
    Cu * (1 / L ^ A + Y ^ (-(1 : ℝ) / 10)) * (Real.log Y + 1) ≤ L ^ (-E) / 3 := by
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hdec := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hLpos _) hYlo
    (by norm_num : -(1 : ℝ) / 10 ≤ 0)
  rw [← Real.rpow_mul hLpos.le, show 10 * A * (-(1 : ℝ) / 10) = -A by ring] at hdec
  have hinv : 1 / L ^ A = L ^ (-A) := by rw [Real.rpow_neg hLpos.le, one_div]
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.rpow_pos_of_pos hLpos _) hYlo
  have hlogY : 0 ≤ Real.log Y + 1 := by
    have : 1 ≤ L ^ (10 * A) := Real.one_le_rpow hL1 (by linarith)
    linarith [Real.log_nonneg (le_trans this hYlo)]
  rw [hinv]
  have hpos : 0 ≤ L ^ (-A) := (Real.rpow_pos_of_pos hLpos _).le
  calc Cu * (L ^ (-A) + Y ^ (-(1 : ℝ) / 10)) * (Real.log Y + 1)
      ≤ Cu * (L ^ (-A) + L ^ (-A)) * L := by
        apply mul_le_mul _ hlog hlogY (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith) hCu.le
    _ = 2 * Cu * (L ^ (-A) * L) := by ring
    _ ≤ 2 * Cu * L ^ (-t) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc L ^ (-A) * L = L ^ (-A + 1) := by rw [Real.rpow_add hLpos, Real.rpow_one]
          _ ≤ L ^ (-t) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    _ ≤ L ^ (t - E) / 3 * L ^ (-t) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hLpos _).le
        linarith
    _ = L ^ (-E) / 3 := by
        rw [div_mul_eq_mul_div, ← Real.rpow_add hLpos]
        ring_nf

theorem pow_nat_le_rpow {L ms : ℝ} (hm0 : 0 ≤ ms) (hm1 : ms + 1 ≤ L) (k : ℕ) :
    (ms + 1) ^ k ≤ L ^ (k : ℝ) := by
  rw [Real.rpow_natCast]
  exact pow_le_pow_left₀ (by linarith) hm1 k

/-- The raw saving of one step. -/
theorem raw_numS {L ms sl fs B t ϱ ιk : ℝ} {k : ℕ} (hL : 1 ≤ L)
    (hm : ms ≤ 2 * k * L ^ ϱ) (hm0 : 0 ≤ ms) (hm1 : ms + 1 ≤ L) (hsl : L ^ ιk ≤ sl)
    (hexp : ϱ - ιk ≤ -2 * t) (hfs : B * Real.log L ≤ fs) (hB : (k : ℝ) - B / 4 ≤ -2 * t) :
    ms / sl + 100 * (ms + 1) ^ k * Real.exp (-fs / 4) ≤ (2 * k + 100) * L ^ (-2 * t) := by
  have hLpos : 0 < L := by linarith
  have hp : 0 < L ^ ιk := Real.rpow_pos_of_pos hLpos _
  have h1 : ms / sl ≤ 2 * k * L ^ (-2 * t) := by
    calc ms / sl ≤ ms / L ^ ιk := div_le_div_of_nonneg_left hm0 hp hsl
      _ ≤ 2 * k * L ^ ϱ / L ^ ιk := div_le_div_of_nonneg_right hm hp.le
      _ = 2 * k * L ^ (ϱ - ιk) := by rw [Real.rpow_sub hLpos]; ring
      _ ≤ 2 * k * L ^ (-2 * t) := by
          apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hexp)
          positivity
  have h2 : 100 * (ms + 1) ^ k * Real.exp (-fs / 4) ≤ 100 * L ^ (-2 * t) := by
    have e1 := pow_nat_le_rpow hm0 hm1 k
    have e2 := rpow_of_le_logS hLpos hfs 4 (by norm_num)
    calc 100 * (ms + 1) ^ k * Real.exp (-fs / 4) ≤ 100 * L ^ (k : ℝ) * L ^ (-B / 4) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left e1 (by norm_num)) e2 (Real.exp_pos _).le
          positivity
      _ = 100 * L ^ ((k : ℝ) - B / 4) := by
          rw [mul_assoc, ← Real.rpow_add hLpos]; ring_nf
      _ ≤ 100 * L ^ (-2 * t) := by
          apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hB)
          norm_num
  have : (2 * (k : ℝ) + 100) * L ^ (-2 * t) = 2 * k * L ^ (-2 * t) + 100 * L ^ (-2 * t) := by ring
  rw [this]
  linarith

/-- The major-arc saving of one step. -/
theorem maj_numS {L Y fs A B t K2 ms : ℝ} {k : ℕ} (hL : 1 ≤ L) (hK2 : 0 ≤ K2) (hA0 : 0 ≤ A)
    (hm0 : 0 ≤ ms) (hm1 : ms + 1 ≤ L) (hfs : B * Real.log L ≤ fs)
    (hY : L ^ (B - 1) ≤ Y) (hB : 6 * A + 2 * k - (B - 1) / 5 ≤ -2 * t) (hB1 : 1 ≤ B) :
    (K2 * (L ^ A) ^ 3 * (ms + 1) ^ k * (2 * Real.exp (-fs) + Y ^ (-(1 : ℝ) / 5))) *
      (K2 * (L ^ A) ^ 3 * (ms + 1) ^ k) ≤ 3 * K2 ^ 2 * L ^ (-2 * t) := by
  have hLpos : 0 < L := by linarith
  have hQ : K2 * (L ^ A) ^ 3 * (ms + 1) ^ k ≤ K2 * L ^ (3 * A + k) := by
    have e1 : (L ^ A) ^ 3 = L ^ (3 * A) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; push_cast; ring_nf
    rw [e1, Real.rpow_add hLpos, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_nat_le_rpow hm0 hm1 k)
      (mul_nonneg hK2 (Real.rpow_pos_of_pos hLpos _).le)
  have hQ0 : 0 ≤ K2 * (L ^ A) ^ 3 * (ms + 1) ^ k := by
    have := (Real.rpow_pos_of_pos hLpos A).le
    positivity
  have hmaj : 2 * Real.exp (-fs) + Y ^ (-(1 : ℝ) / 5) ≤ 3 * L ^ (-(B - 1) / 5) := by
    have e1 := rpow_of_le_logS hLpos hfs 1 one_pos
    rw [div_one, div_one] at e1
    have e2 : L ^ (-B) ≤ L ^ (-(B - 1) / 5) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
    have e3 : Y ^ (-(1 : ℝ) / 5) ≤ L ^ (-(B - 1) / 5) := by
      have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hLpos _) hY
        (by norm_num : -(1 : ℝ) / 5 ≤ 0)
      rw [← Real.rpow_mul hLpos.le] at h
      convert h using 2
      ring
    linarith
  have hmaj0 : 0 ≤ 2 * Real.exp (-fs) + Y ^ (-(1 : ℝ) / 5) := by
    have : 0 ≤ Y := le_trans (Real.rpow_pos_of_pos hLpos _).le hY
    positivity
  calc (K2 * (L ^ A) ^ 3 * (ms + 1) ^ k * (2 * Real.exp (-fs) + Y ^ (-(1 : ℝ) / 5))) *
        (K2 * (L ^ A) ^ 3 * (ms + 1) ^ k)
      ≤ (K2 * L ^ (3 * A + k) * (3 * L ^ (-(B - 1) / 5))) * (K2 * L ^ (3 * A + k)) := by
        apply mul_le_mul (mul_le_mul hQ hmaj hmaj0 (by positivity)) hQ hQ0
        have := (Real.rpow_pos_of_pos hLpos (-(B - 1) / 5)).le
        positivity
    _ = 3 * K2 ^ 2 * (L ^ (3 * A + k) * L ^ (3 * A + k) * L ^ (-(B - 1) / 5)) := by ring
    _ = 3 * K2 ^ 2 * L ^ (6 * A + 2 * k - (B - 1) / 5) := by
        rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
        congr 2
        ring
    _ ≤ 3 * K2 ^ 2 * L ^ (-2 * t) := by
        apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hB)
        positivity

/-- Final absorption: a bound `X ≤ (K₁/36) L^(-2t)` with `K₁ ≤ L^(t-E)` gives `X ≤ (L^(-E)/6)²`. -/
theorem fin_numS {L X E t K1 : ℝ} (hL : 1 ≤ L) (hX : X ≤ K1 / 36 * L ^ (-2 * t))
    (hK1 : K1 ≤ L ^ (t - E)) (hK1a : 1 ≤ K1) : X ≤ (L ^ (-E) / 6) ^ 2 := by
  have hLp : 0 < L := by linarith
  have h2g : K1 ≤ L ^ (t - E) * L ^ (t - E) := by nlinarith
  have e : (L ^ (-E) / 6) ^ 2 = L ^ (t - E) * L ^ (t - E) / 36 * L ^ (-2 * t) := by
    rw [← Real.rpow_add hLp, div_mul_eq_mul_div, ← Real.rpow_add hLp, div_pow, sq,
      ← Real.rpow_add hLp]
    congr 2 <;> ring
  rw [e]
  refine hX.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hLp _).le)
  linarith

end

end KcThm26.CM.KSC

end SourcePart001

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.F.Lem41A.
Source SHA256 28f6be20a5d46ca1bc8e9f0a4c1f78820d04843910268c5ca29342a6ba96735f; Git blob 267ec2f7fb2324bed6793fa3cfe28376e7857119.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart002

/-! Lemma 4.1, part A: generic one-dimensional tools.
* `Bd f n A a t`: the derivatives of order `i ≤ n` of `f` at `t` are at most `A a^i`; it is stable
  under products (Leibniz) and composition (Faa di Bruno, `norm_iteratedFDeriv_comp_le`).
* derivatives of `c₁ exp (a₁ t + b₁) + c₂ exp (a₂ t + b₂)` and of `u ↦ exp (i u)`;
* the decay of the Fourier transform of a smooth function supported in an interval,
  from `Real.one_add_pow_mul_norm_fourier_le`. -/

namespace KcShiftTII.L41

open Complex MeasureTheory

theorem nat_le_smooth (n : ℕ) : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact_mod_cast le_top

/-- Derivative bounds at a point. -/
def Bd (f : ℝ → ℂ) (n : ℕ) (A a t : ℝ) : Prop :=
  ∀ i, i ≤ n → ‖iteratedFDeriv ℝ i f t‖ ≤ A * a ^ i

theorem Bd.mul {f g : ℝ → ℂ} {n : ℕ} {A a B b t : ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (h1 : Bd f n A a t) (h2 : Bd g n B b t) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Bd (fun x => f x * g x) n (A * B) (a + b) t := by
  intro i hi
  refine le_trans (norm_iteratedFDeriv_mul_le hf hg t (nat_le_smooth i)) ?_
  calc ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j f t‖ *
        ‖iteratedFDeriv ℝ (i - j) g t‖
      ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (A * a ^ j) * (B * b ^ (i - j)) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Finset.mem_range] at hj
        have e1 := h1 j (by omega)
        have e2 := h2 (i - j) (by omega)
        have c0 : (0 : ℝ) ≤ (i.choose j : ℝ) := by positivity
        apply mul_le_mul (mul_le_mul_of_nonneg_left e1 c0) e2 (norm_nonneg _)
        positivity
    _ = A * B * (a + b) ^ i := by
        rw [add_pow, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring

theorem Bd.comp {g : ℝ → ℂ} {f : ℝ → ℝ} {n : ℕ} {C D t : ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hn : n ≤ 8)
    (hC : ∀ i, i ≤ n → ‖iteratedFDeriv ℝ i g (f t)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f t‖ ≤ D ^ i) (hC0 : 0 ≤ C) (hD0 : 0 ≤ D) :
    Bd (g ∘ f) n ((Nat.factorial 8 : ℝ) * C) D t := by
  intro i hi
  have h := norm_iteratedFDeriv_comp_le hg hf (nat_le_smooth i) t
    (fun j hj => hC j (le_trans hj hi)) (fun j hj1 hj2 => hD j hj1 (le_trans hj2 hi))
  refine le_trans h ?_
  have hfac : ((Nat.factorial i : ℕ) : ℝ) ≤ (Nat.factorial 8 : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hDi : 0 ≤ D ^ i := pow_nonneg hD0 i
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac hC0) hDi

/-- Derivatives of a combination of two exponentials. -/
theorem iteratedDeriv_exp2 (c₁ a₁ b₁ c₂ a₂ b₂ : ℝ) (n : ℕ) :
    iteratedDeriv n (fun t => c₁ * Real.exp (a₁ * t + b₁) + c₂ * Real.exp (a₂ * t + b₂)) =
      fun t => c₁ * a₁ ^ n * Real.exp (a₁ * t + b₁) + c₂ * a₂ ^ n * Real.exp (a₂ * t + b₂) := by
  induction n with
  | zero => ext t; simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    ext t
    have h1 : HasDerivAt (fun t => a₁ * t + b₁) a₁ t := by
      simpa using ((hasDerivAt_id t).const_mul a₁).add_const b₁
    have h2 : HasDerivAt (fun t => a₂ * t + b₂) a₂ t := by
      simpa using ((hasDerivAt_id t).const_mul a₂).add_const b₂
    have h := ((h1.exp).const_mul (c₁ * a₁ ^ n)).add ((h2.exp).const_mul (c₂ * a₂ ^ n))
    convert h.deriv using 1
    ring

theorem contDiff_exp2 (c₁ a₁ b₁ c₂ a₂ b₂ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun t => c₁ * Real.exp (a₁ * t + b₁) + c₂ * Real.exp (a₂ * t + b₂)) := by
  fun_prop

/-- The bound for the derivatives of a combination of two exponentials with `|a_j| ≤ 1`. -/
theorem norm_iteratedFDeriv_exp2_le (c₁ a₁ b₁ c₂ a₂ b₂ : ℝ) (ha₁ : |a₁| ≤ 1) (ha₂ : |a₂| ≤ 1)
    (n : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ n
        (fun t => c₁ * Real.exp (a₁ * t + b₁) + c₂ * Real.exp (a₂ * t + b₂)) t‖ ≤
      |c₁| * Real.exp (a₁ * t + b₁) + |c₂| * Real.exp (a₂ * t + b₂) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_exp2, Real.norm_eq_abs]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.exp_pos _)]
  have p1 : |a₁| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg _) ha₁
  have p2 : |a₂| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg _) ha₂
  have e1 := Real.exp_pos (a₁ * t + b₁)
  have e2 := Real.exp_pos (a₂ * t + b₂)
  have q1 : |c₁| * |a₁| ^ n * Real.exp (a₁ * t + b₁) ≤ |c₁| * Real.exp (a₁ * t + b₁) := by
    have := mul_le_mul_of_nonneg_left p1 (abs_nonneg c₁)
    nlinarith
  have q2 : |c₂| * |a₂| ^ n * Real.exp (a₂ * t + b₂) ≤ |c₂| * Real.exp (a₂ * t + b₂) := by
    have := mul_le_mul_of_nonneg_left p2 (abs_nonneg c₂)
    nlinarith
  linarith

/-- `u ↦ exp (i u)`. -/
theorem iteratedDeriv_expI (n : ℕ) :
    iteratedDeriv n (fun u : ℝ => Complex.exp (I * (u : ℂ))) =
      fun u : ℝ => I ^ n * Complex.exp (I * (u : ℂ)) := by
  induction n with
  | zero => ext u; simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    ext u
    have h1 : HasDerivAt (fun u : ℝ => I * (u : ℂ)) I u := by
      simpa using (hasDerivAt_id u).ofReal_comp.const_mul I
    have h := (h1.cexp).const_mul (I ^ n)
    rw [h.deriv]
    ring

theorem contDiff_expI : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => Complex.exp (I * (u : ℂ))) :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

theorem norm_iteratedFDeriv_expI (n : ℕ) (u : ℝ) :
    ‖iteratedFDeriv ℝ n (fun u : ℝ => Complex.exp (I * (u : ℂ))) u‖ = 1 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_expI, norm_mul, norm_pow,
    Complex.norm_I, one_pow, one_mul, Complex.norm_exp]
  simp

/-- The real-valued smooth functions with bounded derivatives, cast to `ℂ`. -/
theorem norm_iteratedFDeriv_ofReal (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℕ) (u : ℝ) :
    ‖iteratedFDeriv ℝ n (fun u => ((f u : ℝ) : ℂ)) u‖ = ‖iteratedFDeriv ℝ n f u‖ := by
  have h := LinearIsometry.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (x := u) (f := f) ofRealLI
    (hf.contDiffAt) (nat_le_smooth n)
  exact h

/-- Integral of a function supported in `[lo, hi]` and bounded by `c`. -/
theorem integral_norm_le_of_supp (g : ℝ → ℂ) (lo hi c : ℝ) (hlh : lo ≤ hi)
    (hs : ∀ t, g t ≠ 0 → lo ≤ t ∧ t ≤ hi) (hc : ∀ t, ‖g t‖ ≤ c) :
    ∫ t, ‖g t‖ ≤ c * (hi - lo) := by
  have h0 : ∀ t, t ∉ Set.Icc lo hi → ‖g t‖ = 0 := by
    intro t ht
    by_contra h
    exact ht (hs t (fun h' => h (by rw [h', norm_zero])))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc lo hi)
    (f := fun t => ‖g t‖) (C := c) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    (fun t _ => by rw [norm_norm]; exact hc t)
  rw [Real.volume_real_Icc_of_le hlh] at h1
  exact le_trans (le_abs_self _) (by rw [← Real.norm_eq_abs]; exact h1)

/-- Fourier decay of a smooth function supported in `[lo, hi]`, bounded by `1`, with eighth
derivative bounded by `B`. -/
theorem fourier_decay (φ : ℝ → ℂ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (lo hi : ℝ) (hlh : lo ≤ hi)
    (hs : ∀ t, φ t ≠ 0 → lo ≤ t ∧ t ≤ hi) (h0 : ∀ t, ‖φ t‖ ≤ 1) (B : ℝ)
    (h8 : ∀ t, ‖iteratedDeriv 8 φ t‖ ≤ B) (u : ℝ) :
    (1 + |u| ^ 8) * ‖FourierTransform.fourier φ u‖ ≤
      (hi - lo) * (1 + ((2 * Real.pi) ^ 8)⁻¹ * B) := by
  have hsub : tsupport φ ⊆ Set.Icc lo hi := closure_minimal (fun y hy => hs y hy) isClosed_Icc
  have hcs : HasCompactSupport φ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport φ) hsub
  have hsupk : ∀ k : ℕ, Function.support (iteratedDeriv k φ) ⊆ tsupport φ := by
    intro k t ht
    apply support_iteratedFDeriv_subset (𝕜 := ℝ) k
    intro h2
    apply ht
    show iteratedDeriv k φ t = 0
    rw [← norm_eq_zero, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, h2, norm_zero]
  have hint : ∀ k ≤ 8, Integrable (iteratedDeriv k φ) := by
    intro k _
    apply Continuous.integrable_of_hasCompactSupport
    · exact hφ.continuous_iteratedDeriv k (nat_le_smooth k)
    · exact hcs.of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (hsupk k) (isClosed_tsupport φ))
  have h := Real.one_add_pow_mul_norm_fourier_le (hφ.of_le (nat_le_smooth 8)) hint u
  refine le_trans h ?_
  have i1 := integral_norm_le_of_supp φ lo hi 1 hlh hs h0
  have hs8 : ∀ t, iteratedDeriv 8 φ t ≠ 0 → lo ≤ t ∧ t ≤ hi := by
    intro t ht
    have h1 : iteratedFDeriv ℝ 8 φ t ≠ 0 := by
      intro h2
      apply ht
      rw [← norm_eq_zero, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, h2, norm_zero]
    have h2 : t ∈ tsupport φ := support_iteratedFDeriv_subset 8 h1
    have h3 : tsupport φ ⊆ Set.Icc lo hi := by
      apply closure_minimal _ isClosed_Icc
      intro y hy
      exact hs y hy
    exact h3 h2
  have i2 := integral_norm_le_of_supp (iteratedDeriv 8 φ) lo hi B hlh hs8 h8
  have hpi : 0 < ((2 * Real.pi) ^ 8)⁻¹ := by positivity
  have := mul_le_mul_of_nonneg_left i2 hpi.le
  nlinarith

end KcShiftTII.L41

end SourcePart002

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.F.PerronErr.
Source SHA256 2a840c9d8ddefe7d8d90744c98393b712ecf99d5897f8fc4a488ac3c0a68eae0; Git blob 587efbf8a3dc2d889d7f3a6a72143b767d9e591e.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart003

/-! The error term of the truncated Perron formula in the proof of Corollary 6.2 (paper p. 36),
done by counting in progressions instead of divisor moments: for fixed `a` and `m` prime to `a`
the `n` with `a ∣ m n - N` and `m n` in a window of length `ℓ` number at most `ℓ/(m a) + 1`.
Windows of relative width `T^(-1/2)` around the endpoints carry the uniform bound `Λ₀` of the
truncated kernel; elsewhere the kernel error is at most `T^(-1/2)`. -/

namespace KcShiftTII.F

open Finset

/-- A set of naturals in `[A, A + ℓ]` with differences divisible by `r` has at most `ℓ/r + 1`
elements. -/
theorem card_le_of_dvd_sub (S : Finset ℕ) (r : ℕ) (hr : 0 < r) (A ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (hS : ∀ n ∈ S, A ≤ (n : ℝ) ∧ (n : ℝ) ≤ A + ℓ)
    (hd : ∀ n ∈ S, ∀ n' ∈ S, (r : ℤ) ∣ (n : ℤ) - (n' : ℤ)) :
    (S.card : ℝ) ≤ ℓ / r + 1 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  rcases S.eq_empty_or_nonempty with h | hne
  · rw [h, Finset.card_empty, Nat.cast_zero]; positivity
  set n₀ := S.min' hne with hn₀
  have hn₀S : n₀ ∈ S := S.min'_mem hne
  have hle : ∀ n ∈ S, n₀ ≤ n := fun n hn => S.min'_le n hn
  have hdvd : ∀ n ∈ S, r ∣ n - n₀ := by
    intro n hn
    have e : ((n - n₀ : ℕ) : ℤ) = (n : ℤ) - n₀ := Nat.cast_sub (hle n hn)
    have h1 : (r : ℤ) ∣ ((n - n₀ : ℕ) : ℤ) := by rw [e]; exact hd n hn n₀ hn₀S
    exact Int.natCast_dvd_natCast.mp h1
  have hmap : ∀ n ∈ S, (n - n₀) / r ∈ Finset.range (⌊ℓ / r⌋₊ + 1) := by
    intro n hn
    rw [Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.le_floor
    have h1 : ((n - n₀ : ℕ) : ℝ) ≤ ℓ := by
      rw [Nat.cast_sub (hle n hn)]
      have := (hS n hn).2; have := (hS n₀ hn₀S).1; linarith
    calc (((n - n₀) / r : ℕ) : ℝ) ≤ ((n - n₀ : ℕ) : ℝ) / r := Nat.cast_div_le
      _ ≤ ℓ / r := by gcongr
  have hinj : Set.InjOn (fun n => (n - n₀) / r) S := by
    intro n hn n' hn' h
    simp only at h
    have e1 := Nat.div_mul_cancel (hdvd n hn)
    have e2 := Nat.div_mul_cancel (hdvd n' hn')
    have : n - n₀ = n' - n₀ := by rw [← e1, ← e2, h]
    have := hle n hn; have := hle n' hn'
    omega
  have hc := Finset.card_le_card_of_injOn _ (fun n hn => hmap n hn) hinj
  rw [Finset.card_range] at hc
  have hfl := Nat.floor_le (div_nonneg hℓ hr'.le)
  calc (S.card : ℝ) ≤ ((⌊ℓ / r⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hc
    _ ≤ ℓ / r + 1 := by push_cast; linarith

/-- The `n` with `a ∣ m n - N` and `m n` in `[Y, Y + ℓ]`, for `m` prime to `a`. -/
theorem card_window_le (m a' : ℕ) (hm : 0 < m) (ha : 0 < a') (hcop : Nat.Coprime m a') (N : ℤ)
    (S : Finset ℕ) (Y ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (hS : ∀ n ∈ S, (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N ∧ Y ≤ ((m * n : ℕ) : ℝ) ∧
      ((m * n : ℕ) : ℝ) ≤ Y + ℓ) :
    (S.card : ℝ) ≤ ℓ / ((m : ℝ) * a') + 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h := card_le_of_dvd_sub S a' ha (Y / m) (ℓ / m) (by positivity) ?_ ?_
  · rw [div_div] at h; exact h
  · intro n hn
    obtain ⟨-, h1, h2⟩ := hS n hn
    push_cast at h1 h2
    constructor
    · rw [div_le_iff₀ hm']; linarith
    · rw [← add_div, le_div_iff₀ hm']; linarith
  · intro n hn n' hn'
    have d1 := (hS n hn).1
    have d2 := (hS n' hn').1
    have h3 : (a' : ℤ) ∣ ((n : ℤ) - n') * (m : ℤ) := by
      have := dvd_sub d1 d2
      push_cast at this
      convert this using 1; ring
    have hc : IsCoprime (a' : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
    exact hc.dvd_of_dvd_mul_right h3

/-- `|log (y/γ)| < δ₀ ≤ 1/2` gives `γ (1 - δ₀) ≤ y ≤ γ (1 + 2 δ₀)`. -/
theorem window_of_log_lt {y γ δ₀ : ℝ} (hy : 0 < y) (hγ : 0 < γ) (hδ : 0 < δ₀) (hδ2 : δ₀ ≤ 1 / 2)
    (h : |Real.log (y / γ)| < δ₀) : γ * (1 - δ₀) ≤ y ∧ y ≤ γ * (1 + 2 * δ₀) := by
  rw [abs_lt] at h
  have hyγ : 0 < y / γ := div_pos hy hγ
  constructor
  · have h1 : Real.exp (-δ₀) < y / γ := by
      rw [← Real.exp_log hyγ]; exact Real.exp_lt_exp.mpr h.1
    have h2 : 1 - δ₀ ≤ Real.exp (-δ₀) := by linarith [Real.add_one_le_exp (-δ₀)]
    have h3 := lt_of_le_of_lt h2 h1
    rw [lt_div_iff₀ hγ] at h3; linarith
  · have h1 : y / γ < Real.exp δ₀ := by
      rw [← Real.exp_log hyγ]; exact Real.exp_lt_exp.mpr h.2
    have h2 : Real.exp δ₀ ≤ 1 + 2 * δ₀ := by
      have h4 := Real.exp_bound_div_one_sub_of_interval' hδ (by linarith)
      have h3 : 1 / (1 - δ₀) ≤ 1 + 2 * δ₀ := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    have h3 := lt_of_lt_of_le h1 h2
    rw [div_lt_iff₀ hγ] at h3; linarith

/-- The truncation error: at most `T^(-1/2)` away from the endpoints, at most `Λ₀` near them. -/
theorem min_le_split {T Λ₀ : ℝ} (hT : 4 ≤ T) (hΛ : 0 ≤ Λ₀) (y α β : ℝ) :
    min Λ₀ (1 / (Real.pi * T * |Real.log (y / α)|) + 1 / (Real.pi * T * |Real.log (y / β)|)) ≤
      1 / Real.sqrt T + ((if |Real.log (y / α)| < 1 / Real.sqrt T then Λ₀ else 0) +
        (if |Real.log (y / β)| < 1 / Real.sqrt T then Λ₀ else 0)) := by
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.mpr (by linarith)
  have hδ : 0 < 1 / Real.sqrt T := by positivity
  have hm := min_le_left Λ₀ (1 / (Real.pi * T * |Real.log (y / α)|) +
    1 / (Real.pi * T * |Real.log (y / β)|))
  have i1 : 0 ≤ (if |Real.log (y / α)| < 1 / Real.sqrt T then Λ₀ else 0) := by
    split_ifs <;> linarith
  have i2 : 0 ≤ (if |Real.log (y / β)| < 1 / Real.sqrt T then Λ₀ else 0) := by
    split_ifs <;> linarith
  by_cases h1 : |Real.log (y / α)| < 1 / Real.sqrt T
  · rw [if_pos h1]; linarith
  by_cases h2 : |Real.log (y / β)| < 1 / Real.sqrt T
  · rw [if_pos h2]; linarith
  rw [if_neg h1, if_neg h2]
  push Not at h1 h2
  have hpi := Real.pi_gt_three
  have key : ∀ u : ℝ, 1 / Real.sqrt T ≤ |u| → 1 / (Real.pi * T * |u|) ≤ 1 / (2 * Real.sqrt T) := by
    intro u hu
    have hu0 : 0 < |u| := lt_of_lt_of_le hδ hu
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
    have h3 : 1 ≤ Real.sqrt T * |u| := by
      rw [div_le_iff₀ hsT] at hu; linarith
    calc 2 * Real.sqrt T ≤ Real.pi * Real.sqrt T * 1 := by nlinarith
      _ ≤ Real.pi * Real.sqrt T * (Real.sqrt T * |u|) := by
          apply mul_le_mul_of_nonneg_left h3; positivity
      _ = Real.pi * (Real.sqrt T * Real.sqrt T) * |u| := by ring
      _ = Real.pi * T * |u| := by rw [Real.mul_self_sqrt (by linarith)]
  have k1 := key _ h1
  have k2 := key _ h2
  have hm2 := min_le_right Λ₀ (1 / (Real.pi * T * |Real.log (y / α)|) +
    1 / (Real.pi * T * |Real.log (y / β)|))
  have : 1 / (2 * Real.sqrt T) + 1 / (2 * Real.sqrt T) = 1 / Real.sqrt T := by field_simp; ring
  linarith

/-- Counting `n` near one endpoint `γ`. -/
theorem card_near_le (M₁ M₂ m a' : ℕ) (hm : 0 < m) (hm2 : m ≤ 2 * M₁) (ha : 0 < a')
    (hcop : Nat.Coprime m a') (N : ℤ) (γ δ₀ : ℝ) (hγ : 0 < γ) (hδ : 0 < δ₀) (hδ2 : δ₀ ≤ 1 / 2) :
    ((((Finset.Ioc M₂ (2 * M₂)).filter (fun n => (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N)).filter
        (fun n => |Real.log (((m * n : ℕ) : ℝ) / γ)| < δ₀)).card : ℝ) ≤
      24 * ((M₁ : ℝ) * M₂) * δ₀ / ((m : ℝ) * a') + 1 := by
  set S := ((Finset.Ioc M₂ (2 * M₂)).filter (fun n => (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N)).filter
    (fun n => |Real.log (((m * n : ℕ) : ℝ) / γ)| < δ₀) with hS
  have hmem : ∀ n ∈ S, (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N ∧ γ * (1 - δ₀) ≤ ((m * n : ℕ) : ℝ) ∧
      ((m * n : ℕ) : ℝ) ≤ γ * (1 + 2 * δ₀) ∧ ((m * n : ℕ) : ℝ) ≤ 4 * ((M₁ : ℝ) * M₂) := by
    intro n hn
    rw [hS, Finset.mem_filter, Finset.mem_filter, Finset.mem_Ioc] at hn
    obtain ⟨⟨⟨hn1, hn2⟩, hd⟩, hl⟩ := hn
    have hmn : (0 : ℝ) < ((m * n : ℕ) : ℝ) := by
      have : 0 < m * n := Nat.mul_pos hm (by omega)
      exact_mod_cast this
    obtain ⟨w1, w2⟩ := window_of_log_lt hmn hγ hδ hδ2 hl
    refine ⟨hd, w1, w2, ?_⟩
    have : m * n ≤ (2 * M₁) * (2 * M₂) := Nat.mul_le_mul hm2 hn2
    have h' : ((m * n : ℕ) : ℝ) ≤ (((2 * M₁) * (2 * M₂) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h' ⊢; linarith
  by_cases hγX : γ * (1 - δ₀) ≤ 4 * ((M₁ : ℝ) * M₂)
  · have hγ8 : γ ≤ 8 * ((M₁ : ℝ) * M₂) := by nlinarith
    have hc := card_window_le m a' hm ha hcop N S (γ * (1 - δ₀)) (24 * ((M₁ : ℝ) * M₂) * δ₀)
      (by positivity) (fun n hn => by
        obtain ⟨d, w1, w2, -⟩ := hmem n hn
        refine ⟨d, w1, ?_⟩
        nlinarith)
    exact hc
  · have : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro n hn
      obtain ⟨-, w1, -, w4⟩ := hmem n hn
      exact hγX (le_trans w1 w4)
    rw [this, Finset.card_empty, Nat.cast_zero]; positivity

/-- The sum over `n` for fixed `a` and `m`. -/
theorem sum_n_le (M₁ M₂ m a' : ℕ) (hm : 0 < m) (hm2 : m ≤ 2 * M₁) (ha : 0 < a')
    (hcop : Nat.Coprime m a') (N : ℤ) (T Λ₀ : ℝ) (hT : 4 ≤ T) (hΛ : 0 ≤ Λ₀) (α β : ℝ)
    (hα : 0 < α) (hβ : 0 < β) :
    ∑ n ∈ Finset.Ioc M₂ (2 * M₂), (if (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N then
      min Λ₀ (1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / α)|) +
        1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / β)|)) else 0) ≤
      1 / Real.sqrt T * ((M₂ : ℝ) / a' + 1) +
        2 * Λ₀ * (24 * ((M₁ : ℝ) * M₂) * (1 / Real.sqrt T) / ((m : ℝ) * a') + 1) := by
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.mpr (by linarith)
  have hδ2 : 1 / Real.sqrt T ≤ 1 / 2 := by
    have : (2 : ℝ) ≤ Real.sqrt T := by
      rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hT
    rw [div_le_div_iff₀ hsT (by norm_num)]; linarith
  set δ₀ := 1 / Real.sqrt T with hδ₀
  have hδ : 0 < δ₀ := by positivity
  set D : ℕ → Prop := fun n => (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N with hD
  set I := Finset.Ioc M₂ (2 * M₂) with hI
  have hterm : ∀ n ∈ I, (if D n then
      min Λ₀ (1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / α)|) +
        1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / β)|)) else 0) ≤
      (if D n then δ₀ else 0) +
        ((if D n ∧ |Real.log (((m * n : ℕ) : ℝ) / α)| < δ₀ then Λ₀ else 0) +
          (if D n ∧ |Real.log (((m * n : ℕ) : ℝ) / β)| < δ₀ then Λ₀ else 0)) := by
    intro n _
    by_cases hd : D n
    · rw [if_pos hd, if_pos hd]
      have := min_le_split hT hΛ (((m * n : ℕ) : ℝ)) α β
      simp only [hd, true_and]
      exact this
    · rw [if_neg hd, if_neg hd, if_neg (fun h => hd h.1), if_neg (fun h => hd h.1)]
      simp
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have e1 : ∑ n ∈ I, (if D n then δ₀ else 0) = ((I.filter D).card : ℝ) * δ₀ := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have e2 : ∀ γ : ℝ, ∑ n ∈ I, (if D n ∧ |Real.log (((m * n : ℕ) : ℝ) / γ)| < δ₀ then Λ₀ else 0) =
      (((I.filter D).filter (fun n => |Real.log (((m * n : ℕ) : ℝ) / γ)| < δ₀)).card : ℝ) * Λ₀ := by
    intro γ
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]
  rw [e1, e2 α, e2 β]
  have c1 : ((I.filter D).card : ℝ) ≤ (M₂ : ℝ) / a' + 1 := by
    have hc := card_window_le m a' hm ha hcop N (I.filter D) ((m : ℝ) * M₂) ((m : ℝ) * M₂)
      (by positivity) (fun n hn => by
        rw [Finset.mem_filter, hI, Finset.mem_Ioc] at hn
        obtain ⟨⟨hn1, hn2⟩, hd⟩ := hn
        refine ⟨hd, ?_, ?_⟩
        · push_cast
          have : (M₂ : ℝ) ≤ n := by exact_mod_cast hn1.le
          exact mul_le_mul_of_nonneg_left this (by positivity)
        · push_cast
          have : (n : ℝ) ≤ 2 * M₂ := by exact_mod_cast hn2
          nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have : (m : ℝ) * M₂ / ((m : ℝ) * a') = M₂ / a' := by field_simp
    rw [this] at hc; exact hc
  have c2 := card_near_le M₁ M₂ m a' hm hm2 ha hcop N α δ₀ hα hδ hδ2
  have c3 := card_near_le M₁ M₂ m a' hm hm2 ha hcop N β δ₀ hβ hδ hδ2
  have p1 := mul_le_mul_of_nonneg_right c1 hδ.le
  have p2 := mul_le_mul_of_nonneg_right c2 hΛ
  have p3 := mul_le_mul_of_nonneg_right c3 hΛ
  nlinarith

/-- The sum over `m` and `n` for fixed `a`. -/
theorem sum_m_le (M₁ M₂ a b a' : ℕ) (hM₁ : 1 ≤ M₁) (ha : M₁ ≤ a) (hb : b ≤ 2 * M₁) (ha' : 0 < a')
    (N : ℤ) (R : Finset ℕ) (hR : R ⊆ Finset.Ioc M₂ (2 * M₂)) (T Λ₀ : ℝ) (hT : 4 ≤ T)
    (hΛ : 0 ≤ Λ₀) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    ∑ m ∈ Finset.Ioc a b, ∑ n ∈ R, (if Nat.Coprime m a' ∧ (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N then
      min Λ₀ (1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / α)|) +
        1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / β)|)) else 0) ≤
      ((M₁ : ℝ) * M₂) * (1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T)) / a' +
        M₁ * (1 / Real.sqrt T + 2 * Λ₀) := by
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.mpr (by linarith)
  have hM₁' : (0 : ℝ) < M₁ := by exact_mod_cast hM₁
  have ha'' : (0 : ℝ) < a' := by exact_mod_cast ha'
  set Bd : ℝ := 1 / Real.sqrt T * ((M₂ : ℝ) / a' + 1) +
    2 * Λ₀ * (24 * ((M₁ : ℝ) * M₂) * (1 / Real.sqrt T) / ((M₁ : ℝ) * a') + 1) with hBd
  have hBd0 : 0 ≤ Bd := by positivity
  have hg : ∀ m n : ℕ, 0 ≤ min Λ₀ (1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / α)|) +
        1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / β)|)) := by
    intro m n
    apply le_min hΛ
    have := Real.pi_pos
    positivity
  have hm : ∀ m ∈ Finset.Ioc a b, ∑ n ∈ R, (if Nat.Coprime m a' ∧
      (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N then
      min Λ₀ (1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / α)|) +
        1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / β)|)) else 0) ≤ Bd := by
    intro m hm
    rw [Finset.mem_Ioc] at hm
    by_cases hc : Nat.Coprime m a'
    · have e : ∀ n ∈ R, (if Nat.Coprime m a' ∧ (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N then
          min Λ₀ (1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / α)|) +
            1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / β)|)) else 0) =
          (if (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N then
          min Λ₀ (1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / α)|) +
            1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / β)|)) else 0) := by
        intro n _
        exact if_congr (and_iff_right hc) rfl rfl
      rw [Finset.sum_congr rfl e]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hR (fun n _ _ => by
        split_ifs
        · exact hg m n
        · exact le_rfl)) ?_
      refine le_trans (sum_n_le M₁ M₂ m a' (by omega) (by omega) ha' hc N T Λ₀ hT hΛ α β hα hβ) ?_
      rw [hBd]
      have hmM : (M₁ : ℝ) ≤ m := by exact_mod_cast (show M₁ ≤ m by omega)
      have : 24 * ((M₁ : ℝ) * M₂) * (1 / Real.sqrt T) / ((m : ℝ) * a') ≤
          24 * ((M₁ : ℝ) * M₂) * (1 / Real.sqrt T) / ((M₁ : ℝ) * a') := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hmM ha''.le
      nlinarith
    · rw [Finset.sum_eq_zero (fun n _ => by rw [if_neg (fun h => hc h.1)])]
      exact hBd0
  refine le_trans (Finset.sum_le_sum hm) ?_
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
  have hcard : ((b - a : ℕ) : ℝ) ≤ M₁ := by exact_mod_cast (show b - a ≤ M₁ by omega)
  refine le_trans (mul_le_mul_of_nonneg_right hcard hBd0) (le_of_eq ?_)
  rw [hBd]
  field_simp
  ring

/-- The total error of the truncation. -/
theorem err_total (M₁ M₂ a b : ℕ) (hM₁ : 1 ≤ M₁) (ha : M₁ ≤ a) (hb : b ≤ 2 * M₁) (N : ℤ)
    (R A : Finset ℕ) (hR : R ⊆ Finset.Ioc M₂ (2 * M₂)) (hA : ∀ a' ∈ A, 0 < a')
    (F : (ℕ × ℕ) × ℕ → ℂ) (W : ℝ) (hW : 0 ≤ W)
    (hF : ∀ i ∈ (Finset.Ioc a b ×ˢ R) ×ˢ A, ‖F i‖ ≤
      if Nat.Coprime i.1.1 i.2 ∧ (i.2 : ℤ) ∣ ((i.1.1 * i.1.2 : ℕ) : ℤ) - N then W else 0)
    (T Λ₀ : ℝ) (hT : 4 ≤ T) (hΛ : 0 ≤ Λ₀) (α β : ℕ → ℝ) (hα : ∀ y, 0 < α y)
    (hβ : ∀ y, 0 < β y) :
    ∑ i ∈ (Finset.Ioc a b ×ˢ R) ×ˢ A, ‖F i‖ * min Λ₀
        (1 / (Real.pi * T * |Real.log (((i.1.1 * i.1.2 : ℕ) : ℝ) / α i.2)|) +
          1 / (Real.pi * T * |Real.log (((i.1.1 * i.1.2 : ℕ) : ℝ) / β i.2)|)) ≤
      W * ∑ a' ∈ A, (((M₁ : ℝ) * M₂) * (1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T)) / a' +
        M₁ * (1 / Real.sqrt T + 2 * Λ₀)) := by
  have hg : ∀ i : (ℕ × ℕ) × ℕ, 0 ≤ min Λ₀
      (1 / (Real.pi * T * |Real.log (((i.1.1 * i.1.2 : ℕ) : ℝ) / α i.2)|) +
        1 / (Real.pi * T * |Real.log (((i.1.1 * i.1.2 : ℕ) : ℝ) / β i.2)|)) := by
    intro i
    apply le_min hΛ
    have := Real.pi_pos
    positivity
  have step1 : ∑ i ∈ (Finset.Ioc a b ×ˢ R) ×ˢ A, ‖F i‖ * min Λ₀
        (1 / (Real.pi * T * |Real.log (((i.1.1 * i.1.2 : ℕ) : ℝ) / α i.2)|) +
          1 / (Real.pi * T * |Real.log (((i.1.1 * i.1.2 : ℕ) : ℝ) / β i.2)|)) ≤
      ∑ i ∈ (Finset.Ioc a b ×ˢ R) ×ˢ A, W * (if Nat.Coprime i.1.1 i.2 ∧
        (i.2 : ℤ) ∣ ((i.1.1 * i.1.2 : ℕ) : ℤ) - N then min Λ₀
        (1 / (Real.pi * T * |Real.log (((i.1.1 * i.1.2 : ℕ) : ℝ) / α i.2)|) +
          1 / (Real.pi * T * |Real.log (((i.1.1 * i.1.2 : ℕ) : ℝ) / β i.2)|)) else 0) := by
    apply Finset.sum_le_sum
    intro i hi
    have h1 := mul_le_mul_of_nonneg_right (hF i hi) (hg i)
    refine le_trans h1 (le_of_eq ?_)
    split_ifs <;> ring
  refine le_trans step1 ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hW
  rw [Finset.sum_product, Finset.sum_product]
  calc _ = ∑ m ∈ Finset.Ioc a b, ∑ a' ∈ A, ∑ n ∈ R, (if Nat.Coprime m a' ∧
        (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N then min Λ₀
        (1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / α a')|) +
          1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / β a')|)) else 0) :=
        Finset.sum_congr rfl (fun m _ => Finset.sum_comm)
    _ = ∑ a' ∈ A, ∑ m ∈ Finset.Ioc a b, ∑ n ∈ R, (if Nat.Coprime m a' ∧
        (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N then min Λ₀
        (1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / α a')|) +
          1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / β a')|)) else 0) := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum (fun a' ha' => sum_m_le M₁ M₂ a b a' hM₁ ha hb (hA a' ha') N R hR
        T Λ₀ hT hΛ (α a') (β a') (hα a') (hβ a'))

end KcShiftTII.F

end SourcePart003

