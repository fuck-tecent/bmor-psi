import Mathlib

open MeasureTheory

private lemma integral_cexp_int (k : ℤ) :
    (∫ ϑ in (0 : ℝ)..1,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (ϑ : ℂ)))
      = if k = 0 then (1 : ℂ) else 0 := by
  rcases eq_or_ne k 0 with hk | hk
  · subst hk
    have hcongr : (∫ ϑ in (0 : ℝ)..1,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((0 : ℤ) : ℂ) * (ϑ : ℂ)))
        = ∫ _ in (0 : ℝ)..1, (1 : ℂ) := by
      apply intervalIntegral.integral_congr
      intro ϑ _
      simp
    rw [hcongr]
    simp
  · rw [ite_eq_right hk]
    have h1 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      have h2 : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
        mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      exact mul_ne_zero h2 Complex.I_ne_zero
    have hc : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) ≠ 0 :=
      mul_ne_zero h1 (by simpa using hk)
    rw [integral_exp_mul_complex hc]
    have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) = 1 := by
      have h := Complex.exp_int_mul_two_pi_mul_I k
      rwa [show (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
            = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) from by ring] at h
    simp [hexp]

private lemma eventually_log_le_mul (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in Filter.atTop, Real.log t ≤ δ * t := by
  have hδ2 : (0 : ℝ) < 2 / δ := by positivity
  filter_upwards [Filter.eventually_ge_atTop (max 1 ((2 / δ) ^ 2))] with t ht
  have ht1 : (1 : ℝ) ≤ t := le_trans (le_max_left _ _) ht
  have ht2 : (2 / δ) ^ 2 ≤ t := le_trans (le_max_right _ _) ht
  have ht0 : (0 : ℝ) < t := by linarith
  have hlog : Real.log t ≤ 2 * Real.sqrt t := by
    have h1 : Real.log t = 2 * Real.log (Real.sqrt t) := by
      rw [Real.log_sqrt (le_of_lt ht0)]
      ring
    rw [h1]
    have h2 : Real.log (Real.sqrt t) ≤ Real.sqrt t - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht0)
    have h3 : Real.sqrt t - 1 ≤ Real.sqrt t := by linarith
    linarith
  have hsqrt : 2 / δ ≤ Real.sqrt t := by
    rw [← Real.sqrt_sq (le_of_lt hδ2)]
    exact Real.sqrt_le_sqrt ht2
  have hmul : 2 ≤ δ * Real.sqrt t := by
    have hle := mul_le_mul_of_nonneg_left hsqrt (le_of_lt hδ)
    rwa [mul_div_cancel₀ (2 : ℝ) hδ.ne'] at hle
  have hfin : 2 * Real.sqrt t ≤ δ * t := by
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (le_of_lt ht0)
    have hs : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
    calc 2 * Real.sqrt t ≤ (δ * Real.sqrt t) * Real.sqrt t := by nlinarith
      _ = δ * t := by rw [mul_assoc, hsq]
  linarith

private lemma eventually_affine_log (a b c : ℝ) (_ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∀ᶠ t : ℝ in Filter.atTop, a + b * Real.log t ≤ c * t := by
  have hδ : 0 < c / (2 * b) := by positivity
  filter_upwards [eventually_log_le_mul (c / (2 * b)) hδ,
    Filter.eventually_ge_atTop (2 * a / c)] with t h1 h2
  have h3 : b * Real.log t ≤ c / 2 * t := by
    have hle := mul_le_mul_of_nonneg_left h1 (le_of_lt hb)
    have heq : b * (c / (2 * b) * t) = c / 2 * t := by
      field_simp
    linarith
  have h2' : 2 * a ≤ t * c := by
    rw [div_le_iff₀ hc] at h2
    linarith
  have h4 : a ≤ c / 2 * t := by nlinarith
  linarith

private lemma eventually_log_sq_le (A' ε : ℝ) (hA : 0 < A') (hε : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop,
      (Real.log (2 * x)) ^ 2 ≤
        x ^ ((8 : ℝ) / 33 + ε) * (Real.log x) ^ ((1 - A') / 2) := by
  have hc : 0 < (8 : ℝ) / 33 + ε := by positivity
  have hb : 0 < 2 - (1 - A') / 2 := by linarith
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have haff := eventually_affine_log (Real.log 4) (2 - (1 - A') / 2)
    ((8 : ℝ) / 33 + ε) hlog4 hb hc
  have hcomp : ∀ᶠ x : ℝ in Filter.atTop,
      Real.log 4 + (2 - (1 - A') / 2) * Real.log (Real.log x)
        ≤ ((8 : ℝ) / 33 + ε) * Real.log x :=
    Real.tendsto_log_atTop.eventually haff
  filter_upwards [hcomp, Filter.eventually_ge_atTop (2 : ℝ)] with x h1 h2
  have hx0 : (0 : ℝ) < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2x : Real.log (2 * x) ≤ 2 * Real.log x := by
    have h2' : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) h2
    have h3 : Real.log (2 * x) = Real.log 2 + Real.log x :=
      Real.log_mul (by norm_num) hx0.ne'
    linarith
  have h0x : (0 : ℝ) ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have h0L : (0 : ℝ) ≤ Real.log x := le_of_lt hL
  have hsq : (Real.log (2 * x)) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by nlinarith
  have hstep : 4 * (Real.log x) ^ 2
      ≤ x ^ ((8 : ℝ) / 33 + ε) * (Real.log x) ^ ((1 - A') / 2) := by
    have hpos1 : (0 : ℝ) < 4 * (Real.log x) ^ 2 := by positivity
    have hpos2 : (0 : ℝ) <
        x ^ ((8 : ℝ) / 33 + ε) * (Real.log x) ^ ((1 - A') / 2) := by positivity
    rw [← Real.log_le_log_iff hpos1 hpos2]
    have e1 : Real.log (4 * (Real.log x) ^ 2) = Real.log 4 + 2 * Real.log (Real.log x) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      norm_num
    have e2 : Real.log (x ^ ((8 : ℝ) / 33 + ε) * (Real.log x) ^ ((1 - A') / 2))
        = ((8 : ℝ) / 33 + ε) * Real.log x + ((1 - A') / 2) * Real.log (Real.log x) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hx0,
        Real.log_rpow hL]
    rw [e1, e2]
    linarith
  linarith

private lemma norm_exp_char (n : ℤ) (ϑ : ℝ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (ϑ : ℂ))‖ = 1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (ϑ : ℂ)
      = ↑(2 * Real.pi * (n : ℝ) * ϑ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma cexp_char_add (m n : ℤ) (ϑ : ℝ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (ϑ : ℂ))
      * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (ϑ : ℂ))
    = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m + n : ℤ) : ℂ) * (ϑ : ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma parseval_exp (c : ℤ → ℂ) (S : Finset ℤ) (hS : Function.support c ⊆ ↑S) :
    (∫ ϑ in (0 : ℝ)..1,
        ‖∑' n : ℤ, c n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (ϑ : ℂ))‖ ^ 2)
      = ∑' n : ℤ, ‖c n‖ ^ 2 := by
  have h01 : (0 : ℝ) < 1 := by norm_num
  set F : ℝ → ℂ := fun ϑ =>
    ∑ n ∈ S, c n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (ϑ : ℂ)) with hFdef
  have hfin : ∀ ϑ : ℝ,
      (∑' n : ℤ, c n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (ϑ : ℂ))) = F ϑ := by
    intro ϑ
    rw [hFdef]
    apply tsum_eq_sum'
    intro n hn
    apply hS
    rw [Function.mem_support]
    intro hc
    exact (Function.mem_support.mp hn) (by rw [hc, zero_mul])
  simp only [hfin]
  have hbound : ∀ ϑ : ℝ, ‖F ϑ‖ ≤ ∑ n ∈ S, ‖c n‖ := by
    intro ϑ
    rw [hFdef]
    calc ‖∑ n ∈ S, c n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (ϑ : ℂ))‖
        ≤ ∑ n ∈ S,
            ‖c n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (ϑ : ℂ))‖ :=
          norm_sum_le _ _
      _ = ∑ n ∈ S, ‖c n‖ := by
          apply Finset.sum_congr rfl
          intro n _
          rw [norm_mul, norm_exp_char, mul_one]
  have hcont : Continuous F := by
    rw [hFdef]
    fun_prop
  have hL2 : MemLp F 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      rw [isFiniteMeasure_restrict]
      simp
    exact MemLp.of_bound hcont.aestronglyMeasurable _ (Filter.Eventually.of_forall hbound)
  have hcoeff : ∀ i : ℤ, fourierCoeffOn h01 F i = c i := by
    intro i
    rw [fourierCoeffOn_eq_integral F i h01]
    simp only [sub_zero, div_one, one_smul]
    trans ∫ x in (0 : ℝ)..1, ∑ n ∈ S,
        c n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n - i : ℤ) : ℂ) * (x : ℂ))
    · apply intervalIntegral.integral_congr
      intro x _
      simp only []
      rw [hFdef, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      have hf : (fourier (-i)) (x : AddCircle ((1 : ℝ) - 0))
          = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-i : ℤ) : ℂ) * (x : ℂ)) := by
        rw [fourier_coe_apply]
        norm_num
      have harith : 2 * (Real.pi : ℂ) * Complex.I * ((-i : ℤ) : ℂ) * (x : ℂ)
            + 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (x : ℂ)
          = 2 * (Real.pi : ℂ) * Complex.I * ((n - i : ℤ) : ℂ) * (x : ℂ) := by
        push_cast
        ring
      rw [hf]
      calc Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-i : ℤ) : ℂ) * (x : ℂ))
            * (c n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (x : ℂ)))
          = c n * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-i : ℤ) : ℂ) * (x : ℂ))
            * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (x : ℂ))) := by ring
        _ = c n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-i : ℤ) : ℂ) * (x : ℂ)
            + 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (x : ℂ)) := by rw [Complex.exp_add]
        _ = c n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n - i : ℤ) : ℂ) * (x : ℂ)) := by
            rw [harith]
    rw [intervalIntegral.integral_finsetSum]
    · have hterm : ∀ n ∈ S,
          (∫ x in (0 : ℝ)..1,
            c n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n - i : ℤ) : ℂ) * (x : ℂ)))
          = c n * (if n - i = 0 then (1 : ℂ) else 0) := by
        intro n _
        rw [intervalIntegral.integral_const_mul, integral_cexp_int]
      rw [Finset.sum_congr rfl hterm]
      have hcollapse : ∀ n : ℤ, c n * (if n - i = 0 then (1 : ℂ) else 0)
          = (if n = i then c n else 0) := by
        intro n
        by_cases h : n = i
        · subst h
          simp
        · have h' : n - i ≠ 0 := sub_ne_zero.mpr h
          simp [h, h']
      simp only [hcollapse]
      rw [Finset.sum_ite_eq']
      by_cases hi : i ∈ S
      · rw [ite_eq_left hi]
      · rw [ite_eq_right hi]
        have hz : c i = 0 := by
          by_contra hne
          exact hi (hS (Function.mem_support.mpr hne))
        rw [hz]
    · intro n _
      exact Continuous.intervalIntegrable (by fun_prop) 0 1
  have hparse := tsum_sq_fourierCoeffOn (a := (0 : ℝ)) (b := 1) h01 hL2
  have hsum : (∑' i : ℤ, ‖c i‖ ^ 2) = ∫ x in (0 : ℝ)..1, ‖F x‖ ^ 2 := by
    have h := hparse
    rw [show (∑' i : ℤ, ‖fourierCoeffOn h01 F i‖ ^ 2) = ∑' i : ℤ, ‖c i‖ ^ 2 from by
      apply tsum_congr
      intro i
      rw [hcoeff i]] at h
    simpa using h
  exact hsum.symm

private lemma norm_exp_char_neg (n : ℤ) (ϑ : ℝ) :
    ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (ϑ : ℂ))‖ = 1 := by
  have h : -2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (ϑ : ℂ)
      = ↑(-2 * Real.pi * (n : ℝ) * ϑ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]


theorem Conjectures.Goldbach.KcOmegaMinorArcs : (by
  classical
  exact
    ∀ (A' ε : ℝ), 0 < A' → 0 < ε →
      ∃ Ustar : ℝ, 0 < Ustar ∧ ∀ U : ℝ, Ustar ≤ U →
        ∃ Vstar : ℝ, 0 < Vstar ∧ ∀ V : ℝ, Vstar ≤ V →
          ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℝ, ∀ X' : ℝ, X0 ≤ X' →
            let L' : ℝ := Real.log X'
            let f : ℤ → ℂ := fun n => if X' < (n:ℝ) ∧ (n:ℝ) ≤ 2 * X' then (ArithmeticFunction.vonMangoldt (Int.toNat n) : ℂ) else 0
            let Sf : ℝ → ℂ := fun ϑ => ∑' n : ℤ, f n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n:ℂ) * (ϑ:ℂ))
            let Mset : Set ℝ := {ϑ : ℝ | ∃ (a : ℤ) (d : ℕ), 1 ≤ d ∧ (d:ℝ) ≤ L'^U ∧ Nat.Coprime (Int.natAbs a) d ∧ |ϑ - (a:ℝ)/(d:ℝ)| ≤ L'^V / X'}
            ∀ H : ℝ, X'^((8:ℝ)/33 + ε) ≤ H →
              ∀ g : ℤ → ℂ, (Function.support g).Finite →
                let Sg : ℝ → ℂ := fun ϑ => ∑' n : ℤ, g n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n:ℂ) * (ϑ:ℂ))
                ∀ N0 N : ℤ, |(N:ℝ) - (N0:ℝ)| ≤ H →
                  ‖(∑' n : ℤ, f n * g (N - n)) - MeasureTheory.integral (MeasureTheory.volume.restrict (Mset ∩ Set.Ico 0 1)) (fun ϑ : ℝ => Sf ϑ * Sg ϑ * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N:ℂ) * (ϑ:ℂ)))‖^2 ≤ C * H * X' * L'^((1 - A')/2) * (∑' n : ℤ, ‖g n‖^2)) := by
  classical
  intro A' ε hA hε
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp (eventually_log_sq_le A' ε hA hε)
  refine ⟨1, one_pos, ?_⟩
  intro U _
  refine ⟨1, one_pos, ?_⟩
  intro V _
  refine ⟨16, by norm_num, max X1 2, ?_⟩
  intro X' hX'
  dsimp only
  have hX1' : X1 ≤ X' := le_trans (le_max_left _ _) hX'
  have hX2 : (2 : ℝ) ≤ X' := le_trans (le_max_right _ _) hX'
  have hlogin : (Real.log (2 * X')) ^ 2 ≤
      X' ^ ((8 : ℝ) / 33 + ε) * (Real.log X') ^ ((1 - A') / 2) := hX1 X' hX1'
  have hXpos : (0 : ℝ) < X' := by linarith
  have hLpos : 0 < Real.log X' := Real.log_pos (by linarith)
  intro H hH g hg N0 N hN
  let fF : ℤ → ℂ := fun n =>
    if X' < (n:ℝ) ∧ (n:ℝ) ≤ 2 * X' then (ArithmeticFunction.vonMangoldt (Int.toNat n) : ℂ) else 0
  let SfF : ℝ → ℂ := fun ϑ =>
    ∑' n : ℤ, fF n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n:ℂ) * (ϑ:ℂ))
  let Ms : Set ℝ := {ϑ : ℝ | ∃ (a : ℤ) (d : ℕ), 1 ≤ d ∧ (d:ℝ) ≤ (Real.log X')^U ∧
    Nat.Coprime (Int.natAbs a) d ∧ |ϑ - (a:ℝ)/(d:ℝ)| ≤ (Real.log X')^V / X'}
  let SgF : ℝ → ℂ := fun ϑ =>
    ∑' n : ℤ, g n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n:ℂ) * (ϑ:ℂ))
  show ‖(∑' n : ℤ, fF n * g (N - n)) -
      ∫ ϑ in (Ms ∩ Set.Ico 0 1), SfF ϑ * SgF ϑ *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N:ℂ) * (ϑ:ℂ))‖^2 ≤
    16 * H * X' * (Real.log X') ^ ((1 - A') / 2) * (∑' n : ℤ, ‖g n‖^2)
  have hsupp_f : Function.support fF ⊆ ↑(Finset.Icc 1 ⌊2 * X'⌋) := by
    intro n hn
    rw [Function.mem_support] at hn
    change (if X' < (n:ℝ) ∧ (n:ℝ) ≤ 2 * X' then
      (ArithmeticFunction.vonMangoldt (Int.toNat n) : ℂ) else 0) ≠ 0 at hn
    rw [Finset.mem_coe, Finset.mem_Icc]
    by_cases hc : X' < (n:ℝ) ∧ (n:ℝ) ≤ 2 * X'
    · rw [ite_eq_left hc] at hn
      constructor
      · have h1 : (1 : ℝ) < (n:ℝ) := by linarith [hc.1]
        have h1' : (1 : ℤ) < n := by exact_mod_cast h1
        linarith
      · exact Int.le_floor.mpr hc.2
    · rw [ite_eq_right hc] at hn
      exact absurd rfl hn
  have hsum_f : ∀ ϑ : ℝ, SfF ϑ =
      ∑ n ∈ Finset.Icc 1 ⌊2 * X'⌋, fF n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n:ℂ) * (ϑ:ℂ)) := by
    intro ϑ
    apply tsum_eq_sum'
    intro n hn
    rw [Function.mem_support] at hn
    apply hsupp_f
    rw [Function.mem_support]
    intro hc
    exact hn (by rw [hc, zero_mul])
  have hKf_eq : (∑' n : ℤ, ‖fF n‖ ^ 2) =
      ∑ n ∈ Finset.Icc 1 ⌊2 * X'⌋, ‖fF n‖ ^ 2 := by
    apply tsum_eq_sum'
    intro n hn
    rw [Function.mem_support] at hn
    apply hsupp_f
    rw [Function.mem_support]
    intro hc
    rw [hc] at hn
    simp at hn
  have hterm_f : ∀ n ∈ Finset.Icc 1 ⌊2 * X'⌋, ‖fF n‖ ^ 2 ≤ (Real.log (2 * X')) ^ 2 := by
    intro n _
    by_cases hc : X' < (n:ℝ) ∧ (n:ℝ) ≤ 2 * X'
    · have hnpos : (0:ℝ) < (n:ℝ) := by linarith [hc.1]
      have hnpos' : (0:ℤ) ≤ n := by exact_mod_cast (le_of_lt hnpos)
      have hcast : ((Int.toNat n : ℕ) : ℝ) = (n : ℝ) := by
        have h4 : ((Int.toNat n : ℕ) : ℤ) = n := Int.toNat_of_nonneg hnpos'
        exact_mod_cast h4
      have hnorm : ‖fF n‖ = ArithmeticFunction.vonMangoldt (Int.toNat n) := by
        change ‖(if X' < (n:ℝ) ∧ (n:ℝ) ≤ 2 * X' then
          (ArithmeticFunction.vonMangoldt (Int.toNat n) : ℂ) else 0)‖ = _
        rw [ite_eq_left hc, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hle : ArithmeticFunction.vonMangoldt (Int.toNat n) ≤ Real.log (2 * X') := by
        have h1 : ArithmeticFunction.vonMangoldt (Int.toNat n) ≤ Real.log ((Int.toNat n : ℕ) : ℝ) :=
          ArithmeticFunction.vonMangoldt_le_log
        have h2 : ((Int.toNat n : ℕ) : ℝ) ≤ 2 * X' := by
          rw [hcast]
          exact hc.2
        have h3 : (0:ℝ) < ((Int.toNat n : ℕ) : ℝ) := by
          rw [hcast]
          exact hnpos
        exact h1.trans (Real.log_le_log h3 h2)
      rw [hnorm]
      have h0 : 0 ≤ ArithmeticFunction.vonMangoldt (Int.toNat n) := ArithmeticFunction.vonMangoldt_nonneg
      nlinarith
    · have hz : fF n = 0 := by
        change (if X' < (n:ℝ) ∧ (n:ℝ) ≤ 2 * X' then
          (ArithmeticFunction.vonMangoldt (Int.toNat n) : ℂ) else 0) = 0
        rw [ite_eq_right hc]
      rw [hz]
      simp
      positivity
  have hKf_bound : (∑' n : ℤ, ‖fF n‖ ^ 2) ≤ 2 * X' * (Real.log (2 * X')) ^ 2 := by
    rw [hKf_eq]
    have hsum_le : ∑ n ∈ Finset.Icc 1 ⌊2 * X'⌋, ‖fF n‖ ^ 2 ≤
        ∑ n ∈ Finset.Icc 1 ⌊2 * X'⌋, (Real.log (2 * X')) ^ 2 := Finset.sum_le_sum hterm_f
    have hconst : ∑ n ∈ Finset.Icc 1 ⌊2 * X'⌋, (Real.log (2 * X')) ^ 2 =
        ((Finset.Icc 1 ⌊2 * X'⌋).card : ℝ) * (Real.log (2 * X')) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.Icc 1 ⌊2 * X'⌋).card : ℝ) ≤ 2 * X' := by
      rw [Int.card_Icc, show (⌊2 * X'⌋ + 1 - 1 : ℤ) = ⌊2 * X'⌋ from by ring]
      have h1 : (0:ℤ) ≤ ⌊2 * X'⌋ := Int.floor_nonneg.mpr (by linarith)
      have h2 : ((⌊2 * X'⌋).toNat : ℤ) = ⌊2 * X'⌋ := Int.toNat_of_nonneg h1
      have h3 : ((⌊2 * X'⌋).toNat : ℝ) = (⌊2 * X'⌋ : ℝ) := by
        exact_mod_cast h2
      rw [h3]
      exact Int.floor_le (2 * X')
    calc ∑ n ∈ Finset.Icc 1 ⌊2 * X'⌋, ‖fF n‖ ^ 2
        ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * X'⌋, (Real.log (2 * X')) ^ 2 := hsum_le
      _ = ((Finset.Icc 1 ⌊2 * X'⌋).card : ℝ) * (Real.log (2 * X')) ^ 2 := hconst
      _ ≤ 2 * X' * (Real.log (2 * X')) ^ 2 := by
          have h0 : 0 ≤ (Real.log (2 * X')) ^ 2 := sq_nonneg _
          nlinarith
  have hsupp_g : Function.support g ⊆ ↑hg.toFinset := by
    intro n hn
    exact (Set.Finite.mem_toFinset hg).mpr hn
  have hsum_g : ∀ ϑ : ℝ, SgF ϑ =
      ∑ n ∈ hg.toFinset, g n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n:ℂ) * (ϑ:ℂ)) := by
    intro ϑ
    apply tsum_eq_sum'
    intro n hn
    rw [Function.mem_support] at hn
    apply hsupp_g
    rw [Function.mem_support]
    intro hc
    exact hn (by rw [hc, zero_mul])
  have hSf_cont : Continuous SfF := by
    have heq : SfF = fun ϑ : ℝ =>
        ∑ n ∈ Finset.Icc 1 ⌊2 * X'⌋, fF n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n:ℂ) * (ϑ:ℂ)) :=
      funext hsum_f
    rw [heq]
    fun_prop
  have hSf_bound : ∀ ϑ : ℝ, ‖SfF ϑ‖ ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * X'⌋, ‖fF n‖ := by
    intro ϑ
    rw [hsum_f ϑ]
    calc ‖∑ n ∈ Finset.Icc 1 ⌊2 * X'⌋, fF n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n:ℂ) * (ϑ:ℂ))‖
        ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * X'⌋,
            ‖fF n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n:ℂ) * (ϑ:ℂ))‖ :=
          norm_sum_le _ _
      _ = ∑ n ∈ Finset.Icc 1 ⌊2 * X'⌋, ‖fF n‖ := by
          apply Finset.sum_congr rfl
          intro n _
          rw [norm_mul, norm_exp_char, mul_one]
  have hSg_cont : Continuous SgF := by
    have heq : SgF = fun ϑ : ℝ =>
        ∑ n ∈ hg.toFinset, g n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n:ℂ) * (ϑ:ℂ)) :=
      funext hsum_g
    rw [heq]
    fun_prop
  have hSg_bound : ∀ ϑ : ℝ, ‖SgF ϑ‖ ≤ ∑ n ∈ hg.toFinset, ‖g n‖ := by
    intro ϑ
    rw [hsum_g ϑ]
    calc ‖∑ n ∈ hg.toFinset, g n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n:ℂ) * (ϑ:ℂ))‖
        ≤ ∑ n ∈ hg.toFinset,
            ‖g n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n:ℂ) * (ϑ:ℂ))‖ :=
          norm_sum_le _ _
      _ = ∑ n ∈ hg.toFinset, ‖g n‖ := by
          apply Finset.sum_congr rfl
          intro n _
          rw [norm_mul, norm_exp_char, mul_one]
  have hKg_eq : (∑' n : ℤ, ‖g n‖ ^ 2) = ∑ n ∈ hg.toFinset, ‖g n‖ ^ 2 := by
    apply tsum_eq_sum'
    intro n hn
    rw [Function.mem_support] at hn
    apply hsupp_g
    rw [Function.mem_support]
    intro hc
    rw [hc] at hn
    simp at hn
  have hfinIco : IsFiniteMeasure (volume.restrict (Set.Ico (0:ℝ) 1)) := by
    rw [isFiniteMeasure_restrict, Real.volume_Ico]
    simp
  have hfinInter : IsFiniteMeasure (volume.restrict (Ms ∩ Set.Ico (0:ℝ) 1)) := by
    rw [isFiniteMeasure_restrict]
    have hle : volume (Ms ∩ Set.Ico (0:ℝ) 1) ≤ volume (Set.Ico (0:ℝ) 1) :=
      measure_mono Set.inter_subset_right
    exact ne_top_of_le_ne_top (by rw [Real.volume_Ico]; simp) hle
  have hSf_mem : MemLp SfF (ENNReal.ofReal 2) (volume.restrict (Ms ∩ Set.Ico (0:ℝ) 1)) := by
    have := hfinInter
    exact MemLp.of_bound hSf_cont.aestronglyMeasurable _ (Filter.Eventually.of_forall hSf_bound)
  have hSg_mem : MemLp SgF (ENNReal.ofReal 2) (volume.restrict (Ms ∩ Set.Ico (0:ℝ) 1)) := by
    have := hfinInter
    exact MemLp.of_bound hSg_cont.aestronglyMeasurable _ (Filter.Eventually.of_forall hSg_bound)
  have hSf_int_le : ∫ ϑ in (Ms ∩ Set.Ico (0:ℝ) 1), ‖SfF ϑ‖ ^ 2 ≤ ∑' n : ℤ, ‖fF n‖ ^ 2 := by
    have hmono : ∫ ϑ in (Ms ∩ Set.Ico (0:ℝ) 1), ‖SfF ϑ‖ ^ 2 ≤
        ∫ ϑ in (Set.Ico (0:ℝ) 1), ‖SfF ϑ‖ ^ 2 := by
      apply MeasureTheory.setIntegral_mono_set
      · have := hfinIco
        refine Integrable.of_bound (C := (∑ n ∈ Finset.Icc 1 ⌊2 * X'⌋, ‖fF n‖) ^ 2) ?_ ?_
        · exact (hSf_cont.norm.pow 2).aestronglyMeasurable
        · filter_upwards with x
          have hb := hSf_bound x
          have h0 : 0 ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * X'⌋, ‖fF n‖ :=
            Finset.sum_nonneg (fun n _ => norm_nonneg _)
          have hn0 : 0 ≤ ‖SfF x‖ := norm_nonneg _
          rw [Real.norm_of_nonneg (by positivity)]
          nlinarith
      · filter_upwards with x
        simp
      · filter_upwards with x hx
        exact hx.2
    have hparse : ∫ ϑ in (Set.Ico (0:ℝ) 1), ‖SfF ϑ‖ ^ 2 = ∑' n : ℤ, ‖fF n‖ ^ 2 := by
      rw [MeasureTheory.integral_Ico_eq_integral_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num)]
      exact parseval_exp fF (Finset.Icc 1 ⌊2 * X'⌋) hsupp_f
    linarith
  have hSg_int_le : ∫ ϑ in (Ms ∩ Set.Ico (0:ℝ) 1), ‖SgF ϑ‖ ^ 2 ≤ ∑' n : ℤ, ‖g n‖ ^ 2 := by
    have hmono : ∫ ϑ in (Ms ∩ Set.Ico (0:ℝ) 1), ‖SgF ϑ‖ ^ 2 ≤
        ∫ ϑ in (Set.Ico (0:ℝ) 1), ‖SgF ϑ‖ ^ 2 := by
      apply MeasureTheory.setIntegral_mono_set
      · have := hfinIco
        refine Integrable.of_bound (C := (∑ n ∈ hg.toFinset, ‖g n‖) ^ 2) ?_ ?_
        · exact (hSg_cont.norm.pow 2).aestronglyMeasurable
        · filter_upwards with x
          have hb := hSg_bound x
          have h0 : 0 ≤ ∑ n ∈ hg.toFinset, ‖g n‖ :=
            Finset.sum_nonneg (fun n _ => norm_nonneg _)
          have hn0 : 0 ≤ ‖SgF x‖ := norm_nonneg _
          rw [Real.norm_of_nonneg (by positivity)]
          nlinarith
      · filter_upwards with x
        simp
      · filter_upwards with x hx
        exact hx.2
    have hparse : ∫ ϑ in (Set.Ico (0:ℝ) 1), ‖SgF ϑ‖ ^ 2 = ∑' n : ℤ, ‖g n‖ ^ 2 := by
      rw [MeasureTheory.integral_Ico_eq_integral_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num)]
      exact parseval_exp g hg.toFinset hsupp_g
    linarith
  have hcorr : ‖∑' n : ℤ, fF n * g (N - n)‖ ^ 2 ≤ (∑' n : ℤ, ‖fF n‖ ^ 2) * (∑' n : ℤ, ‖g n‖ ^ 2) := by
    have hsupp_corr : Function.support (fun n : ℤ => fF n * g (N - n)) ⊆
        ↑(hg.toFinset.image (fun m => N - m)) := by
      intro n hn
      rw [Function.mem_support] at hn
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨N - n, ?_, by ring⟩
      exact (Set.Finite.mem_toFinset hg).mpr (Function.mem_support.mpr (by
        intro h
        exact hn (by rw [h, mul_zero])))
    have hcorr_eq : (∑' n : ℤ, fF n * g (N - n)) =
        ∑ n ∈ hg.toFinset.image (fun m => N - m), fF n * g (N - n) := by
      apply tsum_eq_sum'
      exact hsupp_corr
    have h1 : ‖∑ n ∈ hg.toFinset.image (fun m => N - m), fF n * g (N - n)‖ ≤
        ∑ n ∈ hg.toFinset.image (fun m => N - m), ‖fF n‖ * ‖g (N - n)‖ := by
      calc ‖∑ n ∈ hg.toFinset.image (fun m => N - m), fF n * g (N - n)‖
          ≤ ∑ n ∈ hg.toFinset.image (fun m => N - m), ‖fF n * g (N - n)‖ := norm_sum_le _ _
        _ = ∑ n ∈ hg.toFinset.image (fun m => N - m), ‖fF n‖ * ‖g (N - n)‖ := by
            apply Finset.sum_congr rfl
            intro n _
            rw [norm_mul]
    have h2 : (∑ n ∈ hg.toFinset.image (fun m => N - m), ‖fF n‖ * ‖g (N - n)‖) ^ 2 ≤
        (∑ n ∈ hg.toFinset.image (fun m => N - m), ‖fF n‖ ^ 2) *
          (∑ n ∈ hg.toFinset.image (fun m => N - m), ‖g (N - n)‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have h3 : (∑ n ∈ hg.toFinset.image (fun m => N - m), ‖fF n‖ ^ 2) ≤ ∑' n : ℤ, ‖fF n‖ ^ 2 := by
      apply Summable.sum_le_tsum
      · intro n _
        positivity
      · apply summable_of_ne_finset_zero (s := Finset.Icc 1 ⌊2 * X'⌋)
        intro n hn
        have hz : fF n = 0 := by
          by_contra hc
          exact hn (hsupp_f (Function.mem_support.mpr hc))
        rw [hz]
        simp
    have h4 : (∑ n ∈ hg.toFinset.image (fun m => N - m), ‖g (N - n)‖ ^ 2) = ∑' n : ℤ, ‖g n‖ ^ 2 := by
      rw [Finset.sum_image (by intro a _ b _ hab; linarith)]
      simp only [sub_sub_cancel]
      rw [hKg_eq]
    have hsq1 : ‖∑' n : ℤ, fF n * g (N - n)‖ ^ 2 ≤
        (∑ n ∈ hg.toFinset.image (fun m => N - m), ‖fF n‖ * ‖g (N - n)‖) ^ 2 := by
      rw [hcorr_eq]
      have h0 : 0 ≤ ∑ n ∈ hg.toFinset.image (fun m => N - m), ‖fF n‖ * ‖g (N - n)‖ :=
        Finset.sum_nonneg (fun n _ => by positivity)
      nlinarith [h1, norm_nonneg (∑ n ∈ hg.toFinset.image (fun m => N - m), fF n * g (N - n))]
    calc ‖∑' n : ℤ, fF n * g (N - n)‖ ^ 2
        ≤ (∑ n ∈ hg.toFinset.image (fun m => N - m), ‖fF n‖ * ‖g (N - n)‖) ^ 2 := hsq1
      _ ≤ (∑ n ∈ hg.toFinset.image (fun m => N - m), ‖fF n‖ ^ 2) *
            (∑ n ∈ hg.toFinset.image (fun m => N - m), ‖g (N - n)‖ ^ 2) := h2
      _ ≤ (∑' n : ℤ, ‖fF n‖ ^ 2) * (∑ n ∈ hg.toFinset.image (fun m => N - m), ‖g (N - n)‖ ^ 2) := by
          apply mul_le_mul_of_nonneg_right h3
          positivity
      _ = (∑' n : ℤ, ‖fF n‖ ^ 2) * (∑' n : ℤ, ‖g n‖ ^ 2) := by rw [h4]
  have hInt : ‖∫ ϑ in (Ms ∩ Set.Ico (0:ℝ) 1), SfF ϑ * SgF ϑ *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N:ℂ) * (ϑ:ℂ))‖ ^ 2 ≤
      (∑' n : ℤ, ‖fF n‖ ^ 2) * (∑' n : ℤ, ‖g n‖ ^ 2) := by
    have hstep1 : ‖∫ ϑ in (Ms ∩ Set.Ico (0:ℝ) 1), SfF ϑ * SgF ϑ *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N:ℂ) * (ϑ:ℂ))‖ ≤
        ∫ ϑ in (Ms ∩ Set.Ico (0:ℝ) 1), ‖SfF ϑ‖ * ‖SgF ϑ‖ := by
      calc ‖∫ ϑ in (Ms ∩ Set.Ico (0:ℝ) 1), SfF ϑ * SgF ϑ *
              Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N:ℂ) * (ϑ:ℂ))‖
          ≤ ∫ ϑ in (Ms ∩ Set.Ico (0:ℝ) 1), ‖SfF ϑ * SgF ϑ *
              Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N:ℂ) * (ϑ:ℂ))‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ ϑ in (Ms ∩ Set.Ico (0:ℝ) 1), ‖SfF ϑ‖ * ‖SgF ϑ‖ := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards with ϑ
            rw [Complex.norm_mul, Complex.norm_mul, norm_exp_char_neg, mul_one]
    have hstep2 : ∫ ϑ in (Ms ∩ Set.Ico (0:ℝ) 1), ‖SfF ϑ‖ * ‖SgF ϑ‖ ≤
        (∫ ϑ in (Ms ∩ Set.Ico (0:ℝ) 1), ‖SfF ϑ‖ ^ 2) ^ (1/2:ℝ) *
          (∫ ϑ in (Ms ∩ Set.Ico (0:ℝ) 1), ‖SgF ϑ‖ ^ 2) ^ (1/2:ℝ) := by
      have h := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
        (μ := volume.restrict (Ms ∩ Set.Ico (0:ℝ) 1)) (f := SfF) (g := SgF) (p := 2) (q := 2)
        Real.HolderConjugate.two_two hSf_mem hSg_mem
      have e1 : (∫ ϑ, ‖SfF ϑ‖ ^ (2:ℝ) ∂(volume.restrict (Ms ∩ Set.Ico (0:ℝ) 1))) =
          ∫ ϑ, ‖SfF ϑ‖ ^ 2 ∂(volume.restrict (Ms ∩ Set.Ico (0:ℝ) 1)) := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with ϑ
        exact Real.rpow_two _
      have e2 : (∫ ϑ, ‖SgF ϑ‖ ^ (2:ℝ) ∂(volume.restrict (Ms ∩ Set.Ico (0:ℝ) 1))) =
          ∫ ϑ, ‖SgF ϑ‖ ^ 2 ∂(volume.restrict (Ms ∩ Set.Ico (0:ℝ) 1)) := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with ϑ
        exact Real.rpow_two _
      rw [e1, e2] at h
      exact h
    have hstep3 : ‖∫ ϑ in (Ms ∩ Set.Ico (0:ℝ) 1), SfF ϑ * SgF ϑ *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N:ℂ) * (ϑ:ℂ))‖ ^ 2 ≤
        (∫ ϑ in (Ms ∩ Set.Ico (0:ℝ) 1), ‖SfF ϑ‖ ^ 2) *
          (∫ ϑ in (Ms ∩ Set.Ico (0:ℝ) 1), ‖SgF ϑ‖ ^ 2) := by
      have h0 : 0 ≤ ∫ ϑ in (Ms ∩ Set.Ico (0:ℝ) 1), ‖SfF ϑ‖ * ‖SgF ϑ‖ :=
        integral_nonneg (fun x => by positivity)
      have hle : ‖∫ ϑ in (Ms ∩ Set.Ico (0:ℝ) 1), SfF ϑ * SgF ϑ *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N:ℂ) * (ϑ:ℂ))‖ ≤
          (∫ ϑ in (Ms ∩ Set.Ico (0:ℝ) 1), ‖SfF ϑ‖ ^ 2) ^ (1/2:ℝ) *
            (∫ ϑ in (Ms ∩ Set.Ico (0:ℝ) 1), ‖SgF ϑ‖ ^ 2) ^ (1/2:ℝ) :=
        le_trans hstep1 hstep2
      calc ‖∫ ϑ in (Ms ∩ Set.Ico (0:ℝ) 1), SfF ϑ * SgF ϑ *
              Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N:ℂ) * (ϑ:ℂ))‖ ^ 2
          ≤ ((∫ ϑ in (Ms ∩ Set.Ico (0:ℝ) 1), ‖SfF ϑ‖ ^ 2) ^ (1/2:ℝ) *
              (∫ ϑ in (Ms ∩ Set.Ico (0:ℝ) 1), ‖SgF ϑ‖ ^ 2) ^ (1/2:ℝ)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = (∫ ϑ in (Ms ∩ Set.Ico (0:ℝ) 1), ‖SfF ϑ‖ ^ 2) *
              (∫ ϑ in (Ms ∩ Set.Ico (0:ℝ) 1), ‖SgF ϑ‖ ^ 2) := by
            rw [mul_pow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
              Real.sq_sqrt (integral_nonneg (fun x => sq_nonneg _)),
              Real.sq_sqrt (integral_nonneg (fun x => sq_nonneg _))]
    calc ‖∫ ϑ in (Ms ∩ Set.Ico (0:ℝ) 1), SfF ϑ * SgF ϑ *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N:ℂ) * (ϑ:ℂ))‖ ^ 2
        ≤ (∫ ϑ in (Ms ∩ Set.Ico (0:ℝ) 1), ‖SfF ϑ‖ ^ 2) *
            (∫ ϑ in (Ms ∩ Set.Ico (0:ℝ) 1), ‖SgF ϑ‖ ^ 2) := hstep3
      _ ≤ (∑' n : ℤ, ‖fF n‖ ^ 2) * (∑' n : ℤ, ‖g n‖ ^ 2) := by
          exact mul_le_mul hSf_int_le hSg_int_le
            (integral_nonneg (fun x => sq_nonneg _)) (tsum_nonneg (fun n => sq_nonneg _))
  have hKf_nonneg : (0:ℝ) ≤ ∑' n : ℤ, ‖fF n‖ ^ 2 := tsum_nonneg (fun n => sq_nonneg _)
  have hKg_nonneg : (0:ℝ) ≤ ∑' n : ℤ, ‖g n‖ ^ 2 := tsum_nonneg (fun n => sq_nonneg _)
  have hHpos : (0:ℝ) < H := lt_of_lt_of_le (Real.rpow_pos_of_pos hXpos _) hH
  have hLm_pos : (0:ℝ) < (Real.log X') ^ ((1 - A') / 2) := Real.rpow_pos_of_pos hLpos _
  have hprod : (Real.log (2 * X')) ^ 2 ≤ H * (Real.log X') ^ ((1 - A') / 2) :=
    hlogin.trans (by
      have := mul_le_mul_of_nonneg_right hH (le_of_lt hLm_pos)
      simpa [mul_comm] using this)
  have hcomb : ‖(∑' n : ℤ, fF n * g (N - n)) -
      ∫ ϑ in (Ms ∩ Set.Ico 0 1), SfF ϑ * SgF ϑ *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N:ℂ) * (ϑ:ℂ))‖ ^ 2 ≤
      4 * ((∑' n : ℤ, ‖fF n‖ ^ 2) * (∑' n : ℤ, ‖g n‖ ^ 2)) := by
    have htri : ‖(∑' n : ℤ, fF n * g (N - n)) -
        ∫ ϑ in (Ms ∩ Set.Ico 0 1), SfF ϑ * SgF ϑ *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N:ℂ) * (ϑ:ℂ))‖ ≤
        ‖∑' n : ℤ, fF n * g (N - n)‖ +
          ‖∫ ϑ in (Ms ∩ Set.Ico 0 1), SfF ϑ * SgF ϑ *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N:ℂ) * (ϑ:ℂ))‖ := norm_sub_le _ _
    have hsq : ‖(∑' n : ℤ, fF n * g (N - n)) -
        ∫ ϑ in (Ms ∩ Set.Ico 0 1), SfF ϑ * SgF ϑ *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N:ℂ) * (ϑ:ℂ))‖ ^ 2 ≤
        (‖∑' n : ℤ, fF n * g (N - n)‖ +
          ‖∫ ϑ in (Ms ∩ Set.Ico 0 1), SfF ϑ * SgF ϑ *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N:ℂ) * (ϑ:ℂ))‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hmid : (‖∑' n : ℤ, fF n * g (N - n)‖ +
          ‖∫ ϑ in (Ms ∩ Set.Ico 0 1), SfF ϑ * SgF ϑ *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N:ℂ) * (ϑ:ℂ))‖) ^ 2 ≤
        2 * ((∑' n : ℤ, ‖fF n‖ ^ 2) * (∑' n : ℤ, ‖g n‖ ^ 2)) +
        2 * ((∑' n : ℤ, ‖fF n‖ ^ 2) * (∑' n : ℤ, ‖g n‖ ^ 2)) := by
      have hc1 := hcorr
      have hc2 := hInt
      nlinarith [sq_nonneg (‖∑' n : ℤ, fF n * g (N - n)‖ -
        ‖∫ ϑ in (Ms ∩ Set.Ico 0 1), SfF ϑ * SgF ϑ *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N:ℂ) * (ϑ:ℂ))‖)]
    linarith
  calc ‖(∑' n : ℤ, fF n * g (N - n)) -
        ∫ ϑ in (Ms ∩ Set.Ico 0 1), SfF ϑ * SgF ϑ *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N:ℂ) * (ϑ:ℂ))‖ ^ 2
      ≤ 4 * ((∑' n : ℤ, ‖fF n‖ ^ 2) * (∑' n : ℤ, ‖g n‖ ^ 2)) := hcomb
    _ ≤ 4 * ((2 * X' * (H * (Real.log X') ^ ((1 - A') / 2))) * (∑' n : ℤ, ‖g n‖ ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply mul_le_mul_of_nonneg_right _ hKg_nonneg
        calc (∑' n : ℤ, ‖fF n‖ ^ 2) ≤ 2 * X' * (Real.log (2 * X')) ^ 2 := hKf_bound
          _ ≤ 2 * X' * (H * (Real.log X') ^ ((1 - A') / 2)) := by
              apply mul_le_mul_of_nonneg_left hprod (by linarith)
    _ ≤ 16 * H * X' * (Real.log X') ^ ((1 - A') / 2) * (∑' n : ℤ, ‖g n‖ ^ 2) := by
        have h4 : 0 ≤ X' * H * (Real.log X') ^ ((1 - A') / 2) * (∑' n : ℤ, ‖g n‖ ^ 2) := by
          have h0 : 0 ≤ (Real.log X') ^ ((1 - A') / 2) := le_of_lt hLm_pos
          have h1 : 0 ≤ ∑' n : ℤ, ‖g n‖ ^ 2 := hKg_nonneg
          have h2 : 0 ≤ X' := le_of_lt hXpos
          have h3 : 0 ≤ H := le_of_lt hHpos
          positivity
        nlinarith
