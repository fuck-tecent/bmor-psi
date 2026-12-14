import Conjectures.Erdos.Beal55KummerRealization
import Conjectures.Erdos.Beal55SplitPrimeEstimate
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

private lemma four_log_ge_one (X : ℕ) (hX : 100 ≤ X) : (1 : ℝ) ≤ Real.log (X : ℝ) := by
  have h1 : Real.exp 1 ≤ (X : ℝ) := by
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hx : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (le_trans (by omega : 3 ≤ 100) hX)
    linarith
  have h2 := Real.log_le_log (Real.exp_pos 1) h1
  rwa [Real.log_exp] at h2

theorem Conjectures.Erdos.Beal55FourSplittingCounts : (by
  classical
  exact
    let primes := fun X : ℕ => (Finset.Icc 2 X).filter Nat.Prime
    let bad := fun (p r : ℕ) => r.Prime ∧ 7 ≤ r ∧ r ∣ p-1 ∧
      (5 : ZMod p) ^ ((p-1)/r) = 1
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 100 ≤ X → ∀ r : ℕ, r.Prime → 7 ≤ r →
    (r : ℝ) ≤ Real.sqrt X / (Real.log X)^3 → ∀ a b : Bool,
    let S := (primes X).filter fun p => 7 ≤ p ∧ bad p r ∧
      (a = true → p % 3 = 1) ∧ (b = true → p % 5 = 1 ∨ p % 5 = 4)
    let d := (r : ℝ) * ((r : ℝ)-1) * (if a then 2 else 1) * (if b then 2 else 1)
    |(S.card : ℝ) - ((primes X).card : ℝ) / d| ≤ C * Real.sqrt X * Real.log X) := by
  classical
  rcases Conjectures.Erdos.Beal55SplitPrimeEstimate with ⟨C1, hC1, hsplit⟩
  rcases Conjectures.Erdos.Beal55KummerRealization with ⟨C2, hC2, hkum⟩
  refine ⟨3 + C1 * (1 + C2), by positivity, ?_⟩
  intro X hX r hr hr7 hrcut a b
  rcases hkum r hr hr7 a b with ⟨K, hF, hNF, hGal, hdeg, hdisc, hchar⟩
  let : Field K := hF
  let : NumberField K := hNF
  let : IsGalois ℚ K := hGal
  set primes := fun Y : ℕ => (Finset.Icc 2 Y).filter Nat.Prime
  set bad := fun (p q : ℕ) => q.Prime ∧ 7 ≤ q ∧ q ∣ p - 1 ∧ (5 : ZMod p) ^ ((p - 1) / q) = 1
  set n := Module.finrank ℚ K
  set split := fun p : ℕ => ∃ J : Fin n → Ideal (NumberField.RingOfIntegers K),
    Function.Injective J ∧ ∀ i, (J i).IsPrime ∧ (J i).absNorm = p
  set S := (primes X).filter fun p => 7 ≤ p ∧ bad p r ∧
    (a = true → p % 3 = 1) ∧ (b = true → p % 5 = 1 ∨ p % 5 = 4)
  set T := (primes X).filter split
  set d := (r : ℝ) * ((r : ℝ) - 1) * (if a then 2 else 1) * (if b then 2 else 1)
  have hn_eq_d : (n : ℝ) = d := by
    have h1 : (n : ℝ) = ((r * (r - 1) * (if a then 2 else 1) * (if b then 2 else 1) : ℕ) : ℝ) := by
      exact_mod_cast hdeg
    rw [h1]
    have hr1 : 1 ≤ r := by omega
    cases a <;> cases b <;> simp [d, Nat.cast_sub hr1]
  have hS_sub_T : S ⊆ T := by
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hpP, hp7, hbad, ha, hb⟩
    have hp_prime : p.Prime := (Finset.mem_filter.1 hpP).2
    refine Finset.mem_filter.2 ⟨hpP, ?_⟩
    exact (hchar p hp_prime hp7).2 ⟨hbad.2.2.1, hbad.2.2.2, ha, hb⟩
  have hdiff_sub : T \ S ⊆ ({2, 3, 5} : Finset ℕ) := by
    intro p hp
    rcases Finset.mem_sdiff.1 hp with ⟨hpT, hpS⟩
    rcases Finset.mem_filter.1 hpT with ⟨hpP, hpsplit⟩
    have hp_prime : p.Prime := (Finset.mem_filter.1 hpP).2
    have hlt7 : p < 7 := by
      by_contra hnot
      have hge : 7 ≤ p := by omega
      have hc := (hchar p hp_prime hge).1 hpsplit
      apply hpS
      exact Finset.mem_filter.2 ⟨hpP, hge, ⟨hr, hr7, hc.1, hc.2.1⟩, hc.2.2.1, hc.2.2.2⟩
    have hge2 : 2 ≤ p := hp_prime.two_le
    interval_cases p
    · simp
    · simp
    · exfalso; exact absurd hp_prime (by decide)
    · simp
    · exfalso; exact absurd hp_prime (by decide)
  have hcard_diff : (T.card : ℝ) - (S.card : ℝ) ≤ 3 := by
    have hts : S.card ≤ T.card := Finset.card_le_card hS_sub_T
    have hsub : (T \ S).card + S.card = T.card := Finset.card_sdiff_add_card_eq_card hS_sub_T
    have hle3 : (T \ S).card ≤ 3 := le_trans (Finset.card_le_card hdiff_sub) (by decide)
    have hnat : T.card - S.card ≤ 3 := by omega
    have hreal : ((T.card - S.card : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hnat
    rwa [Nat.cast_sub hts] at hreal
  have hST_abs : |(S.card : ℝ) - (T.card : ℝ)| ≤ 3 := by
    have hts : (S.card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast Finset.card_le_card hS_sub_T
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hT_est : |(T.card : ℝ) - ((primes X).card : ℝ) / d| ≤
      C1 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ) + Real.log |(NumberField.discr K : ℝ)| / (n : ℝ)) := by
    rw [← hn_eq_d]
    exact hsplit K X hX
  have hlogX : (1 : ℝ) ≤ Real.log (X : ℝ) := four_log_ge_one X hX
  have hsqrtX : (10 : ℝ) ≤ Real.sqrt (X : ℝ) := by
    have h100 : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    calc (10 : ℝ) = Real.sqrt (10 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ = Real.sqrt 100 := by norm_num
      _ ≤ Real.sqrt (X : ℝ) := Real.sqrt_le_sqrt h100
  have hr_le_sqrt : (r : ℝ) ≤ Real.sqrt (X : ℝ) := by
    have hpow : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 3 := one_le_pow₀ hlogX
    calc (r : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3 := hrcut
      _ ≤ Real.sqrt (X : ℝ) / 1 := div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
      _ = Real.sqrt (X : ℝ) := div_one _
  have h5r_le_X : 5 * (r : ℝ) ≤ (X : ℝ) := by
    have hXnonneg : (0 : ℝ) ≤ (X : ℝ) := by positivity
    have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hXnonneg
    nlinarith
  have hlog5r : Real.log (5 * (r : ℝ)) ≤ Real.log (X : ℝ) := by
    have hpos : (0 : ℝ) < 5 * (r : ℝ) := by positivity
    exact Real.log_le_log hpos h5r_le_X
  have hdisc_le : Real.log |(NumberField.discr K : ℝ)| / (n : ℝ) ≤ C2 * Real.log (X : ℝ) :=
    le_trans hdisc (mul_le_mul_of_nonneg_left hlog5r hC2.le)
  have htri : |(S.card : ℝ) - ((primes X).card : ℝ) / d| ≤
      |(S.card : ℝ) - (T.card : ℝ)| + |(T.card : ℝ) - ((primes X).card : ℝ) / d| := by
    have := abs_add_le ((S.card : ℝ) - (T.card : ℝ)) ((T.card : ℝ) - ((primes X).card : ℝ) / d)
    simpa [sub_add_sub_cancel] using this
  have h3le : (3 : ℝ) ≤ 3 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by nlinarith
  have hC1_bound : C1 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ) + Real.log |(NumberField.discr K : ℝ)| / (n : ℝ)) ≤
      C1 * (1 + C2) * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
    have h1 : Real.log (X : ℝ) + Real.log |(NumberField.discr K : ℝ)| / (n : ℝ) ≤
        (1 + C2) * Real.log (X : ℝ) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C1 * Real.sqrt (X : ℝ) by positivity)
    linarith
  nlinarith
