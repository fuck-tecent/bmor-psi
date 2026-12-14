import Mathlib

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators

/-!
# Basic Setup for Friedlander-Iwaniec (1998)

Defines the geometric constant `cFI = (4 / pi) * int_0^1 sqrt(1 - t^4) dt`,
proves its positivity and the monotone Riemann sum sandwich bounds for all `M >= 1`,
and sets up the representation counts `fiRep` and `fiOddRep` matching the frozen statement.
-/

/-- The monotone kernel `t -> sqrt(1 - t^4)` on `[0, 1]`. -/
noncomputable def fiKernel (t : ℝ) : ℝ :=
  Real.sqrt (1 - t ^ 4)

/-- The geometric integral `int_0^1 sqrt(1 - t^4) dt`. -/
noncomputable def fiIntegral : ℝ :=
  ∫ t in (0 : ℝ)..1, fiKernel t

/-- The exact Friedlander-Iwaniec leading constant `(4 / pi) * int_0^1 sqrt(1 - t^4) dt`. -/
noncomputable def cFI : ℝ :=
  (4 / Real.pi) * fiIntegral

lemma fiKernel_nonneg (t : ℝ) : 0 ≤ fiKernel t :=
  Real.sqrt_nonneg _

lemma fiKernel_continuous : Continuous fiKernel := by
  unfold fiKernel
  exact Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 4))

lemma fiKernel_intervalIntegrable (a b : ℝ) : IntervalIntegrable fiKernel MeasureTheory.volume a b :=
  fiKernel_continuous.intervalIntegrable a b

lemma fiKernel_antitoneOn : AntitoneOn fiKernel (Set.Icc 0 1) := by
  intro x hx y hy hxy
  unfold fiKernel
  apply Real.sqrt_le_sqrt
  have hpow : x ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ hx.1 hxy 4
  linarith

lemma fiIntegral_eq_sum_subintervals (M : ℕ) (hM : 1 ≤ M) :
    fiIntegral = ∑ k ∈ Finset.range M,
      ∫ t in ((k : ℝ) / (M : ℝ))..(((k : ℝ) + 1) / (M : ℝ)), fiKernel t := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hM)
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
  let f : ℕ → ℝ := fun k => (k : ℝ) / (M : ℝ)
  have hsum :
      ∑ k ∈ Finset.range M, ∫ t in f k..f (k + 1), fiKernel t =
        ∫ t in f 0..f M, fiKernel t := by
    exact intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ => fiKernel_intervalIntegrable (f k) (f (k + 1)))
  have hf0 : f 0 = 0 := by simp [f]
  have hfM : f M = 1 := by simp [f, div_self hMne]
  have hstep : ∀ k : ℕ, f (k + 1) = ((k : ℝ) + 1) / (M : ℝ) := by
    intro k
    simp [f, Nat.cast_add]
  have hEq : fiIntegral = ∫ t in f 0..f M, fiKernel t := by
    unfold fiIntegral
    rw [hf0, hfM]
  rw [hEq, ← hsum]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [hstep k]

lemma fiIntegral_lower_riemann (M : ℕ) (hM : 1 ≤ M) :
    (1 / (M : ℝ)) * (∑ j ∈ Finset.Icc 1 M, fiKernel ((j : ℝ) / (M : ℝ))) ≤ fiIntegral := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hM)
  rw [fiIntegral_eq_sum_subintervals M hM]
  have hbij :
      ∑ j ∈ Finset.Icc 1 M, fiKernel ((j : ℝ) / (M : ℝ)) =
        ∑ k ∈ Finset.range M, fiKernel (((k : ℝ) + 1) / (M : ℝ)) := by
    refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_range]
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      rw [Finset.mem_Icc] at hj₁ hj₂
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      rw [Finset.mem_Icc] at hj
      have hj1 : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
        have : j - 1 + 1 = j := Nat.sub_add_cancel hj.1
        exact_mod_cast this
      rw [hj1]
  rw [hbij, Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro k hk
  rw [Finset.mem_range] at hk
  set a : ℝ := (k : ℝ) / (M : ℝ)
  set b : ℝ := ((k : ℝ) + 1) / (M : ℝ)
  have hab : a ≤ b := by
    dsimp [a, b]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hMpos)
  have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg k) (le_of_lt hMpos)
  have hb1 : b ≤ 1 := by
    dsimp [b]
    rw [div_le_one hMpos]
    exact_mod_cast Nat.succ_le_of_lt hk
  have hmono : ∀ t ∈ Set.Icc a b, fiKernel b ≤ fiKernel t := by
    intro t ht
    exact fiKernel_antitoneOn ⟨le_trans ha0 ht.1, le_trans ht.2 hb1⟩ ⟨le_trans ha0 hab, hb1⟩ ht.2
  have hint := intervalIntegral.integral_mono_on hab
    intervalIntegrable_const
    (fiKernel_intervalIntegrable a b) hmono
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  have hlen : b - a = 1 / (M : ℝ) := by
    dsimp [a, b]
    ring
  rw [hlen] at hint
  exact hint

lemma fiIntegral_upper_riemann (M : ℕ) (hM : 1 ≤ M) :
    fiIntegral ≤ (1 / (M : ℝ)) * (∑ j ∈ Finset.range M, fiKernel ((j : ℝ) / (M : ℝ))) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hM)
  rw [fiIntegral_eq_sum_subintervals M hM, Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro k hk
  rw [Finset.mem_range] at hk
  set a : ℝ := (k : ℝ) / (M : ℝ)
  set b : ℝ := ((k : ℝ) + 1) / (M : ℝ)
  have hab : a ≤ b := by
    dsimp [a, b]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hMpos)
  have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg k) (le_of_lt hMpos)
  have hb1 : b ≤ 1 := by
    dsimp [b]
    rw [div_le_one hMpos]
    exact_mod_cast Nat.succ_le_of_lt hk
  have hmono : ∀ t ∈ Set.Icc a b, fiKernel t ≤ fiKernel a := by
    intro t ht
    exact fiKernel_antitoneOn ⟨ha0, le_trans hab hb1⟩ ⟨le_trans ha0 ht.1, le_trans ht.2 hb1⟩ ht.1
  have hint := intervalIntegral.integral_mono_on hab
    (fiKernel_intervalIntegrable a b)
    intervalIntegrable_const hmono
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  have hlen : b - a = 1 / (M : ℝ) := by
    dsimp [a, b]
    ring
  rw [hlen] at hint
  exact hint

/-- Exact Riemann sum sandwich for `cFI` matching Part A of the frozen statement. -/
theorem cFI_riemann_bounds (M : ℕ) (hM : 1 ≤ M) :
    (4 / Real.pi) * ((1 / (M : ℝ)) *
      (∑ j ∈ Finset.Icc 1 M,
        Real.sqrt (1 - ((((j : ℝ) / (M : ℝ)) ^ 4))))) ≤ cFI ∧
    cFI ≤ (4 / Real.pi) * ((1 / (M : ℝ)) *
      (∑ j ∈ Finset.range M,
        Real.sqrt (1 - ((((j : ℝ) / (M : ℝ)) ^ 4))))) := by
  have hpi : 0 < 4 / Real.pi := div_pos (by norm_num) Real.pi_pos
  constructor
  · exact mul_le_mul_of_nonneg_left (fiIntegral_lower_riemann M hM) (le_of_lt hpi)
  · exact mul_le_mul_of_nonneg_left (fiIntegral_upper_riemann M hM) (le_of_lt hpi)

/-- Positivity of `fiIntegral` and `cFI`. -/
theorem fiIntegral_pos : 0 < fiIntegral := by
  have h2 := fiIntegral_lower_riemann 2 (by omega)
  have hsum :
      ∑ j ∈ Finset.Icc (1 : ℕ) 2, fiKernel ((j : ℝ) / (2 : ℝ)) =
        fiKernel (1 / 2) + fiKernel 1 := by
    have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide)]
    norm_num
  have h2' : (1 / (2 : ℝ)) * (fiKernel (1 / 2) + fiKernel 1) ≤ fiIntegral := by
    simpa [hsum] using h2
  have h1 : 0 < fiKernel (1 / 2) := by
    unfold fiKernel
    apply Real.sqrt_pos.mpr
    norm_num
  have h0 : 0 ≤ fiKernel 1 := fiKernel_nonneg 1
  have hpos : (0 : ℝ) < (1 / (2 : ℝ)) * (fiKernel (1 / 2) + fiKernel 1) := by
    positivity
  exact lt_of_lt_of_le hpos h2'

theorem cFI_pos : 0 < cFI := by
  unfold cFI
  exact mul_pos (div_pos (by norm_num) Real.pi_pos) fiIntegral_pos

/-- Positive integer pairs `(a, b)` representing `n = a^2 + b^4`. -/
noncomputable def fiRepSet (n : ℕ) : Finset (ℕ × ℕ) := by
  letI := Classical.propDecidable
  exact ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter (fun ab => ab.1 ^ 2 + ab.2 ^ 4 = n)

/-- Total representation count of `n` as `a^2 + b^4` with `a, b >= 1`. -/
noncomputable def fiRep (n : ℕ) : ℕ :=
  (fiRepSet n).card

/-- Coprime odd representation set of `n` as `a^2 + b^4` with `a, b >= 1`, `gcd(a, b) = 1`, `Odd n`. -/
noncomputable def fiOddRepSet (n : ℕ) : Finset (ℕ × ℕ) := by
  letI := Classical.propDecidable
  exact (fiRepSet n).filter (fun ab => Nat.Coprime ab.1 ab.2 ∧ Odd (ab.1 ^ 2 + ab.2 ^ 4))

/-- Coprime odd representation count of `n` as `a^2 + b^4`. -/
noncomputable def fiOddRep (n : ℕ) : ℕ :=
  (fiOddRepSet n).card

/-- The exact pair finset summed in the frozen statement for a real cutoff `x`. -/
noncomputable def frozenPairSet (x : ℝ) : Finset (ℕ × ℕ) := by
  letI := Classical.propDecidable
  exact ((Finset.Icc 1 ⌊Real.sqrt x⌋₊) ×ˢ (Finset.Icc 1 ⌊Real.sqrt (Real.sqrt x)⌋₊)).filter
    (fun ab => (((ab.1 ^ 2 + ab.2 ^ 4 : ℕ) : ℝ) ≤ x))

lemma mem_frozenPairSet_iff {x : ℝ} (hx : 0 ≤ x) {ab : ℕ × ℕ} :
    ab ∈ frozenPairSet x ↔ 1 ≤ ab.1 ∧ 1 ≤ ab.2 ∧ ab.1 ^ 2 + ab.2 ^ 4 ≤ ⌊x⌋₊ := by
  unfold frozenPairSet
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hle⟩
    refine ⟨ha1, hb1, ?_⟩
    exact Nat.le_floor hle
  · rintro ⟨ha1, hb1, hle⟩
    have hleR : ((ab.1 ^ 2 + ab.2 ^ 4 : ℕ) : ℝ) ≤ x :=
      le_trans (Nat.cast_le.mpr hle) (Nat.floor_le hx)
    have ha_sq : ((ab.1 : ℝ) ^ 2) ≤ x := by
      have h1 : (ab.1 ^ 2 : ℕ) ≤ ab.1 ^ 2 + ab.2 ^ 4 := Nat.le_add_right _ _
      exact le_trans (by exact_mod_cast h1) hleR
    have ha_le : ab.1 ≤ ⌊Real.sqrt x⌋₊ := by
      apply Nat.le_floor
      exact Real.le_sqrt_of_sq_le ha_sq
    have hb_pow4 : ((ab.2 : ℝ) ^ 4) ≤ x := by
      have h1 : (ab.2 ^ 4 : ℕ) ≤ ab.1 ^ 2 + ab.2 ^ 4 := Nat.le_add_left _ _
      exact le_trans (by exact_mod_cast h1) hleR
    have hb_sq : ((ab.2 : ℝ) ^ 2) ≤ Real.sqrt x := by
      apply Real.le_sqrt_of_sq_le
      have : ((ab.2 : ℝ) ^ 2) ^ 2 = (ab.2 : ℝ) ^ 4 := by ring
      rw [this]
      exact hb_pow4
    have hb_le : ab.2 ≤ ⌊Real.sqrt (Real.sqrt x)⌋₊ := by
      apply Nat.le_floor
      exact Real.le_sqrt_of_sq_le hb_sq
    exact ⟨⟨⟨ha1, ha_le⟩, ⟨hb1, hb_le⟩⟩, hleR⟩

lemma mem_fiRepSet_iff {n : ℕ} {ab : ℕ × ℕ} :
    ab ∈ fiRepSet n ↔ 1 ≤ ab.1 ∧ 1 ≤ ab.2 ∧ ab.1 ^ 2 + ab.2 ^ 4 = n := by
  unfold fiRepSet
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, heq⟩
    exact ⟨ha1, hb1, heq⟩
  · rintro ⟨ha1, hb1, heq⟩
    have ha_le : ab.1 ≤ n := by
      have h1 : ab.1 ≤ ab.1 ^ 2 := Nat.le_self_pow (by decide) ab.1
      omega
    have hb_le : ab.2 ≤ n := by
      have h1 : ab.2 ≤ ab.2 ^ 4 := Nat.le_self_pow (by decide) ab.2
      omega
    exact ⟨⟨⟨ha1, ha_le⟩, ⟨hb1, hb_le⟩⟩, heq⟩

/-- Rewriting any function summed over the frozen double sum as a sum weighted by `fiRep n`. -/
theorem frozen_double_sum_eq_sum_fiRep {x : ℝ} (hx : 0 ≤ x) (f : ℕ → ℝ) :
    letI := Classical.propDecidable;
    (∑ a ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊,
      ∑ b ∈ (Finset.Icc 1 ⌊Real.sqrt (Real.sqrt x)⌋₊).filter
        (fun b : ℕ => (((a ^ 2 + b ^ 4 : ℕ) : ℝ) ≤ x)),
        f (a ^ 2 + b ^ 4)) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (fiRep n : ℝ) * f n := by
  classical
  have hprod :
      (∑ a ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊,
        ∑ b ∈ (Finset.Icc 1 ⌊Real.sqrt (Real.sqrt x)⌋₊).filter
          (fun b : ℕ => (((a ^ 2 + b ^ 4 : ℕ) : ℝ) ≤ x)),
          f (a ^ 2 + b ^ 4)) =
        ∑ ab ∈ frozenPairSet x, f (ab.1 ^ 2 + ab.2 ^ 4) := by
    unfold frozenPairSet
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl ?_
    intro a _
    rw [Finset.sum_filter]
  rw [hprod]
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := frozenPairSet x)
    (t := Finset.Icc 1 ⌊x⌋₊)
    (g := fun ab : ℕ × ℕ => ab.1 ^ 2 + ab.2 ^ 4)
    (f := fun ab : ℕ × ℕ => f (ab.1 ^ 2 + ab.2 ^ 4))
    (fun ab hab => by
      rw [mem_frozenPairSet_iff hx] at hab
      rw [Finset.mem_Icc]
      refine ⟨?_, hab.2.2⟩
      have h1 : 1 ≤ ab.1 ^ 2 := one_le_pow₀ hab.1
      exact le_trans h1 (Nat.le_add_right _ _))
  rw [← hfiber]
  refine Finset.sum_congr rfl ?_
  intro n hn
  rw [Finset.mem_Icc] at hn
  have hset :
      (frozenPairSet x).filter (fun ab => ab.1 ^ 2 + ab.2 ^ 4 = n) = fiRepSet n := by
    ext ab
    simp only [Finset.mem_filter, mem_frozenPairSet_iff hx, mem_fiRepSet_iff]
    constructor
    · rintro ⟨⟨ha1, hb1, _⟩, heq⟩
      exact ⟨ha1, hb1, heq⟩
    · rintro ⟨ha1, hb1, heq⟩
      exact ⟨⟨ha1, hb1, heq ▸ hn.2⟩, heq⟩
  rw [hset]
  have hconst : ∑ ab ∈ fiRepSet n, f (ab.1 ^ 2 + ab.2 ^ 4) = ∑ _ab ∈ fiRepSet n, f n := by
    refine Finset.sum_congr rfl ?_
    intro ab hab
    rw [mem_fiRepSet_iff] at hab
    rw [hab.2.2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]
  rfl

/-- Exact rewrite of the frozen von Mangoldt sum. -/
theorem frozen_vonMangoldt_sum_eq {x : ℝ} (hx : 0 ≤ x) :
    letI := Classical.propDecidable;
    (∑ a ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊,
      ∑ b ∈ (Finset.Icc 1 ⌊Real.sqrt (Real.sqrt x)⌋₊).filter
        (fun b : ℕ => (((a ^ 2 + b ^ 4 : ℕ) : ℝ) ≤ x)),
        ArithmeticFunction.vonMangoldt (a ^ 2 + b ^ 4)) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (fiRep n : ℝ) * ArithmeticFunction.vonMangoldt n :=
  frozen_double_sum_eq_sum_fiRep hx (fun n => ArithmeticFunction.vonMangoldt n)

/-- Exact rewrite of the frozen prime pair count. -/
theorem frozen_prime_count_eq {x : ℝ} (hx : 0 ≤ x) :
    letI := Classical.propDecidable;
    (∑ a ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊,
      (((Finset.Icc 1 ⌊Real.sqrt (Real.sqrt x)⌋₊).filter
        (fun b : ℕ => (((a ^ 2 + b ^ 4 : ℕ) : ℝ) ≤ x) ∧ (a ^ 2 + b ^ 4).Prime)).card : ℝ)) =
      ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (fiRep n : ℝ) := by
  classical
  have h1 :
      (∑ a ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊,
        (((Finset.Icc 1 ⌊Real.sqrt (Real.sqrt x)⌋₊).filter
          (fun b : ℕ => (((a ^ 2 + b ^ 4 : ℕ) : ℝ) ≤ x) ∧ (a ^ 2 + b ^ 4).Prime)).card : ℝ)) =
        ∑ a ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊,
          ∑ b ∈ (Finset.Icc 1 ⌊Real.sqrt (Real.sqrt x)⌋₊).filter
            (fun b : ℕ => (((a ^ 2 + b ^ 4 : ℕ) : ℝ) ≤ x)),
            (if (a ^ 2 + b ^ 4).Prime then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl ?_
    intro a _
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro b _
    by_cases hle : (((a ^ 2 + b ^ 4 : ℕ) : ℝ) ≤ x)
    · by_cases hp : (a ^ 2 + b ^ 4).Prime
      · simp only [hle, hp, and_self, ↓reduceIte]
        rfl
      · simp only [hle, hp, and_false, ↓reduceIte]
    · simp only [hle, false_and, ↓reduceIte]
  have h2 := frozen_double_sum_eq_sum_fiRep hx (fun n => if n.Prime then (1 : ℝ) else 0)
  have h3 :
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (fiRep n : ℝ) * (if n.Prime then (1 : ℝ) else 0)) =
        ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (fiRep n : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro n _
    split_ifs <;> simp
  convert h1.trans (h2.trans h3) using 1
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    congr 2
    ext b
    simp
  · congr 1
    ext n
    simp

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
