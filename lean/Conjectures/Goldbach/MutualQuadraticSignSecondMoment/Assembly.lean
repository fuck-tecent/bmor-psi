import Conjectures.Goldbach.MutualQuadraticSignSecondMoment.TypeI

/-- The frozen registry statement, verbatim. -/
def QuadSign.FrozenStatement : Prop := by
  classical
  exact
    let w : ℕ → ℝ := fun p => if p.Prime then Real.log (p : ℝ) else 0
    let χ : ℕ → ℕ → ℝ := fun p q =>
      if q ∣ p then 0 else
        if ∃ a : ℕ, a < q ∧ (a ^ (2 : ℕ)) % q = p % q then 1 else -1
    let Q : ℕ → ℝ := fun N =>
      ∑ p ∈ Finset.range (N + 1),
        w p * w (N - p) * χ p (N - p)
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧
      ∀ X : ℕ, X₀ ≤ X →
        (∑ N ∈ (Finset.Ioc X (2 * X)).filter
          (fun N => 4 ∣ N ∧ ¬ ∃ k : ℕ, k ^ (2 : ℕ) = N), (Q N) ^ 2) ≤
          C * Real.rpow (X : ℝ) (3 - δ)

/-!
Assembly: from Type I and Type II energy bounds for the half rows to the
frozen statement. The conductor weight `log q` is removed by Abel
summation over the conductor sets `P ∩ [0, j]`, which the energy bounds
control uniformly.
-/

namespace QuadSign

open Finset ArithmeticFunction CubicDiagonal

noncomputable section

/-- `log p` on primes, `0` elsewhere. -/
def primeLogAF : ArithmeticFunction ℝ :=
  ⟨fun n => if n.Prime then Real.log n else 0, by simp [Nat.not_prime_zero]⟩

theorem primeLogAF_apply (n : ℕ) : primeLogAF n = if n.Prime then Real.log n else 0 := rfl

/-- Half row weighted by the logarithm of the conductor. -/
def logHalfRow (P : Finset ℕ) (N : ℕ) (χ : (p : ℕ) → DirichletCharacter ℂ p)
    (f : ArithmeticFunction ℝ) : ℂ :=
  ∑ q ∈ P.filter (fun q => q < N ∧ N < 2 * q),
    (Real.log q : ℂ) * ((f (N - q) : ℂ) * χ q ((N - q : ℕ) : ZMod q))

theorem logHalfRow_sub (P : Finset ℕ) (N : ℕ) (χ : (p : ℕ) → DirichletCharacter ℂ p)
    (f g : ArithmeticFunction ℝ) :
    logHalfRow P N χ (f - g) = logHalfRow P N χ f - logHalfRow P N χ g := by
  unfold logHalfRow
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [show (f - g) (N - q) = f (N - q) - g (N - q) from rfl]
  push_cast
  ring

theorem energy_add_le (X : ℕ) (a b : ℕ → ℂ) :
    quadEnergy X (fun N => a N + b N) ≤ 2 * (quadEnergy X a + quadEnergy X b) := by
  unfold quadEnergy
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun N _ => ?_
  have hs := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (a N) (b N)) 2
  nlinarith [sq_nonneg (‖a N‖ - ‖b N‖)]

theorem energy_sub_le (X : ℕ) (a b : ℕ → ℂ) :
    quadEnergy X (fun N => a N - b N) ≤ 2 * (quadEnergy X a + quadEnergy X b) := by
  unfold quadEnergy
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun N _ => ?_
  have hs := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (a N) (b N)) 2
  nlinarith [sq_nonneg (‖a N‖ - ‖b N‖)]

theorem energy_mono_rpow {C : ℝ} (hC : 0 ≤ C) {X : ℕ} (hX : 1 ≤ X) {a b : ℝ} (hab : a ≤ b) :
    C * (X : ℝ) ^ a ≤ C * (X : ℝ) ^ b :=
  mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) hab) hC

/-- The Type I and Type II bounds combine into a bound for `Λ` itself. -/
theorem vonMangoldt_energy
    (hII : ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧
      ∀ X R : ℕ, X₀ ≤ X → X ≤ 4 * R → R ≤ 2 * X →
        ∀ P : Finset ℕ, P ⊆ Finset.Ioc R (2 * R) →
          (∀ p ∈ P, p.Prime) →
          ∀ χ : (p : ℕ) → DirichletCharacter ℂ p,
            (∀ p ∈ P, χ p ≠ 1) →
            (∀ p ∈ P, ∀ x : ZMod p, ‖χ p x‖ ≤ 1) →
            quadEnergy X (fun N => halfRow P N χ
              (quadBilinearTail (quadCutoff X) (quadCutoff X))) ≤
              C * (X : ℝ) ^ (3 - δ)) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧
      ∀ X R : ℕ, X₀ ≤ X → X ≤ 4 * R → R ≤ 2 * X →
        ∀ P : Finset ℕ, P ⊆ Finset.Ioc R (2 * R) →
          (∀ p ∈ P, p.Prime) →
          ∀ χ : (p : ℕ) → DirichletCharacter ℂ p,
            (∀ p ∈ P, χ p ≠ 1) →
            quadEnergy X (fun N => halfRow P N χ vonMangoldt) ≤ C * (X : ℝ) ^ (3 - δ) := by
  obtain ⟨C1, d1, hC1, hd1, hd1', X1, hX1, h1⟩ := typeI_energy_bound
  obtain ⟨C2, d2, hC2, hd2, hd2', X2, hX2, h2⟩ := hII
  refine ⟨2 * (C1 + C2), min d1 d2, by positivity, lt_min hd1 hd2,
    (min_le_left _ _).trans_lt hd1', max X1 X2, le_max_of_le_left hX1, ?_⟩
  intro X R hX hXR hRX P hP hprime χ hn
  have hX1' : X1 ≤ X := (le_max_left _ _).trans hX
  have hX2' : X2 ≤ X := (le_max_right _ _).trans hX
  have hXone : 1 ≤ X := le_trans (by omega) hX1'
  have hnorm : ∀ p ∈ P, ∀ x : ZMod p, ‖χ p x‖ ≤ 1 :=
    fun p _ x => DirichletCharacter.norm_le_one _ _
  set T := quadBilinearTail (quadCutoff X) (quadCutoff X)
  have hsplit : (fun N => halfRow P N χ vonMangoldt) =
      fun N => halfRow P N χ (vonMangoldt - T) + halfRow P N χ T := by
    funext N
    rw [← halfRow_add, sub_add_cancel]
  rw [hsplit]
  refine (energy_add_le X _ _).trans ?_
  have e1 := (h1 X R hX1' hXR hRX P hP hprime χ hn hnorm).trans
    (energy_mono_rpow hC1.le hXone (by linarith [min_le_left d1 d2] : 3 - d1 ≤ 3 - min d1 d2))
  have e2 := (h2 X R hX2' hXR hRX P hP hprime χ hn hnorm).trans
    (energy_mono_rpow hC2.le hXone (by linarith [min_le_right d1 d2] : 3 - d2 ≤ 3 - min d1 d2))
  calc 2 * (quadEnergy X (fun N => halfRow P N χ (vonMangoldt - T)) +
        quadEnergy X (fun N => halfRow P N χ T))
      ≤ 2 * (C1 * (X : ℝ) ^ (3 - min d1 d2) + C2 * (X : ℝ) ^ (3 - min d1 d2)) := by
        gcongr
    _ = 2 * (C1 + C2) * (X : ℝ) ^ (3 - min d1 d2) := by ring

/-! ### Removing the conductor weight `log q` -/

theorem telescope_filter (g : ℕ → ℝ) (q M : ℕ) (hqM : q ≤ M) :
    ∑ j ∈ range M, (if q ≤ j then g (j + 1) - g j else 0) = g M - g q := by
  rw [← sum_filter]
  have he : (range M).filter (fun j => q ≤ j) = Ico q M := by
    ext j
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [he, sum_Ico_eq_sub _ hqM, sum_range_sub, sum_range_sub]
  ring

theorem logHalfRow_abel (P : Finset ℕ) (M N : ℕ) (χ : (p : ℕ) → DirichletCharacter ℂ p)
    (f : ArithmeticFunction ℝ) (hM : ∀ q ∈ P, q ≤ M) :
    logHalfRow P N χ f = (Real.log M : ℂ) * halfRow P N χ f -
      ∑ j ∈ range M, ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) : ℝ) : ℂ) *
        halfRow (P.filter (fun q => q ≤ j)) N χ f := by
  unfold logHalfRow halfRow
  set S := P.filter (fun q => q < N ∧ N < 2 * q) with hS
  have hfilt : ∀ j, (P.filter (fun q => q ≤ j)).filter (fun q => q < N ∧ N < 2 * q) =
      S.filter (fun q => q ≤ j) := by
    intro j
    rw [hS, filter_filter, filter_filter]
    congr 1
    funext q
    exact propext and_comm
  simp_rw [hfilt]
  have hlog : ∀ q ∈ S, (Real.log q : ℂ) = (Real.log M : ℂ) -
      ∑ j ∈ range M, (if q ≤ j then ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) : ℝ) : ℂ)
        else 0) := by
    intro q hq
    have hqM := hM q (mem_filter.mp hq).1
    have ht := telescope_filter (fun j => Real.log (j : ℝ)) q M hqM
    have ht' : (∑ j ∈ range M, (if q ≤ j then ((Real.log ((j + 1 : ℕ) : ℝ) -
        Real.log (j : ℝ) : ℝ) : ℂ) else 0)) = ((Real.log M - Real.log q : ℝ) : ℂ) := by
      rw [← ht]
      push_cast
      refine sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    rw [ht']
    push_cast
    ring
  have hstep : ∑ q ∈ S, (Real.log q : ℂ) * ((f (N - q) : ℂ) * χ q ((N - q : ℕ) : ZMod q)) =
      ∑ q ∈ S, ((Real.log M : ℂ) - ∑ j ∈ range M,
        (if q ≤ j then ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) : ℝ) : ℂ) else 0)) *
        ((f (N - q) : ℂ) * χ q ((N - q : ℕ) : ZMod q)) :=
    sum_congr rfl fun q hq => by rw [hlog q hq]
  rw [hstep]
  simp_rw [sub_mul, sum_sub_distrib, mul_sum, sum_mul]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => rw [sum_filter]
  refine sum_congr rfl fun q _ => ?_
  split_ifs <;> ring

theorem weighted_cs (s : Finset ℕ) (c : ℕ → ℝ) (T : ℕ → ℂ) (hc : ∀ j, 0 ≤ c j) :
    ‖∑ j ∈ s, (c j : ℂ) * T j‖ ^ 2 ≤ (∑ j ∈ s, c j) * ∑ j ∈ s, c j * ‖T j‖ ^ 2 := by
  have h1 : ‖∑ j ∈ s, (c j : ℂ) * T j‖ ≤ ∑ j ∈ s, √(c j) * (√(c j) * ‖T j‖) := by
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc j), ← mul_assoc,
      Real.mul_self_sqrt (hc j)]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq s (fun j => √(c j)) (fun j => √(c j) * ‖T j‖)
  have e1 : ∀ j, √(c j) ^ 2 = c j := fun j => Real.sq_sqrt (hc j)
  have e2 : ∀ j, (√(c j) * ‖T j‖) ^ 2 = c j * ‖T j‖ ^ 2 := fun j => by
    rw [mul_pow, Real.sq_sqrt (hc j)]
  simp only [e1, e2] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

theorem log_step_nonneg (j : ℕ) : 0 ≤ Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · have : Real.log (j : ℝ) ≤ Real.log ((j + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hj) (by push_cast; linarith)
    linarith

theorem log_step_sum (M : ℕ) :
    ∑ j ∈ range M, (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) = Real.log M := by
  have h := sum_range_sub (fun j => Real.log (j : ℝ)) M
  simp only [Nat.cast_zero, Real.log_zero, sub_zero] at h
  rw [← h]

/-- Energy of the `log q`-weighted half row from a uniform half-row bound. -/
theorem logHalfRow_energy (X M : ℕ) (P : Finset ℕ) (χ : (p : ℕ) → DirichletCharacter ℂ p)
    (f : ArithmeticFunction ℝ) (hM : ∀ q ∈ P, q ≤ M) (hM1 : 1 ≤ M) (Bd : ℝ)
    (hBd : ∀ j, quadEnergy X (fun N => halfRow (P.filter (fun q => q ≤ j)) N χ f) ≤ Bd)
    (hBdP : quadEnergy X (fun N => halfRow P N χ f) ≤ Bd) :
    quadEnergy X (fun N => logHalfRow P N χ f) ≤ 4 * Real.log M ^ 2 * Bd := by
  set L := Real.log M with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hM1)
  set c : ℕ → ℝ := fun j => Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) with hc
  have hc0 : ∀ j, 0 ≤ c j := log_step_nonneg
  have hcs : ∑ j ∈ range M, c j = L := log_step_sum M
  have hpt : ∀ N, ‖logHalfRow P N χ f‖ ^ 2 ≤ 2 * L ^ 2 * ‖halfRow P N χ f‖ ^ 2 +
      2 * (L * ∑ j ∈ range M, c j * ‖halfRow (P.filter (fun q => q ≤ j)) N χ f‖ ^ 2) := by
    intro N
    rw [logHalfRow_abel P M N χ f hM]
    have hA : ‖(L : ℂ) * halfRow P N χ f‖ = L * ‖halfRow P N χ f‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hL0]
    have hB := weighted_cs (range M) c (fun j => halfRow (P.filter (fun q => q ≤ j)) N χ f) hc0
    rw [hcs] at hB
    have hsub := pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_le ((L : ℂ) * halfRow P N χ f)
        (∑ j ∈ range M, (c j : ℂ) * halfRow (P.filter (fun q => q ≤ j)) N χ f)) 2
    rw [hA] at hsub
    nlinarith [sq_nonneg (L * ‖halfRow P N χ f‖ -
      ‖∑ j ∈ range M, (c j : ℂ) * halfRow (P.filter (fun q => q ≤ j)) N χ f‖)]
  unfold quadEnergy at hBd hBdP ⊢
  calc ∑ N ∈ Ioc X (2 * X), ‖logHalfRow P N χ f‖ ^ 2
      ≤ ∑ N ∈ Ioc X (2 * X), (2 * L ^ 2 * ‖halfRow P N χ f‖ ^ 2 +
          2 * (L * ∑ j ∈ range M, c j * ‖halfRow (P.filter (fun q => q ≤ j)) N χ f‖ ^ 2)) :=
        sum_le_sum fun N _ => hpt N
    _ = 2 * L ^ 2 * ∑ N ∈ Ioc X (2 * X), ‖halfRow P N χ f‖ ^ 2 +
          2 * (L * ∑ j ∈ range M, c j *
            ∑ N ∈ Ioc X (2 * X), ‖halfRow (P.filter (fun q => q ≤ j)) N χ f‖ ^ 2) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_comm]
        simp_rw [mul_sum]
    _ ≤ 2 * L ^ 2 * Bd + 2 * (L * ∑ j ∈ range M, c j * Bd) := by
        gcongr with j
        · exact hc0 j
        · exact hBd j
    _ = 4 * L ^ 2 * Bd := by
        rw [← sum_mul, hcs]
        ring

/-! ### Prime powers -/

theorem hpp_row_bound (P : Finset ℕ) (N M T : ℕ) (χ : (p : ℕ) → DirichletCharacter ℂ p)
    (hPM : ∀ q ∈ P, q ≤ M) (hNT : N ≤ T) :
    ‖logHalfRow P N χ (vonMangoldt - primeLogAF)‖ ≤
      Real.log M * Real.log T * (higherPrimePowers T).card := by
  unfold logHalfRow
  set S := P.filter (fun q => q < N ∧ N < 2 * q) with hS
  have hlogM : ∀ q ∈ S, Real.log q ≤ Real.log M := by
    intro q hq
    rcases Nat.eq_zero_or_pos q with h0 | hq0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg M
    · exact Real.log_le_log (by exact_mod_cast hq0)
        (by exact_mod_cast hPM q (mem_filter.mp hq).1)
  have hterm : ∀ q ∈ S, ‖(Real.log q : ℂ) * ((((vonMangoldt - primeLogAF) (N - q) : ℝ) : ℂ) *
      χ q ((N - q : ℕ) : ZMod q))‖ ≤
      if N - q ∈ higherPrimePowers T then Real.log M * Real.log T else 0 := by
    intro q hq
    have hqN := (mem_filter.mp hq).2.1
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg q)]
    have hchi := DirichletCharacter.norm_le_one (χ q) ((N - q : ℕ) : ZMod q)
    rw [show (vonMangoldt - primeLogAF) (N - q) = vonMangoldt (N - q) - primeLogAF (N - q)
      from rfl, primeLogAF_apply]
    by_cases hp : (N - q).Prime
    · rw [ite_eq_left hp, vonMangoldt_apply_prime hp, sub_self, abs_zero, zero_mul, mul_zero]
      split_ifs <;> [positivity; exact le_rfl]
    rw [ite_eq_right hp, sub_zero, abs_of_nonneg vonMangoldt_nonneg]
    by_cases hpp : IsPrimePow (N - q)
    · have hmem : N - q ∈ higherPrimePowers T :=
        mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hpp, hp⟩
      rw [ite_eq_left hmem]
      have hΛ : vonMangoldt (N - q) ≤ Real.log T :=
        vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast (show 0 < N - q by omega))
          (by exact_mod_cast (show N - q ≤ T by omega)))
      calc Real.log q * (vonMangoldt (N - q) * ‖χ q ((N - q : ℕ) : ZMod q)‖)
          ≤ Real.log M * (Real.log T * 1) :=
            mul_le_mul (hlogM q hq)
              (mul_le_mul hΛ hchi (norm_nonneg _) (Real.log_natCast_nonneg T))
              (mul_nonneg vonMangoldt_nonneg (norm_nonneg _)) (Real.log_natCast_nonneg M)
          _ = Real.log M * Real.log T := by ring
    · rw [vonMangoldt_eq_zero_iff.mpr hpp, zero_mul, mul_zero]
      split_ifs
      · exact mul_nonneg (Real.log_natCast_nonneg M) (Real.log_natCast_nonneg T)
      · exact le_rfl
  calc ‖∑ q ∈ S, (Real.log q : ℂ) * ((((vonMangoldt - primeLogAF) (N - q) : ℝ) : ℂ) *
        χ q ((N - q : ℕ) : ZMod q))‖
      ≤ ∑ q ∈ S, ‖(Real.log q : ℂ) * ((((vonMangoldt - primeLogAF) (N - q) : ℝ) : ℂ) *
        χ q ((N - q : ℕ) : ZMod q))‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ S, if N - q ∈ higherPrimePowers T then Real.log M * Real.log T else 0 :=
        sum_le_sum hterm
    _ = ((S.filter (fun q => N - q ∈ higherPrimePowers T)).card : ℝ) *
          (Real.log M * Real.log T) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ((higherPrimePowers T).card : ℝ) * (Real.log M * Real.log T) := by
        refine mul_le_mul_of_nonneg_right ?_
          (mul_nonneg (Real.log_natCast_nonneg M) (Real.log_natCast_nonneg T))
        have hcard : (S.filter (fun q => N - q ∈ higherPrimePowers T)).card ≤
            (higherPrimePowers T).card := by
          refine card_le_card_of_injOn (fun q => N - q) (fun q hq => (mem_filter.mp hq).2) ?_
          intro q1 hq1 q2 hq2 h
          have h1 := (mem_filter.mp (mem_filter.mp hq1).1).2.1
          have h2 := (mem_filter.mp (mem_filter.mp hq2).1).2.1
          simp only at h
          omega
        exact_mod_cast hcard
    _ = _ := by ring

theorem hpp_energy (X M : ℕ) (P : Finset ℕ) (χ : (p : ℕ) → DirichletCharacter ℂ p)
    (hPM : ∀ q ∈ P, q ≤ M) :
    quadEnergy X (fun N => logHalfRow P N χ (vonMangoldt - primeLogAF)) ≤
      (X : ℝ) * (Real.log M * Real.log (2 * X : ℕ) * (higherPrimePowers (2 * X)).card) ^ 2 := by
  unfold quadEnergy
  calc ∑ N ∈ Ioc X (2 * X), ‖logHalfRow P N χ (vonMangoldt - primeLogAF)‖ ^ 2
      ≤ ∑ _N ∈ Ioc X (2 * X),
          (Real.log M * Real.log (2 * X : ℕ) * (higherPrimePowers (2 * X)).card) ^ 2 := by
        refine sum_le_sum fun N hN => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        exact hpp_row_bound P N M (2 * X) χ hPM (mem_Ioc.mp hN).2
    _ = _ := by rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, show 2 * X - X = X by omega]


/-! ### From the frozen pair sum to the half rows -/

theorem logHalfRow_split (P : Finset ℕ) (k N : ℕ) (χ : (p : ℕ) → DirichletCharacter ℂ p)
    (f : ArithmeticFunction ℝ) :
    logHalfRow (P.filter (fun q => q ≤ k)) N χ f +
      logHalfRow (P.filter (fun q => ¬ q ≤ k)) N χ f = logHalfRow P N χ f := by
  unfold logHalfRow
  rw [filter_filter, filter_filter, ← sum_filter_add_sum_filter_not
    (P.filter (fun q => q < N ∧ N < 2 * q)) (fun q => q ≤ k), filter_filter, filter_filter]
  congr 2 <;> (congr 1; funext q; exact propext and_comm)

theorem pair_sum_complex (w : ℕ → ℝ)
    (hw1 : ∀ n : ℕ, n.Prime → w n = Real.log n)
    (hw0 : ∀ n : ℕ, ¬ n.Prime → w n = 0)
    (χf : ℕ → ℕ → ℝ)
    (hχ0 : ∀ p q : ℕ, q ∣ p → χf p q = 0)
    (hχ1 : ∀ p q : ℕ, ¬ q ∣ p → (∃ a : ℕ, a < q ∧ (a ^ (2 : ℕ)) % q = p % q) → χf p q = 1)
    (hχ2 : ∀ p q : ℕ, ¬ q ∣ p → ¬ (∃ a : ℕ, a < q ∧ (a ^ (2 : ℕ)) % q = p % q) →
      χf p q = -1)
    (X N : ℕ) (hN : N ∈ Ioc X (2 * X)) (h4 : 4 ∣ N) (h8 : 8 ≤ N) :
    ((∑ p ∈ Finset.range (N + 1), w p * w (N - p) * χf p (N - p) : ℝ) : ℂ) =
      2 * logHalfRow ((Ioc ((X + 1) / 2) (2 * X)).filter Nat.Prime) N quadChar primeLogAF := by
  have hNX := mem_Ioc.mp hN
  rw [pairSum_eq_two_half w hw0 χf hχ0 hχ1 hχ2 N h4 h8]
  push_cast
  congr 1
  unfold logHalfRow
  set T := ((Ioc ((X + 1) / 2) (2 * X)).filter Nat.Prime).filter
    (fun q => q < N ∧ N < 2 * q) with hT
  have hTsub : T ⊆ (range (N + 1)).filter (fun q => N < 2 * q) := by
    intro q hq
    simp only [hT, mem_filter, mem_Ioc, mem_range] at hq ⊢
    omega
  rw [← sum_subset hTsub]
  · refine sum_congr rfl fun q hq => ?_
    simp only [hT, mem_filter, mem_Ioc] at hq
    obtain ⟨⟨⟨hq1, hq2⟩, hqp⟩, hqN, hNq⟩ := hq
    have hq2' : q ≠ 2 := by omega
    have : Fact q.Prime := ⟨hqp⟩
    have hwq : w (N - q) = primeLogAF (N - q) := by
      rw [primeLogAF_apply]
      by_cases hp : (N - q).Prime
      · rw [ite_eq_left hp, hw1 _ hp]
      · rw [ite_eq_right hp, hw0 _ hp]
    rw [hw1 q hqp, hwq, frozen_eq_legendre χf hχ0 hχ1 hχ2 (q := q) (N - q),
      quadChar_natCast hq2' (N - q)]
    push_cast
    ring
  · intro q hq hqT
    simp only [hT, mem_filter, mem_Ioc, mem_range, not_and, not_lt] at hq hqT
    by_cases hqp : q.Prime
    · by_cases hrp : (N - q).Prime
      · exfalso
        have h2 := hrp.two_le
        exact absurd (hqT ⟨⟨by omega, by omega⟩, hqp⟩ (by omega)) (by omega)
      · rw [hw0 _ hrp]
        push_cast
        ring
    · rw [hw0 _ hqp]
      push_cast
      ring

theorem energy_two_mul (X : ℕ) (z : ℕ → ℂ) :
    quadEnergy X (fun N => 2 * z N) = 4 * quadEnergy X z := by
  unfold quadEnergy
  rw [mul_sum]
  refine sum_congr rfl fun N _ => ?_
  rw [norm_mul, mul_pow]
  norm_num

theorem rpow_sq_eq (x : ℝ) (hx : 0 ≤ x) (a : ℝ) : (x ^ a) ^ 2 = x ^ (2 * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  ring_nf

theorem log_two_mul_le (d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1 / 4) (x : ℝ) (hx : 1 ≤ x) :
    Real.log (2 * x) ≤ (8 / d) * x ^ (d / 4) := by
  have h := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ 2 * x) (by positivity : 0 < d / 4)
  rw [Real.mul_rpow (by norm_num) (by linarith)] at h
  have h2 : (2 : ℝ) ^ (d / 4) ≤ 2 := by
    calc (2 : ℝ) ^ (d / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  have hxp : 0 ≤ x ^ (d / 4) := by positivity
  calc Real.log (2 * x) ≤ 2 ^ (d / 4) * x ^ (d / 4) / (d / 4) := h
    _ ≤ 2 * x ^ (d / 4) / (d / 4) := by gcongr
    _ = (8 / d) * x ^ (d / 4) := by field_simp; ring

/-- Assembly: the Type II bound for the half rows implies the frozen statement. -/
theorem frozen_of_typeII
    (hII : ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧
      ∀ X R : ℕ, X₀ ≤ X → X ≤ 4 * R → R ≤ 2 * X →
        ∀ P : Finset ℕ, P ⊆ Finset.Ioc R (2 * R) →
          (∀ p ∈ P, p.Prime) →
          ∀ χ : (p : ℕ) → DirichletCharacter ℂ p,
            (∀ p ∈ P, χ p ≠ 1) →
            (∀ p ∈ P, ∀ x : ZMod p, ‖χ p x‖ ≤ 1) →
            quadEnergy X (fun N => halfRow P N χ
              (quadBilinearTail (quadCutoff X) (quadCutoff X))) ≤
              C * (X : ℝ) ^ (3 - δ)) :
    QuadSign.FrozenStatement := by
  obtain ⟨CΛ, δΛ, hCΛ, hδΛ, _, XΛ, hXΛ, hΛ⟩ := vonMangoldt_energy hII
  unfold QuadSign.FrozenStatement
  intro w χf Q
  have hw1 : ∀ n : ℕ, n.Prime → w n = Real.log n := by
    intro n hn
    simp only [w]
    rw [ite_eq_left hn]
  have hw0 : ∀ n : ℕ, ¬ n.Prime → w n = 0 := by
    intro n hn
    simp only [w]
    rw [ite_eq_right hn]
  have hχ0 : ∀ p q : ℕ, q ∣ p → χf p q = 0 := by
    intro p q h
    simp only [χf]
    rw [ite_eq_left h]
  have hχ1 : ∀ p q : ℕ, ¬ q ∣ p → (∃ a : ℕ, a < q ∧ (a ^ (2 : ℕ)) % q = p % q) →
      χf p q = 1 := by
    intro p q h hs
    simp only [χf]
    rw [ite_eq_right h, ite_eq_left hs]
  have hχ2 : ∀ p q : ℕ, ¬ q ∣ p → ¬ (∃ a : ℕ, a < q ∧ (a ^ (2 : ℕ)) % q = p % q) →
      χf p q = -1 := by
    intro p q h hs
    simp only [χf]
    rw [ite_eq_right h, ite_eq_right hs]
  -- constants
  set d : ℝ := min δΛ (1 / 4) with hd
  have hd0 : 0 < d := lt_min hδΛ (by norm_num)
  have hd1 : d ≤ 1 / 4 := min_le_right _ _
  have hdΛ : d ≤ δΛ := min_le_left _ _
  set c : ℝ := (40 : ℝ) / (11 * Real.log 2) with hc
  have hc0 : 0 < c := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  set Cf : ℝ := 128 * CΛ * (8 / d) ^ 2 + 128 * c ^ 2 * (8 / d) ^ 4 with hCf
  refine ⟨Cf, d / 2, by positivity, by positivity, by linarith, max XΛ 8,
    le_max_of_le_right (by norm_num), fun X hX => ?_⟩
  have hXΛ' : XΛ ≤ X := (le_max_left _ _).trans hX
  have hX8 : 8 ≤ X := (le_max_right _ _).trans hX
  -- conductor sets
  set Pall := (Ioc ((X + 1) / 2) (2 * X)).filter Nat.Prime with hPall
  set P1 := Pall.filter (fun q => q ≤ X) with hP1
  set P2 := Pall.filter (fun q => ¬ q ≤ X) with hP2
  have hP1sub : P1 ⊆ Ioc ((X + 1) / 2) (2 * ((X + 1) / 2)) := by
    intro q hq
    simp only [hP1, hPall, mem_filter, mem_Ioc] at hq ⊢
    omega
  have hP2sub : P2 ⊆ Ioc X (2 * X) := by
    intro q hq
    simp only [hP2, hPall, mem_filter, mem_Ioc] at hq ⊢
    omega
  have hPprime : ∀ (Q' : Finset ℕ), Q' ⊆ Pall → ∀ p ∈ Q', p.Prime :=
    fun Q' h p hp => (mem_filter.mp (h hp)).2
  have hPne : ∀ (Q' : Finset ℕ), Q' ⊆ Pall → ∀ p ∈ Q', quadChar p ≠ 1 := by
    intro Q' h p hp
    have hp' := mem_filter.mp (h hp)
    have := (mem_Ioc.mp hp'.1).1
    exact quadChar_ne_one hp'.2 (by omega)
  have hP1all : P1 ⊆ Pall := filter_subset _ _
  have hP2all : P2 ⊆ Pall := filter_subset _ _
  have hPle : ∀ q ∈ Pall, q ≤ 2 * X := fun q hq => (mem_Ioc.mp (mem_filter.mp hq).1).2
  -- the frozen sum as an energy
  have hQN : ∀ N ∈ (Finset.Ioc X (2 * X)).filter
      (fun N => 4 ∣ N ∧ ¬ ∃ k : ℕ, k ^ (2 : ℕ) = N),
      (Q N) ^ 2 = ‖2 * (logHalfRow P1 N quadChar primeLogAF +
        logHalfRow P2 N quadChar primeLogAF)‖ ^ 2 := by
    intro N hN
    obtain ⟨hNI, h4, _⟩ := mem_filter.mp hN
    have h8 : 8 ≤ N := by have := (mem_Ioc.mp hNI).1; omega
    have hc := pair_sum_complex w hw1 hw0 χf hχ0 hχ1 hχ2 X N hNI h4 h8
    rw [hP1, hP2, logHalfRow_split Pall X N quadChar primeLogAF, ← hc,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  set Z : ℕ → ℂ := fun N => logHalfRow P1 N quadChar primeLogAF +
    logHalfRow P2 N quadChar primeLogAF with hZ
  have hsum : (∑ N ∈ (Finset.Ioc X (2 * X)).filter
      (fun N => 4 ∣ N ∧ ¬ ∃ k : ℕ, k ^ (2 : ℕ) = N), (Q N) ^ 2) ≤
      4 * quadEnergy X Z := by
    rw [sum_congr rfl hQN, ← energy_two_mul]
    unfold quadEnergy
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  -- per-window bounds
  have hXone : 1 ≤ X := by omega
  set L : ℝ := Real.log ((2 * X : ℕ) : ℝ) with hL
  have hL0 : 0 ≤ L := Real.log_natCast_nonneg _
  set H : ℝ := ((higherPrimePowers (2 * X)).card : ℝ) with hH
  have hwin : ∀ (Pw : Finset ℕ) (Rw : ℕ), Pw ⊆ Pall → Pw ⊆ Ioc Rw (2 * Rw) →
      X ≤ 4 * Rw → Rw ≤ 2 * X →
      quadEnergy X (fun N => logHalfRow Pw N quadChar primeLogAF) ≤
        2 * (4 * L ^ 2 * (CΛ * (X : ℝ) ^ (3 - δΛ)) + (X : ℝ) * (L * L * H) ^ 2) := by
    intro Pw Rw hPw hPwR hXR hRX
    have hsplitW : (fun N => logHalfRow Pw N quadChar primeLogAF) =
        fun N => logHalfRow Pw N quadChar vonMangoldt -
          logHalfRow Pw N quadChar (vonMangoldt - primeLogAF) := by
      funext N
      rw [← logHalfRow_sub, sub_sub_cancel]
    rw [hsplitW]
    refine (energy_sub_le X _ _).trans ?_
    have hM : ∀ q ∈ Pw, q ≤ 2 * X := fun q hq => hPle q (hPw hq)
    have hlog := logHalfRow_energy X (2 * X) Pw quadChar vonMangoldt hM (by omega)
      (CΛ * (X : ℝ) ^ (3 - δΛ))
      (fun j => hΛ X Rw hXΛ' hXR hRX _ ((filter_subset _ _).trans hPwR)
        (hPprime _ ((filter_subset _ _).trans hPw)) quadChar
        (hPne _ ((filter_subset _ _).trans hPw)))
      (hΛ X Rw hXΛ' hXR hRX Pw hPwR (hPprime _ hPw) quadChar (hPne _ hPw))
    have hpp := hpp_energy X (2 * X) Pw quadChar hM
    rw [← hL] at hlog
    rw [← hL, ← hH] at hpp
    exact mul_le_mul_of_nonneg_left (add_le_add hlog hpp) (by norm_num)
  have hZ1 := hwin P1 ((X + 1) / 2) hP1all hP1sub (by omega) (by omega)
  have hZ2 := hwin P2 X hP2all hP2sub (by omega) (by omega)
  have hZ12 : quadEnergy X Z ≤ 2 * (quadEnergy X (fun N => logHalfRow P1 N quadChar primeLogAF) +
      quadEnergy X (fun N => logHalfRow P2 N quadChar primeLogAF)) := energy_add_le X _ _
  -- numerics
  have hx1 : (1 : ℝ) ≤ X := by exact_mod_cast hXone
  have hx0 : (0 : ℝ) < X := by linarith
  have hLb : L ≤ (8 / d) * (X : ℝ) ^ (d / 4) := by
    rw [hL]
    push_cast
    exact log_two_mul_le d hd0 hd1 _ hx1
  have hxd4 : 0 ≤ (X : ℝ) ^ (d / 4) := by positivity
  have hL2 : L ^ 2 ≤ (8 / d) ^ 2 * (X : ℝ) ^ (d / 2) := by
    calc L ^ 2 ≤ ((8 / d) * (X : ℝ) ^ (d / 4)) ^ 2 := pow_le_pow_left₀ hL0 hLb 2
      _ = (8 / d) ^ 2 * ((X : ℝ) ^ (d / 4)) ^ 2 := by ring
      _ = (8 / d) ^ 2 * (X : ℝ) ^ (d / 2) := by rw [rpow_sq_eq _ hx0.le]; ring_nf
  have hL4 : L ^ 4 ≤ (8 / d) ^ 4 * (X : ℝ) ^ d := by
    calc L ^ 4 = (L ^ 2) ^ 2 := by ring
      _ ≤ ((8 / d) ^ 2 * (X : ℝ) ^ (d / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) hL2 2
      _ = (8 / d) ^ 4 * ((X : ℝ) ^ (d / 2)) ^ 2 := by ring
      _ = (8 / d) ^ 4 * (X : ℝ) ^ d := by rw [rpow_sq_eq _ hx0.le]; ring_nf
  have hHb : H ≤ 2 * c * (X : ℝ) ^ ((31 : ℝ) / 40) := by
    have h := higherPrimePowers_card_rpow (2 * X)
    rw [← hH, ← hc] at h
    refine h.trans ?_
    push_cast
    rw [Real.mul_rpow (by norm_num) hx0.le]
    have h2 : (2 : ℝ) ^ ((31 : ℝ) / 40) ≤ 2 := by
      calc (2 : ℝ) ^ ((31 : ℝ) / 40) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    calc c * (2 ^ ((31 : ℝ) / 40) * (X : ℝ) ^ ((31 : ℝ) / 40))
        ≤ c * (2 * (X : ℝ) ^ ((31 : ℝ) / 40)) := by gcongr
      _ = 2 * c * (X : ℝ) ^ ((31 : ℝ) / 40) := by ring
  have hH0 : 0 ≤ H := Nat.cast_nonneg _
  have hH2 : H ^ 2 ≤ 4 * c ^ 2 * (X : ℝ) ^ ((31 : ℝ) / 20) := by
    calc H ^ 2 ≤ (2 * c * (X : ℝ) ^ ((31 : ℝ) / 40)) ^ 2 := pow_le_pow_left₀ hH0 hHb 2
      _ = 4 * c ^ 2 * ((X : ℝ) ^ ((31 : ℝ) / 40)) ^ 2 := by ring
      _ = 4 * c ^ 2 * (X : ℝ) ^ ((31 : ℝ) / 20) := by rw [rpow_sq_eq _ hx0.le]; ring_nf
  -- term A: `L² X^(3-δΛ) ≤ (8/d)² X^(3-d/2)`
  have hA : L ^ 2 * (X : ℝ) ^ (3 - δΛ) ≤ (8 / d) ^ 2 * (X : ℝ) ^ (3 - d / 2) := by
    have h1 : (X : ℝ) ^ (3 - δΛ) ≤ (X : ℝ) ^ (3 - d) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    calc L ^ 2 * (X : ℝ) ^ (3 - δΛ) ≤ ((8 / d) ^ 2 * (X : ℝ) ^ (d / 2)) * (X : ℝ) ^ (3 - d) :=
          mul_le_mul hL2 h1 (by positivity) (by positivity)
      _ = (8 / d) ^ 2 * ((X : ℝ) ^ (d / 2) * (X : ℝ) ^ (3 - d)) := by ring
      _ = (8 / d) ^ 2 * (X : ℝ) ^ (3 - d / 2) := by
          rw [← Real.rpow_add hx0]
          ring_nf
  -- term B: `X L⁴ H² ≤ 4c²(8/d)⁴ X^(3-d/2)`
  have hB : (X : ℝ) * (L * L * H) ^ 2 ≤ 4 * c ^ 2 * (8 / d) ^ 4 * (X : ℝ) ^ (3 - d / 2) := by
    have he : (X : ℝ) * (L * L * H) ^ 2 = (X : ℝ) * L ^ 4 * H ^ 2 := by ring
    rw [he]
    have hexp : (X : ℝ) * (X : ℝ) ^ d * (X : ℝ) ^ ((31 : ℝ) / 20) ≤ (X : ℝ) ^ (3 - d / 2) := by
      calc (X : ℝ) * (X : ℝ) ^ d * (X : ℝ) ^ ((31 : ℝ) / 20)
          = (X : ℝ) ^ ((1 : ℝ) + d + (31 : ℝ) / 20) := by
            rw [Real.rpow_add hx0, Real.rpow_add hx0, Real.rpow_one]
        _ ≤ (X : ℝ) ^ (3 - d / 2) :=
            Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    calc (X : ℝ) * L ^ 4 * H ^ 2
        ≤ (X : ℝ) * ((8 / d) ^ 4 * (X : ℝ) ^ d) * (4 * c ^ 2 * (X : ℝ) ^ ((31 : ℝ) / 20)) := by
          gcongr
      _ = 4 * c ^ 2 * (8 / d) ^ 4 * ((X : ℝ) * (X : ℝ) ^ d * (X : ℝ) ^ ((31 : ℝ) / 20)) := by
          ring
      _ ≤ 4 * c ^ 2 * (8 / d) ^ 4 * (X : ℝ) ^ (3 - d / 2) := by gcongr
  -- combine
  show _ ≤ Cf * (X : ℝ) ^ (3 - d / 2)
  refine hsum.trans ?_
  have hxp : 0 ≤ (X : ℝ) ^ (3 - d / 2) := by positivity
  have hfinal : 4 * quadEnergy X Z ≤
      32 * (4 * CΛ * (L ^ 2 * (X : ℝ) ^ (3 - δΛ)) + (X : ℝ) * (L * L * H) ^ 2) := by
    linarith only [hZ12, hZ1, hZ2]
  refine hfinal.trans ?_
  have hA' := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 128 * CΛ)
  rw [hCf]
  linarith only [hA', hB]

end

end QuadSign
