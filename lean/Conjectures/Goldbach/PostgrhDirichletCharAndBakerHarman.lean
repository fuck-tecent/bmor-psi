import Mathlib
import Conjectures.NegMoments.ExpsumUniformGrhClosure
import Conjectures.Goldbach.LinnikK3GrhOutsideL2Mass.SharpMajorArc

/-!
Skeleton for L-goldbach-postgrh-dirichlet-char-and-baker-harman.

The frozen statement is GRH implies A and B and C and D.
* A : `partA` (twisted psi bound, from `LinnikK3Outside.twistedPrefix`).
* B : `partB` (twisted Moebius bound uniform in q), assembled from
  `prim_pointwise`, `modOne_pointwise`, `Aql_le_rpow`, `not_isPrimitive_of_eq_two`,
  `all_pointwise`, `W2_weighted_integral`, `perron_moebius_bound`.
* C : `partC`, assembled from `coprime_part` and `noncoprime_part`.
* D : `partD` (Baker-Harman exponent, from `Conjectures.NegMoments.ExpsumUniformGrhClosure`).
-/

namespace PgdcBh

/-! ### Part A -/

set_option maxHeartbeats 1000000 in
theorem partA
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ Y : ℕ, 2 ≤ Y →
        ‖Finset.sum (Finset.Icc 1 Y)
            (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q))‖ ≤
          C₁ * Real.sqrt (Y : ℝ) * (Real.log ((q : ℝ) * (Y : ℝ))) ^ 2 := by
  classical
  obtain ⟨C, hC, hT⟩ := LinnikK3Outside.twistedPrefix hGRH
  refine ⟨4 * C, by positivity, ?_⟩
  intro q _ χ hχ Y hY
  have h1 := hT q χ Y hY
  have hP : GoldbachProgression.principalMainTerm χ Y = 0 := by
    simp [GoldbachProgression.principalMainTerm, hχ]
  rw [hP, sub_zero] at h1
  have hsum : GoldbachProgression.twistedVonMangoldt χ Y =
      Finset.sum (Finset.Icc 1 Y)
        (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q)) := by
    unfold GoldbachProgression.twistedVonMangoldt
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [Nat.cast_zero, ArithmeticFunction.map_zero, Complex.ofReal_zero, mul_zero,
      zero_add]
    apply Finset.sum_congr (by ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega)
    intro n _; ring
  rw [hsum] at h1
  have hYR : (2 : ℝ) ≤ Y := by exact_mod_cast hY
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hqY : (2 : ℝ) ≤ q * Y := by nlinarith
  have hlogpos : 0 ≤ Real.log (q * Y) := Real.log_nonneg (by linarith)
  have hlog2 : Real.log (2 * q * Y) ≤ 2 * Real.log (q * Y) := by
    rw [mul_assoc, Real.log_mul (by norm_num) (by positivity)]
    have : Real.log 2 ≤ Real.log (q * Y) := Real.log_le_log (by norm_num) hqY
    linarith
  have hlog0 : 0 ≤ Real.log (2 * q * Y) := Real.log_nonneg (by nlinarith)
  calc _ ≤ C * Real.sqrt Y * Real.log (2 * q * Y) ^ 2 := h1
    _ ≤ C * Real.sqrt Y * (2 * Real.log (q * Y)) ^ 2 := by
        gcongr
    _ = 4 * C * Real.sqrt Y * Real.log (q * Y) ^ 2 := by ring

/-! ### Part C -/

theorem C1_rep (q : ℕ) (a : ℤ) (hq : 1 ≤ q) :
    ∃ b : ℕ, ∃ k : ℤ, 1 ≤ b ∧ b ≤ q ∧ a = (b : ℤ) + (q : ℤ) * k := by
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hr0 : 0 ≤ Int.emod (a - 1) (q : ℤ) := Int.emod_nonneg _ hqZ.ne'
  have hrq : Int.emod (a - 1) (q : ℤ) < q := Int.emod_lt_of_pos _ hqZ
  have hdiv : (q : ℤ) * Int.ediv (a - 1) (q : ℤ) + Int.emod (a - 1) (q : ℤ) = a - 1 :=
    Int.mul_ediv_add_emod _ _
  refine ⟨(Int.emod (a - 1) (q : ℤ)).toNat + 1, Int.ediv (a - 1) (q : ℤ), by omega, ?_, ?_⟩
  · have h1 : (((Int.emod (a - 1) (q : ℤ)).toNat + 1 : ℕ) : ℤ) ≤ (q : ℤ) := by
      push_cast; rw [Int.toNat_of_nonneg hr0]; omega
    exact_mod_cast h1
  · push_cast; rw [Int.toNat_of_nonneg hr0]; linarith

theorem C1_cop (q b : ℕ) (a k : ℤ) (hab : a = (b : ℤ) + (q : ℤ) * k)
    (hgcd : Int.gcd a q = 1) : Nat.Coprime b q := by
  have h1 : Int.gcd ((b : ℤ) + (q : ℤ) * k) (q : ℤ) = 1 := by rw [← hab]; exact hgcd
  rw [Int.gcd_add_mul_left_left, Int.gcd_natCast_natCast] at h1
  exact h1

theorem C1_phase (q b : ℕ) (a k : ℤ) (hq : 1 ≤ q) (hab : a = (b : ℤ) + (q : ℤ) * k) (n : ℕ) :
    Complex.exp (((2 * Real.pi * ((a : ℝ) * (n : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I) =
        LinnikK3Outside.e ((n : ℝ) * ((b : ℝ) / (q : ℝ) + 0)) := by
  have hqR : (q : ℝ) ≠ 0 := by
    have : (0 : ℝ) < q := by exact_mod_cast hq
    exact this.ne'
  have hsplit : (a : ℝ) * (n : ℝ) / (q : ℝ) =
      (n : ℝ) * ((b : ℝ) / (q : ℝ) + 0) + (((n : ℤ) * k : ℤ) : ℝ) := by
    have haR : (a : ℝ) = (b : ℝ) + (q : ℝ) * (k : ℝ) := by
      rw [hab]; push_cast; ring
    rw [haR]
    push_cast
    field_simp
    ring
  change LinnikK3Outside.e ((a : ℝ) * (n : ℝ) / (q : ℝ)) = _
  rw [hsplit, LinnikK3Outside.e_add, LinnikK3Outside.e_int, mul_one]

/-- Coprime part of the exponential sum at a/q: one term of
`LinnikK3Outside.coprime_major_row` at beta = 0. -/
theorem coprime_part
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x q : ℕ) (a : ℤ), 2 ≤ x → 1 ≤ q → Int.gcd a q = 1 →
      ‖(∑ n ∈ (Finset.Icc 1 x).filter (fun n => Nat.Coprime n q),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * ((a : ℝ) * (n : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I)) -
        (((ArithmeticFunction.moebius q : ℤ) : ℂ) / ((Nat.totient q : ℕ) : ℂ)) * (x : ℂ)‖ ≤
        C * Real.sqrt (q : ℝ) * Real.sqrt (x : ℝ) *
          (Real.log (2 * (q : ℝ) * (x : ℝ))) ^ 2 := by
  obtain ⟨C, hC, hrow⟩ := LinnikK3Outside.coprime_major_row hGRH
  refine ⟨C, hC, ?_⟩
  intro x q a hx hq hgcd
  have : NeZero q := ⟨by omega⟩
  obtain ⟨b, k, hb1, hbq, hab⟩ := C1_rep q a hq
  have hbmem : b ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q) := by
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hb1, hbq⟩, C1_cop q b a k hab hgcd⟩
  have hsum :
      (∑ n ∈ (Finset.Icc 1 x).filter (fun n => Nat.Coprime n q),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * ((a : ℝ) * (n : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I)) =
        LinnikK3Outside.coprimeSharpSum q x ((b : ℝ) / (q : ℝ) + 0) := by
    unfold LinnikK3Outside.coprimeSharpSum
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [C1_phase q b a k hq hab n]
  have hD : LinnikK3Outside.D x 0 = (x : ℂ) := by
    simp [LinnikK3Outside.D, LinnikK3Outside.e]
  have hcoef : (((ArithmeticFunction.moebius q : ℤ) : ℂ) / ((Nat.totient q : ℕ) : ℂ)) * (x : ℂ) =
      ((LinnikK3Outside.coefficient q : ℝ) : ℂ) * LinnikK3Outside.D x 0 := by
    rw [hD]
    unfold LinnikK3Outside.coefficient
    push_cast
    ring
  rw [hsum, hcoef]
  have hrow0 := hrow q x hx 0
  have hle : ‖LinnikK3Outside.coprimeSharpSum q x ((b : ℝ) / (q : ℝ) + 0) -
        (LinnikK3Outside.coefficient q : ℂ) * LinnikK3Outside.D x 0‖ ^ 2 ≤
      ∑ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q),
        ‖LinnikK3Outside.coprimeSharpSum q x ((a : ℝ) / (q : ℝ) + 0) -
          (LinnikK3Outside.coefficient q : ℂ) * LinnikK3Outside.D x 0‖ ^ 2 :=
    Finset.single_le_sum (f := fun a : ℕ =>
        ‖LinnikK3Outside.coprimeSharpSum q x ((a : ℝ) / (q : ℝ) + 0) -
          (LinnikK3Outside.coefficient q : ℂ) * LinnikK3Outside.D x 0‖ ^ 2)
      (fun i _ => sq_nonneg _) hbmem
  have hsq := hle.trans hrow0
  have hz : (1 + 2 * Real.pi * (x : ℝ) * |(0 : ℝ)|) = 1 := by simp
  rw [hz, mul_one] at hsq
  have hpos : 0 ≤ C * Real.sqrt (q : ℝ) * Real.sqrt (x : ℝ) *
      (Real.log (2 * (q : ℝ) * (x : ℝ))) ^ 2 := by
    have := hC.le
    have h1 := Real.sqrt_nonneg (q : ℝ)
    have h2 := Real.sqrt_nonneg (x : ℝ)
    have h3 := sq_nonneg (Real.log (2 * (q : ℝ) * (x : ℝ)))
    exact mul_nonneg (mul_nonneg (mul_nonneg this h1) h2) h3
  apply le_of_sq_le_sq _ hpos
  calc _ ≤ (q : ℝ) * (C * Real.sqrt (x : ℝ) * Real.log (2 * (q : ℝ) * (x : ℝ)) ^ 2) ^ 2 := hsq
    _ = (Real.sqrt (q : ℝ)) ^ 2 *
          (C * Real.sqrt (x : ℝ) * Real.log (2 * (q : ℝ) * (x : ℝ)) ^ 2) ^ 2 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    _ = _ := by ring

/-- C2 helper: the principal character mod q is the coprimality indicator. -/
theorem C2_principal_apply {q : ℕ} [NeZero q] (k : ℕ) :
    (1 : DirichletCharacter ℂ q) (k : ZMod q) = if Nat.Coprime k q then 1 else 0 := by
  split_ifs with h
  · exact MulChar.one_apply ((ZMod.isUnit_iff_coprime k q).mpr h)
  · exact MulChar.map_nonunit _ (fun hu => h ((ZMod.isUnit_iff_coprime k q).mp hu))

/-- C2 helper: the principal twisted psi is the coprime von Mangoldt sum. -/
theorem C2_twisted_one {q : ℕ} [NeZero q] (X : ℕ) :
    GoldbachProgression.twistedVonMangoldt (1 : DirichletCharacter ℂ q) X =
      ((∑ n ∈ (Finset.Icc 1 X).filter (fun n => Nat.Coprime n q),
        ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
  unfold GoldbachProgression.twistedVonMangoldt
  rw [Finset.sum_filter, Complex.ofReal_sum]
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  simp only [Nat.cast_zero, ArithmeticFunction.map_zero, Complex.ofReal_zero, mul_zero,
    zero_add]
  apply Finset.sum_congr (by ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega)
  intro n _
  rw [C2_principal_apply]
  split_ifs <;> simp

/-- The prime powers sharing a factor with q carry little von Mangoldt mass. -/
theorem noncoprime_part
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x q : ℕ), 2 ≤ x → 1 ≤ q →
      ∑ n ∈ (Finset.Icc 1 x).filter (fun n => ¬ Nat.Coprime n q),
          ArithmeticFunction.vonMangoldt n ≤
        C * Real.sqrt (x : ℝ) * (Real.log (2 * (q : ℝ) * (x : ℝ))) ^ 2 := by
  obtain ⟨C, hC, hT⟩ := LinnikK3Outside.twistedPrefix hGRH
  refine ⟨2 * C, by positivity, ?_⟩
  intro x q hx hq
  have : NeZero q := ⟨by omega⟩
  have h1 := hT 1 (1 : DirichletCharacter ℂ 1) x hx
  have hq1 := hT q (1 : DirichletCharacter ℂ q) x hx
  have hP1 : GoldbachProgression.principalMainTerm (1 : DirichletCharacter ℂ 1) x = x := by
    simp [GoldbachProgression.principalMainTerm]
  have hPq : GoldbachProgression.principalMainTerm (1 : DirichletCharacter ℂ q) x = x := by
    simp [GoldbachProgression.principalMainTerm]
  rw [hP1, C2_twisted_one] at h1
  rw [hPq, C2_twisted_one] at hq1
  have hfull : (Finset.Icc 1 x).filter (fun n => Nat.Coprime n 1) = Finset.Icc 1 x :=
    Finset.filter_true_of_mem (fun n _ => Nat.coprime_one_right n)
  rw [hfull] at h1
  set A := ∑ n ∈ Finset.Icc 1 x, ArithmeticFunction.vonMangoldt n with hA
  set B := ∑ n ∈ (Finset.Icc 1 x).filter (fun n => Nat.Coprime n q),
    ArithmeticFunction.vonMangoldt n with hB
  set N := ∑ n ∈ (Finset.Icc 1 x).filter (fun n => ¬ Nat.Coprime n q),
    ArithmeticFunction.vonMangoldt n with hN
  have hsplit : B + N = A := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 x)
    (fun n => Nat.Coprime n q) (fun n => ArithmeticFunction.vonMangoldt n)
  have hN' : ((N : ℝ) : ℂ) = (((A : ℝ) : ℂ) - (x : ℂ)) - (((B : ℝ) : ℂ) - (x : ℂ)) := by
    rw [← hsplit]; push_cast; ring
  have hNabs : N ≤ ‖((N : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self N
  have hxR : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hL1 : 0 ≤ Real.log (2 * ((1 : ℕ) : ℝ) * (x : ℝ)) :=
    Real.log_nonneg (by push_cast; nlinarith)
  have hLle : Real.log (2 * ((1 : ℕ) : ℝ) * (x : ℝ)) ≤ Real.log (2 * (q : ℝ) * (x : ℝ)) :=
    Real.log_le_log (by push_cast; nlinarith) (by push_cast; nlinarith)
  have hsx : 0 ≤ Real.sqrt (x : ℝ) := Real.sqrt_nonneg _
  have hsq : Real.log (2 * ((1 : ℕ) : ℝ) * (x : ℝ)) ^ 2 ≤
      Real.log (2 * (q : ℝ) * (x : ℝ)) ^ 2 := pow_le_pow_left₀ hL1 hLle 2
  calc N ≤ ‖((N : ℝ) : ℂ)‖ := hNabs
    _ ≤ ‖((A : ℝ) : ℂ) - (x : ℂ)‖ + ‖((B : ℝ) : ℂ) - (x : ℂ)‖ := by
        rw [hN']; exact norm_sub_le _ _
    _ ≤ C * Real.sqrt (x : ℝ) * Real.log (2 * ((1 : ℕ) : ℝ) * (x : ℝ)) ^ 2 +
        C * Real.sqrt (x : ℝ) * Real.log (2 * (q : ℝ) * (x : ℝ)) ^ 2 := add_le_add h1 hq1
    _ ≤ C * Real.sqrt (x : ℝ) * Real.log (2 * (q : ℝ) * (x : ℝ)) ^ 2 +
        C * Real.sqrt (x : ℝ) * Real.log (2 * (q : ℝ) * (x : ℝ)) ^ 2 := by
        gcongr
    _ = 2 * C * Real.sqrt (x : ℝ) * Real.log (2 * (q : ℝ) * (x : ℝ)) ^ 2 := by ring

theorem partC
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ (x q : ℕ) (a : ℤ), 2 ≤ x → 1 ≤ q → (q : ℝ) ≤ Real.sqrt (x : ℝ) →
      Int.gcd a q = 1 →
        ‖Finset.sum (Finset.Icc 1 x) (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * ((a : ℝ) * (n : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I)) -
          (((ArithmeticFunction.moebius q : ℤ) : ℂ) / ((Nat.totient q : ℕ) : ℂ)) * (x : ℂ)‖ ≤
        C₃ * Real.sqrt ((q : ℝ) * (x : ℝ)) * (Real.log (x : ℝ)) ^ 3 := by
  obtain ⟨C1, hC1, h1⟩ := coprime_part hGRH
  obtain ⟨C2, hC2, h2⟩ := noncoprime_part hGRH
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(C1 + C2) * (25 / 4) / Real.log 2, by positivity, ?_⟩
  intro x q a hx hq hqx hgcd
  set f : ℕ → ℂ := fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
    Complex.exp (((2 * Real.pi * ((a : ℝ) * (n : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I) with hf
  set M : ℂ := (((ArithmeticFunction.moebius q : ℤ) : ℂ) / ((Nat.totient q : ℕ) : ℂ)) * (x : ℂ)
    with hM
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 x)
    (fun n => Nat.Coprime n q) f
  have hA := h1 x q a hx hq hgcd
  have hB := h2 x q hx hq
  set A := ∑ n ∈ (Finset.Icc 1 x).filter (fun n => Nat.Coprime n q), f n with hAdef
  set B := ∑ n ∈ (Finset.Icc 1 x).filter (fun n => ¬ Nat.Coprime n q), f n with hBdef
  have hBn : ‖B‖ ≤ ∑ n ∈ (Finset.Icc 1 x).filter (fun n => ¬ Nat.Coprime n q),
      ArithmeticFunction.vonMangoldt n := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_))
    simp only [f, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have hxR : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  set L := Real.log (2 * (q : ℝ) * (x : ℝ)) with hL
  have hlx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hxR
  have hL0 : 0 ≤ L := Real.log_nonneg (by nlinarith)
  have hsx : 0 ≤ Real.sqrt (x : ℝ) := Real.sqrt_nonneg _
  have hLle : L ≤ (5 / 2) * Real.log x := by
    have hx0 : (0 : ℝ) < x := by linarith
    have hsxp : 0 < Real.sqrt (x : ℝ) := Real.sqrt_pos.mpr hx0
    have h2a : 2 * (q : ℝ) * x ≤ 2 * Real.sqrt x * x := by nlinarith
    have h2b : 2 * Real.sqrt (x : ℝ) * x ≤ x * x * Real.sqrt x := by
      have := mul_le_mul_of_nonneg_right hxR (mul_nonneg hsxp.le hx0.le)
      nlinarith
    have h3 := Real.log_le_log (by positivity) (h2a.trans h2b)
    have he : Real.log ((x : ℝ) * x * Real.sqrt x) = (5 / 2) * Real.log x := by
      rw [Real.log_mul (mul_pos hx0 hx0).ne' hsxp.ne', Real.log_mul hx0.ne' hx0.ne',
        Real.log_sqrt hx0.le]
      ring
    rw [he] at h3
    exact h3
  have hL2 : L ^ 2 ≤ (25 / 4) * Real.log x ^ 2 := by nlinarith
  have hl3 : Real.log x ^ 2 ≤ Real.log x ^ 3 / Real.log 2 := by
    rw [le_div_iff₀ hlog2]
    have : 0 ≤ Real.log x ^ 2 := sq_nonneg _
    nlinarith
  have hsqrt : Real.sqrt ((q : ℝ) * x) = Real.sqrt q * Real.sqrt x :=
    Real.sqrt_mul (by linarith) _
  have hsq1 : 1 ≤ Real.sqrt (q : ℝ) := Real.one_le_sqrt.mpr hqR
  calc ‖Finset.sum (Finset.Icc 1 x) f - M‖ = ‖(A - M) + B‖ := by
        rw [← hsplit]; ring_nf
    _ ≤ ‖A - M‖ + ‖B‖ := norm_add_le _ _
    _ ≤ C1 * Real.sqrt q * Real.sqrt x * L ^ 2 + C2 * Real.sqrt x * L ^ 2 := by
        gcongr
        exact hBn.trans hB
    _ ≤ (C1 + C2) * (Real.sqrt q * Real.sqrt x) * L ^ 2 := by
        have : C2 * Real.sqrt x * L ^ 2 ≤ C2 * (Real.sqrt q * Real.sqrt x) * L ^ 2 := by
          gcongr; nlinarith
        nlinarith
    _ ≤ (C1 + C2) * (Real.sqrt q * Real.sqrt x) * ((25 / 4) * (Real.log x ^ 3 / Real.log 2)) := by
        gcongr
        nlinarith
    _ = (C1 + C2) * (25 / 4) / Real.log 2 * Real.sqrt ((q : ℝ) * (x : ℝ)) *
          (Real.log (x : ℝ)) ^ 3 := by
        rw [hsqrt]; field_simp

/-! ### Part D -/

theorem partD
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∀ ε : ℝ, 0 < ε → ∃ C₄ : ℝ, 0 < C₄ ∧ ∀ (x : ℕ) (α : ℝ), 2 ≤ x →
      ‖Finset.sum (Finset.Icc 1 x) (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ) *
          Complex.exp (((2 * Real.pi * ((n : ℝ) * α) : ℝ) : ℂ) * Complex.I))‖ ≤
        C₄ * (x : ℝ) ^ ((3 : ℝ) / 4 + ε) := by
  intro ε hε
  obtain ⟨C, x0, hC, hx0, h⟩ := Conjectures.NegMoments.ExpsumUniformGrhClosure hGRH
  have hx0pos : 0 < x0 := lt_of_lt_of_le (Real.exp_pos 2) hx0
  set a : ℝ := 4 * ε / 3 with ha
  have hapos : 0 < a := by positivity
  refine ⟨C * a ^ (-((3 : ℝ) / 4)) + x0 ^ ((1 : ℝ) / 4) + 1, by positivity, ?_⟩
  intro x α hx
  have hxR : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hxpos : (0 : ℝ) < x := by linarith
  have hpow : (x : ℝ) ^ ((3 : ℝ) / 4) ≤ (x : ℝ) ^ ((3 : ℝ) / 4 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hpos34 : 0 ≤ (x : ℝ) ^ ((3 : ℝ) / 4 + ε) := by positivity
  have hpos34' : 0 ≤ (x : ℝ) ^ ((3 : ℝ) / 4) := by positivity
  have hA0 : 0 ≤ C * a ^ (-((3 : ℝ) / 4)) := by positivity
  have hB0 : 0 ≤ x0 ^ ((1 : ℝ) / 4) := by positivity
  by_cases hbig : x0 ≤ (x : ℝ)
  · have hsum : Finset.sum (Finset.Icc 1 x) (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ) *
          Complex.exp (((2 * Real.pi * ((n : ℝ) * α) : ℝ) : ℂ) * Complex.I)) =
        ∑ n ∈ Finset.Icc 1 ⌊(x : ℝ)⌋₊, ((ArithmeticFunction.moebius n : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ)) := by
      rw [Nat.floor_natCast]
      apply Finset.sum_congr rfl
      intro n _
      have e1 : ((ArithmeticFunction.moebius n : ℤ) : ℂ) =
          ((ArithmeticFunction.moebius n : ℝ) : ℂ) := (Complex.ofReal_intCast _).symm
      have e2 : (((2 * Real.pi * ((n : ℝ) * α) : ℝ) : ℂ) * Complex.I) =
          2 * Real.pi * Complex.I * (((n : ℝ) * α : ℝ) : ℂ) := by
        push_cast; ring
      rw [e1, e2]
    have h1 := (h (x : ℝ) α hbig).1
    rw [hsum]
    refine h1.trans ?_
    have hlog : Real.log x ≤ (x : ℝ) ^ a / a := Real.log_le_rpow_div hxpos.le hapos
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hl34 : (Real.log x) ^ ((3 : ℝ) / 4) ≤ ((x : ℝ) ^ a / a) ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow hlog0 hlog (by norm_num)
    have heq : ((x : ℝ) ^ a / a) ^ ((3 : ℝ) / 4) = a ^ (-((3 : ℝ) / 4)) * (x : ℝ) ^ ε := by
      rw [Real.div_rpow (by positivity) hapos.le, ← Real.rpow_mul hxpos.le]
      have hae : a * (3 / 4) = ε := by rw [ha]; ring
      rw [hae, Real.rpow_neg hapos.le, div_eq_inv_mul]
    rw [heq] at hl34
    have hsplit : (x : ℝ) ^ ((3 : ℝ) / 4 + ε) = (x : ℝ) ^ ((3 : ℝ) / 4) * (x : ℝ) ^ ε :=
      Real.rpow_add hxpos _ _
    calc C * (x : ℝ) ^ ((3 : ℝ) / 4) * (Real.log x) ^ ((3 : ℝ) / 4)
        ≤ C * (x : ℝ) ^ ((3 : ℝ) / 4) * (a ^ (-((3 : ℝ) / 4)) * (x : ℝ) ^ ε) :=
          mul_le_mul_of_nonneg_left hl34 (by positivity)
      _ = (C * a ^ (-((3 : ℝ) / 4))) * (x : ℝ) ^ ((3 : ℝ) / 4 + ε) := by
          rw [hsplit]; ring
      _ ≤ (C * a ^ (-((3 : ℝ) / 4)) + x0 ^ ((1 : ℝ) / 4) + 1) *
            (x : ℝ) ^ ((3 : ℝ) / 4 + ε) :=
          mul_le_mul_of_nonneg_right (by linarith) hpos34
  · replace hbig : (x : ℝ) < x0 := not_le.mp hbig
    have htriv : ‖Finset.sum (Finset.Icc 1 x) (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ) *
          Complex.exp (((2 * Real.pi * ((n : ℝ) * α) : ℝ) : ℂ) * Complex.I))‖ ≤ (x : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ n ∈ Finset.Icc 1 x, ‖((ArithmeticFunction.moebius n : ℤ) : ℂ) *
          Complex.exp (((2 * Real.pi * ((n : ℝ) * α) : ℝ) : ℂ) * Complex.I)‖ ≤ 1 := by
        intro n _
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      refine (Finset.sum_le_sum hterm).trans ?_
      simp
    have hq : (x : ℝ) = (x : ℝ) ^ ((1 : ℝ) / 4) * (x : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add hxpos]; norm_num
    have hq4 : (x : ℝ) ^ ((1 : ℝ) / 4) ≤ x0 ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow hxpos.le hbig.le (by norm_num)
    refine htriv.trans ?_
    calc (x : ℝ) = (x : ℝ) ^ ((1 : ℝ) / 4) * (x : ℝ) ^ ((3 : ℝ) / 4) := hq
      _ ≤ x0 ^ ((1 : ℝ) / 4) * (x : ℝ) ^ ((3 : ℝ) / 4 + ε) :=
          mul_le_mul hq4 hpow hpos34' hB0
      _ ≤ (C * a ^ (-((3 : ℝ) / 4)) + x0 ^ ((1 : ℝ) / 4) + 1) *
            (x : ℝ) ^ ((3 : ℝ) / 4 + ε) :=
          mul_le_mul_of_nonneg_right (by linarith) hpos34

/-! ### Part B: pointwise bounds for 1/L on the line Re s = 1/2 + eta -/

/-- B1: a copy of the private SmallBlockPointwise.dirFull_bound. -/
theorem B1_dirFull_bound {l : ℕ} (χ : DirichletCharacter ℂ l) {η h : ℝ}
    (hη : 0 < η) (hη2 : η ≤ 2) (hh : 0 < h) (t : ℝ) :
    -(CoarseBounds.dirFull χ η h t).re ≤ Real.exp h * (4 + 18 * SingleLineWeight.H (η * h)) := by
  let S := Finset.Icc 2 ⌊Real.exp h⌋₊
  let B := 4 + 18 * SingleLineWeight.H (η * h)
  have hL : 0 ≤ SingleLineWeight.H (η * h) := (MertensRH.H_pos (mul_pos hη hh)).le
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have hterm : ∀ n ∈ S, ‖(SingleLineMass.term η h n : ℂ) * χ (n : ZMod l) *
      SingleLinePrime.wave n t‖ ≤ B := by
    intro n hn
    obtain ⟨hn2, hnH⟩ := Finset.mem_Icc.mp hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hp : (0 : ℝ) < n := by linarith
    let y := Real.log (n : ℝ)
    have hy : 0 < y := Real.log_pos hn1
    have hyh : y ≤ h := (Real.log_le_iff_le_exp hp).mpr
      ((Nat.cast_le.mpr hnH).trans (Nat.floor_le (Real.exp_pos _).le))
    have hv := SingleLineWeight.weight_bound hh hy hyh hη hη2
    have he : Real.exp (-(η * y)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_pos hη hy])
    have hcor := mul_le_mul_of_nonneg_right
      (by nlinarith [sq_nonneg (y / h - 1 / 2)] : y / h * (1 - y / h) ≤ 1) hL
    have hb : SingleLineWeight.weight η h y ≤ B := by
      dsimp [B]; linear_combination hv + 4 * he + 18 * hcor
    have hlog : ArithmeticFunction.vonMangoldt n ≤ y := ArithmeticFunction.vonMangoldt_le_log
    have hs : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr hn1.le
    have hnw := SingleLineWeight.weight_nonneg hy.le hyh hη
    have hpos : 0 ≤ SingleLineMass.term η h n :=
      div_nonneg (mul_nonneg hnw ArithmeticFunction.vonMangoldt_nonneg)
        (mul_nonneg hy.le (Real.sqrt_nonneg _))
    have hphase : ‖SingleLinePrime.wave n t‖ = 1 :=
      SingleModulusHybrid.norm_dirWave (by omega) t
    have hχle : ‖χ (n : ZMod l)‖ ≤ 1 := χ.norm_le_one _
    rw [norm_mul, norm_mul, hphase, mul_one, Complex.norm_real, Real.norm_of_nonneg hpos]
    have h1 : SingleLineMass.term η h n * ‖χ (n : ZMod l)‖ ≤ SingleLineMass.term η h n :=
      mul_le_of_le_one_right hpos hχle
    refine h1.trans ?_
    unfold SingleLineMass.term
    rw [div_le_iff₀ (mul_pos hy (Real.sqrt_pos.mpr hp))]
    exact (mul_le_mul hb hlog ArithmeticFunction.vonMangoldt_nonneg hB).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hy.le hs) hB)
  have hcard : (S.card : ℝ) ≤ Real.exp h := by
    apply le_trans _ (Nat.floor_le (Real.exp_pos _).le)
    exact_mod_cast (show S.card ≤ ⌊Real.exp h⌋₊ by simp [S, Nat.card_Icc])
  apply le_trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
  apply le_trans (norm_sum_le ..)
  apply le_trans (Finset.sum_le_sum hterm)
  simpa using mul_le_mul_of_nonneg_right hcard hB

/-- B1: a copy of the private SmallBlockPointwise.gw_sum_eq_dirFull. -/
theorem B1_gw_sum_eq_dirFull {l : ℕ} (χ : DirichletCharacter ℂ l) {η h t : ℝ} :
    (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
      (((if |Real.log (n : ℝ)| ≤ h then Real.log (n : ℝ) * ∫ u in Set.Icc η 2,
          Real.sinh ((h - |Real.log (n : ℝ)|) * u) / (Real.cosh (h * u) - 1) else 0) *
        ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
        χ (n : ZMod l) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))) =
    CoarseBounds.dirFull χ η h t := by
  unfold CoarseBounds.dirFull
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨hn2, hnN⟩ := Finset.mem_Icc.mp hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlog := Real.log_pos hn1
  have hlog' : Real.log (n : ℝ) ≤ h :=
    (Real.log_le_iff_le_exp (by linarith)).mpr
      ((Nat.cast_le.mpr hnN).trans (Nat.floor_le (Real.exp_pos _).le))
  simp only [abs_of_pos hlog, hlog', ite_true, SingleLineMass.term, SingleLineWeight.weight,
    SingleLinePrime.wave]

/-- Primitive characters of conductor at least 3 (Guinand-Weil with a fixed h). -/
theorem prim_pointwise
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {η ε : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (l : ℕ) [NeZero l] (χ : DirichletCharacter ℂ l) (t : ℝ),
      3 ≤ l → χ.IsPrimitive →
        ‖(DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t))⁻¹‖ ≤
          K * ((l : ℝ) * (2 + |t|)) ^ ε := by
  obtain ⟨C_dir, hC_dir, hGW_dir⟩ := Conjectures.NegMoments.DirichletGuinandWeilInequality hGRH
  set h : ℝ := max 1 (max (1 / η) (1 / ε)) with hh_def
  have hh1 : 1 ≤ h := le_max_left _ _
  have hh0 : 0 < h := by linarith
  have hhη : 1 / η ≤ h := (le_max_left _ _).trans (le_max_right _ _)
  have hhε : 1 / ε ≤ h := (le_max_right _ _).trans (le_max_right _ _)
  have hηh : 1 ≤ η * h := by
    have h1 := mul_le_mul_of_nonneg_left hhη hη0.le
    rwa [mul_one_div_cancel hη0.ne'] at h1
  have hεh : 1 ≤ ε * h := by
    have h1 := mul_le_mul_of_nonneg_left hhε hε.le
    rwa [mul_one_div_cancel hε.ne'] at h1
  set H1 : ℝ := SingleLineWeight.H (η * h) with hH1_def
  have hH1_pos : 0 < H1 := MertensRH.H_pos (mul_pos hη0 hh0)
  have hH1_le : H1 ≤ 1 := by
    have h1 : H1 ≤ Real.log (1 + (η * h)⁻¹) :=
      SingleModulusHybrid.HLoss_le_log_one_add_inv (mul_pos hη0 hh0)
    have hinv : (η * h)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hηh
    have h2 : Real.log (1 + (η * h)⁻¹) ≤ Real.log 2 :=
      Real.log_le_log (by positivity) (by linarith only [hinv])
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [h1, h2, hlog2]
  have hH1h : H1 / h ≤ ε := by
    rw [div_le_iff₀ hh0]; linarith only [hH1_le, hεh]
  have hH1h1 : H1 / h ≤ 1 := by
    rw [div_le_iff₀ hh0]; linarith only [hH1_le, hh1]
  have hH1h2 : (1 + H1) / h ^ 2 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hH1_le, hh1]
  set M : ℝ := Real.exp h * 22 + 4 * C_dir with hM
  refine ⟨Real.exp M, Real.exp_pos _, ?_⟩
  intro l _ χ t hl3 hprim
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hl3r : (3 : ℝ) ≤ l := by exact_mod_cast hl3
  have hlt_pos : 0 < (l : ℝ) * (2 + |t|) := mul_pos hl0 (by positivity)
  have hDt0 : 0 ≤ Real.log ((l : ℝ) * (2 + |t|)) := by
    apply Real.log_nonneg
    nlinarith only [hl3r, abs_nonneg t]
  have hgw := hGW_dir l χ η h t hl3 hprim hη0 (by linarith only [hη1]) hh0
  dsimp only at hgw
  rw [B1_gw_sum_eq_dirFull χ] at hgw
  change -Real.log ‖DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t)‖ ≤
      Real.log ((l : ℝ) * (2 + |t|)) * H1 / h - (CoarseBounds.dirFull χ η h t).re +
      C_dir * (1 + H1 / h + (1 + H1) / h ^ 2) at hgw
  have hb := B1_dirFull_bound χ hη0 (by linarith only [hη1]) hh0 t
  have hb' : -(CoarseBounds.dirFull χ η h t).re ≤ Real.exp h * 22 := by
    refine hb.trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith only [hH1_le]) (Real.exp_pos h).le
  have hDt : Real.log ((l : ℝ) * (2 + |t|)) * H1 / h ≤
      ε * Real.log ((l : ℝ) * (2 + |t|)) := by
    rw [mul_div_assoc, mul_comm ε]
    exact mul_le_mul_of_nonneg_left hH1h hDt0
  have herr : C_dir * (1 + H1 / h + (1 + H1) / h ^ 2) ≤ 4 * C_dir := by
    have h4 : 1 + H1 / h + (1 + H1) / h ^ 2 ≤ 4 := by linarith only [hH1h1, hH1h2]
    have h5 := mul_le_mul_of_nonneg_left h4 hC_dir.le
    linarith only [h5]
  have hY : -Real.log ‖DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t)‖ ≤
      ε * Real.log ((l : ℝ) * (2 + |t|)) + M := by
    rw [hM]; linarith only [hgw, hb', hDt, herr]
  by_cases hL : DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t) = 0
  · rw [hL, inv_zero, norm_zero]
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hlt_pos.le _)
  have hpos_L : 0 < ‖DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t)‖ :=
    norm_pos_iff.mpr hL
  have hinv_eq : ‖(DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t))⁻¹‖ =
      Real.exp (-Real.log ‖DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t)‖) := by
    rw [norm_inv, Real.exp_neg, Real.exp_log hpos_L]
  rw [hinv_eq]
  calc Real.exp (-Real.log ‖DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t)‖)
      ≤ Real.exp (ε * Real.log ((l : ℝ) * (2 + |t|)) + M) := Real.exp_le_exp.mpr hY
    _ = Real.exp M * ((l : ℝ) * (2 + |t|)) ^ ε := by
      rw [Real.rpow_def_of_pos hlt_pos, ← Real.exp_add]
      congr 1
      ring

/-- B2 helper: minus the real part of a finite twisted sum is at most the sum of the
absolute values of its real coefficients. -/
theorem B2_neg_re_sum_le (S : Finset ℕ) (r : ℕ → ℝ) (t : ℝ) (hS : ∀ n ∈ S, 0 < n) :
    -(∑ n ∈ S, ((r n : ℝ) : ℂ) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re ≤
      ∑ n ∈ S, |r n| := by
  have h1 : -(∑ n ∈ S, ((r n : ℝ) : ℂ) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re ≤
      ‖∑ n ∈ S, ((r n : ℝ) : ℂ) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ := by
    have h2 := Complex.re_le_norm (-(∑ n ∈ S, ((r n : ℝ) : ℂ) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))))
    rw [Complex.neg_re, norm_neg] at h2
    exact h2
  refine h1.trans ((norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun n hn => ?_)))
  rw [norm_mul, Complex.norm_real, Complex.norm_natCast_cpow_of_pos (hS n hn)]
  simp

/-- B2 helper: a uniform bound for the inverse of zeta on the line Re s = 1/2 + eta. -/
theorem B2_zeta_inv_bound
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {η ε : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ,
      ‖(riemannZeta (SingleModulusHybrid.lineS η t))⁻¹‖ ≤ K * (2 + |t|) ^ ε := by
  obtain ⟨C, hC, hGW⟩ :=
    Conjectures.NegMoments.ZetaGuinandWeilInequality (ApAllModuli.GRH_implies_RH hGRH)
  set h : ℝ := 1 / ε + 1 / η with hh
  have hh0 : 0 < h := by positivity
  set H1 : ℝ := -Real.log (1 - Real.exp (-(η * h))) with hH1
  have hηh : 1 ≤ η * h := by
    rw [hh, mul_add, mul_one_div_cancel hη0.ne']
    have : 0 ≤ η * (1 / ε) := by positivity
    linarith
  have hx_le : Real.exp (-(η * h)) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    have h2 : 2 ≤ Real.exp (η * h) := by linarith [Real.add_one_le_exp (η * h)]
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h2
  have hx_pos : 0 < Real.exp (-(η * h)) := Real.exp_pos _
  have hH1_nn : 0 ≤ H1 := by
    rw [hH1, neg_nonneg]
    exact Real.log_nonpos (by linarith) (by linarith)
  have hH1_le : H1 ≤ 1 := by
    rw [hH1, neg_le]
    have h1 : Real.log (1 / 2) ≤ Real.log (1 - Real.exp (-(η * h))) :=
      Real.log_le_log (by norm_num) (by linarith)
    have h2 : Real.log (1 / 2) = - Real.log 2 := by rw [one_div, Real.log_inv]
    have h3 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hH1h : H1 / h ≤ ε := by
    rw [div_le_iff₀ hh0]
    have h4 : ε * h = 1 + ε / η := by rw [hh]; field_simp
    have h5 : 0 ≤ ε / η := by positivity
    nlinarith
  set bfun : ℝ → ℝ := fun y => if |y| ≤ h then y * ∫ u in Set.Icc η 2,
      Real.sinh ((h - |y|) * u) / (Real.cosh (h * u) - 1) else 0 with hbfun
  set B0 : ℝ := ∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
      |bfun (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n /
        (Real.log (n : ℝ) * Real.sqrt (n : ℝ))| with hB0
  set Q : ℝ := 1 + (1 + Real.exp (h / 2)) * (1 + H1) / h ^ 2 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set M : ℝ := B0 + C * (1 + H1 / h + (1 + H1) / h ^ 2 + Q) with hM
  have hlarge : ∀ t : ℝ, 10 ≤ |t| →
      ‖(riemannZeta (SingleModulusHybrid.lineS η t))⁻¹‖ ≤ Real.exp M * (2 + |t|) ^ ε := by
    intro t ht
    have hG : -Real.log ‖riemannZeta (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        Real.log (2 + |t|) * H1 / h -
          (∑ n ∈ Finset.Icc 2 ⌊Real.exp h⌋₊,
            ((bfun (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n /
              (Real.log (n : ℝ) * Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
              ((n : ℂ) ^ (-(t : ℂ) * Complex.I))).re +
          C * (1 + H1 / h + (1 + H1) / h ^ 2 + |t| ^ (-2 : ℤ) * Q) :=
      hGW η h t hη0 (by linarith) hh0 ht
    have hS := B2_neg_re_sum_le (Finset.Icc 2 ⌊Real.exp h⌋₊)
      (fun n : ℕ => bfun (Real.log (n : ℝ)) * ArithmeticFunction.vonMangoldt n /
        (Real.log (n : ℝ) * Real.sqrt (n : ℝ))) t
      (fun n hn => by simp only [Finset.mem_Icc] at hn; omega)
    have hPt : |t| ^ (-2 : ℤ) ≤ 1 := by
      rw [zpow_neg, zpow_two]
      exact inv_le_one_of_one_le₀ (by nlinarith [abs_nonneg t])
    have hPtQ : |t| ^ (-2 : ℤ) * Q ≤ Q := by
      have := mul_le_mul_of_nonneg_right hPt hQ0
      linarith
    have hDt : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
    have hDtH : Real.log (2 + |t|) * H1 / h ≤ ε * Real.log (2 + |t|) := by
      rw [mul_div_assoc]
      have := mul_le_mul_of_nonneg_left hH1h hDt
      linarith
    have hCQ : C * (1 + H1 / h + (1 + H1) / h ^ 2 + |t| ^ (-2 : ℤ) * Q) ≤
        C * (1 + H1 / h + (1 + H1) / h ^ 2 + Q) := by
      have := mul_le_mul_of_nonneg_left hPtQ hC.le
      nlinarith
    have hkey : -Real.log ‖riemannZeta (SingleModulusHybrid.lineS η t)‖ ≤
        ε * Real.log (2 + |t|) + M := by
      simp only [SingleModulusHybrid.lineS]
      rw [hM, hB0]
      linarith
    by_cases hz : riemannZeta (SingleModulusHybrid.lineS η t) = 0
    · rw [hz, inv_zero, norm_zero]; positivity
    · have hpos : 0 < ‖riemannZeta (SingleModulusHybrid.lineS η t)‖ := norm_pos_iff.mpr hz
      rw [norm_inv, ← Real.exp_log hpos, ← Real.exp_neg,
        Real.rpow_def_of_pos (by linarith [abs_nonneg t] : (0 : ℝ) < 2 + |t|), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
  have hcont : Continuous (fun t : ℝ => ‖(riemannZeta (SingleModulusHybrid.lineS η t))⁻¹‖) := by
    have hc := CoarseBounds.continuous_norm_Fg_lineS hGRH false (1 : DirichletCharacter ℂ 1)
      hη0 hη1
    refine hc.congr fun t => ?_
    simp only [ApAllModuli.Fg, Bool.false_eq_true, ite_false]
    rw [congrFun DirichletCharacter.LFunction_modOne_eq]
  obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := (-10 : ℝ)) (b := 10)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨Real.exp M + |M2|, by positivity, fun t => ?_⟩
  have hge1 : 1 ≤ (2 + |t|) ^ ε := Real.one_le_rpow (by linarith [abs_nonneg t]) hε.le
  by_cases ht : 10 ≤ |t|
  · refine (hlarge t ht).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg M2]) (by positivity)
  · have htI : t ∈ Set.Icc (-10 : ℝ) 10 := by
      rw [Set.mem_Icc]
      constructor
      · linarith [neg_abs_le t]
      · linarith [le_abs_self t]
    have h1 := hM2 t htI
    simp only [norm_norm] at h1
    calc ‖(riemannZeta (SingleModulusHybrid.lineS η t))⁻¹‖ ≤ M2 := h1
      _ ≤ |M2| := le_abs_self _
      _ ≤ |M2| * (2 + |t|) ^ ε := le_mul_of_one_le_right (abs_nonneg _) hge1
      _ ≤ (Real.exp M + |M2|) * (2 + |t|) ^ ε :=
          mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos M]) (by positivity)

/-- Level one, that is the Riemann zeta function. -/
theorem modOne_pointwise
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {η ε : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (l : ℕ) [NeZero l] (χ : DirichletCharacter ℂ l) (t : ℝ), l = 1 →
      ‖(DirichletCharacter.LFunction χ (SingleModulusHybrid.lineS η t))⁻¹‖ ≤
        K * (2 + |t|) ^ ε := by
  obtain ⟨K, hK, hb⟩ := B2_zeta_inv_bound hGRH hη0 hη1 hε
  refine ⟨K, hK, ?_⟩
  intro l _ χ t hl
  subst hl
  rw [DirichletCharacter.LFunction_modOne_eq]
  exact hb t

/-- Each Euler factor is positive. -/
theorem B3_factor_pos {p : ℕ} (hp : p.Prime) :
    0 < (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hsq : 1 < Real.sqrt (p : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have hinv : (Real.sqrt (p : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsq
  exact inv_pos.mpr (by linarith)

/-- Each Euler factor is at most 4 for small primes and at most p^eps for large ones. -/
theorem B3_factor_le {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) :
    (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ ≤
      (if p < max 4 ⌈(2 : ℝ) ^ (1 / ε)⌉₊ then (4 : ℝ) else 1) * (p : ℝ) ^ ε := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpow1 : 1 ≤ (p : ℝ) ^ ε := Real.one_le_rpow (by linarith) hε.le
  split_ifs with h
  · have hs : (4 / 3 : ℝ) ≤ Real.sqrt p := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; nlinarith
    have hspos : 0 < Real.sqrt (p : ℝ) := by linarith
    have hinv : (Real.sqrt (p : ℝ))⁻¹ ≤ 3 / 4 := by
      rw [inv_le_comm₀ hspos (by norm_num)]; norm_num; linarith
    have hf : (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ ≤ 4 := by
      apply inv_le_of_inv_le₀ (by norm_num); norm_num; linarith
    nlinarith
  · replace h := not_lt.mp h
    have hP4 : (4 : ℝ) ≤ p := by exact_mod_cast (le_max_left _ _).trans h
    have hPc : (2 : ℝ) ^ (1 / ε) ≤ p :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans h)
    have hs : (2 : ℝ) ≤ Real.sqrt p := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; nlinarith
    have hspos : 0 < Real.sqrt (p : ℝ) := by linarith
    have hinv : (Real.sqrt (p : ℝ))⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ hspos (by norm_num)]; norm_num; linarith
    have hf : (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ ≤ 2 := by
      apply inv_le_of_inv_le₀ (by norm_num); norm_num; linarith
    have hpe : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hε.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hPc hε.le
    simpa using hf.trans hpe

/-- Monotonicity of finite products of nonnegative reals. -/
theorem B3_prod_le_prod_real {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hga := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hfs (hfa.trans hga)

/-- A finite product of nonnegative reals commutes with a real power. -/
theorem B3_finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- The Euler factor loss of a change of level is at most C q^eps. -/
theorem Aql_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q l : ℕ, 1 ≤ q → ApAllModuli.Aql q l ≤ C * (q : ℝ) ^ ε := by
  refine ⟨(4 : ℝ) ^ (max 4 ⌈(2 : ℝ) ^ (1 / ε)⌉₊), by positivity, ?_⟩
  intro q l hq
  unfold ApAllModuli.Aql
  rw [Finset.prod_filter]
  have step1 : (∏ p ∈ q.primeFactors,
      (if ¬ p ∣ l then (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ else 1)) ≤
      ∏ p ∈ q.primeFactors,
        ((if p < max 4 ⌈(2 : ℝ) ^ (1 / ε)⌉₊ then (4 : ℝ) else 1) * (p : ℝ) ^ ε) := by
    apply B3_prod_le_prod_real
    · intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      by_cases h1 : p ∣ l
      · rw [ite_eq_right (not_not.mpr h1)]; norm_num
      · rw [ite_eq_left h1]; exact (B3_factor_pos hpr).le
    · intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      by_cases h1 : p ∣ l
      · rw [ite_eq_right (not_not.mpr h1)]
        have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
        have hpow1 : 1 ≤ (p : ℝ) ^ ε := Real.one_le_rpow (by linarith) hε.le
        have hg : (1 : ℝ) ≤ (if p < max 4 ⌈(2 : ℝ) ^ (1 / ε)⌉₊ then (4 : ℝ) else 1) := by
          split_ifs <;> norm_num
        nlinarith
      · rw [ite_eq_left h1]; exact B3_factor_le hε hpr
  refine step1.trans ?_
  rw [Finset.prod_mul_distrib]
  have hg : (∏ p ∈ q.primeFactors,
      (if p < max 4 ⌈(2 : ℝ) ^ (1 / ε)⌉₊ then (4 : ℝ) else 1)) ≤
      (4 : ℝ) ^ (max 4 ⌈(2 : ℝ) ^ (1 / ε)⌉₊) := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    apply pow_le_pow_right₀ (by norm_num)
    calc (q.primeFactors.filter (fun p => p < max 4 ⌈(2 : ℝ) ^ (1 / ε)⌉₊)).card
        ≤ (Finset.range (max 4 ⌈(2 : ℝ) ^ (1 / ε)⌉₊)).card := by
          apply Finset.card_le_card
          intro p hp
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      _ = max 4 ⌈(2 : ℝ) ^ (1 / ε)⌉₊ := Finset.card_range _
  have hpe : (∏ p ∈ q.primeFactors, (p : ℝ) ^ ε) ≤ (q : ℝ) ^ ε := by
    rw [← B3_finset_prod_rpow _ _ _ (fun p _ => Nat.cast_nonneg p)]
    apply Real.rpow_le_rpow (Finset.prod_nonneg fun p _ => Nat.cast_nonneg p) _ hε.le
    have hdvd : (∏ p ∈ q.primeFactors, p) ≤ q :=
      Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
    rw [← Nat.cast_prod]
    exact_mod_cast hdvd
  have hg0 : 0 ≤ ∏ p ∈ q.primeFactors,
      (if p < max 4 ⌈(2 : ℝ) ^ (1 / ε)⌉₊ then (4 : ℝ) else 1) :=
    Finset.prod_nonneg fun p _ => by split_ifs <;> norm_num
  exact mul_le_mul hg hpe (Finset.prod_nonneg fun p _ => by positivity) (by positivity)

/-- There is no primitive Dirichlet character of modulus 2. -/
theorem not_isPrimitive_of_eq_two {l : ℕ} (χ : DirichletCharacter ℂ l) (hl : l = 2) :
    ¬ χ.IsPrimitive := by
  subst hl
  have hsub : ∀ u : (ZMod 2)ˣ, u = 1 := by
    intro u
    ext
    have hu : (u : ZMod 2) ≠ 0 := Units.ne_zero u
    revert hu
    generalize (u : ZMod 2) = v
    revert v
    decide
  have h1 : χ = 1 := by
    ext u
    rw [hsub u]
    simp
  intro hp
  rw [h1] at hp
  unfold DirichletCharacter.IsPrimitive at hp
  rw [DirichletCharacter.conductor_one] at hp
  norm_num at hp

/-- Every character mod q: reduce to the primitive character and change level. -/
theorem all_pointwise
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {η ε : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
      ‖ApAllModuli.Fg false χ (SingleModulusHybrid.lineS η t)‖ ≤
        K * (q : ℝ) ^ (2 * ε) * (2 + |t|) ^ ε := by
  obtain ⟨K1, hK1, h1⟩ := prim_pointwise hGRH hη0 hη1 hε
  obtain ⟨K2, hK2, h2⟩ := modOne_pointwise hGRH hη0 hη1 hε
  obtain ⟨C, hC, hA⟩ := Aql_le_rpow hε
  refine ⟨C * (K1 + K2), by positivity, ?_⟩
  intro q _ ψ t
  set l := ψ.conductor with hl
  have hlq : l ∣ q := ψ.conductor_dvd_level
  have : NeZero l := ⟨ψ.conductor_ne_zero⟩
  set χ : DirichletCharacter ℂ l := ψ.primitiveCharacter with hχ
  have hprim : χ.IsPrimitive := ψ.primitiveCharacter_isPrimitive
  have hψ_eq : ψ = DirichletCharacter.changeLevel hlq χ :=
    ψ.changeLevel_primitiveCharacter.symm
  have hre : (SingleModulusHybrid.lineS η t).re = 1 / 2 + η := by
    simp [SingleModulusHybrid.lineS]
  have hs1 : χ ≠ 1 ∨ SingleModulusHybrid.lineS η t ≠ 1 := by
    refine Or.inr fun h => ?_
    have h' := congrArg Complex.re h
    rw [hre, Complex.one_re] at h'
    linarith
  have hchg := ApAllModuli.Fg_changeLevel_norm_le hlq false χ (by rw [hre]; linarith) hs1
  rw [← hψ_eq] at hchg
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hl0 : l ≠ 0 := NeZero.ne l
  have hlqle : l ≤ q := Nat.le_of_dvd (by omega) hlq
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hlR : (0 : ℝ) ≤ l := by positivity
  have hlqR : (l : ℝ) ≤ q := by exact_mod_cast hlqle
  have hT : (0 : ℝ) ≤ 2 + |t| := by positivity
  have hTε : (0 : ℝ) ≤ (2 + |t|) ^ ε := Real.rpow_nonneg hT _
  have hqε1 : (1 : ℝ) ≤ (q : ℝ) ^ ε := Real.one_le_rpow hqR hε.le
  have hF : ‖ApAllModuli.Fg false χ (SingleModulusHybrid.lineS η t)‖ ≤
      (K1 + K2) * (q : ℝ) ^ ε * (2 + |t|) ^ ε := by
    simp only [ApAllModuli.Fg, Bool.false_eq_true, ite_false]
    rcases (by omega : l = 1 ∨ l = 2 ∨ 3 ≤ l) with h | h | h
    · refine (h2 l χ t h).trans ?_
      have hK : K2 ≤ (K1 + K2) * (q : ℝ) ^ ε := by nlinarith
      exact mul_le_mul_of_nonneg_right hK hTε
    · exact absurd hprim (not_isPrimitive_of_eq_two χ h)
    · refine (h1 l χ t h hprim).trans ?_
      rw [Real.mul_rpow hlR hT]
      have hlε : (l : ℝ) ^ ε ≤ (q : ℝ) ^ ε := Real.rpow_le_rpow hlR hlqR hε.le
      have hK : K1 ≤ K1 + K2 := by linarith
      calc K1 * ((l : ℝ) ^ ε * (2 + |t|) ^ ε) ≤ (K1 + K2) * ((q : ℝ) ^ ε * (2 + |t|) ^ ε) := by
            gcongr
        _ = (K1 + K2) * (q : ℝ) ^ ε * (2 + |t|) ^ ε := by ring
  have hAq := hA q l hq1
  have hq0 : (0 : ℝ) < q := by linarith
  calc ‖ApAllModuli.Fg false ψ (SingleModulusHybrid.lineS η t)‖
      ≤ ApAllModuli.Aql q l * ‖ApAllModuli.Fg false χ (SingleModulusHybrid.lineS η t)‖ := hchg
    _ ≤ (C * (q : ℝ) ^ ε) * ((K1 + K2) * (q : ℝ) ^ ε * (2 + |t|) ^ ε) :=
        mul_le_mul hAq hF (norm_nonneg _) (by positivity)
    _ = C * (K1 + K2) * (q : ℝ) ^ (2 * ε) * (2 + |t|) ^ ε := by
        rw [two_mul, Real.rpow_add hq0]; ring

/-! ### Part B: Perron integral -/

/-- B5a helper: pointwise majorant for the weighted W2 kernel. -/
theorem B5a_pointwise {ε δ σ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hσ : 1 / 2 ≤ σ) (t : ℝ) :
    ‖ApAllModuli.W2 δ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (2 + |t|) ^ ε ≤
      ((3 * (2 : ℝ) ^ ε * (2 : ℝ) ^ (2 * ε) + 32 * (2 : ℝ) ^ ε) * (1 / δ) ^ (2 * ε)) *
        (1 + ‖t‖) ^ (-(1 + ε)) := by
  rw [Real.norm_eq_abs]
  set T : ℝ := 1 / δ with hTdef
  have hT0 : 0 < T := by positivity
  have hT1 : 1 ≤ T := by rw [hTdef, le_div_iff₀ hδ0]; linarith
  have hTδ : T * δ = 1 := by rw [hTdef]; field_simp
  set u : ℝ := 1 + |t| with hudef
  have hu1 : 1 ≤ u := by linarith [abs_nonneg t]
  have hu0 : 0 < u := by linarith
  have h2u : (2 + |t|) ^ ε ≤ (2 : ℝ) ^ ε * u ^ ε := by
    rw [← Real.mul_rpow (by norm_num) hu0.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg t]) hε0.le
  have hA1 : 0 ≤ (2 : ℝ) ^ ε := by positivity
  have hW0 : 0 ≤ ‖ApAllModuli.W2 δ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := norm_nonneg _
  have hP0 : 0 ≤ T ^ (2 * ε) * u ^ (-(1 + ε)) := by positivity
  by_cases ht : |t| ≤ T
  · have h1 := ApAllModuli.norm_W2_le_inv (t := t) hδ0 hσ
    have hstep : ‖ApAllModuli.W2 δ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (2 + |t|) ^ ε ≤
        3 / u * ((2 : ℝ) ^ ε * u ^ ε) :=
      mul_le_mul h1 h2u (by positivity) (by positivity)
    have hsplit : u ^ ε / u = u ^ (2 * ε) * u ^ (-(1 + ε)) := by
      rw [← Real.rpow_add hu0, show 2 * ε + -(1 + ε) = ε - 1 by ring,
        Real.rpow_sub_one hu0.ne']
    have hu2 : u ^ (2 * ε) ≤ (2 : ℝ) ^ (2 * ε) * T ^ (2 * ε) := by
      rw [← Real.mul_rpow (by norm_num) hT0.le]
      exact Real.rpow_le_rpow hu0.le (by linarith) (by positivity)
    calc ‖ApAllModuli.W2 δ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (2 + |t|) ^ ε
        ≤ 3 / u * ((2 : ℝ) ^ ε * u ^ ε) := hstep
      _ = 3 * (2 : ℝ) ^ ε * (u ^ ε / u) := by ring
      _ = 3 * (2 : ℝ) ^ ε * (u ^ (2 * ε) * u ^ (-(1 + ε))) := by rw [hsplit]
      _ ≤ 3 * (2 : ℝ) ^ ε * (((2 : ℝ) ^ (2 * ε) * T ^ (2 * ε)) * u ^ (-(1 + ε))) := by
          gcongr
      _ = (3 * (2 : ℝ) ^ ε * (2 : ℝ) ^ (2 * ε)) * (T ^ (2 * ε) * u ^ (-(1 + ε))) := by ring
      _ ≤ (3 * (2 : ℝ) ^ ε * (2 : ℝ) ^ (2 * ε) + 32 * (2 : ℝ) ^ ε) *
            (T ^ (2 * ε) * u ^ (-(1 + ε))) := by
          apply mul_le_mul_of_nonneg_right _ hP0
          linarith
      _ = ((3 * (2 : ℝ) ^ ε * (2 : ℝ) ^ (2 * ε) + 32 * (2 : ℝ) ^ ε) * T ^ (2 * ε)) *
            u ^ (-(1 + ε)) := by ring
  · rw [not_le] at ht
    have hta : 0 < |t| := by linarith
    have ht0 : t ≠ 0 := abs_pos.mp hta
    have h1 := ApAllModuli.norm_W2_le_cube hδ0 (by linarith : (0 : ℝ) ≤ σ) ht0
    have hu2t : u ≤ 2 * |t| := by linarith
    have hu3 : u ^ 3 ≤ 8 * |t| ^ 3 := by
      have := pow_le_pow_left₀ hu0.le hu2t 3
      nlinarith
    have hcube : 4 / (δ ^ 2 * |t| ^ 3) ≤ 32 * T ^ 2 / u ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hTδ2 : T ^ 2 * δ ^ 2 = 1 := by rw [← mul_pow, hTδ]; norm_num
      calc 4 * u ^ 3 ≤ 4 * (8 * |t| ^ 3) := by linarith
        _ = 32 * |t| ^ 3 * (T ^ 2 * δ ^ 2) := by rw [hTδ2]; ring
        _ = 32 * T ^ 2 * (δ ^ 2 * |t| ^ 3) := by ring
    have hstep : ‖ApAllModuli.W2 δ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (2 + |t|) ^ ε ≤
        32 * T ^ 2 / u ^ 3 * ((2 : ℝ) ^ ε * u ^ ε) :=
      mul_le_mul (h1.trans hcube) h2u (by positivity) (by positivity)
    have hTsplit : T ^ 2 = T ^ (2 * ε) * T ^ (2 - 2 * ε) := by
      rw [← Real.rpow_add hT0, show 2 * ε + (2 - 2 * ε) = 2 by ring, Real.rpow_two]
    have husplit : u ^ ε / u ^ 3 = u ^ (ε - 3) := by
      rw [Real.rpow_sub hu0, show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have huexp : u ^ (2 - 2 * ε) * u ^ (ε - 3) = u ^ (-(1 + ε)) := by
      rw [← Real.rpow_add hu0]; congr 1; ring
    have hTu : T ^ (2 - 2 * ε) ≤ u ^ (2 - 2 * ε) :=
      Real.rpow_le_rpow hT0.le (by linarith) (by linarith)
    calc ‖ApAllModuli.W2 δ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (2 + |t|) ^ ε
        ≤ 32 * T ^ 2 / u ^ 3 * ((2 : ℝ) ^ ε * u ^ ε) := hstep
      _ = 32 * (2 : ℝ) ^ ε * (T ^ 2 * (u ^ ε / u ^ 3)) := by ring
      _ = 32 * (2 : ℝ) ^ ε * (T ^ (2 * ε) * (T ^ (2 - 2 * ε) * u ^ (ε - 3))) := by
          rw [hTsplit, husplit]; ring
      _ ≤ 32 * (2 : ℝ) ^ ε * (T ^ (2 * ε) * (u ^ (2 - 2 * ε) * u ^ (ε - 3))) := by
          gcongr
      _ = 32 * (2 : ℝ) ^ ε * (T ^ (2 * ε) * u ^ (-(1 + ε))) := by rw [huexp]
      _ ≤ (3 * (2 : ℝ) ^ ε * (2 : ℝ) ^ (2 * ε) + 32 * (2 : ℝ) ^ ε) *
            (T ^ (2 * ε) * u ^ (-(1 + ε))) := by
          apply mul_le_mul_of_nonneg_right _ hP0
          have : 0 ≤ 3 * (2 : ℝ) ^ ε * (2 : ℝ) ^ (2 * ε) := by positivity
          linarith
      _ = ((3 * (2 : ℝ) ^ ε * (2 : ℝ) ^ (2 * ε) + 32 * (2 : ℝ) ^ ε) * T ^ (2 * ε)) *
            u ^ (-(1 + ε)) := by ring

/-- B5a helper: continuity of the weighted W2 kernel on a vertical line. -/
theorem B5a_continuous {ε δ σ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) (hσ : 1 / 2 ≤ σ) :
    Continuous (fun t : ℝ =>
      ‖ApAllModuli.W2 δ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (2 + |t|) ^ ε) := by
  have hline : Continuous (fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hnum : Continuous (fun t : ℝ =>
      (1 : ℂ) - 2 * Complex.exp (-((δ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))) +
        Complex.exp (-((2 * δ : ℝ) : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))) :=
    (continuous_const.sub (continuous_const.mul (Complex.continuous_exp.comp
      ((continuous_const.mul hline).neg)))).add
      (Complex.continuous_exp.comp (continuous_const.mul hline))
  have hden : Continuous (fun t : ℝ =>
      (((δ ^ 2 : ℝ) : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) ^ 3)⁻¹) :=
    (continuous_const.mul (hline.pow 3)).inv₀ fun t =>
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hδ0.ne'))
        (pow_ne_zero 3 fun h => by
          have := congrArg Complex.re h
          simp at this
          linarith)
  have heq : (fun t : ℝ => ApAllModuli.W2 δ ((σ : ℂ) + (t : ℂ) * Complex.I)) = fun t : ℝ =>
      ((1 : ℂ) - 2 * Complex.exp (-((δ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))) +
        Complex.exp (-((2 * δ : ℝ) : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))) *
      (((δ ^ 2 : ℝ) : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) ^ 3)⁻¹ :=
    funext fun t => by unfold ApAllModuli.W2; exact div_eq_mul_inv _ _
  have hW : Continuous (fun t : ℝ => ApAllModuli.W2 δ ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    rw [heq]; exact hnum.mul hden
  refine hW.norm.mul ?_
  exact (continuous_const.add continuous_abs).rpow_const fun _ => Or.inr hε0.le

/-- Weighted L1 norm of the smoothing kernel W2 on a vertical line. -/
theorem W2_weighted_integral {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ δ σ : ℝ, 0 < δ → δ ≤ 1 → 1 / 2 ≤ σ →
      MeasureTheory.Integrable (fun t : ℝ =>
          ‖ApAllModuli.W2 δ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (2 + |t|) ^ ε) ∧
        ∫ t : ℝ, ‖ApAllModuli.W2 δ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (2 + |t|) ^ ε ≤
          K * (1 / δ) ^ (2 * ε) := by
  set A : ℝ := 3 * (2 : ℝ) ^ ε * (2 : ℝ) ^ (2 * ε) + 32 * (2 : ℝ) ^ ε with hA
  have hA0 : 0 ≤ A := by positivity
  have hI : MeasureTheory.Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(1 + ε))) := by
    apply integrable_one_add_norm
    simp only [Module.finrank_self, Nat.cast_one]
    linarith
  set I : ℝ := ∫ t : ℝ, (1 + ‖t‖) ^ (-(1 + ε)) with hIdef
  have hI0 : 0 ≤ I := MeasureTheory.integral_nonneg fun t => by positivity
  refine ⟨A * I + 1, by positivity, ?_⟩
  intro δ σ hδ0 hδ1 hσ
  have hg : MeasureTheory.Integrable
      (fun t : ℝ => (A * (1 / δ) ^ (2 * ε)) * (1 + ‖t‖) ^ (-(1 + ε))) :=
    hI.const_mul _
  have hpt : ∀ t : ℝ, ‖ApAllModuli.W2 δ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (2 + |t|) ^ ε ≤
      (A * (1 / δ) ^ (2 * ε)) * (1 + ‖t‖) ^ (-(1 + ε)) :=
    fun t => B5a_pointwise hε0 hε1 hδ0 hδ1 hσ t
  have hf : MeasureTheory.Integrable (fun t : ℝ =>
      ‖ApAllModuli.W2 δ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (2 + |t|) ^ ε) := by
    refine hg.mono' (B5a_continuous hε0 hδ0 hσ).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun t => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpt t
  refine ⟨hf, ?_⟩
  have hTe : 0 ≤ (1 / δ) ^ (2 * ε) := by positivity
  calc ∫ t : ℝ, ‖ApAllModuli.W2 δ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (2 + |t|) ^ ε
      ≤ ∫ t : ℝ, (A * (1 / δ) ^ (2 * ε)) * (1 + ‖t‖) ^ (-(1 + ε)) :=
        MeasureTheory.integral_mono hf hg hpt
    _ = (A * (1 / δ) ^ (2 * ε)) * I := MeasureTheory.integral_const_mul _ _
    _ = (A * I) * (1 / δ) ^ (2 * ε) := by ring
    _ ≤ (A * I + 1) * (1 / δ) ^ (2 * ε) := by
        apply mul_le_mul_of_nonneg_right _ hTe
        linarith

/-- Perron formula (`ApAllModuli.contour_shift_exact`) plus a pointwise bound for 1/L. -/
theorem perron_moebius_bound
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {η ε : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (B : ℝ), 0 ≤ B →
      (∀ t : ℝ, ‖ApAllModuli.Fg false χ (SingleModulusHybrid.lineS η t)‖ ≤ B * (2 + |t|) ^ ε) →
      ∀ Y : ℕ, 2 ≤ Y →
        ‖Finset.sum (Finset.Icc 1 Y)
            (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ (n : ZMod q))‖ ≤
          K * B * (Y : ℝ) ^ (1 / 2 + η + 2 * ε) := by
  obtain ⟨K0, hK0, hW⟩ := W2_weighted_integral hε0 hε1
  refine ⟨512 * K0 / (2 * Real.pi) + 1, by positivity, ?_⟩
  intro q _ χ B hB hFg Y hY
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 1 ≤ Y)
  have hcs := ApAllModuli.contour_shift_exact hGRH false χ (x := (Y : ℝ)) hY1 hη0 hη1
  simp only [Nat.floor_natCast] at hcs
  obtain ⟨_hint, heq⟩ := hcs
  set z : ℝ := (Y : ℝ) + 1 / 2 with hz
  set δ : ℝ := 1 / (8 * z) with hδ
  set σ : ℝ := 1 / 2 + η with hσdef
  have hzpos : 0 < z := by positivity
  have hσ : (1 / 2 : ℝ) ≤ σ := by linarith
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]; linarith
  obtain ⟨hWint, hWbd⟩ := hW δ σ hδ0 hδ1 hσ
  have hsum : Finset.sum (Finset.Icc 1 Y)
      (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ (n : ZMod q)) =
      ∑ n ∈ Finset.Icc 1 Y, ((ApAllModuli.arithCoeff false n : ℝ) : ℂ) * χ (n : ZMod q) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [ApAllModuli.arithCoeff]
  set C0 : ℝ := z ^ σ * B with hC0
  have hpt : ∀ t : ℝ,
      ‖(z : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) *
          ApAllModuli.W2 δ ((σ : ℂ) + (t : ℂ) * Complex.I) *
          ApAllModuli.Fg false χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C0 * (‖ApAllModuli.W2 δ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (2 + |t|) ^ ε) := by
    intro t
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hzpos]
    have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
    rw [hre]
    have hF : ‖ApAllModuli.Fg false χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B * (2 + |t|) ^ ε :=
      hFg t
    calc z ^ σ * ‖ApAllModuli.W2 δ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ *
          ‖ApAllModuli.Fg false χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ z ^ σ * ‖ApAllModuli.W2 δ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (B * (2 + |t|) ^ ε) := by
          gcongr
      _ = C0 * (‖ApAllModuli.W2 δ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (2 + |t|) ^ ε) := by
          rw [hC0]; ring
  have hint_g := hWint.const_mul C0
  have hI := MeasureTheory.norm_integral_le_of_norm_le hint_g (Filter.Eventually.of_forall hpt)
  rw [MeasureTheory.integral_const_mul] at hI
  rw [hsum, heq, norm_mul]
  have hnorm2pi : ‖(1 / (2 * Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    have h2 : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [h2, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hnorm2pi]
  -- numeric bounds
  have hz2 : z ≤ 2 * (Y : ℝ) := by rw [hz]; linarith
  have hYpos : (0 : ℝ) < Y := by linarith
  have hzσ : z ^ σ ≤ 2 * (Y : ℝ) ^ σ := by
    calc z ^ σ ≤ (2 * (Y : ℝ)) ^ σ := Real.rpow_le_rpow hzpos.le hz2 (by linarith)
      _ = (2 : ℝ) ^ σ * (Y : ℝ) ^ σ := Real.mul_rpow (by norm_num) hYpos.le
      _ ≤ (2 : ℝ) ^ (1 : ℝ) * (Y : ℝ) ^ σ := by
          gcongr
          · norm_num
          · linarith
      _ = 2 * (Y : ℝ) ^ σ := by rw [Real.rpow_one]
  have hinvδ : 1 / δ = 8 * z := by rw [hδ, one_div_one_div]
  have hδpow : (1 / δ) ^ (2 * ε) ≤ 256 * (Y : ℝ) ^ (2 * ε) := by
    rw [hinvδ]
    calc (8 * z) ^ (2 * ε) ≤ (16 * (Y : ℝ)) ^ (2 * ε) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
      _ = (16 : ℝ) ^ (2 * ε) * (Y : ℝ) ^ (2 * ε) := Real.mul_rpow (by norm_num) hYpos.le
      _ ≤ (16 : ℝ) ^ (2 : ℝ) * (Y : ℝ) ^ (2 * ε) := by
          gcongr
          · norm_num
          · linarith
      _ = 256 * (Y : ℝ) ^ (2 * ε) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have hYexp : (Y : ℝ) ^ (1 / 2 + η + 2 * ε) = (Y : ℝ) ^ σ * (Y : ℝ) ^ (2 * ε) := by
    rw [hσdef, ← Real.rpow_add hYpos]
  have hIint : ∫ t : ℝ, ‖ApAllModuli.W2 δ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (2 + |t|) ^ ε ≤
      K0 * (256 * (Y : ℝ) ^ (2 * ε)) :=
    hWbd.trans (mul_le_mul_of_nonneg_left hδpow hK0.le)
  have hpi : 0 < 2 * Real.pi := by positivity
  have hYσ : 0 ≤ (Y : ℝ) ^ σ := by positivity
  have hY2ε : 0 ≤ (Y : ℝ) ^ (2 * ε) := by positivity
  have hzσ0 : 0 ≤ z ^ σ := by positivity
  have hIint0 : 0 ≤ ∫ t : ℝ, ‖ApAllModuli.W2 δ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (2 + |t|) ^ ε :=
    MeasureTheory.integral_nonneg fun t => by positivity
  calc 1 / (2 * Real.pi) * ‖∫ t : ℝ, (z : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) *
          ApAllModuli.W2 δ ((σ : ℂ) + (t : ℂ) * Complex.I) *
          ApAllModuli.Fg false χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ 1 / (2 * Real.pi) * (C0 * ∫ t : ℝ,
          ‖ApAllModuli.W2 δ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (2 + |t|) ^ ε) := by
        gcongr
    _ ≤ 1 / (2 * Real.pi) * ((2 * (Y : ℝ) ^ σ * B) * (K0 * (256 * (Y : ℝ) ^ (2 * ε)))) := by
        rw [hC0]
        gcongr
    _ = 512 * K0 / (2 * Real.pi) * B * ((Y : ℝ) ^ σ * (Y : ℝ) ^ (2 * ε)) := by
        field_simp
        ring
    _ ≤ (512 * K0 / (2 * Real.pi) + 1) * B * ((Y : ℝ) ^ σ * (Y : ℝ) ^ (2 * ε)) := by
        gcongr
        linarith
    _ = (512 * K0 / (2 * Real.pi) + 1) * B * (Y : ℝ) ^ (1 / 2 + η + 2 * ε) := by
        rw [hYexp]

theorem partB
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∀ ε : ℝ, 0 < ε → ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (Y : ℕ), 2 ≤ Y →
        ‖Finset.sum (Finset.Icc 1 Y)
            (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ (n : ZMod q))‖ ≤
          C₂ * ((q : ℝ) * (Y : ℝ)) ^ ε * Real.sqrt (Y : ℝ) := by
  intro ε hε
  set ε' : ℝ := min (ε / 3) (1 / 4) with hε'
  have hε'0 : 0 < ε' := lt_min (by positivity) (by norm_num)
  have hε'1 : ε' ≤ 1 / 4 := min_le_right _ _
  have hε'3 : ε' ≤ ε / 3 := min_le_left _ _
  obtain ⟨K4, hK4, h4⟩ := all_pointwise hGRH hε'0 hε'1 hε'0
  obtain ⟨K5, hK5, h5⟩ := perron_moebius_bound hGRH hε'0 hε'1 hε'0 (by linarith)
  refine ⟨K5 * K4, by positivity, ?_⟩
  intro q _ χ Y hY
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hY1 : (1 : ℝ) ≤ Y := by exact_mod_cast (by omega : 1 ≤ Y)
  have hB0 : 0 ≤ K4 * (q : ℝ) ^ (2 * ε') := by positivity
  have hmain := h5 q χ (K4 * (q : ℝ) ^ (2 * ε')) hB0 (fun t => h4 q χ t) Y hY
  refine hmain.trans ?_
  have hq : (q : ℝ) ^ (2 * ε') ≤ (q : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  have hYb : (Y : ℝ) ^ (1 / 2 + ε' + 2 * ε') ≤ (Y : ℝ) ^ ε * Real.sqrt Y := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
  rw [Real.mul_rpow (by linarith) (by linarith)]
  calc K5 * (K4 * (q : ℝ) ^ (2 * ε')) * (Y : ℝ) ^ (1 / 2 + ε' + 2 * ε')
      ≤ K5 * (K4 * (q : ℝ) ^ ε) * ((Y : ℝ) ^ ε * Real.sqrt Y) := by gcongr
    _ = _ := by ring

end PgdcBh

theorem Conjectures.Goldbach.PostgrhDirichletCharAndBakerHarman : ((∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ Y : ℕ, 2 ≤ Y → ‖Finset.sum (Finset.Icc 1 Y) (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q))‖ ≤ C₁ * Real.sqrt (Y : ℝ) * (Real.log ((q : ℝ) * (Y : ℝ))) ^ 2) ∧ (∀ ε : ℝ, 0 < ε → ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (Y : ℕ), 2 ≤ Y → ‖Finset.sum (Finset.Icc 1 Y) (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ (n : ZMod q))‖ ≤ C₂ * ((q : ℝ) * (Y : ℝ)) ^ ε * Real.sqrt (Y : ℝ)) ∧ (∃ C₃ : ℝ, 0 < C₃ ∧ ∀ (x q : ℕ) (a : ℤ), 2 ≤ x → 1 ≤ q → (q : ℝ) ≤ Real.sqrt (x : ℝ) → Int.gcd a q = 1 → ‖Finset.sum (Finset.Icc 1 x) (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * ((a : ℝ) * (n : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I)) - (((ArithmeticFunction.moebius q : ℤ) : ℂ) / ((Nat.totient q : ℕ) : ℂ)) * (x : ℂ)‖ ≤ C₃ * Real.sqrt ((q : ℝ) * (x : ℝ)) * (Real.log (x : ℝ)) ^ 3) ∧ (∀ ε : ℝ, 0 < ε → ∃ C₄ : ℝ, 0 < C₄ ∧ ∀ (x : ℕ) (α : ℝ), 2 ≤ x → ‖Finset.sum (Finset.Icc 1 x) (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ) * Complex.exp (((2 * Real.pi * ((n : ℝ) * α) : ℝ) : ℂ) * Complex.I))‖ ≤ C₄ * (x : ℝ) ^ ((3 : ℝ) / 4 + ε))) := by
  intro hGRH
  exact ⟨PgdcBh.partA hGRH, PgdcBh.partB hGRH, PgdcBh.partC hGRH, PgdcBh.partD hGRH⟩
