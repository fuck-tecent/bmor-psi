import Mathlib
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Exponential/Numerical
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include using the previously proved
independence results for logarithms and exponentials, and specializing
the coefficient argument to integer powers.
-/

namespace OAI.NumberTheory.Transcendence.Exponential

open Complex IntermediateField

theorem TauAndLogs.assemblyStep : LogAI.{0} → TauAndLogs := by
  intro h
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  let q : Nat.Primes := ⟨3, Nat.prime_three⟩
  have hpq : p ≠ q := by
    intro he
    have h := congrArg (fun r : Nat.Primes => r.val) he
    change 2 = 3 at h
    omega
  let x : Option Nat.Primes → ℂ := fun i => i.elim tatePeriod primeLog
  have hx := h _ x (by
    rintro (_ | r)
    · simp [x]
    · exact primeLog_mem_logSpace r)
    linearIndependent_tatePeriod_primeLog
  let f : Fin 3 → Option Nat.Primes := ![none, some p, some q]
  have hf : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f, hpq, hpq.symm]
  have he : x ∘ f = ![tatePeriod, ↑(Real.log 2), ↑(Real.log 3)] := by
    funext i
    fin_cases i <;> simp [x, f, primeLog, p, q, Option.elim]
  have := hx.comp f hf
  rw [he] at this
  exact this

theorem TauAndLogs.log_two (h : TauAndLogs) : Transcendental qbar (Real.log 2 : ℂ) :=
  AlgebraicIndependent.transcendental h 1

theorem trans_exp {z : ℂ} (hz : z ∉ logField) :
    Transcendental ℚ (exp z) :=
  fun ha => hz (mem_logField (mem_algebraicClosure_iff.mpr ha))

theorem outside_mul {K : Type*} [Field K] [Algebra K ℂ] {F : IntermediateField K ℂ}
    {x y : ℂ} (hx : x ∈ F) (hne : x ≠ 0) (hy : y ∉ F) : x * y ∉ F := by
  intro h
  exact hy (by simpa [hne] using F.div_mem h hx)

theorem ExpOverLog.e (h : ExpOverLog) : Transcendental logField (exp 1) :=
  h 1 one_ne_zero


theorem ExpOverLog.e_outside (h : ExpOverLog) : exp 1 ∉ logField :=
  fun hm => h.e (isAlgebraic_algebraMap (A := ℂ) (⟨_, hm⟩ : logField))

theorem trans_real {x : ℝ} (h : Transcendental ℚ (x : ℂ)) : Transcendental ℚ x :=
  fun ha => h (ha.algebraMap (A := ℂ))

private theorem two_coeff {x : ℂ} (hx : Transcendental ℚ x) (a b : qbar)
    (he : (a : ℂ) + b * x = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hn
    refine outside_mul b.prop (by exact_mod_cast hn) (fun hm => hx (mem_algebraicClosure_iff.mp hm)) ?_
    rw [eq_neg_of_add_eq_zero_right he]
    exact qbar.neg_mem a.prop
  exact ⟨Subtype.ext (by simpa [hb] using he), hb⟩

theorem log_two_mem_logField : (Real.log 2 : ℂ) ∈ logField :=
  mem_logField (by rw [← ofReal_exp, Real.exp_log (by norm_num)]; simp)

theorem exp_exp_product_eq (m n : ℤ) :
    (↑((Real.exp 1 ^ Real.exp 1) ^ m * ((2 : ℝ) ^ Real.exp 1) ^ n) : ℂ) =
      exp (m * exp 1 + n * (Real.log 2 * exp 1)) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, one_mul,
    Real.rpow_def_of_pos (show (0:ℝ) < 2 by norm_num)]
  push_cast
  rw [exp_add, exp_int_mul, exp_int_mul]

theorem ExpOverLog.ee_outside (h : ExpOverLog) (hl : TauAndLogs)
    (m n : ℚ) (hne : m ≠ 0 ∨ n ≠ 0) :
    m * exp 1 + n * (Real.log 2 * exp 1) ∉ logField := by
  rw [← mul_assoc, ← add_mul]
  apply outside_mul _ _ h.e_outside
  · exact logField.add_mem (by simp) (logField.mul_mem (by simp) log_two_mem_logField)
  · intro he
    obtain ⟨hm, hn⟩ := two_coeff (hl.log_two.of_tower_top ℚ)
      m n (by push_cast; exact he)
    apply (not_or.mpr ⟨not_not.mpr (by exact_mod_cast hm),
      not_not.mpr (by exact_mod_cast hn)⟩) hne


theorem ExpExpProduct.assemblyStep : ExpOverLog → TauAndLogs → ExpExpProduct := by
  intro h hl m n hne
  apply trans_real
  rw [exp_exp_product_eq]
  apply trans_exp
  simpa using h.ee_outside hl m n (by exact_mod_cast hne)

end OAI.NumberTheory.Transcendence.Exponential

open OAI.NumberTheory.Transcendence.Exponential

theorem Conjectures.Goldbach.OaiDec12B10TranscendentalEPowEMulTwoPowE : (by
  classical
  exact
    ∀ (m n : ℤ) (h : m ≠ 0 ∨ n ≠ 0), Transcendental ℚ ((Real.exp 1 ^ Real.exp 1) ^ m * ((2 : ℝ) ^ Real.exp 1) ^ n)) := by
  exact ExpExpProduct.assemblyStep ExpOverLog.assembled (TauAndLogs.assemblyStep LogAI.assembled)
