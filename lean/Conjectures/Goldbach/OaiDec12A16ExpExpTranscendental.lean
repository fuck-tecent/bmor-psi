import Mathlib
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi

/-
Adapted from OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1
Apache License 2.0.
Ported and adapted to v4.36.0 for Goldbach.
-/

section PrivExpPowers
noncomputable section
open Complex IntermediateField OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Exponential

private theorem priv_trans_exp {z : ℂ} (hz : z ∉ logField) :
    Transcendental ℚ (exp z) :=
  fun ha => hz (mem_logField (mem_algebraicClosure_iff.mpr ha))

private theorem priv_outside_mul {K : Type*} [Field K] [Algebra K ℂ] {F : IntermediateField K ℂ}
    {x y : ℂ} (hx : x ∈ F) (hne : x ≠ 0) (hy : y ∉ F) : x * y ∉ F := by
  intro h
  exact hy (by simpa [hne] using F.div_mem h hx)

private theorem priv_e_outside : exp 1 ∉ logField :=
  fun hm => (ExpOverLog.assembled 1 one_ne_zero) (isAlgebraic_algebraMap (A := ℂ) (⟨_, hm⟩ : logField))

private theorem priv_trans_real {x : ℝ} (h : Transcendental ℚ (x : ℂ)) : Transcendental ℚ x :=
  fun ha => h (ha.algebraMap (A := ℂ))

private theorem priv_two_coeff {x : ℂ} (hx : Transcendental ℚ x) (a b : qbar)
    (he : (a : ℂ) + b * x = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hn
    refine priv_outside_mul b.prop (by exact_mod_cast hn) (fun hm => hx (mem_algebraicClosure_iff.mp hm)) ?_
    rw [eq_neg_of_add_eq_zero_right he]
    exact qbar.neg_mem a.prop
  exact ⟨Subtype.ext (by simpa [hb] using he), hb⟩

private theorem priv_tau_and_logs : TauAndLogs := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  let q : Nat.Primes := ⟨3, Nat.prime_three⟩
  have hpq : p ≠ q := by
    intro he
    have h := congrArg (fun r : Nat.Primes => r.val) he
    change 2 = 3 at h
    omega
  let x : Option Nat.Primes → ℂ := fun i => i.elim tatePeriod primeLog
  have hx := LogAI.assembled.{0} _ x (by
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

private theorem priv_log_two_trans : Transcendental qbar (Real.log 2 : ℂ) :=
  AlgebraicIndependent.transcendental priv_tau_and_logs 1

private theorem priv_log_two_mem : (Real.log 2 : ℂ) ∈ logField :=
  mem_logField (by rw [← ofReal_exp, Real.exp_log (by norm_num)]; simp)

private theorem priv_exp_exp_product_eq (m n : ℤ) :
    (↑((Real.exp 1 ^ Real.exp 1) ^ m * ((2 : ℝ) ^ Real.exp 1) ^ n) : ℂ) =
      exp (m * exp 1 + n * (Real.log 2 * exp 1)) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, one_mul,
    Real.rpow_def_of_pos (show (0:ℝ) < 2 by norm_num)]
  push_cast
  rw [exp_add, exp_int_mul, exp_int_mul]

private theorem priv_ee_outside (m n : ℚ) (hne : m ≠ 0 ∨ n ≠ 0) :
    m * exp 1 + n * (Real.log 2 * exp 1) ∉ logField := by
  rw [← mul_assoc, ← add_mul]
  apply priv_outside_mul _ _ priv_e_outside
  · exact logField.add_mem (by simp) (logField.mul_mem (by simp) priv_log_two_mem)
  · intro he
    obtain ⟨hm, hn⟩ := priv_two_coeff (priv_log_two_trans.of_tower_top ℚ)
      m n (by push_cast; exact he)
    apply (not_or.mpr ⟨not_not.mpr (by exact_mod_cast hm),
      not_not.mpr (by exact_mod_cast hn)⟩) hne

private theorem priv_exp_exp_prod (m n : ℤ) (hne : m ≠ 0 ∨ n ≠ 0) :
    Transcendental ℚ ((Real.exp 1 ^ Real.exp 1) ^ m * ((2 : ℝ) ^ Real.exp 1) ^ n) := by
  apply priv_trans_real
  rw [priv_exp_exp_product_eq]
  apply priv_trans_exp
  simpa using priv_ee_outside m n (by exact_mod_cast hne)
end
end PrivExpPowers


theorem Conjectures.Goldbach.OaiDec12A16ExpExpTranscendental : (by
  classical
  exact
    Transcendental ℚ (Real.exp (Real.exp 1))) := by
  classical
  have h1 : Transcendental ℚ (Real.exp 1 ^ Real.exp 1) := by
    simpa only [zpow_one, zpow_zero, mul_one] using priv_exp_exp_prod 1 0 (by decide)
  simpa only [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul] using h1
