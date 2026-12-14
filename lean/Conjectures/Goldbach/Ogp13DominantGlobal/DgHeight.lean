import Conjectures.Goldbach.Anon13Eventual.ApDefs
import Conjectures.Goldbach.Anon13Zeros.Simulation
import Conjectures.Erdos.SkolemRootField
import Conjectures.Erdos.SkolemTupleDiscriminant
import Conjectures.Erdos.SkolemIntegralDeterminant

namespace DG
open Height AP.Q

-- The same splitting field construction as Anon13Positive/Gap, with
-- height and discriminant bounds as in Erdos/SkolemInputCertificate.
private def fieldCap (x : ℕ × List ℤ) : ℕ :=
  let k := x.2.length
  let D := k.factorial
  let U := 1 + Anon13Zeros.size x.2 + x.1
  max D (max (D * (D * (2 * k * D ^ 2 * U))) (D * U + D * U))

private theorem fieldCap_rec : Primrec fieldCap := by
  have hk : Primrec (fun x : ℕ × List ℤ => x.2.length) :=
    Primrec.list_length.comp Primrec.snd
  have hd := pr_fact.comp hk
  have hu := pr_add.comp (pr_add.comp (.const 1)
    (Anon13Zeros.pr_size.comp (Primrec.snd (α := ℕ) (β := List ℤ)))) Primrec.fst
  exact pr_max.comp hd (pr_max.comp (pr_mul.comp hd (pr_mul.comp hd
    (pr_mul.comp (pr_mul.comp (pr_mul.comp (.const 2) hk)
      (pr_pow.comp hd (.const 2))) hu)))
    (pr_add.comp (pr_mul.comp hd hu) (pr_mul.comp hd hu)))

private theorem integralHeight {K : Type} [Field K] [NumberField K] {U : ℕ}
    (hu : 1 ≤ U) (a : K) (hi : IsIntegral ℤ a)
    (hb : ∀ τ : K →ₐ[ℚ] ℂ, ‖τ a‖ ≤ (U : ℝ)) :
    logHeight₁ a ≤ (Module.finrank ℚ K : ℝ) * U := by
  let A : Matrix (Fin 1) (Fin 1) K := fun _ _ => a
  have h := Conjectures.Erdos.SkolemIntegralDeterminant K 1 U
    (by exact_mod_cast hu) A (fun _ _ => hi) (fun τ _ _ => hb τ)
  have he : A.det = a := by rw [Matrix.det_unique]
  rw [he, Nat.factorial_one, Nat.cast_one, pow_one, one_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_self (by exact_mod_cast (show 0 ≤ U by omega))) (Nat.cast_nonneg _))

private theorem discrHeight {K : Type} [Field K] [NumberField K] {k D U : ℕ}
    (hk : 1 ≤ k) (hd : Module.finrank ℚ K ≤ D) (hu : 1 ≤ U)
    (x : Fin k → K) (hi : ∀ i, IsIntegral ℤ (x i))
    (hsep : Function.Injective (fun τ : K →ₐ[ℚ] ℂ => fun i => τ (x i)))
    (hb : ∀ (τ : K →ₐ[ℚ] ℂ) i, ‖τ (x i)‖ ≤ (U : ℝ)) :
    Real.log |(NumberField.discr K : ℝ)| ≤
      ((D * (D * (2 * k * D ^ 2 * U)) : ℕ) : ℝ) := by
  have hd0 : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hd1 : 1 ≤ D := hd0.trans_le hd
  have he : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast hd0
  have h := Conjectures.Erdos.SkolemTupleDiscriminant K k D hk hd x U
    (by exact_mod_cast hu) hi hsep hb
  let R : ℝ := 2 * k * (D : ℝ)^2 * U
  have hr : 0 ≤ R := by unfold R; positivity
  have h' : Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ)
      ≤ D * R := h.trans (mul_le_mul (sub_le_self _ zero_le_one)
        (Real.log_le_self hr) (Real.log_nonneg (by
          have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
          have hd' : 1 ≤ (D : ℝ) := by exact_mod_cast hd1
          have hu' : 1 ≤ (U : ℝ) := by exact_mod_cast hu
          exact one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le
              (one_le_mul_of_one_le_of_one_le (by norm_num) hk') (one_le_pow₀ hd')) hu'))
        (Nat.cast_nonneg _))
  push_cast
  exact ((div_le_iff₀' he).mp h').trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hd) (mul_nonneg (Nat.cast_nonneg _) hr))

theorem fieldBound : ∃ bound : ℕ × List ℤ → ℕ, Computable bound ∧
    ∀ (b : ℕ) (c : List ℤ) {m : ℕ} (a w : Fin m → ℂ), 0 < b → 0 < c.length →
    (∀ i, Polynomial.aeval ((b : ℂ)*a i) (AP.charP c) = 0 ∧
      Polynomial.aeval ((b : ℂ)*w i) (AP.charP c) = 0) →
    ∃ (K : Type) (_f : Field K) (_nf : NumberField K)
      (σ : K →ₐ[ℚ] ℂ) (A W : Fin m → K),
      Module.finrank ℚ K ≤ bound (b,c) ∧
      Real.log |(NumberField.discr K : ℝ)| ≤ (bound (b,c) : ℝ) ∧
      ∀ i, σ (A i) = a i ∧ σ (W i) = w i ∧
        logHeight₁ (A i) ≤ (bound (b,c) : ℝ) ∧ logHeight₁ (W i) ≤ (bound (b,c) : ℝ) := by
  refine ⟨fieldCap, fieldCap_rec.to_comp, ?_⟩
  intro b c m a w hb hc h
  let M := Anon13Zeros.size c
  let U := 1 + M + b
  let D := c.length.factorial
  have hu : 1 ≤ U := by unfold U; omega
  have hm := Anon13Zeros.size_spec c
  let coeff := fun i : Fin c.length => c.getD i.val 0
  obtain ⟨K,f,nf,σ,hd,x,hi,hsep,hbnd,hr⟩ :=
    Conjectures.Erdos.SkolemRootField c.length M hc hm.1 coeff (fun i => hm.2 _)
  have hU (τ : K →ₐ[ℚ] ℂ) (i) : ‖τ (x i)‖ ≤ (U : ℝ) := by
    apply (hbnd τ i).trans
    unfold U
    push_cast
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hbH := integralHeight (K := K) hu (b : K) (isIntegral_natCast _) (by
    intro τ
    rw [map_natCast,Complex.norm_natCast]
    exact Nat.cast_le.mpr (by unfold U; omega))
  have lift (z : ℂ) (hz : Polynomial.aeval ((b : ℂ)*z) (AP.charP c) = 0) :
      ∃ t : K, σ t = z ∧ logHeight₁ t ≤ (fieldCap (b,c) : ℝ) := by
    have he : ((b:ℂ)*z)^c.length = ∑ i : Fin c.length,
        (coeff i : ℂ) * ((b : ℂ)*z)^i.val := by
      simp [AP.charP, sub_eq_zero] at hz
      rw [← Fin.sum_univ_eq_sum_range] at hz
      exact hz
    obtain ⟨i,hi'⟩ := (hr _).mp he
    refine ⟨x i / b, ?_, ?_⟩
    · rw [map_div₀, map_natCast, hi', mul_div_cancel_left₀ _ (by exact_mod_cast hb.ne')]
    have hxi := integralHeight hu _ (hi i) (fun τ => hU τ i)
    rw [div_eq_mul_inv]
    refine (logHeight₁_mul_le _ _).trans ?_
    rw [logHeight₁_inv]
    refine (add_le_add hxi hbH).trans ?_
    have hle : (Module.finrank ℚ K : ℝ) * U ≤ ((D * U : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right U hd
    refine (add_le_add hle hle).trans ?_
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (le_max_of_le_right (le_max_right _ _))
  choose A hA using fun i => lift (a i) (h i).1
  choose W hW using fun i => lift (w i) (h i).2
  refine ⟨K,f,nf,σ,A,W, le_max_of_le_left hd, ?_, fun i =>
    ⟨(hA i).1, (hW i).1, (hA i).2, (hW i).2⟩⟩
  exact (discrHeight hc hd hu x hi hsep hU).trans
    (Nat.cast_le.mpr (le_max_of_le_right (le_max_left _ _)))

end DG
