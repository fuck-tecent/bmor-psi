import Conjectures.Cuts.Refute6a06ea8fc1de64679f146940.Base

namespace GU

theorem finish
    (bound : ∀ (m p n : ℕ) [Fact p.Prime] (x : Fin n → ZMod p), ‖exampleFn m p n x‖ ≤ 1)
    (u3 : ∀ (m p n : ℕ) [Fact p.Prime], 100 ≤ p → 2 ≤ m →
      let D := fun h : Fin 3 → (Fin n → ZMod p) =>
        (List.ofFn h).foldr (fun u g x => g x * star (g (x+u))) (exampleFn m p n)
      ((1/100:ℝ)^n)^8 ≤ ((((p:ℂ)^n)^4)⁻¹ * ∑ x : (Fin n → ZMod p),
        ∑ h : Fin 3 → (Fin n → ZMod p), D h x).re)
    (corr : ∀ (m p n : ℕ) [Fact p.Prime], 2 ≤ m → 100*m^3 ≤ p →
      ∀ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 2 →
      ‖(1/(p^n : ℂ)) * ∑ x : (Fin n → ZMod p),
        exampleFn m p n x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖ ^ 2 ≤
        (10 / (m:ℝ)) ^ n) :
    ¬ (by
  classical
  exact
    ∀ s : ℕ, 1 ≤ s → ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime], s < p → ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (f : (Fin n → ZMod p) → ℂ), (∀ x, ‖f x‖ ≤ 1) → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    let D := fun h : Fin (s+1) → (Fin n → ZMod p) => (List.ofFn h).foldr (fun u g x => g x * star (g (x+u))) f
    δ^(2^(s+1)) ≤ ((((p:ℂ)^n)^(s+2))⁻¹ * ∑ x : (Fin n → ZMod p), ∑ h : Fin (s+1) → (Fin n → ZMod p), D h x).re →
    ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ s ∧ c*δ^C ≤ ‖(1/(p^n : ℂ)) * ∑ x : (Fin n → ZMod p), f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖) := by
  intro h
  obtain ⟨C, _, hC⟩ := h 2 (by decide)
  let r : ℝ := 1/100
  have hr : 0 < r := by norm_num [r]
  have hpow : 0 < (r^C)^2 := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (10 / (r^C)^2))
  obtain ⟨hm₁,hm₂⟩ := max_lt_iff.mp hm
  have hm' : 2 ≤ m := Nat.succ_le_of_lt (by exact_mod_cast hm₁ : (1:ℕ) < m)
  have hm0 : 0 < (m:ℝ) := by positivity
  have hsmall : (10 / (m:ℝ)) / (r^C)^2 < 1 := by
    apply (div_lt_one hpow).mpr
    apply (div_lt_iff₀ hm0).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ hpow).mp hm₂
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (max 100 (100*m^3))
  have : Fact p.Prime := ⟨hprime⟩
  obtain ⟨hp₁,hp₂⟩ := max_le_iff.mp hp
  obtain ⟨c,hc,hc'⟩ := hC p (by omega)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (pow_pos hc 2) hsmall
  rw [div_pow,div_lt_iff₀ (pow_pos hpow n),pow_right_comm (r^C) 2 n,
    ← Real.rpow_mul_natCast hr.le, mul_comm C (n:ℝ), Real.rpow_natCast_mul hr.le,
    ← mul_pow] at hn
  have hd : 0 < r^n := pow_pos hr n
  have hd' : r^n ≤ 1 := pow_le_one₀ hr.le (by norm_num [r])
  obtain ⟨ψ,hψ,hcorr⟩ := hc' n (exampleFn m p n) (bound m p n) (r^n) hd hd'
    (u3 m p n hp₁ hm')
  exact hn.not_ge ((pow_le_pow_left₀ (mul_nonneg hc.le (Real.rpow_nonneg hd.le C))
    hcorr 2).trans (corr m p n hm' hp₂ ψ hψ))

end GU
