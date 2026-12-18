import Mathlib
import Conjectures.Goldbach.OaiDec12B07SimultaneousApproximation
import Conjectures.EmberEdisonNumberTheory.OaiPiApproximationFlintHills

-- Simultaneous approximation from Aeterrno-Amora (138c271cd3d1fa9e76ea06855592916915083ddf).
-- Conditional Flint Hills convergence from catalogue-admin (68f3637a3c34e7dc7a58dc3a6a9d5196e3d5ab7b).
-- Both verified project modules adapt OpenAI/math
-- at 0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).

open Filter

private theorem bee_sine_cosine
    (h : Summable (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) ^ 3 * Real.sin (n + 1 : ℕ) ^ 2))) :
    Summable (fun n : ℕ => 1 / ((((n+1) : ℝ)^3) * (Real.cos (n+1)^2))) := by
  have hi : Function.Injective (fun n : ℕ => 2*n+1) := by
    intro n m hnm
    change 2*n+1 = 2*m+1 at hnm
    omega
  have hs := (h.comp_injective hi).mul_left (32 : ℝ)
  refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ hs
  intro n
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [show 2*(n:ℝ)+1+1 = 2*((n:ℝ)+1) by ring]
  let x := (n:ℝ)+1
  have hx : 0 < x := by dsimp [x]; positivity
  have hz : Real.sin (2*x) ≠ 0 := by
    rw [Real.sin_ne_zero_iff]
    intro k hk
    have hk0 : (k:ℝ) ≠ 0 := by
      intro he
      rw [he, zero_mul] at hk
      linarith
    apply irrational_pi.ne_rational (2*((n:ℤ)+1)) k
    rw [eq_div_iff hk0, mul_comm]
    push_cast
    exact hk
  have hc : Real.cos x ≠ 0 := by
    intro he
    apply hz
    rw [Real.sin_two_mul, he, mul_zero]
  have h1 : 0 < x^3 * Real.cos x^2 := by positivity
  have h2 : 0 < (2*x)^3 * Real.sin (2*x)^2 := by positivity
  change 1/(x^3 * Real.cos x^2) ≤ 32*(1/((2*x)^3 * Real.sin (2*x)^2))
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ h1 h2, one_mul, Real.sin_two_mul]
  calc
    _ = 32 * (x^3 * Real.cos x^2) * Real.sin x^2 := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (Real.sin_sq_le_one x)

/- The one-coordinate specialization at H = q gives the approximation
   estimate required by the verified Flint Hills convergence theorem. -/
private theorem bee_cookson_from_flint
    (approxPi : (by
  classical
  exact
    ∀ (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε), ∀ᶠ H : ℝ in Filter.atTop,
          (∀ q : ℤ, 1 ≤ q → (q : ℝ) ≤ H → ∀ p : Fin d → ℤ,
            H ^ (-(1 / (d : ℝ)) - ε) ≤ ‖fun i : Fin d => (q : ℝ) * Real.pi ^ (i.val + 1) - p i‖) ∧
          ∃ (q : ℤ) (p : Fin d → ℤ), 1 ≤ q ∧ (q : ℝ) ≤ H ∧
            ‖fun i : Fin d => (q : ℝ) * Real.pi ^ (i.val + 1) - p i‖ ≤ H ^ (-(1 / (d : ℝ)) + ε)))
    (flint : ((∀ ν : ℝ, 2 < ν → ∃ Q : ℕ, 2 ≤ Q ∧
        ∀ (p : ℤ) (q : ℕ), Q ≤ q →
          (q : ℝ) ^ (-ν) ≤ |Real.pi - (p : ℝ) / (q : ℝ)|) →
      sSup {ν : ℝ | 0 < ν ∧
        Set.Infinite {r : ℚ | 2 ≤ r.den ∧ 0 < |Real.pi - (r : ℝ)| ∧
          |Real.pi - (r : ℝ)| < (r.den : ℝ) ^ (-ν)}} = 2 ∧
      Summable (fun n : ℕ =>
        1 / (((n + 1 : ℕ) : ℝ) ^ 3 * Real.sin (n + 1 : ℕ) ^ 2)))) : (by
  classical
  exact
    Summable (fun n : ℕ => 1 / ((((n+1) : ℝ)^3) * (Real.cos (n+1)^2)))) := by
  have lower : ∀ ν : ℝ, 2 < ν → ∃ Q : ℕ, 2 ≤ Q ∧
        ∀ (p : ℤ) (q : ℕ), Q ≤ q →
          (q : ℝ) ^ (-ν) ≤ |Real.pi - (p : ℝ) / (q : ℝ)| := by
    intro ν hν
    have htop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    obtain ⟨N, hN⟩ := eventually_atTop.1 (htop.eventually
      (approxPi 1 le_rfl (ν - 2) (by linarith)))
    refine ⟨max 2 N, le_max_left _ _, ?_⟩
    intro p q hq
    have hq0 : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hl := (hN q (by omega)).1 (q : ℤ) (by omega) (by norm_num) (fun _ => p)
    norm_num at hl
    have he : Real.pi - (p : ℝ) / (q : ℝ) = ((q : ℝ) * Real.pi - p) / (q : ℝ) := by
      rw [sub_div, mul_div_cancel_left₀ _ hq0.ne']
    rw [he, abs_div, abs_of_pos hq0, le_div_iff₀ hq0, ← Real.rpow_add_one hq0.ne',
      show -ν + 1 = -1 - (ν - 2) by ring]
    exact hl
  exact bee_sine_cosine (flint lower).2

theorem Conjectures.MathEncyclopedia.CooksonHillsCosine : (by
  classical
  exact
    Summable (fun n : ℕ => 1 / ((((n+1) : ℝ)^3) * (Real.cos (n+1)^2)))) := by
  exact bee_cookson_from_flint Conjectures.Goldbach.OaiDec12B07SimultaneousApproximation Conjectures.EmberEdisonNumberTheory.OaiPiApproximationFlintHills
