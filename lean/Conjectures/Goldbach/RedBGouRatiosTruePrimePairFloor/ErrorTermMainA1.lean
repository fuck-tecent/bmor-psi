import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.ErrorTermAux1
import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.Arithmetic

/-!
Helpers for `main_integral`, part 1: `|Δ(q)| ≤ 2` (Moebius inversion of `detectSum_eq` at
`m = n = 1`), the identity (3.11), and the pointwise form of the `φ*` part of the integrand after
the change of variables `t = 1 + z - s`.
-/

namespace GouB2

/-! ### The parity defect `Δ(q)` -/

lemma etm_charSum_one (q : ℕ) [NeZero q] : charSum q 1 1 = Delta q := by
  rw [et_Delta_eq_sum]
  unfold charSum
  rw [dite_eq_right (NeZero.ne q)]
  refine Finset.sum_congr rfl (fun χ _ => ?_)
  simp

/-- `|Δ(q)| ≤ 2`: the sum of `Δ(d)` over `d ∣ n` is `φ(n) [n ∣ 2]`, so `Δ = μ * (that)`. -/
lemma etm_Delta_bound (q : ℕ) [NeZero q] : ‖Delta q‖ ≤ 2 := by
  classical
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℂ,
      g = fun n => if n ∣ 2 then ((Nat.totient n : ℕ) : ℂ) else 0 := ⟨_, rfl⟩
  have hga : ∀ n, g n = if n ∣ 2 then ((Nat.totient n : ℕ) : ℂ) else 0 := by
    intro n
    rw [hg]
  have hsum : ∀ n > 0, ∑ i ∈ n.divisors, charSum i 1 1 = g n := by
    intro n hn
    have h := detectSum_eq n 1 1 hn
    rw [coprimePart_eq_self hn.ne' (by simp)] at h
    rw [hga]
    exact h
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hsum) q hq0
  rw [← etm_charSum_one q, ← hinv]
  have hgb : ∀ b : ℕ, ‖g b‖ ≤ (if b = 1 then (1 : ℝ) else 0) + (if b = 2 then (1 : ℝ) else 0) := by
    intro b
    rw [hga]
    by_cases h1 : b = 1
    · subst h1
      simp
    · by_cases h2 : b = 2
      · subst h2
        simp [Nat.totient_two]
      · have hnd : ¬ b ∣ 2 := by
          intro hd
          rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
          · exact h1 h
          · exact h2 h
        simp [hnd, h1, h2]
  calc ‖∑ x ∈ q.divisorsAntidiagonal, ((ArithmeticFunction.moebius x.1 : ℤ) : ℂ) * g x.2‖
      ≤ ∑ x ∈ q.divisorsAntidiagonal, ‖((ArithmeticFunction.moebius x.1 : ℤ) : ℂ) * g x.2‖ :=
        norm_sum_le _ _
    _ ≤ ∑ x ∈ q.divisorsAntidiagonal,
          ((if x.2 = 1 then (1 : ℝ) else 0) + (if x.2 = 2 then (1 : ℝ) else 0)) := by
        refine Finset.sum_le_sum (fun x _ => ?_)
        rw [norm_mul]
        have hmu : ‖((ArithmeticFunction.moebius x.1 : ℤ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        calc ‖((ArithmeticFunction.moebius x.1 : ℤ) : ℂ)‖ * ‖g x.2‖
            ≤ 1 * ((if x.2 = 1 then (1 : ℝ) else 0) + (if x.2 = 2 then (1 : ℝ) else 0)) :=
              mul_le_mul hmu (hgb x.2) (norm_nonneg _) zero_le_one
          _ = _ := one_mul _
    _ = ∑ b ∈ q.divisors, ((if b = 1 then (1 : ℝ) else 0) + (if b = 2 then (1 : ℝ) else 0)) :=
        Nat.sum_divisorsAntidiagonal'
          (f := fun _ b => (if b = 1 then (1 : ℝ) else 0) + (if b = 2 then (1 : ℝ) else 0))
    _ ≤ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq']
        split_ifs <;> norm_num

/-! ### The identity (3.11) -/

private lemma etm_alg {Qs Qt Ps Pt Pm Gs Gt Ss St Cs Ct Sz Cz S Γz Γ1z ζz F G P pi' : ℂ}
    (hT : Ss * St - Cs * Ct = Sz) (hD : 2 * Sz * Cz = S) (hG : S * (Γz * Γ1z) = pi')
    (hP : Ps * Pt * Pm * (2 * pi') = 1) (hΓ : Γ1z ≠ 0) :
    1 / 2 * (2 * Qs * Ps * Gs * Ss * (2 * Qt * Pt * Gt * St) -
        2 * Qs * Ps * Gs * Cs * (2 * Qt * Pt * Gt * Ct)) * (F * (2 * Pm * Γz * Cz * ζz) * G * P) =
      Qs * Qt * Gs * Gt / Γ1z * (F * ζz * G * P) := by
  rw [div_mul_eq_mul_div (Qs * Qt * Gs * Gt) Γ1z (F * ζz * G * P), eq_div_iff hΓ]
  subst hT
  subst hD
  subst hG
  linear_combination (Qs * Qt * Gs * Gt * F * ζz * G * P) * hP

/-- Paper (3.11): `(1/2)(X_0(s) X_0(t) - X_1(s) X_1(t)) C_q(z) = q^(-z) Γ(1-s) Γ(1-t)/Γ(1-z) D_q(z)`
with `z = s + t - 1`. -/
lemma etm_phi_identity (q : ℕ) (hq : 0 < q) (s t : ℂ) (hs0 : 0 < s.re) (hs1 : s.re < 1)
    (ht0 : 0 < t.re) (ht1 : t.re < 1) (hz0 : 0 < (s + t - 1).re) (hz1 : (s + t - 1).re < 1) :
    1 / 2 * (Xqe q 0 s * Xqe q 0 t - Xqe q 1 s * Xqe q 1 t) * Cq q (s + t - 1) =
      (q : ℂ) ^ (-(s + t - 1)) * Complex.Gamma (1 - s) * Complex.Gamma (1 - t) /
        Complex.Gamma (1 - (s + t - 1)) * Dq q (s + t - 1) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hpi
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have x0 : ∀ a : ℂ, 0 < a.re → a.re < 1 → Xqe q 0 a =
      2 * (q : ℂ) ^ (1 / 2 - a) * (2 * (Real.pi : ℂ)) ^ (a - 1) * Complex.Gamma (1 - a) *
        Complex.sin ((Real.pi : ℂ) * a / 2) := by
    intro a h0 h1
    rw [Xqe_closed_form q 0 hq (Or.inl rfl) a h0 h1, Nat.cast_zero, add_zero]
  have x1 : ∀ a : ℂ, 0 < a.re → a.re < 1 → Xqe q 1 a =
      2 * (q : ℂ) ^ (1 / 2 - a) * (2 * (Real.pi : ℂ)) ^ (a - 1) * Complex.Gamma (1 - a) *
        Complex.cos ((Real.pi : ℂ) * a / 2) := by
    intro a h0 h1
    rw [Xqe_closed_form q 1 hq (Or.inr rfl) a h0 h1, Nat.cast_one,
      show (Real.pi : ℂ) * (a + 1) / 2 = (Real.pi : ℂ) * a / 2 + (Real.pi : ℂ) / 2 by ring,
      Complex.sin_add_pi_div_two]
  have hT : Complex.sin ((Real.pi : ℂ) * s / 2) * Complex.sin ((Real.pi : ℂ) * t / 2) -
      Complex.cos ((Real.pi : ℂ) * s / 2) * Complex.cos ((Real.pi : ℂ) * t / 2) =
      Complex.sin ((Real.pi : ℂ) * (s + t - 1) / 2) := by
    rw [show (Real.pi : ℂ) * (s + t - 1) / 2 =
        ((Real.pi : ℂ) * s / 2 + (Real.pi : ℂ) * t / 2) - (Real.pi : ℂ) / 2 by ring,
      Complex.sin_sub_pi_div_two, Complex.cos_add]
    ring
  have hD : 2 * Complex.sin ((Real.pi : ℂ) * (s + t - 1) / 2) *
      Complex.cos ((Real.pi : ℂ) * (s + t - 1) / 2) = Complex.sin ((Real.pi : ℂ) * (s + t - 1)) := by
    rw [← Complex.sin_two_mul]
    congr 1
    ring
  have hΓz : Complex.Gamma (s + t - 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hz0
  have hΓ1 : Complex.Gamma (1 - (s + t - 1)) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by rw [Complex.sub_re, Complex.one_re]; linarith)
  have hrefl := Complex.Gamma_mul_Gamma_one_sub (s + t - 1)
  have hsin : Complex.sin ((Real.pi : ℂ) * (s + t - 1)) ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hrefl
    exact mul_ne_zero hΓz hΓ1 hrefl
  have hG : Complex.sin ((Real.pi : ℂ) * (s + t - 1)) *
      (Complex.Gamma (s + t - 1) * Complex.Gamma (1 - (s + t - 1))) = (Real.pi : ℂ) := by
    rw [hrefl]
    field_simp
  have hP : (2 * (Real.pi : ℂ)) ^ (s - 1) * (2 * (Real.pi : ℂ)) ^ (t - 1) *
      (2 * (Real.pi : ℂ)) ^ (-(s + t - 1)) * (2 * (Real.pi : ℂ)) = 1 := by
    rw [← Complex.cpow_add _ _ h2pi, ← Complex.cpow_add _ _ h2pi,
      show s - 1 + (t - 1) + -(s + t - 1) = -1 by ring, Complex.cpow_neg_one,
      inv_mul_cancel₀ h2pi]
  have hQ : (q : ℂ) ^ (1 / 2 - s) * (q : ℂ) ^ (1 / 2 - t) = (q : ℂ) ^ (-(s + t - 1)) := by
    rw [← Complex.cpow_add _ _ hqC]
    congr 1
    ring
  have hzn : ∀ n : ℕ, s + t - 1 ≠ -(n : ℂ) := by
    intro n h
    have h' := congrArg Complex.re h
    rw [Complex.neg_re, Complex.natCast_re] at h'
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hzone : s + t - 1 ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at hz1
    exact lt_irrefl _ hz1
  rw [x0 s hs0 hs1, x0 t ht0 ht1, x1 s hs0 hs1, x1 t ht0 ht1]
  unfold Cq Dq
  rw [riemannZeta_one_sub hzn hzone, ← hQ]
  exact etm_alg hT hD hG hP hΓ1

/-! ### Points on the lines -/

lemma etm_sg_add (η x y : ℝ) : sg η x + sg η y - 1 = zl η (x + y) := by
  unfold sg zl
  push_cast
  ring

lemma etm_sg_sub (η x w : ℝ) : sg η (w - x) = 1 + zl η w - sg η x := by
  unfold sg zl
  push_cast
  ring

lemma etm_zl_re (η w : ℝ) : (zl η w).re = 2 * η := by simp [zl]

lemma etm_sg_continuous (η : ℝ) : Continuous (fun x : ℝ => sg η x) :=
  continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

/-- The `φ*` part of the integrand in the variables `s` and `z = s + t - 1`: the shape of
`barnes_special`. -/
lemma etm_B_pointwise (q : ℕ) (hq : 0 < q) (N : ℕ) (s z : ℂ) (hs0 : 0 < s.re) (hs1 : s.re < 1)
    (ht0 : 0 < (1 + z - s).re) (ht1 : (1 + z - s).re < 1) (hz0 : 0 < z.re) (hz1 : z.re < 1) :
    Wker s (1 + z - s) * (N : ℂ) ^ (s + (1 + z - s)) *
        (1 / 2 * (Xqe q 0 s * Xqe q 0 (1 + z - s) - Xqe q 1 s * Xqe q 1 (1 + z - s)) *
          Cq q (s + (1 + z - s) - 1)) =
      ((N : ℂ) ^ (1 + z) * (q : ℂ) ^ (-z) * Dq q z * Efun (1 + z) / Complex.Gamma (1 - z)) *
        (Complex.Gamma s * Complex.Gamma (1 - s) *
          (Complex.Gamma (s - z) * Complex.Gamma (1 + z - s))) := by
  have e2 : s + (1 + z - s) - 1 = z := by ring
  have e1 : s + (1 + z - s) = 1 + z := by ring
  have e3 : 1 - (1 + z - s) = s - z := by ring
  rw [etm_phi_identity q hq s (1 + z - s) hs0 hs1 ht0 ht1 (by rw [e2]; exact hz0)
    (by rw [e2]; exact hz1), e2, e1, e3]
  unfold Wker
  rw [e1]
  ring

end GouB2
