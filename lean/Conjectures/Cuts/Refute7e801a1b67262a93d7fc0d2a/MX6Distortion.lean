import Conjectures.Cuts.Refute7e801a1b67262a93d7fc0d2a.MX6Inverse
import Conjectures.Cuts.Refute7e801a1b67262a93d7fc0d2a.MX6Asymptotic

namespace AR.MX6

theorem common_polynomial_coeff_bound (l r : List ℂ)
    (hl : ∀ a ∈ l, ‖a‖ < 1) (hr : ∀ a ∈ r, ‖a‖ < 1)
    (p q Q : Polynomial ℂ)
    (hleft : (Q : PowerSeries ℂ) = product l * (p : PowerSeries ℂ))
    (hright : (Q : PowerSeries ℂ) = product r * (q : PowerSeries ℂ))
    (M : ℝ) (hM : 0 ≤ M) (hp : ∀ n, ‖p.coeff n‖ ≤ M) :
    ∀ n, ‖q.coeff n‖ ≤ (1+2*(r.length : ℝ))*(1+2*(l.length : ℝ))*M := by
  have hQ : ∀ n, ‖Q.coeff n‖ ≤ (1+2*(l.length : ℝ))*M := by
    intro n
    have h := product_coeff_bound l (fun a ha => (hl a ha).le)
      (p : PowerSeries ℂ) hM (by simpa using hp) n
    rw [← hleft, Polynomial.coeff_coe] at h
    exact h
  have hnonneg : 0 ≤ (1+2*(l.length : ℝ))*M := mul_nonneg (by positivity) hM
  intro n
  simpa only [mul_assoc] using
    inverse_product_coeff_bound r hr Q q hright _ hnonneg hQ n

theorem common_polynomial_distortion (l r : List ℂ)
    (hl : ∀ a ∈ l, ‖a‖ < 1) (hr : ∀ a ∈ r, ‖a‖ < 1)
    (p q Q : Polynomial ℂ) (k : ℕ) (hlen : l.length+r.length ≤ 2*k)
    (hleft : (Q : PowerSeries ℂ) = product l * (p : PowerSeries ℂ))
    (hright : (Q : PowerSeries ℂ) = product r * (q : PowerSeries ℂ))
    (M : ℝ) (hM : 0 ≤ M) (hp : ∀ n, ‖p.coeff n‖ ≤ M) :
    ∀ n, ‖q.coeff n‖ ≤ (1+2*(k : ℝ))^2*M := by
  have hs : (l.length : ℝ)+(r.length : ℝ) ≤ 2*(k : ℝ) := by exact_mod_cast hlen
  have hs2 : ((l.length : ℝ)+(r.length : ℝ))^2 ≤ (2*(k : ℝ))^2 :=
    pow_le_pow_left₀ (by positivity) hs 2
  have hprod : (1+2*(r.length : ℝ))*(1+2*(l.length : ℝ)) ≤ (1+2*(k : ℝ))^2 := by
    nlinarith [sq_nonneg ((l.length : ℝ)-(r.length : ℝ))]
  intro n
  exact (common_polynomial_coeff_bound l r hl hr p q Q hleft hright M hM hp n).trans
    (mul_le_mul_of_nonneg_right hprod hM)


end AR.MX6
