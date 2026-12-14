import Mathlib


namespace HermitianFactorial

theorem largeMultiple (B : ℤ) (hb : 0 ≤ B) :
    ∃ D : ℤ, B < D ∧ ∀ c : ℤ, 1 < c → c ≤ B → c ∣ D := by
  let F : ℤ := Nat.factorial B.toNat
  have hf : 1 ≤ F := by
    have := Nat.factorial_pos B.toNat
    unfold F
    omega
  refine ⟨(B + 1) * F, by nlinarith, ?_⟩
  intro c hc hcb
  have h : c.toNat ∣ Nat.factorial B.toNat :=
    Nat.dvd_factorial (by omega) (by omega)
  have h' : (c.toNat : ℤ) ∣ F := Int.natCast_dvd_natCast.mpr h
  rw [Int.toNat_of_nonneg (by omega)] at h'
  exact dvd_mul_of_dvd_right h' _

theorem obstruction {a b u v r s A N D : ℤ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hu : 1 ≤ u)
    (hab : a + b = A) (huv : u + v = 2 * D)
    (hr : r ≤ N) (hs : s ≤ N) (hs' : 1 ≤ s)
    (hD : A * (N + 2) + N < D)
    (hdiv : ∀ c : ℤ, 1 < c → c ≤ A * (N + 2) + N → c ∣ D)
    (he : a * u - r = 2) (hp : (b * v - s).natAbs.Prime) : False := by
  have hule : u ≤ N + 2 := by nlinarith
  let c := b * u + s
  have hc : 1 < c := by unfold c; nlinarith
  have hcb : c ≤ A * (N + 2) + N := by
    have hm := mul_le_mul (show b ≤ A by omega) hule (by omega) (by omega)
    unfold c
    omega
  have hcd := hdiv c hc hcb
  have hbd : D ≤ b * D := by nlinarith
  have hid : b * v - s = 2 * b * D - c := by
    unfold c
    rw [show v = 2 * D - u by omega]
    ring
  have hlt : c < b * v - s := by nlinarith
  have hdvd : c ∣ b * v - s := by
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right hcd _) (dvd_refl c)
  have := hp.eq_one_or_self_of_dvd c.natAbs (Int.natAbs_dvd_natAbs.mpr hdvd)
  omega

theorem parity {p q : ℤ} (h : 0 < p) (g : 0 < q)
    (hp : p.natAbs.Prime) (hq : q.natAbs.Prime)
    (k : ℤ) (hdiff : q = p + 2 * k - 1) : p = 2 ∨ q = 2 := by
  have := hp.eq_two_or_odd
  have := hq.eq_two_or_odd
  omega

end HermitianFactorial

theorem Conjectures.Cuts.Refuteb816ba0cfe610fb47f5d49d4 : ¬ (by
  classical
  exact ∃ M₀ : ℕ, ∀ (a d : ℤ) (z : GaussianInt),
    (M₀ : ℤ) ≤ a → (M₀ : ℤ) ≤ d → (M₀ : ℤ) ≤ z.re → (M₀ : ℤ) ≤ z.im →
    2 * z.norm ≤ a * d →
    ∃ (a₁ d₁ a₂ d₂ : ℤ) (z₁ z₂ : GaussianInt),
      1 ≤ a₁ ∧ 1 ≤ d₁ ∧ 1 ≤ z₁.re ∧ 1 ≤ z₁.im ∧
      1 ≤ a₂ ∧ 1 ≤ d₂ ∧ 1 ≤ z₂.re ∧ 1 ≤ z₂.im ∧
      0 < a₁ * d₁ - z₁.norm ∧ 0 < a₂ * d₂ - z₂.norm ∧
      (a₁ * d₁ - z₁.norm).natAbs.Prime ∧ (a₂ * d₂ - z₂.norm).natAbs.Prime ∧
      a₁ + a₂ = a ∧ d₁ + d₂ = d ∧ z₁ + z₂ = z) := by
  rintro ⟨M, h⟩
  let n : ℤ := (M : ℤ) + 1
  let z : GaussianInt := ⟨n, n + 1⟩
  have hn : 1 ≤ n := by unfold n; omega
  have hN : 0 ≤ z.norm := by
    change 0 ≤ n * n - (-1) * (n + 1) * (n + 1)
    nlinarith
  have hB : 2 * n + z.norm ≤ 2 * n * (z.norm + 2) + z.norm := by nlinarith
  obtain ⟨D, hD, hdiv⟩ := HermitianFactorial.largeMultiple
    (2 * n * (z.norm + 2) + z.norm) (by omega)
  have hm : (M : ℤ) ≤ n := by unfold n; omega
  obtain ⟨a, u, b, v, w, t, ha, hu, hx, hy, hb, hv, hi, hj, h₁, h₂, p, q, hab, huv, hwt⟩ :=
    h (2*n) (2*D) z (by omega) (by omega) hm (show (M : ℤ) ≤ n + 1 by omega)
      (by nlinarith)
  have hxx : w.re + t.re = n := congrArg (fun r : GaussianInt => r.re) hwt
  have hyy : w.im + t.im = n + 1 := congrArg (fun r : GaussianInt => r.im) hwt
  have hw : 1 ≤ w.norm := by unfold Zsqrtd.norm; nlinarith
  have ht : 1 ≤ t.norm := by unfold Zsqrtd.norm; nlinarith
  have hle : w.norm + t.norm ≤ z.norm := by
    rw [← hwt]
    change w.re*w.re - (-1)*w.im*w.im + (t.re*t.re - (-1)*t.im*t.im) ≤
      (w.re+t.re)*(w.re+t.re) - (-1)*(w.im+t.im)*(w.im+t.im)
    nlinarith
  have hwe : w.norm ≤ z.norm := by omega
  have hte : t.norm ≤ z.norm := by omega
  have he := HermitianFactorial.parity h₁ h₂ p q
    (2*n*D - n*u - D*a - n*n - n + n*w.re + (n+1)*w.im) (by
      unfold Zsqrtd.norm
      rw [show b = 2*n-a by omega, show v = 2*D-u by omega,
          show t.re = n-w.re by omega, show t.im = n+1-w.im by omega]
      ring)
  rcases he with he | he
  · exact HermitianFactorial.obstruction ha hb hu hab huv hwe hte ht hD hdiv he q
  · exact HermitianFactorial.obstruction hb ha hv ((add_comm b a).trans hab)
      ((add_comm v u).trans huv) hte hwe hw hD hdiv he p
