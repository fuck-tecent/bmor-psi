import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.Remainders
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.Core01
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.MinkowskiKernel

/- Adapted from the Conway–Schneeberger fifteen theorem formalization
by Kenta Kitamura. Copyright 2026 Kenta Kitamura.
Apache License, Version 2.0. Upstream revision 4fafb6bb0d8fb1129b11e348b7ede02330da8b5c.
Ported to the Goldbach toolchain. -/

/-! The two geometry-of-numbers constructions for x² + y² + 3z², its integral descents,
and the exceptional values of the form 9ᵃ(9b + 6). -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen

open Matrix

namespace Ankeny113

open Ankeny

def formR1 (m c B t x y z : ℤ) : ℤ := t * (c * x + B * y) + 2 * m * z

def formQ1 (m c B h' t x y z : ℤ) : ℤ :=
  3 * formR1 m c B t x y z ^ 2 + formPsi c B h' x y

def formR2 (u c b t x y z : ℤ) : ℤ := t * (c * x + b * y) + 2 * u * z

def formQ2 (u c b h' t x y z : ℤ) : ℤ :=
  formR2 u c b t x y z ^ 2 + 3 * formPsi c b h' x y

theorem formQ1_pos {m c B h' t : ℤ} (hc : 0 < c) (hm : 0 < m)
    (hch : c * h' = B ^ 2 + 12 * m) {x y z : ℤ}
    (hxyz : ¬(x = 0 ∧ y = 0 ∧ z = 0)) :
    0 < formQ1 m c B h' t x y z := by
  have h12 : (0 : ℤ) < 12 * m := by linarith
  by_cases hxy : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := hxy
    have hz : z ≠ 0 := fun hz => hxyz ⟨rfl, rfl, hz⟩
    have hQ : formQ1 m c B h' t 0 0 z = 3 * (2 * m * z) ^ 2 := by
      unfold formQ1 formR1 formPsi
      ring
    rw [hQ]
    have hmz : 2 * m * z ≠ 0 := mul_ne_zero (by positivity) hz
    rcases lt_or_gt_of_ne hmz with h' | h' <;> nlinarith
  · have hxy' : x ≠ 0 ∨ y ≠ 0 := by tauto
    have h1 := formPsi_pos hc h12 hch hxy'
    have h2 := sq_nonneg (formR1 m c B t x y z)
    unfold formQ1
    linarith

theorem formQ2_pos {u c b h' t : ℤ} (hc : 0 < c) (hu : 0 < u)
    (hch : c * h' = b ^ 2 + 4 * u) {x y z : ℤ}
    (hxyz : ¬(x = 0 ∧ y = 0 ∧ z = 0)) :
    0 < formQ2 u c b h' t x y z := by
  have h4 : (0 : ℤ) < 4 * u := by linarith
  by_cases hxy : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := hxy
    have hz : z ≠ 0 := fun hz => hxyz ⟨rfl, rfl, hz⟩
    have hQ : formQ2 u c b h' t 0 0 z = (2 * u * z) ^ 2 := by
      unfold formQ2 formR2 formPsi
      ring
    rw [hQ]
    have hmz : 2 * u * z ≠ 0 := mul_ne_zero (by positivity) hz
    rcases lt_or_gt_of_ne hmz with h' | h' <;> nlinarith
  · have hxy' : x ≠ 0 ∨ y ≠ 0 := by tauto
    have h1 := formPsi_pos hc h4 hch hxy'
    have h2 := sq_nonneg (formR2 u c b t x y z)
    unfold formQ2
    linarith

theorem mu_dvd_formQ1 {m c B h' t : ℤ} (hch : c * h' = B ^ 2 + 12 * m)
    (hmt : 4 * m ∣ 3 * c * t ^ 2 + 1) (hcm : IsCoprime c (4 * m)) (x y z : ℤ) :
    4 * m ∣ formQ1 m c B h' t x y z := by
  obtain ⟨k, hk⟩ := hmt
  have hdvd : 4 * m ∣ c * formQ1 m c B h' t x y z := by
    refine ⟨k * (c * x + B * y) ^ 2 + 3 * c * t * (c * x + B * y) * z
      + 3 * c * m * z ^ 2 + 3 * y ^ 2, ?_⟩
    unfold formQ1 formR1 formPsi
    linear_combination ((c * x + B * y) ^ 2) * hk + y ^ 2 * hch
  exact hcm.symm.dvd_of_dvd_mul_left hdvd

theorem mu_dvd_formQ2 {u c b h' t : ℤ} (hch : c * h' = b ^ 2 + 4 * u)
    (hut : 4 * u ∣ c * t ^ 2 + 3) (hcu : IsCoprime c (4 * u)) (x y z : ℤ) :
    4 * u ∣ formQ2 u c b h' t x y z := by
  obtain ⟨k, hk⟩ := hut
  have hdvd : 4 * u ∣ c * formQ2 u c b h' t x y z := by
    refine ⟨k * (c * x + b * y) ^ 2 + c * t * (c * x + b * y) * z
      + c * u * z ^ 2 + 3 * y ^ 2, ?_⟩
    unfold formQ2 formR2 formPsi
    linear_combination ((c * x + b * y) ^ 2) * hk + 3 * y ^ 2 * hch
  exact hcu.symm.dvd_of_dvd_mul_left hdvd

theorem eq_mu_or_two_mu {μ v : ℤ} (hμ : 0 < μ) (hv : μ ∣ v)
    (h0 : 0 < v) (h2 : 2 * v < 5 * μ) : v = μ ∨ v = 2 * μ := by
  obtain ⟨k, rfl⟩ := hv
  have h1 : 1 ≤ k := by nlinarith
  have hk2 : k < 3 := by nlinarith
  interval_cases k
  · exact Or.inl (by ring)
  · exact Or.inr (by ring)

theorem cQ1_eq_sq_add_three {m c B h' t : ℤ} (hch : c * h' = B ^ 2 + 12 * m)
    (x y z : ℤ) :
    c * formQ1 m c B h' t x y z
      = (c * x + B * y) ^ 2
        + 3 * (c * t ^ 2 * (c * x + B * y) ^ 2
          + 4 * c * t * (c * x + B * y) * m * z + 4 * c * m ^ 2 * z ^ 2
          + 4 * m * y ^ 2) := by
  unfold formQ1 formR1 formPsi
  linear_combination y ^ 2 * hch

lemma zmod3_no_sq_eq_two : ∀ a : ZMod 3, a ^ 2 ≠ 2 := by decide

lemma zmod3_sq_of_ne_zero (a : ZMod 3) (ha : a ≠ 0) : a ^ 2 = 1 := by
  revert ha; revert a; decide

theorem formQ1_ne_eight_mul {m c B h' t : ℤ}
    (hch : c * h' = B ^ 2 + 12 * m)
    (hc3 : ((c : ZMod 3)) = ((m : ℤ) : ZMod 3))
    (hm3 : ((m : ℤ) : ZMod 3) ≠ 0) (x y z : ℤ) :
    formQ1 m c B h' t x y z ≠ 8 * m := by
  intro hQ
  have hkey := cQ1_eq_sq_add_three (t := t) hch x y z
  rw [hQ] at hkey
  have hcast := congrArg (fun w : ℤ => (w : ZMod 3)) hkey
  push_cast at hcast
  have h3 : (3 : ZMod 3) = 0 := by decide
  rw [h3, zero_mul, add_zero] at hcast

  rw [hc3] at hcast
  have h8 : (8 : ZMod 3) = 2 := by decide
  rw [h8] at hcast
  have hm2 : ((m : ℤ) : ZMod 3) ^ 2 = 1 := zmod3_sq_of_ne_zero _ hm3
  exact zmod3_no_sq_eq_two
    ((m : ZMod 3) * (x : ZMod 3) + (B : ZMod 3) * (y : ZMod 3))
    (by linear_combination -hcast + 2 * hm2)

theorem formQ2_ne_eight_mul {u c b h' t : ℤ}
    (hu3 : ((u : ℤ) : ZMod 3) = 1) (x y z : ℤ) :
    formQ2 u c b h' t x y z ≠ 8 * u := by
  intro hQ
  have hkey : formR2 u c b t x y z ^ 2 + 3 * formPsi c b h' x y = 8 * u := hQ
  have hcast := congrArg (fun w : ℤ => (w : ZMod 3)) hkey
  push_cast at hcast
  have h3 : (3 : ZMod 3) = 0 := by decide
  rw [h3, zero_mul, add_zero] at hcast
  rw [hu3] at hcast
  have h8 : (8 : ZMod 3) * 1 = 2 := by decide
  rw [h8] at hcast
  exact zmod3_no_sq_eq_two _ hcast

theorem formQ1_eq_mu {m c B h' t : ℤ} (hc : 0 < c) (hm : 0 < m)
    (hch : c * h' = B ^ 2 + 12 * m)
    (hmt : 4 * m ∣ 3 * c * t ^ 2 + 1) (hcm : IsCoprime c (4 * m))
    (hc3 : ((c : ZMod 3)) = ((m : ℤ) : ZMod 3))
    (hm3 : ((m : ℤ) : ZMod 3) ≠ 0)
    {x y z : ℤ} (hne : ¬(x = 0 ∧ y = 0 ∧ z = 0))
    (hlt : 2 * formQ1 m c B h' t x y z < 5 * (4 * m)) :
    formQ1 m c B h' t x y z = 4 * m := by
  have hμ : (0 : ℤ) < 4 * m := by linarith
  rcases eq_mu_or_two_mu hμ (mu_dvd_formQ1 hch hmt hcm x y z)
    (formQ1_pos hc hm hch (t := t) hne) hlt with h | h
  · exact h
  · exfalso
    exact formQ1_ne_eight_mul hch hc3 hm3 x y z (by linarith [h])

theorem formQ2_eq_mu {u c b h' t : ℤ} (hc : 0 < c) (hu : 0 < u)
    (hch : c * h' = b ^ 2 + 4 * u)
    (hut : 4 * u ∣ c * t ^ 2 + 3) (hcu : IsCoprime c (4 * u))
    (hu3 : ((u : ℤ) : ZMod 3) = 1)
    {x y z : ℤ} (hne : ¬(x = 0 ∧ y = 0 ∧ z = 0))
    (hlt : 2 * formQ2 u c b h' t x y z < 5 * (4 * u)) :
    formQ2 u c b h' t x y z = 4 * u := by
  have hμ : (0 : ℤ) < 4 * u := by linarith
  rcases eq_mu_or_two_mu hμ (mu_dvd_formQ2 hch hut hcu x y z)
    (formQ2_pos hc hu hch (t := t) hne) hlt with h | h
  · exact h
  · exfalso
    exact formQ2_ne_eight_mul hu3 x y z (by linarith [h])

theorem descent_I_oo {m R X Y : ℤ} (h : 3 * R ^ 2 + X ^ 2 + Y ^ 2 = 4 * m)
    (hR : Odd R) (hX : Odd X) (hY : Even Y) :
    ∃ a b c : ℤ, a ^ 2 + b ^ 2 + 3 * c ^ 2 = m := by
  obtain ⟨t, rfl⟩ := hY
  obtain ⟨a, ha⟩ := hR
  obtain ⟨b, hb⟩ := hX
  rcases Int.even_or_odd (a + b) with ⟨j, hj⟩ | ⟨j, hj⟩
  ·
    have hk : X = R + 4 * (j - a) := by omega
    refine ⟨R + (j - a), t, j - a, ?_⟩
    have h4 : 4 * ((R + (j - a)) ^ 2 + t ^ 2 + 3 * (j - a) ^ 2) = 4 * m := by
      linear_combination h - (X + R + 4 * (j - a)) * hk
    omega
  ·
    have hk : X = 4 * (j + 1) - R := by omega
    refine ⟨R - (j + 1), t, j + 1, ?_⟩
    have h4 : 4 * ((R - (j + 1)) ^ 2 + t ^ 2 + 3 * (j + 1) ^ 2) = 4 * m := by
      linear_combination h - (X - R + 4 * (j + 1)) * hk
    omega

theorem descent_I {m R X Y : ℤ} (h : 3 * R ^ 2 + X ^ 2 + Y ^ 2 = 4 * m) :
    ∃ a b c : ℤ, a ^ 2 + b ^ 2 + 3 * c ^ 2 = m := by
  rcases Int.even_or_odd R with ⟨r, rfl⟩ | hR
  · rcases Int.even_or_odd X with ⟨s, rfl⟩ | ⟨s, hs⟩
    · rcases Int.even_or_odd Y with ⟨t, rfl⟩ | ⟨t, ht⟩
      · refine ⟨s, t, r, ?_⟩
        have h4 : 4 * (s ^ 2 + t ^ 2 + 3 * r ^ 2) = 4 * m := by linear_combination h
        omega
      · exfalso
        subst ht
        have hexp : 12 * r ^ 2 + 4 * s ^ 2 + (4 * t ^ 2 + 4 * t + 1) = 4 * m := by
          linear_combination h
        omega
    · subst hs
      rcases Int.even_or_odd Y with ⟨t, rfl⟩ | ⟨t, ht⟩
      · exfalso
        have hexp : 12 * r ^ 2 + (4 * s ^ 2 + 4 * s + 1) + 4 * t ^ 2 = 4 * m := by
          linear_combination h
        omega
      · exfalso
        subst ht
        have hexp : 12 * r ^ 2 + (4 * s ^ 2 + 4 * s + 1)
            + (4 * t ^ 2 + 4 * t + 1) = 4 * m := by
          linear_combination h
        omega
  · rcases Int.even_or_odd X with ⟨s, hs⟩ | hX
    ·
      rcases Int.even_or_odd Y with ⟨t, rfl⟩ | hY
      · exfalso
        obtain ⟨r, rfl⟩ := hR
        subst hs
        have hexp : (12 * r ^ 2 + 12 * r + 3) + 4 * s ^ 2 + 4 * t ^ 2 = 4 * m := by
          linear_combination h
        omega
      · exact descent_I_oo (by linear_combination h) hR hY ⟨s, hs⟩
    · rcases Int.even_or_odd Y with hY | ⟨t, ht⟩
      · exact descent_I_oo h hR hX hY
      · exfalso
        obtain ⟨r, rfl⟩ := hR
        obtain ⟨s, rfl⟩ := hX
        subst ht
        have hexp : (12 * r ^ 2 + 12 * r + 3) + (4 * s ^ 2 + 4 * s + 1)
            + (4 * t ^ 2 + 4 * t + 1) = 4 * m := by
          linear_combination h
        omega

theorem descent_II_oo {u R X Y : ℤ} (h : R ^ 2 + 3 * X ^ 2 + 3 * Y ^ 2 = 4 * u)
    (hR : Odd R) (hX : Odd X) (hY : Even Y) :
    ∃ a b c : ℤ, a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 = u := by
  obtain ⟨t, rfl⟩ := hY
  obtain ⟨a, ha⟩ := hR
  obtain ⟨b, hb⟩ := hX
  rcases Int.even_or_odd (a + b) with ⟨j, hj⟩ | ⟨j, hj⟩
  ·
    have hk : R = X + 4 * (a - j) := by omega
    refine ⟨X + (a - j), a - j, t, ?_⟩
    have h4 : 4 * ((X + (a - j)) ^ 2 + 3 * (a - j) ^ 2 + 3 * t ^ 2) = 4 * u := by
      linear_combination h - (R + X + 4 * (a - j)) * hk
    omega
  ·
    have hk : R = 4 * (j + 1) - X := by omega
    refine ⟨X - (j + 1), j + 1, t, ?_⟩
    have h4 : 4 * ((X - (j + 1)) ^ 2 + 3 * (j + 1) ^ 2 + 3 * t ^ 2) = 4 * u := by
      linear_combination h - (R - X + 4 * (j + 1)) * hk
    omega

theorem descent_II {u R X Y : ℤ} (h : R ^ 2 + 3 * X ^ 2 + 3 * Y ^ 2 = 4 * u) :
    ∃ a b c : ℤ, a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 = u := by
  rcases Int.even_or_odd R with ⟨r, rfl⟩ | hR
  · rcases Int.even_or_odd X with ⟨s, rfl⟩ | ⟨s, hs⟩
    · rcases Int.even_or_odd Y with ⟨t, rfl⟩ | ⟨t, ht⟩
      · refine ⟨r, s, t, ?_⟩
        have h4 : 4 * (r ^ 2 + 3 * s ^ 2 + 3 * t ^ 2) = 4 * u := by
          linear_combination h
        omega
      · exfalso
        subst ht
        have hexp : 4 * r ^ 2 + 12 * s ^ 2 + (12 * t ^ 2 + 12 * t + 3) = 4 * u := by
          linear_combination h
        omega
    · subst hs
      rcases Int.even_or_odd Y with ⟨t, rfl⟩ | ⟨t, ht⟩
      · exfalso
        have hexp : 4 * r ^ 2 + (12 * s ^ 2 + 12 * s + 3) + 12 * t ^ 2 = 4 * u := by
          linear_combination h
        omega
      · exfalso
        subst ht
        have hexp : 4 * r ^ 2 + (12 * s ^ 2 + 12 * s + 3)
            + (12 * t ^ 2 + 12 * t + 3) = 4 * u := by
          linear_combination h
        omega
  · rcases Int.even_or_odd X with ⟨s, hs⟩ | hX
    · rcases Int.even_or_odd Y with ⟨t, rfl⟩ | hY
      · exfalso
        obtain ⟨r, rfl⟩ := hR
        subst hs
        have hexp : (4 * r ^ 2 + 4 * r + 1) + 12 * s ^ 2 + 12 * t ^ 2 = 4 * u := by
          linear_combination h
        omega
      · exact descent_II_oo (by linear_combination h) hR hY ⟨s, hs⟩
    · rcases Int.even_or_odd Y with hY | ⟨t, ht⟩
      · exact descent_II_oo h hR hX hY
      · exfalso
        obtain ⟨r, rfl⟩ := hR
        obtain ⟨s, rfl⟩ := hX
        subst ht
        have hexp : (4 * r ^ 2 + 4 * r + 1) + (12 * s ^ 2 + 12 * s + 3)
            + (12 * t ^ 2 + 12 * t + 3) = 4 * u := by
          linear_combination h
        omega

theorem core_I {m : ℕ} (hm : 0 < m) (hsf : Squarefree m) (hm3 : ¬ 3 ∣ m)
    {q : ℕ} (hq : q.Prime) (hq4 : (Nat.mod q 4) = 1)
    {c B h' t : ℤ} (hcq : c = (q : ℤ))
    (hch : c * h' = B ^ 2 + 12 * (m : ℤ))
    (hmt : 4 * (m : ℤ) ∣ 3 * c * t ^ 2 + 1)
    (hcm : IsCoprime c (4 * (m : ℤ)))
    (hc3 : (c : ZMod 3) = (((m : ℕ) : ℤ) : ZMod 3))
    {x y z : ℤ} (hne : ¬(x = 0 ∧ y = 0 ∧ z = 0))
    (hlt : formQ1 (m : ℤ) c B h' t x y z < 10 * (m : ℤ)) :
    ∃ R X Y : ℤ, 3 * R ^ 2 + X ^ 2 + Y ^ 2 = 4 * (m : ℤ) := by
  simp only [natRemainder_eq] at *
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hc : 0 < c := by
    rw [hcq]
    exact_mod_cast hq.pos
  have hm30 : (((m : ℕ) : ℤ) : ZMod 3) ≠ 0 := by
    intro h0
    apply hm3
    have h1 : (3 : ℤ) ∣ ((m : ℕ) : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h0
    exact_mod_cast h1
  have hQm : formQ1 (m : ℤ) c B h' t x y z = 4 * (m : ℤ) :=
    formQ1_eq_mu hc hmZ hch hmt hcm hc3 hm30 hne (by linarith)
  set v : ℤ := formPsi c B h' x y with hvd
  set R₁ : ℤ := formR1 (m : ℤ) c B t x y z with hRd
  have hv : 3 * R₁ ^ 2 + v = 4 * (m : ℤ) := by rw [hRd, hvd]; exact hQm
  have hcpsi : c * v = (c * x + B * y) ^ 2 + 12 * (m : ℤ) * y ^ 2 := by
    rw [hvd]; exact c_mul_formPsi hch x y
  have hv0 : 0 ≤ v := by
    rw [hvd]; exact formPsi_nonneg hc (by linarith) hch x y
  have hVv : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg hv0
  have h2sq : ∃ X Y : ℕ, v.toNat = X ^ 2 + Y ^ 2 := by
    rw [Nat.eq_sq_add_sq_iff]
    intro p hpmem hp43
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    haveI : Fact p.Prime := ⟨hpp⟩
    have hpV : p ∣ v.toNat := Nat.dvd_of_mem_primeFactors hpmem
    have hV0 : v.toNat ≠ 0 := (Nat.mem_primeFactors.mp hpmem).2.2
    have hp2 : p ≠ 2 := by omega
    have hpq : p ≠ q := by intro h; rw [h] at hp43; omega
    have hppZ : Prime ((p : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp hpp
    have hpvZ : ((p : ℕ) : ℤ) ∣ v := by
      have h := Int.natCast_dvd_natCast.mpr hpV
      rwa [hVv] at h
    have hpc : ¬ ((p : ℕ) : ℤ) ∣ c := by
      rw [hcq]
      intro hdvd
      have hq' : p ∣ q := by exact_mod_cast hdvd
      exact hpq ((Nat.prime_dvd_prime_iff_eq hpp hq).mp hq')
    have hp3 : p ≠ 3 := by
      intro rfl3
      subst rfl3
      have h3v : (3 : ℤ) ∣ v := by exact_mod_cast hpvZ
      have h3m : (3 : ℤ) ∣ 4 * (m : ℤ) := by
        have : (3 : ℤ) ∣ 3 * R₁ ^ 2 + v := dvd_add ⟨R₁ ^ 2, by ring⟩ h3v
        rwa [hv] at this
      have h3mN : (3 : ℤ) ∣ (m : ℤ) := by omega
      exact hm3 (by exact_mod_cast h3mN)
    by_cases hpm : p ∣ m
    ·
      exfalso
      have hpmZ : ((p : ℕ) : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hpm
      have hpR : ((p : ℕ) : ℤ) ∣ R₁ := by
        have hp3Z : ¬ ((p : ℕ) : ℤ) ∣ (3 : ℤ) := by
          intro hd
          have h3' : p ∣ 3 := by exact_mod_cast hd
          exact hp3 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h3')
        have hd32 : ((p : ℕ) : ℤ) ∣ 3 * R₁ ^ 2 := by
          have hRe : 3 * R₁ ^ 2 = 4 * (m : ℤ) - v := by rw [← hv]; ring
          rw [hRe]
          exact dvd_sub (Dvd.dvd.mul_left hpmZ 4) hpvZ
        rcases hppZ.dvd_mul.mp hd32 with h3 | hR2
        · exact absurd h3 hp3Z
        · exact hppZ.dvd_of_dvd_pow (n := 2) hR2
      have hpA : ((p : ℕ) : ℤ) ∣ (c * x + B * y) := by
        refine hppZ.dvd_of_dvd_pow (n := 2) ?_
        have hAe : (c * x + B * y) ^ 2 = c * v - 12 * (m : ℤ) * y ^ 2 := by
          rw [hcpsi]; ring
        rw [hAe]
        exact dvd_sub (Dvd.dvd.mul_left hpvZ c)
          ((hpmZ.mul_left 12).mul_right (y ^ 2))
      obtain ⟨m₁, hm₁⟩ := hpm
      have hpm₁ : ¬ p ∣ m₁ := by
        rintro ⟨k, hk⟩
        have hu := Nat.isUnit_iff.mp (hsf p ⟨k, by rw [hm₁, hk]; ring⟩)
        have h2le := hpp.two_le
        omega
      obtain ⟨R', hR'⟩ := hpR
      obtain ⟨A', hA'⟩ := hpA
      have hmZcast : (m : ℤ) = ((p : ℕ) : ℤ) * ((m₁ : ℕ) : ℤ) := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hm₁
      have hpne : ((p : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hpp.pos.ne'
      have hcancel : 4 * ((m₁ : ℕ) : ℤ) * (c - 3 * y ^ 2)
          = ((p : ℕ) : ℤ) * (3 * c * R' ^ 2 + A' ^ 2) := by
        refine mul_left_cancel₀ hpne ?_
        linear_combination (-c) * hv + hcpsi
          + (3 * c * (R₁ + ((p : ℕ) : ℤ) * R')) * hR'
          + ((c * x + B * y) + ((p : ℕ) : ℤ) * A') * hA'
          + (-(4 * c - 12 * y ^ 2)) * hmZcast
      have hdvd2 : ((p : ℕ) : ℤ) ∣ (c - 3 * y ^ 2) := by
        rcases hppZ.dvd_mul.mp ⟨3 * c * R' ^ 2 + A' ^ 2, hcancel⟩ with h | h
        · rcases hppZ.dvd_mul.mp h with h4 | hm₁'
          · exfalso
            have h4' : p ∣ 4 := by exact_mod_cast h4
            have h2' : p ∣ 2 := hpp.dvd_of_dvd_pow
              (n := 2) (by rwa [show (2 : ℕ) ^ 2 = 4 by norm_num])
            exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h2')
          · exact absurd (Int.natCast_dvd_natCast.mp hm₁') hpm₁
        · exact h
      have hsq3c : IsSquare ((3 * c : ℤ) : ZMod p) := by
        have h0 : ((c - 3 * y ^ 2 : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd2
        push_cast at h0 ⊢
        exact ⟨3 * ((y : ℤ) : ZMod p), by linear_combination 3 * h0⟩
      have hsqn3c : IsSquare ((-(3 * c) : ℤ) : ZMod p) := by
        have hpd : ((p : ℕ) : ℤ) ∣ 3 * c * t ^ 2 + 1 :=
          dvd_trans (Dvd.dvd.mul_left hpmZ 4) hmt
        have h0 : ((3 * c * t ^ 2 + 1 : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpd
        push_cast at h0 ⊢
        exact ⟨3 * ((c : ℤ) : ZMod p) * ((t : ℤ) : ZMod p),
          by linear_combination (-(3 : ZMod p) * ((c : ℤ) : ZMod p)) * h0⟩
      have h3c0 : ((3 * c : ℤ) : ZMod p) ≠ 0 := by
        intro h0
        have hd : ((p : ℕ) : ℤ) ∣ 3 * c := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
        rcases hppZ.dvd_mul.mp hd with h3 | hc'
        · have h3' : p ∣ 3 := by exact_mod_cast h3
          exact hp3 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h3')
        · exact hpc hc'
      have hsqneg : IsSquare (-1 : ZMod p) := by
        have hmul := hsqn3c.mul hsq3c.inv
        have he : ((-(3 * c) : ℤ) : ZMod p) * (((3 * c : ℤ) : ZMod p))⁻¹ = -1 := by
          push_cast at h3c0 ⊢
          rw [neg_mul, mul_inv_cancel₀ h3c0]
        rwa [he] at hmul
      rw [ZMod.exists_sq_eq_neg_one_iff] at hsqneg
      exact hsqneg hp43
    ·
      have hmp0 : ((12 * m : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        have hd : p ∣ 12 * m := (CharP.cast_eq_zero_iff (ZMod p) p _).mp h0
        rcases (Nat.Prime.dvd_mul hpp).mp hd with h12 | hm'
        · have h12' : p ∣ 4 * 3 := by rwa [show (4 * 3 : ℕ) = 12 by norm_num]
          rcases (Nat.Prime.dvd_mul hpp).mp h12' with h4 | h3
          · have h2' : p ∣ 2 := hpp.dvd_of_dvd_pow
              (n := 2) (by rwa [show (2 : ℕ) ^ 2 = 4 by norm_num])
            exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h2')
          · exact hp3 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h3)
        · exact hpm hm'
      have hnsm : ¬ IsSquare (-((12 * m : ℕ)) : ZMod p) := by
        intro hsq
        have hsqm : IsSquare (((12 * m : ℕ)) : ZMod p) := by
          have hveq : ((v : ℤ) : ZMod p) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpvZ
          have hcast := congrArg (fun w : ℤ => (w : ZMod p)) hv
          push_cast at hcast
          refine ⟨3 * ((R₁ : ℤ) : ZMod p), ?_⟩
          push_cast
          linear_combination -3 * hcast + 3 * hveq
        have hone : IsSquare (-1 : ZMod p) := by
          have hmul := hsq.mul hsqm.inv
          have he : (-((12 * m : ℕ)) : ZMod p) * (((12 * m : ℕ)) : ZMod p)⁻¹ = -1 := by
            field_simp
          rwa [he] at hmul
        rw [ZMod.exists_sq_eq_neg_one_iff] at hone
        exact hone hp43
      have hcN : ((c.natAbs : ℕ) : ℤ) = c := Int.natAbs_of_nonneg hc.le
      have hEqN : c.natAbs * v.toNat
          = (c * x + B * y).natAbs ^ 2 + (12 * m) * y.natAbs ^ 2 := by
        have hcast : ((c.natAbs * v.toNat : ℕ) : ℤ)
            = (((c * x + B * y).natAbs ^ 2 + (12 * m) * y.natAbs ^ 2 : ℕ) : ℤ) := by
          push_cast
          rw [abs_of_nonneg hc.le, sq_abs, sq_abs, hVv]
          linarith [hcpsi]
        exact_mod_cast hcast
      have hcabs0 : c.natAbs ≠ 0 := by
        intro h0
        rw [Int.natAbs_eq_zero] at h0
        exact hc.ne' h0
      have hprod0 : c.natAbs * v.toNat ≠ 0 := Nat.mul_ne_zero hcabs0 hV0
      have heven := even_padicValNat_of_not_isSquare hnsm
        (c.natAbs * v.toNat) (c * x + B * y).natAbs y.natAbs hEqN hprod0
      have hpcabs : ¬ p ∣ c.natAbs := by
        intro hdvd
        exact hpc (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hdvd))
      rw [Nat.multiplicity_mul hcabs0 hV0,
        multiplicity_eq_zero_of_not_dvd hpcabs, zero_add] at heven
      simpa only [Nat.padicValNat_def] using heven
  obtain ⟨X, Y, hXY⟩ := h2sq
  refine ⟨R₁, X, Y, ?_⟩
  have hvXY : v = (X : ℤ) ^ 2 + (Y : ℤ) ^ 2 := by
    rw [← hVv]
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hXY
  linarith [hv, hvXY]

theorem core_II {u : ℕ} (hu : 0 < u) (hsf : Squarefree u) (hu3 : (Nat.mod u 3) = 1)
    {q : ℕ} (hq : q.Prime) (hq4 : (Nat.mod q 4) = 1)
    {c b h' t : ℤ} (hcq : c = (q : ℤ))
    (hch : c * h' = b ^ 2 + 4 * (u : ℤ))
    (hut : 4 * (u : ℤ) ∣ c * t ^ 2 + 3)
    (hcu : IsCoprime c (4 * (u : ℤ)))
    {x y z : ℤ} (hne : ¬(x = 0 ∧ y = 0 ∧ z = 0))
    (hlt : formQ2 (u : ℤ) c b h' t x y z < 10 * (u : ℤ)) :
    ∃ R X Y : ℤ, R ^ 2 + 3 * X ^ 2 + 3 * Y ^ 2 = 4 * (u : ℤ) := by
  simp only [natRemainder_eq] at *
  have huZ : (0 : ℤ) < (u : ℤ) := by exact_mod_cast hu
  have hc : 0 < c := by
    rw [hcq]
    exact_mod_cast hq.pos
  have hu3Z : (((u : ℕ) : ℤ) : ZMod 3) = 1 := by
    have h1 : ((u : ℕ) : ZMod 3) = (((HMod.hMod u 3) : ℕ) : ZMod 3) := (ZMod.natCast_mod u 3).symm
    rw [hu3] at h1
    push_cast at h1 ⊢
    rw [h1]
  have hQm : formQ2 (u : ℤ) c b h' t x y z = 4 * (u : ℤ) :=
    formQ2_eq_mu hc huZ hch hut hcu hu3Z hne (by linarith)
  set v : ℤ := formPsi c b h' x y with hvd
  set R₁ : ℤ := formR2 (u : ℤ) c b t x y z with hRd
  have hv : R₁ ^ 2 + 3 * v = 4 * (u : ℤ) := by rw [hRd, hvd]; exact hQm
  have hcpsi : c * v = (c * x + b * y) ^ 2 + 4 * (u : ℤ) * y ^ 2 := by
    rw [hvd]; exact c_mul_formPsi hch x y
  have hv0 : 0 ≤ v := by
    rw [hvd]; exact formPsi_nonneg hc (by linarith) hch x y
  have hVv : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg hv0
  have h2sq : ∃ X Y : ℕ, v.toNat = X ^ 2 + Y ^ 2 := by
    rw [Nat.eq_sq_add_sq_iff]
    intro p hpmem hp43
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    haveI : Fact p.Prime := ⟨hpp⟩
    have hpV : p ∣ v.toNat := Nat.dvd_of_mem_primeFactors hpmem
    have hV0 : v.toNat ≠ 0 := (Nat.mem_primeFactors.mp hpmem).2.2
    have hp2 : p ≠ 2 := by omega
    have hpq : p ≠ q := by intro h; rw [h] at hp43; omega
    have hppZ : Prime ((p : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp hpp
    have hpvZ : ((p : ℕ) : ℤ) ∣ v := by
      have h := Int.natCast_dvd_natCast.mpr hpV
      rwa [hVv] at h
    have hpc : ¬ ((p : ℕ) : ℤ) ∣ c := by
      rw [hcq]
      intro hdvd
      have hq' : p ∣ q := by exact_mod_cast hdvd
      exact hpq ((Nat.prime_dvd_prime_iff_eq hpp hq).mp hq')
    by_cases hpu : p ∣ u
    ·
      exfalso
      have hp3 : p ≠ 3 := by
        rintro rfl
        obtain ⟨k, hk⟩ := hpu
        omega
      have hpuZ : ((p : ℕ) : ℤ) ∣ (u : ℤ) := Int.natCast_dvd_natCast.mpr hpu
      have hpR : ((p : ℕ) : ℤ) ∣ R₁ := by
        refine hppZ.dvd_of_dvd_pow (n := 2) ?_
        have hRe : R₁ ^ 2 = 4 * (u : ℤ) - 3 * v := by rw [← hv]; ring
        rw [hRe]
        exact dvd_sub (Dvd.dvd.mul_left hpuZ 4) (Dvd.dvd.mul_left hpvZ 3)
      have hpA : ((p : ℕ) : ℤ) ∣ (c * x + b * y) := by
        refine hppZ.dvd_of_dvd_pow (n := 2) ?_
        have hAe : (c * x + b * y) ^ 2 = c * v - 4 * (u : ℤ) * y ^ 2 := by
          rw [hcpsi]; ring
        rw [hAe]
        exact dvd_sub (Dvd.dvd.mul_left hpvZ c)
          ((hpuZ.mul_left 4).mul_right (y ^ 2))
      obtain ⟨u₁, hu₁⟩ := hpu
      have hpu₁ : ¬ p ∣ u₁ := by
        rintro ⟨k, hk⟩
        have hunit := Nat.isUnit_iff.mp (hsf p ⟨k, by rw [hu₁, hk]; ring⟩)
        have h2le := hpp.two_le
        omega
      obtain ⟨R', hR'⟩ := hpR
      obtain ⟨A', hA'⟩ := hpA
      have huZcast : (u : ℤ) = ((p : ℕ) : ℤ) * ((u₁ : ℕ) : ℤ) := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hu₁
      have hpne : ((p : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hpp.pos.ne'
      have hcancel : 4 * ((u₁ : ℕ) : ℤ) * (c - 3 * y ^ 2)
          = ((p : ℕ) : ℤ) * (c * R' ^ 2 + 3 * A' ^ 2) := by
        refine mul_left_cancel₀ hpne ?_
        linear_combination (-c) * hv + 3 * hcpsi
          + (c * (R₁ + ((p : ℕ) : ℤ) * R')) * hR'
          + (3 * ((c * x + b * y) + ((p : ℕ) : ℤ) * A')) * hA'
          + (-(4 * c - 12 * y ^ 2)) * huZcast
      have hdvd2 : ((p : ℕ) : ℤ) ∣ (c - 3 * y ^ 2) := by
        rcases hppZ.dvd_mul.mp ⟨c * R' ^ 2 + 3 * A' ^ 2, hcancel⟩ with h | h
        · rcases hppZ.dvd_mul.mp h with h4 | hu₁'
          · exfalso
            have h4' : p ∣ 4 := by exact_mod_cast h4
            have h2' : p ∣ 2 := hpp.dvd_of_dvd_pow
              (n := 2) (by rwa [show (2 : ℕ) ^ 2 = 4 by norm_num])
            exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h2')
          · exact absurd (Int.natCast_dvd_natCast.mp hu₁') hpu₁
        · exact h
      have hsq3c : IsSquare ((3 * c : ℤ) : ZMod p) := by
        have h0 : ((c - 3 * y ^ 2 : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd2
        push_cast at h0 ⊢
        exact ⟨3 * ((y : ℤ) : ZMod p), by linear_combination 3 * h0⟩
      have hsqn3c : IsSquare ((-(3 * c) : ℤ) : ZMod p) := by
        have hpd : ((p : ℕ) : ℤ) ∣ c * t ^ 2 + 3 :=
          dvd_trans (Dvd.dvd.mul_left hpuZ 4) hut
        have h0 : ((c * t ^ 2 + 3 : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpd
        push_cast at h0 ⊢
        exact ⟨((c : ℤ) : ZMod p) * ((t : ℤ) : ZMod p),
          by linear_combination (-((c : ℤ) : ZMod p)) * h0⟩
      have h3c0 : ((3 * c : ℤ) : ZMod p) ≠ 0 := by
        intro h0
        have hd : ((p : ℕ) : ℤ) ∣ 3 * c := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
        rcases hppZ.dvd_mul.mp hd with h3 | hc'
        · have h3' : p ∣ 3 := by exact_mod_cast h3
          exact hp3 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h3')
        · exact hpc hc'
      have hsqneg : IsSquare (-1 : ZMod p) := by
        have hmul := hsqn3c.mul hsq3c.inv
        have he : ((-(3 * c) : ℤ) : ZMod p) * (((3 * c : ℤ) : ZMod p))⁻¹ = -1 := by
          push_cast at h3c0 ⊢
          rw [neg_mul, mul_inv_cancel₀ h3c0]
        rwa [he] at hmul
      rw [ZMod.exists_sq_eq_neg_one_iff] at hsqneg
      exact hsqneg hp43
    ·
      have hmp0 : ((4 * u : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        have hd : p ∣ 4 * u := (CharP.cast_eq_zero_iff (ZMod p) p _).mp h0
        rcases (Nat.Prime.dvd_mul hpp).mp hd with h4 | hu'
        · have h2' : p ∣ 2 := hpp.dvd_of_dvd_pow
            (n := 2) (by rwa [show (2 : ℕ) ^ 2 = 4 by norm_num])
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h2')
        · exact hpu hu'
      have hnsm : ¬ IsSquare (-((4 * u : ℕ)) : ZMod p) := by
        intro hsq
        have hveq : ((v : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpvZ
        have hsqm : IsSquare (((4 * u : ℕ)) : ZMod p) := by
          have hcast := congrArg (fun w : ℤ => (w : ZMod p)) hv
          push_cast at hcast
          refine ⟨((R₁ : ℤ) : ZMod p), ?_⟩
          push_cast
          linear_combination -hcast + 3 * hveq
        have hone : IsSquare (-1 : ZMod p) := by
          have hmul := hsq.mul hsqm.inv
          have he : (-((4 * u : ℕ)) : ZMod p) * (((4 * u : ℕ)) : ZMod p)⁻¹ = -1 := by
            field_simp
          rwa [he] at hmul
        rw [ZMod.exists_sq_eq_neg_one_iff] at hone
        exact hone hp43
      have hcN : ((c.natAbs : ℕ) : ℤ) = c := Int.natAbs_of_nonneg hc.le
      have hEqN : c.natAbs * v.toNat
          = (c * x + b * y).natAbs ^ 2 + (4 * u) * y.natAbs ^ 2 := by
        have hcast : ((c.natAbs * v.toNat : ℕ) : ℤ)
            = (((c * x + b * y).natAbs ^ 2 + (4 * u) * y.natAbs ^ 2 : ℕ) : ℤ) := by
          push_cast
          rw [abs_of_nonneg hc.le, sq_abs, sq_abs, hVv]
          linarith [hcpsi]
        exact_mod_cast hcast
      have hcabs0 : c.natAbs ≠ 0 := by
        intro h0
        rw [Int.natAbs_eq_zero] at h0
        exact hc.ne' h0
      have hprod0 : c.natAbs * v.toNat ≠ 0 := Nat.mul_ne_zero hcabs0 hV0
      have heven := even_padicValNat_of_not_isSquare hnsm
        (c.natAbs * v.toNat) (c * x + b * y).natAbs y.natAbs hEqN hprod0
      have hpcabs : ¬ p ∣ c.natAbs := by
        intro hdvd
        exact hpc (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hdvd))
      rw [Nat.multiplicity_mul hcabs0 hV0,
        multiplicity_eq_zero_of_not_dvd hpcabs, zero_add] at heven
      simpa only [Nat.padicValNat_def] using heven
  obtain ⟨X, Y, hXY⟩ := h2sq
  refine ⟨R₁, X, Y, ?_⟩
  have hvXY : v = (X : ℤ) ^ 2 + (Y : ℤ) ^ 2 := by
    rw [← hVv]
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hXY
  linarith [hv, hvXY]

theorem exists_prime_I (m : ℕ) (hm : 0 < m) (hm3 : ¬ 3 ∣ m) :
    ∃ q : ℕ, q.Prime ∧ 4 * m < q ∧
      ((4 * m : ℕ) : ℤ) ∣ 3 * (q : ℤ) + 1 ∧
      ((q : ℕ) : ZMod 3) = ((m : ℕ) : ZMod 3) := by
  haveI : NeZero (4 * m) := ⟨by positivity⟩
  haveI : NeZero (4 * m * 3) := ⟨by positivity⟩
  have hcop3 : Nat.Coprime 3 (4 * m) := by
    refine (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr ?_
    intro hd
    rcases (Nat.Prime.dvd_mul (by decide)).mp hd with h4 | hm'
    · revert h4; decide
    · exact hm3 hm'
  have hcop : Nat.Coprime (4 * m) 3 := hcop3.symm
  have h3u : IsUnit ((3 : ℕ) : ZMod (4 * m)) :=
    (ZMod.isUnit_iff_coprime 3 (4 * m)).mpr hcop3
  set w₁ : ZMod (4 * m) := -(((3 : ℕ) : ZMod (4 * m)))⁻¹ with hw₁
  have hw₁u : IsUnit w₁ := by
    rw [hw₁]
    exact (IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _ h3u)).neg
  have hmu : IsUnit ((m : ℕ) : ZMod 3) := by
    refine (ZMod.isUnit_iff_coprime m 3).mpr ?_
    exact ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hm3).symm
  set e2 := ZMod.chineseRemainder hcop with he2
  set α : ZMod (4 * m * 3) := e2.symm (w₁, ((m : ℕ) : ZMod 3)) with hα
  have hunitα : IsUnit α := by
    refine IsUnit.map e2.symm ?_
    rw [Prod.isUnit_iff]
    exact ⟨hw₁u, hmu⟩
  obtain ⟨q, hqgt, hqp, hqeq⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunitα (4 * m)
  have hsplit : ((q : ZMod (4 * m)), (q : ZMod 3)) = (w₁, ((m : ℕ) : ZMod 3)) := by
    have h1 : e2 ((q : ℕ) : ZMod (4 * m * 3)) = (w₁, ((m : ℕ) : ZMod 3)) := by
      rw [hqeq, hα, RingEquiv.apply_symm_apply]
    rw [map_natCast] at h1
    rw [← h1, Prod.ext_iff]
    exact ⟨(Prod.fst_natCast q).symm, (Prod.snd_natCast q).symm⟩
  have hq4m : ((4 * m : ℕ) : ℤ) ∣ 3 * (q : ℤ) + 1 := by
    have h1 : (q : ZMod (4 * m)) = w₁ := (Prod.mk.injEq _ _ _ _).mp hsplit |>.1
    have h2 : ((3 * (q : ℤ) + 1 : ℤ) : ZMod (4 * m)) = 0 := by
      push_cast
      rw [h1, hw₁]
      have hmul := ZMod.mul_inv_of_unit _ h3u
      push_cast at hmul
      ring_nf
      ring_nf at hmul
      linear_combination -hmul
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (4 * m)).mp h2
  exact ⟨q, hqp, hqgt, hq4m, (Prod.mk.injEq _ _ _ _).mp hsplit |>.2⟩

theorem exists_prime_II (u : ℕ) (hu : 0 < u) (hu3 : ¬ 3 ∣ u) :
    ∃ q : ℕ, q.Prime ∧ 4 * u < q ∧ ((4 * u : ℕ) : ℤ) ∣ (q : ℤ) + 3 := by
  haveI : NeZero (4 * u) := ⟨by positivity⟩
  have hcop3 : Nat.Coprime 3 (4 * u) := by
    refine (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr ?_
    intro hd
    rcases (Nat.Prime.dvd_mul (by decide)).mp hd with h4 | hu'
    · revert h4; decide
    · exact hu3 hu'
  have h3u : IsUnit ((3 : ℕ) : ZMod (4 * u)) :=
    (ZMod.isUnit_iff_coprime 3 (4 * u)).mpr hcop3
  set α : ZMod (4 * u) := -(((3 : ℕ) : ZMod (4 * u))) with hα
  have hunitα : IsUnit α := by
    rw [hα]
    exact h3u.neg
  obtain ⟨q, hqgt, hqp, hqeq⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunitα (4 * u)
  have hq4u : ((4 * u : ℕ) : ℤ) ∣ (q : ℤ) + 3 := by
    have h2 : (((q : ℤ) + 3 : ℤ) : ZMod (4 * u)) = 0 := by
      push_cast
      rw [hqeq, hα]
      push_cast
      ring
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (4 * u)).mp h2
  exact ⟨q, hqp, hqgt, hq4u⟩

open scoped NumberTheorySymbols

theorem jacobi_aux {w : ℕ} (hw2 : (Nat.mod w 2) = 1) (h3w : ¬ 3 ∣ w) :
    J((-1 : ℤ) | w) * J((3 : ℤ) | w) * J(((w : ℕ) : ℤ) | 3) = 1 := by
  simp only [natRemainder_eq] at *
  have hoddw : Odd w := Nat.odd_iff.mpr hw2
  have hg3w : Int.gcd (3 : ℤ) w = 1 := by
    have hc : Nat.Coprime 3 w := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h3w
    simpa [Int.gcd] using hc
  have hneg : J((-1 : ℤ) | w) = ZMod.χ₄ w := jacobiSym.at_neg_one hoddw
  rcases Nat.even_or_odd (w / 2) with h4 | h4
  ·
    have hw4 : (HMod.hMod w 4) = 1 := by
      rcases h4 with ⟨j, hj⟩
      omega
    have hrec : J(((w : ℕ) : ℤ) | 3) = J(((3 : ℕ) : ℤ) | w) :=
      jacobiSym.quadratic_reciprocity_one_mod_four hw4 (by decide)
    have hχ : ZMod.χ₄ w = 1 := by
      rw [ZMod.χ₄_nat_eq_if_mod_four]
      simp [hw2, hw4]
    rw [hneg, hχ, hrec, one_mul]
    have := jacobiSym.sq_one hg3w
    push_cast
    linear_combination this
  ·
    have hw4 : (HMod.hMod w 4) = 3 := by
      rcases h4 with ⟨j, hj⟩
      omega
    have hrec : J(((w : ℕ) : ℤ) | 3) = -J(((3 : ℕ) : ℤ) | w) :=
      jacobiSym.quadratic_reciprocity_three_mod_four hw4 (by norm_num)
    have hχ : ZMod.χ₄ w = -1 := by
      rw [ZMod.χ₄_nat_eq_if_mod_four]
      simp [hw2, hw4]
    rw [hneg, hχ, hrec]
    have := jacobiSym.sq_one hg3w
    push_cast
    linear_combination this

theorem jacobi_neg_one_trick {w q : ℕ} (hw2 : (Nat.mod w 2) = 1) (h3w : ¬ 3 ∣ w)
    (hdvd : ((w : ℕ) : ℤ) ∣ 3 * (q : ℤ) + 1) :
    J(((q : ℕ) : ℤ) | w) = J((3 : ℤ) | w) * J((-1 : ℤ) | w) := by
  simp only [natRemainder_eq] at *
  have hg3w : Int.gcd (3 : ℤ) w = 1 := by
    have hc : Nat.Coprime 3 w := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h3w
    simpa [Int.gcd] using hc
  have hmodeq : (3 * (q : ℤ)) ≡ (-1 : ℤ) [ZMOD (w : ℕ)] :=
    Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by
      rw [show (3 * (q : ℤ)) - (-1) = 3 * (q : ℤ) + 1 by ring]
      exact hdvd))
  have h1 : J((3 * (q : ℤ)) | w) = J((-1 : ℤ) | w) := jacobiSym.mod_left' hmodeq
  have h2 : J((3 : ℤ) | w) * J(((q : ℕ) : ℤ) | w) = J((-1 : ℤ) | w) := by
    rw [← jacobiSym.mul_left]
    exact h1
  have hsq := jacobiSym.sq_one hg3w
  calc J(((q : ℕ) : ℤ) | w)
      = J((3 : ℤ) | w) ^ 2 * J(((q : ℕ) : ℤ) | w) := by rw [hsq, one_mul]
    _ = J((3 : ℤ) | w) * (J((3 : ℤ) | w) * J(((q : ℕ) : ℤ) | w)) := by ring
    _ = J((3 : ℤ) | w) * J((-1 : ℤ) | w) := by rw [h2]

theorem jacobi_chain_I {m q : ℕ} (hm : 0 < m) (hm3 : ¬ 3 ∣ m) (hsf : Squarefree m)
    (hq2 : (Nat.mod q 2) = 1)
    (hdvd : ((4 * m : ℕ) : ℤ) ∣ 3 * (q : ℤ) + 1)
    (hq3 : ((q : ℕ) : ZMod 3) = ((m : ℕ) : ZMod 3)) :
    J((-(12 * ((m : ℕ) : ℤ))) | q) = 1 := by
  simp only [natRemainder_eq] at *
  have hoddq : Odd q := Nat.odd_iff.mpr hq2
  have h4dvd : (4 : ℤ) ∣ 3 * (q : ℤ) + 1 :=
    dvd_trans ⟨(m : ℤ), by push_cast; ring⟩ hdvd
  have hq4 : (HMod.hMod q 4) = 1 := by omega
  have hg2q : Int.gcd (2 : ℤ) q = 1 := by
    have hc : Nat.Coprime 2 q := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (by omega)
    simpa [Int.gcd] using hc
  have e1 : J((-1 : ℤ) | q) = 1 := by
    rw [jacobiSym.at_neg_one hoddq, ZMod.χ₄_nat_eq_if_mod_four]
    simp [hq2, hq4]
  have e4 : J((4 : ℤ) | q) = 1 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num]
    exact jacobiSym.sq_one' hg2q
  have hsplit : J((-(12 * ((m : ℕ) : ℤ))) | q)
      = J((-1 : ℤ) | q) * (J((4 : ℤ) | q) * (J((3 : ℤ) | q) * J(((m : ℕ) : ℤ) | q))) := by
    rw [show (-(12 * ((m : ℕ) : ℤ))) = (-1) * (4 * (3 * ((m : ℕ) : ℤ))) by ring,
      jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left]
  have hqmod3 : (HMod.hMod ((q : ℕ) : ℤ) 3) = (HMod.hMod ((m : ℕ) : ℤ) 3) := by
    have h0 : (((q : ℤ) - (m : ℤ) : ℤ) : ZMod 3) = 0 := by
      push_cast
      rw [hq3]
      ring
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h0
    omega
  have e3 : J((3 : ℤ) | q) = J(((m : ℕ) : ℤ) | 3) := by
    have h3q : J(((q : ℕ) : ℤ) | 3) = J(((3 : ℕ) : ℤ) | q) :=
      jacobiSym.quadratic_reciprocity_one_mod_four hq4 (by decide)
    have hqm : J(((q : ℕ) : ℤ) | 3) = J(((m : ℕ) : ℤ) | 3) :=
      jacobiSym.mod_left' hqmod3
    rw [← hqm, h3q]
    norm_num
  rcases Nat.even_or_odd m with hme | hmo
  ·
    obtain ⟨m₀, hm₀⟩ := hme
    have hm₀' : m = 2 * m₀ := by omega
    have h4m : ¬ 4 ∣ m := by
      rintro ⟨k, hk⟩
      have := Nat.isUnit_iff.mp (hsf 2 ⟨k, by omega⟩)
      omega
    have hm₀2 : (HMod.hMod m₀ 2) = 1 := by omega
    have hoddm₀ : Odd m₀ := Nat.odd_iff.mpr hm₀2
    have h3m₀ : ¬ 3 ∣ m₀ := fun h => hm3 (hm₀' ▸ h.mul_left 2)
    have h8dvd : (8 : ℤ) ∣ 3 * (q : ℤ) + 1 := by
      refine dvd_trans ?_ hdvd
      exact ⟨(m₀ : ℤ), by push_cast; rw [hm₀']; push_cast; ring⟩
    have hq8 : (HMod.hMod q 8) = 5 := by omega
    have e2 : J((2 : ℤ) | q) = -1 := by
      rw [jacobiSym.at_two hoddq, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hq2, hq8]
    have e23 : J((2 : ℤ) | 3) = -1 := by
      rw [jacobiSym.at_two (by decide), ZMod.χ₈_nat_eq_if_mod_eight]
      norm_num
    have hm₀dvd : ((m₀ : ℕ) : ℤ) ∣ 3 * (q : ℤ) + 1 := by
      refine dvd_trans ?_ hdvd
      exact ⟨4 * 2, by push_cast; rw [hm₀']; push_cast; ring⟩
    have hqm₀ : J(((q : ℕ) : ℤ) | m₀) = J((3 : ℤ) | m₀) * J((-1 : ℤ) | m₀) :=
      jacobi_neg_one_trick hm₀2 h3m₀ hm₀dvd
    have hrecq : J(((m₀ : ℕ) : ℤ) | q) = J(((q : ℕ) : ℤ) | m₀) :=
      (jacobiSym.quadratic_reciprocity_one_mod_four hq4 hoddm₀).symm
    have hmsplit : J(((m : ℕ) : ℤ) | q) = J((2 : ℤ) | q) * J(((m₀ : ℕ) : ℤ) | q) := by
      rw [← jacobiSym.mul_left]
      have : ((m : ℕ) : ℤ) = 2 * ((m₀ : ℕ) : ℤ) := by
        rw [hm₀']; push_cast; ring
      rw [this]
    have hm3split : J(((m : ℕ) : ℤ) | 3) = J((2 : ℤ) | 3) * J(((m₀ : ℕ) : ℤ) | 3) := by
      rw [← jacobiSym.mul_left]
      have : ((m : ℕ) : ℤ) = 2 * ((m₀ : ℕ) : ℤ) := by
        rw [hm₀']; push_cast; ring
      rw [this]
    have haux := jacobi_aux hm₀2 h3m₀
    rw [hsplit, e1, e4, e3, hm3split, e23, hmsplit, e2, hrecq, hqm₀]
    linear_combination haux
  ·
    have hm2 : (HMod.hMod m 2) = 1 := Nat.odd_iff.mp hmo
    have hmdvd : ((m : ℕ) : ℤ) ∣ 3 * (q : ℤ) + 1 := by
      refine dvd_trans ?_ hdvd
      exact ⟨4, by push_cast; ring⟩
    have hqm : J(((q : ℕ) : ℤ) | m) = J((3 : ℤ) | m) * J((-1 : ℤ) | m) :=
      jacobi_neg_one_trick hm2 hm3 hmdvd
    have hrecq : J(((m : ℕ) : ℤ) | q) = J(((q : ℕ) : ℤ) | m) :=
      (jacobiSym.quadratic_reciprocity_one_mod_four hq4 hmo).symm
    have haux := jacobi_aux hm2 hm3
    rw [hsplit, e1, e4, e3, hrecq, hqm]
    linear_combination haux

theorem jacobi_chain_II {u q : ℕ} (hu : 0 < u) (hu3 : (Nat.mod u 3) = 1) (hsf : Squarefree u)
    (hq2 : (Nat.mod q 2) = 1)
    (hdvd : ((4 * u : ℕ) : ℤ) ∣ (q : ℤ) + 3) :
    J((-(4 * ((u : ℕ) : ℤ))) | q) = 1 := by
  simp only [natRemainder_eq] at *
  have hoddq : Odd q := Nat.odd_iff.mpr hq2
  have h3u : ¬ 3 ∣ u := by omega
  have h4dvd : (4 : ℤ) ∣ (q : ℤ) + 3 :=
    dvd_trans ⟨(u : ℤ), by push_cast; ring⟩ hdvd
  have hq4 : (HMod.hMod q 4) = 1 := by omega
  have hg2q : Int.gcd (2 : ℤ) q = 1 := by
    have hc : Nat.Coprime 2 q := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (by omega)
    simpa [Int.gcd] using hc
  have e1 : J((-1 : ℤ) | q) = 1 := by
    rw [jacobiSym.at_neg_one hoddq, ZMod.χ₄_nat_eq_if_mod_four]
    simp [hq2, hq4]
  have e4 : J((4 : ℤ) | q) = 1 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num]
    exact jacobiSym.sq_one' hg2q
  have hsplit : J((-(4 * ((u : ℕ) : ℤ))) | q)
      = J((-1 : ℤ) | q) * (J((4 : ℤ) | q) * J(((u : ℕ) : ℤ) | q)) := by
    rw [show (-(4 * ((u : ℕ) : ℤ))) = (-1) * (4 * ((u : ℕ) : ℤ)) by ring,
      jacobiSym.mul_left, jacobiSym.mul_left]

  have neg3trick : ∀ w : ℕ, (HMod.hMod w 2) = 1 → ((w : ℕ) : ℤ) ∣ (q : ℤ) + 3 →
      J(((q : ℕ) : ℤ) | w) = J((-1 : ℤ) | w) * J((3 : ℤ) | w) := by
    intro w hw2 hwdvd
    have hmodeq : ((q : ℕ) : ℤ) ≡ (-3 : ℤ) [ZMOD (w : ℕ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by
        rw [show ((q : ℕ) : ℤ) - (-3) = (q : ℤ) + 3 by ring]
        exact hwdvd))
    have h1 : J(((q : ℕ) : ℤ) | w) = J((-3 : ℤ) | w) := jacobiSym.mod_left' hmodeq
    rw [h1, show (-3 : ℤ) = (-1) * 3 by ring, jacobiSym.mul_left]
  rcases Nat.even_or_odd u with hue | huo
  ·
    obtain ⟨u₀, hu₀⟩ := hue
    have hu₀' : u = 2 * u₀ := by omega
    have h4u : ¬ 4 ∣ u := by
      rintro ⟨k, hk⟩
      have := Nat.isUnit_iff.mp (hsf 2 ⟨k, by omega⟩)
      omega
    have hu₀2 : (HMod.hMod u₀ 2) = 1 := by omega
    have hoddu₀ : Odd u₀ := Nat.odd_iff.mpr hu₀2
    have h3u₀ : ¬ 3 ∣ u₀ := fun h => h3u (hu₀' ▸ h.mul_left 2)
    have hu₀3 : (HMod.hMod u₀ 3) = 2 := by omega
    have h8dvd : (8 : ℤ) ∣ (q : ℤ) + 3 := by
      refine dvd_trans ?_ hdvd
      exact ⟨(u₀ : ℤ), by push_cast; rw [hu₀']; push_cast; ring⟩
    have hq8 : (HMod.hMod q 8) = 5 := by omega
    have e2 : J((2 : ℤ) | q) = -1 := by
      rw [jacobiSym.at_two hoddq, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hq2, hq8]
    have e23 : J((2 : ℤ) | 3) = -1 := by
      rw [jacobiSym.at_two (by decide), ZMod.χ₈_nat_eq_if_mod_eight]
      norm_num
    have hu₀dvd : ((u₀ : ℕ) : ℤ) ∣ (q : ℤ) + 3 := by
      refine dvd_trans ?_ hdvd
      exact ⟨4 * 2, by push_cast; rw [hu₀']; push_cast; ring⟩
    have husplit : J(((u : ℕ) : ℤ) | q) = J((2 : ℤ) | q) * J(((u₀ : ℕ) : ℤ) | q) := by
      rw [← jacobiSym.mul_left]
      have : ((u : ℕ) : ℤ) = 2 * ((u₀ : ℕ) : ℤ) := by
        rw [hu₀']; push_cast; ring
      rw [this]
    have hrecq : J(((u₀ : ℕ) : ℤ) | q) = J(((q : ℕ) : ℤ) | u₀) :=
      (jacobiSym.quadratic_reciprocity_one_mod_four hq4 hoddu₀).symm
    have hqu₀ := neg3trick u₀ hu₀2 hu₀dvd
    have haux := jacobi_aux hu₀2 h3u₀

    have hu₀m3 : (HMod.hMod ((u₀ : ℕ) : ℤ) 3) = (HMod.hMod (2 : ℤ) 3) := by omega
    have hu₀3J : J(((u₀ : ℕ) : ℤ) | 3) = -1 := by
      rw [jacobiSym.mod_left' hu₀m3]
      exact e23
    rw [hsplit, e1, e4, husplit, e2, hrecq, hqu₀]
    have haux' := haux
    rw [hu₀3J] at haux'
    linear_combination haux'
  ·
    have hu2 : (HMod.hMod u 2) = 1 := Nat.odd_iff.mp huo
    have hudvd : ((u : ℕ) : ℤ) ∣ (q : ℤ) + 3 := by
      refine dvd_trans ?_ hdvd
      exact ⟨4, by push_cast; ring⟩
    have hrecq : J(((u : ℕ) : ℤ) | q) = J(((q : ℕ) : ℤ) | u) :=
      (jacobiSym.quadratic_reciprocity_one_mod_four hq4 huo).symm
    have hqu := neg3trick u hu2 hudvd
    have haux := jacobi_aux hu2 h3u

    have hum3 : (HMod.hMod ((u : ℕ) : ℤ) 3) = (HMod.hMod (1 : ℤ) 3) := by omega
    have hu3J : J(((u : ℕ) : ℤ) | 3) = 1 := by
      rw [jacobiSym.mod_left' hum3]
      exact jacobiSym.one_left 3
    rw [hsplit, e1, e4, hrecq, hqu]
    have haux' := haux
    rw [hu3J, mul_one] at haux'
    linear_combination haux'

lemma gamma_five_half' :
    Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
  rw [Real.Gamma_add_one (by norm_num), show ((3 : ℝ) / 2) = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

lemma sqrt_ten_gt_three : (3 : ℝ) < Real.sqrt 10 := by
  rw [show (3 : ℝ) = Real.sqrt 9 by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma volume_const_113 {x : ℝ} (hx : 0 < x) :
    8 * (12 * (x * Real.sqrt x))
      < Real.sqrt (10 * x) ^ 3
        * (Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1)) := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hs10 : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have hsπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h10x : Real.sqrt (10 * x) = Real.sqrt 10 * Real.sqrt x :=
    Real.sqrt_mul (by norm_num) x
  have hxx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  have h1010 : Real.sqrt 10 * Real.sqrt 10 = 10 := Real.mul_self_sqrt (by norm_num)
  have hππ : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hπ3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h103 := sqrt_ten_gt_three
  have hgam : Real.sqrt Real.pi ^ 3 / (3 / 4 * Real.sqrt Real.pi)
      = 4 / 3 * Real.pi := by
    rw [div_eq_iff (by positivity)]
    linear_combination Real.sqrt Real.pi * hππ
  have hcube : (Real.sqrt 10 * Real.sqrt x) ^ 3
      = 10 * Real.sqrt 10 * (x * Real.sqrt x) := by
    linear_combination (Real.sqrt 10 * Real.sqrt x ^ 3) * h1010
      + (10 * Real.sqrt 10 * Real.sqrt x) * hxx
  rw [gamma_five_half', h10x, hgam, hcube,
    show 10 * Real.sqrt 10 * (x * Real.sqrt x) * (4 / 3 * Real.pi)
      = 10 * Real.sqrt 10 * (4 / 3 * Real.pi) * (x * Real.sqrt x) by ring,
    show (8 : ℝ) * (12 * (x * Real.sqrt x)) = 96 * (x * Real.sqrt x) by ring]
  refine mul_lt_mul_of_pos_right ?_ (mul_pos hx hsx)
  nlinarith [hπ3, h103, hs10, Real.pi_pos]

private noncomputable def matM1 (m c B t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.sqrt 3 * (t * c), Real.sqrt 3 * (t * B), Real.sqrt 3 * (2 * m);
     Real.sqrt c, B / Real.sqrt c, 0;
     0, Real.sqrt (12 * m / c), 0]

lemma matM1_entries (m c B t : ℝ) (w : Fin 3 → ℝ) :
    (matM1 m c B t).mulVec w 0
        = Real.sqrt 3 * (t * c) * w 0 + Real.sqrt 3 * (t * B) * w 1
          + Real.sqrt 3 * (2 * m) * w 2
    ∧ (matM1 m c B t).mulVec w 1
        = Real.sqrt c * w 0 + B / Real.sqrt c * w 1
    ∧ (matM1 m c B t).mulVec w 2 = Real.sqrt (12 * m / c) * w 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [matM1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma matM1_det {m c B t : ℝ} (hc : 0 < c) :
    (matM1 m c B t).det = 12 * (m * Real.sqrt m) := by
  have h1 : Real.sqrt c * Real.sqrt (12 * m / c) = Real.sqrt (12 * m) := by
    rw [← Real.sqrt_mul hc.le, mul_div_cancel₀ _ hc.ne']
  have h2 : Real.sqrt 3 * Real.sqrt (12 * m) = 6 * Real.sqrt m := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3),
      show (3 : ℝ) * (12 * m) = 36 * m by ring,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 36),
      show Real.sqrt 36 = 6 by
        rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 6)]]
  rw [matM1, Matrix.det_fin_three]
  simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_fin_const,
    Matrix.cons_val_fin_one, Matrix.of_apply]
  linear_combination (Real.sqrt 3 * 2 * m) * h1 + (2 * m) * h2

lemma matM1_normsq {m c B h' t : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hch : c * h' = B ^ 2 + 12 * m) (w : Fin 3 → ℝ) :
    ((matM1 m c B t).mulVec w 0) ^ 2 + ((matM1 m c B t).mulVec w 1) ^ 2
      + ((matM1 m c B t).mulVec w 2) ^ 2
      = 3 * (t * (c * w 0 + B * w 1) + 2 * m * w 2) ^ 2
        + (c * w 0 ^ 2 + 2 * B * w 0 * w 1 + h' * w 1 ^ 2) := by
  obtain ⟨e0, e1, e2⟩ := matM1_entries m c B t w
  rw [e0, e1, e2]
  set sc : ℝ := Real.sqrt c with hscdef
  set s3 : ℝ := Real.sqrt 3 with hs3def
  set u : ℝ := Real.sqrt (12 * m / c) with hudef
  have hscpos : 0 < sc := Real.sqrt_pos.mpr hc
  have hscne : sc ≠ 0 := hscpos.ne'
  have hsc : sc * sc = c := Real.mul_self_sqrt hc.le
  have hs3 : s3 * s3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hu : u * u * c = 12 * m := by
    rw [hudef, Real.mul_self_sqrt (by positivity)]
    exact div_mul_cancel₀ _ hc.ne'
  have hbs : B / sc = B * sc / c := by
    rw [div_eq_div_iff hscne hc.ne']
    linear_combination (-B) * hsc
  rw [hbs]
  field_simp
  ring_nf
  linear_combination (w 1 ^ 2 * c) * hu + ((c * w 0 + B * w 1) ^ 2) * hsc
    + (-(c * w 1 ^ 2)) * hch
    + ((t * (c * w 0 + B * w 1) + 2 * m * w 2) ^ 2 * c ^ 2) * hs3

private noncomputable def matM2 (u c b t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![t * c, t * b, 2 * u;
     Real.sqrt (3 * c), Real.sqrt 3 * b / Real.sqrt c, 0;
     0, Real.sqrt (12 * u / c), 0]

lemma matM2_entries (u c b t : ℝ) (w : Fin 3 → ℝ) :
    (matM2 u c b t).mulVec w 0 = t * c * w 0 + t * b * w 1 + 2 * u * w 2
    ∧ (matM2 u c b t).mulVec w 1
        = Real.sqrt (3 * c) * w 0 + Real.sqrt 3 * b / Real.sqrt c * w 1
    ∧ (matM2 u c b t).mulVec w 2 = Real.sqrt (12 * u / c) * w 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [matM2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma matM2_det {u c b t : ℝ} (hc : 0 < c) :
    (matM2 u c b t).det = 12 * (u * Real.sqrt u) := by
  have h1 : Real.sqrt (3 * c) * Real.sqrt (12 * u / c) = 6 * Real.sqrt u := by
    rw [← Real.sqrt_mul (by positivity : (0:ℝ) ≤ 3 * c),
      show (3 * c) * (12 * u / c) = 36 * u * (c / c) by ring,
      div_self hc.ne', mul_one,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 36),
      show Real.sqrt 36 = 6 by
        rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 6)]]
  rw [matM2, Matrix.det_fin_three]
  simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_fin_const,
    Matrix.cons_val_fin_one, Matrix.of_apply]
  linear_combination (2 * u) * h1

lemma matM2_normsq {u c b h' t : ℝ} (hu : 0 < u) (hc : 0 < c)
    (hch : c * h' = b ^ 2 + 4 * u) (w : Fin 3 → ℝ) :
    ((matM2 u c b t).mulVec w 0) ^ 2 + ((matM2 u c b t).mulVec w 1) ^ 2
      + ((matM2 u c b t).mulVec w 2) ^ 2
      = (t * (c * w 0 + b * w 1) + 2 * u * w 2) ^ 2
        + 3 * (c * w 0 ^ 2 + 2 * b * w 0 * w 1 + h' * w 1 ^ 2) := by
  obtain ⟨e0, e1, e2⟩ := matM2_entries u c b t w
  rw [e0, e1, e2]
  set sc : ℝ := Real.sqrt c with hscdef
  set s3 : ℝ := Real.sqrt 3 with hs3def
  set s3c : ℝ := Real.sqrt (3 * c) with hs3cdef
  set v : ℝ := Real.sqrt (12 * u / c) with hvdef
  have hscpos : 0 < sc := Real.sqrt_pos.mpr hc
  have hscne : sc ≠ 0 := hscpos.ne'
  have hsc : sc * sc = c := Real.mul_self_sqrt hc.le
  have hs3 : s3 * s3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs3c : s3c = s3 * sc := by
    rw [hs3cdef, hs3def, hscdef, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
  have hv : v * v * c = 12 * u := by
    rw [hvdef, Real.mul_self_sqrt (by positivity)]
    exact div_mul_cancel₀ _ hc.ne'
  have hbs : s3 * b / sc = s3 * b * sc / c := by
    rw [div_eq_div_iff hscne hc.ne']
    linear_combination (-(s3 * b)) * hsc
  rw [hs3c, hbs]
  field_simp
  ring_nf
  linear_combination (w 1 ^ 2 * c) * hv
    + ((c * w 0 + b * w 1) ^ 2 * c) * hs3
    + ((c * w 0 + b * w 1) ^ 2 * s3 * s3) * hsc
    + (-(3 * c * w 1 ^ 2)) * hch

open MeasureTheory in

theorem exists_point_I_real {m c B h' t : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hch : c * h' = B ^ 2 + 12 * m) :
    ∃ n : Fin 3 → ℤ, ¬(n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 0) ∧
      3 * (t * (c * (n 0 : ℝ) + B * (n 1 : ℝ)) + 2 * m * (n 2 : ℝ)) ^ 2
        + (c * (n 0 : ℝ) ^ 2 + 2 * B * (n 0 : ℝ) * (n 1 : ℝ)
            + h' * (n 1 : ℝ) ^ 2) < 10 * m := by
  have hdet : LinearMap.det (Matrix.toLin' (matM1 m c B t)) = 12 * (m * Real.sqrt m) := by
    rw [LinearMap.det_toLin']
    exact matM1_det hc
  have hdetpos : (0 : ℝ) < 12 * (m * Real.sqrt m) := by
    have := Real.sqrt_pos.mpr hm
    positivity
  obtain ⟨v, hv0, hvlt⟩ := exists_int_point_of_det (M := matM1 m c B t)
    (lam := 10 * m) (by linarith)
    (by rw [hdet]; exact hdetpos.ne')
    (by rw [hdet, abs_of_pos hdetpos]; exact volume_const_113 hm)
  refine ⟨v, hv0, ?_⟩
  have := hvlt
  rwa [matM1_normsq hm hc hch] at this

open MeasureTheory in

theorem exists_point_II_real {u c b h' t : ℝ} (hu : 0 < u) (hc : 0 < c)
    (hch : c * h' = b ^ 2 + 4 * u) :
    ∃ n : Fin 3 → ℤ, ¬(n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 0) ∧
      (t * (c * (n 0 : ℝ) + b * (n 1 : ℝ)) + 2 * u * (n 2 : ℝ)) ^ 2
        + 3 * (c * (n 0 : ℝ) ^ 2 + 2 * b * (n 0 : ℝ) * (n 1 : ℝ)
            + h' * (n 1 : ℝ) ^ 2) < 10 * u := by
  have hdet : LinearMap.det (Matrix.toLin' (matM2 u c b t)) = 12 * (u * Real.sqrt u) := by
    rw [LinearMap.det_toLin']
    exact matM2_det hc
  have hdetpos : (0 : ℝ) < 12 * (u * Real.sqrt u) := by
    have := Real.sqrt_pos.mpr hu
    positivity
  obtain ⟨v, hv0, hvlt⟩ := exists_int_point_of_det (M := matM2 u c b t)
    (lam := 10 * u) (by linarith)
    (by rw [hdet]; exact hdetpos.ne')
    (by rw [hdet, abs_of_pos hdetpos]; exact volume_const_113 hu)
  refine ⟨v, hv0, ?_⟩
  have := hvlt
  rwa [matM2_normsq hu hc hch] at this

theorem exists_point_I {m : ℕ} (hm : 0 < m) {c B h' t : ℤ} (hc : 0 < c)
    (hch : c * h' = B ^ 2 + 12 * (m : ℤ)) :
    ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧
      formQ1 (m : ℤ) c B h' t x y z < 10 * (m : ℤ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hchR : (c : ℝ) * (h' : ℝ) = (B : ℝ) ^ 2 + 12 * (m : ℝ) := by exact_mod_cast hch
  obtain ⟨n, hn0, hnlt⟩ := exists_point_I_real (t := (t : ℝ)) hmR hcR hchR
  refine ⟨n 0, n 1, n 2, hn0, ?_⟩
  have hcast : ((formQ1 (m : ℤ) c B h' t (n 0) (n 1) (n 2) : ℤ) : ℝ)
      < ((10 * (m : ℤ) : ℤ) : ℝ) := by
    unfold formQ1 formR1 formPsi
    push_cast
    ring_nf
    ring_nf at hnlt
    linarith
  exact_mod_cast hcast

theorem exists_point_II {u : ℕ} (hu : 0 < u) {c b h' t : ℤ} (hc : 0 < c)
    (hch : c * h' = b ^ 2 + 4 * (u : ℤ)) :
    ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧
      formQ2 (u : ℤ) c b h' t x y z < 10 * (u : ℤ) := by
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hchR : (c : ℝ) * (h' : ℝ) = (b : ℝ) ^ 2 + 4 * (u : ℝ) := by exact_mod_cast hch
  obtain ⟨n, hn0, hnlt⟩ := exists_point_II_real (t := (t : ℝ)) huR hcR hchR
  refine ⟨n 0, n 1, n 2, hn0, ?_⟩
  have hcast : ((formQ2 (u : ℤ) c b h' t (n 0) (n 1) (n 2) : ℤ) : ℝ)
      < ((10 * (u : ℤ) : ℤ) : ℝ) := by
    unfold formQ2 formR2 formPsi
    push_cast
    ring_nf
    ring_nf at hnlt
    linarith
  exact_mod_cast hcast

theorem exists_data_I (m : ℕ) (hm : 0 < m) (hm3 : ¬ 3 ∣ m) (hsf : Squarefree m) :
    ∃ (q : ℕ) (B h' : ℤ), q.Prime ∧ (Nat.mod q 4) = 1 ∧
      ((q : ℤ)) * h' = B ^ 2 + 12 * (m : ℤ) ∧
      (4 * (m : ℤ) ∣ 3 * (q : ℤ) * 1 ^ 2 + 1) ∧
      IsCoprime ((q : ℤ) : ℤ) (4 * (m : ℤ)) ∧
      (((q : ℤ) : ℤ) : ZMod 3) = (((m : ℕ) : ℤ) : ZMod 3) := by
  simp only [natRemainder_eq] at *
  obtain ⟨q, hqp, hqgt, hdvd, hq3⟩ := exists_prime_I m hm hm3
  haveI : Fact q.Prime := ⟨hqp⟩
  have hq2 : (HMod.hMod q 2) = 1 := Nat.odd_iff.mp (hqp.odd_of_ne_two (by omega))
  have h4dvd : (4 : ℤ) ∣ 3 * (q : ℤ) + 1 :=
    dvd_trans ⟨(m : ℤ), by push_cast; ring⟩ hdvd
  have hq4 : (HMod.hMod q 4) = 1 := by omega
  have hJ := jacobi_chain_I hm hm3 hsf hq2 hdvd hq3
  have hsq : IsSquare ((-(12 * ((m : ℕ) : ℤ)) : ℤ) : ZMod q) :=
    ZMod.isSquare_of_jacobiSym_eq_one hJ
  obtain ⟨r, hr⟩ := hsq
  have hb₀ : (q : ℤ) ∣ ((r.val : ℤ)) ^ 2 + 12 * (m : ℤ) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_
    push_cast at hr ⊢
    rw [ZMod.natCast_rightInverse r]
    linear_combination -hr
  obtain ⟨h', hh'⟩ := hb₀
  have hcop : Nat.Coprime q (4 * m) := by
    have hd1 : (Nat.gcd q (4 * m) : ℤ) ∣ 3 * (q : ℤ) + 1 :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q (4 * m))) hdvd
    have hd2 : (Nat.gcd q (4 * m) : ℤ) ∣ 3 * (q : ℤ) :=
      Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q (4 * m))) 3
    have hd3 : (Nat.gcd q (4 * m) : ℤ) ∣ 1 := by
      have hsub := dvd_sub hd1 hd2
      simpa using hsub
    have hd4 : (Nat.gcd q (4 * m) : ℤ) = 1 :=
      Int.eq_one_of_dvd_one (by positivity) hd3
    exact_mod_cast hd4
  have hcm : IsCoprime ((q : ℤ) : ℤ) (4 * (m : ℤ)) := by
    rw [Int.isCoprime_iff_gcd_eq_one,
      show (4 * (m : ℤ)) = ((4 * m : ℕ) : ℤ) by push_cast; ring,
      Int.gcd_natCast_natCast]
    exact hcop
  refine ⟨q, (r.val : ℤ), h', hqp, hq4, by linarith [hh'], ?_, hcm, ?_⟩
  · rw [one_pow, mul_one]
    exact hdvd
  · push_cast
    exact hq3

theorem exists_data_II (u : ℕ) (hu : 0 < u) (hu3 : (Nat.mod u 3) = 1) (hsf : Squarefree u) :
    ∃ (q : ℕ) (b h' : ℤ), q.Prime ∧ (Nat.mod q 4) = 1 ∧
      ((q : ℤ)) * h' = b ^ 2 + 4 * (u : ℤ) ∧
      (4 * (u : ℤ) ∣ (q : ℤ) * 1 ^ 2 + 3) ∧
      IsCoprime ((q : ℤ) : ℤ) (4 * (u : ℤ)) := by
  simp only [natRemainder_eq] at *
  have h3u : ¬ 3 ∣ u := by omega
  obtain ⟨q, hqp, hqgt, hdvd⟩ := exists_prime_II u hu h3u
  haveI : Fact q.Prime := ⟨hqp⟩
  have hq2 : (HMod.hMod q 2) = 1 := Nat.odd_iff.mp (hqp.odd_of_ne_two (by omega))
  have hJ := jacobi_chain_II hu hu3 hsf hq2 hdvd
  have hsq : IsSquare ((-(4 * ((u : ℕ) : ℤ)) : ℤ) : ZMod q) :=
    ZMod.isSquare_of_jacobiSym_eq_one hJ
  obtain ⟨r, hr⟩ := hsq
  have hb₀ : (q : ℤ) ∣ ((r.val : ℤ)) ^ 2 + 4 * (u : ℤ) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_
    push_cast at hr ⊢
    rw [ZMod.natCast_rightInverse r]
    linear_combination -hr
  obtain ⟨h', hh'⟩ := hb₀
  have hcop : Nat.Coprime q (4 * u) := by
    have hd1 : (Nat.gcd q (4 * u) : ℤ) ∣ (q : ℤ) + 3 :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q (4 * u))) hdvd
    have hd2 : (Nat.gcd q (4 * u) : ℤ) ∣ (q : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q (4 * u))
    have hd3 : (Nat.gcd q (4 * u) : ℤ) ∣ 3 := by
      have hsub := dvd_sub hd1 hd2
      simpa using hsub
    have hd3' : Nat.gcd q (4 * u) ∣ 3 := by exact_mod_cast hd3
    have hcop3 : Nat.Coprime 3 (4 * u) := by
      refine (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr ?_
      intro hd
      rcases (Nat.Prime.dvd_mul (by decide)).mp hd with h4 | hu'
      · revert h4; decide
      · exact h3u hu'
    have hd1' : Nat.gcd q (4 * u) ∣ Nat.gcd 3 (4 * u) :=
      Nat.dvd_gcd hd3' (Nat.gcd_dvd_right q (4 * u))
    have hgcd1 : Nat.gcd 3 (4 * u) = 1 := hcop3
    rw [hgcd1] at hd1'
    exact Nat.dvd_one.mp hd1'
  have hcm : IsCoprime ((q : ℤ) : ℤ) (4 * (u : ℤ)) := by
    rw [Int.isCoprime_iff_gcd_eq_one,
      show (4 * (u : ℤ)) = ((4 * u : ℕ) : ℤ) by push_cast; ring,
      Int.gcd_natCast_natCast]
    exact hcop
  have hq4 : (HMod.hMod q 4) = 1 := by
    have h4dvd : (4 : ℤ) ∣ (q : ℤ) + 3 :=
      dvd_trans ⟨(u : ℤ), by push_cast; ring⟩ hdvd
    omega
  refine ⟨q, (r.val : ℤ), h', hqp, hq4, by linarith [hh'], ?_, hcm⟩
  rw [one_pow, mul_one]
  exact hdvd

theorem represents_113_core (m : ℕ) (hm : 0 < m) (hsf : Squarefree m)
    (h9 : (Nat.mod m 9) ≠ 6) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 3 * z ^ 2 = (m : ℤ) := by
  simp only [natRemainder_eq] at *
  by_cases hm3 : 3 ∣ m
  ·
    obtain ⟨u, rfl⟩ := hm3
    have hu : 0 < u := by omega
    have hsfu : Squarefree u := hsf.squarefree_of_dvd ⟨3, by ring⟩
    have h3u : ¬ 3 ∣ u := by
      rintro ⟨w, rfl⟩
      have := Nat.isUnit_iff.mp (hsf 3 ⟨w, by ring⟩)
      omega
    have hu3 : (HMod.hMod u 3) = 1 := by omega
    obtain ⟨q, b, h', hqp, hq4, hch, hut, hcu⟩ := exists_data_II u hu hu3 hsfu
    haveI : Fact q.Prime := ⟨hqp⟩
    have hc : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hqp.pos
    obtain ⟨x, y, z, hne, hlt⟩ := exists_point_II hu (t := 1) hc hch
    obtain ⟨R, X, Y, hRXY⟩ := core_II hu hsfu hu3 hqp hq4 rfl hch hut hcu hne hlt
    obtain ⟨a, b₂, c₂, habc⟩ := descent_II hRXY
    exact ⟨3 * b₂, 3 * c₂, a, by push_cast; linear_combination (3 : ℤ) * habc⟩
  ·
    obtain ⟨q, B, h', hqp, hq4, hch, hmt, hcm, hc3⟩ := exists_data_I m hm hm3 hsf
    haveI : Fact q.Prime := ⟨hqp⟩
    have hc : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hqp.pos
    obtain ⟨x, y, z, hne, hlt⟩ := exists_point_I hm (t := 1) hc hch
    obtain ⟨R, X, Y, hRXY⟩ := core_I hm hsf hm3 hqp hq4 rfl hch hmt hcm hc3 hne hlt
    obtain ⟨a, b₂, c₂, habc⟩ := descent_I hRXY
    exact ⟨a, b₂, c₂, habc⟩

theorem repr113_mul_sq {n : ℤ} (k : ℤ)
    (h : ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 3 * z ^ 2 = n) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 3 * z ^ 2 = k ^ 2 * n := by
  obtain ⟨x, y, z, hxyz⟩ := h
  exact ⟨k * x, k * y, k * z, by linear_combination (k ^ 2) * hxyz⟩

theorem represents_113 (n : ℕ) (hn : 0 < n)
    (hform : ∀ a b : ℕ, n ≠ 9 ^ a * (9 * b + 6)) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 3 * z ^ 2 = (n : ℤ) := by
  revert hn hform
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn hform
    by_cases h9 : 9 ∣ n
    · obtain ⟨n', rfl⟩ := h9
      have hrec : ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 3 * z ^ 2 = (n' : ℤ) :=
        IH n' (by omega) (by omega)
          (fun a b hab => hform (a + 1) b (by rw [hab]; ring))
      obtain ⟨x, y, z, hxyz⟩ := hrec
      exact ⟨3 * x, 3 * y, 3 * z, by push_cast; linear_combination (9 : ℤ) * hxyz⟩
    · by_cases h6 : (HMod.hMod n 9) = 6
      · exact absurd (by omega : n = 9 ^ 0 * (9 * (n / 9) + 6))
          (hform 0 (n / 9))
      · obtain ⟨m, k, hmk, hsf⟩ := Nat.sq_mul_squarefree n
        have hk0 : k ≠ 0 := by
          rintro rfl
          simp at hmk
          omega
        have hk3 : ¬ 3 ∣ k := by
          rintro ⟨j, rfl⟩
          exact h9 ⟨j ^ 2 * m, by rw [← hmk]; ring⟩
        have hk21 : (HMod.hMod (k ^ 2) 3) = 1 := by
          have hkm3 : (HMod.hMod k 3) = 1 ∨ (HMod.hMod k 3) = 2 := by omega
          rcases hkm3 with h | h
          · obtain ⟨j, hj⟩ : ∃ j, k = 3 * j + 1 := ⟨k / 3, by omega⟩
            have hexp : k ^ 2 = 3 * (3 * j ^ 2 + 2 * j) + 1 := by rw [hj]; ring
            omega
          · obtain ⟨j, hj⟩ : ∃ j, k = 3 * j + 2 := ⟨k / 3, by omega⟩
            have hexp : k ^ 2 = 3 * (3 * j ^ 2 + 4 * j + 1) + 1 := by rw [hj]; ring
            omega
        have hm0 : 0 < m := by
          rcases Nat.eq_zero_or_pos m with h | h
          · subst h; simp at hmk; omega
          · exact h
        have hm9 : (HMod.hMod m 9) ≠ 6 := by
          intro hm6
          apply h6
          obtain ⟨T, hT⟩ : ∃ T, k ^ 2 = 3 * T + 1 := ⟨k ^ 2 / 3, by omega⟩
          obtain ⟨s, hs⟩ : ∃ s, m = 9 * s + 6 := ⟨m / 9, by omega⟩
          have hn' : n = 9 * (3 * T * s + 2 * T + s) + 6 := by
            rw [← hmk, hT, hs]; ring
          omega
        obtain ⟨x, y, z, hxyz⟩ := represents_113_core m hm0 hsf hm9
        refine ⟨k * x, k * y, k * z, ?_⟩
        have hcast : ((k : ℤ)) ^ 2 * ((m : ℕ) : ℤ) = ((n : ℕ) : ℤ) := by
          exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hmk
        push_cast
        linear_combination ((k : ℤ) ^ 2) * hxyz + hcast

theorem not_represents_113_of_mod9 {n : ℤ} (hn : (Int.emod n 9) = 6) :
    ¬ ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 3 * z ^ 2 = n := by
  simp only [intRemainder_eq] at *
  rintro ⟨x, y, z, h⟩
  obtain ⟨k, hk⟩ : ∃ k, n = 9 * k + 6 := ⟨n / 9, by omega⟩
  subst hk
  have hdec : ∀ a b c : ZMod 9, a ^ 2 + b ^ 2 + 3 * c ^ 2 ≠ 6 := by decide
  have hmod : ((x : ZMod 9)) ^ 2 + ((y : ZMod 9)) ^ 2 + 3 * ((z : ZMod 9)) ^ 2
      = 9 * (k : ZMod 9) + 6 := by
    have hcast := congrArg (fun t : ℤ => (t : ZMod 9)) h
    push_cast at hcast
    exact hcast
  have h9 : (9 : ZMod 9) = 0 := by decide
  rw [h9, zero_mul, zero_add] at hmod
  exact hdec _ _ _ hmod

theorem repr113_of_nine_mul {n : ℤ}
    (h : ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 3 * z ^ 2 = 9 * n) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 3 * z ^ 2 = n := by
  obtain ⟨x, y, z, hxyz⟩ := h
  have hdec : ∀ a b : ZMod 3, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide
  have h3 : (3 : ZMod 3) = 0 := by decide
  have h9' : (9 : ZMod 3) = 0 := by decide
  have hmod : ((x : ZMod 3)) ^ 2 + ((y : ZMod 3)) ^ 2 = 0 := by
    have hcast := congrArg (fun t : ℤ => (t : ZMod 3)) hxyz
    push_cast at hcast
    linear_combination hcast + (-((z : ZMod 3) ^ 2)) * h3 + ((n : ZMod 3)) * h9'
  obtain ⟨hx0, hy0⟩ := hdec _ _ hmod
  obtain ⟨x', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp hx0
  obtain ⟨y', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y 3).mp hy0
  push_cast at hxyz
  have hz2 : 3 * z ^ 2 = 9 * (n - x' ^ 2 - y' ^ 2) := by linear_combination hxyz
  have hz2' : z ^ 2 = 3 * (n - x' ^ 2 - y' ^ 2) := by omega
  have hz3 : (3 : ℤ) ∣ z := by
    refine Int.prime_three.dvd_of_dvd_pow (n := 2) ?_
    exact ⟨n - x' ^ 2 - y' ^ 2, hz2'⟩
  obtain ⟨z', rfl⟩ := hz3
  refine ⟨x', y', z', ?_⟩
  have h9ne : (9 : ℤ) ≠ 0 := by norm_num
  refine mul_left_cancel₀ h9ne ?_
  linear_combination hxyz

theorem not_represents_113_form (a b : ℕ) :
    ¬ ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 3 * z ^ 2 = (9 : ℤ) ^ a * (9 * (b : ℤ) + 6) := by
  induction a with
  | zero =>
    intro h
    refine not_represents_113_of_mod9 (n := (9 : ℤ) ^ 0 * (9 * (b : ℤ) + 6)) ?_ h
    have hb : (0 : ℤ) ≤ (b : ℤ) := Int.natCast_nonneg b
    rw [pow_zero, one_mul, intRemainder_eq]
    omega
  | succ k IHa =>
    intro h
    apply IHa
    have hrw : (9 : ℤ) ^ (k + 1) * (9 * (b : ℤ) + 6)
        = 9 * ((9 : ℤ) ^ k * (9 * (b : ℤ) + 6)) := by ring
    rw [hrw] at h
    exact repr113_of_nine_mul h

theorem represents_113_iff (n : ℕ) (hn : 0 < n) :
    (∃ x y z : ℤ, x ^ 2 + y ^ 2 + 3 * z ^ 2 = (n : ℤ))
      ↔ ∀ a b : ℕ, n ≠ 9 ^ a * (9 * b + 6) := by
  constructor
  · intro h a b hab
    refine not_represents_113_form a b ?_
    rwa [show ((9 : ℤ) ^ a * (9 * (b : ℤ) + 6)) = ((n : ℕ) : ℤ) by
      rw [hab]; push_cast; ring]
  · exact represents_113 n hn

theorem avoids113_of_mod (v : ℕ) (h6 : (Nat.mod v 9) ≠ 6) (h0 : (Nat.mod v 9) ≠ 0) :
    ∀ a b : ℕ, v ≠ 9 ^ a * (9 * b + 6) := by
  simp only [natRemainder_eq] at *
  intro a b hab
  cases a with
  | zero => rw [pow_zero, one_mul] at hab; omega
  | succ a' =>
    have h9v : 9 ∣ v := ⟨9 ^ a' * (9 * b + 6), by rw [hab]; ring⟩
    omega

end Ankeny113

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen
