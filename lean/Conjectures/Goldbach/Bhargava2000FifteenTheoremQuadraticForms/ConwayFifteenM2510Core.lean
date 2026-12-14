import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.Remainders
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteenM2510

/- Adapted from Conway-Schneeberger fifteen theorem, by Kenta Kitamura.
Copyright 2026 Kenta Kitamura, licensed under Apache License 2.0.
Source: KitaKen1/lean-eval-conway-schneeberger-fifteen, revision 4fafb6bb0d8fb1129b11e348b7ede02330da8b5c.
Adapted for the Goldbach toolchain and module layout. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.M2510

open Ankeny Ankeny125 Disc20 Disc40

theorem represents_1510_twice_core (u : ℕ) (huodd : (Nat.mod u 2) = 1)
    (hu5 : (Nat.mod u 5) = 2 ∨ (Nat.mod u 5) = 3) (hsf : Squarefree u) :
    ∃ x y z : ℤ, x ^ 2 + 5 * y ^ 2 + 10 * z ^ 2 = 2 * (u : ℤ) := by
  simp only [natRemainder_eq, intRemainder_eq] at *
  have hu0 : 0 < u := by omega
  have hu5n : ¬ 5 ∣ u := by omega
  obtain ⟨q, B, h', hqp, hqgt, hq8, hch, hc1, hcop⟩ := exists_data25 u huodd hu5
  haveI : Fact q.Prime := ⟨hqp⟩
  have hq0 : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hqp.pos
  obtain ⟨x, y, z, hne, hlt⟩ := exists_point25 hu0 hq0 hch
  set A : ℤ := (q : ℤ) * x + B * y with hA
  set R : ℤ := A + (u : ℤ) * z with hR
  set ψ : ℤ := formPsi (q : ℤ) B h' x y with hψ
  have hQR : formQ25 (q : ℤ) B h' (u : ℤ) x y z = 5 * R ^ 2 + ψ := by
    unfold formQ25
    rw [hR, hA, hψ]
  have hcψ : (q : ℤ) * ψ = A ^ 2 + (u : ℤ) * y ^ 2 := by
    rw [hψ, hA]
    exact c_mul_formPsi (m := (u : ℤ)) (c := (q : ℤ)) (b := B) (h' := h')
      hch x y
  have hψ0 : 0 ≤ ψ := by
    rw [hψ]
    exact formPsi_nonneg (m := (u : ℤ)) (c := (q : ℤ)) (b := B) (h' := h')
      hq0 (by exact_mod_cast hu0) hch x y
  have hQpos : 0 < formQ25 (q : ℤ) B h' (u : ℤ) x y z :=
    formQ25_pos hq0 (by exact_mod_cast hu0) hch hne
  have hQdvd : (u : ℤ) ∣ formQ25 (q : ℤ) B h' (u : ℤ) x y z :=
    u_dvd_formQ25 hch hc1 hcop x y z
  have hsand := sandwich25 (by exact_mod_cast hu0) hQpos hQdvd hlt
  have hQle : formQ25 (q : ℤ) B h' (u : ℤ) x y z ≤ 2 * (u : ℤ) := by
    rcases hsand with h | h <;> omega
  have hqgtZ : 4 * (u : ℤ) < (q : ℤ) := by exact_mod_cast hqgt
  have hψlt : ψ < (q : ℤ) := by
    nlinarith [sq_nonneg R, hQR]
  rcases hsand with hQ | hQ
  · have hval : (u : ℤ) = 5 * R ^ 2 + ψ := by rw [← hQ, hQR]
    have hψpos : 0 < ψ := by
      rcases hψ0.lt_or_eq with h | h
      · exact h
      · exfalso
        have hu5z : 5 ∣ u := by
          refine ⟨R.natAbs ^ 2, ?_⟩
          have hcast : ((u : ℕ) : ℤ) = 5 * (R.natAbs : ℤ) ^ 2 := by
            rw [Int.natCast_natAbs, sq_abs]
            linarith
          exact_mod_cast hcast
        exact hu5n hu5z
    set s : ℕ := ψ.toNat with hs
    set N : ℕ := 2 * s with hN
    have hsZ : (s : ℤ) = ψ := Int.toNat_of_nonneg hψpos.le
    have hs0 : 0 < s := by omega
    have hNZ : (N : ℤ) = 2 * ψ := by
      rw [hN]
      push_cast
      rw [hsZ]
    have heqN : q * s = A.natAbs ^ 2 + u * y.natAbs ^ 2 := by
      have hcast : ((q * s : ℕ) : ℤ) =
          ((A.natAbs ^ 2 + u * y.natAbs ^ 2 : ℕ) : ℤ) := by
        push_cast
        rw [sq_abs, sq_abs, hsZ]
        exact hcψ
      exact_mod_cast hcast
    have hvalN : u = 5 * R.natAbs ^ 2 + s := by
      have hcast : ((u : ℕ) : ℤ) =
          ((5 * R.natAbs ^ 2 + s : ℕ) : ℤ) := by
        push_cast
        rw [sq_abs, hsZ]
        exact hval
      exact_mod_cast hcast
    have hbadval : ∀ p : ℕ, p.Prime → ¬ IsSquare (-5 : ZMod p) →
        Even (multiplicity p N) := by
      intro p hp hbad
      have hp2 : p ≠ 2 := by
        intro hp2
        subst p
        exact hbad (by decide)
      have hvaltr : multiplicity p N = multiplicity p s := by
        rw [hN]
        exact val_transfer25 hp
          (fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hd))
          (by norm_num) (by omega)
      rw [hvaltr]
      by_cases hps : p ∣ s
      · exact local_even_psi25 (jw := 1) hp hqp (by simpa using hbad) hsf hc1 hcψ hR
          (by simpa using hval) hψpos hψlt hps
      · rw [multiplicity_eq_zero_of_not_dvd hps]
        exact Even.zero
    have hshape := j1_shape_nat25 hq8 huodd heqN hvalN
    simp only [natRemainder_eq] at hshape
    have hchi : ∃ e m : ℕ, N = 2 ^ e * m ∧ (HMod.hMod m 2) = 1 ∧
        (((HMod.hMod e 2) = 0 ∧ (HMod.hMod m 4) = 1) ∨ ((HMod.hMod e 2) = 1 ∧ (HMod.hMod m 4) = 3)) := by
      rcases hshape with hodd | h12 | ⟨hu16, hs16⟩
      · have hs4 : (HMod.hMod s 4) = 3 := by omega
        exact ⟨1, s, by rw [hN]; ring, by omega, Or.inr ⟨by norm_num, hs4⟩⟩
      · set m := s / 4 with hm
        have hsm : s = 4 * m := by omega
        exact ⟨3, m, by rw [hN, hsm]; ring, by omega,
          Or.inr ⟨by norm_num, by omega⟩⟩
      · have hu8 : (HMod.hMod u 8) = 5 := by omega
        obtain ⟨e, m, hfac, hm2, haux⟩ :=
          shape_aux25 q u hq8 hu8 s hs0 A y (by rw [hsZ]; exact hcψ)
        simp only [natRemainder_eq] at haux
        refine ⟨e + 1, m, ?_, hm2, ?_⟩
        · rw [hN, hfac, pow_succ]
          ring
        · rcases haux with ⟨he, hm⟩ | ⟨he, hm⟩
          · exact Or.inr ⟨by omega, hm⟩
          · exact Or.inl ⟨by omega, hm⟩
    obtain ⟨X, Y, hXY⟩ := Disc20.sq5_of_conditions N (by omega) hbadval hchi
    rw [hNZ] at hXY
    refine ⟨X, Y, R, ?_⟩
    linear_combination hXY - 2 * hval
  · have hval : 2 * (u : ℤ) = 5 * R ^ 2 + ψ := by rw [← hQ, hQR]
    have hψpos : 0 < ψ := by
      rcases hψ0.lt_or_eq with h | h
      · exact h
      · exfalso
        have hu5z : 5 ∣ u := by
          have h5two : 5 ∣ 2 * u := by
            refine ⟨R.natAbs ^ 2, ?_⟩
            have hcast : ((2 * u : ℕ) : ℤ) = 5 * (R.natAbs : ℤ) ^ 2 := by
              push_cast
              rw [sq_abs]
              linarith
            exact_mod_cast hcast
          exact (Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp h5two |>.resolve_left (by norm_num)
        exact hu5n hu5z
    set s : ℕ := ψ.toNat with hs
    have hsZ : (s : ℤ) = ψ := Int.toNat_of_nonneg hψpos.le
    have hs0 : 0 < s := by omega
    have heqN : q * s = A.natAbs ^ 2 + u * y.natAbs ^ 2 := by
      have hcast : ((q * s : ℕ) : ℤ) =
          ((A.natAbs ^ 2 + u * y.natAbs ^ 2 : ℕ) : ℤ) := by
        push_cast
        rw [sq_abs, sq_abs, hsZ]
        exact hcψ
      exact_mod_cast hcast
    have hvalN : 2 * u = 5 * R.natAbs ^ 2 + s := by
      have hcast : ((2 * u : ℕ) : ℤ) =
          ((5 * R.natAbs ^ 2 + s : ℕ) : ℤ) := by
        push_cast
        rw [sq_abs, hsZ]
        exact hval
      exact_mod_cast hcast
    have hs5 : ¬ 5 ∣ s := by
      intro hd
      obtain ⟨k, hk⟩ := hd
      rcases hu5 with hu5 | hu5 <;> omega
    have hbadval : ∀ p : ℕ, p.Prime → ¬ IsSquare (-10 : ZMod p) →
        Even (multiplicity p s) := by
      intro p hp hbad
      by_cases hps : p ∣ s
      · have hbad' : ¬ IsSquare
            ((-5 : ZMod p) * ((2 : ℤ) : ZMod p)) := by
          intro hsq
          apply hbad
          have heqbad : ((-5 : ZMod p) * ((2 : ℤ) : ZMod p)) = -10 := by
            push_cast
            ring
          rwa [heqbad] at hsq
        exact local_even_psi25 (jw := 2) hp hqp hbad' hsf hc1 hcψ hR hval
          hψpos hψlt hps
      · rw [multiplicity_eq_zero_of_not_dvd hps]
        exact Even.zero
    have hshape := j2_shape_nat25 hq8 huodd heqN hvalN
    simp only [natRemainder_eq] at hshape
    have hchi : ∃ e f m : ℕ, s = 2 ^ e * (5 ^ f * m) ∧ (HMod.hMod m 2) = 1 ∧ ¬ 5 ∣ m ∧
        (((HMod.hMod (e + f) 2) = 0 ∧ ((HMod.hMod m 8) = 1 ∨ (HMod.hMod m 8) = 3)) ∨
         ((HMod.hMod (e + f) 2) = 1 ∧ ((HMod.hMod m 8) = 5 ∨ (HMod.hMod m 8) = 7))) := by
      rcases hshape with h1 | h9 | h10 | h14
      · exact ⟨0, 0, s, by simp, by omega, hs5,
          Or.inl ⟨by norm_num, Or.inl (by omega)⟩⟩
      · exact ⟨0, 0, s, by simp, by omega, hs5,
          Or.inl ⟨by norm_num, Or.inl (by omega)⟩⟩
      · set m := s / 2 with hm
        have hsm : s = 2 * m := by omega
        have hm5 : ¬ 5 ∣ m := by
          intro hd
          apply hs5
          obtain ⟨k, hk⟩ := hd
          exact ⟨2 * k, by omega⟩
        exact ⟨1, 0, m, by rw [hsm]; ring, by omega, hm5,
          Or.inr ⟨by norm_num, Or.inl (by omega)⟩⟩
      · set m := s / 2 with hm
        have hsm : s = 2 * m := by omega
        have hm5 : ¬ 5 ∣ m := by
          intro hd
          apply hs5
          obtain ⟨k, hk⟩ := hd
          exact ⟨2 * k, by omega⟩
        exact ⟨1, 0, m, by rw [hsm]; ring, by omega, hm5,
          Or.inr ⟨by norm_num, Or.inr (by omega)⟩⟩
    obtain ⟨X, Y, hXY⟩ := Disc40.sq10_of_conditions s hs0 hbadval hchi
    rw [hsZ] at hXY
    refine ⟨X, R, Y, ?_⟩
    linear_combination hXY - hval

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.M2510
