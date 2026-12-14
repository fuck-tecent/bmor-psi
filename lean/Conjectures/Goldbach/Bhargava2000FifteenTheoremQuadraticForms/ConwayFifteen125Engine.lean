import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.Remainders
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteen125Route

/- Adapted from Conway-Schneeberger fifteen theorem, by Kenta Kitamura.
Copyright 2026 Kenta Kitamura, licensed under Apache License 2.0.
Source: KitaKen1/lean-eval-conway-schneeberger-fifteen, revision 4fafb6bb0d8fb1129b11e348b7ede02330da8b5c.
Adapted for the Goldbach toolchain and module layout. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125


set_option maxHeartbeats 1000000 in
def ChildRep (rb rc k n : ℕ) : Prop :=
  ∃ x y z w : ℤ, childPoly rb rc k x y z w = (n : ℤ)

set_option maxHeartbeats 1000000 in
theorem represents_all_of_route {rb rc k : ℕ}
    (hroute : RouteValid rb rc k)
    (hassemble : ∀ {n s : ℕ},
      cleanD rb rc k * s ^ 2 ≤ n →
      (∃ x y z : ℤ,
        x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2 =
          (n - cleanD rb rc k * s ^ 2 : ℕ)) →
      ChildRep rb rc k n)
    (hsmall : ∀ n : ℕ, 0 < n → (Nat.mod n 4) ≠ 0 → (Nat.mod n 25) ≠ 0 →
      n < cleanD rb rc k * (routeS rb rc k (Nat.mod n 100)) ^ 2 →
      ChildRep rb rc k n) :
    ∀ n : ℕ, 0 < n → ChildRep rb rc k n := by
  simp only [natRemainder_eq, intRemainder_eq] at *
  intro n
  induction n using Nat.strong_induction_on with
  | ind n IH =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨m, rfl⟩ := h4
      have hm : 0 < m := by omega
      obtain ⟨x, y, z, w, hxyzw⟩ := IH m (by omega) hm
      exact ⟨2 * x, 2 * y, 2 * z, 2 * w, scale_four_child hxyzw⟩
    · by_cases h25 : 25 ∣ n
      · obtain ⟨m, rfl⟩ := h25
        have hm : 0 < m := by omega
        obtain ⟨x, y, z, w, hxyzw⟩ := IH m (by omega) hm
        exact ⟨5 * x, 5 * y, 5 * z, 5 * w, scale_twentyfive_child hxyzw⟩
      · have hn4 : (HMod.hMod n 4) ≠ 0 := by
          simpa [Nat.dvd_iff_mod_eq_zero] using h4
        have hn25 : (HMod.hMod n 25) ≠ 0 := by
          simpa [Nat.dvd_iff_mod_eq_zero] using h25
        obtain ⟨hs, hgood⟩ := routeS_spec hroute hn4 hn25
        by_cases hle :
            cleanD rb rc k * (routeS rb rc k (HMod.hMod n 100)) ^ 2 ≤ n
        · have hgood' : GoodResidue125
              (n - cleanD rb rc k * (routeS rb rc k (HMod.hMod n 100)) ^ 2) :=
            good_after_sub hle hgood
          have hleft :
              0 < n - cleanD rb rc k * (routeS rb rc k (HMod.hMod n 100)) ^ 2 := by
            simp only [GoodResidue125, natRemainder_eq] at hgood'
            rcases hgood' with ⟨hodd, -, -, -⟩ | ⟨heven, -, -, -⟩ <;> omega
          exact hassemble hle (represents125_of_good hleft hgood')
        · exact hsmall n hn hn4 hn25 (by omega)

set_option maxHeartbeats 1000000 in
theorem represents_except_fifteen_of_route {rb rc k : ℕ}
    (hroute : RouteValid rb rc k)
    (hassemble : ∀ {n s : ℕ},
      cleanD rb rc k * s ^ 2 ≤ n →
      (∃ x y z : ℤ,
        x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2 =
          (n - cleanD rb rc k * s ^ 2 : ℕ)) →
      ChildRep rb rc k n)
    (hsmall : ∀ n : ℕ, 0 < n → n ≠ 15 → (Nat.mod n 4) ≠ 0 → (Nat.mod n 25) ≠ 0 →
      n < cleanD rb rc k * (routeS rb rc k (Nat.mod n 100)) ^ 2 →
      ChildRep rb rc k n)
    (h60 : ChildRep rb rc k 60)
    (h375 : ChildRep rb rc k 375) :
    ∀ n : ℕ, 0 < n → n ≠ 15 → ChildRep rb rc k n := by
  simp only [natRemainder_eq, intRemainder_eq] at *
  intro n
  induction n using Nat.strong_induction_on with
  | ind n IH =>
    intro hn hn15
    by_cases h4 : 4 ∣ n
    · obtain ⟨m, rfl⟩ := h4
      have hm : 0 < m := by omega
      by_cases hm15 : m = 15
      · subst m
        exact h60
      · obtain ⟨x, y, z, w, hxyzw⟩ := IH m (by omega) hm hm15
        exact ⟨2 * x, 2 * y, 2 * z, 2 * w, scale_four_child hxyzw⟩
    · by_cases h25 : 25 ∣ n
      · obtain ⟨m, rfl⟩ := h25
        have hm : 0 < m := by omega
        by_cases hm15 : m = 15
        · subst m
          exact h375
        · obtain ⟨x, y, z, w, hxyzw⟩ := IH m (by omega) hm hm15
          exact ⟨5 * x, 5 * y, 5 * z, 5 * w, scale_twentyfive_child hxyzw⟩
      · have hn4 : (HMod.hMod n 4) ≠ 0 := by
          simpa [Nat.dvd_iff_mod_eq_zero] using h4
        have hn25 : (HMod.hMod n 25) ≠ 0 := by
          simpa [Nat.dvd_iff_mod_eq_zero] using h25
        obtain ⟨hs, hgood⟩ := routeS_spec hroute hn4 hn25
        by_cases hle :
            cleanD rb rc k * (routeS rb rc k (HMod.hMod n 100)) ^ 2 ≤ n
        · have hgood' : GoodResidue125
              (n - cleanD rb rc k * (routeS rb rc k (HMod.hMod n 100)) ^ 2) :=
            good_after_sub hle hgood
          have hleft :
              0 < n - cleanD rb rc k * (routeS rb rc k (HMod.hMod n 100)) ^ 2 := by
            simp only [GoodResidue125, natRemainder_eq] at hgood'
            rcases hgood' with ⟨hodd, -, -, -⟩ | ⟨heven, -, -, -⟩ <;> omega
          exact hassemble hle (represents125_of_good hleft hgood')
        · exact hsmall n hn hn15 hn4 hn25 (by omega)

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.Node125
