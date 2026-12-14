import Conjectures.Goldbach.Anon13Eventual.ApModel

/-! Finite matching of exponential sums, allowing repeated or zero bases. -/
namespace AP

open Finset

/-- Subtracting a multiple of the previous value removes one summand. -/
private theorem vanish_of_initial {ι : Type} (s : Finset ι) (a z : ι → ℂ)
    (h : ∀ n < s.card, (∑ i ∈ s, a i * z i ^ n) = 0) (n : ℕ) :
    (∑ i ∈ s, a i * z i ^ n) = 0 := by
  classical
  induction s using Finset.induction_on generalizing a n with
  | empty => simp
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at h
    let f (m : ℕ) := ∑ j ∈ insert i s, a j * z j ^ m
    let b (j : ι) := a j * (z j - z i)
    have step (m : ℕ) : f (m+1) - z i * f m = ∑ j ∈ s, b j * z j ^ m := by
      simp only [f, sum_insert hi, mul_add, mul_sum, pow_succ]
      rw [add_sub_add_comm, show a i * (z i ^ m * z i) - z i * (a i * z i ^ m) = 0 by ring,
        zero_add, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by unfold b; ring
    have hz (m : ℕ) (hm : m < s.card) : (∑ j ∈ s, b j * z j ^ m) = 0 := by
      rw [← step, show f (m+1) = 0 from h _ (by omega), show f m = 0 from h _ (by omega)]
      ring
    change f n = 0
    induction n with
    | zero => exact h 0 (by omega)
    | succ n hn =>
      have hs := (step n).trans (ih b hz n)
      simpa only [hn, mul_zero, sub_zero] using hs

theorem block_eq {k m d r : ℕ} {A Z : Fin k → ℂ} {ρ : ℝ}
    {a w : Fin m → ℂ} {b y : Fin d → ℂ} (h : Block r A Z ρ a w b y) (n : ℕ) :
    powerSum A Z (1 + r + period k * n) =
      (ρ : ℂ)^n * powerSum a w n + powerSum b y n := by
  let I := (Fin k ⊕ Fin m) ⊕ Fin d
  let c : I → ℂ := Sum.elim (Sum.elim (fun i => A i * Z i ^ (1+r)) (fun i => -a i))
    (fun i => -b i)
  let z : I → ℂ := Sum.elim (Sum.elim (fun i => Z i ^ period k) (fun i => (ρ:ℂ)*w i)) y
  have hsum (l : ℕ) : (∑ i, c i * z i ^ l) =
      powerSum A Z (1 + r + period k * l) -
        ((ρ : ℂ)^l * powerSum a w l + powerSum b y l) := by
    simp only [I, c, z, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      neg_mul, sum_neg_distrib, powerSum, mul_pow, pow_add, pow_mul, mul_sum]
    simp only [mul_assoc, mul_left_comm ((ρ:ℂ)^l)]
    ring
  have hinit : ∀ l < (univ : Finset I).card, (∑ i, c i * z i ^ l) = 0 := by
    intro l hl
    simp only [I, card_univ, Fintype.card_sum, Fintype.card_fin] at hl
    rw [hsum]
    exact sub_eq_zero.mpr (h.2.2.2.2.2.2 l hl)
  exact sub_eq_zero.mp ((hsum n).symm.trans (vanish_of_initial univ c z hinit n))

end AP
