import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.ReciprocalFiber

/-!
The degenerate case of the reciprocal-pair bound is summed over common divisors.
For each divisor d, the number of pairs with d dividing their sum is at most
U times the integer part of 2U/d. This needs no primality condition.
-/

noncomputable section
open Finset

namespace Dwork.Tau.Recip

variable {X q u U : ℕ} {D : ℝ}

lemma pairs_card_le (q u U : ℕ) : (pairs q u U).card ≤ U ^ 2 := by
  rw [pairs, card_product, sq]
  exact Nat.mul_le_mul (units_card_le _ _ _) (units_card_le _ _ _)

private lemma count_sum_dvd (q u U d : ℕ) :
    ((pairs q u U).filter (fun z => d ∣ z.1 + z.2)).card ≤ U * (2 * U / d) := by
  let I := Ioc 0 U ×ˢ Ioc 0 (2 * U / d)
  have hi : I.card = U * (2 * U / d) := by
    unfold I
    rw [card_product, Nat.card_Ioc, Nat.card_Ioc, Nat.sub_zero,
      Nat.sub_zero]
  rw [← hi]
  apply card_le_card_of_injOn (fun z => (z.1, (z.1 + z.2) / d))
  · intro z hz
    obtain ⟨hp,hd⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_pairs.mp hp
    obtain ⟨h₁,h₂⟩ := (mem_units.mp hx).1
    have h₃ := (mem_units.mp hy).1.2
    have hpos : 0 < (z.1 + z.2) / d := by
      by_contra! h
      have he := Nat.div_mul_cancel hd
      rw [Nat.eq_zero_of_le_zero h, zero_mul] at he
      omega
    exact mem_product.mpr ⟨mem_Ioc.mpr ⟨Nat.zero_lt_of_lt h₁,h₂⟩,
      mem_Ioc.mpr ⟨hpos,Nat.div_le_div_right (by omega)⟩⟩
  · intro z hz z' hz' he
    have hd := Nat.div_mul_cancel (mem_filter.mp hz).2
    have hd' := Nat.div_mul_cancel (mem_filter.mp hz').2
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    rw [h₂, hd'] at hd
    exact Prod.ext h₁ (by omega)

private lemma sum_one_divisor (q u U d : ℕ) :
    (∑ z ∈ pairs q u U, if d ∣ z.1 + z.2 then d else 0) ≤ 2 * U ^ 2 := by
  rw [← sum_filter, sum_const, smul_eq_mul]
  refine (Nat.mul_le_mul_right d (count_sum_dvd q u U d)).trans ?_
  calc
    _ = U * (d * (2 * U / d)) := by ring
    _ ≤ U * (2 * U) := Nat.mul_le_mul_left U (Nat.mul_div_le _ _)
    _ = _ := by ring

lemma gcd_sum [NeZero q] (u U : ℕ) :
    (∑ z ∈ pairs q u U, (invSum q z).val.gcd q) ≤ q.divisors.card * (2 * U ^ 2) := by
  calc
    _ ≤ ∑ z ∈ pairs q u U, ∑ d ∈ q.divisors,
        if d ∣ z.1 + z.2 then d else 0 := by
      apply sum_le_sum
      intro z hz
      let d := (invSum q z).val.gcd q
      have hd : d ∈ q.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, NeZero.ne q⟩
      exact le_trans (le_of_eq (ite_eq_left (gcd_dvd_sum hz)).symm)
        (single_le_sum (f := fun d => if d ∣ z.1 + z.2 then d else 0)
          (fun _ _ => Nat.zero_le _) hd)
    _ ≤ _ := by
      rw [sum_comm]
      simpa only [smul_eq_mul] using sum_le_card_nsmul q.divisors
        (fun d => ∑ z ∈ pairs q u U, if d ∣ z.1 + z.2 then d else 0)
        (2 * U ^ 2) (fun d _ => sum_one_divisor q u U d)

/-- Number of ordered additive coincidences of the reciprocal set. -/
def energy (q u U : ℕ) : ℝ :=
  ∑ z ∈ pairs q u U, ((fiber u U (invSum q z)).card : ℝ)

lemma energy_eq [NeZero q] (u U : ℕ) :
    energy q u U = ∑ s : ZMod q, ((fiber u U s).card : ℝ) ^ 2 := by
  rw [energy, ← sum_fiberwise _ (invSum q)]
  refine sum_congr rfl ?_
  intro s _
  change (∑ z ∈ fiber u U s, ((fiber u U (invSum q z)).card : ℝ)) = _
  calc
    _ = ∑ _z ∈ fiber u U s, ((fiber u U s).card : ℝ) :=
      sum_congr rfl fun z hz => by rw [(mem_fiber.mp hz).2]
    _ = _ := by rw [sum_const, nsmul_eq_mul, sq]

theorem energy_bound [NeZero q] (u : ℕ) (hX : 2 ≤ X) (hq : q ≤ X) (hu : 0 < U)
    (hU : U ≤ q) (hD : 1 ≤ D)
    (hdiv : ∀ m : ℕ, 1 ≤ m → m ≤ X ^ 4 → (m.divisors.card : ℝ) ≤ D) :
    energy q u U ≤ 16 * D * (U : ℝ) ^ 2 * (1 + scale q U) := by
  have hD' : 0 ≤ D := by linarith
  have hB := scale_nonneg q U
  have hdq : (q.divisors.card : ℝ) ≤ D := hdiv q (by omega)
    (hq.trans (Nat.le_self_pow (by decide) _))
  have hc : ((pairs q u U).card : ℝ) ≤ (U : ℝ) ^ 2 := by exact_mod_cast pairs_card_le q u U
  have hg : (∑ z ∈ pairs q u U, ((invSum q z).val.gcd q : ℝ)) ≤
      D * (2 * (U : ℝ) ^ 2) := calc
    _ ≤ (q.divisors.card : ℝ) * (2 * (U : ℝ) ^ 2) := by
      exact_mod_cast gcd_sum (q := q) u U
    _ ≤ _ := mul_le_mul_of_nonneg_right hdq (by positivity)
  calc
    _ ≤ ∑ z ∈ pairs q u U, (2 * D * (1 + 6 * scale q U) +
        ((invSum q z).val.gcd q : ℝ) * scale q U) :=
      sum_le_sum fun z _ => fiber_bound hX hq hu hU hD hdiv (invSum q z)
    _ ≤ (U : ℝ) ^ 2 * (2 * D * (1 + 6 * scale q U)) +
        D * (2 * (U : ℝ) ^ 2) * scale q U := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hc (by positivity))
        (mul_le_mul_of_nonneg_right hg hB)
    _ ≤ _ := by
      nlinarith only [show 0 ≤ D * (U : ℝ) ^ 2 * (14 + 2 * scale q U) by positivity]

end Dwork.Tau.Recip
