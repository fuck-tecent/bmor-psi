import Mathlib

private lemma collision_loss (R : Finset ℕ) (w : ℕ → ℝ) (b : ℝ) :
    let a := (∑ r ∈ R, w r) / (R.card : ℝ)
    (∑ r ∈ R, (w r - b)^2) =
      (∑ r ∈ R, (w r)^2) - R.card*a^2 + R.card*(a-b)^2 := by
  intro a
  have h : (∑ r ∈ R, w r) = (R.card : ℝ) * a := by
    by_cases hR : R = ∅
    · simp [hR]
    · exact (mul_div_cancel₀ _ (by exact_mod_cast Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hR))).symm
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, h]
  ring

private lemma collision_count (s : Finset ℕ) :
    (((s.product s).filter fun z => z.1 ≠ z.2).card : ℝ) + s.card = (s.card:ℝ)^2 := by
  have heq : ((s.product s).filter fun z => z.1 ≠ z.2) = s.offDiag := by
    ext z
    simp [Finset.mem_offDiag, and_assoc]
  have h : s.card ≤ s.card * s.card := by
    by_cases hs : s.card = 0
    · simp [hs]
    · exact Nat.le_mul_of_pos_left _ (by omega)
  rw [heq, Finset.offDiag_card, Nat.cast_sub h, Nat.cast_mul]
  ring

set_option maxHeartbeats 1400000 in
theorem Conjectures.TwinPrimes.ThinSwitchPartnerCollisions : (by
  classical
  exact
    ∀ X : ℕ,
      let R := (Finset.Icc 2 X).filter fun r =>
        Nat.Prime r ∧ r ≠ 229 ∧ X^9 ≤ r^20 ∧ r^100 ≤ X^49
      let Q := fun r : ℕ => (Finset.Ioc r X).filter fun q =>
        Nat.Prime q ∧ Nat.Prime (r*q-2) ∧ X < 2*(r*q) ∧ r*q ≤ X
      let w := fun r : ℕ => ((Q r).card : ℝ)
      let col := fun r : ℕ =>
        ((((Q r).product (Q r)).filter fun z => z.1 ≠ z.2).card:ℝ)
      ∀ n : ℕ, ∀ f : ℕ → Fin n,
        let B := fun i => R.filter fun r => f r=i
        let m := fun i => (∑ r ∈ B i, w r) / ((B i).card:ℝ)
        let E := fun b : Fin n → ℝ => ∑ r ∈ R, (w r - b (f r))^2
        ∀ b : Fin n → ℝ, ∀ χ : ℕ → ℝ,
          |∑ r ∈ R, w r * χ r| ≤
            (∑ i, |b i| * |∑ r ∈ B i, χ r|) +
            Real.sqrt ((∑ r ∈ R, (χ r)^2) * E b) ∧
          E m ≤ E b ∧
          E m = (∑ r ∈ R, (col r + w r)) -
            ∑ i, ((B i).card:ℝ)*(m i)^2) := by
  classical
  intro X R Q w col n f B m E b χ
  have fiber (g : Fin n → ℕ → ℝ) :
      (∑ r ∈ R, g (f r) r) = ∑ i, ∑ r ∈ B i, g i r := by
    rw [← Finset.sum_fiberwise R f]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r hr => ?_
    rw [(Finset.mem_filter.mp hr).2]
  constructor
  · have hx : (∑ r ∈ R, w r * χ r) = (∑ i, b i * ∑ r ∈ B i, χ r) +
        ∑ r ∈ R, χ r * (w r - b (f r)) := by
      simp only [Finset.mul_sum]
      rw [← fiber (fun i r => b i * χ r), ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [hx]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · simpa only [abs_mul] using
        Finset.abs_sum_le_sum_abs (fun i => b i * ∑ r ∈ B i, χ r) Finset.univ
    · exact Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq R χ (fun r => w r - b (f r)))

  · have hE (a : Fin n → ℝ) :
        E a = (∑ r ∈ R, (w r)^2) - (∑ i, ((B i).card:ℝ)*(m i)^2) +
          ∑ i, ((B i).card:ℝ)*(m i-a i)^2 := by
      dsimp only [E]
      rw [fiber (fun i r => (w r - a i)^2), ← Finset.sum_fiberwise R f (fun r => (w r)^2),
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => collision_loss (B i) w (a i)
    have h0 : (∑ r ∈ R, (col r + w r)) = ∑ r ∈ R, (w r)^2 := by
      exact Finset.sum_congr rfl fun r _ => collision_count (Q r)
    rw [hE m, hE b, h0]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, Finset.sum_const_zero, add_zero, and_true]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => by positivity)
