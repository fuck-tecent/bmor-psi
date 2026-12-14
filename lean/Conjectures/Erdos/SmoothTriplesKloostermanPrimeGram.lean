import Mathlib

private lemma gramExpand {α : Type*} [Fintype α] (s : Finset α) (r : ℂ)
    (f g : α → α → ℂ) :
    (∑ v, (r * ∑ x ∈ s, f v x) * star (r * ∑ y ∈ s, g v y)) =
      (r * star r) * ∑ x ∈ s, ∑ y ∈ s, ∑ v, f v x * star (g v y) := by
  calc
    _ = (r * star r) * ∑ v, ∑ x ∈ s, ∑ y ∈ s, f v x * star (g v y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [star_mul, star_sum]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      ring
    _ = _ := by
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem Conjectures.Erdos.SmoothTriplesKloostermanPrimeGram : (by
  classical
  exact ∀ (p : ℕ) (hp : p.Prime),
    letI : Fact p.Prime := ⟨hp⟩
    ∀ (j k : ZMod p), j ≠ 0 → k ≠ 0 →
      let e : ZMod p → ℂ := fun z =>
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z.val : ℂ) / (p : ℂ))
      let kl : ZMod p → ℂ := fun z =>
        (Complex.ofReal (Real.sqrt (p : ℝ)))⁻¹ *
          ((Finset.univ : Finset (ZMod p)).erase 0).sum (fun x => e (x + z / x))
      ((Finset.univ : Finset (ZMod p)).sum (fun v => kl (v * j) * star (kl (v * k)))) /
        (p : ℂ) = (if j = k then 1 else 0) - (p : ℂ)⁻¹) := by
  classical
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  dsimp only
  intro j k hj hk
  let χ : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  let s := (Finset.univ : Finset (ZMod p)).erase 0
  let r := (Complex.ofReal (Real.sqrt (p : ℝ)))⁻¹
  have he (z : ZMod p) :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z.val : ℂ) / (p : ℂ)) = χ z :=
    (ZMod.toCircle_apply z).symm
  have orth (b : ZMod p) :
      (∑ v : ZMod p, χ (v * b)) = if b = 0 then (p : ℂ) else 0 := by
    unfold χ
    rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar p), ZMod.card]
    by_cases hb : b = 0 <;> simp [hb]
  have innerSum (x y : ZMod p) :
      (∑ v : ZMod p, χ (x + v * j / x) * star (χ (y + v * k / y))) =
        χ (x - y) * (if j / x - k / y = 0 then (p : ℂ) else 0) := by
    rw [← orth, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hc (z : ZMod p) : star (χ z) = χ (-z) :=
      (AddChar.map_neg_eq_conj χ z).symm
    rw [hc, ← χ.map_add_eq_mul, ← χ.map_add_eq_mul]
    apply congrArg χ
    ring
  have rowSum (x : ZMod p) (hxs : x ∈ s) :
      (∑ y ∈ s, χ (x - y) * (if j / x - k / y = 0 then (p : ℂ) else 0)) =
        χ (x * (1 - k / j)) * (p : ℂ) := by
    have hx : x ≠ 0 := (Finset.mem_erase.mp hxs).1
    let t := k * x / j
    have ht : t ≠ 0 := div_ne_zero (mul_ne_zero hk hx) hj
    have hm : t ∈ s := Finset.mem_erase.mpr ⟨ht, Finset.mem_univ _⟩
    have heq (y : ZMod p) (hy : y ≠ 0) : j / x - k / y = 0 ↔ y = t := by
      unfold t
      rw [sub_eq_zero, div_eq_div_iff hx hy, eq_div_iff hj, mul_comm y j]
    rw [Finset.sum_eq_single_of_mem t hm]
    · have hphase : x - t = x * (1 - k / j) := by
        unfold t
        ring
      simp only [hphase, heq t ht, ↓reduceIte]
    · intro y hy hyt
      have hn := (heq y (Finset.mem_erase.mp hy).1).not.mpr hyt
      simp [hn]
  have lastSum : (∑ x ∈ s, χ (x * (1 - k / j))) =
      (if j = k then (p : ℂ) else 0) - 1 := by
    have hz : 1 - k / j = 0 ↔ j = k := by
      rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq hj, eq_comm]
    unfold s
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), orth]
    simp only [hz, zero_mul, χ.map_zero_eq_one]
  have scale : r * star r = (p : ℂ)⁻¹ := by
    unfold r
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← pow_two, inv_pow,
      ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  simp_rw [he]
  rw [gramExpand s r (fun v x => χ (x + v * j / x)) (fun v y => χ (y + v * k / y)),
    scale]
  simp_rw [innerSum]
  rw [Finset.sum_congr rfl rowSum, ← Finset.sum_mul, lastSum, mul_comm (_ - _) (p : ℂ),
    inv_mul_cancel_left₀ hpC, sub_div, one_div]
  by_cases h : j = k
  · simp [h, hpC]
  · simp [h]
