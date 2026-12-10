import Conjectures.Goldbach.KcShiftThm115RTupleAverage.EulerTail

open Finset Filter

namespace KcShiftTuple

private theorem polylog_height (c b κ : ℝ) (hc : 0 ≤ c) (hb : 0 ≤ b) (hκ : 0 < κ) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ L : ℝ in atTop, ⌈c * L ^ b⌉₊ ≤ ⌊L ^ κ⌋₊ ^ k := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((b+1)/(κ/2))
  have hk' : b+1 ≤ κ/2 * k := by
    have := (div_lt_iff₀ (by positivity : 0 < κ/2)).mp hk; linarith
  have hk0 : 0 < (k : ℝ) := lt_trans (by positivity) hk
  refine ⟨k, by exact_mod_cast hk0, ?_⟩
  filter_upwards [eventually_ge_atTop (max 2 (c+1)),
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < κ/2)).eventually (eventually_ge_atTop 2)]
    with L hL hs
  have hL2 : 2 ≤ L := (le_max_left _ _).trans hL
  have hLc : c+1 ≤ L := (le_max_right _ _).trans hL
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hLb := Real.one_le_rpow hL1 hb
  have hsq : L^(κ/2) * L^(κ/2) = L^κ := by rw [← Real.rpow_add hL0]; congr 1; ring
  have hf := Nat.lt_floor_add_one (L^κ)
  have hfloor : L^(κ/2) ≤ (⌊L^κ⌋₊ : ℝ) := by
    change 2 ≤ L^(κ/2) at hs
    nlinarith [hsq, sq_nonneg (L^(κ/2)-2)]
  have hceil := Nat.ceil_lt_add_one (mul_nonneg hc (Real.rpow_nonneg hL0.le b))
  have hineq : (⌈c*L^b⌉₊ : ℝ) ≤ (⌊L^κ⌋₊ : ℝ)^k := calc
    _ ≤ (c+1)*L^b := by linarith
    _ ≤ L*L^b := mul_le_mul_of_nonneg_right hLc (by positivity)
    _ = L^(b+1) := by rw [Real.rpow_add hL0, Real.rpow_one, mul_comm]
    _ ≤ L^(κ/2 * k) := Real.rpow_le_rpow_of_exponent_le hL1 hk'
    _ = (L^(κ/2))^k := by rw [Real.rpow_mul hL0.le, Real.rpow_natCast]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hfloor _
  exact_mod_cast hineq

/-- Uniform relative truncation of the frozen singular series, including
tuples for which an early local factor vanishes. Taking c = 4^k and the
height exponent of the multiplier set covers its entire defining range. -/
theorem uniform_euler_truncation (r : ℕ) {N : ℤ} (hN : N ≠ 0)
    (c b κ : ℝ) (hc : 0 ≤ c) (hb : 0 ≤ b) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∀ a : Fin r → ℕ,
      Function.Injective a → (∀ i, 0 < a i ∧ a i ≤ ⌈c*L^b⌉₊) →
      let prefixVal := ∏ p ∈ range (⌊L ^ κ⌋₊ + 1), tupleFactor N a p
      |(∏' p, tupleFactor N a p) - prefixVal| ≤ C / L^κ * |prefixVal| := by
  obtain ⟨k,hk,height⟩ := polylog_height c b κ hc hb hκ
  let K := k * (1+r+r*r)
  let A := (2 : ℝ)^(r+1) * (((r : ℝ)+1)^2 + r*K)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨4*A, by positivity, ?_⟩
  filter_upwards [height, (tendsto_rpow_atTop hκ).eventually
    (eventually_ge_atTop (max (max 4 ((N.natAbs : ℝ)+1)) (A+1)))] with L hsize hL
  intro a hi ha pref
  let w := ⌊L^κ⌋₊
  have hlt := Nat.lt_floor_add_one (L^κ)
  change max (max 4 ((N.natAbs : ℝ)+1)) (A+1) ≤ L^κ at hL
  have h₄ : 4 ≤ L^κ := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hn : (N.natAbs : ℝ)+1 ≤ L^κ := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hAw : A+1 ≤ L^κ := (le_max_right _ _).trans hL
  have hw : 1 < w := by dsimp [w]; exact Nat.lt_of_lt_of_le (by decide : 1 < 4) (Nat.le_floor h₄)
  have hNw : N.natAbs ≤ w := Nat.le_floor (by linarith)
  have hwk : w ≤ w^k := by simpa using (Nat.pow_le_pow_right (by omega : 0 < w) hk)
  have hd := discriminant_le (le_trans (by omega : 1 ≤ w) hwk) (hNw.trans hwk)
    (fun i => (ha i).2.trans hsize)
  rw [← pow_mul] at hd
  let headF := fun p : ℕ => if p ≤ w then tupleFactor N a p else 1
  let tailF := fun p : ℕ => if w < p then tupleFactor N a p else 1
  have hhead : HasProd headF pref := by
    have hprod : HasProd headF (∏ p ∈ range (w+1), headF p) :=
      hasProd_prod_of_ne_finset_one (fun p hp => by
        have : ¬p ≤ w := fun h => hp (mem_range.mpr (by omega))
        simp [headF,this])
    convert hprod using 1
    exact prod_congr rfl fun p hp => by simp [headF,Nat.lt_succ_iff.mp (mem_range.mp hp)]
  obtain ⟨ht,herr⟩ := tuple_euler_tail (K := K) hw hN hNw (fun i => (ha i).1) hi hd
  have heq : (∏' p, tupleFactor N a p) = pref * ∏' p, tailF p := by
    convert (hhead.mul ht.hasProd).tprod_eq using 1
    apply tprod_congr
    intro p
    by_cases h : p ≤ w <;> simp [headF,h, show (w < p) ↔ ¬p ≤ w by omega]
  have hw0 : 0 < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hwA : A ≤ w := by change A ≤ (⌊L^κ⌋₊ : ℝ); linarith
  have hsmall : |A / w| ≤ 1 := by rw [abs_of_nonneg (by positivity), div_le_one hw0]; exact hwA
  have hdiff := (le_abs_self _).trans (Real.abs_exp_sub_one_le hsmall)
  rw [abs_of_nonneg (div_nonneg hA.le hw0.le)] at hdiff
  change |(∏' p, tailF p) - 1| ≤ Real.exp (A/w) - 1 at herr
  rw [heq, ← mul_sub_one, abs_mul, mul_comm]
  apply mul_le_mul_of_nonneg_right ((herr.trans hdiff).trans ?_) (abs_nonneg _)
  have hpos : 0 < L^κ := by linarith
  rw [mul_div_assoc', div_le_div_iff₀ hw0 hpos]
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw.le
  have hxw : L^κ ≤ 2*w := by change L^κ ≤ 2*(⌊L^κ⌋₊ : ℝ); dsimp [w] at hw1; linarith
  nlinarith [mul_le_mul_of_nonneg_left hxw hA.le]

/-- The same Euler-tail bound at every finite upper cutoff. -/
theorem uniform_euler_band (r : ℕ) {N : ℤ} (hN : N ≠ 0)
    (c b κ : ℝ) (hc : 0 ≤ c) (hb : 0 ≤ b) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∀ a : Fin r → ℕ,
      Function.Injective a → (∀ i, 0 < a i ∧ a i ≤ ⌈c*L^b⌉₊) →
      ∀ M : ℕ, |(∏ p ∈ range M, if ⌊L^κ⌋₊ < p then tupleFactor N a p else 1) - 1| ≤ C/L^κ := by
  obtain ⟨k,hk,height⟩ := polylog_height c b κ hc hb hκ
  let K := k * (1+r+r*r)
  let A := (2 : ℝ)^(r+1) * (((r : ℝ)+1)^2 + r*K)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨4*A, by positivity, ?_⟩
  filter_upwards [height, (tendsto_rpow_atTop hκ).eventually
    (eventually_ge_atTop (max (max 4 ((N.natAbs : ℝ)+1)) (A+1)))] with L hsize hL
  intro a hi ha M
  let w := ⌊L^κ⌋₊
  have hlt := Nat.lt_floor_add_one (L^κ)
  change max (max 4 ((N.natAbs : ℝ)+1)) (A+1) ≤ L^κ at hL
  have h₄ : 4 ≤ L^κ := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hn : (N.natAbs : ℝ)+1 ≤ L^κ := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hAw : A+1 ≤ L^κ := (le_max_right _ _).trans hL
  have hw : 1 < w := by dsimp [w]; exact Nat.lt_of_lt_of_le (by decide : 1 < 4) (Nat.le_floor h₄)
  have hNw : N.natAbs ≤ w := Nat.le_floor (by linarith)
  have hwk : w ≤ w^k := by simpa using (Nat.pow_le_pow_right (by omega : 0 < w) hk)
  have hd := discriminant_le (le_trans (by omega : 1 ≤ w) hwk) (hNw.trans hwk)
    (fun i => (ha i).2.trans hsize)
  rw [← pow_mul] at hd
  have herr := (tuple_euler_tail_with_prefixes (K := K) hw hN hNw (fun i => (ha i).1) hi hd).2 M
  have hw0 : 0 < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hwA : A ≤ w := by change A ≤ (⌊L^κ⌋₊ : ℝ); linarith
  have hsmall : |A / w| ≤ 1 := by rw [abs_of_nonneg (by positivity), div_le_one hw0]; exact hwA
  have hdiff := (le_abs_self _).trans (Real.abs_exp_sub_one_le hsmall)
  rw [abs_of_nonneg (div_nonneg hA.le hw0.le)] at hdiff
  apply (herr.trans hdiff).trans
  have hpos : 0 < L^κ := by linarith
  rw [mul_div_assoc', div_le_div_iff₀ hw0 hpos]
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw.le
  have hxw : L^κ ≤ 2*w := by change L^κ ≤ 2*(⌊L^κ⌋₊ : ℝ); dsimp [w] at hw1; linarith
  nlinarith [mul_le_mul_of_nonneg_left hxw hA.le]

end KcShiftTuple
