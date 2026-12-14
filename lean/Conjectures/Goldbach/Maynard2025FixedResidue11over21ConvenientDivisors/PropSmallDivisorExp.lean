import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PropSmallDivisorExpPart1
open scoped BigOperators
open Real
namespace Conjectures.Goldbach.Maynard11over21
section PropSmallDivisorExp
lemma small_divisor_offdiag_gcd_sum
    {U V N T_div : ℝ} {d H₂ : ℕ} {a' : ℤ}
    (ha' : a' ≠ 0) (hU : (1 : ℝ) / 2 ≤ U) (hV : (1 : ℝ) / 2 ≤ V) (hN : 1 ≤ N)
    (hd : 1 ≤ d) (hH₂ : 1 ≤ H₂) (hT1 : 1 ≤ T_div)
    (hT : ∀ m : ℕ, 1 ≤ m →
      (m : ℝ) ≤ max (32 * (a'.natAbs : ℝ) * (H₂ : ℝ) * V * N ^ 3) (32 * U * V ^ 2 * N ^ 2) →
      (m.divisors.card : ℝ) ≤ T_div) :
    let Pset := ((dyadicIoc V ×ˢ dyadicIoc N) ×ˢ (dyadicIoc N ×ˢ Finset.Icc 1 H₂)).filter
      (fun p => Nat.Coprime p.1.2 p.2.1 ∧ Nat.Coprime d p.1.1 ∧ Nat.Coprime d p.1.2 ∧
        Nat.Coprime p.2.1 (d * p.1.1) ∧ (d : ℤ) ∣ ((p.1.2 : ℤ) - (p.2.1 : ℤ)) ∧ p.1.2 ≠ p.2.1)
    let Cu : ((ℕ × ℕ) × (ℕ × ℕ)) → ((ℕ × ℕ) × (ℕ × ℕ)) → ℤ := fun p q =>
      a' * ((p.2.2 : ℤ) * ((p.1.2 : ℤ) - (p.2.1 : ℤ)) * (q.2.1 : ℤ) * (q.1.1 : ℤ) * (q.1.2 : ℤ) -
        (q.2.2 : ℤ) * ((q.1.2 : ℤ) - (q.2.1 : ℤ)) * (p.2.1 : ℤ) * (p.1.1 : ℤ) * (p.1.2 : ℤ))
    let gBound : ℕ → ((ℕ × ℕ) × (ℕ × ℕ)) → ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ := fun u p q =>
      Nat.gcd (Cu p q).natAbs u *
      Nat.gcd (a'.natAbs * p.2.2 * ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs * (q.1.1 * q.1.2)) (p.1.1 * p.1.2) *
      Nat.gcd (a'.natAbs * q.2.2 * ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs * (p.1.1 * p.1.2)) (q.1.1 * q.1.2)
    ∑ u ∈ dyadicIoc U, ∑ p ∈ Pset, ∑ q ∈ Pset,
      (if Cu p q ≠ 0 then
        ((u * p.1.1 * q.1.1 * p.1.2 * q.1.2).divisors.card : ℝ) *
        Real.sqrt ((gBound u p q : ℝ) * ((u * p.1.1 * q.1.1 * p.1.2 * q.1.2 : ℕ) : ℝ))
      else 0) ≤
      3072 * (a'.natAbs : ℝ) * U ^ ((3 : ℝ) / 2) * V ^ 3 * N ^ 5 * (H₂ : ℝ) ^ 2 / (d : ℝ) ^ 2 *
        (1 + Real.log (4 * V * N)) * T_div ^ 8 := by
  dsimp only
  set Pset := ((dyadicIoc V ×ˢ dyadicIoc N) ×ˢ (dyadicIoc N ×ˢ Finset.Icc 1 H₂)).filter
    (fun p => Nat.Coprime p.1.2 p.2.1 ∧ Nat.Coprime d p.1.1 ∧ Nat.Coprime d p.1.2 ∧
      Nat.Coprime p.2.1 (d * p.1.1) ∧ (d : ℤ) ∣ ((p.1.2 : ℤ) - (p.2.1 : ℤ)) ∧ p.1.2 ≠ p.2.1)
  let Cu : ((ℕ × ℕ) × (ℕ × ℕ)) → ((ℕ × ℕ) × (ℕ × ℕ)) → ℤ := fun p q =>
    a' * ((p.2.2 : ℤ) * ((p.1.2 : ℤ) - (p.2.1 : ℤ)) * (q.2.1 : ℤ) * (q.1.1 : ℤ) * (q.1.2 : ℤ) -
      (q.2.2 : ℤ) * ((q.1.2 : ℤ) - (q.2.1 : ℤ)) * (p.2.1 : ℤ) * (p.1.1 : ℤ) * (p.1.2 : ℤ))
  let gBound : ℕ → ((ℕ × ℕ) × (ℕ × ℕ)) → ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ := fun u p q =>
    Nat.gcd (Cu p q).natAbs u *
    Nat.gcd (a'.natAbs * p.2.2 * ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs * (q.1.1 * q.1.2)) (p.1.1 * p.1.2) *
    Nat.gcd (a'.natAbs * q.2.2 * ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs * (p.1.1 * p.1.2)) (q.1.1 * q.1.2)
  have hU_pos : 0 < U := by linarith
  have hV_pos : 0 < V := by linarith
  have hN_pos : 0 < N := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hT_nn : 0 ≤ T_div := by linarith

  have hpt : ∀ u ∈ dyadicIoc U, ∀ p ∈ Pset, ∀ q ∈ Pset,
      (if Cu p q ≠ 0 then
        ((u * p.1.1 * q.1.1 * p.1.2 * q.1.2).divisors.card : ℝ) *
        Real.sqrt ((gBound u p q : ℝ) * ((u * p.1.1 * q.1.1 * p.1.2 * q.1.2 : ℕ) : ℝ))
      else 0) ≤
      (6 * Real.sqrt U * V * N * T_div * (a'.natAbs : ℝ)) *
        ((Nat.gcd (p.1.1 * p.1.2) (q.1.1 * q.1.2) : ℝ) *
          (Nat.gcd ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs p.1.1 : ℝ) *
          (Nat.gcd ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs q.1.1 : ℝ) *
          (Nat.gcd p.2.2 (p.1.1 * p.1.2) : ℝ) *
          (Nat.gcd q.2.2 (q.1.1 * q.1.2) : ℝ) *
          (if Cu p q ≠ 0 then (Nat.gcd (Cu p q).natAbs u : ℝ) else 0)) := by
    intro u hu p hp q hq
    by_cases hCu : Cu p q ≠ 0
    · rw [ite_eq_left hCu, ite_eq_left hCu]
      obtain ⟨hp_box, hcop_p, _, _, _, _, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hq_box, hcop_q, _, _, _, _, _⟩ := Finset.mem_filter.mp hq
      obtain ⟨hp1, _⟩ := Finset.mem_product.mp hp_box
      obtain ⟨hq1, _⟩ := Finset.mem_product.mp hq_box
      obtain ⟨hpv, hpn₁⟩ := Finset.mem_product.mp hp1
      obtain ⟨hqv, hqn₁⟩ := Finset.mem_product.mp hq1
      have hu1 : 1 ≤ u := by have := (Finset.mem_Ioc.mp hu).1; omega
      have hpv1 : 1 ≤ p.1.1 := by have := (Finset.mem_Ioc.mp hpv).1; omega
      have hqv1 : 1 ≤ q.1.1 := by have := (Finset.mem_Ioc.mp hqv).1; omega
      have hpn₁1 : 1 ≤ p.1.2 := by have := (Finset.mem_Ioc.mp hpn₁).1; omega
      have hqn₁1 : 1 ≤ q.1.2 := by have := (Finset.mem_Ioc.mp hqn₁).1; omega
      have hD_pos : 1 ≤ u * p.1.1 * q.1.1 * p.1.2 * q.1.2 := by
        have h1 : 1 ≤ u * p.1.1 := by nlinarith
        have h2 : 1 ≤ u * p.1.1 * q.1.1 := by nlinarith
        have h3 : 1 ≤ u * p.1.1 * q.1.1 * p.1.2 := by nlinarith
        nlinarith
      have hD_le : ((u * p.1.1 * q.1.1 * p.1.2 * q.1.2 : ℕ) : ℝ) ≤ 32 * U * V ^ 2 * N ^ 2 := by
        push_cast
        have hu_le : (u : ℝ) ≤ 2 * U := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hu).2).trans (Nat.floor_le (by positivity))
        have hpv_le : (p.1.1 : ℝ) ≤ 2 * V := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hpv).2).trans (Nat.floor_le (by positivity))
        have hqv_le : (q.1.1 : ℝ) ≤ 2 * V := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hqv).2).trans (Nat.floor_le (by positivity))
        have hpn_le : (p.1.2 : ℝ) ≤ 2 * N := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hpn₁).2).trans (Nat.floor_le (by positivity))
        have hqn_le : (q.1.2 : ℝ) ≤ 2 * N := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hqn₁).2).trans (Nat.floor_le (by positivity))
        have h1 := mul_le_mul hu_le hpv_le (Nat.cast_nonneg _) (by positivity)
        have h2 := mul_le_mul h1 hqv_le (Nat.cast_nonneg _) (by positivity)
        have h3 := mul_le_mul h2 hpn_le (Nat.cast_nonneg _) (by positivity)
        have h4 := mul_le_mul h3 hqn_le (Nat.cast_nonneg _) (by positivity)
        linarith
      have hτD : ((u * p.1.1 * q.1.1 * p.1.2 * q.1.2).divisors.card : ℝ) ≤ T_div :=
        hT _ hD_pos (hD_le.trans (le_max_right _ _))
      have hsqrtD : Real.sqrt ((u * p.1.1 * q.1.1 * p.1.2 * q.1.2 : ℕ) : ℝ) ≤ 6 * Real.sqrt U * V * N := by
        have h1 : ((u * p.1.1 * q.1.1 * p.1.2 * q.1.2 : ℕ) : ℝ) ≤ (6 * Real.sqrt U * V * N) ^ 2 := by
          have hsq : (6 * Real.sqrt U * V * N) ^ 2 = 36 * U * V ^ 2 * N ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hU_pos.le]; ring
          linarith
        exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))

      have hcop_diff : ∀ {n₁ n₂ : ℕ}, Nat.Coprime n₁ n₂ → Nat.Coprime ((n₁ : ℤ) - (n₂ : ℤ)).natAbs n₁ := by
        intro n₁ n₂ hcop
        rw [Nat.coprime_iff_gcd_eq_one]
        have hd1 : Nat.gcd ((n₁ : ℤ) - (n₂ : ℤ)).natAbs n₁ ∣ Nat.gcd n₁ n₂ := by
          refine Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ?_
          have h1 : (Nat.gcd ((n₁ : ℤ) - (n₂ : ℤ)).natAbs n₁ : ℤ) ∣ (n₁ : ℤ) - (n₂ : ℤ) :=
            Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
          have h2 : (Nat.gcd ((n₁ : ℤ) - (n₂ : ℤ)).natAbs n₁ : ℤ) ∣ (n₁ : ℤ) :=
            Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
          have hsub : (Nat.gcd ((n₁ : ℤ) - (n₂ : ℤ)).natAbs n₁ : ℤ) ∣ (n₁ : ℤ) - ((n₁ : ℤ) - (n₂ : ℤ)) :=
            dvd_sub h2 h1
          exact Int.natCast_dvd_natCast.mp (by simpa only [sub_sub_cancel] using hsub)
        rw [hcop.gcd_eq_one] at hd1; exact Nat.dvd_one.mp hd1
      have hg1_le : Nat.gcd (a'.natAbs * p.2.2 * ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs * (q.1.1 * q.1.2)) (p.1.1 * p.1.2) ≤
          a'.natAbs * Nat.gcd p.2.2 (p.1.1 * p.1.2) *
            Nat.gcd ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs p.1.1 * Nat.gcd (p.1.1 * p.1.2) (q.1.1 * q.1.2) := by
        have h1 := gcd_mul_left_le (a'.natAbs * p.2.2 * ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs) (q.1.1 * q.1.2) (p.1.1 * p.1.2)
        have h2 := gcd_mul_left_le (a'.natAbs * p.2.2) ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs (p.1.1 * p.1.2)
        have h3 := gcd_mul_left_le a'.natAbs p.2.2 (p.1.1 * p.1.2)
        have ha_le : Nat.gcd a'.natAbs (p.1.1 * p.1.2) ≤ a'.natAbs :=
          Nat.le_of_dvd (Int.natAbs_pos.mpr ha') (Nat.gcd_dvd_left _ _)
        have hcancel : Nat.gcd ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs (p.1.1 * p.1.2) =
            Nat.gcd ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs p.1.1 :=
          (hcop_diff hcop_p).symm.gcd_mul_right_cancel_right p.1.1
        rw [Nat.gcd_comm (q.1.1 * q.1.2) (p.1.1 * p.1.2)] at h1
        rw [hcancel] at h2
        have h12 : Nat.gcd (a'.natAbs * p.2.2 * ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs) (p.1.1 * p.1.2) ≤
            a'.natAbs * Nat.gcd p.2.2 (p.1.1 * p.1.2) * Nat.gcd ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs p.1.1 :=
          h2.trans (Nat.mul_le_mul_right _ (h3.trans (Nat.mul_le_mul_right _ ha_le)))
        exact h1.trans (Nat.mul_le_mul_right _ h12)
      have hg2_le : Nat.gcd (a'.natAbs * q.2.2 * ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs * (p.1.1 * p.1.2)) (q.1.1 * q.1.2) ≤
          a'.natAbs * Nat.gcd q.2.2 (q.1.1 * q.1.2) *
            Nat.gcd ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs q.1.1 * Nat.gcd (p.1.1 * p.1.2) (q.1.1 * q.1.2) := by
        have h1 := gcd_mul_left_le (a'.natAbs * q.2.2 * ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs) (p.1.1 * p.1.2) (q.1.1 * q.1.2)
        have h2 := gcd_mul_left_le (a'.natAbs * q.2.2) ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs (q.1.1 * q.1.2)
        have h3 := gcd_mul_left_le a'.natAbs q.2.2 (q.1.1 * q.1.2)
        have ha_le : Nat.gcd a'.natAbs (q.1.1 * q.1.2) ≤ a'.natAbs :=
          Nat.le_of_dvd (Int.natAbs_pos.mpr ha') (Nat.gcd_dvd_left _ _)
        have hcancel : Nat.gcd ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs (q.1.1 * q.1.2) =
            Nat.gcd ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs q.1.1 :=
          (hcop_diff hcop_q).symm.gcd_mul_right_cancel_right q.1.1
        rw [hcancel] at h2
        have h12 : Nat.gcd (a'.natAbs * q.2.2 * ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs) (q.1.1 * q.1.2) ≤
            a'.natAbs * Nat.gcd q.2.2 (q.1.1 * q.1.2) * Nat.gcd ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs q.1.1 :=
          h2.trans (Nat.mul_le_mul_right _ (h3.trans (Nat.mul_le_mul_right _ ha_le)))
        exact h1.trans (Nat.mul_le_mul_right _ h12)

      have hsqrt_g : Real.sqrt (gBound u p q : ℝ) ≤
          (a'.natAbs : ℝ) * (Nat.gcd (p.1.1 * p.1.2) (q.1.1 * q.1.2) : ℝ) *
          (Nat.gcd ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs p.1.1 : ℝ) *
          (Nat.gcd ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs q.1.1 : ℝ) *
          (Nat.gcd p.2.2 (p.1.1 * p.1.2) : ℝ) *
          (Nat.gcd q.2.2 (q.1.1 * q.1.2) : ℝ) *
          (Nat.gcd (Cu p q).natAbs u : ℝ) := by
        have hg_prod : gBound u p q ≤
            (a'.natAbs * Nat.gcd (p.1.1 * p.1.2) (q.1.1 * q.1.2)) ^ 2 *
            (Nat.gcd (Cu p q).natAbs u *
              Nat.gcd p.2.2 (p.1.1 * p.1.2) * Nat.gcd q.2.2 (q.1.1 * q.1.2) *
              Nat.gcd ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs p.1.1 *
              Nat.gcd ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs q.1.1) := by
          dsimp only [gBound]
          have h12 := Nat.mul_le_mul hg1_le hg2_le
          have h012 := Nat.mul_le_mul_left (Nat.gcd (Cu p q).natAbs u) h12
          calc Nat.gcd (Cu p q).natAbs u * _ * _
              = Nat.gcd (Cu p q).natAbs u * (_ * _) := by ring
            _ ≤ Nat.gcd (Cu p q).natAbs u * (_ * _) := h012
            _ = _ := by ring
        set K_lin : ℕ := Nat.gcd (Cu p q).natAbs u *
          Nat.gcd p.2.2 (p.1.1 * p.1.2) * Nat.gcd q.2.2 (q.1.1 * q.1.2) *
          Nat.gcd ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs p.1.1 *
          Nat.gcd ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs q.1.1
        have hK_sq : K_lin ≤ K_lin ^ 2 := by rw [sq]; exact Nat.le_mul_self K_lin
        have htot : (gBound u p q : ℝ) ≤
            (((a'.natAbs * Nat.gcd (p.1.1 * p.1.2) (q.1.1 * q.1.2) : ℕ) : ℝ) * (K_lin : ℝ)) ^ 2 := by
          have hnat : gBound u p q ≤ (a'.natAbs * Nat.gcd (p.1.1 * p.1.2) (q.1.1 * q.1.2) * K_lin) ^ 2 := by
            rw [mul_pow]; exact hg_prod.trans (Nat.mul_le_mul_left _ hK_sq)
          have hR : (gBound u p q : ℝ) ≤ ((a'.natAbs * Nat.gcd (p.1.1 * p.1.2) (q.1.1 * q.1.2) * K_lin : ℕ) : ℝ) ^ 2 := by
            exact_mod_cast hnat
          simpa [Nat.cast_mul] using hR
        refine (Real.sqrt_le_sqrt htot).trans ?_
        rw [Real.sqrt_sq (by positivity)]
        dsimp only [K_lin]; push_cast; ring_nf; exact le_rfl
      rw [Real.sqrt_mul (Nat.cast_nonneg _)]
      have hmul_sqrt := mul_le_mul hsqrt_g hsqrtD (Real.sqrt_nonneg _) (by positivity)
      have hmul_all := mul_le_mul hτD hmul_sqrt (by positivity) hT_nn
      exact hmul_all.trans_eq (by ring)
    · rw [ite_eq_right hCu, ite_eq_right hCu]; ring_nf; exact le_rfl
  refine (Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq =>
    hpt u hu p hp q hq).trans ?_

  have hswap : ∑ u ∈ dyadicIoc U, ∑ p ∈ Pset, ∑ q ∈ Pset,
        (6 * Real.sqrt U * V * N * T_div * (a'.natAbs : ℝ)) *
          ((Nat.gcd (p.1.1 * p.1.2) (q.1.1 * q.1.2) : ℝ) *
            (Nat.gcd ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs p.1.1 : ℝ) *
            (Nat.gcd ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs q.1.1 : ℝ) *
            (Nat.gcd p.2.2 (p.1.1 * p.1.2) : ℝ) *
            (Nat.gcd q.2.2 (q.1.1 * q.1.2) : ℝ) *
            (if Cu p q ≠ 0 then (Nat.gcd (Cu p q).natAbs u : ℝ) else 0)) =
      (6 * Real.sqrt U * V * N * T_div * (a'.natAbs : ℝ)) *
        ∑ p ∈ Pset, ∑ q ∈ Pset,
          ((Nat.gcd (p.1.1 * p.1.2) (q.1.1 * q.1.2) : ℝ) *
            (Nat.gcd ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs p.1.1 : ℝ) *
            (Nat.gcd ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs q.1.1 : ℝ) *
            (Nat.gcd p.2.2 (p.1.1 * p.1.2) : ℝ) *
            (Nat.gcd q.2.2 (q.1.1 * q.1.2) : ℝ)) *
          ∑ u ∈ dyadicIoc U, (if Cu p q ≠ 0 then (Nat.gcd (Cu p q).natAbs u : ℝ) else 0) := by
    rw [Finset.mul_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.mul_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro q _
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [hswap]

  have hu_sum_le : ∀ p ∈ Pset, ∀ q ∈ Pset,
      ∑ u ∈ dyadicIoc U, (if Cu p q ≠ 0 then (Nat.gcd (Cu p q).natAbs u : ℝ) else 0) ≤
        2 * U * T_div := by
    intro p hp q hq
    by_cases hCu : Cu p q ≠ 0
    · simp_rw [ite_eq_left hCu]
      have hCu_pos : 1 ≤ (Cu p q).natAbs := Int.natAbs_pos.mpr hCu
      have hCu_le : ((Cu p q).natAbs : ℝ) ≤
          max (32 * (a'.natAbs : ℝ) * (H₂ : ℝ) * V * N ^ 3) (32 * U * V ^ 2 * N ^ 2) := by
        refine le_trans ?_ (le_max_left _ _)
        have hp_box := (Finset.mem_filter.mp hp).1
        have hq_box := (Finset.mem_filter.mp hq).1
        have hterm : ∀ r ∈ Pset,
            |(r.2.2 : ℝ) * ((r.1.2 : ℝ) - (r.2.1 : ℝ))| ≤ 2 * (H₂ : ℝ) * N ∧
            (r.2.1 : ℝ) * (r.1.1 : ℝ) * (r.1.2 : ℝ) ≤ 8 * V * N ^ 2 := by
          intro r hr
          obtain ⟨hr1, hr2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hr).1
          obtain ⟨hrv, hrn₁⟩ := Finset.mem_product.mp hr1
          obtain ⟨hrn₂, hrh⟩ := Finset.mem_product.mp hr2
          have hv_le : (r.1.1 : ℝ) ≤ 2 * V := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hrv).2).trans (Nat.floor_le (by positivity))
          have hn₁_le : (r.1.2 : ℝ) ≤ 2 * N := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hrn₁).2).trans (Nat.floor_le (by positivity))
          have hn₂_le : (r.2.1 : ℝ) ≤ 2 * N := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hrn₂).2).trans (Nat.floor_le (by positivity))
          have hh_le : (r.2.2 : ℝ) ≤ (H₂ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hrh).2
          constructor
          · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            have hd_le : |(r.1.2 : ℝ) - (r.2.1 : ℝ)| ≤ 2 * N := by
              rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) r.1.2, Nat.cast_nonneg (α := ℝ) r.2.1]
            have hm := mul_le_mul hh_le hd_le (abs_nonneg _) (Nat.cast_nonneg _)
            linarith
          · have h12 := mul_le_mul hn₂_le hv_le (Nat.cast_nonneg _) (by positivity)
            have h123 := mul_le_mul h12 hn₁_le (Nat.cast_nonneg _) (by positivity)
            linarith
        have htp := hterm p hp
        have htq := hterm q hq
        have hcast : ((Cu p q).natAbs : ℝ) = |(Cu p q : ℝ)| := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [hcast]
        dsimp only [Cu]; push_cast
        rw [abs_mul]
        have ha_eq : |(a' : ℝ)| = (a'.natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [ha_eq]
        have hsub : |(p.2.2 : ℝ) * ((p.1.2 : ℝ) - (p.2.1 : ℝ)) * (q.2.1 : ℝ) * (q.1.1 : ℝ) * (q.1.2 : ℝ) -
            (q.2.2 : ℝ) * ((q.1.2 : ℝ) - (q.2.1 : ℝ)) * (p.2.1 : ℝ) * (p.1.1 : ℝ) * (p.1.2 : ℝ)| ≤
            32 * (H₂ : ℝ) * V * N ^ 3 := by
          refine (abs_sub _ _).trans ?_
          have hA : |(p.2.2 : ℝ) * ((p.1.2 : ℝ) - (p.2.1 : ℝ)) * (q.2.1 : ℝ) * (q.1.1 : ℝ) * (q.1.2 : ℝ)| ≤
              16 * (H₂ : ℝ) * V * N ^ 3 := by
            have heq : (p.2.2 : ℝ) * ((p.1.2 : ℝ) - (p.2.1 : ℝ)) * (q.2.1 : ℝ) * (q.1.1 : ℝ) * (q.1.2 : ℝ) =
                ((p.2.2 : ℝ) * ((p.1.2 : ℝ) - (p.2.1 : ℝ))) * ((q.2.1 : ℝ) * (q.1.1 : ℝ) * (q.1.2 : ℝ)) := by ring
            rw [heq, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (q.2.1 : ℝ) * (q.1.1 : ℝ) * (q.1.2 : ℝ) by positivity)]
            have hm := mul_le_mul htp.1 htq.2 (by positivity) (by positivity)
            linarith
          have hB : |(q.2.2 : ℝ) * ((q.1.2 : ℝ) - (q.2.1 : ℝ)) * (p.2.1 : ℝ) * (p.1.1 : ℝ) * (p.1.2 : ℝ)| ≤
              16 * (H₂ : ℝ) * V * N ^ 3 := by
            have heq : (q.2.2 : ℝ) * ((q.1.2 : ℝ) - (q.2.1 : ℝ)) * (p.2.1 : ℝ) * (p.1.1 : ℝ) * (p.1.2 : ℝ) =
                ((q.2.2 : ℝ) * ((q.1.2 : ℝ) - (q.2.1 : ℝ))) * ((p.2.1 : ℝ) * (p.1.1 : ℝ) * (p.1.2 : ℝ)) := by ring
            rw [heq, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (p.2.1 : ℝ) * (p.1.1 : ℝ) * (p.1.2 : ℝ) by positivity)]
            have hm := mul_le_mul htq.1 htp.2 (by positivity) (by positivity)
            linarith
          linarith
        calc (a'.natAbs : ℝ) * |_| ≤ (a'.natAbs : ℝ) * (32 * (H₂ : ℝ) * V * N ^ 3) :=
              mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)
          _ = 32 * (a'.natAbs : ℝ) * (H₂ : ℝ) * V * N ^ 3 := by ring
      have hcomm : ∑ u ∈ dyadicIoc U, (Nat.gcd (Cu p q).natAbs u : ℝ) =
          ∑ u ∈ dyadicIoc U, (Nat.gcd u (Cu p q).natAbs : ℝ) :=
        Finset.sum_congr rfl fun u _ => by rw [Nat.gcd_comm]
      rw [hcomm]
      exact (sum_dyadicIoc_gcd_le hU_pos.le hCu_pos).trans
        (mul_le_mul_of_nonneg_left (hT _ hCu_pos hCu_le) (by positivity))
    · simp_rw [ite_eq_right hCu]; simp; positivity

  have hstep2 : ∑ p ∈ Pset, ∑ q ∈ Pset,
        ((Nat.gcd (p.1.1 * p.1.2) (q.1.1 * q.1.2) : ℝ) *
          (Nat.gcd ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs p.1.1 : ℝ) *
          (Nat.gcd ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs q.1.1 : ℝ) *
          (Nat.gcd p.2.2 (p.1.1 * p.1.2) : ℝ) *
          (Nat.gcd q.2.2 (q.1.1 * q.1.2) : ℝ)) *
        ∑ u ∈ dyadicIoc U, (if Cu p q ≠ 0 then (Nat.gcd (Cu p q).natAbs u : ℝ) else 0) ≤
      (2 * U * T_div) *
        ((4 * N / (d : ℝ)) * (H₂ : ℝ) * T_div ^ 2) ^ 2 *
        ((4 * V * N) ^ 2 * (1 + Real.log (4 * V * N)) * T_div ^ 2) := by
    have hpull_u : ∑ p ∈ Pset, ∑ q ∈ Pset,
          ((Nat.gcd (p.1.1 * p.1.2) (q.1.1 * q.1.2) : ℝ) *
            (Nat.gcd ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs p.1.1 : ℝ) *
            (Nat.gcd ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs q.1.1 : ℝ) *
            (Nat.gcd p.2.2 (p.1.1 * p.1.2) : ℝ) *
            (Nat.gcd q.2.2 (q.1.1 * q.1.2) : ℝ)) *
          ∑ u ∈ dyadicIoc U, (if Cu p q ≠ 0 then (Nat.gcd (Cu p q).natAbs u : ℝ) else 0) ≤
        (2 * U * T_div) * ∑ p ∈ Pset, ∑ q ∈ Pset,
          (Nat.gcd (p.1.1 * p.1.2) (q.1.1 * q.1.2) : ℝ) *
          ((Nat.gcd ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs p.1.1 : ℝ) * (Nat.gcd p.2.2 (p.1.1 * p.1.2) : ℝ)) *
          ((Nat.gcd ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs q.1.1 : ℝ) * (Nat.gcd q.2.2 (q.1.1 * q.1.2) : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_
      set coeff : ℝ := (Nat.gcd (p.1.1 * p.1.2) (q.1.1 * q.1.2) : ℝ) *
        (Nat.gcd ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs p.1.1 : ℝ) *
        (Nat.gcd ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs q.1.1 : ℝ) *
        (Nat.gcd p.2.2 (p.1.1 * p.1.2) : ℝ) *
        (Nat.gcd q.2.2 (q.1.1 * q.1.2) : ℝ)
      have h1 : coeff * ∑ u ∈ dyadicIoc U, (if Cu p q ≠ 0 then (Nat.gcd (Cu p q).natAbs u : ℝ) else 0) ≤
          coeff * (2 * U * T_div) :=
        mul_le_mul_of_nonneg_left (hu_sum_le p hp q hq) (by dsimp only [coeff]; positivity)
      exact h1.trans_eq (by dsimp only [coeff]; ring)
    refine hpull_u.trans ?_
    rw [mul_assoc (2 * U * T_div)]
    refine mul_le_mul_of_nonneg_left ?_ (show (0 : ℝ) ≤ 2 * U * T_div by positivity)

    set Qset := ((dyadicIoc V ×ˢ dyadicIoc N) ×ˢ (dyadicIoc N ×ˢ Finset.Icc 1 H₂)).filter
      (fun p => Nat.Coprime d p.1.1 ∧ (d : ℤ) ∣ ((p.1.2 : ℤ) - (p.2.1 : ℤ)) ∧ p.1.2 ≠ p.2.1)
    have hPQ : Pset ⊆ Qset := fun p hp => by
      obtain ⟨hbox, _, hdv, _, _, hdvd, hne⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hbox, hdv, hdvd, hne⟩
    have hsub_le : (∑ p ∈ Pset, ∑ q ∈ Pset,
          (Nat.gcd (p.1.1 * p.1.2) (q.1.1 * q.1.2) : ℝ) *
          ((Nat.gcd ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs p.1.1 : ℝ) * (Nat.gcd p.2.2 (p.1.1 * p.1.2) : ℝ)) *
          ((Nat.gcd ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs q.1.1 : ℝ) * (Nat.gcd q.2.2 (q.1.1 * q.1.2) : ℝ))) ≤
        ∑ p ∈ Qset, ∑ q ∈ Qset,
          (Nat.gcd (p.1.1 * p.1.2) (q.1.1 * q.1.2) : ℝ) *
          ((Nat.gcd ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs p.1.1 : ℝ) * (Nat.gcd p.2.2 (p.1.1 * p.1.2) : ℝ)) *
          ((Nat.gcd ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs q.1.1 : ℝ) * (Nat.gcd q.2.2 (q.1.1 * q.1.2) : ℝ)) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hPQ fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity).trans ?_
      refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum_of_subset_of_nonneg hPQ fun _ _ _ => by positivity
    refine hsub_le.trans ?_

    let W_vn : ℕ → ℕ → ℝ := fun v n₁ =>
      if Nat.Coprime d v then
        (∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ : ℕ => (d : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ n₁ ≠ n₂),
          (Nat.gcd ((n₁ : ℤ) - (n₂ : ℤ)).natAbs v : ℝ)) *
        (∑ h ∈ Finset.Icc 1 H₂, (Nat.gcd h (v * n₁) : ℝ))
      else 0
    have hW_le : ∀ v ∈ dyadicIoc V, ∀ n₁ ∈ dyadicIoc N,
        W_vn v n₁ ≤ (4 * N / (d : ℝ)) * (H₂ : ℝ) * T_div ^ 2 := by
      intro v hv n₁ hn₁
      dsimp only [W_vn]
      by_cases hdv : Nat.Coprime d v
      · rw [ite_eq_left hdv]
        have hv1 : 1 ≤ v := by have := (Finset.mem_Ioc.mp hv).1; omega
        have hn₁1 : 1 ≤ n₁ := by have := (Finset.mem_Ioc.mp hn₁).1; omega
        have hv_le : (v : ℝ) ≤ 2 * V := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hv).2).trans (Nat.floor_le (by positivity))
        have hn₁_le : (n₁ : ℝ) ≤ 2 * N := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn₁).2).trans (Nat.floor_le (by positivity))
        have hvn_le : ((v * n₁ : ℕ) : ℝ) ≤ max (32 * (a'.natAbs : ℝ) * (H₂ : ℝ) * V * N ^ 3) (32 * U * V ^ 2 * N ^ 2) := by
          refine le_trans ?_ (le_max_right _ _)
          push_cast
          have h1 : (v : ℝ) * (n₁ : ℝ) ≤ 4 * V * N := by
            have hm := mul_le_mul hv_le hn₁_le (Nat.cast_nonneg _) (by positivity)
            linarith only [hm]
          have h2 : 4 * V * N ≤ 32 * U * V ^ 2 * N ^ 2 := by
            have hUV : (1 : ℝ) / 4 ≤ U * V := by nlinarith only [hU, hV]
            have hUVN : (1 : ℝ) / 4 ≤ U * V * N := by nlinarith only [hUV, hN]
            have h8 : (4 : ℝ) ≤ 32 * (U * V * N) := by linarith only [hUVN]
            have hm := mul_le_mul_of_nonneg_right h8 (mul_nonneg hV_pos.le hN_pos.le)
            linarith only [hm, show 32 * (U * V * N) * (V * N) = 32 * U * V ^ 2 * N ^ 2 by ring,
              show (4 : ℝ) * (V * N) = 4 * V * N by ring]
          linarith only [h1, h2]
        have hv_max : (v : ℝ) ≤ max (32 * (a'.natAbs : ℝ) * (H₂ : ℝ) * V * N ^ 3) (32 * U * V ^ 2 * N ^ 2) := by
          have hv_vn : (v : ℝ) ≤ ((v * n₁ : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_mul_of_pos_right v (by omega)
          exact hv_vn.trans hvn_le
        have hvn1 : 1 ≤ v * n₁ := Nat.mul_pos hv1 hn₁1
        have h1 := (sum_ap_diff_gcd_le hN_pos.le hd hv1 hdv hn₁).trans
          (mul_le_mul_of_nonneg_left (hT v hv1 hv_max) (div_nonneg (by linarith only [hN_pos]) hd_pos.le))
        have h2 := (sum_Icc_gcd_le H₂ (v * n₁) hvn1).trans
          (mul_le_mul_of_nonneg_left (hT (v * n₁) hvn1 hvn_le) (Nat.cast_nonneg _))
        have hnn1 : 0 ≤ (4 * N / (d : ℝ)) * T_div :=
          mul_nonneg (div_nonneg (by linarith only [hN_pos]) hd_pos.le) hT_nn
        exact (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hnn1).trans_eq (by ring)
      · rw [ite_eq_right hdv]; positivity
    have hQ_rew : ∑ p ∈ Qset, ∑ q ∈ Qset,
          (Nat.gcd (p.1.1 * p.1.2) (q.1.1 * q.1.2) : ℝ) *
          ((Nat.gcd ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs p.1.1 : ℝ) * (Nat.gcd p.2.2 (p.1.1 * p.1.2) : ℝ)) *
          ((Nat.gcd ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs q.1.1 : ℝ) * (Nat.gcd q.2.2 (q.1.1 * q.1.2) : ℝ)) =
        ∑ v ∈ dyadicIoc V, ∑ n₁ ∈ dyadicIoc N, ∑ v' ∈ dyadicIoc V, ∑ n₁' ∈ dyadicIoc N,
          (Nat.gcd (v * n₁) (v' * n₁') : ℝ) * W_vn v n₁ * W_vn v' n₁' := by
      have hfactor_Q : ∀ f : ℕ × ℕ → ℝ,
          (∑ p ∈ Qset, f p.1 * ((Nat.gcd ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs p.1.1 : ℝ) *
            (Nat.gcd p.2.2 (p.1.1 * p.1.2) : ℝ))) =
          ∑ v ∈ dyadicIoc V, ∑ n₁ ∈ dyadicIoc N, f (v, n₁) * W_vn v n₁ := by
        intro f
        dsimp only [Qset]
        rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product]
        apply Finset.sum_congr rfl; intro v _
        apply Finset.sum_congr rfl; intro n₁ _
        rw [Finset.sum_product]
        dsimp only [W_vn]
        by_cases hdv : Nat.Coprime d v
        · rw [ite_eq_left hdv, Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro n₂ _
          by_cases hc : (d : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ n₁ ≠ n₂
          · rw [ite_eq_left hc, Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro h _
            rw [ite_eq_left ⟨hdv, hc.1, hc.2⟩]
          · rw [ite_eq_right hc, zero_mul, mul_zero]
            apply Finset.sum_eq_zero; intro h _
            exact ite_eq_right (fun hall => hc ⟨hall.2.1, hall.2.2⟩)
        · rw [ite_eq_right hdv, mul_zero]
          apply Finset.sum_eq_zero; intro n₂ _
          apply Finset.sum_eq_zero; intro h _
          exact ite_eq_right (fun hall => hdv hall.1)
      have hinner : ∀ p ∈ Qset,
          ∑ q ∈ Qset, (Nat.gcd (p.1.1 * p.1.2) (q.1.1 * q.1.2) : ℝ) *
            ((Nat.gcd ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs p.1.1 : ℝ) * (Nat.gcd p.2.2 (p.1.1 * p.1.2) : ℝ)) *
            ((Nat.gcd ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs q.1.1 : ℝ) * (Nat.gcd q.2.2 (q.1.1 * q.1.2) : ℝ)) =
          (∑ v' ∈ dyadicIoc V, ∑ n₁' ∈ dyadicIoc N, (Nat.gcd (p.1.1 * p.1.2) (v' * n₁') : ℝ) * W_vn v' n₁') *
            ((Nat.gcd ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs p.1.1 : ℝ) * (Nat.gcd p.2.2 (p.1.1 * p.1.2) : ℝ)) := by
        intro p _
        have h1 : ∀ q ∈ Qset,
            (Nat.gcd (p.1.1 * p.1.2) (q.1.1 * q.1.2) : ℝ) *
              ((Nat.gcd ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs p.1.1 : ℝ) * (Nat.gcd p.2.2 (p.1.1 * p.1.2) : ℝ)) *
              ((Nat.gcd ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs q.1.1 : ℝ) * (Nat.gcd q.2.2 (q.1.1 * q.1.2) : ℝ)) =
            ((Nat.gcd (p.1.1 * p.1.2) (q.1.1 * q.1.2) : ℝ) *
              ((Nat.gcd ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs q.1.1 : ℝ) * (Nat.gcd q.2.2 (q.1.1 * q.1.2) : ℝ))) *
              ((Nat.gcd ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs p.1.1 : ℝ) * (Nat.gcd p.2.2 (p.1.1 * p.1.2) : ℝ)) := by
          intro q _; ring
        rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, hfactor_Q (fun z => (Nat.gcd (p.1.1 * p.1.2) (z.1 * z.2) : ℝ))]
      rw [Finset.sum_congr rfl hinner,
        hfactor_Q (fun z => ∑ v' ∈ dyadicIoc V, ∑ n₁' ∈ dyadicIoc N,
          (Nat.gcd (z.1 * z.2) (v' * n₁') : ℝ) * W_vn v' n₁')]
      apply Finset.sum_congr rfl; intro v _
      apply Finset.sum_congr rfl; intro n₁ _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro v' _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro n₁' _; ring
    rw [hQ_rew]
    have hW_pull : ∑ v ∈ dyadicIoc V, ∑ n₁ ∈ dyadicIoc N, ∑ v' ∈ dyadicIoc V, ∑ n₁' ∈ dyadicIoc N,
          (Nat.gcd (v * n₁) (v' * n₁') : ℝ) * W_vn v n₁ * W_vn v' n₁' ≤
        ((4 * N / (d : ℝ)) * (H₂ : ℝ) * T_div ^ 2) ^ 2 *
          ∑ v ∈ dyadicIoc V, ∑ n₁ ∈ dyadicIoc N, ∑ v' ∈ dyadicIoc V, ∑ n₁' ∈ dyadicIoc N,
            (Nat.gcd (v * n₁) (v' * n₁') : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun v hv => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun n₁ hn₁ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun v' hv' => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun n₁' hn₁' => ?_
      have hW_nn : ∀ v n₁, 0 ≤ W_vn v n₁ := fun v n₁ => by
        dsimp only [W_vn]; split_ifs
        · exact mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
            (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
        · exact le_rfl
      have hWW : W_vn v n₁ * W_vn v' n₁' ≤ ((4 * N / (d : ℝ)) * (H₂ : ℝ) * T_div ^ 2) ^ 2 := by
        rw [sq]; exact mul_le_mul (hW_le v hv n₁ hn₁) (hW_le v' hv' n₁' hn₁') (hW_nn _ _) (by positivity)
      calc (Nat.gcd (v * n₁) (v' * n₁') : ℝ) * W_vn v n₁ * W_vn v' n₁'
          = (Nat.gcd (v * n₁) (v' * n₁') : ℝ) * (W_vn v n₁ * W_vn v' n₁') := by ring
        _ ≤ (Nat.gcd (v * n₁) (v' * n₁') : ℝ) * ((4 * N / (d : ℝ)) * (H₂ : ℝ) * T_div ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_left hWW (Nat.cast_nonneg _)
        _ = ((4 * N / (d : ℝ)) * (H₂ : ℝ) * T_div ^ 2) ^ 2 * (Nat.gcd (v * n₁) (v' * n₁') : ℝ) := by ring
    refine hW_pull.trans ?_
    have hprod_bd : ∑ v ∈ dyadicIoc V, ∑ n₁ ∈ dyadicIoc N, ∑ v' ∈ dyadicIoc V, ∑ n₁' ∈ dyadicIoc N,
          (Nat.gcd (v * n₁) (v' * n₁') : ℝ) ≤
        (4 * V * N) ^ 2 * (1 + Real.log (4 * V * N)) * T_div ^ 2 := by
      refine sum_dyadic_prod_gcd_le hV hN (fun m hm1 hmM => hT m hm1 ?_)
      refine le_trans ?_ (le_max_right _ _)
      have hm_le : (m : ℝ) ≤ 4 * V * N := by
        have h1 : (m : ℝ) ≤ (⌊2 * V⌋₊ : ℝ) * (⌊2 * N⌋₊ : ℝ) := by exact_mod_cast hmM
        have h2 := mul_le_mul (Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * V))
          (Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * N)) (Nat.cast_nonneg _) (by positivity)
        linarith only [h1, h2, show (2 * V) * (2 * N) = 4 * V * N by ring]
      have hUV : (1 : ℝ) / 4 ≤ U * V := by nlinarith only [hU, hV]
      have hUVN : (1 : ℝ) / 4 ≤ U * V * N := by nlinarith only [hUV, hN]
      have h8 : (4 : ℝ) ≤ 32 * (U * V * N) := by linarith only [hUVN]
      have hm2 := mul_le_mul_of_nonneg_right h8 (mul_nonneg hV_pos.le hN_pos.le)
      linarith only [hm_le, hm2, show 32 * (U * V * N) * (V * N) = 32 * U * V ^ 2 * N ^ 2 by ring,
        show (4 : ℝ) * (V * N) = 4 * V * N by ring]
    exact mul_le_mul_of_nonneg_left hprod_bd (sq_nonneg _)

  have hU32 : Real.sqrt U * U = U ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hU_pos.ne']
    norm_num
  calc (6 * Real.sqrt U * V * N * T_div * (a'.natAbs : ℝ)) * _
      ≤ (6 * Real.sqrt U * V * N * T_div * (a'.natAbs : ℝ)) *
          ((2 * U * T_div) * ((4 * N / (d : ℝ)) * (H₂ : ℝ) * T_div ^ 2) ^ 2 *
            ((4 * V * N) ^ 2 * (1 + Real.log (4 * V * N)) * T_div ^ 2)) :=
        mul_le_mul_of_nonneg_left hstep2 (by positivity)
    _ = 3072 * (a'.natAbs : ℝ) * (Real.sqrt U * U) * V ^ 3 * N ^ 5 * (H₂ : ℝ) ^ 2 / (d : ℝ) ^ 2 *
          (1 + Real.log (4 * V * N)) * T_div ^ 8 := by field_simp [hd_pos.ne']; ring
    _ = 3072 * (a'.natAbs : ℝ) * U ^ ((3 : ℝ) / 2) * V ^ 3 * N ^ 5 * (H₂ : ℝ) ^ 2 / (d : ℝ) ^ 2 *
          (1 + Real.log (4 * V * N)) * T_div ^ 8 := by rw [hU32]



private noncomputable def sdPset (V N : ℝ) (d H₂ : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((dyadicIoc V ×ˢ dyadicIoc N) ×ˢ (dyadicIoc N ×ˢ Finset.Icc 1 H₂)).filter
    (fun p => Nat.Coprime p.1.2 p.2.1 ∧ Nat.Coprime d p.1.1 ∧ Nat.Coprime d p.1.2 ∧
      Nat.Coprime p.2.1 (d * p.1.1) ∧ (d : ℤ) ∣ ((p.1.2 : ℤ) - (p.2.1 : ℤ)) ∧ p.1.2 ≠ p.2.1)

private noncomputable def sdW (a : ℤ) (V R Δ ξ : ℝ) (d : ℕ)
    (c : ℕ → ℕ → ℕ → ℂ) (α : ℕ → ℂ) (u : ℕ) (p : (ℕ × ℕ) × (ℕ × ℕ)) : ℂ :=
  if u * p.1.1 ∈ dyadicIoc R ∧ Nat.Coprime (u * p.1.1) a.natAbs ∧ Nat.Coprime (u * p.1.1) d ∧
      Nat.Coprime p.2.1 u ∧ Δ ≤ |(p.1.2 : ℝ) - (p.2.1 : ℝ)| then
    starRingEnd ℂ (c d u p.1.1) * SwitchSqrt.eC (-(ξ * Real.log (p.1.1 : ℝ))) *
    ((V / (p.1.1 : ℝ) : ℝ) : ℂ) * α p.1.2 * starRingEnd ℂ (α p.2.1) *
    SwitchSqrt.eC (ξ * Real.log (p.2.2 : ℝ))
  else 0

private noncomputable def sdInner (a a' : ℤ) (V R N Δ ξ : ℝ) (d H₂ : ℕ)
    (c : ℕ → ℕ → ℕ → ℂ) (α : ℕ → ℂ) (u s : ℕ) : ℂ :=
  ∑ p ∈ (sdPset V N d H₂).filter (fun p => Nat.Coprime s (u * p.1.1 * p.1.2)),
    sdW a V R Δ ξ d c α u p *
    SwitchSqrt.eC (
      ((a' : ℝ) * (p.2.2 : ℝ) * (((p.1.2 : ℤ) - (p.2.1 : ℤ) : ℤ) : ℝ) *
        ((((d * p.2.1 * s : ℕ) : ZMod (p.1.2 * (u * p.1.1)))⁻¹).val : ℝ)) /
      ((p.1.2 * (u * p.1.1) : ℕ) : ℝ))

private lemma sdW_norm_le_one
    {a : ℤ} {U V R N Δ ξ : ℝ} {d H₂ : ℕ} {c : ℕ → ℕ → ℕ → ℂ} {α : ℕ → ℂ}
    (hV : (1 : ℝ) / 2 ≤ V) (hd1 : 1 ≤ d)
    (hc : ∀ q u v : ℕ, 1 ≤ q → 1 ≤ u → 1 ≤ v → ‖c q u v‖ ≤ 1)
    (hα : ∀ n : ℕ, 1 ≤ n → ‖α n‖ ≤ 1)
    {u : ℕ} (hu : u ∈ dyadicIoc U) {p : (ℕ × ℕ) × (ℕ × ℕ)} (hp : p ∈ sdPset V N d H₂) :
    ‖sdW a V R Δ ξ d c α u p‖ ≤ 1 := by
  have hV_pos : 0 < V := by linarith only [hV]
  unfold sdW
  split_ifs
  · have hu1 : 1 ≤ u := by have := (Finset.mem_Ioc.mp hu).1; omega
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    obtain ⟨hpv, hpn₁⟩ := Finset.mem_product.mp hp1
    obtain ⟨hpn₂, _⟩ := Finset.mem_product.mp hp2
    have hv1 : 1 ≤ p.1.1 := by have := (Finset.mem_Ioc.mp hpv).1; omega
    have hv_gt : V < (p.1.1 : ℝ) := by
      have h1 : (⌊V⌋₊ : ℝ) + 1 ≤ (p.1.1 : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hpv).1
      linarith [Nat.lt_floor_add_one V]
    have hn₁1 : 1 ≤ p.1.2 := by have := (Finset.mem_Ioc.mp hpn₁).1; omega
    have hn₂1 : 1 ≤ p.2.1 := by have := (Finset.mem_Ioc.mp hpn₂).1; omega
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_conj,
      SwitchSqrt.norm_eC, SwitchSqrt.norm_eC, mul_one, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_conj]
    have h1 : ‖c d u p.1.1‖ ≤ 1 := hc d u p.1.1 hd1 hu1 hv1
    have h2 : V / (p.1.1 : ℝ) ≤ 1 := div_le_one_of_le₀ hv_gt.le (by positivity)
    have h3 : ‖α p.1.2‖ ≤ 1 := hα p.1.2 hn₁1
    have h4 : ‖α p.2.1‖ ≤ 1 := hα p.2.1 hn₂1
    have h12 : ‖c d u p.1.1‖ * (V / (p.1.1 : ℝ)) ≤ 1 :=
      (mul_le_mul h1 h2 (by positivity) zero_le_one).trans_eq (one_mul 1)
    have h123 : ‖c d u p.1.1‖ * (V / (p.1.1 : ℝ)) * ‖α p.1.2‖ ≤ 1 :=
      (mul_le_mul h12 h3 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    exact (mul_le_mul h123 h4 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · simp

private lemma small_divisor_per_d_rew
    {a a' : ℤ} {U V R N Δ ξ : ℝ} {d H₂ : ℕ}
    (hV : (1 : ℝ) / 2 ≤ V) (hd1 : 1 ≤ d) (hΔ : 0 < Δ)
    {lam : ℕ → ℕ → ℂ} {c : ℕ → ℕ → ℕ → ℂ} {α : ℕ → ℂ}
    (hlam_conv : ∀ r₂ ∈ dyadicIoc R,
      lam d r₂ = ∑ u ∈ dyadicIoc U, ∑ v ∈ dyadicIoc V, if u * v = r₂ then c d u v else 0) :
    (∑ r₁ ∈ (dyadicIoc R).filter (fun r₁ => Nat.Coprime r₁ a.natAbs),
      ∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ =>
          Nat.Coprime r₂ a.natAbs ∧ Nat.Coprime r₁ r₂ ∧ Nat.Coprime r₂ d),
        (lam d r₁ * starRingEnd ℂ (lam d r₂) *
          SwitchSqrt.eC (-(ξ * Real.log (r₁ : ℝ))) * SwitchSqrt.eC (-(ξ * Real.log (r₂ : ℝ))) /
          ((d * r₁ * r₂ : ℕ) : ℂ)) *
        ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (d * r₁)),
          ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ =>
              Nat.Coprime n₂ (d * r₂) ∧ Nat.Coprime n₁ n₂ ∧
              (d : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
            α n₁ * starRingEnd ℂ (α n₂) *
            ∑ h ∈ Finset.Icc 1 H₂,
              SwitchSqrt.eC (ξ * Real.log (h : ℝ)) *
              SwitchSqrt.eC (
                ((a' : ℝ) * (h : ℝ) * (((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) *
                  ((((d * n₂ * r₁ : ℕ) : ZMod (n₁ * r₂))⁻¹).val : ℝ)) / ((n₁ * r₂ : ℕ) : ℝ))) =
      ((1 / ((d : ℝ) * V) : ℝ) : ℂ) *
        ∑ u ∈ dyadicIoc U, ∑ s ∈ (dyadicIoc R).filter (fun r₁ => Nat.Coprime r₁ a.natAbs),
          (lam d s * SwitchSqrt.eC (-(ξ * Real.log (s : ℝ))) *
            SwitchSqrt.eC (-(ξ * Real.log (u : ℝ))) / ((u * s : ℕ) : ℂ)) *
            sdInner a a' V R N Δ ξ d H₂ c α u s := by
  have hV_pos : 0 < V := by linarith only [hV]
  set Rset₁ := (dyadicIoc R).filter (fun r₁ => Nat.Coprime r₁ a.natAbs)
  rw [Finset.sum_comm (s := dyadicIoc U) (t := Rset₁), Finset.mul_sum]
  apply Finset.sum_congr rfl; intro s hs
  rw [Finset.mul_sum]

  have hlhs_r2 : ∀ r₂ ∈ (dyadicIoc R).filter (fun r₂ =>
        Nat.Coprime r₂ a.natAbs ∧ Nat.Coprime s r₂ ∧ Nat.Coprime r₂ d),
      (lam d s * starRingEnd ℂ (lam d r₂) *
        SwitchSqrt.eC (-(ξ * Real.log (s : ℝ))) * SwitchSqrt.eC (-(ξ * Real.log (r₂ : ℝ))) /
        ((d * s * r₂ : ℕ) : ℂ)) *
      ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (d * s)),
        ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ =>
            Nat.Coprime n₂ (d * r₂) ∧ Nat.Coprime n₁ n₂ ∧
            (d : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
          α n₁ * starRingEnd ℂ (α n₂) *
          ∑ h ∈ Finset.Icc 1 H₂,
            SwitchSqrt.eC (ξ * Real.log (h : ℝ)) *
            SwitchSqrt.eC (
              ((a' : ℝ) * (h : ℝ) * (((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) *
                ((((d * n₂ * s : ℕ) : ZMod (n₁ * r₂))⁻¹).val : ℝ)) / ((n₁ * r₂ : ℕ) : ℝ)) =
      ∑ u ∈ dyadicIoc U, ∑ v ∈ dyadicIoc V,
        if u * v = r₂ then
          (lam d s * starRingEnd ℂ (c d u v) *
            SwitchSqrt.eC (-(ξ * Real.log (s : ℝ))) * SwitchSqrt.eC (-(ξ * Real.log (r₂ : ℝ))) /
            ((d * s * r₂ : ℕ) : ℂ)) *
          ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (d * s)),
            ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ =>
                Nat.Coprime n₂ (d * r₂) ∧ Nat.Coprime n₁ n₂ ∧
                (d : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
              α n₁ * starRingEnd ℂ (α n₂) *
              ∑ h ∈ Finset.Icc 1 H₂,
                SwitchSqrt.eC (ξ * Real.log (h : ℝ)) *
                SwitchSqrt.eC (
                  ((a' : ℝ) * (h : ℝ) * (((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) *
                    ((((d * n₂ * s : ℕ) : ZMod (n₁ * r₂))⁻¹).val : ℝ)) / ((n₁ * r₂ : ℕ) : ℝ))
        else 0 := by
    intro r₂ hr₂
    have hcoeff_exp : lam d s * starRingEnd ℂ (lam d r₂) *
        SwitchSqrt.eC (-(ξ * Real.log (s : ℝ))) * SwitchSqrt.eC (-(ξ * Real.log (r₂ : ℝ))) /
        ((d * s * r₂ : ℕ) : ℂ) =
      ∑ u ∈ dyadicIoc U, ∑ v ∈ dyadicIoc V,
        if u * v = r₂ then
          lam d s * starRingEnd ℂ (c d u v) *
          SwitchSqrt.eC (-(ξ * Real.log (s : ℝ))) * SwitchSqrt.eC (-(ξ * Real.log (r₂ : ℝ))) /
          ((d * s * r₂ : ℕ) : ℂ)
        else 0 := by
      rw [hlam_conv r₂ (Finset.mem_filter.mp hr₂).1, map_sum, Finset.mul_sum, Finset.sum_mul,
        Finset.sum_mul, Finset.sum_div]
      apply Finset.sum_congr rfl; intro u _
      rw [map_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_div]
      apply Finset.sum_congr rfl; intro v _
      split_ifs <;> simp
    rw [hcoeff_exp, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro u _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro v _
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hlhs_r2, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro u hu
  rw [Finset.sum_comm]

  have hcollapse : ∀ v ∈ dyadicIoc V,
      (∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ =>
          Nat.Coprime r₂ a.natAbs ∧ Nat.Coprime s r₂ ∧ Nat.Coprime r₂ d),
        if u * v = r₂ then
          (lam d s * starRingEnd ℂ (c d u v) *
            SwitchSqrt.eC (-(ξ * Real.log (s : ℝ))) * SwitchSqrt.eC (-(ξ * Real.log (r₂ : ℝ))) /
            ((d * s * r₂ : ℕ) : ℂ)) *
          ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (d * s)),
            ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ =>
                Nat.Coprime n₂ (d * r₂) ∧ Nat.Coprime n₁ n₂ ∧
                (d : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
              α n₁ * starRingEnd ℂ (α n₂) *
              ∑ h ∈ Finset.Icc 1 H₂,
                SwitchSqrt.eC (ξ * Real.log (h : ℝ)) *
                SwitchSqrt.eC (
                  ((a' : ℝ) * (h : ℝ) * (((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) *
                    ((((d * n₂ * s : ℕ) : ZMod (n₁ * r₂))⁻¹).val : ℝ)) / ((n₁ * r₂ : ℕ) : ℝ))
        else 0) =
      if u * v ∈ dyadicIoc R ∧ Nat.Coprime (u * v) a.natAbs ∧ Nat.Coprime s (u * v) ∧ Nat.Coprime (u * v) d then
        (lam d s * starRingEnd ℂ (c d u v) *
          SwitchSqrt.eC (-(ξ * Real.log (s : ℝ))) * SwitchSqrt.eC (-(ξ * Real.log ((u * v : ℕ) : ℝ))) /
          ((d * s * (u * v) : ℕ) : ℂ)) *
        ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (d * s)),
          ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ =>
              Nat.Coprime n₂ (d * (u * v)) ∧ Nat.Coprime n₁ n₂ ∧
              (d : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
            α n₁ * starRingEnd ℂ (α n₂) *
            ∑ h ∈ Finset.Icc 1 H₂,
              SwitchSqrt.eC (ξ * Real.log (h : ℝ)) *
              SwitchSqrt.eC (
                ((a' : ℝ) * (h : ℝ) * (((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) *
                  ((((d * n₂ * s : ℕ) : ZMod (n₁ * (u * v)))⁻¹).val : ℝ)) / ((n₁ * (u * v) : ℕ) : ℝ))
      else 0 := by
    intro v _
    by_cases hm : u * v ∈ (dyadicIoc R).filter (fun r₂ =>
        Nat.Coprime r₂ a.natAbs ∧ Nat.Coprime s r₂ ∧ Nat.Coprime r₂ d)
    · have hm' : u * v ∈ dyadicIoc R ∧ Nat.Coprime (u * v) a.natAbs ∧
          Nat.Coprime s (u * v) ∧ Nat.Coprime (u * v) d := by
        obtain ⟨h1, h2, h3, h4⟩ := Finset.mem_filter.mp hm; exact ⟨h1, h2, h3, h4⟩
      rw [ite_eq_left hm', Finset.sum_ite_eq _ (u * v), ite_eq_left hm]
    · have hm' : ¬ (u * v ∈ dyadicIoc R ∧ Nat.Coprime (u * v) a.natAbs ∧
          Nat.Coprime s (u * v) ∧ Nat.Coprime (u * v) d) := fun h =>
        hm (Finset.mem_filter.mpr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩)
      rw [ite_eq_right hm', Finset.sum_ite_eq _ (u * v), ite_eq_right hm]
  rw [Finset.sum_congr rfl hcollapse]

  unfold sdInner sdPset
  rw [Finset.filter_filter, Finset.sum_filter, Finset.sum_product, Finset.sum_product]
  conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro v hv
  have hu1 : 1 ≤ u := by have := (Finset.mem_Ioc.mp hu).1; omega
  have hv1 : 1 ≤ v := by have := (Finset.mem_Ioc.mp hv).1; omega
  conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]

  have hlhs_push : (if u * v ∈ dyadicIoc R ∧ Nat.Coprime (u * v) a.natAbs ∧
        Nat.Coprime s (u * v) ∧ Nat.Coprime (u * v) d then
      (lam d s * starRingEnd ℂ (c d u v) *
        SwitchSqrt.eC (-(ξ * Real.log (s : ℝ))) * SwitchSqrt.eC (-(ξ * Real.log ((u * v : ℕ) : ℝ))) /
        ((d * s * (u * v) : ℕ) : ℂ)) *
      ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (d * s)),
        ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ =>
            Nat.Coprime n₂ (d * (u * v)) ∧ Nat.Coprime n₁ n₂ ∧
            (d : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
          α n₁ * starRingEnd ℂ (α n₂) *
          ∑ h ∈ Finset.Icc 1 H₂,
            SwitchSqrt.eC (ξ * Real.log (h : ℝ)) *
            SwitchSqrt.eC (
              ((a' : ℝ) * (h : ℝ) * (((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) *
                ((((d * n₂ * s : ℕ) : ZMod (n₁ * (u * v)))⁻¹).val : ℝ)) / ((n₁ * (u * v) : ℕ) : ℝ))
    else 0) =
    ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N, ∑ h ∈ Finset.Icc 1 H₂,
      if u * v ∈ dyadicIoc R ∧ Nat.Coprime (u * v) a.natAbs ∧
          Nat.Coprime s (u * v) ∧ Nat.Coprime (u * v) d ∧
          Nat.Coprime n₁ (d * s) ∧ Nat.Coprime n₂ (d * (u * v)) ∧ Nat.Coprime n₁ n₂ ∧
          (d : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)| then
        (lam d s * starRingEnd ℂ (c d u v) *
          SwitchSqrt.eC (-(ξ * Real.log (s : ℝ))) * SwitchSqrt.eC (-(ξ * Real.log ((u * v : ℕ) : ℝ))) /
          ((d * s * (u * v) : ℕ) : ℂ)) *
        (α n₁ * starRingEnd ℂ (α n₂)) *
        (SwitchSqrt.eC (ξ * Real.log (h : ℝ)) *
          SwitchSqrt.eC (
            ((a' : ℝ) * (h : ℝ) * (((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) *
              ((((d * n₂ * s : ℕ) : ZMod (n₁ * (u * v)))⁻¹).val : ℝ)) / ((n₁ * (u * v) : ℕ) : ℝ)))
      else 0 := by
    by_cases h1 : u * v ∈ dyadicIoc R ∧ Nat.Coprime (u * v) a.natAbs ∧
        Nat.Coprime s (u * v) ∧ Nat.Coprime (u * v) d
    · rw [ite_eq_left h1, Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro n₁ _
      by_cases h2 : Nat.Coprime n₁ (d * s)
      · rw [ite_eq_left h2, Finset.sum_filter, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro n₂ _
        by_cases h3 : Nat.Coprime n₂ (d * (u * v)) ∧ Nat.Coprime n₁ n₂ ∧
            (d : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|
        · rw [ite_eq_left h3, ← mul_assoc, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro h _
          rw [ite_eq_left ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩]
        · rw [ite_eq_right h3, mul_zero]; symm; apply Finset.sum_eq_zero; intro h _
          exact ite_eq_right (fun hall => h3 ⟨hall.2.2.2.2.2.1, hall.2.2.2.2.2.2.1,
            hall.2.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2.2⟩)
      · rw [ite_eq_right h2, mul_zero]; symm; apply Finset.sum_eq_zero; intro n₂ _
        apply Finset.sum_eq_zero; intro h _
        exact ite_eq_right (fun hall => h2 hall.2.2.2.2.1)
    · rw [ite_eq_right h1]; symm; apply Finset.sum_eq_zero; intro n₁ _
      apply Finset.sum_eq_zero; intro n₂ _; apply Finset.sum_eq_zero; intro h _
      exact ite_eq_right (fun hall => h1 ⟨hall.1, hall.2.1, hall.2.2.1, hall.2.2.2.1⟩)
  rw [hlhs_push]
  apply Finset.sum_congr rfl; intro n₁ _
  rw [Finset.sum_product, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro n₂ _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro h _
  unfold sdW

  have hpred : (u * v ∈ dyadicIoc R ∧ Nat.Coprime (u * v) a.natAbs ∧
        Nat.Coprime s (u * v) ∧ Nat.Coprime (u * v) d ∧
        Nat.Coprime n₁ (d * s) ∧ Nat.Coprime n₂ (d * (u * v)) ∧ Nat.Coprime n₁ n₂ ∧
        (d : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|) ↔
      ((Nat.Coprime n₁ n₂ ∧ Nat.Coprime d v ∧ Nat.Coprime d n₁ ∧
        Nat.Coprime n₂ (d * v) ∧ (d : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ n₁ ≠ n₂) ∧
        Nat.Coprime s (u * v * n₁)) ∧
      (u * v ∈ dyadicIoc R ∧ Nat.Coprime (u * v) a.natAbs ∧ Nat.Coprime (u * v) d ∧
        Nat.Coprime n₂ u ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|) := by
    constructor
    · intro ⟨hR, ha_, hsuv, huvd, hn1ds, hn2duv, hn12, hdvd, hdel⟩
      have hne : n₁ ≠ n₂ := by intro heq; subst heq; simp at hdel; linarith
      have hdv : Nat.Coprime d v := (huvd.coprime_dvd_left (dvd_mul_left v u)).symm
      have hdn1 : Nat.Coprime d n₁ := (hn1ds.coprime_dvd_right (dvd_mul_right d s)).symm
      have hsn1 : Nat.Coprime s n₁ := (hn1ds.coprime_dvd_right (dvd_mul_left s d)).symm
      have hn2dv : Nat.Coprime n₂ (d * v) := hn2duv.coprime_dvd_right ⟨u, by ring⟩
      have hn2u : Nat.Coprime n₂ u := hn2duv.coprime_dvd_right ⟨d * v, by ring⟩
      exact ⟨⟨⟨hn12, hdv, hdn1, hn2dv, hdvd, hne⟩, hsuv.mul_right hsn1⟩, hR, ha_, huvd, hn2u, hdel⟩
    · intro ⟨⟨⟨hn12, _, hdn1, hn2dv, hdvd, _⟩, hsuvn1⟩, hR, ha_, huvd, hn2u, hdel⟩
      have hsuv : Nat.Coprime s (u * v) := hsuvn1.coprime_dvd_right (dvd_mul_right (u * v) n₁)
      have hsn1 : Nat.Coprime s n₁ := hsuvn1.coprime_dvd_right (dvd_mul_left n₁ (u * v))
      have hn1ds : Nat.Coprime n₁ (d * s) := hdn1.symm.mul_right hsn1.symm
      have hn2duv : Nat.Coprime n₂ (d * (u * v)) := by
        have : d * (u * v) = (d * v) * u := by ring
        rw [this]; exact hn2dv.mul_right hn2u
      exact ⟨hR, ha_, hsuv, huvd, hn1ds, hn2duv, hn12, hdvd, hdel⟩
  by_cases hL : u * v ∈ dyadicIoc R ∧ Nat.Coprime (u * v) a.natAbs ∧
      Nat.Coprime s (u * v) ∧ Nat.Coprime (u * v) d ∧
      Nat.Coprime n₁ (d * s) ∧ Nat.Coprime n₂ (d * (u * v)) ∧ Nat.Coprime n₁ n₂ ∧
      (d : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|
  · obtain ⟨hR1, hR2⟩ := hpred.mp hL
    rw [ite_eq_left hL, ite_eq_left hR1, ite_eq_left hR2]
    have hlog_uv : SwitchSqrt.eC (-(ξ * Real.log ((u * v : ℕ) : ℝ))) =
        SwitchSqrt.eC (-(ξ * Real.log (u : ℝ))) * SwitchSqrt.eC (-(ξ * Real.log (v : ℝ))) := by
      rw [← SwitchSqrt.eC_add]; congr 1
      push_cast; rw [Real.log_mul (by positivity) (by positivity)]; ring
    rw [hlog_uv]
    have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by omega)
    have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast (show v ≠ 0 by omega)
    have hs0 : (s : ℂ) ≠ 0 := by
      have hs1 : 1 ≤ s := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hs).1).1; omega
      exact_mod_cast (show s ≠ 0 by omega)
    have hV0 : (V : ℂ) ≠ 0 := by exact_mod_cast hV_pos.ne'
    push_cast
    field_simp [hd0, hu0, hv0, hs0, hV0]
  · rw [ite_eq_right hL]
    by_cases hR1 : (Nat.Coprime n₁ n₂ ∧ Nat.Coprime d v ∧ Nat.Coprime d n₁ ∧
        Nat.Coprime n₂ (d * v) ∧ (d : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ n₁ ≠ n₂) ∧
        Nat.Coprime s (u * v * n₁)
    · have hR2 : ¬ (u * v ∈ dyadicIoc R ∧ Nat.Coprime (u * v) a.natAbs ∧ Nat.Coprime (u * v) d ∧
          Nat.Coprime n₂ u ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|) := fun h => hL (hpred.mpr ⟨hR1, h⟩)
      rw [ite_eq_left hR1, ite_eq_right hR2]; simp
    · rw [ite_eq_right hR1]; simp

private lemma small_divisor_per_d_weil
    {a a' : ℤ} {C_w : ℝ} (hCw : 0 < C_w)
    (hweil : ∀ (q : ℕ) [NeZero q] (b : ℤ) (M : ℝ), 0 < M → ∀ (N_s : ℕ), 3 * M ≤ (N_s : ℝ) →
      ‖∑ n ∈ (Finset.Icc 1 N_s).filter (fun n : ℕ => Nat.Coprime n q),
          SwitchSqrt.bumpC ((n : ℝ) / M) *
            SwitchSqrt.eC (((b : ℝ) * ((((n : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ))‖ ≤
        C_w * (q.divisors.card : ℝ) *
          ((M / (q : ℝ)) * (Nat.gcd b.natAbs q : ℝ) + Real.sqrt ((Nat.gcd b.natAbs q : ℝ) * (q : ℝ))))
    {U V R N Δ ξ : ℝ} {d H₂ : ℕ}
    (hU : (1 : ℝ) / 2 ≤ U) (hV : (1 : ℝ) / 2 ≤ V) (hR : (1 : ℝ) / 2 ≤ R)
    (hR_lo : U * V ≤ R) (hR_hi : R ≤ 2 * U * V) (hN : 1 ≤ N) (hd1 : 1 ≤ d)
    {c : ℕ → ℕ → ℕ → ℂ} {α : ℕ → ℂ}
    (hc : ∀ q u v : ℕ, 1 ≤ q → 1 ≤ u → 1 ≤ v → ‖c q u v‖ ≤ 1)
    (hα : ∀ n : ℕ, 1 ≤ n → ‖α n‖ ≤ 1) :
    ∑ u ∈ dyadicIoc U, ∑ s ∈ Finset.Icc 1 (⌊3 * R⌋₊ + 1),
        SwitchSqrt.bumpFun ((s : ℝ) / R) * ‖sdInner a a' V R N Δ ξ d H₂ c α u s‖ ^ 2 ≤
      (∑ _u ∈ dyadicIoc U, ∑ p ∈ sdPset V N d H₂, ∑ q ∈ sdPset V N d H₂,
        if a' * ((p.2.2 : ℤ) * ((p.1.2 : ℤ) - (p.2.1 : ℤ)) * (q.2.1 : ℤ) * (q.1.1 : ℤ) * (q.1.2 : ℤ) -
          (q.2.2 : ℤ) * ((q.1.2 : ℤ) - (q.2.1 : ℤ)) * (p.2.1 : ℤ) * (p.1.1 : ℤ) * (p.1.2 : ℤ)) = 0
        then 5 * R else 0) +
      (2 * C_w) * ∑ u ∈ dyadicIoc U, ∑ p ∈ sdPset V N d H₂, ∑ q ∈ sdPset V N d H₂,
        (if a' * ((p.2.2 : ℤ) * ((p.1.2 : ℤ) - (p.2.1 : ℤ)) * (q.2.1 : ℤ) * (q.1.1 : ℤ) * (q.1.2 : ℤ) -
            (q.2.2 : ℤ) * ((q.1.2 : ℤ) - (q.2.1 : ℤ)) * (p.2.1 : ℤ) * (p.1.1 : ℤ) * (p.1.2 : ℤ)) ≠ 0 then
          ((u * p.1.1 * q.1.1 * p.1.2 * q.1.2).divisors.card : ℝ) *
          Real.sqrt (((Nat.gcd (a' * ((p.2.2 : ℤ) * ((p.1.2 : ℤ) - (p.2.1 : ℤ)) * (q.2.1 : ℤ) * (q.1.1 : ℤ) * (q.1.2 : ℤ) -
              (q.2.2 : ℤ) * ((q.1.2 : ℤ) - (q.2.1 : ℤ)) * (p.2.1 : ℤ) * (p.1.1 : ℤ) * (p.1.2 : ℤ))).natAbs u *
            Nat.gcd (a'.natAbs * p.2.2 * ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs * (q.1.1 * q.1.2)) (p.1.1 * p.1.2) *
            Nat.gcd (a'.natAbs * q.2.2 * ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs * (p.1.1 * p.1.2)) (q.1.1 * q.1.2) : ℕ) : ℝ) *
            ((u * p.1.1 * q.1.1 * p.1.2 * q.1.2 : ℕ) : ℝ))
        else 0) := by
  have hU_pos : 0 < U := by linarith only [hU]
  have hV_pos : 0 < V := by linarith only [hV]
  have hR_pos : 0 < R := by nlinarith only [hU_pos, hV_pos, hR_lo]
  set Pset := sdPset V N d H₂
  set X_s : ℕ := ⌊3 * R⌋₊ + 1
  have hXs_ge : 3 * R ≤ (X_s : ℝ) := by dsimp only [X_s]; push_cast; exact (Nat.lt_floor_add_one _).le
  let Cu : ((ℕ × ℕ) × (ℕ × ℕ)) → ((ℕ × ℕ) × (ℕ × ℕ)) → ℤ := fun p q =>
    a' * ((p.2.2 : ℤ) * ((p.1.2 : ℤ) - (p.2.1 : ℤ)) * (q.2.1 : ℤ) * (q.1.1 : ℤ) * (q.1.2 : ℤ) -
      (q.2.2 : ℤ) * ((q.1.2 : ℤ) - (q.2.1 : ℤ)) * (p.2.1 : ℤ) * (p.1.1 : ℤ) * (p.1.2 : ℤ))
  let gBound : ℕ → ((ℕ × ℕ) × (ℕ × ℕ)) → ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ := fun u p q =>
    Nat.gcd (Cu p q).natAbs u *
    Nat.gcd (a'.natAbs * p.2.2 * ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs * (q.1.1 * q.1.2)) (p.1.1 * p.1.2) *
    Nat.gcd (a'.natAbs * q.2.2 * ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs * (p.1.1 * p.1.2)) (q.1.1 * q.1.2)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u hu => ?_
  have hu1 : 1 ≤ u := by have := (Finset.mem_Ioc.mp hu).1; omega
  have hu_gt : U < (u : ℝ) := by
    have h1 : (⌊U⌋₊ : ℝ) + 1 ≤ (u : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hu).1
    linarith [Nat.lt_floor_add_one U]
  have hcx : ((∑ s ∈ Finset.Icc 1 X_s, SwitchSqrt.bumpFun ((s : ℝ) / R) *
        ‖sdInner a a' V R N Δ ξ d H₂ c α u s‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ Pset, ∑ q ∈ Pset, sdW a V R Δ ξ d c α u p * starRingEnd ℂ (sdW a V R Δ ξ d c α u q) *
        ∑ s ∈ (Finset.Icc 1 X_s).filter (fun s => Nat.Coprime s (u * p.1.1 * q.1.1 * p.1.2 * q.1.2)),
          SwitchSqrt.bumpC ((s : ℝ) / R) *
          (SwitchSqrt.eC (
            ((a' : ℝ) * (p.2.2 : ℝ) * (((p.1.2 : ℤ) - (p.2.1 : ℤ) : ℤ) : ℝ) *
              ((((d * p.2.1 * s : ℕ) : ZMod (p.1.2 * (u * p.1.1)))⁻¹).val : ℝ)) /
            ((p.1.2 * (u * p.1.1) : ℕ) : ℝ)) *
          starRingEnd ℂ (SwitchSqrt.eC (
            ((a' : ℝ) * (q.2.2 : ℝ) * (((q.1.2 : ℤ) - (q.2.1 : ℤ) : ℤ) : ℝ) *
              ((((d * q.2.1 * s : ℕ) : ZMod (q.1.2 * (u * q.1.1)))⁻¹).val : ℝ)) /
            ((q.1.2 * (u * q.1.1) : ℕ) : ℝ)))) := by
    push_cast
    have h1 : ∀ s ∈ Finset.Icc 1 X_s,
        ((SwitchSqrt.bumpFun ((s : ℝ) / R) : ℝ) : ℂ) * ((‖sdInner a a' V R N Δ ξ d H₂ c α u s‖ : ℝ) : ℂ) ^ 2 =
        ∑ p ∈ Pset, ∑ q ∈ Pset,
          if Nat.Coprime s (u * p.1.1 * q.1.1 * p.1.2 * q.1.2) then
            sdW a V R Δ ξ d c α u p * starRingEnd ℂ (sdW a V R Δ ξ d c α u q) *
            (SwitchSqrt.bumpC ((s : ℝ) / R) *
              (SwitchSqrt.eC (
                ((a' : ℝ) * (p.2.2 : ℝ) * (((p.1.2 : ℤ) - (p.2.1 : ℤ) : ℤ) : ℝ) *
                  ((((d * p.2.1 * s : ℕ) : ZMod (p.1.2 * (u * p.1.1)))⁻¹).val : ℝ)) /
                ((p.1.2 * (u * p.1.1) : ℕ) : ℝ)) *
              starRingEnd ℂ (SwitchSqrt.eC (
                ((a' : ℝ) * (q.2.2 : ℝ) * (((q.1.2 : ℤ) - (q.2.1 : ℤ) : ℤ) : ℝ) *
                  ((((d * q.2.1 * s : ℕ) : ZMod (q.1.2 * (u * q.1.1)))⁻¹).val : ℝ)) /
                ((q.1.2 * (u * q.1.1) : ℕ) : ℝ)))))
          else 0 := by
      intro s _
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      unfold sdInner
      rw [map_sum, Finset.sum_filter, Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro p _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro q _
      have hcop_iff : Nat.Coprime s (u * p.1.1 * q.1.1 * p.1.2 * q.1.2) ↔
          Nat.Coprime s (u * p.1.1 * p.1.2) ∧ Nat.Coprime s (u * q.1.1 * q.1.2) := by
        simp only [Nat.coprime_mul_iff_right]; tauto
      by_cases hc1 : Nat.Coprime s (u * p.1.1 * p.1.2)
      · by_cases hc2 : Nat.Coprime s (u * q.1.1 * q.1.2)
        · have hall := hcop_iff.mpr ⟨hc1, hc2⟩
          rw [ite_eq_left hc1, ite_eq_left hc2, ite_eq_left hall, map_mul]
          dsimp only [SwitchSqrt.bumpC]; ring
        · have hnot : ¬ Nat.Coprime s (u * p.1.1 * q.1.1 * p.1.2 * q.1.2) := fun h => hc2 (hcop_iff.mp h).2
          rw [ite_eq_left hc1, ite_eq_right hc2, ite_eq_right hnot, mul_zero, mul_zero]
      · have hnot : ¬ Nat.Coprime s (u * p.1.1 * q.1.1 * p.1.2 * q.1.2) := fun h => hc1 (hcop_iff.mp h).1
        rw [ite_eq_right hc1, ite_eq_right hnot, zero_mul, mul_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro q _
    rw [Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro s _
    split_ifs <;> simp
  have hre : ∑ s ∈ Finset.Icc 1 X_s, SwitchSqrt.bumpFun ((s : ℝ) / R) * ‖sdInner a a' V R N Δ ξ d H₂ c α u s‖ ^ 2 ≤
      ‖((∑ s ∈ Finset.Icc 1 X_s, SwitchSqrt.bumpFun ((s : ℝ) / R) *
        ‖sdInner a a' V R N Δ ξ d H₂ c α u s‖ ^ 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg
      (Finset.sum_nonneg fun _ _ => mul_nonneg (SwitchSqrt.bumpFun_nonneg _) (sq_nonneg _))]
  rw [hcx] at hre
  refine hre.trans ((norm_sum_le _ _).trans ?_)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp => (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q hq => ?_
  rw [norm_mul, norm_mul, Complex.norm_conj]
  by_cases hCu0 : Cu p q = 0
  · rw [ite_eq_left hCu0, ite_eq_right (not_not.mpr hCu0), mul_zero, add_zero]
    have hWW1 : ‖sdW a V R Δ ξ d c α u p‖ * ‖sdW a V R Δ ξ d c α u q‖ ≤ 1 :=
      (mul_le_mul (sdW_norm_le_one hV hd1 hc hα hu hp) (sdW_norm_le_one hV hd1 hc hα hu hq)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    refine (mul_le_mul_of_nonneg_right hWW1 (norm_nonneg _)).trans ?_
    rw [one_mul]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ s ∈ (Finset.Icc 1 X_s).filter (fun s => Nat.Coprime s (u * p.1.1 * q.1.1 * p.1.2 * q.1.2)),
        ‖SwitchSqrt.bumpC ((s : ℝ) / R) *
          (SwitchSqrt.eC (
            ((a' : ℝ) * (p.2.2 : ℝ) * (((p.1.2 : ℤ) - (p.2.1 : ℤ) : ℤ) : ℝ) *
              ((((d * p.2.1 * s : ℕ) : ZMod (p.1.2 * (u * p.1.1)))⁻¹).val : ℝ)) /
            ((p.1.2 * (u * p.1.1) : ℕ) : ℝ)) *
          starRingEnd ℂ (SwitchSqrt.eC (
            ((a' : ℝ) * (q.2.2 : ℝ) * (((q.1.2 : ℤ) - (q.2.1 : ℤ) : ℤ) : ℝ) *
              ((((d * q.2.1 * s : ℕ) : ZMod (q.1.2 * (u * q.1.1)))⁻¹).val : ℝ)) /
            ((q.1.2 * (u * q.1.1) : ℕ) : ℝ))))‖ ≤ 1 := by
      intro s _
      rw [norm_mul, norm_mul, Complex.norm_conj, SwitchSqrt.norm_eC, SwitchSqrt.norm_eC, mul_one, mul_one]
      dsimp only [SwitchSqrt.bumpC]
      rw [Complex.norm_real, Real.norm_of_nonneg (SwitchSqrt.bumpFun_nonneg _)]
      exact SwitchSqrt.bumpFun_le_one _
    set S_cop := (Finset.Icc 1 X_s).filter (fun s => Nat.Coprime s (u * p.1.1 * q.1.1 * p.1.2 * q.1.2))
    calc ∑ s ∈ S_cop, ‖_‖
        ≤ ∑ _s ∈ S_cop, (1 : ℝ) := Finset.sum_le_sum hterm
      _ = (S_cop.card : ℝ) := by simp
      _ ≤ ((Finset.Icc 1 X_s).card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ 3 * R + 1 := by simp [X_s]; linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ 3 * R)]
      _ ≤ 5 * R := by linarith only [hR]
  · rw [ite_eq_right hCu0, ite_eq_left hCu0, zero_add]
    by_cases hW0 : sdW a V R Δ ξ d c α u p = 0 ∨ sdW a V R Δ ξ d c α u q = 0
    · rcases hW0 with hWp | hWq
      · rw [hWp, norm_zero, zero_mul, zero_mul]; positivity
      · rw [hWq, norm_zero, mul_zero, zero_mul]; positivity
    · push Not at hW0
      obtain ⟨hWp, hWq⟩ := hW0
      have hp_cond : u * p.1.1 ∈ dyadicIoc R ∧ Nat.Coprime (u * p.1.1) a.natAbs ∧
          Nat.Coprime (u * p.1.1) d ∧ Nat.Coprime p.2.1 u ∧ Δ ≤ |(p.1.2 : ℝ) - (p.2.1 : ℝ)| := by
        by_contra hnc; exact hWp (by unfold sdW; exact ite_eq_right hnc)
      have hq_cond : u * q.1.1 ∈ dyadicIoc R ∧ Nat.Coprime (u * q.1.1) a.natAbs ∧
          Nat.Coprime (u * q.1.1) d ∧ Nat.Coprime q.2.1 u ∧ Δ ≤ |(q.1.2 : ℝ) - (q.2.1 : ℝ)| := by
        by_contra hnc; exact hWq (by unfold sdW; exact ite_eq_right hnc)
      have hWW1 : ‖sdW a V R Δ ξ d c α u p‖ * ‖sdW a V R Δ ξ d c α u q‖ ≤ 1 :=
        (mul_le_mul (sdW_norm_le_one hV hd1 hc hα hu hp) (sdW_norm_le_one hV hd1 hc hα hu hq)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      refine (mul_le_mul_of_nonneg_right hWW1 (norm_nonneg _)).trans ?_
      rw [one_mul]
      obtain ⟨hp_box, hp_cop12, _, hp_dn1, hp_n2dv, _, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hq_box, hq_cop12, _, hq_dn1, hq_n2dv, _, _⟩ := Finset.mem_filter.mp hq
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_box
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq_box
      obtain ⟨hpv, hpn₁⟩ := Finset.mem_product.mp hp1
      obtain ⟨hqv, hqn₁⟩ := Finset.mem_product.mp hq1
      obtain ⟨hpn₂, _⟩ := Finset.mem_product.mp hp2
      obtain ⟨hqn₂, _⟩ := Finset.mem_product.mp hq2
      have hpv1 : 1 ≤ p.1.1 := by have := (Finset.mem_Ioc.mp hpv).1; omega
      have hqv1 : 1 ≤ q.1.1 := by have := (Finset.mem_Ioc.mp hqv).1; omega
      have hpn₁1 : 1 ≤ p.1.2 := by have := (Finset.mem_Ioc.mp hpn₁).1; omega
      have hqn₁1 : 1 ≤ q.1.2 := by have := (Finset.mem_Ioc.mp hqn₁).1; omega
      have hpn₂1 : 1 ≤ p.2.1 := by have := (Finset.mem_Ioc.mp hpn₂).1; omega
      have hqn₂1 : 1 ≤ q.2.1 := by have := (Finset.mem_Ioc.mp hqn₂).1; omega
      have hpv_gt : V < (p.1.1 : ℝ) := by
        have h1 : (⌊V⌋₊ : ℝ) + 1 ≤ (p.1.1 : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hpv).1
        linarith [Nat.lt_floor_add_one V]
      have hpn₁2 : 2 ≤ p.1.2 := by
        have hfl : 1 ≤ ⌊N⌋₊ := Nat.le_floor (by exact_mod_cast hN)
        have := (Finset.mem_Ioc.mp hpn₁).1; omega
      have hqn₁2 : 2 ≤ q.1.2 := by
        have hfl : 1 ≤ ⌊N⌋₊ := Nat.le_floor (by exact_mod_cast hN)
        have := (Finset.mem_Ioc.mp hqn₁).1; omega
      have hcop_dn2 : Nat.Coprime (d * p.2.1) (u * p.1.1 * p.1.2) :=
        (hp_cond.2.2.1.symm.mul_right hp_dn1).mul_left
          ((hp_cond.2.2.2.1.mul_right (hp_n2dv.coprime_dvd_right (dvd_mul_left p.1.1 d))).mul_right hp_cop12.symm)
      have hcop_dn2' : Nat.Coprime (d * q.2.1) (u * q.1.1 * q.1.2) :=
        (hq_cond.2.2.1.symm.mul_right hq_dn1).mul_left
          ((hq_cond.2.2.2.1.mul_right (hq_n2dv.coprime_dvd_right (dvd_mul_left q.1.1 d))).mul_right hq_cop12.symm)
      set D_mod : ℕ := u * p.1.1 * q.1.1 * p.1.2 * q.1.2
      have hD_mod_pos : 1 ≤ D_mod :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hu1 hpv1) hqv1) hpn₁1) hqn₁1
      have : NeZero D_mod := ⟨by omega⟩
      set inv₁ : ℕ := (((d * p.2.1 : ℕ) : ZMod (u * p.1.1 * p.1.2))⁻¹).val
      set inv₂ : ℕ := (((d * q.2.1 : ℕ) : ZMod (u * q.1.1 * q.1.2))⁻¹).val
      set b₁ : ℤ := a' * (p.2.2 : ℤ) * ((p.1.2 : ℤ) - (p.2.1 : ℤ)) * (inv₁ : ℤ)
      set b₂ : ℤ := a' * (q.2.2 : ℤ) * ((q.1.2 : ℤ) - (q.2.1 : ℤ)) * (inv₂ : ℤ)
      set c_int : ℤ := b₁ * ((q.1.1 * q.1.2 : ℕ) : ℤ) - b₂ * ((p.1.1 * p.1.2 : ℕ) : ℤ)
      have hsum_eq :
          (∑ s ∈ (Finset.Icc 1 X_s).filter (fun s => Nat.Coprime s D_mod),
            SwitchSqrt.bumpC ((s : ℝ) / R) *
            (SwitchSqrt.eC (
              ((a' : ℝ) * (p.2.2 : ℝ) * (((p.1.2 : ℤ) - (p.2.1 : ℤ) : ℤ) : ℝ) *
                ((((d * p.2.1 * s : ℕ) : ZMod (p.1.2 * (u * p.1.1)))⁻¹).val : ℝ)) /
              ((p.1.2 * (u * p.1.1) : ℕ) : ℝ)) *
            starRingEnd ℂ (SwitchSqrt.eC (
              ((a' : ℝ) * (q.2.2 : ℝ) * (((q.1.2 : ℤ) - (q.2.1 : ℤ) : ℤ) : ℝ) *
                ((((d * q.2.1 * s : ℕ) : ZMod (q.1.2 * (u * q.1.1)))⁻¹).val : ℝ)) /
              ((q.1.2 * (u * q.1.1) : ℕ) : ℝ))))) =
          ∑ s ∈ (Finset.Icc 1 X_s).filter (fun s => Nat.Coprime s D_mod),
            SwitchSqrt.bumpC ((s : ℝ) / R) *
              SwitchSqrt.eC (((c_int : ℝ) * ((((s : ZMod D_mod)⁻¹).val : ℕ) : ℝ)) / (D_mod : ℝ)) := by
        apply Finset.sum_congr rfl; intro s hs
        have hcop_s : Nat.Coprime s D_mod := (Finset.mem_filter.mp hs).2
        rw [phase_diff_small_divisor hd1 hu1 hpv1 hqv1 hpn₁1 hqn₁1 hpn₂1 hqn₂1 hcop_dn2 hcop_dn2' hcop_s]
      rw [hsum_eq]
      have hw := hweil D_mod c_int R hR_pos X_s hXs_ge
      refine hw.trans ?_
      have hR_le_D : R ≤ (D_mod : ℝ) := by
        dsimp only [D_mod]; push_cast
        have h1 : U * V < (u : ℝ) * (p.1.1 : ℝ) := mul_lt_mul'' hu_gt hpv_gt hU_pos.le hV_pos.le
        have h2 : (1 : ℝ) ≤ (q.1.1 : ℝ) := by exact_mod_cast hqv1
        have h3 : (2 : ℝ) ≤ (p.1.2 : ℝ) := by exact_mod_cast hpn₁2
        have h4 : (2 : ℝ) ≤ (q.1.2 : ℝ) := by exact_mod_cast hqn₁2
        have h34 : (4 : ℝ) ≤ (p.1.2 : ℝ) * (q.1.2 : ℝ) := by nlinarith only [h3, h4]
        have h234 : (4 : ℝ) ≤ (q.1.1 : ℝ) * ((p.1.2 : ℝ) * (q.1.2 : ℝ)) :=
          (one_mul (4 : ℝ)).symm.trans_le (mul_le_mul h2 h34 (by norm_num) (by linarith only [h2]))
        have hprod : (U * V) * 4 ≤ ((u : ℝ) * (p.1.1 : ℝ)) * ((q.1.1 : ℝ) * ((p.1.2 : ℝ) * (q.1.2 : ℝ))) :=
          mul_le_mul h1.le h234 (by norm_num) (by positivity)
        have hUV_pos : 0 < U * V := mul_pos hU_pos hV_pos
        linarith only [hprod, hR_hi, hUV_pos,
          show ((u : ℝ) * (p.1.1 : ℝ)) * ((q.1.1 : ℝ) * ((p.1.2 : ℝ) * (q.1.2 : ℝ))) =
            (u : ℝ) * (p.1.1 : ℝ) * (q.1.1 : ℝ) * (p.1.2 : ℝ) * (q.1.2 : ℝ) by ring]
      have hgcd_le_D : (Nat.gcd c_int.natAbs D_mod : ℝ) ≤ (D_mod : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right c_int.natAbs D_mod)
      have hterm1_le : (R / (D_mod : ℝ)) * (Nat.gcd c_int.natAbs D_mod : ℝ) ≤
          Real.sqrt ((Nat.gcd c_int.natAbs D_mod : ℝ) * (D_mod : ℝ)) := by
        have hdiv1 : R / (D_mod : ℝ) ≤ 1 := div_le_one_of_le₀ hR_le_D (by positivity)
        have h1 : (R / (D_mod : ℝ)) * (Nat.gcd c_int.natAbs D_mod : ℝ) ≤ (Nat.gcd c_int.natAbs D_mod : ℝ) :=
          (mul_le_mul_of_nonneg_right hdiv1 (Nat.cast_nonneg _)).trans_eq (one_mul _)
        have h2 : (Nat.gcd c_int.natAbs D_mod : ℝ) ≤
            Real.sqrt ((Nat.gcd c_int.natAbs D_mod : ℝ) * (D_mod : ℝ)) := by
          have hsq : (Nat.gcd c_int.natAbs D_mod : ℝ) ^ 2 ≤
              (Nat.gcd c_int.natAbs D_mod : ℝ) * (D_mod : ℝ) := by
            rw [sq]; exact mul_le_mul_of_nonneg_left hgcd_le_D (Nat.cast_nonneg _)
          exact (Real.sqrt_sq (Nat.cast_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
        exact h1.trans h2
      have hgcd_bd : (Nat.gcd c_int.natAbs D_mod : ℝ) ≤ (gBound u p q : ℝ) := by
        have hnat := gcd_c_int_le (a' := a') (h := p.2.2) (h' := q.2.2)
          hd1 hu1 hpv1 hqv1 hpn₁1 hqn₁1 hpn₂1 hqn₂1 hcop_dn2 hcop_dn2'
        exact Nat.cast_le.mpr hnat
      have hsqrt_mono : Real.sqrt ((Nat.gcd c_int.natAbs D_mod : ℝ) * (D_mod : ℝ)) ≤
          Real.sqrt ((gBound u p q : ℝ) * (D_mod : ℝ)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hgcd_bd (Nat.cast_nonneg _))
      calc C_w * (D_mod.divisors.card : ℝ) *
            ((R / (D_mod : ℝ)) * (Nat.gcd c_int.natAbs D_mod : ℝ) +
              Real.sqrt ((Nat.gcd c_int.natAbs D_mod : ℝ) * (D_mod : ℝ)))
          ≤ C_w * (D_mod.divisors.card : ℝ) *
            (2 * Real.sqrt ((Nat.gcd c_int.natAbs D_mod : ℝ) * (D_mod : ℝ))) :=
            mul_le_mul_of_nonneg_left (by linarith only [hterm1_le]) (by positivity)
        _ ≤ C_w * (D_mod.divisors.card : ℝ) * (2 * Real.sqrt ((gBound u p q : ℝ) * (D_mod : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_mono (by norm_num)) (by positivity)
        _ = 2 * C_w * ((D_mod.divisors.card : ℝ) * Real.sqrt ((gBound u p q : ℝ) * (D_mod : ℝ))) := by ring



private lemma small_divisor_per_d_bound
    {a' : ℤ} (ha' : a' ≠ 0) {C_w : ℝ} (hCw : 0 < C_w)
    (hweil : ∀ (q : ℕ) [NeZero q] (b : ℤ) (M : ℝ), 0 < M → ∀ (N_s : ℕ), 3 * M ≤ (N_s : ℝ) →
      ‖∑ n ∈ (Finset.Icc 1 N_s).filter (fun n : ℕ => Nat.Coprime n q),
          SwitchSqrt.bumpC ((n : ℝ) / M) *
            SwitchSqrt.eC (((b : ℝ) * ((((n : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ))‖ ≤
        C_w * (q.divisors.card : ℝ) *
          ((M / (q : ℝ)) * (Nat.gcd b.natAbs q : ℝ) + Real.sqrt ((Nat.gcd b.natAbs q : ℝ) * (q : ℝ))))
    {D U V R N Δ T_div ξ : ℝ} {d H₂ : ℕ}
    (hD : (1 : ℝ) / 2 ≤ D) (hU : (1 : ℝ) / 2 ≤ U) (hV : (1 : ℝ) / 2 ≤ V) (hR : (1 : ℝ) / 2 ≤ R)
    (hR_lo : U * V ≤ R) (hR_hi : R ≤ 2 * U * V) (hN : 1 ≤ N)
    (hd1 : 1 ≤ d) (hd_lo : D / 2 < (d : ℝ)) (hΔ : 0 < Δ) (hH₂ : 1 ≤ H₂) (hT1 : 1 ≤ T_div)
    (hT : ∀ m : ℕ, 1 ≤ m →
      (m : ℝ) ≤ max (32 * (a'.natAbs : ℝ) * (H₂ : ℝ) * V * N ^ 3) (32 * U * V ^ 2 * N ^ 2) →
      (m.divisors.card : ℝ) ≤ T_div)
    {a : ℤ} {lam : ℕ → ℕ → ℂ} {c : ℕ → ℕ → ℕ → ℂ} {α : ℕ → ℂ}
    (hlam : ∀ q r : ℕ, 1 ≤ q → 1 ≤ r → ‖lam q r‖ ≤ 1)
    (hc : ∀ q u v : ℕ, 1 ≤ q → 1 ≤ u → 1 ≤ v → ‖c q u v‖ ≤ 1)
    (hα : ∀ n : ℕ, 1 ≤ n → ‖α n‖ ≤ 1)
    (hlam_conv : ∀ r₂ ∈ dyadicIoc R,
      lam d r₂ = ∑ u ∈ dyadicIoc U, ∑ v ∈ dyadicIoc V, if u * v = r₂ then c d u v else 0) :
    ‖∑ r₁ ∈ (dyadicIoc R).filter (fun r₁ => Nat.Coprime r₁ a.natAbs),
      ∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ =>
          Nat.Coprime r₂ a.natAbs ∧ Nat.Coprime r₁ r₂ ∧ Nat.Coprime r₂ d),
        (lam d r₁ * starRingEnd ℂ (lam d r₂) *
          SwitchSqrt.eC (-(ξ * Real.log (r₁ : ℝ))) * SwitchSqrt.eC (-(ξ * Real.log (r₂ : ℝ))) /
          ((d * r₁ * r₂ : ℕ) : ℂ)) *
        ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (d * r₁)),
          ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ =>
              Nat.Coprime n₂ (d * r₂) ∧ Nat.Coprime n₁ n₂ ∧
              (d : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
            α n₁ * starRingEnd ℂ (α n₂) *
            ∑ h ∈ Finset.Icc 1 H₂,
              SwitchSqrt.eC (ξ * Real.log (h : ℝ)) *
              SwitchSqrt.eC (
                ((a' : ℝ) * (h : ℝ) * (((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) *
                  ((((d * n₂ * r₁ : ℕ) : ZMod (n₁ * r₂))⁻¹).val : ℝ)) / ((n₁ * r₂ : ℕ) : ℝ))‖ ≤
      (4 / (D * V)) *
        (36 * Real.sqrt (N * (4 * N / D + 1) * (H₂ : ℝ) * V) * T_div ^ 3 +
         160 * Real.sqrt C_w * Real.sqrt (a'.natAbs : ℝ) *
           N ^ ((5 : ℝ) / 2) * (H₂ : ℝ) * V * Real.sqrt (1 + Real.log (4 * V * N)) * T_div ^ 4 /
           (D * U ^ ((1 : ℝ) / 4))) := by
  have hD_pos : 0 < D := by linarith only [hD]
  have hU_pos : 0 < U := by linarith only [hU]
  have hV_pos : 0 < V := by linarith only [hV]
  have hR_pos : 0 < R := by nlinarith only [hU_pos, hV_pos, hR_lo]
  have hN_pos : 0 < N := by linarith only [hN]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hT_nn : 0 ≤ T_div := by linarith only [hT1]
  set Rset₁ := (dyadicIoc R).filter (fun r₁ => Nat.Coprime r₁ a.natAbs)
  set Pset := sdPset V N d H₂
  let Inner : ℕ → ℕ → ℂ := sdInner a a' V R N Δ ξ d H₂ c α
  rw [small_divisor_per_d_rew hV hd1 hΔ hlam_conv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

  have hcs : ‖∑ u ∈ dyadicIoc U, ∑ s ∈ Rset₁,
        (lam d s * SwitchSqrt.eC (-(ξ * Real.log (s : ℝ))) *
          SwitchSqrt.eC (-(ξ * Real.log (u : ℝ))) / ((u * s : ℕ) : ℂ)) * Inner u s‖ ^ 2 ≤
      (4 / (U * R)) * ∑ u ∈ dyadicIoc U, ∑ s ∈ Rset₁, ‖Inner u s‖ ^ 2 := by
    have hprod : ∑ u ∈ dyadicIoc U, ∑ s ∈ Rset₁,
          (lam d s * SwitchSqrt.eC (-(ξ * Real.log (s : ℝ))) *
            SwitchSqrt.eC (-(ξ * Real.log (u : ℝ))) / ((u * s : ℕ) : ℂ)) * Inner u s =
        ∑ us ∈ dyadicIoc U ×ˢ Rset₁,
          (lam d us.2 * SwitchSqrt.eC (-(ξ * Real.log (us.2 : ℝ))) *
            SwitchSqrt.eC (-(ξ * Real.log (us.1 : ℝ))) / ((us.1 * us.2 : ℕ) : ℂ)) * Inner us.1 us.2 :=
      (Finset.sum_product (dyadicIoc U) Rset₁
        (fun us => (lam d us.2 * SwitchSqrt.eC (-(ξ * Real.log (us.2 : ℝ))) *
          SwitchSqrt.eC (-(ξ * Real.log (us.1 : ℝ))) / ((us.1 * us.2 : ℕ) : ℂ)) * Inner us.1 us.2)).symm
    rw [hprod]
    have htri : ‖∑ us ∈ dyadicIoc U ×ˢ Rset₁,
          (lam d us.2 * SwitchSqrt.eC (-(ξ * Real.log (us.2 : ℝ))) *
            SwitchSqrt.eC (-(ξ * Real.log (us.1 : ℝ))) / ((us.1 * us.2 : ℕ) : ℂ)) * Inner us.1 us.2‖ ≤
        ∑ us ∈ dyadicIoc U ×ˢ Rset₁,
          ‖lam d us.2 * SwitchSqrt.eC (-(ξ * Real.log (us.2 : ℝ))) *
            SwitchSqrt.eC (-(ξ * Real.log (us.1 : ℝ))) / ((us.1 * us.2 : ℕ) : ℂ)‖ * ‖Inner us.1 us.2‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _)
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq (dyadicIoc U ×ˢ Rset₁)
        (fun us => ‖lam d us.2 * SwitchSqrt.eC (-(ξ * Real.log (us.2 : ℝ))) *
          SwitchSqrt.eC (-(ξ * Real.log (us.1 : ℝ))) / ((us.1 * us.2 : ℕ) : ℂ)‖)
        (fun us => ‖Inner us.1 us.2‖))
    rw [Finset.sum_product (f := fun us : ℕ × ℕ => ‖Inner us.1 us.2‖ ^ 2)] at hsq
    refine hsq.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hper_us : ∀ us ∈ dyadicIoc U ×ˢ Rset₁,
        ‖lam d us.2 * SwitchSqrt.eC (-(ξ * Real.log (us.2 : ℝ))) *
          SwitchSqrt.eC (-(ξ * Real.log (us.1 : ℝ))) / ((us.1 * us.2 : ℕ) : ℂ)‖ ^ 2 ≤
        1 / (U * R) ^ 2 := by
      intro us hus
      obtain ⟨hu, hs⟩ := Finset.mem_product.mp hus
      have hu_gt : U < (us.1 : ℝ) := by
        have h1 : (⌊U⌋₊ : ℝ) + 1 ≤ (us.1 : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hu).1
        linarith [Nat.lt_floor_add_one U]
      have hs_dy := (Finset.mem_filter.mp hs).1
      have hs1 : 1 ≤ us.2 := by have := (Finset.mem_Ioc.mp hs_dy).1; omega
      have hs_gt : R < (us.2 : ℝ) := by
        have h1 : (⌊R⌋₊ : ℝ) + 1 ≤ (us.2 : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hs_dy).1
        linarith [Nat.lt_floor_add_one R]
      rw [norm_div, norm_mul, norm_mul, SwitchSqrt.norm_eC, SwitchSqrt.norm_eC, mul_one, mul_one,
        Complex.norm_natCast]
      have hle : ‖lam d us.2‖ / ((us.1 * us.2 : ℕ) : ℝ) ≤ 1 / (U * R) := by
        refine div_le_div₀ zero_le_one (hlam d us.2 hd1 hs1) (by positivity) ?_
        push_cast; exact (mul_lt_mul'' hu_gt hs_gt hU_pos.le hR_pos.le).le
      exact (pow_le_pow_left₀ (by positivity) hle 2).trans_eq (by rw [div_pow, one_pow])
    have hcard_U : ((dyadicIoc U).card : ℝ) ≤ 2 * U := by
      unfold dyadicIoc; rw [Nat.card_Ioc]
      exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
    have hcard_R1 : (Rset₁.card : ℝ) ≤ 2 * R := by
      have h1 : (Rset₁.card : ℝ) ≤ ((dyadicIoc R).card : ℝ) :=
        by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      unfold dyadicIoc at h1; rw [Nat.card_Ioc] at h1
      exact h1.trans ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity)))
    calc ∑ us ∈ dyadicIoc U ×ˢ Rset₁, ‖_‖ ^ 2
        ≤ ∑ _us ∈ dyadicIoc U ×ˢ Rset₁, (1 / (U * R) ^ 2) := Finset.sum_le_sum hper_us
      _ = ((dyadicIoc U).card : ℝ) * (Rset₁.card : ℝ) * (1 / (U * R) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul]
      _ ≤ (2 * U) * (2 * R) * (1 / (U * R) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hcard_U hcard_R1 (Nat.cast_nonneg _) (by positivity)) (by positivity)
      _ = 4 / (U * R) := by field_simp [hU_pos.ne', hR_pos.ne']; ring

  set X_s : ℕ := ⌊3 * R⌋₊ + 1
  have hsm : ∑ u ∈ dyadicIoc U, ∑ s ∈ Rset₁, ‖Inner u s‖ ^ 2 ≤
      ∑ u ∈ dyadicIoc U, ∑ s ∈ Finset.Icc 1 X_s, SwitchSqrt.bumpFun ((s : ℝ) / R) * ‖Inner u s‖ ^ 2 := by
    refine Finset.sum_le_sum fun u _ => ?_
    have hsub : Rset₁ ⊆ Finset.Icc 1 X_s := fun s hs => by
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hs).1
      have hle : ⌊2 * R⌋₊ ≤ ⌊3 * R⌋₊ := Nat.floor_mono (by linarith only [hR_pos])
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    refine (Finset.sum_le_sum fun s hs => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg (SwitchSqrt.bumpFun_nonneg _) (sq_nonneg _))
    have hs_dy := (Finset.mem_filter.mp hs).1
    have hlo : 1 ≤ (s : ℝ) / R := by
      rw [one_le_div hR_pos]
      have h1 : (⌊R⌋₊ : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hs_dy).1
      linarith [Nat.lt_floor_add_one R]
    have hhi : (s : ℝ) / R ≤ 2 := by
      rw [div_le_iff₀ hR_pos]
      exact (Nat.cast_le.mpr (Finset.mem_Ioc.mp hs_dy).2).trans (Nat.floor_le (by positivity))
    rw [SwitchSqrt.bumpFun_eq_one hlo hhi, one_mul]
  let Cu : ((ℕ × ℕ) × (ℕ × ℕ)) → ((ℕ × ℕ) × (ℕ × ℕ)) → ℤ := fun p q =>
    a' * ((p.2.2 : ℤ) * ((p.1.2 : ℤ) - (p.2.1 : ℤ)) * (q.2.1 : ℤ) * (q.1.1 : ℤ) * (q.1.2 : ℤ) -
      (q.2.2 : ℤ) * ((q.1.2 : ℤ) - (q.2.1 : ℤ)) * (p.2.1 : ℤ) * (p.1.1 : ℤ) * (p.1.2 : ℤ))
  let gBound : ℕ → ((ℕ × ℕ) × (ℕ × ℕ)) → ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ := fun u p q =>
    Nat.gcd (Cu p q).natAbs u *
    Nat.gcd (a'.natAbs * p.2.2 * ((p.1.2 : ℤ) - (p.2.1 : ℤ)).natAbs * (q.1.1 * q.1.2)) (p.1.1 * p.1.2) *
    Nat.gcd (a'.natAbs * q.2.2 * ((q.1.2 : ℤ) - (q.2.1 : ℤ)).natAbs * (p.1.1 * p.1.2)) (q.1.1 * q.1.2)
  have hexp_bd := small_divisor_per_d_weil (a := a) (a' := a') (Δ := Δ) (ξ := ξ) (H₂ := H₂)
    hCw hweil hU hV hR hR_lo hR_hi hN hd1 hc hα

  have hdiag_tot : (∑ u ∈ dyadicIoc U, ∑ p ∈ Pset, ∑ q ∈ Pset, if Cu p q = 0 then 5 * R else 0) ≤
      1280 * U * R * V * N * (4 * N / D + 1) * (H₂ : ℝ) * T_div ^ 6 := by
    set Pset_diag := ((dyadicIoc V ×ˢ dyadicIoc N) ×ˢ (dyadicIoc N ×ˢ Finset.Icc 1 H₂)).filter
      (fun p => Nat.Coprime p.1.2 p.2.1 ∧ (d : ℤ) ∣ ((p.1.2 : ℤ) - (p.2.1 : ℤ)) ∧ p.1.2 ≠ p.2.1)
    have hP_sub : Pset ⊆ Pset_diag := fun p hp => by
      obtain ⟨hbox, h1, _, _, _, h2, h3⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hbox, h1, h2, h3⟩
    have hT_diag : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ max (8 * V * N ^ 2) (2 * N * (H₂ : ℝ)) →
        (m.divisors.card : ℝ) ≤ T_div := by
      intro m hm1 hmle
      refine hT m hm1 (hmle.trans (le_trans ?_ (le_max_left _ _)))
      have ha1 : (1 : ℝ) ≤ (a'.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr ha'
      have hH1 : (1 : ℝ) ≤ (H₂ : ℝ) := by exact_mod_cast hH₂
      apply max_le
      · have hN23 : N ^ 2 ≤ N ^ 3 := by nlinarith only [hN, sq_nonneg N]
        have h1 : 8 * V * N ^ 2 ≤ 32 * 1 * 1 * V * N ^ 3 := by nlinarith only [hN23, hV_pos, sq_nonneg N]
        have h2 : 32 * 1 * 1 * V * N ^ 3 ≤ 32 * (a'.natAbs : ℝ) * (H₂ : ℝ) * V * N ^ 3 := by
          have : (1 : ℝ) ≤ (a'.natAbs : ℝ) * (H₂ : ℝ) := by nlinarith
          nlinarith [show (0 : ℝ) ≤ V * N ^ 3 by positivity]
        linarith
      · have h1 : 2 * N * (H₂ : ℝ) ≤ 32 * 1 * (H₂ : ℝ) * ((1 : ℝ) / 2) * N ^ 3 := by
          have : N ≤ N ^ 3 := by nlinarith [sq_nonneg N]
          nlinarith
        have h2 : 32 * 1 * (H₂ : ℝ) * ((1 : ℝ) / 2) * N ^ 3 ≤
            32 * (a'.natAbs : ℝ) * (H₂ : ℝ) * V * N ^ 3 := by
          have : (1 : ℝ) / 2 ≤ (a'.natAbs : ℝ) * V := by nlinarith
          nlinarith [show (0 : ℝ) ≤ (H₂ : ℝ) * N ^ 3 by positivity]
        linarith
    have hdiag_pq : (∑ p ∈ Pset, ∑ q ∈ Pset, if Cu p q = 0 then (1 : ℝ) else 0) ≤
        128 * V * N * (2 * N / (d : ℝ) + 1) * (H₂ : ℝ) * T_div ^ 5 := by
      have hcard_eq : (∑ p ∈ Pset, ∑ q ∈ Pset, if Cu p q = 0 then (1 : ℝ) else 0) =
          (((Pset ×ˢ Pset).filter (fun pq =>
            (pq.1.2.2 : ℤ) * ((pq.1.1.2 : ℤ) - (pq.1.2.1 : ℤ)) * (pq.2.2.1 : ℤ) * (pq.2.1.1 : ℤ) * (pq.2.1.2 : ℤ) =
            (pq.2.2.2 : ℤ) * ((pq.2.1.2 : ℤ) - (pq.2.2.1 : ℤ)) * (pq.1.2.1 : ℤ) * (pq.1.1.1 : ℤ) * (pq.1.1.2 : ℤ))).card : ℝ) := by
        rw [← Finset.sum_product Pset Pset (fun pq => if Cu pq.1 pq.2 = 0 then (1 : ℝ) else 0),
          Finset.card_filter, Nat.cast_sum]
        apply Finset.sum_congr rfl; intro pq _
        have hiff : Cu pq.1 pq.2 = 0 ↔
            (pq.1.2.2 : ℤ) * ((pq.1.1.2 : ℤ) - (pq.1.2.1 : ℤ)) * (pq.2.2.1 : ℤ) * (pq.2.1.1 : ℤ) * (pq.2.1.2 : ℤ) =
            (pq.2.2.2 : ℤ) * ((pq.2.1.2 : ℤ) - (pq.2.2.1 : ℤ)) * (pq.1.2.1 : ℤ) * (pq.1.1.1 : ℤ) * (pq.1.1.2 : ℤ) := by
          dsimp only [Cu]; rw [mul_eq_zero, or_iff_right ha', sub_eq_zero]
        by_cases hc : Cu pq.1 pq.2 = 0
        · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]; simp
        · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff.mpr h))]; simp
      rw [hcard_eq]
      have hsub_prod : (Pset ×ˢ Pset).filter (fun pq =>
            (pq.1.2.2 : ℤ) * ((pq.1.1.2 : ℤ) - (pq.1.2.1 : ℤ)) * (pq.2.2.1 : ℤ) * (pq.2.1.1 : ℤ) * (pq.2.1.2 : ℤ) =
            (pq.2.2.2 : ℤ) * ((pq.2.1.2 : ℤ) - (pq.2.2.1 : ℤ)) * (pq.1.2.1 : ℤ) * (pq.1.1.1 : ℤ) * (pq.1.1.2 : ℤ)) ⊆
          (Pset_diag ×ˢ Pset_diag).filter (fun pq =>
            (pq.1.2.2 : ℤ) * ((pq.1.1.2 : ℤ) - (pq.1.2.1 : ℤ)) * (pq.2.2.1 : ℤ) * (pq.2.1.1 : ℤ) * (pq.2.1.2 : ℤ) =
            (pq.2.2.2 : ℤ) * ((pq.2.1.2 : ℤ) - (pq.2.2.1 : ℤ)) * (pq.1.2.1 : ℤ) * (pq.1.1.1 : ℤ) * (pq.1.1.2 : ℤ)) :=
        Finset.filter_subset_filter _ (Finset.product_subset_product hP_sub hP_sub)
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub_prod)).trans
        (small_divisor_diag_count hV hN hd1 hH₂ hT_nn hT_diag)
    have hcard_U : ((dyadicIoc U).card : ℝ) ≤ 2 * U := by
      unfold dyadicIoc; rw [Nat.card_Ioc]
      exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
    have hconst : (∑ u ∈ dyadicIoc U, ∑ p ∈ Pset, ∑ q ∈ Pset, if Cu p q = 0 then 5 * R else 0) =
        ((dyadicIoc U).card : ℝ) * (5 * R) * (∑ p ∈ Pset, ∑ q ∈ Pset, if Cu p q = 0 then (1 : ℝ) else 0) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      congr 1
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _
      split_ifs <;> ring
    rw [hconst]
    have hd_inv : 2 * N / (d : ℝ) + 1 ≤ 4 * N / D + 1 := by
      have h1 : 2 * N / (d : ℝ) ≤ 2 * N / (D / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hd_lo.le
      have h2 : 2 * N / (D / 2) = 4 * N / D := by field_simp [hD_pos.ne']; ring
      linarith
    have hT56 : T_div ^ 5 ≤ T_div ^ 6 := by
      have : T_div ^ 5 * 1 ≤ T_div ^ 5 * T_div := mul_le_mul_of_nonneg_left hT1 (by positivity)
      linarith [show T_div ^ 5 * T_div = T_div ^ 6 by ring]
    calc ((dyadicIoc U).card : ℝ) * (5 * R) * (∑ p ∈ Pset, ∑ q ∈ Pset, if Cu p q = 0 then (1 : ℝ) else 0)
        ≤ (2 * U) * (5 * R) * (128 * V * N * (2 * N / (d : ℝ) + 1) * (H₂ : ℝ) * T_div ^ 5) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hcard_U (by positivity)) hdiag_pq
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (by positivity)
      _ ≤ (2 * U) * (5 * R) * (128 * V * N * (4 * N / D + 1) * (H₂ : ℝ) * T_div ^ 6) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 := mul_le_mul_of_nonneg_left hd_inv (show (0 : ℝ) ≤ 128 * V * N by positivity)
          have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) H₂)
          exact mul_le_mul h2 hT56 (by positivity) (by positivity)
      _ = 1280 * U * R * V * N * (4 * N / D + 1) * (H₂ : ℝ) * T_div ^ 6 := by ring
  have hoff_tot : (2 * C_w) * ∑ u ∈ dyadicIoc U, ∑ p ∈ Pset, ∑ q ∈ Pset,
        (if Cu p q ≠ 0 then
          ((u * p.1.1 * q.1.1 * p.1.2 * q.1.2).divisors.card : ℝ) *
          Real.sqrt ((gBound u p q : ℝ) * ((u * p.1.1 * q.1.1 * p.1.2 * q.1.2 : ℕ) : ℝ))
        else 0) ≤
      24576 * C_w * (a'.natAbs : ℝ) * U ^ ((3 : ℝ) / 2) * V ^ 3 * N ^ 5 * (H₂ : ℝ) ^ 2 / D ^ 2 *
        (1 + Real.log (4 * V * N)) * T_div ^ 8 := by
    have hoff := small_divisor_offdiag_gcd_sum ha' hU hV hN hd1 hH₂ hT1 hT
    have hlog_nn : 0 ≤ 1 + Real.log (4 * V * N) := by
      have h41 : (1 : ℝ) ≤ 4 * V * N := by nlinarith only [hV, hN]
      linarith only [Real.log_nonneg h41]
    have hd2_le : 1 / (d : ℝ) ^ 2 ≤ 4 / D ^ 2 := by
      have h1 : (D / 2) ^ 2 ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hd_lo.le 2
      have h2 : 1 / (d : ℝ) ^ 2 ≤ 1 / (D / 2) ^ 2 := div_le_div_of_nonneg_left zero_le_one (by positivity) h1
      have h3 : 1 / (D / 2) ^ 2 = 4 / D ^ 2 := by field_simp [hD_pos.ne']; ring
      linarith
    calc (2 * C_w) * _
        ≤ (2 * C_w) * (3072 * (a'.natAbs : ℝ) * U ^ ((3 : ℝ) / 2) * V ^ 3 * N ^ 5 * (H₂ : ℝ) ^ 2 / (d : ℝ) ^ 2 *
            (1 + Real.log (4 * V * N)) * T_div ^ 8) := mul_le_mul_of_nonneg_left hoff (by positivity)
      _ = (6144 * C_w * (a'.natAbs : ℝ) * U ^ ((3 : ℝ) / 2) * V ^ 3 * N ^ 5 * (H₂ : ℝ) ^ 2 *
            (1 + Real.log (4 * V * N)) * T_div ^ 8) * (1 / (d : ℝ) ^ 2) := by ring
      _ ≤ (6144 * C_w * (a'.natAbs : ℝ) * U ^ ((3 : ℝ) / 2) * V ^ 3 * N ^ 5 * (H₂ : ℝ) ^ 2 *
            (1 + Real.log (4 * V * N)) * T_div ^ 8) * (4 / D ^ 2) :=
          mul_le_mul_of_nonneg_left hd2_le (by positivity)
      _ = 24576 * C_w * (a'.natAbs : ℝ) * U ^ ((3 : ℝ) / 2) * V ^ 3 * N ^ 5 * (H₂ : ℝ) ^ 2 / D ^ 2 *
            (1 + Real.log (4 * V * N)) * T_div ^ 8 := by ring

  set A_bd : ℝ := 72 * Real.sqrt (N * (4 * N / D + 1) * (H₂ : ℝ) * V) * T_div ^ 3
  set B_bd : ℝ := 320 * Real.sqrt C_w * Real.sqrt (a'.natAbs : ℝ) *
    N ^ ((5 : ℝ) / 2) * (H₂ : ℝ) * V * Real.sqrt (1 + Real.log (4 * V * N)) * T_div ^ 4 /
    (D * U ^ ((1 : ℝ) / 4))
  have hlog_nn : 0 ≤ 1 + Real.log (4 * V * N) := by
    have h41 : (1 : ℝ) ≤ 4 * V * N := by nlinarith only [hV, hN]
    linarith only [Real.log_nonneg h41]
  have hA_nn : 0 ≤ A_bd := by dsimp only [A_bd]; positivity
  have hB_nn : 0 ≤ B_bd := by dsimp only [B_bd]; positivity
  have hsq_A : (4 / (U * R)) * (1280 * U * R * V * N * (4 * N / D + 1) * (H₂ : ℝ) * T_div ^ 6) ≤ A_bd ^ 2 := by
    have hL : (4 / (U * R)) * (1280 * U * R * V * N * (4 * N / D + 1) * (H₂ : ℝ) * T_div ^ 6) =
        5120 * (N * (4 * N / D + 1) * (H₂ : ℝ) * V) * T_div ^ 6 := by
      field_simp [hU_pos.ne', hR_pos.ne']; ring
    have hR : A_bd ^ 2 = 5184 * (N * (4 * N / D + 1) * (H₂ : ℝ) * V) * T_div ^ 6 := by
      dsimp only [A_bd]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [hL, hR]
    have hnn : 0 ≤ (N * (4 * N / D + 1) * (H₂ : ℝ) * V) * T_div ^ 6 := by positivity
    linarith only [hnn]
  have hsq_B : (4 / (U * R)) *
      (24576 * C_w * (a'.natAbs : ℝ) * U ^ ((3 : ℝ) / 2) * V ^ 3 * N ^ 5 * (H₂ : ℝ) ^ 2 / D ^ 2 *
        (1 + Real.log (4 * V * N)) * T_div ^ 8) ≤ B_bd ^ 2 := by
    have hUR_ge : U ^ 2 * V ≤ U * R := by nlinarith only [hU_pos, hR_lo]
    have hinv_UR : 4 / (U * R) ≤ 4 / (U ^ 2 * V) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hUR_ge
    have h1 : (4 / (U * R)) *
        (24576 * C_w * (a'.natAbs : ℝ) * U ^ ((3 : ℝ) / 2) * V ^ 3 * N ^ 5 * (H₂ : ℝ) ^ 2 / D ^ 2 *
          (1 + Real.log (4 * V * N)) * T_div ^ 8) ≤
        (4 / (U ^ 2 * V)) *
        (24576 * C_w * (a'.natAbs : ℝ) * U ^ ((3 : ℝ) / 2) * V ^ 3 * N ^ 5 * (H₂ : ℝ) ^ 2 / D ^ 2 *
          (1 + Real.log (4 * V * N)) * T_div ^ 8) :=
      mul_le_mul_of_nonneg_right hinv_UR (by positivity)
    have hU_pow : U ^ ((3 : ℝ) / 2) / U ^ 2 = 1 / (U ^ ((1 : ℝ) / 4)) ^ 2 := by
      rw [← Real.rpow_natCast U 2, ← Real.rpow_sub hU_pos, ← Real.rpow_natCast (U ^ ((1 : ℝ) / 4)) 2,
        ← Real.rpow_mul hU_pos.le, one_div, ← Real.rpow_neg hU_pos.le]
      congr 1; norm_num
    have hN_pow : (N ^ ((5 : ℝ) / 2)) ^ 2 = N ^ 5 := by
      rw [← Real.rpow_natCast (N ^ ((5 : ℝ) / 2)) 2, ← Real.rpow_mul hN_pos.le, ← Real.rpow_natCast N 5]
      congr 1; norm_num
    have hB_sq : B_bd ^ 2 =
        102400 * C_w * (a'.natAbs : ℝ) * (1 / (U ^ ((1 : ℝ) / 4)) ^ 2) * V ^ 2 * N ^ 5 * (H₂ : ℝ) ^ 2 / D ^ 2 *
          (1 + Real.log (4 * V * N)) * T_div ^ 8 := by
      dsimp only [B_bd]
      rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt hCw.le, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hlog_nn, hN_pow]
      have hD0 : D ≠ 0 := hD_pos.ne'
      have hU40 : U ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hU_pos _).ne'
      field_simp [hD0, hU40]; ring
    have hmid : (4 / (U ^ 2 * V)) *
        (24576 * C_w * (a'.natAbs : ℝ) * U ^ ((3 : ℝ) / 2) * V ^ 3 * N ^ 5 * (H₂ : ℝ) ^ 2 / D ^ 2 *
          (1 + Real.log (4 * V * N)) * T_div ^ 8) =
        98304 * C_w * (a'.natAbs : ℝ) * (1 / (U ^ ((1 : ℝ) / 4)) ^ 2) * V ^ 2 * N ^ 5 * (H₂ : ℝ) ^ 2 / D ^ 2 *
          (1 + Real.log (4 * V * N)) * T_div ^ 8 := by
      rw [← hU_pow]
      have hU0 : U ≠ 0 := hU_pos.ne'
      have hV0 : V ≠ 0 := hV_pos.ne'
      have hD0 : D ≠ 0 := hD_pos.ne'
      field_simp [hU0, hV0, hD0]; ring
    refine h1.trans ?_
    rw [hmid, hB_sq]
    set M_val : ℝ := C_w * (a'.natAbs : ℝ) * (1 / (U ^ ((1 : ℝ) / 4)) ^ 2) * V ^ 2 * N ^ 5 * (H₂ : ℝ) ^ 2 / D ^ 2 *
        (1 + Real.log (4 * V * N)) * T_div ^ 8
    have hnn : 0 ≤ M_val := by dsimp only [M_val]; positivity
    have h98 : 98304 * C_w * (a'.natAbs : ℝ) * (1 / (U ^ ((1 : ℝ) / 4)) ^ 2) * V ^ 2 * N ^ 5 * (H₂ : ℝ) ^ 2 / D ^ 2 *
        (1 + Real.log (4 * V * N)) * T_div ^ 8 = 98304 * M_val := by dsimp only [M_val]; ring
    have h102 : 102400 * C_w * (a'.natAbs : ℝ) * (1 / (U ^ ((1 : ℝ) / 4)) ^ 2) * V ^ 2 * N ^ 5 * (H₂ : ℝ) ^ 2 / D ^ 2 *
        (1 + Real.log (4 * V * N)) * T_div ^ 8 = 102400 * M_val := by dsimp only [M_val]; ring
    rw [h98, h102]
    linarith only [hnn]
  have hS_norm : ‖∑ u ∈ dyadicIoc U, ∑ s ∈ Rset₁,
      (lam d s * SwitchSqrt.eC (-(ξ * Real.log (s : ℝ))) *
        SwitchSqrt.eC (-(ξ * Real.log (u : ℝ))) / ((u * s : ℕ) : ℂ)) * Inner u s‖ ≤ A_bd + B_bd := by
    have hsq_tot : ‖∑ u ∈ dyadicIoc U, ∑ s ∈ Rset₁,
        (lam d s * SwitchSqrt.eC (-(ξ * Real.log (s : ℝ))) *
          SwitchSqrt.eC (-(ξ * Real.log (u : ℝ))) / ((u * s : ℕ) : ℂ)) * Inner u s‖ ^ 2 ≤ (A_bd + B_bd) ^ 2 := by
      calc ‖_‖ ^ 2
          ≤ (4 / (U * R)) * ∑ u ∈ dyadicIoc U, ∑ s ∈ Rset₁, ‖Inner u s‖ ^ 2 := hcs
        _ ≤ (4 / (U * R)) * ((1280 * U * R * V * N * (4 * N / D + 1) * (H₂ : ℝ) * T_div ^ 6) +
              (24576 * C_w * (a'.natAbs : ℝ) * U ^ ((3 : ℝ) / 2) * V ^ 3 * N ^ 5 * (H₂ : ℝ) ^ 2 / D ^ 2 *
                (1 + Real.log (4 * V * N)) * T_div ^ 8)) :=
            mul_le_mul_of_nonneg_left (hsm.trans (hexp_bd.trans (add_le_add hdiag_tot hoff_tot))) (by positivity)
        _ = (4 / (U * R)) * (1280 * U * R * V * N * (4 * N / D + 1) * (H₂ : ℝ) * T_div ^ 6) +
            (4 / (U * R)) * (24576 * C_w * (a'.natAbs : ℝ) * U ^ ((3 : ℝ) / 2) * V ^ 3 * N ^ 5 * (H₂ : ℝ) ^ 2 / D ^ 2 *
              (1 + Real.log (4 * V * N)) * T_div ^ 8) := mul_add _ _ _
        _ ≤ A_bd ^ 2 + B_bd ^ 2 := add_le_add hsq_A hsq_B
        _ ≤ (A_bd + B_bd) ^ 2 := by nlinarith only [hA_nn, hB_nn]
    exact le_of_sq_le_sq hsq_tot (add_nonneg hA_nn hB_nn)
  have hdV_le : 1 / ((d : ℝ) * V) ≤ 2 / (D * V) := by
    have h1 : (D / 2) * V ≤ (d : ℝ) * V := mul_le_mul_of_nonneg_right hd_lo.le hV_pos.le
    have h2 : 1 / ((d : ℝ) * V) ≤ 1 / ((D / 2) * V) := div_le_div_of_nonneg_left zero_le_one (by positivity) h1
    have h3 : 1 / ((D / 2) * V) = 2 / (D * V) := by field_simp [hD_pos.ne', hV_pos.ne']
    linarith only [h2, h3]
  calc 1 / ((d : ℝ) * V) * ‖∑ u ∈ dyadicIoc U, ∑ s ∈ Rset₁,
        (lam d s * SwitchSqrt.eC (-(ξ * Real.log (s : ℝ))) *
          SwitchSqrt.eC (-(ξ * Real.log (u : ℝ))) / ((u * s : ℕ) : ℂ)) * Inner u s‖
      ≤ (2 / (D * V)) * (A_bd + B_bd) := mul_le_mul hdV_le hS_norm (norm_nonneg _) (by positivity)
    _ = (4 / (D * V)) *
        (36 * Real.sqrt (N * (4 * N / D + 1) * (H₂ : ℝ) * V) * T_div ^ 3 +
         160 * Real.sqrt C_w * Real.sqrt (a'.natAbs : ℝ) *
           N ^ ((5 : ℝ) / 2) * (H₂ : ℝ) * V * Real.sqrt (1 + Real.log (4 * V * N)) * T_div ^ 4 /
           (D * U ^ ((1 : ℝ) / 4))) := by
        dsimp only [A_bd, B_bd]; ring





theorem small_divisor_exponential {η : ℝ} (hη : 0 < η) :
    ∃ C_sd : ℝ, 0 < C_sd ∧
      ∀ (a : ℤ), a ≠ 0 →
      ∀ (x D U V R M N Δ : ℝ) (H₂ : ℕ)
        (lam : ℕ → ℕ → ℂ) (c : ℕ → ℕ → ℕ → ℂ) (α : ℕ → ℂ),
        16 ≤ x → (1 : ℝ) / 2 ≤ D → (1 : ℝ) / 2 ≤ U → (1 : ℝ) / 2 ≤ V → (1 : ℝ) / 2 ≤ R →
        U * V ≤ R → R ≤ 2 * U * V → 1 ≤ M → 1 ≤ N →
        D ≤ x → U ≤ x → V ≤ x → R ≤ x → M ≤ x → N ≤ x →
        (H₂ : ℝ) ≤ x ^ 4 → 0 < Δ →
        (∀ q r : ℕ, 1 ≤ q → 1 ≤ r → ‖lam q r‖ ≤ 1) →
        (∀ q u v : ℕ, 1 ≤ q → 1 ≤ u → 1 ≤ v → ‖c q u v‖ ≤ 1) →
        (∀ n : ℕ, 1 ≤ n → ‖α n‖ ≤ 1) →
        (∀ d ∈ (Finset.Icc 1 (⌊3 * D⌋₊ + 1)).filter (fun q => Nat.Coprime q a.natAbs),
          ∀ r₂ ∈ dyadicIoc R,
            lam d r₂ = ∑ u ∈ dyadicIoc U, ∑ v ∈ dyadicIoc V, if u * v = r₂ then c d u v else 0) →
        ‖dispersionE2 a D R M N Δ H₂ lam α‖ ≤
          C_sd * (a.natAbs : ℝ) ^ (1 + η) * x ^ η *
            (Real.sqrt (N * (4 * N / D + 1) * (H₂ : ℝ) / V) +
             N ^ ((5 : ℝ) / 2) * (H₂ : ℝ) / (D * U ^ ((1 : ℝ) / 4)) +
             (H₂ : ℝ) ^ 2 * (4 * N / D + 1) / (D * R ^ 2)) := by
  obtain ⟨C_simp, hCsimp, hsimp⟩ := dispersionE2_simplify_small_divisor
  obtain ⟨C_w, hCw, hweil⟩ := weil_bump_bound
  obtain ⟨C_τ, hCτ, hτ_bd⟩ := divisors_rpow_le_rpow (B := 1) (ε := η / 64) zero_le_one (by positivity)
  set K_τ : ℝ := max 1 (C_τ * (32 : ℝ) ^ (η / 64))
  set K_log : ℝ := 48 / η + 1
  set K_sqlog : ℝ := 3 + 16 / η
  set C_sd : ℝ := max (C_simp * K_log * (720 * K_τ ^ 4 + 3200 * Real.sqrt C_w * K_sqlog * K_τ ^ 4))
    (1792 * Real.pi)
  have hKτ_pos : 0 < K_τ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKlog_pos : 0 < K_log := by dsimp only [K_log]; positivity
  have hKsqlog_pos : 0 < K_sqlog := by dsimp only [K_sqlog]; positivity
  have hCsd_pos : 0 < C_sd := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C_sd, hCsd_pos, fun a ha x D U V R M N Δ H₂ lam c α hx hD hU hV hR hR_lo hR_hi hM hN hDx hUx hVx hRx hMx hNx hH₂_le hΔ hlam hc hα hlam_conv => ?_⟩
  have hx_pos : 0 < x := by linarith only [hx]
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hD_pos : 0 < D := by linarith only [hD]
  have hU_pos : 0 < U := by linarith only [hU]
  have hV_pos : 0 < V := by linarith only [hV]
  have hR_pos : 0 < R := by linarith only [hR]
  have hN_pos : 0 < N := by linarith only [hN]
  have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr ha
  have ha_pos : (0 : ℝ) < (a.natAbs : ℝ) := by linarith only [ha1]
  by_cases hH₂0 : H₂ = 0
  · subst hH₂0
    have hE0 : dispersionE2 a D R M N Δ 0 lam α = 0 := by
      unfold dispersionE2
      apply Finset.sum_eq_zero; intro q _
      rw [mul_eq_zero]; right
      apply Finset.sum_eq_zero; intro r₁ _
      apply Finset.sum_eq_zero; intro r₂ _
      rw [mul_eq_zero]; right
      apply Finset.sum_eq_zero; intro n₁ _
      apply Finset.sum_eq_zero; intro n₂ _
      rw [mul_eq_zero]; right
      simp
    rw [hE0, norm_zero]
    positivity
  have hH₂ : 1 ≤ H₂ := Nat.one_le_iff_ne_zero.mpr hH₂0

  have hlogx_rpow : Real.log x ≤ x ^ (η / 8) / (η / 8) := by
    have h1 : Real.log (x ^ (η / 8)) ≤ x ^ (η / 8) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos _)
    rw [Real.log_rpow hx_pos] at h1
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < η / 8)]
    linarith only [h1]
  have h6log : 6 * Real.log x + 1 ≤ K_log * x ^ (η / 8) := by
    have hx_ge1 : (1 : ℝ) ≤ x ^ (η / 8) := Real.one_le_rpow hx1 (by positivity)
    have h1 : 6 * Real.log x ≤ (48 / η) * x ^ (η / 8) := by
      calc 6 * Real.log x ≤ 6 * (x ^ (η / 8) / (η / 8)) := mul_le_mul_of_nonneg_left hlogx_rpow (by norm_num)
        _ = (48 / η) * x ^ (η / 8) := by field_simp [hη.ne']; ring
    dsimp only [K_log]; linarith only [h1, hx_ge1]
  have hsqlog : Real.sqrt (1 + Real.log (4 * V * N)) ≤ K_sqlog * x ^ (η / 8) := by
    have hx_ge1 : (1 : ℝ) ≤ x ^ (η / 8) := Real.one_le_rpow hx1 (by positivity)
    have h4VN_ge1 : (1 : ℝ) ≤ 4 * V * N := by nlinarith only [hV, hN]
    have h1log_ge1 : (1 : ℝ) ≤ 1 + Real.log (4 * V * N) := by linarith only [Real.log_nonneg h4VN_ge1]
    have hsqrt_le : Real.sqrt (1 + Real.log (4 * V * N)) ≤ 1 + Real.log (4 * V * N) := by
      have hsq : 1 + Real.log (4 * V * N) ≤ (1 + Real.log (4 * V * N)) ^ 2 := by nlinarith only [h1log_ge1]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by linarith only [h1log_ge1]))
    have h4VN_le : 4 * V * N ≤ 4 * x ^ 2 := by
      have hvn : V * N ≤ x * x := mul_le_mul hVx hNx hN_pos.le hx_pos.le
      nlinarith only [hvn]
    have hlog4 : Real.log 4 ≤ 2 := by
      have h4e : (4 : ℝ) ≤ Real.exp 2 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        have h2 : (4 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith only [h1]
        rw [← Real.exp_add] at h2; norm_num at h2; exact h2
      calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h4e
        _ = 2 := Real.log_exp 2
    have hlog_bd : Real.log (4 * V * N) ≤ 2 + 2 * Real.log x := by
      calc Real.log (4 * V * N)
          ≤ Real.log (4 * x ^ 2) := Real.log_le_log (by positivity) h4VN_le
        _ = Real.log 4 + Real.log (x ^ 2) := Real.log_mul (by norm_num) (by positivity)
        _ = Real.log 4 + 2 * Real.log x := by rw [Real.log_pow]; norm_num
        _ ≤ 2 + 2 * Real.log x := by linarith only [hlog4]
    have h2log : 2 * Real.log x ≤ (16 / η) * x ^ (η / 8) := by
      calc 2 * Real.log x ≤ 2 * (x ^ (η / 8) / (η / 8)) := mul_le_mul_of_nonneg_left hlogx_rpow (by norm_num)
        _ = (16 / η) * x ^ (η / 8) := by field_simp [hη.ne']; ring
    dsimp only [K_sqlog]
    linarith only [hsqrt_le, hlog_bd, h2log, hx_ge1]

  set T_div : ℝ := K_τ * (a.natAbs : ℝ) ^ (η / 64) * x ^ (η / 8)
  have hT1 : 1 ≤ T_div := by
    dsimp only [T_div]
    have h1 : (1 : ℝ) ≤ K_τ := le_max_left _ _
    have h2 : (1 : ℝ) ≤ (a.natAbs : ℝ) ^ (η / 64) := Real.one_le_rpow ha1 (by positivity)
    have h3 : (1 : ℝ) ≤ x ^ (η / 8) := Real.one_le_rpow hx1 (by positivity)
    have h12 : (1 : ℝ) ≤ K_τ * (a.natAbs : ℝ) ^ (η / 64) :=
      (one_mul (1 : ℝ)).symm.trans_le (mul_le_mul h1 h2 zero_le_one (by linarith only [h1]))
    exact (one_mul (1 : ℝ)).symm.trans_le (mul_le_mul h12 h3 zero_le_one (by linarith only [h12]))
  have hT_unif : ∀ (a' : ℤ), a'.natAbs = a.natAbs → ∀ m : ℕ, 1 ≤ m →
      (m : ℝ) ≤ max (32 * (a'.natAbs : ℝ) * (H₂ : ℝ) * V * N ^ 3) (32 * U * V ^ 2 * N ^ 2) →
      (m.divisors.card : ℝ) ≤ T_div := by
    intro a' ha'_abs m hm1 hm_le
    have hm_x8 : (m : ℝ) ≤ 32 * (a.natAbs : ℝ) * x ^ 8 := by
      refine hm_le.trans ?_
      rw [ha'_abs]
      apply max_le
      · have hN3 : N ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hN_pos.le hNx 3
        have hVN3 : V * N ^ 3 ≤ x * x ^ 3 := mul_le_mul hVx hN3 (by positivity) hx_pos.le
        have hHVN3 : (H₂ : ℝ) * (V * N ^ 3) ≤ x ^ 4 * (x * x ^ 3) :=
          mul_le_mul hH₂_le hVN3 (by positivity) (by positivity)
        have hmul := mul_le_mul_of_nonneg_left hHVN3 (show (0 : ℝ) ≤ 32 * (a.natAbs : ℝ) by positivity)
        linarith only [hmul, show 32 * (a.natAbs : ℝ) * (x ^ 4 * (x * x ^ 3)) = 32 * (a.natAbs : ℝ) * x ^ 8 by ring]
      · have hV2 : V ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hV_pos.le hVx 2
        have hN2 : N ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hN_pos.le hNx 2
        have h1 : U * V ^ 2 * N ^ 2 ≤ x * x ^ 2 * x ^ 2 :=
          mul_le_mul (mul_le_mul hUx hV2 (by positivity) hx_pos.le) hN2 (by positivity) (by positivity)
        have hx58 : x ^ 5 ≤ x ^ 8 := pow_le_pow_right₀ hx1 (by norm_num)
        have h2 : 32 * x ^ 5 ≤ 32 * (a.natAbs : ℝ) * x ^ 8 := by
          have hx8_nn : (0 : ℝ) ≤ x ^ 8 := by positivity
          have ha_x8 : x ^ 8 ≤ (a.natAbs : ℝ) * x ^ 8 := le_mul_of_one_le_left hx8_nn ha1
          linarith only [hx58, ha_x8]
        linarith only [h1, h2, show x * x ^ 2 * x ^ 2 = x ^ 5 by ring]
    have hτ1 : (m.divisors.card : ℝ) ≤ C_τ * (m : ℝ) ^ (η / 64) := by
      simpa using hτ_bd m hm1
    have hrpow_mono : (m : ℝ) ^ (η / 64) ≤ (32 * (a.natAbs : ℝ) * x ^ 8) ^ (η / 64) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hm_x8 (by positivity)
    have hsplit : (32 * (a.natAbs : ℝ) * x ^ 8) ^ (η / 64) =
        (32 : ℝ) ^ (η / 64) * (a.natAbs : ℝ) ^ (η / 64) * x ^ (η / 8) := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) ha_pos.le,
        ← Real.rpow_natCast x 8, ← Real.rpow_mul hx_pos.le]
      congr 2; ring
    calc (m.divisors.card : ℝ)
        ≤ C_τ * (m : ℝ) ^ (η / 64) := hτ1
      _ ≤ C_τ * ((32 : ℝ) ^ (η / 64) * (a.natAbs : ℝ) ^ (η / 64) * x ^ (η / 8)) := by
          rw [← hsplit]; exact mul_le_mul_of_nonneg_left hrpow_mono hCτ.le
      _ = (C_τ * (32 : ℝ) ^ (η / 64)) * (a.natAbs : ℝ) ^ (η / 64) * x ^ (η / 8) := by ring
      _ ≤ K_τ * (a.natAbs : ℝ) ^ (η / 64) * x ^ (η / 8) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ha_pos.le _))
            (Real.rpow_nonneg hx_pos.le _)

  set B_unif : ℝ :=
    720 * Real.sqrt (N * (4 * N / D + 1) * (H₂ : ℝ) / V) * T_div ^ 3 +
    3200 * Real.sqrt C_w * Real.sqrt (a.natAbs : ℝ) *
      N ^ ((5 : ℝ) / 2) * (H₂ : ℝ) * Real.sqrt (1 + Real.log (4 * V * N)) * T_div ^ 4 /
      (D * U ^ ((1 : ℝ) / 4))
  have hB_nn : 0 ≤ B_unif := by dsimp only [B_unif]; positivity
  have hB_spec : ∀ (ξ : ℝ) (σ : ℤ), (σ = 1 ∨ σ = -1) →
      ‖∑ d ∈ (Finset.Icc 1 (⌊3 * D⌋₊ + 1)).filter (fun q => Nat.Coprime q a.natAbs),
        ((SwitchSqrt.bumpFun ((d : ℝ) / D) : ℝ) : ℂ) * SwitchSqrt.eC (-(ξ * Real.log (d : ℝ))) *
        ∑ r₁ ∈ (dyadicIoc R).filter (fun r₁ => Nat.Coprime r₁ a.natAbs),
          ∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ =>
              Nat.Coprime r₂ a.natAbs ∧ Nat.Coprime r₁ r₂ ∧ Nat.Coprime r₂ d),
            (lam d r₁ * starRingEnd ℂ (lam d r₂) *
              SwitchSqrt.eC (-(ξ * Real.log (r₁ : ℝ))) *
              SwitchSqrt.eC (-(ξ * Real.log (r₂ : ℝ))) / ((d * r₁ * r₂ : ℕ) : ℂ)) *
            ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (d * r₁)),
              ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ =>
                  Nat.Coprime n₂ (d * r₂) ∧ Nat.Coprime n₁ n₂ ∧
                  (d : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
                α n₁ * starRingEnd ℂ (α n₂) *
                ∑ h ∈ Finset.Icc 1 H₂,
                  SwitchSqrt.eC (ξ * Real.log (h : ℝ)) *
                  SwitchSqrt.eC (
                    ((a : ℝ) * (((σ * (h : ℤ) : ℤ) : ℝ)) * (((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) *
                      ((((d * n₂ * r₁ : ℕ) : ZMod (n₁ * r₂))⁻¹).val : ℝ)) /
                    ((n₁ * r₂ : ℕ) : ℝ))‖ ≤ B_unif := by
    intro ξ σ hσ
    set a' : ℤ := a * σ
    have ha'_ne : a' ≠ 0 := by rcases hσ with rfl | rfl <;> simp [a', ha]
    have ha'_abs : a'.natAbs = a.natAbs := by rcases hσ with rfl | rfl <;> simp [a']
    refine (norm_sum_le _ _).trans ?_
    set per_d : ℝ := (4 / (D * V)) *
      (36 * Real.sqrt (N * (4 * N / D + 1) * (H₂ : ℝ) * V) * T_div ^ 3 +
       160 * Real.sqrt C_w * Real.sqrt (a.natAbs : ℝ) *
         N ^ ((5 : ℝ) / 2) * (H₂ : ℝ) * V * Real.sqrt (1 + Real.log (4 * V * N)) * T_div ^ 4 /
         (D * U ^ ((1 : ℝ) / 4)))
    have hper_d : ∀ d ∈ (Finset.Icc 1 (⌊3 * D⌋₊ + 1)).filter (fun q => Nat.Coprime q a.natAbs),
        ‖((SwitchSqrt.bumpFun ((d : ℝ) / D) : ℝ) : ℂ) * SwitchSqrt.eC (-(ξ * Real.log (d : ℝ))) *
          ∑ r₁ ∈ (dyadicIoc R).filter (fun r₁ => Nat.Coprime r₁ a.natAbs),
            ∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ =>
                Nat.Coprime r₂ a.natAbs ∧ Nat.Coprime r₁ r₂ ∧ Nat.Coprime r₂ d),
              (lam d r₁ * starRingEnd ℂ (lam d r₂) *
                SwitchSqrt.eC (-(ξ * Real.log (r₁ : ℝ))) *
                SwitchSqrt.eC (-(ξ * Real.log (r₂ : ℝ))) / ((d * r₁ * r₂ : ℕ) : ℂ)) *
              ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (d * r₁)),
                ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ =>
                    Nat.Coprime n₂ (d * r₂) ∧ Nat.Coprime n₁ n₂ ∧
                    (d : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
                  α n₁ * starRingEnd ℂ (α n₂) *
                  ∑ h ∈ Finset.Icc 1 H₂,
                    SwitchSqrt.eC (ξ * Real.log (h : ℝ)) *
                    SwitchSqrt.eC (
                      ((a : ℝ) * (((σ * (h : ℤ) : ℤ) : ℝ)) * (((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) *
                        ((((d * n₂ * r₁ : ℕ) : ZMod (n₁ * r₂))⁻¹).val : ℝ)) /
                      ((n₁ * r₂ : ℕ) : ℝ))‖ ≤ per_d := by
      intro d hd
      by_cases hd_lo : D / 2 < (d : ℝ)
      · have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (SwitchSqrt.bumpFun_nonneg _),
          SwitchSqrt.norm_eC, mul_one]
        refine (mul_le_mul_of_nonneg_right (SwitchSqrt.bumpFun_le_one _) (norm_nonneg _)).trans ?_
        rw [one_mul]
        have hphase_rw :
            (∑ r₁ ∈ (dyadicIoc R).filter (fun r₁ => Nat.Coprime r₁ a.natAbs),
              ∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ =>
                  Nat.Coprime r₂ a.natAbs ∧ Nat.Coprime r₁ r₂ ∧ Nat.Coprime r₂ d),
                (lam d r₁ * starRingEnd ℂ (lam d r₂) *
                  SwitchSqrt.eC (-(ξ * Real.log (r₁ : ℝ))) *
                  SwitchSqrt.eC (-(ξ * Real.log (r₂ : ℝ))) / ((d * r₁ * r₂ : ℕ) : ℂ)) *
                ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (d * r₁)),
                  ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ =>
                      Nat.Coprime n₂ (d * r₂) ∧ Nat.Coprime n₁ n₂ ∧
                      (d : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
                    α n₁ * starRingEnd ℂ (α n₂) *
                    ∑ h ∈ Finset.Icc 1 H₂,
                      SwitchSqrt.eC (ξ * Real.log (h : ℝ)) *
                      SwitchSqrt.eC (
                        ((a : ℝ) * (((σ * (h : ℤ) : ℤ) : ℝ)) * (((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) *
                          ((((d * n₂ * r₁ : ℕ) : ZMod (n₁ * r₂))⁻¹).val : ℝ)) /
                        ((n₁ * r₂ : ℕ) : ℝ))) =
            ∑ r₁ ∈ (dyadicIoc R).filter (fun r₁ => Nat.Coprime r₁ a.natAbs),
              ∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ =>
                  Nat.Coprime r₂ a.natAbs ∧ Nat.Coprime r₁ r₂ ∧ Nat.Coprime r₂ d),
                (lam d r₁ * starRingEnd ℂ (lam d r₂) *
                  SwitchSqrt.eC (-(ξ * Real.log (r₁ : ℝ))) *
                  SwitchSqrt.eC (-(ξ * Real.log (r₂ : ℝ))) / ((d * r₁ * r₂ : ℕ) : ℂ)) *
                ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (d * r₁)),
                  ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ =>
                      Nat.Coprime n₂ (d * r₂) ∧ Nat.Coprime n₁ n₂ ∧
                      (d : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
                    α n₁ * starRingEnd ℂ (α n₂) *
                    ∑ h ∈ Finset.Icc 1 H₂,
                      SwitchSqrt.eC (ξ * Real.log (h : ℝ)) *
                      SwitchSqrt.eC (
                        ((a' : ℝ) * (h : ℝ) * (((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) *
                          ((((d * n₂ * r₁ : ℕ) : ZMod (n₁ * r₂))⁻¹).val : ℝ)) /
                        ((n₁ * r₂ : ℕ) : ℝ)) := by
          apply Finset.sum_congr rfl; intro r₁ _
          apply Finset.sum_congr rfl; intro r₂ _
          apply congrArg (fun z : ℂ =>
            (lam d r₁ * starRingEnd ℂ (lam d r₂) * SwitchSqrt.eC (-(ξ * Real.log (r₁ : ℝ))) *
              SwitchSqrt.eC (-(ξ * Real.log (r₂ : ℝ))) / ((d * r₁ * r₂ : ℕ) : ℂ)) * z)
          apply Finset.sum_congr rfl; intro n₁ _
          apply Finset.sum_congr rfl; intro n₂ _
          apply congrArg (fun z : ℂ => α n₁ * starRingEnd ℂ (α n₂) * z)
          apply Finset.sum_congr rfl; intro h _
          apply congrArg (fun z : ℂ => SwitchSqrt.eC (ξ * Real.log (h : ℝ)) * z)
          apply congrArg SwitchSqrt.eC
          dsimp only [a']; push_cast; ring
        rw [hphase_rw]
        have hbd := small_divisor_per_d_bound (a := a) (ξ := ξ) ha'_ne hCw hweil hD hU hV hR hR_lo hR_hi hN hd1 hd_lo hΔ hH₂ hT1
          (hT_unif a' ha'_abs) hlam hc hα (hlam_conv d hd)
        simpa only [ha'_abs] using hbd
      · have hbf0 : SwitchSqrt.bumpFun ((d : ℝ) / D) = 0 := by
          apply SwitchSqrt.bumpFun_eq_zero_of_le
          rw [div_le_iff₀ hD_pos]; linarith only [hd_lo]
        rw [hbf0]; simp; positivity
    have hcard_D : (((Finset.Icc 1 (⌊3 * D⌋₊ + 1)).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 5 * D := by
      have h1 : (((Finset.Icc 1 (⌊3 * D⌋₊ + 1)).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤
          ((Finset.Icc 1 (⌊3 * D⌋₊ + 1)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : ((Finset.Icc 1 (⌊3 * D⌋₊ + 1)).card : ℝ) ≤ 3 * D + 1 := by
        simp; linarith only [Nat.floor_le (by positivity : (0 : ℝ) ≤ 3 * D)]
      linarith only [h1, h2, hD]
    have hprod_eq : (5 * D) * per_d = B_unif := by
      dsimp only [per_d, B_unif]
      have hsqrt_V : Real.sqrt (N * (4 * N / D + 1) * (H₂ : ℝ) * V) / V =
          Real.sqrt (N * (4 * N / D + 1) * (H₂ : ℝ) / V) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
          div_eq_div_iff hV_pos.ne' (Real.sqrt_pos.mpr hV_pos).ne', mul_assoc, Real.mul_self_sqrt hV_pos.le]
      rw [← hsqrt_V]
      field_simp [hD_pos.ne', hV_pos.ne']
      ring
    calc ∑ d ∈ _, ‖_‖
        ≤ ∑ _d ∈ _, per_d := Finset.sum_le_sum hper_d
      _ = (_ : ℝ) * per_d := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (5 * D) * per_d := mul_le_mul_of_nonneg_right hcard_D (by positivity)
      _ = B_unif := hprod_eq

  have hmain := hsimp a x D R M N Δ H₂ lam α B_unif hx hD hR hM hN hDx hRx hMx hNx hH₂_le hB_nn hlam hα hB_spec
  refine hmain.trans ?_
  have hT4_le : T_div ^ 4 ≤ K_τ ^ 4 * (a.natAbs : ℝ) ^ (η / 16) * x ^ (η / 2) := by
    dsimp only [T_div]
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((a.natAbs : ℝ) ^ (η / 64)) 4, ← Real.rpow_mul ha_pos.le,
      ← Real.rpow_natCast (x ^ (η / 8)) 4, ← Real.rpow_mul hx_pos.le]
    have h1 : η / 64 * ((4 : ℕ) : ℝ) = η / 16 := by push_cast; ring
    have h2 : η / 8 * ((4 : ℕ) : ℝ) = η / 2 := by push_cast; ring
    rw [h1, h2]
  have hT3_le : T_div ^ 3 ≤ K_τ ^ 4 * (a.natAbs : ℝ) ^ (η / 16) * x ^ (η / 2) := by
    have h34 : T_div ^ 3 ≤ T_div ^ 4 := by
      have hm := mul_le_mul_of_nonneg_left hT1 (pow_nonneg (by linarith only [hT1] : 0 ≤ T_div) 3)
      linarith only [hm, show T_div ^ 3 * T_div = T_div ^ 4 by ring]
    exact h34.trans hT4_le
  have ha_pow1 : (a.natAbs : ℝ) ^ (η / 16) ≤ (a.natAbs : ℝ) ^ (1 + η) :=
    Real.rpow_le_rpow_of_exponent_le ha1 (by linarith only [hη])
  have ha_pow2 : Real.sqrt (a.natAbs : ℝ) * (a.natAbs : ℝ) ^ (η / 16) ≤ (a.natAbs : ℝ) ^ (1 + η) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ha_pos]
    exact Real.rpow_le_rpow_of_exponent_le ha1 (by linarith only [hη])
  have ha_pow3 : (a.natAbs : ℝ) ≤ (a.natAbs : ℝ) ^ (1 + η) := by
    conv_lhs => rw [← Real.rpow_one (a.natAbs : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le ha1 (by linarith only [hη])
  have hx_pow1 : x ^ (η / 8) * x ^ (η / 2) ≤ x ^ η := by
    rw [← Real.rpow_add hx_pos]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hη])
  have hx_pow2 : x ^ (η / 8) * (x ^ (η / 8) * x ^ (η / 2)) ≤ x ^ η := by
    rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hη])
  have hx_pow3 : (1 : ℝ) ≤ x ^ η := Real.one_le_rpow hx1 hη.le
  set S1 : ℝ := Real.sqrt (N * (4 * N / D + 1) * (H₂ : ℝ) / V)
  set S2 : ℝ := N ^ ((5 : ℝ) / 2) * (H₂ : ℝ) / (D * U ^ ((1 : ℝ) / 4))
  set S3 : ℝ := (H₂ : ℝ) ^ 2 * (4 * N / D + 1) / (D * R ^ 2)
  have hS1_nn : 0 ≤ S1 := by dsimp only [S1]; positivity
  have hS2_nn : 0 ≤ S2 := by dsimp only [S2]; positivity
  have hS3_nn : 0 ≤ S3 := by dsimp only [S3]; positivity
  have hB1 : C_simp * (6 * Real.log x + 1) * (720 * S1 * T_div ^ 3) ≤
      (C_simp * K_log * (720 * K_τ ^ 4)) * (a.natAbs : ℝ) ^ (1 + η) * x ^ η * S1 := by
    have h1 := mul_le_mul_of_nonneg_left h6log hCsimp.le
    have h2 : 720 * S1 * T_div ^ 3 ≤ 720 * S1 * (K_τ ^ 4 * (a.natAbs : ℝ) ^ (η / 16) * x ^ (η / 2)) :=
      mul_le_mul_of_nonneg_left hT3_le (by positivity)
    calc C_simp * (6 * Real.log x + 1) * (720 * S1 * T_div ^ 3)
        ≤ (C_simp * (K_log * x ^ (η / 8))) * (720 * S1 * (K_τ ^ 4 * (a.natAbs : ℝ) ^ (η / 16) * x ^ (η / 2))) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (C_simp * K_log * (720 * K_τ ^ 4)) * (a.natAbs : ℝ) ^ (η / 16) * (x ^ (η / 8) * x ^ (η / 2)) * S1 := by ring
      _ ≤ (C_simp * K_log * (720 * K_τ ^ 4)) * (a.natAbs : ℝ) ^ (1 + η) * x ^ η * S1 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left ha_pow1 (by positivity)) hx_pow1 (by positivity) (by positivity))
            hS1_nn
  have hB2 : C_simp * (6 * Real.log x + 1) *
        (3200 * Real.sqrt C_w * Real.sqrt (a.natAbs : ℝ) *
          N ^ ((5 : ℝ) / 2) * (H₂ : ℝ) * Real.sqrt (1 + Real.log (4 * V * N)) * T_div ^ 4 /
          (D * U ^ ((1 : ℝ) / 4))) ≤
      (C_simp * K_log * (3200 * Real.sqrt C_w * K_sqlog * K_τ ^ 4)) * (a.natAbs : ℝ) ^ (1 + η) * x ^ η * S2 := by
    have h1 := mul_le_mul_of_nonneg_left h6log hCsimp.le
    have h2 : 3200 * Real.sqrt C_w * Real.sqrt (a.natAbs : ℝ) *
          N ^ ((5 : ℝ) / 2) * (H₂ : ℝ) * Real.sqrt (1 + Real.log (4 * V * N)) * T_div ^ 4 /
          (D * U ^ ((1 : ℝ) / 4)) ≤
        3200 * Real.sqrt C_w * (Real.sqrt (a.natAbs : ℝ) * (a.natAbs : ℝ) ^ (η / 16)) *
          K_sqlog * K_τ ^ 4 * (x ^ (η / 8) * x ^ (η / 2)) * S2 := by
      have hrew : 3200 * Real.sqrt C_w * Real.sqrt (a.natAbs : ℝ) *
            N ^ ((5 : ℝ) / 2) * (H₂ : ℝ) * Real.sqrt (1 + Real.log (4 * V * N)) * T_div ^ 4 /
            (D * U ^ ((1 : ℝ) / 4)) =
          (3200 * Real.sqrt C_w * Real.sqrt (a.natAbs : ℝ) * S2) *
            (Real.sqrt (1 + Real.log (4 * V * N)) * T_div ^ 4) := by dsimp only [S2]; ring
      rw [hrew]
      have hprod := mul_le_mul hsqlog hT4_le (by positivity) (by positivity)
      exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq (by ring)
    calc C_simp * (6 * Real.log x + 1) * _
        ≤ (C_simp * (K_log * x ^ (η / 8))) *
            (3200 * Real.sqrt C_w * (Real.sqrt (a.natAbs : ℝ) * (a.natAbs : ℝ) ^ (η / 16)) *
              K_sqlog * K_τ ^ 4 * (x ^ (η / 8) * x ^ (η / 2)) * S2) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (C_simp * K_log * (3200 * Real.sqrt C_w * K_sqlog * K_τ ^ 4)) *
            (Real.sqrt (a.natAbs : ℝ) * (a.natAbs : ℝ) ^ (η / 16)) *
            (x ^ (η / 8) * (x ^ (η / 8) * x ^ (η / 2))) * S2 := by ring
      _ ≤ (C_simp * K_log * (3200 * Real.sqrt C_w * K_sqlog * K_τ ^ 4)) *
            (a.natAbs : ℝ) ^ (1 + η) * x ^ η * S2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left ha_pow2 (by positivity)) hx_pow2 (by positivity) (by positivity))
            hS2_nn
  have hB3 : (1792 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * (4 * N / D + 1)) / (D * R ^ 2) ≤
      (1792 * Real.pi) * (a.natAbs : ℝ) ^ (1 + η) * x ^ η * S3 := by
    have hrew : (1792 * Real.pi * (a.natAbs : ℝ) * (H₂ : ℝ) ^ 2 * (4 * N / D + 1)) / (D * R ^ 2) =
        (1792 * Real.pi) * (a.natAbs : ℝ) * 1 * S3 := by dsimp only [S3]; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left ha_pow3 (by positivity)) hx_pow3 zero_le_one (by positivity))
      hS3_nn
  have hC1 : C_simp * K_log * (720 * K_τ ^ 4) ≤ C_sd := by
    have h1 : C_simp * K_log * (720 * K_τ ^ 4) ≤
        C_simp * K_log * (720 * K_τ ^ 4 + 3200 * Real.sqrt C_w * K_sqlog * K_τ ^ 4) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith [show (0 : ℝ) ≤ 3200 * Real.sqrt C_w * K_sqlog * K_τ ^ 4 by positivity]
    exact h1.trans (le_max_left _ _)
  have hC2 : C_simp * K_log * (3200 * Real.sqrt C_w * K_sqlog * K_τ ^ 4) ≤ C_sd := by
    have h1 : C_simp * K_log * (3200 * Real.sqrt C_w * K_sqlog * K_τ ^ 4) ≤
        C_simp * K_log * (720 * K_τ ^ 4 + 3200 * Real.sqrt C_w * K_sqlog * K_τ ^ 4) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith [show (0 : ℝ) ≤ 720 * K_τ ^ 4 by positivity]
    exact h1.trans (le_max_left _ _)
  have hC3 : 1792 * Real.pi ≤ C_sd := le_max_right _ _
  have hsplit_B : C_simp * (6 * Real.log x + 1) * B_unif =
      C_simp * (6 * Real.log x + 1) * (720 * S1 * T_div ^ 3) +
      C_simp * (6 * Real.log x + 1) *
        (3200 * Real.sqrt C_w * Real.sqrt (a.natAbs : ℝ) *
          N ^ ((5 : ℝ) / 2) * (H₂ : ℝ) * Real.sqrt (1 + Real.log (4 * V * N)) * T_div ^ 4 /
          (D * U ^ ((1 : ℝ) / 4))) := by dsimp only [B_unif, S1]; ring
  rw [hsplit_B]
  have h1' : (C_simp * K_log * (720 * K_τ ^ 4)) * (a.natAbs : ℝ) ^ (1 + η) * x ^ η * S1 ≤
      C_sd * (a.natAbs : ℝ) ^ (1 + η) * x ^ η * S1 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 (by positivity)) (by positivity)) hS1_nn
  have h2' : (C_simp * K_log * (3200 * Real.sqrt C_w * K_sqlog * K_τ ^ 4)) * (a.natAbs : ℝ) ^ (1 + η) * x ^ η * S2 ≤
      C_sd * (a.natAbs : ℝ) ^ (1 + η) * x ^ η * S2 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 (by positivity)) (by positivity)) hS2_nn
  have h3' : (1792 * Real.pi) * (a.natAbs : ℝ) ^ (1 + η) * x ^ η * S3 ≤
      C_sd * (a.natAbs : ℝ) ^ (1 + η) * x ^ η * S3 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC3 (by positivity)) (by positivity)) hS3_nn
  linarith only [hB1, hB2, hB3, h1', h2', h3']

end PropSmallDivisorExp

end Conjectures.Goldbach.Maynard11over21

