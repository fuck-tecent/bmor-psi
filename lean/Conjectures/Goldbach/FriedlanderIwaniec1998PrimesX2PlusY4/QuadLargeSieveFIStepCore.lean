import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.QuadLargeSieveFIRemSlices

/-!
# Heath-Brown (1995) Quadratic Large Sieve: Full Dyadic Bootstrap Step

This module assembles the Heath-Brown (1995) recursive bootstrap step on dyadic intervals
`oddSqfDyad M` and `oddSqfDyad N₀` (`quadSieveBound_dyadic_bootstrap_step`):
given `1 < ξ ≤ 2` and the inductive bound `C_IH * (X Y)^δ * (X + Y^ξ)`, for any `η > δ`,
and all `M, N₀ ≥ 1` with `2 * N₀^(2 - 1 / ξ) ≤ M`,
`∑_{m ∈ oddSqfDyad M} ‖∑_{n ∈ oddSqfDyad N₀} a n * (n / m)‖² ≤ C' * (M * N₀)^η * M * ∑_{n ∈ oddSqfDyad N₀} ‖a n‖²`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators
open Real Complex Finset

/-! ## Section 1: Elementary summation, log, and off-diagonal bijection lemmas -/

/-- Upper bound `∑' m : ℕ, wSix (m / M) ≤ 3 * M` for all `M ≥ 1`. -/
lemma tsum_wSix_div_le {M : ℕ} (hM : 1 ≤ M) :
    (∑' m : ℕ, wSix ((m : ℝ) / (M : ℝ))) ≤ 3 * (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hsum_w : Summable (fun m : ℕ => wSix ((m : ℝ) / (M : ℝ))) := by
    have h1 : Summable (fun m : ℕ => (M : ℝ) ^ 2 * ((m : ℝ) ^ 2)⁻¹) :=
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left ((M : ℝ) ^ 2)
    refine Summable.of_nonneg_of_le (fun _ => wSix_nonneg _) (fun m => ?_) h1
    by_cases hm : m = 0
    · subst hm; rw [Nat.cast_zero, zero_div, wSix_of_nonpos le_rfl]; positivity
    · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
      calc wSix ((m : ℝ) / (M : ℝ)) ≤ 1 / (1 + ((m : ℝ) / (M : ℝ)) ^ 2) := wSix_le_inv_one_add_sq _
        _ ≤ 1 / ((m : ℝ) / (M : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) (le_add_of_nonneg_left zero_le_one)
        _ = (M : ℝ) ^ 2 * ((m : ℝ) ^ 2)⁻¹ := by field_simp [hm_pos.ne', hM_pos.ne']
  rw [← hsum_w.sum_add_tsum_nat_add M]
  have hhead : (∑ m ∈ Finset.range M, wSix ((m : ℝ) / (M : ℝ))) ≤ (M : ℝ) := by
    calc _ ≤ ∑ _m ∈ Finset.range M, (1 : ℝ) := Finset.sum_le_sum (fun m _ =>
          (wSix_le_inv_one_add_sq _).trans (div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)))
      _ = (M : ℝ) := by simp
  have htele_hasSum : HasSum (fun n : ℕ => (1 : ℝ) / ((n + M : ℕ) : ℝ) - 1 / ((n + M + 1 : ℕ) : ℝ)) (1 / (M : ℝ)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart : ∀ N : ℕ, (∑ n ∈ Finset.range N, ((1 : ℝ) / ((n + M : ℕ) : ℝ) - 1 / ((n + M + 1 : ℕ) : ℝ))) =
          1 / (M : ℝ) - 1 / ((N + M : ℕ) : ℝ) := fun N => by
        induction N with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      simp_rw [hpart]
      have h0 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / ((N + M : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + (M : ℝ))) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right Filter.atTop (M : ℝ) tendsto_natCast_atTop_atTop)
        exact h1.congr (fun N => by push_cast; rfl)
      simpa using tendsto_const_nhds.sub h0
    · intro n
      have h1 : (0 : ℝ) < ((n + M : ℕ) : ℝ) := by exact_mod_cast Nat.add_pos_right n hM
      have h2 : ((n + M : ℕ) : ℝ) ≤ ((n + M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (n + M)
      exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 h2)
  have htail_le : (∑' n : ℕ, wSix (((n + M : ℕ) : ℝ) / (M : ℝ))) ≤ 2 * (M : ℝ) := by
    have hterm : ∀ n : ℕ, wSix (((n + M : ℕ) : ℝ) / (M : ℝ)) ≤
        (2 * (M : ℝ) ^ 2) * ((1 : ℝ) / ((n + M : ℕ) : ℝ) - 1 / ((n + M + 1 : ℕ) : ℝ)) := fun n => by
      have hm_ge1 : (1 : ℝ) ≤ ((n + M : ℕ) : ℝ) := by exact_mod_cast le_trans hM (Nat.le_add_left M n)
      have hm_pos : (0 : ℝ) < ((n + M : ℕ) : ℝ) := by linarith
      have hm1_pos : (0 : ℝ) < ((n + M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (n + M)
      have hquad : ((n + M : ℕ) : ℝ) * ((n + M + 1 : ℕ) : ℝ) ≤ 2 * ((M : ℝ) ^ 2 + ((n + M : ℕ) : ℝ) ^ 2) := by
        have hcast : ((n + M + 1 : ℕ) : ℝ) = ((n + M : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        nlinarith [sq_nonneg (M : ℝ)]
      calc wSix (((n + M : ℕ) : ℝ) / (M : ℝ))
          ≤ 1 / (1 + (((n + M : ℕ) : ℝ) / (M : ℝ)) ^ 2) := wSix_le_inv_one_add_sq _
        _ = (M : ℝ) ^ 2 / ((M : ℝ) ^ 2 + ((n + M : ℕ) : ℝ) ^ 2) := by
            field_simp [hM_pos.ne']
        _ ≤ (2 * (M : ℝ) ^ 2) / (((n + M : ℕ) : ℝ) * ((n + M + 1 : ℕ) : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [sq_nonneg (M : ℝ)]
        _ = (2 * (M : ℝ) ^ 2) * ((1 : ℝ) / ((n + M : ℕ) : ℝ) - 1 / ((n + M + 1 : ℕ) : ℝ)) := by
            have hcast : ((n + M + 1 : ℕ) : ℝ) = ((n + M : ℕ) : ℝ) + 1 := by push_cast; ring
            rw [hcast]; field_simp [hm_pos.ne', (show ((n + M : ℕ) : ℝ) + 1 ≠ 0 by positivity)]; ring
    have hsum_shift : Summable (fun n : ℕ => wSix (((n + M : ℕ) : ℝ) / (M : ℝ))) :=
      (summable_nat_add_iff M).mpr hsum_w
    calc ∑' n : ℕ, wSix (((n + M : ℕ) : ℝ) / (M : ℝ))
        ≤ ∑' n : ℕ, (2 * (M : ℝ) ^ 2) * ((1 : ℝ) / ((n + M : ℕ) : ℝ) - 1 / ((n + M + 1 : ℕ) : ℝ)) :=
          hsum_shift.tsum_le_tsum hterm (htele_hasSum.summable.mul_left _)
      _ = (2 * (M : ℝ) ^ 2) * (1 / (M : ℝ)) := by rw [tsum_mul_left, htele_hasSum.tsum_eq]
      _ = 2 * (M : ℝ) := by field_simp [hM_pos.ne']
  linarith

/-- Logarithmic growth bound: `∀ ε > 0, ∃ C > 0, ∀ n ≥ 1, (Nat.log 2 n + 1 : ℝ) ≤ C * n^ε`. -/
lemma nat_log2_add_one_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → (Nat.log 2 n + 1 : ℝ) ≤ C * (n : ℝ) ^ ε := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 / (ε * Real.log 2) + 1, by positivity, fun n hn => ?_⟩
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2]
    have hpow : (2 : ℝ) ^ (Nat.log 2 n : ℕ) ≤ (n : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    exact hlog
  have h2 : Real.log (n : ℝ) ≤ (n : ℝ) ^ ε / ε := by
    rw [le_div_iff₀ hε]
    have h3 : Real.log ((n : ℝ) ^ ε) ≤ (n : ℝ) ^ ε - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_rpow hn_pos] at h3
    linarith
  have h3 : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn_ge1 hε.le
  calc (Nat.log 2 n + 1 : ℝ)
      ≤ Real.log (n : ℝ) / Real.log 2 + 1 := by linarith
    _ ≤ ((n : ℝ) ^ ε / ε) / Real.log 2 + (n : ℝ) ^ ε := by
        have := div_le_div_of_nonneg_right h2 hlog2.le; linarith
    _ = (1 / (ε * Real.log 2) + 1) * (n : ℝ) ^ ε := by field_simp [hε.ne', hlog2.ne']

/-- Off-diagonal bijection on `oddSqfDyad N₀`: every off-diagonal pair `(n₁, n₂)` with `n₁ ≠ n₂`
factors uniquely as `(g * u₁, g * u₂)` with `g ∈ oddSqf (N₀ - 1)` and coprime `u₁, u₂ ∈ S_g`. -/
lemma dyadic_offdiag_bijection {N₀ : ℕ} (hN₀ : 1 ≤ N₀) (F : ℕ → ℕ → ℂ) :
    (∑ n₁ ∈ oddSqfDyad N₀, ∑ n₂ ∈ oddSqfDyad N₀, if n₁ ≠ n₂ then F n₁ n₂ else 0) =
      ∑ g ∈ oddSqf (N₀ - 1),
        let S_g := (oddSqf (2 * N₀ / g)).filter (fun u => N₀ ≤ g * u ∧ g * u ≤ 2 * N₀ ∧ Nat.Coprime g u)
        ∑ u₁ ∈ S_g, ∑ u₂ ∈ S_g, if Nat.Coprime u₁ u₂ then F (g * u₁) (g * u₂) else 0 := by
  let S_g (g : ℕ) : Finset ℕ :=
    (oddSqf (2 * N₀ / g)).filter (fun u => N₀ ≤ g * u ∧ g * u ≤ 2 * N₀ ∧ Nat.Coprime g u)
  let LHS_set : Finset (ℕ × ℕ) := (oddSqfDyad N₀ ×ˢ oddSqfDyad N₀).filter (fun p => p.1 ≠ p.2)
  let RHS_set : Finset (Σ g : ℕ, ℕ × ℕ) :=
    (oddSqf (N₀ - 1)).sigma (fun g => (S_g g ×ˢ S_g g).filter (fun p => Nat.Coprime p.1 p.2))
  have hLHS : (∑ n₁ ∈ oddSqfDyad N₀, ∑ n₂ ∈ oddSqfDyad N₀, if n₁ ≠ n₂ then F n₁ n₂ else 0) =
      ∑ p ∈ LHS_set, F p.1 p.2 := by
    dsimp only [LHS_set]; rw [Finset.sum_filter, Finset.sum_product]
  have hRHS : (∑ g ∈ oddSqf (N₀ - 1), ∑ u₁ ∈ S_g g, ∑ u₂ ∈ S_g g, if Nat.Coprime u₁ u₂ then F (g * u₁) (g * u₂) else 0) =
      ∑ x ∈ RHS_set, F (x.1 * x.2.1) (x.1 * x.2.2) := by
    dsimp only [RHS_set]; rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl; intro g _
    dsimp only; rw [Finset.sum_filter (s := S_g g ×ˢ S_g g), Finset.sum_product]
  rw [hLHS, hRHS]
  symm
  refine Finset.sum_bij (fun (x : Σ _g : ℕ, ℕ × ℕ) _ => (x.1 * x.2.1, x.1 * x.2.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨g, u₁, u₂⟩ hx
    simp only [RHS_set, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, S_g, oddSqf,
      Finset.mem_Icc] at hx
    rcases hx with ⟨⟨⟨hg1, hgle⟩, hg_odd, hg_sqf⟩, ⟨⟨⟨⟨⟨hu1_1, _⟩, hu1_odd, hu1_sqf⟩, hgu1_lo, hgu1_hi, hcop_g1⟩,
      ⟨⟨⟨hu2_1, _⟩, hu2_odd, hu2_sqf⟩, hgu2_lo, hgu2_hi, hcop_g2⟩⟩, hcop_u⟩⟩
    have hgu1_mem : g * u₁ ∈ oddSqfDyad N₀ := by
      simp only [oddSqfDyad, oddSqf, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨⟨by nlinarith, hgu1_hi⟩, hg_odd.mul hu1_odd, (Nat.squarefree_mul hcop_g1).mpr ⟨hg_sqf, hu1_sqf⟩⟩, hgu1_lo⟩
    have hgu2_mem : g * u₂ ∈ oddSqfDyad N₀ := by
      simp only [oddSqfDyad, oddSqf, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨⟨by nlinarith, hgu2_hi⟩, hg_odd.mul hu2_odd, (Nat.squarefree_mul hcop_g2).mpr ⟨hg_sqf, hu2_sqf⟩⟩, hgu2_lo⟩
    have hne : g * u₁ ≠ g * u₂ := by
      intro heq
      have hu_eq : u₁ = u₂ := mul_left_cancel₀ (by omega) heq
      subst hu_eq
      have hu1_eq1 : u₁ = 1 := by simpa using hcop_u
      subst hu1_eq1; omega
    simp only [LHS_set, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hgu1_mem, hgu2_mem⟩, hne⟩
  · rintro ⟨g, u₁, u₂⟩ hx ⟨g', v₁, v₂⟩ hy heq
    simp only [RHS_set, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, oddSqf, Finset.mem_Icc] at hx hy
    have h1 : g * u₁ = g' * v₁ := congrArg Prod.fst heq
    have h2 : g * u₂ = g' * v₂ := congrArg Prod.snd heq
    have hgcd_l : Nat.gcd (g * u₁) (g * u₂) = g := by rw [Nat.gcd_mul_left, hx.2.2.gcd_eq_one, mul_one]
    have hgcd_r : Nat.gcd (g' * v₁) (g' * v₂) = g' := by rw [Nat.gcd_mul_left, hy.2.2.gcd_eq_one, mul_one]
    have hg_eq : g = g' := by rw [← hgcd_l, h1, h2, hgcd_r]
    subst hg_eq
    have hu1_eq : u₁ = v₁ := mul_left_cancel₀ (by omega) h1
    have hu2_eq : u₂ = v₂ := mul_left_cancel₀ (by omega) h2
    subst hu1_eq; subst hu2_eq; rfl
  · rintro ⟨n₁, n₂⟩ hp
    simp only [LHS_set, oddSqfDyad, oddSqf, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨⟨⟨⟨hn1_1, hn1_hi⟩, hn1_odd, hn1_sqf⟩, hn1_lo⟩,
      ⟨⟨⟨hn2_1, hn2_hi⟩, hn2_odd, hn2_sqf⟩, hn2_lo⟩⟩, hne⟩
    set g := Nat.gcd n₁ n₂
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left n₂ (by omega)
    have hg_d1 : g ∣ n₁ := Nat.gcd_dvd_left n₁ n₂
    have hg_d2 : g ∣ n₂ := Nat.gcd_dvd_right n₁ n₂
    have h1_eq : g * (n₁ / g) = n₁ := Nat.mul_div_cancel' hg_d1
    have h2_eq : g * (n₂ / g) = n₂ := Nat.mul_div_cancel' hg_d2
    have hg_odd : Odd g := by have := hn1_odd; rw [← h1_eq, Nat.odd_mul] at this; exact this.1
    have hu1_odd : Odd (n₁ / g) := by have := hn1_odd; rw [← h1_eq, Nat.odd_mul] at this; exact this.2
    have hu2_odd : Odd (n₂ / g) := by have := hn2_odd; rw [← h2_eq, Nat.odd_mul] at this; exact this.2
    have hg_sqf : Squarefree g := Squarefree.of_mul_left (h1_eq ▸ hn1_sqf)
    have hu1_sqf : Squarefree (n₁ / g) := Squarefree.of_mul_right (h1_eq ▸ hn1_sqf)
    have hu2_sqf : Squarefree (n₂ / g) := Squarefree.of_mul_right (h2_eq ▸ hn2_sqf)
    have hcop_g1 : Nat.Coprime g (n₁ / g) := by
      have hsq : Squarefree (g * (n₁ / g)) := by rwa [h1_eq]
      exact (Nat.squarefree_mul_iff.mp hsq).1
    have hcop_g2 : Nat.Coprime g (n₂ / g) := by
      have hsq : Squarefree (g * (n₂ / g)) := by rwa [h2_eq]
      exact (Nat.squarefree_mul_iff.mp hsq).1
    have hcop_u : Nat.Coprime (n₁ / g) (n₂ / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hg_lt : g < N₀ := by
      by_contra hge
      push Not at hge
      have h1_le2 : n₁ / g ≤ 2 := by
        have : g * (n₁ / g) ≤ g * 2 := by linarith
        exact Nat.le_of_mul_le_mul_left this hg_pos
      have h2_le2 : n₂ / g ≤ 2 := by
        have : g * (n₂ / g) ≤ g * 2 := by linarith
        exact Nat.le_of_mul_le_mul_left this hg_pos
      have hu1_eq1 : n₁ / g = 1 := by rcases hu1_odd with ⟨t, ht⟩; omega
      have hu2_eq1 : n₂ / g = 1 := by rcases hu2_odd with ⟨t, ht⟩; omega
      have : n₁ = n₂ := by rw [← h1_eq, ← h2_eq, hu1_eq1, hu2_eq1]
      exact hne this
    refine ⟨⟨g, (n₁ / g, n₂ / g)⟩, ?_, Prod.ext h1_eq h2_eq⟩
    simp only [RHS_set, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, S_g, oddSqf, Finset.mem_Icc]
    refine ⟨⟨⟨hg_pos, by omega⟩, hg_odd, hg_sqf⟩, ⟨⟨⟨⟨⟨Nat.div_pos (Nat.le_of_dvd (by omega) hg_d1) hg_pos,
      Nat.div_le_div_right hn1_hi⟩, hu1_odd, hu1_sqf⟩, h1_eq.symm ▸ hn1_lo, h1_eq.symm ▸ hn1_hi, hcop_g1⟩,
      ⟨⟨⟨Nat.div_pos (Nat.le_of_dvd (by omega) hg_d2) hg_pos, Nat.div_le_div_right hn2_hi⟩, hu2_odd, hu2_sqf⟩,
        h2_eq.symm ▸ hn2_lo, h2_eq.symm ▸ hn2_hi, hcop_g2⟩⟩, hcop_u⟩⟩

/-- `L²`-norm sum bound over all off-diagonal gcd slices `g ∈ oddSqf (N₀ - 1)`. -/
lemma dyadic_Sg_l2_sum_le {N₀ : ℕ} {D_max : ℝ}
    (hD : ∀ n ∈ oddSqfDyad N₀, (n.divisors.card : ℝ) ≤ D_max) (a : ℕ → ℂ) :
    (∑ g ∈ oddSqf (N₀ - 1),
      ∑ u ∈ (oddSqf (2 * N₀ / g)).filter (fun u => N₀ ≤ g * u ∧ g * u ≤ 2 * N₀ ∧ Nat.Coprime g u),
        ‖a (g * u)‖ ^ 2) ≤
      D_max * ∑ n ∈ oddSqfDyad N₀, ‖a n‖ ^ 2 := by
  have hstep : ∀ g ∈ oddSqf (N₀ - 1),
      (∑ u ∈ (oddSqf (2 * N₀ / g)).filter (fun u => N₀ ≤ g * u ∧ g * u ≤ 2 * N₀ ∧ Nat.Coprime g u), ‖a (g * u)‖ ^ 2) ≤
      ∑ n ∈ (oddSqfDyad N₀).filter (fun n => g ∣ n), ‖a n‖ ^ 2 := by
    intro g hg
    simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hg
    have hg_pos : 0 < g := hg.1.1
    let S_g := (oddSqf (2 * N₀ / g)).filter (fun u => N₀ ≤ g * u ∧ g * u ≤ 2 * N₀ ∧ Nat.Coprime g u)
    have hsub : S_g.image (fun u => g * u) ⊆ (oddSqfDyad N₀).filter (fun n => g ∣ n) := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨u, hu, rfl⟩
      simp only [S_g, oddSqf, Finset.mem_filter, Finset.mem_Icc] at hu
      simp only [oddSqfDyad, oddSqf, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨⟨⟨by nlinarith, hu.2.2.1⟩, hg.2.1.mul hu.1.2.1,
        (Nat.squarefree_mul hu.2.2.2).mpr ⟨hg.2.2, hu.1.2.2⟩⟩, hu.2.1⟩, dvd_mul_right g u⟩
    have hinj : Set.InjOn (fun u => g * u) ↑S_g := fun x _ y _ hxy => mul_left_cancel₀ hg_pos.ne' hxy
    calc ∑ u ∈ S_g, ‖a (g * u)‖ ^ 2
        = ∑ n ∈ S_g.image (fun u => g * u), ‖a n‖ ^ 2 :=
          (Finset.sum_image (f := fun n => ‖a n‖ ^ 2) hinj).symm
      _ ≤ ∑ n ∈ (oddSqfDyad N₀).filter (fun n => g ∣ n), ‖a n‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  calc _ ≤ ∑ g ∈ oddSqf (N₀ - 1), ∑ n ∈ (oddSqfDyad N₀).filter (fun n => g ∣ n), ‖a n‖ ^ 2 := Finset.sum_le_sum hstep
    _ = ∑ n ∈ oddSqfDyad N₀, (((oddSqf (N₀ - 1)).filter (fun g => g ∣ n)).card : ℝ) * ‖a n‖ ^ 2 := by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro n _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ oddSqfDyad N₀, D_max * ‖a n‖ ^ 2 := by
        refine Finset.sum_le_sum (fun n hn => ?_)
        have hn_pos : 0 < n := by
          simp only [oddSqfDyad, oddSqf, Finset.mem_filter, Finset.mem_Icc] at hn; omega
        have hsub : (oddSqf (N₀ - 1)).filter (fun g => g ∣ n) ⊆ n.divisors := fun g hg =>
          Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hg).2, hn_pos.ne'⟩
        exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hD n hn)) (sq_nonneg _)
    _ = D_max * ∑ n ∈ oddSqfDyad N₀, ‖a n‖ ^ 2 := (Finset.mul_sum _ _ _).symm

/-! ## Section 2: Fixed-`g` off-diagonal bound combining the three slices -/

/-- Helper: absolute summability of the `m₀ > K` tail sum in `M3TailTerm` for fixed `u₁, u₂`. -/
private lemma summable_m3Tail_m0 {d M K u₁ u₂ u_ref : ℕ} {c_scale : ℝ}
    (hd_odd : Odd d) (hd_sqf : Squarefree d) (hM : 0 < M)
    (hu1_pos : 0 < u₁) (hu2_pos : 0 < u₂) (hc_pos : 0 < c_scale) :
    Summable (fun m₀ : ℕ =>
      if Odd m₀ ∧ Squarefree m₀ ∧ K < m₀ then
        (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
          ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
            (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
              ∑' s : ℕ, (wSixHat_jac u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
                ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
      else 0) := by
  have hd_pos : 0 < d := by rcases hd_odd with ⟨t, rfl⟩; omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hu_r : (0 : ℝ) < ((u₁ * u₂ : ℕ) : ℝ) := by exact_mod_cast mul_pos hu1_pos hu2_pos
  set C₀ : ℝ := (u₁.divisors.card * u₂.divisors.card : ℕ) *
    (4 * (d : ℝ) ^ 4 * ((u₁ * u₂ : ℕ) : ℝ) ^ 2 / (c_scale ^ 2 * (M : ℝ) ^ 2))
  refine Summable.of_norm_bounded ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left C₀) (fun m₀ => ?_)
  split_ifs with hm₀
  · have hm_pos : 0 < m₀ := by rcases hm₀.1 with ⟨t, rfl⟩; omega
    have hm_r : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm_pos
    have hpk_ge := div_le_pairK0 hd_odd hd_sqf hm₀.1 hm₀.2.1
    have hjac : ‖(jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      have : |jacobiSym (m₀ : ℤ) (u₁ * u₂)| ≤ 1 := by
        rcases jacobiSym.trichotomy (m₀ : ℤ) (u₁ * u₂) with h | h | h <;> simp [h]
      exact_mod_cast this
    rw [norm_mul]
    have hinner : ‖∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
        (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
          ∑' s : ℕ, (wSixHat_jac u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
            ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)‖ ≤
        C₀ * ((m₀ : ℝ) ^ 2)⁻¹ := by
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))).trans ?_
      have hterm_e : ∀ e₁ ∈ u₁.divisors, ∀ e₂ ∈ u₂.divisors,
          ‖(ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
            ∑' s : ℕ, (wSixHat_jac u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
              ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)‖ ≤
            (4 * (d : ℝ) ^ 4 * ((u₁ * u₂ : ℕ) : ℝ) ^ 2 / (c_scale ^ 2 * (M : ℝ) ^ 2)) * ((m₀ : ℝ) ^ 2)⁻¹ := by
        intro e₁ he₁ e₂ he₂
        have he1_pos : 1 ≤ e₁ := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors he₁) hu1_pos
        have he2_pos : 1 ≤ e₂ := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors he₂) hu2_pos
        have hmu1 : ‖(ArithmeticFunction.moebius e₁ : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          have : |ArithmeticFunction.moebius e₁| ≤ 1 := by
            by_cases hs : Squarefree e₁
            · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]; simp [abs_pow]
            · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
          exact_mod_cast this
        have hmu2 : ‖(ArithmeticFunction.moebius e₂ : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          have : |ArithmeticFunction.moebius e₂| ≤ 1 := by
            by_cases hs : Squarefree e₂
            · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]; simp [abs_pow]
            · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
          exact_mod_cast this
        rw [norm_mul, norm_mul]
        set B_s : ℝ := 2 * (d : ℝ) ^ 4 * ((u₁ * u₂ : ℕ) : ℝ) ^ 2 / (c_scale ^ 2 * (M : ℝ) ^ 2) * ((m₀ : ℝ) ^ 2)⁻¹
        have hterm : ∀ s : ℕ, ‖(wSixHat_jac u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
            ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)‖ ≤ B_s * (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹ := fun s => by
          rw [Complex.norm_real, Real.norm_eq_abs]
          set y := c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) * ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)
          have hs_ge1 : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos s
          have he12_ge1 : (1 : ℝ) ≤ ((e₁ * e₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos he1_pos he2_pos
          have hy_ge : c_scale * (m₀ : ℝ) * ((s + 1 : ℕ) : ℝ) * (M : ℝ) / ((d : ℝ) ^ 2 * ((u₁ * u₂ : ℕ) : ℝ)) ≤ y := by
            dsimp only [y]
            have hs_le : ((s + 1 : ℕ) : ℝ) ≤ ((e₁ * e₂ * (s + 1) : ℕ) : ℝ) ^ 2 := by
              have h1 : ((s + 1 : ℕ) : ℝ) ≤ ((e₁ * e₂ : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) :=
                le_mul_of_one_le_left (by positivity) he12_ge1
              have h2 : ((e₁ * e₂ : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) ≤ (((e₁ * e₂ : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ)) ^ 2 := by
                nlinarith [mul_le_mul he12_ge1 hs_ge1 zero_le_one (by positivity)]
              rw [show ((e₁ * e₂ * (s + 1) : ℕ) : ℝ) = ((e₁ * e₂ : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) by push_cast; ring]
              exact h1.trans h2
            have hprod : (m₀ : ℝ) / (d : ℝ) * ((s + 1 : ℕ) : ℝ) ≤ ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) := by
              rw [Nat.cast_mul, Nat.cast_pow]; exact mul_le_mul hpk_ge hs_le (by positivity) (by positivity)
            have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hc_pos.le) (div_nonneg hM_pos.le hd_r.le)
            exact (le_of_eq (by ring)).trans (div_le_div_of_nonneg_right hmul hu_r.le)
          have hy2 : (c_scale * (m₀ : ℝ) * ((s + 1 : ℕ) : ℝ) * (M : ℝ) / ((d : ℝ) ^ 2 * ((u₁ * u₂ : ℕ) : ℝ))) ^ 2 ≤
              (1 + y ^ 2) ^ 3 := by
            have hsq := pow_le_pow_left₀ (by positivity) hy_ge 2
            have hcube : 1 + y ^ 2 ≤ (1 + y ^ 2) ^ 3 := le_self_pow₀ (le_add_of_nonneg_right (sq_nonneg y)) (by norm_num)
            linarith
          calc |wSixHat_jac u_ref y| ≤ 2 / (1 + y ^ 2) ^ 3 := abs_wSixHat_jac_le u_ref y
            _ ≤ 2 / (c_scale * (m₀ : ℝ) * ((s + 1 : ℕ) : ℝ) * (M : ℝ) / ((d : ℝ) ^ 2 * ((u₁ * u₂ : ℕ) : ℝ))) ^ 2 :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) hy2
            _ = B_s * (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
              dsimp only [B_s]
              field_simp [hc_pos.ne', hm_r.ne', hM_pos.ne', hd_r.ne', hu_r.ne', (by positivity : (0 : ℝ) < ((s + 1 : ℕ) : ℝ)).ne']
        have hdom : Summable (fun s : ℕ => B_s * (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
          ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective).mul_left B_s
        have hsn : Summable (fun s : ℕ => ‖(wSixHat_jac u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
            ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hdom
        have htsum_bd : ‖∑' s : ℕ, (wSixHat_jac u_ref (c_scale * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
            ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)‖ ≤
            (4 * (d : ℝ) ^ 4 * ((u₁ * u₂ : ℕ) : ℝ) ^ 2 / (c_scale ^ 2 * (M : ℝ) ^ 2)) * ((m₀ : ℝ) ^ 2)⁻¹ := by
          calc _ ≤ ∑' s : ℕ, ‖(wSixHat_jac u_ref _ : ℂ)‖ := norm_tsum_le_tsum_norm hsn
            _ ≤ ∑' s : ℕ, B_s * (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹ := hsn.tsum_le_tsum hterm hdom
            _ = B_s * ∑' s : ℕ, (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹ := tsum_mul_left
            _ ≤ B_s * 2 := by
                have hrew : (∑' s : ℕ, (((s + 1 : ℕ) : ℝ) ^ 2)⁻¹) = ∑' s : ℕ, (1 : ℝ) / ((s + 1 : ℕ) : ℝ) ^ 2 :=
                  tsum_congr (fun s => by rw [one_div])
                rw [hrew]; exact mul_le_mul_of_nonneg_left tsum_inv_succ_sq_le_two (by positivity)
            _ = (4 * (d : ℝ) ^ 4 * ((u₁ * u₂ : ℕ) : ℝ) ^ 2 / (c_scale ^ 2 * (M : ℝ) ^ 2)) * ((m₀ : ℝ) ^ 2)⁻¹ := by
                dsimp only [B_s]; ring
        calc ‖(ArithmeticFunction.moebius e₁ : ℂ)‖ * ‖(ArithmeticFunction.moebius e₂ : ℂ)‖ * ‖∑' s, _‖
            ≤ (1 * 1) * ((4 * (d : ℝ) ^ 4 * ((u₁ * u₂ : ℕ) : ℝ) ^ 2 / (c_scale ^ 2 * (M : ℝ) ^ 2)) * ((m₀ : ℝ) ^ 2)⁻¹) :=
              mul_le_mul (mul_le_mul hmu1 hmu2 (norm_nonneg _) zero_le_one) htsum_bd (norm_nonneg _) (by norm_num)
          _ = _ := by ring
      refine (Finset.sum_le_sum (fun e₁ he₁ => Finset.sum_le_sum (fun e₂ he₂ => hterm_e e₁ he₁ e₂ he₂))).trans (le_of_eq ?_)
      simp only [Finset.sum_const, nsmul_eq_mul, C₀]; push_cast; ring
    calc ‖(jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ)‖ * ‖∑ e₁ ∈ u₁.divisors, _‖
        ≤ 1 * (C₀ * ((m₀ : ℝ) ^ 2)⁻¹) := mul_le_mul hjac hinner (norm_nonneg _) zero_le_one
      _ = C₀ * ((m₀ : ℝ) ^ 2)⁻¹ := one_mul _
  · rw [norm_zero]; positivity

/-- Helper: bound the `M3TailTerm + M3ErrTerm - M4ErrTerm` sum on one mod-4 slice pair `(S₁, S₂)`
of `S_g` for fixed `g ∈ oddSqf (N₀ - 1)`. -/
private lemma fixed_g_mod4_tail_bound
    {C_IH δ ξ D_max : ℝ} {M N₀ g K u_ref : ℕ}
    (hC : 0 < C_IH) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 2)
    (hξ1 : 1 < ξ) (hξ2 : ξ ≤ 2) (hD_nn : 0 ≤ D_max)
    (hM : 1 ≤ M) (hN₀ : 1 ≤ N₀) (hM_ge : (N₀ : ℝ) ^ (2 - 1 / ξ) ≤ (M : ℝ))
    (hK_le_real : (K : ℝ) ≤ (N₀ : ℝ) ^ 2 / (M : ℝ))
    (hK_ge : (N₀ : ℝ) ^ 2 / (M : ℝ) ≤ (K + 1 : ℝ)) (hK_le_M : K + 1 ≤ M)
    (hg_mem : g ∈ oddSqf (N₀ - 1))
    (hD_g : (g.divisors.card : ℝ) ≤ D_max)
    (hIH : ∀ X Y : ℕ, 1 ≤ X → 1 ≤ Y →
      QuadSieveBound X Y (C_IH * ((X * Y : ℝ) ^ δ) * ((X : ℝ) + (Y : ℝ) ^ ξ)))
    (S₁ S₂ : Finset ℕ)
    (hS1 : S₁ ⊆ (oddSqf (2 * N₀ / g)).filter (fun u => N₀ ≤ g * u ∧ g * u ≤ 2 * N₀ ∧ Nat.Coprime g u))
    (hS2 : S₂ ⊆ (oddSqf (2 * N₀ / g)).filter (fun u => N₀ ≤ g * u ∧ g * u ≤ 2 * N₀ ∧ Nat.Coprime g u))
    (hD1 : ∀ u ∈ S₁, (u.divisors.card : ℝ) ≤ D_max)
    (hD2 : ∀ u ∈ S₂, (u.divisors.card : ℝ) ≤ D_max)
    (hmod4 : ∀ u₁ ∈ S₁, ∀ u₂ ∈ S₂, (u₁ * u₂) % 4 = u_ref % 4)
    (a : ℕ → ℂ) :
    ‖∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then a (g * u₁) * star (a (g * u₂)) * M3TailTerm g M K u₁ u₂ else 0‖ ≤
      (2 * (10 : ℝ) ^ 12) * C_IH * D_max ^ 3 * ((Nat.log 2 (2 * N₀) + 1 : ℝ) ^ 2) *
        (Nat.log 2 M + 1 : ℝ) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) *
        Real.sqrt (∑ u₁ ∈ S₁, ‖a (g * u₁)‖ ^ 2) * Real.sqrt (∑ u₂ ∈ S₂, ‖a (g * u₂)‖ ^ 2) := by
  have hg_info : (1 ≤ g ∧ g ≤ N₀ - 1) ∧ Odd g ∧ Squarefree g := by
    simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hg_mem; exact hg_mem
  have hg_pos : 0 < g := hg_info.1.1
  have hg_lt : g < N₀ := by omega
  have hg_r : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
  have hS1_sub : S₁ ⊆ oddSqf (2 * N₀ / g) := hS1.trans (Finset.filter_subset _ _)
  have hS2_sub : S₂ ⊆ oddSqf (2 * N₀ / g) := hS2.trans (Finset.filter_subset _ _)
  have hS1_rng : ∀ u ∈ S₁, (N₀ : ℝ) / (g : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * ((N₀ : ℝ) / (g : ℝ)) := by
    intro u hu; have hm := (Finset.mem_filter.mp (hS1 hu)).2
    constructor
    · rw [div_le_iff₀ hg_r]; exact_mod_cast (show N₀ ≤ u * g by linarith [hm.1])
    · rw [← mul_div_assoc, le_div_iff₀ hg_r]; exact_mod_cast (show u * g ≤ 2 * N₀ by linarith [hm.2.1])
  have hS2_rng : ∀ u ∈ S₂, (N₀ : ℝ) / (g : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * ((N₀ : ℝ) / (g : ℝ)) := by
    intro u hu; have hm := (Finset.mem_filter.mp (hS2 hu)).2
    constructor
    · rw [div_le_iff₀ hg_r]; exact_mod_cast (show N₀ ≤ u * g by linarith [hm.1])
    · rw [← mul_div_assoc, le_div_iff₀ hg_r]; exact_mod_cast (show u * g ≤ 2 * N₀ by linarith [hm.2.1])
  have hL_N_le : (Nat.log 2 (max 1 (2 * N₀ / g)) + 1 : ℝ) ≤ (Nat.log 2 (2 * N₀) + 1 : ℝ) := by
    have h1 : max 1 (2 * N₀ / g) ≤ 2 * N₀ := max_le (by omega) (Nat.div_le_self _ _)
    exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right h1) 1
  have hL_K_le : (Nat.log 2 (max 1 K) + 1 : ℝ) ≤ (Nat.log 2 M + 1 : ℝ) := by
    have h1 : max 1 K ≤ M := max_le hM (by omega)
    exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right h1) 1
  have hL_M_ge1 : (1 : ℝ) ≤ (Nat.log 2 M + 1 : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hwSixHat_congr : ∀ u₁ ∈ S₁, ∀ u₂ ∈ S₂, ∀ y : ℝ, wSixHat_jac (u₁ * u₂) y = wSixHat_jac u_ref y := by
    intro u₁ hu1 u₂ hu2 y; unfold wSixHat_jac; rw [hmod4 u₁ hu1 u₂ hu2]
  have hwSixHatErr_congr : ∀ u₁ ∈ S₁, ∀ u₂ ∈ S₂, ∀ β : ℝ, wSixHatSqErr (u₁ * u₂) β = wSixHatSqErr u_ref β := by
    intro u₁ hu1 u₂ hu2 β; unfold wSixHatSqErr
    exact congrArg (· - _) (tsum_congr (fun s => hwSixHat_congr u₁ hu1 u₂ hu2 _))
  set a₁ : ℕ → ℂ := fun u => a (g * u)
  set a₂ : ℕ → ℂ := fun u => star (a (g * u))
  set W₁ : ℝ := Real.sqrt (∑ u₁ ∈ S₁, ‖a (g * u₁)‖ ^ 2)
  set W₂ : ℝ := Real.sqrt (∑ u₂ ∈ S₂, ‖a (g * u₂)‖ ^ 2)
  have hW2_eq : Real.sqrt (∑ u₂ ∈ S₂, ‖a₂ u₂‖ ^ 2) = W₂ := by
    dsimp only [W₂, a₂]; congr 1; apply Finset.sum_congr rfl; intro u₂ _; rw [norm_star]
  have hjac2_norm : ∀ u : ℕ, ‖(jacobiSym (2 : ℤ) u : ℂ)‖ ≤ 1 := fun u => by
    rw [Complex.norm_intCast]
    have : |jacobiSym (2 : ℤ) u| ≤ 1 := by rcases jacobiSym.trichotomy (2 : ℤ) u with h | h | h <;> simp [h]
    exact_mod_cast this
  have hmu_norm : ∀ d : ℕ, ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := fun d => by
    rw [Complex.norm_intCast]
    have : |ArithmeticFunction.moebius d| ≤ 1 := by
      by_cases hs : Squarefree d
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]; simp [abs_pow]
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
    exact_mod_cast this
  -- Split the sum into `M3Tail`, `M3Err`, and `M4Err` pieces.
  set Z_tail : ℂ := ∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then a₁ u₁ * a₂ u₂ * M3TailTerm g M K u₁ u₂ else 0
  change ‖Z_tail‖ ≤ (2 * (10 : ℝ) ^ 12) * C_IH * D_max ^ 3 * ((Nat.log 2 (2 * N₀) + 1 : ℝ) ^ 2) *
      (Nat.log 2 M + 1 : ℝ) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) * W₁ * W₂
  have hswap_d : Z_tail = ∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℂ) *
      ((1 / 2 : ℂ) * (∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then
          a₁ u₁ * a₂ u₂ * (((M : ℝ) / (d : ℝ) / Real.sqrt ((u₁ * u₂ : ℕ) : ℝ) : ℝ) : ℂ) *
          ∑' m₀ : ℕ, if Odd m₀ ∧ Squarefree m₀ ∧ K < m₀ then
            (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) * ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
              (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                ∑' s : ℕ, (wSixHat_jac u_ref (1 * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
                  ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
          else 0 else 0) +
       (∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then
          (a₁ u₁ * (jacobiSym (2 : ℤ) u₁ : ℂ)) * (a₂ u₂ * (jacobiSym (2 : ℤ) u₂ : ℂ)) *
            (((M : ℝ) / (d : ℝ) / Real.sqrt ((u₁ * u₂ : ℕ) : ℝ) : ℝ) : ℂ) *
          ∑' m₀ : ℕ, if Odd m₀ ∧ Squarefree m₀ ∧ K < m₀ then
            (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) * ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
              (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                ∑' s : ℕ, (wSixHat_jac u_ref (2 * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
                  ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
          else 0 else 0) -
       (1 / 2 : ℂ) * (∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then
          (a₁ u₁ * (jacobiSym (2 : ℤ) u₁ : ℂ)) * (a₂ u₂ * (jacobiSym (2 : ℤ) u₂ : ℂ)) *
            (((M : ℝ) / (d : ℝ) / Real.sqrt ((u₁ * u₂ : ℕ) : ℝ) : ℝ) : ℂ) *
          ∑' m₀ : ℕ, if Odd m₀ ∧ Squarefree m₀ ∧ K < m₀ then
            (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) * ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
              (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                ∑' s : ℕ, (wSixHat_jac u_ref ((1 / 2 : ℝ) * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) *
                  ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
          else 0 else 0)) := by
    dsimp only [Z_tail, M3TailTerm]
    have hpull : ∀ u₁ ∈ S₁, ∀ u₂ ∈ S₂,
        (if Nat.Coprime u₁ u₂ then a₁ u₁ * a₂ u₂ * ∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℂ) *
          (((M : ℝ) / (d : ℝ) / Real.sqrt ((u₁ * u₂ : ℕ) : ℝ) : ℝ) : ℂ) *
          ∑' m₀ : ℕ, if Odd m₀ ∧ Squarefree m₀ ∧ K < m₀ then
            (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) * ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
              (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                ((1 / 2 : ℂ) * (∑' s : ℕ, (wSixHat_jac (u₁ * u₂) (((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) * ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)) +
                 (jacobiSym (2 : ℤ) (u₁ * u₂) : ℂ) * (∑' s : ℕ, (wSixHat_jac (u₁ * u₂) (2 * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) * ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)) -
                 ((jacobiSym (2 : ℤ) (u₁ * u₂) : ℂ) / 2) * (∑' s : ℕ, (wSixHat_jac (u₁ * u₂) ((1 / 2 : ℝ) * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) * ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)))
          else 0 else 0) =
        ∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℂ) *
          ((1 / 2 : ℂ) * (if Nat.Coprime u₁ u₂ then a₁ u₁ * a₂ u₂ * (((M : ℝ) / (d : ℝ) / Real.sqrt ((u₁ * u₂ : ℕ) : ℝ) : ℝ) : ℂ) *
            ∑' m₀ : ℕ, if Odd m₀ ∧ Squarefree m₀ ∧ K < m₀ then
              (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) * ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
                (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                  ∑' s : ℕ, (wSixHat_jac u_ref (1 * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) * ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
            else 0 else 0) +
           (if Nat.Coprime u₁ u₂ then (a₁ u₁ * (jacobiSym (2 : ℤ) u₁ : ℂ)) * (a₂ u₂ * (jacobiSym (2 : ℤ) u₂ : ℂ)) *
              (((M : ℝ) / (d : ℝ) / Real.sqrt ((u₁ * u₂ : ℕ) : ℝ) : ℝ) : ℂ) *
            ∑' m₀ : ℕ, if Odd m₀ ∧ Squarefree m₀ ∧ K < m₀ then
              (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) * ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
                (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                  ∑' s : ℕ, (wSixHat_jac u_ref (2 * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) * ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
            else 0 else 0) -
           (1 / 2 : ℂ) * (if Nat.Coprime u₁ u₂ then (a₁ u₁ * (jacobiSym (2 : ℤ) u₁ : ℂ)) * (a₂ u₂ * (jacobiSym (2 : ℤ) u₂ : ℂ)) *
              (((M : ℝ) / (d : ℝ) / Real.sqrt ((u₁ * u₂ : ℕ) : ℝ) : ℝ) : ℂ) *
            ∑' m₀ : ℕ, if Odd m₀ ∧ Squarefree m₀ ∧ K < m₀ then
              (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) * ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
                (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                  ∑' s : ℕ, (wSixHat_jac u_ref ((1 / 2 : ℝ) * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) * ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
            else 0 else 0)) := by
      intro u₁ hu1 u₂ hu2
      have hu1_pos : 0 < u₁ := by have := hS1_sub hu1; simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at this; omega
      have hu2_pos : 0 < u₂ := by have := hS2_sub hu2; simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at this; omega
      have : NeZero u₁ := ⟨hu1_pos.ne'⟩
      have : NeZero u₂ := ⟨hu2_pos.ne'⟩
      by_cases hcop : Nat.Coprime u₁ u₂
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcop), Finset.mul_sum]
        apply Finset.sum_congr rfl; intro d hd
        rw [ite_eq_left_of_eq_true _ _ (eq_true hcop), ite_eq_left_of_eq_true _ _ (eq_true hcop),
          ite_eq_left_of_eq_true _ _ (eq_true hcop)]
        have hd_dvd : d ∣ g := Nat.dvd_of_mem_divisors hd
        have hd_odd : Odd d := by
          have := hg_info.2.1; rcases hd_dvd with ⟨k, hk⟩; rw [hk, Nat.odd_mul] at this; exact this.1
        have hd_sqf : Squarefree d := by rcases hd_dvd with ⟨k, hk⟩; exact Squarefree.of_mul_left (hk ▸ hg_info.2.2)
        have hs1 := summable_m3Tail_m0 (K := K) (u_ref := u_ref) (c_scale := 1) hd_odd hd_sqf hM hu1_pos hu2_pos one_pos
        have hs2 := summable_m3Tail_m0 (K := K) (u_ref := u_ref) (c_scale := 2) hd_odd hd_sqf hM hu1_pos hu2_pos two_pos
        have hs3 := summable_m3Tail_m0 (K := K) (u_ref := u_ref) (c_scale := 1 / 2) hd_odd hd_sqf hM hu1_pos hu2_pos (by norm_num)
        have hts_split : (∑' m₀ : ℕ, if Odd m₀ ∧ Squarefree m₀ ∧ K < m₀ then
              (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) * ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
                (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                  ((1 / 2 : ℂ) * (∑' s : ℕ, (wSixHat_jac (u₁ * u₂) (((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) * ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)) +
                   (jacobiSym (2 : ℤ) (u₁ * u₂) : ℂ) * (∑' s : ℕ, (wSixHat_jac (u₁ * u₂) (2 * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) * ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)) -
                   ((jacobiSym (2 : ℤ) (u₁ * u₂) : ℂ) / 2) * (∑' s : ℕ, (wSixHat_jac (u₁ * u₂) ((1 / 2 : ℝ) * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) * ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)))
            else 0) =
            (1 / 2 : ℂ) * (∑' m₀ : ℕ, if Odd m₀ ∧ Squarefree m₀ ∧ K < m₀ then
              (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) * ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
                (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                  ∑' s : ℕ, (wSixHat_jac u_ref (1 * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) * ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
            else 0) +
            (jacobiSym (2 : ℤ) (u₁ * u₂) : ℂ) * (∑' m₀ : ℕ, if Odd m₀ ∧ Squarefree m₀ ∧ K < m₀ then
              (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) * ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
                (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                  ∑' s : ℕ, (wSixHat_jac u_ref (2 * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) * ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
            else 0) -
            ((jacobiSym (2 : ℤ) (u₁ * u₂) : ℂ) / 2) * (∑' m₀ : ℕ, if Odd m₀ ∧ Squarefree m₀ ∧ K < m₀ then
              (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) * ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
                (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                  ∑' s : ℕ, (wSixHat_jac u_ref ((1 / 2 : ℝ) * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) * ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
            else 0) := by
          rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
            ← Summable.tsum_add (hs1.mul_left _) (hs2.mul_left _),
            ← Summable.tsum_sub ((hs1.mul_left _).add (hs2.mul_left _)) (hs3.mul_left _)]
          refine tsum_congr (fun m₀ => ?_)
          split_ifs
          · simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro e₁ _; apply Finset.sum_congr rfl; intro e₂ _
            have hc1 : (∑' s : ℕ, (wSixHat_jac (u₁ * u₂) (((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) * ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)) =
                ∑' s : ℕ, (wSixHat_jac u_ref (1 * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) * ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ) :=
              tsum_congr (fun s => by rw [one_mul, hwSixHat_congr u₁ hu1 u₂ hu2])
            have hc2 : (∑' s : ℕ, (wSixHat_jac (u₁ * u₂) (2 * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) * ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)) =
                ∑' s : ℕ, (wSixHat_jac u_ref (2 * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) * ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ) :=
              tsum_congr (fun s => by rw [hwSixHat_congr u₁ hu1 u₂ hu2])
            have hc3 : (∑' s : ℕ, (wSixHat_jac (u₁ * u₂) ((1 / 2 : ℝ) * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) * ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)) =
                ∑' s : ℕ, (wSixHat_jac u_ref ((1 / 2 : ℝ) * ((pairK0 m₀ d * (e₁ * e₂ * (s + 1)) ^ 2 : ℕ) : ℝ) * ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ) :=
              tsum_congr (fun s => by rw [hwSixHat_congr u₁ hu1 u₂ hu2])
            rw [hc1, hc2, hc3]; ring
          · ring
        rw [hts_split, jacobiSym.mul_right, Int.cast_mul]; ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcop)]
        symm; apply Finset.sum_eq_zero; intro d _
        rw [ite_eq_right_of_eq_false _ _ (eq_false hcop), ite_eq_right_of_eq_false _ _ (eq_false hcop),
          ite_eq_right_of_eq_false _ _ (eq_false hcop)]; ring
    calc _ = ∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, ∑ d ∈ g.divisors, _ :=
          Finset.sum_congr rfl (fun u₁ hu1 => Finset.sum_congr rfl (fun u₂ hu2 => hpull u₁ hu1 u₂ hu2))
      _ = ∑ u₁ ∈ S₁, ∑ d ∈ g.divisors, ∑ u₂ ∈ S₂, _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ d ∈ g.divisors, ∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, _ := Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl; intro d _
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [hswap_d]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun d hd => ?_)).trans (by
    rw [Finset.sum_const, nsmul_eq_mul]
    calc (g.divisors.card : ℝ) * ((2 * (10 : ℝ) ^ 12) * C_IH * D_max ^ 2 * ((Nat.log 2 (2 * N₀) + 1 : ℝ) ^ 2) *
            (Nat.log 2 M + 1 : ℝ) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) * W₁ * W₂)
        ≤ D_max * ((2 * (10 : ℝ) ^ 12) * C_IH * D_max ^ 2 * ((Nat.log 2 (2 * N₀) + 1 : ℝ) ^ 2) *
            (Nat.log 2 M + 1 : ℝ) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) * W₁ * W₂) :=
          mul_le_mul_of_nonneg_right hD_g (by positivity)
      _ = _ := by ring)
  · have hd_dvd : d ∣ g := Nat.dvd_of_mem_divisors hd
    have hd_odd : Odd d := by have := hg_info.2.1; rcases hd_dvd with ⟨k, hk⟩; rw [hk, Nat.odd_mul] at this; exact this.1
    have hd_sqf : Squarefree d := by rcases hd_dvd with ⟨k, hk⟩; exact Squarefree.of_mul_left (hk ▸ hg_info.2.2)
    have hb1 := M3Tail_slice_bound (c_scale := 1) (u_ref := u_ref) hC hδ_pos hδ_le hξ1 hξ2 (by norm_num) hD_nn
      hM hN₀ hM_ge hK_ge hK_le_M hg_pos hg_lt hd_odd hd_sqf hd_dvd hIH S₁ S₂ hS1_sub hS2_sub hS1_rng hS2_rng hD1 hD2 a₁ a₂
    have hb2 := M3Tail_slice_bound (c_scale := 2) (u_ref := u_ref) hC hδ_pos hδ_le hξ1 hξ2 (by norm_num) hD_nn
      hM hN₀ hM_ge hK_ge hK_le_M hg_pos hg_lt hd_odd hd_sqf hd_dvd hIH S₁ S₂ hS1_sub hS2_sub hS1_rng hS2_rng hD1 hD2
      (fun u => a₁ u * (jacobiSym (2 : ℤ) u : ℂ)) (fun u => a₂ u * (jacobiSym (2 : ℤ) u : ℂ))
    have hb3 := M3Tail_slice_bound (c_scale := 1 / 2) (u_ref := u_ref) hC hδ_pos hδ_le hξ1 hξ2 le_rfl hD_nn
      hM hN₀ hM_ge hK_ge hK_le_M hg_pos hg_lt hd_odd hd_sqf hd_dvd hIH S₁ S₂ hS1_sub hS2_sub hS1_rng hS2_rng hD1 hD2
      (fun u => a₁ u * (jacobiSym (2 : ℤ) u : ℂ)) (fun u => a₂ u * (jacobiSym (2 : ℤ) u : ℂ))
    have hW1_j : Real.sqrt (∑ u₁ ∈ S₁, ‖a₁ u₁ * (jacobiSym (2 : ℤ) u₁ : ℂ)‖ ^ 2) ≤ W₁ :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum (fun u₁ _ => by
        rw [norm_mul, mul_pow]
        exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) (hjac2_norm u₁)) (sq_nonneg _)).trans_eq (mul_one _)))
    have hW2_j : Real.sqrt (∑ u₂ ∈ S₂, ‖a₂ u₂ * (jacobiSym (2 : ℤ) u₂ : ℂ)‖ ^ 2) ≤ W₂ := by
      rw [← hW2_eq]
      exact Real.sqrt_le_sqrt (Finset.sum_le_sum (fun u₂ _ => by
        rw [norm_mul, mul_pow]
        exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) (hjac2_norm u₂)) (sq_nonneg _)).trans_eq (mul_one _)))
    set B_t : ℝ := (10 : ℝ) ^ 12 * C_IH * D_max ^ 2 * ((Nat.log 2 (2 * N₀) + 1 : ℝ) ^ 2) *
      (Nat.log 2 M + 1 : ℝ) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) * W₁ * W₂
    have hlift : (10 : ℝ) ^ 12 * C_IH * D_max ^ 2 * ((Nat.log 2 (max 1 (2 * N₀ / g)) + 1 : ℝ) ^ 2) *
        (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) ≤
        (10 : ℝ) ^ 12 * C_IH * D_max ^ 2 * ((Nat.log 2 (2 * N₀) + 1 : ℝ) ^ 2) *
        (Nat.log 2 M + 1 : ℝ) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) := by
      have hsq : ((Nat.log 2 (max 1 (2 * N₀ / g)) + 1 : ℝ) ^ 2) ≤ ((Nat.log 2 (2 * N₀) + 1 : ℝ) ^ 2) :=
        pow_le_pow_left₀ (by positivity) hL_N_le 2
      have h1 : ((Nat.log 2 (max 1 (2 * N₀ / g)) + 1 : ℝ) ^ 2) ≤
          ((Nat.log 2 (2 * N₀) + 1 : ℝ) ^ 2) * (Nat.log 2 M + 1 : ℝ) :=
        hsq.trans (le_mul_of_one_le_right (by positivity) hL_M_ge1)
      calc _ = ((10 : ℝ) ^ 12 * C_IH * D_max ^ 2 * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ)) *
            ((Nat.log 2 (max 1 (2 * N₀ / g)) + 1 : ℝ) ^ 2) := by ring
        _ ≤ ((10 : ℝ) ^ 12 * C_IH * D_max ^ 2 * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ)) *
            (((Nat.log 2 (2 * N₀) + 1 : ℝ) ^ 2) * (Nat.log 2 M + 1 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    rw [hW2_eq] at hb1
    have hb1' := hb1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlift (by positivity)) (by positivity))
    have hb2' := hb2.trans (mul_le_mul (mul_le_mul hlift hW1_j (Real.sqrt_nonneg _) (by positivity)) hW2_j (Real.sqrt_nonneg _) (by positivity))
    have hb3' := hb3.trans (mul_le_mul (mul_le_mul hlift hW1_j (Real.sqrt_nonneg _) (by positivity)) hW2_j (Real.sqrt_nonneg _) (by positivity))
    rw [norm_mul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have htri : ∀ x y z : ℂ, ‖(1 / 2 : ℂ) * x + y - (1 / 2 : ℂ) * z‖ ≤ (1 / 2) * ‖x‖ + ‖y‖ + (1 / 2) * ‖z‖ := fun x y z => by
      have h1 := norm_sub_le ((1 / 2 : ℂ) * x + y) ((1 / 2 : ℂ) * z)
      have h2 := norm_add_le ((1 / 2 : ℂ) * x) y
      rw [norm_mul, hhalf] at h1 h2; linarith
    have hcomb : ∀ x y z : ℂ, ‖x‖ ≤ B_t → ‖y‖ ≤ B_t → ‖z‖ ≤ B_t →
        ‖(1 / 2 : ℂ) * x + y - (1 / 2 : ℂ) * z‖ ≤ 2 * B_t := fun x y z hx hy hz =>
      (htri x y z).trans (by linarith)
    refine (mul_le_mul (hmu_norm d) (hcomb _ _ _ hb1' hb2' hb3') (norm_nonneg _) zero_le_one).trans_eq ?_
    dsimp only [B_t]; ring

private lemma fixed_g_mod4_err3_bound
    {C_IH δ ξ D_max : ℝ} {M N₀ g K u_ref : ℕ}
    (hC : 0 < C_IH) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 2)
    (hξ1 : 1 < ξ) (hξ2 : ξ ≤ 2) (hD_nn : 0 ≤ D_max)
    (hM : 1 ≤ M) (hN₀ : 1 ≤ N₀) (hM_ge : (N₀ : ℝ) ^ (2 - 1 / ξ) ≤ (M : ℝ))
    (hK_le_real : (K : ℝ) ≤ (N₀ : ℝ) ^ 2 / (M : ℝ))
    (hK_ge : (N₀ : ℝ) ^ 2 / (M : ℝ) ≤ (K + 1 : ℝ)) (hK_le_M : K + 1 ≤ M)
    (hg_mem : g ∈ oddSqf (N₀ - 1))
    (hD_g : (g.divisors.card : ℝ) ≤ D_max)
    (hIH : ∀ X Y : ℕ, 1 ≤ X → 1 ≤ Y →
      QuadSieveBound X Y (C_IH * ((X * Y : ℝ) ^ δ) * ((X : ℝ) + (Y : ℝ) ^ ξ)))
    (S₁ S₂ : Finset ℕ)
    (hS1 : S₁ ⊆ (oddSqf (2 * N₀ / g)).filter (fun u => N₀ ≤ g * u ∧ g * u ≤ 2 * N₀ ∧ Nat.Coprime g u))
    (hS2 : S₂ ⊆ (oddSqf (2 * N₀ / g)).filter (fun u => N₀ ≤ g * u ∧ g * u ≤ 2 * N₀ ∧ Nat.Coprime g u))
    (hD1 : ∀ u ∈ S₁, (u.divisors.card : ℝ) ≤ D_max)
    (hD2 : ∀ u ∈ S₂, (u.divisors.card : ℝ) ≤ D_max)
    (hmod4 : ∀ u₁ ∈ S₁, ∀ u₂ ∈ S₂, (u₁ * u₂) % 4 = u_ref % 4)
    (a : ℕ → ℂ) :
    ‖∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then a (g * u₁) * star (a (g * u₂)) * M3ErrTerm g M K u₁ u₂ else 0‖ ≤
      (2 * (10 : ℝ) ^ 10) * C_IH * D_max ^ 3 * ((Nat.log 2 (2 * N₀) + 1 : ℝ) ^ 2) *
        (Nat.log 2 M + 1 : ℝ) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) *
        Real.sqrt (∑ u₁ ∈ S₁, ‖a (g * u₁)‖ ^ 2) * Real.sqrt (∑ u₂ ∈ S₂, ‖a (g * u₂)‖ ^ 2) := by
  have hg_info : (1 ≤ g ∧ g ≤ N₀ - 1) ∧ Odd g ∧ Squarefree g := by
    simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hg_mem; exact hg_mem
  have hg_pos : 0 < g := hg_info.1.1
  have hg_lt : g < N₀ := by omega
  have hg_r : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
  have hS1_sub : S₁ ⊆ oddSqf (2 * N₀ / g) := hS1.trans (Finset.filter_subset _ _)
  have hS2_sub : S₂ ⊆ oddSqf (2 * N₀ / g) := hS2.trans (Finset.filter_subset _ _)
  have hS1_rng : ∀ u ∈ S₁, (N₀ : ℝ) / (g : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * ((N₀ : ℝ) / (g : ℝ)) := by
    intro u hu; have hm := (Finset.mem_filter.mp (hS1 hu)).2
    constructor
    · rw [div_le_iff₀ hg_r]; exact_mod_cast (show N₀ ≤ u * g by linarith [hm.1])
    · rw [← mul_div_assoc, le_div_iff₀ hg_r]; exact_mod_cast (show u * g ≤ 2 * N₀ by linarith [hm.2.1])
  have hS2_rng : ∀ u ∈ S₂, (N₀ : ℝ) / (g : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * ((N₀ : ℝ) / (g : ℝ)) := by
    intro u hu; have hm := (Finset.mem_filter.mp (hS2 hu)).2
    constructor
    · rw [div_le_iff₀ hg_r]; exact_mod_cast (show N₀ ≤ u * g by linarith [hm.1])
    · rw [← mul_div_assoc, le_div_iff₀ hg_r]; exact_mod_cast (show u * g ≤ 2 * N₀ by linarith [hm.2.1])
  have hL_N_le : (Nat.log 2 (max 1 (2 * N₀ / g)) + 1 : ℝ) ≤ (Nat.log 2 (2 * N₀) + 1 : ℝ) := by
    have h1 : max 1 (2 * N₀ / g) ≤ 2 * N₀ := max_le (by omega) (Nat.div_le_self _ _)
    exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right h1) 1
  have hL_K_le : (Nat.log 2 (max 1 K) + 1 : ℝ) ≤ (Nat.log 2 M + 1 : ℝ) := by
    have h1 : max 1 K ≤ M := max_le hM (by omega)
    exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right h1) 1
  have hL_M_ge1 : (1 : ℝ) ≤ (Nat.log 2 M + 1 : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hwSixHat_congr : ∀ u₁ ∈ S₁, ∀ u₂ ∈ S₂, ∀ y : ℝ, wSixHat_jac (u₁ * u₂) y = wSixHat_jac u_ref y := by
    intro u₁ hu1 u₂ hu2 y; unfold wSixHat_jac; rw [hmod4 u₁ hu1 u₂ hu2]
  have hwSixHatErr_congr : ∀ u₁ ∈ S₁, ∀ u₂ ∈ S₂, ∀ β : ℝ, wSixHatSqErr (u₁ * u₂) β = wSixHatSqErr u_ref β := by
    intro u₁ hu1 u₂ hu2 β; unfold wSixHatSqErr
    exact congrArg (· - _) (tsum_congr (fun s => hwSixHat_congr u₁ hu1 u₂ hu2 _))
  set a₁ : ℕ → ℂ := fun u => a (g * u)
  set a₂ : ℕ → ℂ := fun u => star (a (g * u))
  set W₁ : ℝ := Real.sqrt (∑ u₁ ∈ S₁, ‖a (g * u₁)‖ ^ 2)
  set W₂ : ℝ := Real.sqrt (∑ u₂ ∈ S₂, ‖a (g * u₂)‖ ^ 2)
  have hW2_eq : Real.sqrt (∑ u₂ ∈ S₂, ‖a₂ u₂‖ ^ 2) = W₂ := by
    dsimp only [W₂, a₂]; congr 1; apply Finset.sum_congr rfl; intro u₂ _; rw [norm_star]
  have hjac2_norm : ∀ u : ℕ, ‖(jacobiSym (2 : ℤ) u : ℂ)‖ ≤ 1 := fun u => by
    rw [Complex.norm_intCast]
    have : |jacobiSym (2 : ℤ) u| ≤ 1 := by rcases jacobiSym.trichotomy (2 : ℤ) u with h | h | h <;> simp [h]
    exact_mod_cast this
  have hmu_norm : ∀ d : ℕ, ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := fun d => by
    rw [Complex.norm_intCast]
    have : |ArithmeticFunction.moebius d| ≤ 1 := by
      by_cases hs : Squarefree d
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]; simp [abs_pow]
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
    exact_mod_cast this
  -- Split the sum into `M3Tail`, `M3Err`, and `M4Err` pieces.
  set Z_err3 : ℂ := ∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then a₁ u₁ * a₂ u₂ * M3ErrTerm g M K u₁ u₂ else 0
  change ‖Z_err3‖ ≤ (2 * (10 : ℝ) ^ 10) * C_IH * D_max ^ 3 * ((Nat.log 2 (2 * N₀) + 1 : ℝ) ^ 2) *
      (Nat.log 2 M + 1 : ℝ) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) * W₁ * W₂
  have hswap_d : Z_err3 = ∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℂ) *
      ((1 / 2 : ℂ) * (∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then
          a₁ u₁ * a₂ u₂ * (((M : ℝ) / (d : ℝ) / Real.sqrt ((u₁ * u₂ : ℕ) : ℝ) : ℝ) : ℂ) *
          ∑ m₀ ∈ oddSqf K, (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) * ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
            (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
              (wSixHatSqErr u_ref (1 * ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) * ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
          else 0) +
       (∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then
          (a₁ u₁ * (jacobiSym (2 : ℤ) u₁ : ℂ)) * (a₂ u₂ * (jacobiSym (2 : ℤ) u₂ : ℂ)) *
            (((M : ℝ) / (d : ℝ) / Real.sqrt ((u₁ * u₂ : ℕ) : ℝ) : ℝ) : ℂ) *
          ∑ m₀ ∈ oddSqf K, (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) * ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
            (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
              (wSixHatSqErr u_ref (2 * ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) * ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
          else 0) -
       (1 / 2 : ℂ) * (∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then
          (a₁ u₁ * (jacobiSym (2 : ℤ) u₁ : ℂ)) * (a₂ u₂ * (jacobiSym (2 : ℤ) u₂ : ℂ)) *
            (((M : ℝ) / (d : ℝ) / Real.sqrt ((u₁ * u₂ : ℕ) : ℝ) : ℝ) : ℂ) *
          ∑ m₀ ∈ oddSqf K, (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) * ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
            (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
              (wSixHatSqErr u_ref ((1 / 2 : ℝ) * ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) * ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
          else 0)) := by
    dsimp only [Z_err3, M3ErrTerm]
    have hpull : ∀ u₁ ∈ S₁, ∀ u₂ ∈ S₂,
        (if Nat.Coprime u₁ u₂ then a₁ u₁ * a₂ u₂ * ∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℂ) *
          (((M : ℝ) / (d : ℝ) / Real.sqrt ((u₁ * u₂ : ℕ) : ℝ) : ℝ) : ℂ) *
          ∑ m₀ ∈ oddSqf K, (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) * ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
            (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
              ((1 / 2 : ℂ) * (wSixHatSqErr (u₁ * u₂) (((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) * ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ) +
               (jacobiSym (2 : ℤ) (u₁ * u₂) : ℂ) * (wSixHatSqErr (u₁ * u₂) (2 * ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) * ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ) -
               ((jacobiSym (2 : ℤ) (u₁ * u₂) : ℂ) / 2) * (wSixHatSqErr (u₁ * u₂) ((1 / 2 : ℝ) * ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) * ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ))
          else 0) =
        ∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℂ) *
          ((1 / 2 : ℂ) * (if Nat.Coprime u₁ u₂ then a₁ u₁ * a₂ u₂ * (((M : ℝ) / (d : ℝ) / Real.sqrt ((u₁ * u₂ : ℕ) : ℝ) : ℝ) : ℂ) *
            ∑ m₀ ∈ oddSqf K, (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) * ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
              (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                (wSixHatSqErr u_ref (1 * ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) * ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
            else 0) +
           (if Nat.Coprime u₁ u₂ then (a₁ u₁ * (jacobiSym (2 : ℤ) u₁ : ℂ)) * (a₂ u₂ * (jacobiSym (2 : ℤ) u₂ : ℂ)) *
              (((M : ℝ) / (d : ℝ) / Real.sqrt ((u₁ * u₂ : ℕ) : ℝ) : ℝ) : ℂ) *
            ∑ m₀ ∈ oddSqf K, (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) * ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
              (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                (wSixHatSqErr u_ref (2 * ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) * ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
            else 0) -
           (1 / 2 : ℂ) * (if Nat.Coprime u₁ u₂ then (a₁ u₁ * (jacobiSym (2 : ℤ) u₁ : ℂ)) * (a₂ u₂ * (jacobiSym (2 : ℤ) u₂ : ℂ)) *
              (((M : ℝ) / (d : ℝ) / Real.sqrt ((u₁ * u₂ : ℕ) : ℝ) : ℝ) : ℂ) *
            ∑ m₀ ∈ oddSqf K, (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) * ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
              (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                (wSixHatSqErr u_ref ((1 / 2 : ℝ) * ((pairK0 m₀ d * (e₁ * e₂) ^ 2 : ℕ) : ℝ) * ((M : ℝ) / (d : ℝ)) / ((u₁ * u₂ : ℕ) : ℝ)) : ℂ)
            else 0)) := by
      intro u₁ hu1 u₂ hu2
      have hu1_pos : 0 < u₁ := by have := hS1_sub hu1; simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at this; omega
      have hu2_pos : 0 < u₂ := by have := hS2_sub hu2; simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at this; omega
      have : NeZero u₁ := ⟨hu1_pos.ne'⟩
      have : NeZero u₂ := ⟨hu2_pos.ne'⟩
      by_cases hcop : Nat.Coprime u₁ u₂
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcop), Finset.mul_sum]
        apply Finset.sum_congr rfl; intro d _
        rw [ite_eq_left_of_eq_true _ _ (eq_true hcop), ite_eq_left_of_eq_true _ _ (eq_true hcop),
          ite_eq_left_of_eq_true _ _ (eq_true hcop), jacobiSym.mul_right, Int.cast_mul]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro m₀ _
        apply Finset.sum_congr rfl; intro e₁ _
        apply Finset.sum_congr rfl; intro e₂ _
        rw [hwSixHatErr_congr u₁ hu1 u₂ hu2, hwSixHatErr_congr u₁ hu1 u₂ hu2,
          hwSixHatErr_congr u₁ hu1 u₂ hu2, one_mul]; ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcop)]
        symm; apply Finset.sum_eq_zero; intro d _
        rw [ite_eq_right_of_eq_false _ _ (eq_false hcop), ite_eq_right_of_eq_false _ _ (eq_false hcop),
          ite_eq_right_of_eq_false _ _ (eq_false hcop)]; ring
    calc _ = ∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, ∑ d ∈ g.divisors, _ :=
          Finset.sum_congr rfl (fun u₁ hu1 => Finset.sum_congr rfl (fun u₂ hu2 => hpull u₁ hu1 u₂ hu2))
      _ = ∑ u₁ ∈ S₁, ∑ d ∈ g.divisors, ∑ u₂ ∈ S₂, _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ d ∈ g.divisors, ∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, _ := Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl; intro d _
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [hswap_d]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun d hd => ?_)).trans (by
    rw [Finset.sum_const, nsmul_eq_mul]
    calc (g.divisors.card : ℝ) * ((2 * (10 : ℝ) ^ 10) * C_IH * D_max ^ 2 * ((Nat.log 2 (2 * N₀) + 1 : ℝ) ^ 2) *
            (Nat.log 2 M + 1 : ℝ) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) * W₁ * W₂)
        ≤ D_max * ((2 * (10 : ℝ) ^ 10) * C_IH * D_max ^ 2 * ((Nat.log 2 (2 * N₀) + 1 : ℝ) ^ 2) *
            (Nat.log 2 M + 1 : ℝ) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) * W₁ * W₂) :=
          mul_le_mul_of_nonneg_right hD_g (by positivity)
      _ = _ := by ring)
  · have hd_dvd : d ∣ g := Nat.dvd_of_mem_divisors hd
    have hd_odd : Odd d := by have := hg_info.2.1; rcases hd_dvd with ⟨k, hk⟩; rw [hk, Nat.odd_mul] at this; exact this.1
    have hd_sqf : Squarefree d := by rcases hd_dvd with ⟨k, hk⟩; exact Squarefree.of_mul_left (hk ▸ hg_info.2.2)
    have hb1 := M3Err_slice_bound (c_scale := 1) (u_ref := u_ref) hC hδ_pos hδ_le hξ1 hξ2 (by norm_num) hD_nn
      hM hN₀ hM_ge hK_le_real (by omega) hg_pos hg_lt hd_odd hd_sqf hd_dvd hIH S₁ S₂ hS1_sub hS2_sub hS1_rng hS2_rng hD1 hD2 a₁ a₂
    have hb2 := M3Err_slice_bound (c_scale := 2) (u_ref := u_ref) hC hδ_pos hδ_le hξ1 hξ2 (by norm_num) hD_nn
      hM hN₀ hM_ge hK_le_real (by omega) hg_pos hg_lt hd_odd hd_sqf hd_dvd hIH S₁ S₂ hS1_sub hS2_sub hS1_rng hS2_rng hD1 hD2
      (fun u => a₁ u * (jacobiSym (2 : ℤ) u : ℂ)) (fun u => a₂ u * (jacobiSym (2 : ℤ) u : ℂ))
    have hb3 := M3Err_slice_bound (c_scale := 1 / 2) (u_ref := u_ref) hC hδ_pos hδ_le hξ1 hξ2 le_rfl hD_nn
      hM hN₀ hM_ge hK_le_real (by omega) hg_pos hg_lt hd_odd hd_sqf hd_dvd hIH S₁ S₂ hS1_sub hS2_sub hS1_rng hS2_rng hD1 hD2
      (fun u => a₁ u * (jacobiSym (2 : ℤ) u : ℂ)) (fun u => a₂ u * (jacobiSym (2 : ℤ) u : ℂ))
    have hW1_j : Real.sqrt (∑ u₁ ∈ S₁, ‖a₁ u₁ * (jacobiSym (2 : ℤ) u₁ : ℂ)‖ ^ 2) ≤ W₁ :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum (fun u₁ _ => by
        rw [norm_mul, mul_pow]
        exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) (hjac2_norm u₁)) (sq_nonneg _)).trans_eq (mul_one _)))
    have hW2_j : Real.sqrt (∑ u₂ ∈ S₂, ‖a₂ u₂ * (jacobiSym (2 : ℤ) u₂ : ℂ)‖ ^ 2) ≤ W₂ := by
      rw [← hW2_eq]
      exact Real.sqrt_le_sqrt (Finset.sum_le_sum (fun u₂ _ => by
        rw [norm_mul, mul_pow]
        exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) (hjac2_norm u₂)) (sq_nonneg _)).trans_eq (mul_one _)))
    set B_e : ℝ := (10 : ℝ) ^ 10 * C_IH * D_max ^ 2 * ((Nat.log 2 (2 * N₀) + 1 : ℝ) ^ 2) *
      (Nat.log 2 M + 1 : ℝ) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) * W₁ * W₂
    have hlift : (10 : ℝ) ^ 10 * C_IH * D_max ^ 2 * ((Nat.log 2 (max 1 (2 * N₀ / g)) + 1 : ℝ) ^ 2) *
        (Nat.log 2 (max 1 K) + 1 : ℝ) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) ≤
        (10 : ℝ) ^ 10 * C_IH * D_max ^ 2 * ((Nat.log 2 (2 * N₀) + 1 : ℝ) ^ 2) *
        (Nat.log 2 M + 1 : ℝ) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) := by
      have hsq : ((Nat.log 2 (max 1 (2 * N₀ / g)) + 1 : ℝ) ^ 2) ≤ ((Nat.log 2 (2 * N₀) + 1 : ℝ) ^ 2) :=
        pow_le_pow_left₀ (by positivity) hL_N_le 2
      have hmul := mul_le_mul hsq hL_K_le (by positivity) (by positivity)
      calc _ = ((10 : ℝ) ^ 10 * C_IH * D_max ^ 2 * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ)) *
            (((Nat.log 2 (max 1 (2 * N₀ / g)) + 1 : ℝ) ^ 2) * (Nat.log 2 (max 1 K) + 1 : ℝ)) := by ring
        _ ≤ ((10 : ℝ) ^ 10 * C_IH * D_max ^ 2 * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ)) *
            (((Nat.log 2 (2 * N₀) + 1 : ℝ) ^ 2) * (Nat.log 2 M + 1 : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = _ := by ring
    rw [hW2_eq] at hb1
    have hb1' := hb1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlift (by positivity)) (by positivity))
    have hb2' := hb2.trans (mul_le_mul (mul_le_mul hlift hW1_j (Real.sqrt_nonneg _) (by positivity)) hW2_j (Real.sqrt_nonneg _) (by positivity))
    have hb3' := hb3.trans (mul_le_mul (mul_le_mul hlift hW1_j (Real.sqrt_nonneg _) (by positivity)) hW2_j (Real.sqrt_nonneg _) (by positivity))
    rw [norm_mul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have htri : ∀ x y z : ℂ, ‖(1 / 2 : ℂ) * x + y - (1 / 2 : ℂ) * z‖ ≤ (1 / 2) * ‖x‖ + ‖y‖ + (1 / 2) * ‖z‖ := fun x y z => by
      have h1 := norm_sub_le ((1 / 2 : ℂ) * x + y) ((1 / 2 : ℂ) * z)
      have h2 := norm_add_le ((1 / 2 : ℂ) * x) y
      rw [norm_mul, hhalf] at h1 h2; linarith
    have hcomb : ∀ x y z : ℂ, ‖x‖ ≤ B_e → ‖y‖ ≤ B_e → ‖z‖ ≤ B_e →
        ‖(1 / 2 : ℂ) * x + y - (1 / 2 : ℂ) * z‖ ≤ 2 * B_e := fun x y z hx hy hz =>
      (htri x y z).trans (by linarith)
    refine (mul_le_mul (hmu_norm d) (hcomb _ _ _ hb1' hb2' hb3') (norm_nonneg _) zero_le_one).trans_eq ?_
    dsimp only [B_e]; ring

private lemma fixed_g_mod4_err4_bound
    {C_IH δ ξ D_max : ℝ} {M N₀ g K u_ref : ℕ}
    (hC : 0 < C_IH) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 2)
    (hξ1 : 1 < ξ) (hξ2 : ξ ≤ 2) (hD_nn : 0 ≤ D_max)
    (hM : 1 ≤ M) (hN₀ : 1 ≤ N₀) (hM_ge : (N₀ : ℝ) ^ (2 - 1 / ξ) ≤ (M : ℝ))
    (hK_le_real : (K : ℝ) ≤ (N₀ : ℝ) ^ 2 / (M : ℝ))
    (hK_ge : (N₀ : ℝ) ^ 2 / (M : ℝ) ≤ (K + 1 : ℝ)) (hK_le_M : K + 1 ≤ M)
    (hg_mem : g ∈ oddSqf (N₀ - 1))
    (hD_g : (g.divisors.card : ℝ) ≤ D_max)
    (hIH : ∀ X Y : ℕ, 1 ≤ X → 1 ≤ Y →
      QuadSieveBound X Y (C_IH * ((X * Y : ℝ) ^ δ) * ((X : ℝ) + (Y : ℝ) ^ ξ)))
    (S₁ S₂ : Finset ℕ)
    (hS1 : S₁ ⊆ (oddSqf (2 * N₀ / g)).filter (fun u => N₀ ≤ g * u ∧ g * u ≤ 2 * N₀ ∧ Nat.Coprime g u))
    (hS2 : S₂ ⊆ (oddSqf (2 * N₀ / g)).filter (fun u => N₀ ≤ g * u ∧ g * u ≤ 2 * N₀ ∧ Nat.Coprime g u))
    (hD1 : ∀ u ∈ S₁, (u.divisors.card : ℝ) ≤ D_max)
    (hD2 : ∀ u ∈ S₂, (u.divisors.card : ℝ) ≤ D_max)
    (hmod4 : ∀ u₁ ∈ S₁, ∀ u₂ ∈ S₂, (u₁ * u₂) % 4 = u_ref % 4)
    (a : ℕ → ℂ) :
    ‖∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then a (g * u₁) * star (a (g * u₂)) * M4ErrTerm g M K u₁ u₂ else 0‖ ≤
      (10 : ℝ) ^ 7 * C_IH * D_max ^ 3 * ((Nat.log 2 (2 * N₀) + 1 : ℝ) ^ 2) *
        (Nat.log 2 M + 1 : ℝ) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) *
        Real.sqrt (∑ u₁ ∈ S₁, ‖a (g * u₁)‖ ^ 2) * Real.sqrt (∑ u₂ ∈ S₂, ‖a (g * u₂)‖ ^ 2) := by
  have hg_info : (1 ≤ g ∧ g ≤ N₀ - 1) ∧ Odd g ∧ Squarefree g := by
    simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hg_mem; exact hg_mem
  have hg_pos : 0 < g := hg_info.1.1
  have hg_lt : g < N₀ := by omega
  have hg_r : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
  have hS1_sub : S₁ ⊆ oddSqf (2 * N₀ / g) := hS1.trans (Finset.filter_subset _ _)
  have hS2_sub : S₂ ⊆ oddSqf (2 * N₀ / g) := hS2.trans (Finset.filter_subset _ _)
  have hS1_rng : ∀ u ∈ S₁, (N₀ : ℝ) / (g : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * ((N₀ : ℝ) / (g : ℝ)) := by
    intro u hu; have hm := (Finset.mem_filter.mp (hS1 hu)).2
    constructor
    · rw [div_le_iff₀ hg_r]; exact_mod_cast (show N₀ ≤ u * g by linarith [hm.1])
    · rw [← mul_div_assoc, le_div_iff₀ hg_r]; exact_mod_cast (show u * g ≤ 2 * N₀ by linarith [hm.2.1])
  have hS2_rng : ∀ u ∈ S₂, (N₀ : ℝ) / (g : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * ((N₀ : ℝ) / (g : ℝ)) := by
    intro u hu; have hm := (Finset.mem_filter.mp (hS2 hu)).2
    constructor
    · rw [div_le_iff₀ hg_r]; exact_mod_cast (show N₀ ≤ u * g by linarith [hm.1])
    · rw [← mul_div_assoc, le_div_iff₀ hg_r]; exact_mod_cast (show u * g ≤ 2 * N₀ by linarith [hm.2.1])
  have hL_N_le : (Nat.log 2 (max 1 (2 * N₀ / g)) + 1 : ℝ) ≤ (Nat.log 2 (2 * N₀) + 1 : ℝ) := by
    have h1 : max 1 (2 * N₀ / g) ≤ 2 * N₀ := max_le (by omega) (Nat.div_le_self _ _)
    exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right h1) 1
  have hL_K_le : (Nat.log 2 (max 1 K) + 1 : ℝ) ≤ (Nat.log 2 M + 1 : ℝ) := by
    have h1 : max 1 K ≤ M := max_le hM (by omega)
    exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right h1) 1
  have hL_M_ge1 : (1 : ℝ) ≤ (Nat.log 2 M + 1 : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hwSixHat_congr : ∀ u₁ ∈ S₁, ∀ u₂ ∈ S₂, ∀ y : ℝ, wSixHat_jac (u₁ * u₂) y = wSixHat_jac u_ref y := by
    intro u₁ hu1 u₂ hu2 y; unfold wSixHat_jac; rw [hmod4 u₁ hu1 u₂ hu2]
  have hwSixHatErr_congr : ∀ u₁ ∈ S₁, ∀ u₂ ∈ S₂, ∀ β : ℝ, wSixHatSqErr (u₁ * u₂) β = wSixHatSqErr u_ref β := by
    intro u₁ hu1 u₂ hu2 β; unfold wSixHatSqErr
    exact congrArg (· - _) (tsum_congr (fun s => hwSixHat_congr u₁ hu1 u₂ hu2 _))
  set a₁ : ℕ → ℂ := fun u => a (g * u)
  set a₂ : ℕ → ℂ := fun u => star (a (g * u))
  set W₁ : ℝ := Real.sqrt (∑ u₁ ∈ S₁, ‖a (g * u₁)‖ ^ 2)
  set W₂ : ℝ := Real.sqrt (∑ u₂ ∈ S₂, ‖a (g * u₂)‖ ^ 2)
  have hW2_eq : Real.sqrt (∑ u₂ ∈ S₂, ‖a₂ u₂‖ ^ 2) = W₂ := by
    dsimp only [W₂, a₂]; congr 1; apply Finset.sum_congr rfl; intro u₂ _; rw [norm_star]
  have hjac2_norm : ∀ u : ℕ, ‖(jacobiSym (2 : ℤ) u : ℂ)‖ ≤ 1 := fun u => by
    rw [Complex.norm_intCast]
    have : |jacobiSym (2 : ℤ) u| ≤ 1 := by rcases jacobiSym.trichotomy (2 : ℤ) u with h | h | h <;> simp [h]
    exact_mod_cast this
  have hmu_norm : ∀ d : ℕ, ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := fun d => by
    rw [Complex.norm_intCast]
    have : |ArithmeticFunction.moebius d| ≤ 1 := by
      by_cases hs : Squarefree d
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]; simp [abs_pow]
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
    exact_mod_cast this
  -- Split the sum into `M3Tail`, `M3Err`, and `M4Err` pieces.
  set Z_err4 : ℂ := ∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then a₁ u₁ * a₂ u₂ * M4ErrTerm g M K u₁ u₂ else 0
  change ‖Z_err4‖ ≤ (10 : ℝ) ^ 7 * C_IH * D_max ^ 3 * ((Nat.log 2 (2 * N₀) + 1 : ℝ) ^ 2) *
      (Nat.log 2 M + 1 : ℝ) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) * W₁ * W₂
  have hswap_e0 : Z_err4 = ∑ e₀ ∈ g.divisors, (ArithmeticFunction.moebius e₀ : ℂ) *
      ∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then
        a₁ u₁ * a₂ u₂ * ∑ m₀ ∈ (oddSqf K).filter (fun m₀ => Nat.Coprime m₀ g), (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
          ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
            (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
              (wSixOddSqErr (((m₀ * (e₀ * e₁ * e₂) ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ)
      else 0 := by
    dsimp only [Z_err4, M4ErrTerm]
    have hpull : ∀ u₁ u₂ : ℕ,
        (if Nat.Coprime u₁ u₂ then a₁ u₁ * a₂ u₂ * ∑ m₀ ∈ (oddSqf K).filter (fun m₀ => Nat.Coprime m₀ g),
          (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) * ∑ e₀ ∈ g.divisors, ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
            (ArithmeticFunction.moebius e₀ : ℂ) * (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
              (wSixOddSqErr (((m₀ * (e₀ * e₁ * e₂) ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ) else 0) =
        ∑ e₀ ∈ g.divisors, (ArithmeticFunction.moebius e₀ : ℂ) *
          (if Nat.Coprime u₁ u₂ then a₁ u₁ * a₂ u₂ * ∑ m₀ ∈ (oddSqf K).filter (fun m₀ => Nat.Coprime m₀ g),
            (jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) * ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors,
              (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                (wSixOddSqErr (((m₀ * (e₀ * e₁ * e₂) ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ) else 0) := fun u₁ u₂ => by
      by_cases hcop : Nat.Coprime u₁ u₂
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcop)]
        simp_rw [ite_eq_left_of_eq_true _ _ (eq_true hcop)]
        calc _ = ∑ m₀ ∈ (oddSqf K).filter (fun m₀ => Nat.Coprime m₀ g), ∑ e₀ ∈ g.divisors,
              (ArithmeticFunction.moebius e₀ : ℂ) * (a₁ u₁ * a₂ u₂ * ((jacobiSym (m₀ : ℤ) (u₁ * u₂) : ℂ) *
                ∑ e₁ ∈ u₁.divisors, ∑ e₂ ∈ u₂.divisors, (ArithmeticFunction.moebius e₁ : ℂ) * (ArithmeticFunction.moebius e₂ : ℂ) *
                  (wSixOddSqErr (((m₀ * (e₀ * e₁ * e₂) ^ 2 : ℕ) : ℝ) / (M : ℝ)) : ℂ))) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m₀ _
              rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro e₀ _
              simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e₁ _
              apply Finset.sum_congr rfl; intro e₂ _; ring
          _ = ∑ e₀ ∈ g.divisors, ∑ m₀ ∈ (oddSqf K).filter (fun m₀ => Nat.Coprime m₀ g), _ := Finset.sum_comm
          _ = _ := by
              apply Finset.sum_congr rfl; intro e₀ _
              rw [Finset.mul_sum, Finset.mul_sum]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcop)]
        simp_rw [ite_eq_right_of_eq_false _ _ (eq_false hcop), mul_zero, Finset.sum_const_zero]
    calc _ = ∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, ∑ e₀ ∈ g.divisors, _ :=
          Finset.sum_congr rfl (fun u₁ _ => Finset.sum_congr rfl (fun u₂ _ => hpull u₁ u₂))
      _ = ∑ u₁ ∈ S₁, ∑ e₀ ∈ g.divisors, ∑ u₂ ∈ S₂, _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ e₀ ∈ g.divisors, ∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, _ := Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl; intro e₀ _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u₁ _; rw [Finset.mul_sum]
  rw [hswap_e0]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun e₀ he₀ => ?_)).trans (by
    rw [Finset.sum_const, nsmul_eq_mul]
    calc (g.divisors.card : ℝ) * ((10 : ℝ) ^ 7 * C_IH * D_max ^ 2 * ((Nat.log 2 (2 * N₀) + 1 : ℝ) ^ 2) *
            (Nat.log 2 M + 1 : ℝ) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) * W₁ * W₂)
        ≤ D_max * ((10 : ℝ) ^ 7 * C_IH * D_max ^ 2 * ((Nat.log 2 (2 * N₀) + 1 : ℝ) ^ 2) *
            (Nat.log 2 M + 1 : ℝ) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) * W₁ * W₂) :=
          mul_le_mul_of_nonneg_right hD_g (by positivity)
      _ = _ := by ring)
  · have he0_pos : 1 ≤ e₀ := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors he₀) hg_pos
    have hb := M4Err_slice_bound hC hδ_pos hδ_le hξ1 hξ2 hD_nn hM hN₀ hM_ge hK_le_real (by omega)
      hg_pos he0_pos hIH S₁ S₂ hS1_sub hS2_sub hS1_rng hS2_rng hD1 hD2 a₁ a₂
    rw [hW2_eq] at hb
    have hlift : (10 : ℝ) ^ 7 * C_IH * D_max ^ 2 * ((Nat.log 2 (max 1 (2 * N₀ / g)) + 1 : ℝ) ^ 2) *
        (Nat.log 2 (max 1 K) + 1 : ℝ) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) ≤
        (10 : ℝ) ^ 7 * C_IH * D_max ^ 2 * ((Nat.log 2 (2 * N₀) + 1 : ℝ) ^ 2) *
        (Nat.log 2 M + 1 : ℝ) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) := by
      have hsq : ((Nat.log 2 (max 1 (2 * N₀ / g)) + 1 : ℝ) ^ 2) ≤ ((Nat.log 2 (2 * N₀) + 1 : ℝ) ^ 2) :=
        pow_le_pow_left₀ (by positivity) hL_N_le 2
      have hmul := mul_le_mul hsq hL_K_le (by positivity) (by positivity)
      calc _ = ((10 : ℝ) ^ 7 * C_IH * D_max ^ 2 * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ)) *
            (((Nat.log 2 (max 1 (2 * N₀ / g)) + 1 : ℝ) ^ 2) * (Nat.log 2 (max 1 K) + 1 : ℝ)) := by ring
        _ ≤ ((10 : ℝ) ^ 7 * C_IH * D_max ^ 2 * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ)) *
            (((Nat.log 2 (2 * N₀) + 1 : ℝ) ^ 2) * (Nat.log 2 M + 1 : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = _ := by ring
    rw [norm_mul]
    calc ‖(ArithmeticFunction.moebius e₀ : ℂ)‖ * ‖_‖
        ≤ 1 * ((10 : ℝ) ^ 7 * C_IH * D_max ^ 2 * ((Nat.log 2 (2 * N₀) + 1 : ℝ) ^ 2) *
            (Nat.log 2 M + 1 : ℝ) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) * W₁ * W₂) :=
          mul_le_mul (hmu_norm e₀)
            (hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlift (by positivity)) (by positivity)))
            (norm_nonneg _) zero_le_one
      _ = _ := one_mul _

private lemma fixed_g_mod4_pair_bound {C_IH δ ξ D_max : ℝ}
    {M N₀ g K u_ref : ℕ}
    (hC : 0 < C_IH) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 2)
    (hξ1 : 1 < ξ) (hξ2 : ξ ≤ 2) (hD_nn : 0 ≤ D_max)
    (hM : 1 ≤ M) (hN₀ : 1 ≤ N₀) (hM_ge : (N₀ : ℝ) ^ (2 - 1 / ξ) ≤ (M : ℝ))
    (hK_le_real : (K : ℝ) ≤ (N₀ : ℝ) ^ 2 / (M : ℝ))
    (hK_ge : (N₀ : ℝ) ^ 2 / (M : ℝ) ≤ (K + 1 : ℝ)) (hK_le_M : K + 1 ≤ M)
    (hg_mem : g ∈ oddSqf (N₀ - 1))
    (hD_g : (g.divisors.card : ℝ) ≤ D_max)
    (hIH : ∀ X Y : ℕ, 1 ≤ X → 1 ≤ Y →
      QuadSieveBound X Y (C_IH * ((X * Y : ℝ) ^ δ) * ((X : ℝ) + (Y : ℝ) ^ ξ)))
    (S₁ S₂ : Finset ℕ)
    (hS1 : S₁ ⊆ (oddSqf (2 * N₀ / g)).filter (fun u => N₀ ≤ g * u ∧ g * u ≤ 2 * N₀ ∧ Nat.Coprime g u))
    (hS2 : S₂ ⊆ (oddSqf (2 * N₀ / g)).filter (fun u => N₀ ≤ g * u ∧ g * u ≤ 2 * N₀ ∧ Nat.Coprime g u))
    (hD1 : ∀ u ∈ S₁, (u.divisors.card : ℝ) ≤ D_max)
    (hD2 : ∀ u ∈ S₂, (u.divisors.card : ℝ) ≤ D_max)
    (hmod4 : ∀ u₁ ∈ S₁, ∀ u₂ ∈ S₂, (u₁ * u₂) % 4 = u_ref % 4)
    (a : ℕ → ℂ) :
    ‖∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then
        a (g * u₁) * star (a (g * u₂)) *
          (M3TailTerm g M K u₁ u₂ + M3ErrTerm g M K u₁ u₂ - M4ErrTerm g M K u₁ u₂)
      else 0‖ ≤
      (10 : ℝ) ^ 13 * C_IH * D_max ^ 3 * ((Nat.log 2 (2 * N₀) + 1 : ℝ) ^ 2) *
        (Nat.log 2 M + 1 : ℝ) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) *
        Real.sqrt (∑ u₁ ∈ S₁, ‖a (g * u₁)‖ ^ 2) * Real.sqrt (∑ u₂ ∈ S₂, ‖a (g * u₂)‖ ^ 2) := by
  set W₁ : ℝ := Real.sqrt (∑ u₁ ∈ S₁, ‖a (g * u₁)‖ ^ 2)
  set W₂ : ℝ := Real.sqrt (∑ u₂ ∈ S₂, ‖a (g * u₂)‖ ^ 2)
  set Z_tail : ℂ := ∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then a (g * u₁) * star (a (g * u₂)) * M3TailTerm g M K u₁ u₂ else 0
  set Z_err3 : ℂ := ∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then a (g * u₁) * star (a (g * u₂)) * M3ErrTerm g M K u₁ u₂ else 0
  set Z_err4 : ℂ := ∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then a (g * u₁) * star (a (g * u₂)) * M4ErrTerm g M K u₁ u₂ else 0
  have hsplit3 : (∑ u₁ ∈ S₁, ∑ u₂ ∈ S₂, if Nat.Coprime u₁ u₂ then
        a (g * u₁) * star (a (g * u₂)) * (M3TailTerm g M K u₁ u₂ + M3ErrTerm g M K u₁ u₂ - M4ErrTerm g M K u₁ u₂) else 0) =
      Z_tail + Z_err3 - Z_err4 := by
    dsimp only [Z_tail, Z_err3, Z_err4]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro u₁ _; apply Finset.sum_congr rfl; intro u₂ _
    split_ifs <;> ring
  rw [hsplit3]
  have hZ_tail := fixed_g_mod4_tail_bound (u_ref := u_ref) hC hδ_pos hδ_le hξ1 hξ2 hD_nn hM hN₀ hM_ge hK_le_real hK_ge hK_le_M hg_mem hD_g hIH S₁ S₂ hS1 hS2 hD1 hD2 hmod4 a
  have hZ_err3 := fixed_g_mod4_err3_bound (u_ref := u_ref) hC hδ_pos hδ_le hξ1 hξ2 hD_nn hM hN₀ hM_ge hK_le_real hK_ge hK_le_M hg_mem hD_g hIH S₁ S₂ hS1 hS2 hD1 hD2 hmod4 a
  have hZ_err4 := fixed_g_mod4_err4_bound (u_ref := u_ref) hC hδ_pos hδ_le hξ1 hξ2 hD_nn hM hN₀ hM_ge hK_le_real hK_ge hK_le_M hg_mem hD_g hIH S₁ S₂ hS1 hS2 hD1 hD2 hmod4 a
  change ‖Z_tail‖ ≤ _ at hZ_tail; change ‖Z_err3‖ ≤ _ at hZ_err3; change ‖Z_err4‖ ≤ _ at hZ_err4
  have htri3 : ‖Z_tail + Z_err3 - Z_err4‖ ≤ ‖Z_tail‖ + ‖Z_err3‖ + ‖Z_err4‖ := by
    have h1 := norm_sub_le (Z_tail + Z_err3) Z_err4
    have h2 := norm_add_le Z_tail Z_err3
    linarith
  have hfac : 0 ≤ C_IH * D_max ^ 3 * ((Nat.log 2 (2 * N₀) + 1 : ℝ) ^ 2) *
      (Nat.log 2 M + 1 : ℝ) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) * W₁ * W₂ := by positivity
  linarith [htri3, hZ_tail, hZ_err3, hZ_err4, hfac]

/-- Helper: combine the 4 mod-4 residue pairs `(r₁, r₂) ∈ {1, 3}²` for a fixed `g ∈ oddSqf (N₀ - 1)`. -/
lemma fixed_g_offdiag_bound {C_IH δ ξ D_max : ℝ}
    {M N₀ g K : ℕ}
    (hC : 0 < C_IH) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 2)
    (hξ1 : 1 < ξ) (hξ2 : ξ ≤ 2) (hD_nn : 0 ≤ D_max)
    (hM : 1 ≤ M) (hN₀ : 1 ≤ N₀) (hM_ge : (N₀ : ℝ) ^ (2 - 1 / ξ) ≤ (M : ℝ))
    (hK_le_real : (K : ℝ) ≤ (N₀ : ℝ) ^ 2 / (M : ℝ))
    (hK_ge : (N₀ : ℝ) ^ 2 / (M : ℝ) ≤ (K + 1 : ℝ)) (hK_le_M : K + 1 ≤ M)
    (hg_mem : g ∈ oddSqf (N₀ - 1))
    (hD_all : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * N₀ → (k.divisors.card : ℝ) ≤ D_max)
    (hIH : ∀ X Y : ℕ, 1 ≤ X → 1 ≤ Y →
      QuadSieveBound X Y (C_IH * ((X * Y : ℝ) ^ δ) * ((X : ℝ) + (Y : ℝ) ^ ξ)))
    (a : ℕ → ℂ) :
    let S_g := (oddSqf (2 * N₀ / g)).filter (fun u => N₀ ≤ g * u ∧ g * u ≤ 2 * N₀ ∧ Nat.Coprime g u)
    ‖∑ u₁ ∈ S_g, ∑ u₂ ∈ S_g, if Nat.Coprime u₁ u₂ then
        a (g * u₁) * star (a (g * u₂)) *
          (M3TailTerm g M K u₁ u₂ + M3ErrTerm g M K u₁ u₂ - M4ErrTerm g M K u₁ u₂)
      else 0‖ ≤
      (4 * (10 : ℝ) ^ 13) * C_IH * D_max ^ 3 * ((Nat.log 2 (2 * N₀) + 1 : ℝ) ^ 2) *
        (Nat.log 2 M + 1 : ℝ) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) *
        ∑ u ∈ S_g, ‖a (g * u)‖ ^ 2 := by
  intro S_g
  have hg_info : (1 ≤ g ∧ g ≤ N₀ - 1) ∧ Odd g ∧ Squarefree g := by
    simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hg_mem; exact hg_mem
  have hD_g : (g.divisors.card : ℝ) ≤ D_max := hD_all g hg_info.1.1 (by omega)
  have hD_Sg : ∀ u ∈ S_g, (u.divisors.card : ℝ) ≤ D_max := fun u hu => by
    have hm := (Finset.mem_filter.mp hu).1
    simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hm
    exact hD_all u hm.1.1 (hm.1.2.trans (Nat.div_le_self _ _))
  let S1 := S_g.filter (fun u => u % 4 = 1)
  let S3 := S_g.filter (fun u => u % 4 = 3)
  have hpart : ∀ (F : ℕ → ℂ), (∑ u ∈ S_g, F u) = (∑ u ∈ S1, F u) + (∑ u ∈ S3, F u) := fun F => by
    have hdisj : Disjoint S1 S3 := Finset.disjoint_filter.mpr (fun _ _ h1 h3 => by omega)
    have hunion : S1 ∪ S3 = S_g := by
      ext u; simp only [S1, S3, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hu
        have hodd : Odd u := by
          have := (Finset.mem_filter.mp hu).1; simp only [oddSqf, Finset.mem_filter] at this; exact this.2.1
        have hmod : u % 4 = 1 ∨ u % 4 = 3 := by have := Nat.odd_iff.mp hodd; omega
        rcases hmod with h1 | h3
        · exact Or.inl ⟨hu, h1⟩
        · exact Or.inr ⟨hu, h3⟩
    rw [← hunion, Finset.sum_union hdisj]
  let G (u₁ u₂ : ℕ) : ℂ := if Nat.Coprime u₁ u₂ then
    a (g * u₁) * star (a (g * u₂)) * (M3TailTerm g M K u₁ u₂ + M3ErrTerm g M K u₁ u₂ - M4ErrTerm g M K u₁ u₂) else 0
  have h4split : (∑ u₁ ∈ S_g, ∑ u₂ ∈ S_g, G u₁ u₂) =
      (∑ u₁ ∈ S1, ∑ u₂ ∈ S1, G u₁ u₂) + (∑ u₁ ∈ S1, ∑ u₂ ∈ S3, G u₁ u₂) +
      (∑ u₁ ∈ S3, ∑ u₂ ∈ S1, G u₁ u₂) + (∑ u₁ ∈ S3, ∑ u₂ ∈ S3, G u₁ u₂) := by
    rw [hpart (fun u₁ => ∑ u₂ ∈ S_g, G u₁ u₂)]
    simp_rw [hpart (fun u₂ => G _ u₂), Finset.sum_add_distrib]; ring
  have hpair : ∀ (A B : Finset ℕ) (rA rB u_ref : ℕ),
      A ⊆ S_g → B ⊆ S_g → (∀ u ∈ A, u % 4 = rA) → (∀ u ∈ B, u % 4 = rB) →
      (rA * rB) % 4 = u_ref % 4 →
      ‖∑ u₁ ∈ A, ∑ u₂ ∈ B, G u₁ u₂‖ ≤
        (10 : ℝ) ^ 13 * C_IH * D_max ^ 3 * ((Nat.log 2 (2 * N₀) + 1 : ℝ) ^ 2) *
          (Nat.log 2 M + 1 : ℝ) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ) *
          ∑ u ∈ S_g, ‖a (g * u)‖ ^ 2 := by
    intro A B rA rB u_ref hA hB hrA hrB hmul4
    have hb := fixed_g_mod4_pair_bound (u_ref := u_ref) hC hδ_pos hδ_le hξ1 hξ2 hD_nn hM hN₀ hM_ge
      hK_le_real hK_ge hK_le_M hg_mem hD_g hIH A B hA hB (fun u hu => hD_Sg u (hA hu)) (fun u hu => hD_Sg u (hB hu))
      (fun u₁ hu1 u₂ hu2 => by rw [Nat.mul_mod, hrA u₁ hu1, hrB u₂ hu2, hmul4]) a
    refine hb.trans ?_
    have hWA : Real.sqrt (∑ u₁ ∈ A, ‖a (g * u₁)‖ ^ 2) ≤ Real.sqrt (∑ u ∈ S_g, ‖a (g * u)‖ ^ 2) :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => sq_nonneg _))
    have hWB : Real.sqrt (∑ u₂ ∈ B, ‖a (g * u₂)‖ ^ 2) ≤ Real.sqrt (∑ u ∈ S_g, ‖a (g * u)‖ ^ 2) :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg hB (fun _ _ _ => sq_nonneg _))
    set Pref := (10 : ℝ) ^ 13 * C_IH * D_max ^ 3 * ((Nat.log 2 (2 * N₀) + 1 : ℝ) ^ 2) *
      (Nat.log 2 M + 1 : ℝ) * (((M * N₀ : ℕ) : ℝ) ^ δ) * (M : ℝ)
    calc Pref * Real.sqrt (∑ u₁ ∈ A, ‖a (g * u₁)‖ ^ 2) * Real.sqrt (∑ u₂ ∈ B, ‖a (g * u₂)‖ ^ 2)
        ≤ Pref * Real.sqrt (∑ u ∈ S_g, ‖a (g * u)‖ ^ 2) * Real.sqrt (∑ u ∈ S_g, ‖a (g * u)‖ ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hWA (by positivity)) hWB (Real.sqrt_nonneg _) (by positivity)
      _ = Pref * (Real.sqrt (∑ u ∈ S_g, ‖a (g * u)‖ ^ 2) * Real.sqrt (∑ u ∈ S_g, ‖a (g * u)‖ ^ 2)) := by ring
      _ = Pref * ∑ u ∈ S_g, ‖a (g * u)‖ ^ 2 := by rw [Real.mul_self_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  have h11 := hpair S1 S1 1 1 1 (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (fun _ h => (Finset.mem_filter.mp h).2) (fun _ h => (Finset.mem_filter.mp h).2) (by norm_num)
  have h13 := hpair S1 S3 1 3 3 (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (fun _ h => (Finset.mem_filter.mp h).2) (fun _ h => (Finset.mem_filter.mp h).2) (by norm_num)
  have h31 := hpair S3 S1 3 1 3 (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (fun _ h => (Finset.mem_filter.mp h).2) (fun _ h => (Finset.mem_filter.mp h).2) (by norm_num)
  have h33 := hpair S3 S3 3 3 1 (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (fun _ h => (Finset.mem_filter.mp h).2) (fun _ h => (Finset.mem_filter.mp h).2) (by norm_num)
  have htri4 : ∀ z₁ z₂ z₃ z₄ : ℂ, ‖z₁ + z₂ + z₃ + z₄‖ ≤ ‖z₁‖ + ‖z₂‖ + ‖z₃‖ + ‖z₄‖ := fun z₁ z₂ z₃ z₄ => by
    linarith [norm_add_le (z₁ + z₂ + z₃) z₄, norm_add_le (z₁ + z₂) z₃, norm_add_le z₁ z₂]
  change ‖∑ u₁ ∈ S_g, ∑ u₂ ∈ S_g, G u₁ u₂‖ ≤ _
  rw [h4split]
  refine (htri4 _ _ _ _).trans ?_
  linarith [h11, h13, h31, h33]


end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
