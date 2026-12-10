import Mathlib

-- Adapted under Apache-2.0 from meishijin10086, lean/Conjectures/Goldbach/AlpogeWangPrimeBoxPrefixSquareRootBudget.lean
-- at a684fe578bc62881dd9dcb042b34a30d4b790e57 in CGandGameEngineLearner/goldbach-proofs.
-- Scoped to this argument with local dependencies and declaration names.
namespace BoxClassInputs

namespace inputPrefixSquareRootBudgetProof

private lemma harmonic_le_one_add_log :
    ∀ X : ℕ, 1 ≤ X →
      (∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ)) ≤ 1 + Real.log (X : ℝ) := by
  intro X hX
  induction X, hX using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
    rw [Real.log_div (ne_of_gt hm_pos) (ne_of_gt hm1_pos)] at hlog
    have hstep : (1 : ℝ) / ((m : ℝ) + 1) ≤ Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) := by
      have hdiv : (m : ℝ) / ((m : ℝ) + 1) - 1 = -((1 : ℝ) / ((m : ℝ) + 1)) := by
        field_simp
        ring
      linarith
    push_cast
    linarith

private lemma sqrt_div_le_div_sqrt_mul_inv (X Z v : ℕ) (hX : 0 < X) (hZ : 0 < Z) (hv : 0 < v)
    (hZv : Z * v ≤ X) :
    Real.sqrt ((X : ℝ) / (v : ℝ)) ≤ (X : ℝ) / Real.sqrt (Z : ℝ) * (1 / (v : ℝ)) := by
  have hXr : (0 : ℝ) < (X : ℝ) := by positivity
  have hZr : (0 : ℝ) < (Z : ℝ) := by positivity
  have hvr : (0 : ℝ) < (v : ℝ) := by positivity
  have hZv_r : (Z : ℝ) * (v : ℝ) ≤ (X : ℝ) := by exact_mod_cast hZv
  rw [Real.sqrt_le_left (by positivity)]
  rw [mul_pow, div_pow, div_pow, one_pow, Real.sq_sqrt (le_of_lt hZr)]
  have hrhs : (X : ℝ) ^ 2 / (Z : ℝ) * (1 / (v : ℝ) ^ 2) = (X : ℝ) ^ 2 / ((Z : ℝ) * (v : ℝ) ^ 2) := by
    ring
  rw [hrhs, div_le_div_iff₀ hvr (by positivity)]
  nlinarith [mul_pos hXr hvr]

end inputPrefixSquareRootBudgetProof

theorem inputPrefixSquareRootBudget : (by
  classical
  exact
    ∀ (k X Z : ℕ) (T : Finset (Fin k → ℕ)), 0 < X → 0 < Z →
      (∀ p ∈ T, (∀ j, 1 ≤ p j ∧ p j ≤ X) ∧ Z*(∏ j, p j) ≤ X) →
      (∑ p ∈ T, Real.sqrt ((X : ℝ)/((∏ j, p j : ℕ) : ℝ))) ≤
        (X : ℝ)/Real.sqrt (Z : ℝ) * (1+Real.log (X : ℝ))^k) := by
  classical
  intro k X Z T hX hZ hT
  have hpoint :
      (∑ p ∈ T, Real.sqrt ((X : ℝ) / ((∏ j, p j : ℕ) : ℝ))) ≤
        ∑ p ∈ T, (X : ℝ) / Real.sqrt (Z : ℝ) * (1 / ((∏ j, p j : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum ?_
    intro p hp
    have hp_info := hT p hp
    have hv_pos : 0 < ∏ j : Fin k, p j := by
      refine Finset.prod_pos ?_
      intro j _
      exact Nat.pos_of_ne_zero (by have := (hp_info.1 j).1; omega)
    exact inputPrefixSquareRootBudgetProof.sqrt_div_le_div_sqrt_mul_inv
      X Z (∏ j, p j) hX hZ hv_pos hp_info.2
  have hsub : T ⊆ Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 X) := by
    intro p hp
    rw [Fintype.mem_piFinset]
    intro j
    exact Finset.mem_Icc.mpr ((hT p hp).1 j)
  have hsum_inv :
      (∑ p ∈ T, (1 : ℝ) / ((∏ j, p j : ℕ) : ℝ)) ≤
        (∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ)) ^ k := by
    calc
      (∑ p ∈ T, (1 : ℝ) / ((∏ j, p j : ℕ) : ℝ))
          = ∑ p ∈ T, ∏ j : Fin k, (1 : ℝ) / (p j : ℝ) := by
            refine Finset.sum_congr rfl ?_
            intro p _
            rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
            simp only [one_div]
      _ ≤ ∑ p ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 X),
            ∏ j : Fin k, (1 : ℝ) / (p j : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
            intro p _ _
            refine Finset.prod_nonneg ?_
            intro j _
            positivity
      _ = (∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ)) ^ k := by
            rw [Finset.sum_pow']
  have hharm :
      (∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ)) ≤ 1 + Real.log (X : ℝ) :=
    inputPrefixSquareRootBudgetProof.harmonic_le_one_add_log X hX
  have hharm_nonneg : 0 ≤ ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) := by
    refine Finset.sum_nonneg ?_
    intro n _
    positivity
  have hpow :
      (∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ)) ^ k ≤ (1 + Real.log (X : ℝ)) ^ k :=
    pow_le_pow_left₀ hharm_nonneg hharm k
  calc
    (∑ p ∈ T, Real.sqrt ((X : ℝ) / ((∏ j, p j : ℕ) : ℝ)))
        ≤ ∑ p ∈ T, (X : ℝ) / Real.sqrt (Z : ℝ) * (1 / ((∏ j, p j : ℕ) : ℝ)) := hpoint
    _ = (X : ℝ) / Real.sqrt (Z : ℝ) * ∑ p ∈ T, (1 : ℝ) / ((∏ j, p j : ℕ) : ℝ) := by
          rw [← Finset.mul_sum]
    _ ≤ (X : ℝ) / Real.sqrt (Z : ℝ) * (∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ)) ^ k := by
          exact mul_le_mul_of_nonneg_left hsum_inv (by positivity)
    _ ≤ (X : ℝ) / Real.sqrt (Z : ℝ) * (1 + Real.log (X : ℝ)) ^ k := by
          exact mul_le_mul_of_nonneg_left hpow (by positivity)

end BoxClassInputs

-- Adapted under Apache-2.0 from chenran818, lean/Conjectures/Goldbach/AlpogeWangPrimeBoxUnitResidueCenteredCharacterIdentity.lean
-- at 78d9ac6836565ce28d89bd54e3492fbf54ad8f75 in CGandGameEngineLearner/goldbach-proofs.
-- Scoped to this argument with local dependencies and declaration names.
namespace BoxClassInputs

/-- Centered character identity on a single unit residue class: subtracting the mean over `S` from
the `r`-class sum leaves exactly the sum over the nontrivial characters of the conjugate character
value at `r` against the character transform of `a`. -/
theorem inputUnitResidueCenteredCharacterIdentity : (by
  classical
  exact
    ∀ (d : ℕ) [NeZero d] (r : (ZMod d)ˣ) (S : Finset ℕ) (a : ℕ → ℂ),
      (∀ n ∈ S, n.Coprime d) →
      (∑ n ∈ S.filter (fun (n : ℕ) => (n : ZMod d) = (r : ZMod d)), a n) -
        (∑ n ∈ S, a n)/(d.totient : ℂ) =
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
        star (χ (r : ZMod d)) * (∑ n ∈ S, χ (n : ZMod d)*a n))/(d.totient : ℂ)) := by
  classical
  intro d _ r S a hS
  -- conjugate of a character value
  have hconj : ∀ (χ : DirichletCharacter ℂ d) (s : (ZMod d)ˣ),
      star (χ (s : ZMod d)) = χ (((s⁻¹ : (ZMod d)ˣ) : ZMod d)) := by
    intro χ s
    rw [← starRingEnd_apply]
    have h1 : (χ (s : ZMod d)) ^ (Fintype.card (ZMod d)ˣ) = 1 := by
      rw [← map_pow]
      have h2 : ((s : ZMod d)) ^ Fintype.card (ZMod d)ˣ = 1 := by
        rw [← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
      rw [h2, map_one]
    have hnorm : ‖χ (s : ZMod d)‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one h1 (Fintype.card_pos_iff.mpr ⟨1⟩).ne'
    have hmul : χ (s : ZMod d) * χ (((s⁻¹ : (ZMod d)ˣ) : ZMod d)) = 1 := by
      rw [← map_mul]
      have h2 : (s : ZMod d) * ((s⁻¹ : (ZMod d)ˣ) : ZMod d) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [h2, map_one]
    rw [← Complex.inv_eq_conj hnorm]
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  -- orthogonality of characters on the unit group
  have horth : ∀ r s : (ZMod d)ˣ,
      (∑ χ : DirichletCharacter ℂ d, χ (r : ZMod d) * star (χ (s : ZMod d)))
        = if r = s then (d.totient : ℂ) else 0 := by
    intro r s
    have hterm : ∀ χ : DirichletCharacter ℂ d,
        χ (r : ZMod d) * star (χ (s : ZMod d))
          = χ (((r * s⁻¹ : (ZMod d)ˣ) : ZMod d)) := by
      intro χ
      rw [hconj χ s, ← map_mul, Units.val_mul]
    calc (∑ χ : DirichletCharacter ℂ d, χ (r : ZMod d) * star (χ (s : ZMod d)))
        = ∑ χ : DirichletCharacter ℂ d, χ (((r * s⁻¹ : (ZMod d)ˣ) : ZMod d)) :=
          Finset.sum_congr rfl (fun χ _ => hterm χ)
      _ = if (((r * s⁻¹ : (ZMod d)ˣ) : ZMod d)) = 1 then (d.totient : ℂ) else 0 :=
          DirichletCharacter.sum_characters_eq ℂ (((r * s⁻¹ : (ZMod d)ˣ) : ZMod d))
      _ = if r = s then (d.totient : ℂ) else 0 := by
          have hiff : (((r * s⁻¹ : (ZMod d)ˣ) : ZMod d)) = 1 ↔ r = s := by
            constructor
            · intro h
              have h' : (r * s⁻¹ : (ZMod d)ˣ) = 1 := Units.ext (by simpa using h)
              exact mul_inv_eq_one.mp h'
            · intro h
              rw [h]
              simp
          by_cases h : r = s
          · rw [if_pos h, if_pos (hiff.mpr h)]
          · rw [if_neg h, if_neg (fun hc => h (hiff.mp hc))]
  have hφne : (d.totient : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < (d.totient : ℝ) := by
      exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos d))
    have h1 : ((d.totient : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hpos)
    simpa using h1
  -- the class indicator via orthogonality
  have hpoint : ∀ n ∈ S,
      (if (n : ZMod d) = (r : ZMod d) then a n else 0)
        = (∑ χ : DirichletCharacter ℂ d, star (χ (r : ZMod d)) * χ (n : ZMod d)) *
            a n / (d.totient : ℂ) := by
    intro n hn
    have hun : IsUnit (n : ZMod d) := (ZMod.isUnit_iff_coprime n d).mpr (hS n hn)
    obtain ⟨u, hu⟩ := hun
    have hsum : (∑ χ : DirichletCharacter ℂ d, star (χ (r : ZMod d)) * χ (n : ZMod d))
        = if (n : ZMod d) = (r : ZMod d) then (d.totient : ℂ) else 0 := by
      have hsum' : (∑ χ : DirichletCharacter ℂ d, star (χ (r : ZMod d)) * χ (n : ZMod d))
          = ∑ χ : DirichletCharacter ℂ d, χ (n : ZMod d) * star (χ (r : ZMod d)) :=
        Finset.sum_congr rfl (fun χ _ => mul_comm _ _)
      rw [hsum']
      have hsumu : (∑ χ : DirichletCharacter ℂ d, χ (n : ZMod d) * star (χ (r : ZMod d)))
          = ∑ χ : DirichletCharacter ℂ d,
              χ ((u : (ZMod d)ˣ) : ZMod d) * star (χ (r : ZMod d)) := by
        rw [← hu]
      rw [hsumu, horth u r]
      by_cases h : u = r
      · rw [if_pos h, if_pos (hu.symm.trans (congrArg (fun v : (ZMod d)ˣ => (v : ZMod d)) h))]
      · rw [if_neg h, if_neg (fun hc => h (Units.ext (hu.trans hc)))]
    rw [hsum]
    by_cases hnr : (n : ZMod d) = (r : ZMod d)
    · rw [if_pos hnr, if_pos hnr]
      field_simp
    · rw [if_neg hnr, if_neg hnr]
      simp
  -- the trivial character transform is the unweighted total
  have hT1 : (∑ n ∈ S, (1 : DirichletCharacter ℂ d) (n : ZMod d) * a n) = ∑ n ∈ S, a n := by
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hun : IsUnit (n : ZMod d) := (ZMod.isUnit_iff_coprime n d).mpr (hS n hn)
    rw [MulChar.one_apply hun, one_mul]
  have hone : star ((1 : DirichletCharacter ℂ d) (r : ZMod d)) = 1 := by
    rw [MulChar.one_apply (Units.isUnit r)]
    simp
  -- reorder and factor the double sum
  have hbig : (∑ n ∈ S,
        (∑ χ : DirichletCharacter ℂ d, star (χ (r : ZMod d)) * χ (n : ZMod d)) * a n)
      = ∑ χ : DirichletCharacter ℂ d,
          star (χ (r : ZMod d)) * (∑ n ∈ S, χ (n : ZMod d) * a n) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    ring
  rw [Finset.sum_filter, Finset.sum_congr rfl (fun n hn => hpoint n hn), ← Finset.sum_div, hbig]
  -- drop the principal character
  have herase : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
        star (χ (r : ZMod d)) * (∑ n ∈ S, χ (n : ZMod d) * a n))
      = (∑ χ : DirichletCharacter ℂ d,
            star (χ (r : ZMod d)) * (∑ n ∈ S, χ (n : ZMod d) * a n)) - ∑ n ∈ S, a n := by
    rw [Finset.sum_erase_eq_sub (a := 1) (by simp)]
    have hf1 : star ((1 : DirichletCharacter ℂ d) (r : ZMod d)) *
        (∑ n ∈ S, (1 : DirichletCharacter ℂ d) (n : ZMod d) * a n) = ∑ n ∈ S, a n := by
      rw [hone, hT1, one_mul]
    rw [hf1]
  rw [herase, div_sub_div_same]

end BoxClassInputs
