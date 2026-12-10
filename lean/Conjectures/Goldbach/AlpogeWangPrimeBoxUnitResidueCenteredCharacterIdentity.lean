import Mathlib

/-- Centered character identity on a single unit residue class: subtracting the mean over `S` from
the `r`-class sum leaves exactly the sum over the nontrivial characters of the conjugate character
value at `r` against the character transform of `a`. -/
theorem Conjectures.Goldbach.AlpogeWangPrimeBoxUnitResidueCenteredCharacterIdentity : (by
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
