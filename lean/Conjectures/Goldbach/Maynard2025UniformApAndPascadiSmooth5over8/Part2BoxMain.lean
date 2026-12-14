import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part2Stage2Assemble

/-!
`Part2BoxMain`: Bridges Stage 1 (`Part2DispStage1B` + `Part2DispStage1C`) and Stage 2
(`Part2Stage2Assemble`) into a single power-saving bilinear AP discrepancy theorem
`bilApDisc_box_power_bound` for every `(u, v, m)` smooth factorization box.
-/

noncomputable section

namespace MaynardPascadi.Part2BoxMain

open Finset Filter MeasureTheory Set Real
open scoped BigOperators ComplexConjugate Classical
open MaynardPascadi.Smooth
open MaynardPascadi.Part2Factor
open MaynardPascadi.Part2Stage1A
open MaynardPascadi.Part2Stage1B
open MaynardPascadi.Part2Stage1C
open MaynardPascadi.Part2DispStage2A
open MaynardPascadi.Part2Stage2Assemble

/-! ### 1. Coprime-filtered `u`-box character sum bound via Möbius + `Part2Factor.uBox_char_sum_bound` -/

private theorem dirichletChar_ne_one_of_isPrimitive {r : ℕ} [NeZero r] (hr : 2 ≤ r)
    {ψ : DirichletCharacter ℂ r} (hprim : ψ.IsPrimitive) : ψ ≠ 1 := by
  intro h1
  subst h1
  have hcl : (1 : DirichletCharacter ℂ r) =
      DirichletCharacter.changeLevel (one_dvd r) (1 : DirichletCharacter ℂ 1) := by
    rw [map_one]
  have hcond : (1 : DirichletCharacter ℂ r).conductor = (1 : DirichletCharacter ℂ 1).conductor := by
    rw [hcl, DirichletCharacter.conductor_changeLevel]
  have hdiv : (1 : DirichletCharacter ℂ 1).conductor ∣ 1 :=
    (1 : DirichletCharacter ℂ 1).conductor_dvd_level
  have h1c : (1 : DirichletCharacter ℂ r).conductor = 1 :=
    hcond.trans (Nat.eq_one_of_dvd_one hdiv)
  have hr1 : r = 1 := by
    rw [DirichletCharacter.IsPrimitive] at hprim
    omega
  omega

/-- For an odd prime `p₁` and a `u`-box `Ubox = {p₁ * u₀ : u₀ ∈ [L, R], P⁺(u₀) ≤ p₁, Odd u₀}`,
every primitive Dirichlet character `ψ (mod r)` (`r ≥ 2`) restricted to `u.Coprime q_cof`
satisfies `‖∑_{u ∈ Ubox, (u, q_cof)=1} ψ(u)‖ ≤ C * R^(7/8)`. -/
theorem uBox_coprime_char_sum_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 16 ≤ X₀ ∧
      ∀ (p₁ L R r q_cof : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r),
        p₁.Prime → 3 ≤ p₁ → 1 ≤ L → L ≤ R → 2 ≤ r → 1 ≤ q_cof →
        X₀ ≤ R → (Real.log (R : ℝ)) ^ (250 : ℝ) ≤ (p₁ : ℝ) →
        (p₁ : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 8) →
        (r : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 8) →
        (q_cof : ℝ) ≤ (R : ℝ) ^ (2 : ℝ) →
        ψ.IsPrimitive →
        let Ubox : Finset ℕ :=
          ((Finset.Icc L R).filter (fun u₀ => (∀ q ∈ u₀.primeFactors, q ≤ p₁) ∧ Odd u₀)).image (fun u₀ => p₁ * u₀)
        ‖∑ u ∈ Ubox.filter (fun u => u.Coprime q_cof), ψ (u : ZMod r)‖ ≤
          C * (R : ℝ) ^ ((7 : ℝ) / 8) := by
  obtain ⟨Cu, hCu, X₀_u, hX0u, huBox⟩ := uBox_char_sum_bound
  obtain ⟨Cτ, hCτ, hτ⟩ := divisor_card_le_rpow (δ := (1 : ℝ) / 32) (by norm_num)
  set X₀ : ℕ := max 64 ((2 * X₀_u) ^ 2)
  refine ⟨Cτ * (Cu + 3), by positivity, X₀, le_trans (by decide : 16 ≤ 64) (le_max_left _ _), ?_⟩
  intro p₁ L R r q_cof _ ψ hp1 hp1_ge3 hL1 hLR hr2 hqcof hRX0 hp1_lo hp1_hi hr_hi hqcof_hi hprim Ubox
  have hp1_pos : 0 < p₁ := hp1.pos
  have hp1_odd : Odd p₁ := hp1.odd_of_ne_two (by omega)
  have hR64 : 64 ≤ R := (le_max_left 64 _).trans hRX0
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
  have hψ_ne : ψ ≠ 1 := dirichletChar_ne_one_of_isPrimitive hr2 hprim
  have hψ_bd : ∀ n : ℕ, ‖ψ (n : ZMod r)‖ ≤ 1 := fun n => by
    by_cases h0 : ψ (n : ZMod r) = 0
    · rw [h0, norm_zero]; exact zero_le_one
    · have hu : IsUnit (n : ZMod r) := by
        by_contra hnu; exact h0 (MulChar.map_nonunit ψ hnu)
      refine le_of_eq (Complex.norm_eq_one_of_pow_eq_one (n := Fintype.card (ZMod r)ˣ) ?_ Fintype.card_ne_zero)
      rw [← map_pow, ← hu.unit_spec, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
  -- Reindex `Ubox` back to `S₀ := (Icc L R).filter (fun u₀ => Psm u₀ ∧ Odd u₀)`:
  set S₀ : Finset ℕ := (Finset.Icc L R).filter (fun u₀ => (∀ q ∈ u₀.primeFactors, q ≤ p₁) ∧ Odd u₀)
  have hsum_img :
      (∑ u ∈ Ubox.filter (fun u => u.Coprime q_cof), ψ (u : ZMod r)) =
      ∑ u₀ ∈ S₀, if (p₁ * u₀).Coprime q_cof then ψ ((p₁ * u₀ : ℕ) : ZMod r) else 0 := by
    rw [Finset.sum_filter]
    dsimp only [Ubox]
    rw [Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp1_pos h)]
  rw [hsum_img]
  by_cases hp1_cop : p₁.Coprime q_cof
  · -- When `p₁.Coprime q_cof`, `(p₁ * u₀).Coprime q_cof ↔ u₀.Coprime q_cof`; expand via Möbius!
    have hcop_iff : ∀ u₀ : ℕ, (p₁ * u₀).Coprime q_cof ↔ u₀.Coprime q_cof := fun u₀ => by
      rw [Nat.coprime_mul_iff_left]; exact and_iff_right hp1_cop
    have hmob_eq :
        (∑ u₀ ∈ S₀, if (p₁ * u₀).Coprime q_cof then ψ ((p₁ * u₀ : ℕ) : ZMod r) else 0) =
        ∑ d ∈ q_cof.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          ∑ u₀ ∈ S₀.filter (fun u₀ => d ∣ u₀), ψ ((p₁ * u₀ : ℕ) : ZMod r) := by
      have h1 : ∀ u₀ ∈ S₀,
          (if (p₁ * u₀).Coprime q_cof then ψ ((p₁ * u₀ : ℕ) : ZMod r) else 0) =
          ∑ d ∈ q_cof.divisors, if d ∣ u₀ then
            ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ψ ((p₁ * u₀ : ℕ) : ZMod r) else 0 := fun u₀ hu₀ => by
        have hu₀_pos : 1 ≤ u₀ := le_trans hL1 (Finset.mem_Icc.mp (Finset.mem_filter.mp hu₀).1).1
        simp only [hcop_iff u₀]
        have hm := sum_moebius_coprime_indicator (q := u₀) (n := q_cof) hu₀_pos hqcof
        have hmC : (if u₀.Coprime q_cof then (1 : ℂ) else 0) =
            ∑ d ∈ q_cof.divisors, if d ∣ u₀ then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0 := by
          have hmC' : ((if u₀.Coprime q_cof then (1 : ℤ) else 0 : ℤ) : ℂ) =
              ((∑ d ∈ q_cof.divisors, if d ∣ u₀ then ArithmeticFunction.moebius d else 0 : ℤ) : ℂ) := by
            exact_mod_cast hm
          rw [show (if u₀.Coprime q_cof then (1 : ℂ) else 0) = ((if u₀.Coprime q_cof then (1 : ℤ) else 0 : ℤ) : ℂ) by
            split_ifs <;> simp, hmC', Int.cast_sum]
          exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
        calc (if u₀.Coprime q_cof then ψ ((p₁ * u₀ : ℕ) : ZMod r) else 0)
            = (if u₀.Coprime q_cof then (1 : ℂ) else 0) * ψ ((p₁ * u₀ : ℕ) : ZMod r) := by split_ifs <;> simp
          _ = (∑ d ∈ q_cof.divisors, if d ∣ u₀ then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
                ψ ((p₁ * u₀ : ℕ) : ZMod r) := by rw [hmC]
          _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      conv_rhs => rw [Finset.mul_sum, Finset.sum_filter]
    rw [hmob_eq]
    refine (norm_sum_le _ _).trans ?_
    have hper_d : ∀ d ∈ q_cof.divisors,
        ‖((ArithmeticFunction.moebius d : ℤ) : ℂ) *
            ∑ u₀ ∈ S₀.filter (fun u₀ => d ∣ u₀), ψ ((p₁ * u₀ : ℕ) : ZMod r)‖ ≤
          (Cu + 3) * (R : ℝ) ^ ((3 : ℝ) / 4) := by
      intro d hd
      have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
      have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      rw [norm_mul]
      have hμ1 : ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ ≤ 1 := by
        simpa using norm_moebius_le_one d
      refine (mul_le_mul_of_nonneg_right hμ1 (norm_nonneg _)).trans ?_
      rw [one_mul]
      by_cases hbig : (R : ℝ) ^ ((1 : ℝ) / 4) < (d : ℝ)
      · -- Large `d > R^(1/4)`: trivial count of multiples `d * t ∈ [L, R]` is `≤ R / d + 1 ≤ 2 * R^(3/4)`!
        refine (norm_sum_le _ _).trans ?_
        have htriv : (∑ u₀ ∈ S₀.filter (fun u₀ => d ∣ u₀), ‖ψ ((p₁ * u₀ : ℕ) : ZMod r)‖) ≤
            ((S₀.filter (fun u₀ => d ∣ u₀)).card : ℝ) := by
          calc _ ≤ ∑ _u₀ ∈ S₀.filter (fun u₀ => d ∣ u₀), (1 : ℝ) := Finset.sum_le_sum fun u₀ _ => hψ_bd _
            _ = _ := by simp
        refine htriv.trans ?_
        have hcard : ((S₀.filter (fun u₀ => d ∣ u₀)).card : ℝ) ≤ (R : ℝ) / (d : ℝ) + 1 := by
          have hsub : S₀.filter (fun u₀ => d ∣ u₀) ⊆ (Finset.Icc 1 (R / d)).image (fun t => d * t) := by
            intro u₀ hu₀
            have h1 := Finset.mem_filter.mp hu₀
            have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp h1.1).1
            obtain ⟨t, ht⟩ := h1.2
            refine Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ht.symm⟩
            · by_contra ht0; push Not at ht0
              have : t = 0 := by omega
              rw [this, mul_zero] at ht; omega
            · exact (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; omega)
          have hc1 : (S₀.filter (fun u₀ => d ∣ u₀)).card ≤ R / d := by
            calc (S₀.filter (fun u₀ => d ∣ u₀)).card
                ≤ ((Finset.Icc 1 (R / d)).image (fun t => d * t)).card := Finset.card_le_card hsub
              _ ≤ (Finset.Icc 1 (R / d)).card := Finset.card_image_le
              _ = R / d := by simp
          have hdiv : ((R / d : ℕ) : ℝ) ≤ (R : ℝ) / (d : ℝ) := Nat.cast_div_le
          linarith [show ((S₀.filter (fun u₀ => d ∣ u₀)).card : ℝ) ≤ ((R / d : ℕ) : ℝ) by exact_mod_cast hc1]
        refine hcard.trans ?_
        have hRd : (R : ℝ) / (d : ℝ) ≤ (R : ℝ) ^ ((3 : ℝ) / 4) := by
          calc (R : ℝ) / (d : ℝ) ≤ (R : ℝ) / (R : ℝ) ^ ((1 : ℝ) / 4) :=
                div_le_div_of_nonneg_left hRpos.le (by positivity) hbig.le
            _ = (R : ℝ) ^ ((3 : ℝ) / 4) := by
                symm
                rw [show (3 : ℝ) / 4 = 1 - 1 / 4 by norm_num, Real.rpow_sub hRpos, Real.rpow_one]
        have h1R : (1 : ℝ) ≤ (R : ℝ) ^ ((3 : ℝ) / 4) := Real.one_le_rpow hR1 (by norm_num)
        nlinarith [hCu]
      · push Not at hbig
        by_cases hbad : ¬ (Odd d ∧ ∀ q ∈ d.primeFactors, q ≤ p₁)
        · -- If `d` is even or has a prime factor `> p₁`, the filtered sum is empty!
          have hempty : S₀.filter (fun u₀ => d ∣ u₀) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro u₀ hu₀
            have h1 := Finset.mem_filter.mp hu₀
            have h2 := (Finset.mem_filter.mp h1.1).2
            have hu₀_ne : u₀ ≠ 0 := by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1.1).1).1; omega
            apply hbad
            refine ⟨?_, ?_⟩
            · obtain ⟨t, rfl⟩ := h1.2; exact (Nat.odd_mul.mp h2.2).1
            · intro q hq
              exact h2.1 q (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hq).1,
                (Nat.mem_primeFactors.mp hq).2.1.trans h1.2, hu₀_ne⟩)
          rw [hempty, Finset.sum_empty, norm_zero]; positivity
        · push Not at hbad
          rcases hbad with ⟨hd_odd, hd_sm⟩
          -- Change variables `u₀ = d * t` with `t ∈ [L', R']` where `L' = (L + d - 1) / d`, `R' = R / d`!
          set L' : ℕ := (L + d - 1) / d
          set R' : ℕ := R / d
          have hL'_pos : 1 ≤ L' := by
            dsimp only [L']; rw [Nat.le_div_iff_mul_le hd_pos]; omega
          have hreidx :
              S₀.filter (fun u₀ => d ∣ u₀) =
              ((Finset.Icc L' R').filter (fun t => (∀ q ∈ t.primeFactors, q ≤ p₁) ∧ ¬ 2 ^ 1 ∣ p₁ * t)).image
                (fun t => d * t) := by
            ext u₀
            simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc, S₀, pow_one]
            constructor
            · rintro ⟨⟨⟨hL_le, hR_le⟩, hsm, hodd⟩, ⟨t, rfl⟩⟩
              have ht_pos : 1 ≤ t := by
                by_contra h0; push Not at h0
                have : t = 0 := by omega
                rw [this, mul_zero] at hL_le; omega
              have ht_odd : Odd t := (Nat.odd_mul.mp hodd).2
              refine ⟨t, ⟨⟨?_, ?_⟩, ?_, ?_⟩, rfl⟩
              · dsimp only [L']; rw [Nat.div_le_iff_le_mul_add_pred hd_pos]; omega
              · dsimp only [R']; rw [Nat.le_div_iff_mul_le hd_pos]; rw [mul_comm]; exact hR_le
              · intro q hq
                exact hsm q (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hq).1,
                  dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp hq).2.1 d, by positivity⟩)
              · intro h2
                have hodd := hp1_odd.mul ht_odd
                rw [Nat.odd_iff] at hodd
                omega
            · rintro ⟨t, ⟨⟨hL', hR'⟩, htsm, hnot2⟩, rfl⟩
              have ht_pos : 1 ≤ t := le_trans hL'_pos hL'
              have ht_odd : Odd t := by
                by_contra hne
                have h2t : 2 ∣ t := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hne)
                exact hnot2 (dvd_mul_of_dvd_right h2t p₁)
              refine ⟨⟨⟨?_, ?_⟩, ?_, hd_odd.mul ht_odd⟩, ⟨t, rfl⟩⟩
              · dsimp only [L'] at hL'
                have h1 := (Nat.div_le_iff_le_mul_add_pred hd_pos).mp hL'
                omega
              · dsimp only [R'] at hR'
                have h1 := (Nat.le_div_iff_mul_le hd_pos).mp hR'
                rw [mul_comm] at h1; exact h1
              · intro q hq
                have hq' := Nat.mem_primeFactors.mp hq
                rcases hq'.1.dvd_mul.mp hq'.2.1 with hqd | hqt
                · exact hd_sm q (Nat.mem_primeFactors.mpr ⟨hq'.1, hqd, by omega⟩)
                · exact htsm q (Nat.mem_primeFactors.mpr ⟨hq'.1, hqt, by omega⟩)
          by_cases hLR' : L' ≤ R'
          · rw [hreidx, Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd_pos h)]
            have hpull :
                (∑ t ∈ (Finset.Icc L' R').filter (fun t => (∀ q ∈ t.primeFactors, q ≤ p₁) ∧ ¬ 2 ^ 1 ∣ p₁ * t),
                  ψ ((p₁ * (d * t) : ℕ) : ZMod r)) =
                ψ (d : ZMod r) *
                ∑ t ∈ (Finset.Icc L' R').filter (fun t => (∀ q ∈ t.primeFactors, q ≤ p₁) ∧ ¬ 2 ^ 1 ∣ p₁ * t),
                  ψ ((p₁ * t : ℕ) : ZMod r) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ => ?_
              have hmul : ((p₁ * (d * t) : ℕ) : ZMod r) = (d : ZMod r) * ((p₁ * t : ℕ) : ZMod r) := by
                push_cast; ring
              rw [hmul, map_mul]
            rw [hpull, norm_mul]
            refine (mul_le_mul_of_nonneg_right (hψ_bd d) (norm_nonneg _)).trans ?_
            rw [one_mul]
            -- Verify all hypotheses of `Part2Factor.uBox_char_sum_bound` for `R' = R / d`:
            have hR'_ge : (R : ℝ) ^ ((3 : ℝ) / 4) / 2 ≤ (R' : ℝ) := by
              have hdiv_ge : (R : ℝ) ^ ((3 : ℝ) / 4) ≤ (R : ℝ) / (d : ℝ) := by
                calc (R : ℝ) ^ ((3 : ℝ) / 4) = (R : ℝ) / (R : ℝ) ^ ((1 : ℝ) / 4) := by
                      rw [show (3 : ℝ) / 4 = 1 - 1 / 4 by norm_num, Real.rpow_sub hRpos, Real.rpow_one]
                  _ ≤ (R : ℝ) / (d : ℝ) := div_le_div_of_nonneg_left hRpos.le hd_posR hbig
              have hfl : (R : ℝ) / (d : ℝ) - 1 < (R' : ℝ) := by
                dsimp only [R']
                have hlt : R < d * (R / d + 1) := by
                  have := Nat.div_add_mod R d; have := Nat.mod_lt R hd_pos; nlinarith
                have hltR : (R : ℝ) < (d : ℝ) * ((R / d : ℕ) : ℝ) + (d : ℝ) := by
                  exact_mod_cast (show R < d * (R / d) + d by linarith)
                have hdiv_lt : (R : ℝ) / (d : ℝ) < ((R / d : ℕ) : ℝ) + 1 := by
                  rw [div_lt_iff₀ hd_posR]; linarith
                linarith
              have hR34 : (2 : ℝ) ≤ (R : ℝ) ^ ((3 : ℝ) / 4) := by
                have h64 : (64 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR64
                calc (2 : ℝ) = (16 : ℝ) ^ ((1 : ℝ) / 4) := by
                      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
                        ← Real.rpow_mul (by norm_num)]; norm_num
                  _ ≤ (64 : ℝ) ^ ((3 : ℝ) / 4) := by
                      calc (16 : ℝ) ^ ((1 : ℝ) / 4) ≤ (64 : ℝ) ^ ((1 : ℝ) / 4) :=
                            Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
                        _ ≤ (64 : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                  _ ≤ (R : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) h64 (by norm_num)
              linarith
            have hR'_le : (R' : ℝ) ≤ (R : ℝ) := by exact_mod_cast Nat.div_le_self R d
            have hR'_pos : 0 < (R' : ℝ) := lt_of_lt_of_le (by positivity) hR'_ge
            have hR'_X0u : X₀_u ≤ R' := by
              have hsq : ((2 * X₀_u : ℕ) : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 2) := by
                have h1 : ((2 * X₀_u) ^ 2 : ℕ) ≤ R := (le_max_right 64 _).trans hRX0
                have h2 : (((2 * X₀_u : ℕ) : ℝ) ^ 2) ≤ (R : ℝ) := by exact_mod_cast h1
                have h3 := Real.rpow_le_rpow (sq_nonneg _) h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
                rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)] at h3
                simpa using h3
              have h12_34 : (R : ℝ) ^ ((1 : ℝ) / 2) ≤ (R : ℝ) ^ ((3 : ℝ) / 4) :=
                Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
              have hR'R : (X₀_u : ℝ) ≤ (R' : ℝ) := by push_cast at hsq; linarith
              exact_mod_cast hR'R
            have hR'_58 : (R : ℝ) ^ ((1 : ℝ) / 8) ≤ (R' : ℝ) ^ ((5 : ℝ) / 8) := by
              have hR14 : (2 : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 4) := by
                have h64 : (64 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR64
                calc (2 : ℝ) = (16 : ℝ) ^ ((1 : ℝ) / 4) := by
                      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
                        ← Real.rpow_mul (by norm_num)]; norm_num
                  _ ≤ (R : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
              have hR12 : (R : ℝ) ^ ((1 : ℝ) / 2) ≤ (R' : ℝ) := by
                have h1 : (R : ℝ) ^ ((1 : ℝ) / 2) ≤ (R : ℝ) ^ ((3 : ℝ) / 4) / 2 := by
                  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
                  calc (R : ℝ) ^ ((1 : ℝ) / 2) * 2 ≤ (R : ℝ) ^ ((1 : ℝ) / 2) * (R : ℝ) ^ ((1 : ℝ) / 4) := by gcongr
                    _ = (R : ℝ) ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_add hRpos]; norm_num
                exact h1.trans hR'_ge
              calc (R : ℝ) ^ ((1 : ℝ) / 8) ≤ (R : ℝ) ^ ((5 : ℝ) / 16) :=
                    Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
                _ = ((R : ℝ) ^ ((1 : ℝ) / 2)) ^ ((5 : ℝ) / 8) := by rw [← Real.rpow_mul hRpos.le]; norm_num
                _ ≤ (R' : ℝ) ^ ((5 : ℝ) / 8) := Real.rpow_le_rpow (by positivity) hR12 (by norm_num)
            have hlog_le : (Real.log (R' : ℝ)) ^ (250 : ℝ) ≤ (p₁ : ℝ) := by
              have hR'1 : (1 : ℝ) ≤ (R' : ℝ) := by exact_mod_cast (le_trans hL'_pos hLR')
              have hl : Real.log (R' : ℝ) ≤ Real.log (R : ℝ) := Real.log_le_log hR'_pos hR'_le
              exact (Real.rpow_le_rpow (Real.log_nonneg hR'1) hl (by norm_num)).trans hp1_lo
            have hu_app := huBox p₁ L' R' 1 r ψ hp1 hp1_ge3 hL'_pos hLR' le_rfl hR'_X0u
              hlog_le (hp1_hi.trans hR'_58) (hr_hi.trans hR'_58) hψ_ne
            refine hu_app.trans ?_
            have h58 : (R' : ℝ) ^ ((5 : ℝ) / 8) ≤ (R : ℝ) ^ ((3 : ℝ) / 4) :=
              (Real.rpow_le_rpow hR'_pos.le hR'_le (by norm_num)).trans
                (Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num))
            nlinarith [show 0 ≤ (R : ℝ) ^ ((3 : ℝ) / 4) by positivity]
          · push Not at hLR'
            have hempty : Finset.Icc L' R' = ∅ := Finset.Icc_eq_empty_of_lt hLR'
            rw [hreidx, hempty, Finset.filter_empty, Finset.image_empty, Finset.sum_empty, norm_zero]
            positivity
    refine (Finset.sum_le_sum hper_d).trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hτ_le : (q_cof.divisors.card : ℝ) ≤ Cτ * (R : ℝ) ^ ((1 : ℝ) / 16) := by
      refine (hτ q_cof hqcof).trans ?_
      have h1 : (q_cof : ℝ) ^ ((1 : ℝ) / 32) ≤ (R : ℝ) ^ ((1 : ℝ) / 16) := by
        calc (q_cof : ℝ) ^ ((1 : ℝ) / 32) ≤ ((R : ℝ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 32) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hqcof_hi (by norm_num)
          _ = (R : ℝ) ^ ((1 : ℝ) / 16) := by rw [← Real.rpow_mul hRpos.le]; norm_num
      exact mul_le_mul_of_nonneg_left h1 hCτ.le
    calc (q_cof.divisors.card : ℝ) * ((Cu + 3) * (R : ℝ) ^ ((3 : ℝ) / 4))
        ≤ (Cτ * (R : ℝ) ^ ((1 : ℝ) / 16)) * ((Cu + 3) * (R : ℝ) ^ ((3 : ℝ) / 4)) := by gcongr
      _ = Cτ * (Cu + 3) * ((R : ℝ) ^ ((1 : ℝ) / 16) * (R : ℝ) ^ ((3 : ℝ) / 4)) := by ring
      _ = Cτ * (Cu + 3) * (R : ℝ) ^ ((13 : ℝ) / 16) := by rw [← Real.rpow_add hRpos]; norm_num
      _ ≤ Cτ * (Cu + 3) * (R : ℝ) ^ ((7 : ℝ) / 8) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)) (by positivity)
  · -- When `¬ p₁.Coprime q_cof`, every `(p₁ * u₀)` fails coprimality to `q_cof`, so the sum is 0!
    have h0 : (∑ u₀ ∈ S₀, if (p₁ * u₀).Coprime q_cof then ψ ((p₁ * u₀ : ℕ) : ZMod r) else 0) = 0 :=
      Finset.sum_eq_zero fun u₀ _ => if_neg (fun h => hp1_cop (Nat.coprime_mul_iff_left.mp h).1)
    rw [h0, norm_zero]; positivity

private theorem pow_clog_two_le (n : ℕ) (hn : 1 ≤ n) : (2 : ℝ) ^ (Nat.clog 2 n) ≤ 2 * (n : ℝ) := by
  by_cases h1 : n = 1
  · subst h1; norm_num
  · have hlt : 1 < n := by omega
    have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) hlt
    have hprev : 2 ^ (Nat.clog 2 n - 1) < n :=
      (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega)
    have hnat : 2 ^ (Nat.clog 2 n) ≤ 2 * n := by
      have : 2 ^ (Nat.clog 2 n) = 2 * 2 ^ (Nat.clog 2 n - 1) := by
        conv_lhs => rw [show Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 by omega, pow_succ, mul_comm]
      omega
    exact_mod_cast hnat

/-! ### 2. Master bilinear box AP discrepancy power-saving bound -/

set_option maxHeartbeats 2400000 in
/-- Uniform power-saving bound `bilApDisc Qset Kset Mset α β a ≤ C * (K * M) * x^(-9*κ/20)`
for every smooth `(u, v, m)` factorization box with `Q ∈ [x^(1/2 - ε/4), x^(5/8 - ε)]`,
chaining Stage 1B + Stage 1C + Stage 2A1 + Stage 2Assemble. -/
theorem bilApDisc_box_power_bound (a : ℤ) (ha : a ≠ 0) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, 16 ≤ X₀ ∧
      ∀ {x Q U V M : ℝ} {p₁ L R : ℕ} {Vbox Kset Mset Qset : Finset ℕ} {α α_V β : ℕ → ℝ},
        let κ : ℝ := ε / 1000
        let w : ℝ := ε / 1000
        let K : ℝ := U * V
        let W_pow : ℕ := ⌊x ^ (2 * w)⌋₊
        let Ubox : Finset ℕ :=
          ((Finset.Icc L R).filter (fun u₀ => (∀ q ∈ u₀.primeFactors, q ≤ p₁) ∧ Odd u₀)).image (fun u₀ => p₁ * u₀)
        X₀ ≤ x →
        x ^ ((1 : ℝ) / 2 - ε / 4) ≤ Q → Q ≤ x ^ ((5 : ℝ) / 8 - ε) →
        x ^ ((3 : ℝ) / 8 + κ) ≤ U → U ≤ x ^ ((3 : ℝ) / 8 + 2 * κ) →
        Q / x ^ ((3 : ℝ) / 8) ≤ V → V ≤ (Q / x ^ ((3 : ℝ) / 8)) * x ^ κ →
        (x / K) * x ^ (-2 * w) ≤ M → M ≤ x / K →
        p₁.Prime → 3 ≤ p₁ → 1 ≤ L → L ≤ R →
        (Real.log x) ^ (250 : ℝ) ≤ (p₁ : ℝ) → (p₁ : ℝ) ≤ x ^ ((1 : ℝ) / 100) →
        U ≤ (p₁ : ℝ) * (L : ℝ) → (p₁ : ℝ) * (R : ℝ) ≤ 2 * U →
        (∀ q ∈ Qset, Q ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2 * Q ∧ q.Coprime a.natAbs) →
        (∀ m ∈ Mset, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M ∧ |β m| ≤ 1) →
        (∀ v ∈ Vbox, Odd v ∧ V ≤ (v : ℝ) ∧ (v : ℝ) ≤ 2 * V ∧ powPart v ≤ W_pow ∧ |α_V v| ≤ 1) →
        (∀ k ∈ Kset, Odd k ∧ K ≤ (k : ℝ) ∧ (k : ℝ) ≤ 2 * K ∧ |α k| ≤ 1) →
        (∀ p ∈ Ubox ×ˢ Vbox, p.1 * p.2 ∈ Kset) →
        (∀ k ∈ Kset, α k = ∑ p ∈ Ubox ×ˢ Vbox, if p.1 * p.2 = k then α_V p.2 else 0) →
        bilApDisc Qset Kset Mset α β a ≤ C * (K * M) * x ^ (-(9 * κ / 20)) := by
  set κ : ℝ := ε / 1000
  set w : ℝ := ε / 1000
  set δ : ℝ := κ / 10
  have hκ_pos : 0 < κ := by dsimp only [κ]; positivity
  have hw_pos : 0 < w := by dsimp only [w]; positivity
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have ha_pos : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha
  have ha_ge1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast ha_pos
  set N_tr : ℕ := max 2 (⌈500 / ε⌉₊ + 2)
  have hNtr2 : 2 ≤ N_tr := le_max_left 2 _
  obtain ⟨Cu, hCu, X₀_u, hX0u, huChar⟩ := uBox_coprime_char_sum_bound
  obtain ⟨C3, hC3, hS3⟩ := stage1_S3_sub_M0_bound hδ_pos
  obtain ⟨C2, hC2, hS2⟩ := stage1_S2_sub_M0_bound hδ_pos
  obtain ⟨Cd, hCd, hS1d⟩ := stage1_S1_diag_bound hδ_pos
  obtain ⟨Ch0, hCh0, hS1h0⟩ := stage1_S1_h0_sub_M0_bound hδ_pos
  obtain ⟨Ctr, hCtr, hS1tr⟩ := stage1_S1_off_smooth_trunc_tail_bound hNtr2
  obtain ⟨Crc, hCrc, hS1rc⟩ := norm_stage1S1OffSmoothTrunc_sub_recip_le
  obtain ⟨Cst2, hCst2, X₀_st2, hX0_st2, hSt2⟩ := stage1S1OffSmoothRecip_power_bound a ha hε hε1
  have hI0_nn : 0 ≤ ∫ t : ℝ, dispPhi t := fourier_dispPhiS_zero_eq_real.2
  have hev : ∀ᶠ x : ℝ in atTop,
      X₀_st2 ≤ x ∧
      (X₀_u : ℝ) + 1 ≤ x ^ ((1 : ℝ) / 3) ∧
      2 * (a.natAbs : ℝ) ≤ x ^ ((1 : ℝ) / 4) ∧
      (2 : ℝ) ≤ x ^ (2 * κ) ∧
      4 * Cu ^ 2 ≤ x ^ ((1 : ℝ) / 100) ∧
      (3 : ℝ) ≤ x ^ ((1 : ℝ) / 24) := by
    filter_upwards
      [eventually_ge_atTop X₀_st2,
       (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).eventually_ge_atTop ((X₀_u : ℝ) + 1),
       (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_ge_atTop (2 * (a.natAbs : ℝ)),
       (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 2 * κ)).eventually_ge_atTop (2 : ℝ),
       (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).eventually_ge_atTop (4 * Cu ^ 2),
       (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 24)).eventually_ge_atTop (3 : ℝ)] with
        x h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₀_raw, hX₀_raw⟩ := hev
  set X₀ : ℝ := max 16 (max X₀_st2 X₀_raw)
  obtain ⟨C_sum, hCsum_eq⟩ : ∃ c : ℝ, c =
      4 * C3 + 2 * C2 * (2 * (a.natAbs : ℝ) ^ 3 + (a.natAbs : ℝ) ^ 5) +
      Cd + 10 * (∫ t : ℝ, dispPhi t) + 6 * Ch0 + Ctr + 16 * Crc * (a.natAbs : ℝ) + Cst2 := ⟨_, rfl⟩
  have hCsum_pos : 0 < C_sum := by rw [hCsum_eq]; positivity
  refine ⟨2 * Real.sqrt C_sum, by positivity, X₀, le_max_left 16 _, ?_⟩
  intro x Q U V M p₁ L R Vbox Kset Mset Qset α α_V β _ _ K W_pow Ubox
    hxX0 hQ_lo hQ_hi hU_lo hU_hi hV_lo hV_hi hM_lo hM_hi
    hp1 hp1_ge3 hL1 hLR hp1_lo hp1_hi hUL hRU
    hQset hMset hVbox hKset hUV_in hα_eq
  obtain ⟨hx_st2, hx_X0u, hx_2a, hx_F0, hx_Cu, hx_3⟩ :=
    hX₀_raw x ((le_max_right _ _).trans ((le_max_right 16 _).trans hxX0))
  have hx16 : (16 : ℝ) ≤ x := (le_max_left 16 _).trans hxX0
  have hxpos : 0 < x := by linarith only [hx16]
  have hx1 : 1 ≤ x := by linarith only [hx16]
  -- Basic parameter ranges:
  have hQ_pos : 0 < Q := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hQ_lo
  have hQ1 : 1 ≤ Q := (Real.one_le_rpow hx1 (by linarith only [hε1])).trans hQ_lo
  have hU_pos : 0 < U := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hU_lo
  have hU1 : 1 ≤ U := (Real.one_le_rpow hx1 (by positivity)).trans hU_lo
  have hV_lo_x : x ^ ((1 : ℝ) / 10) ≤ V := by
    have h1 : x ^ ((1 : ℝ) / 10) ≤ x ^ ((1 : ℝ) / 2 - ε / 4) / x ^ ((3 : ℝ) / 8) := by
      rw [← Real.rpow_sub hxpos]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε1])
    exact h1.trans ((div_le_div_of_nonneg_right hQ_lo (by positivity)).trans hV_lo)
  have hV_hi_x : V ≤ x ^ ((1 : ℝ) / 4 - ε + κ) := by
    refine hV_hi.trans ?_
    calc Q / x ^ ((3 : ℝ) / 8) * x ^ κ ≤ x ^ ((5 : ℝ) / 8 - ε) / x ^ ((3 : ℝ) / 8) * x ^ κ := by gcongr
      _ = x ^ ((1 : ℝ) / 4 - ε + κ) := by rw [← Real.rpow_sub hxpos, ← Real.rpow_add hxpos]; congr 1; ring
  have hV1 : 1 ≤ V := (Real.one_le_rpow hx1 (by norm_num)).trans hV_lo_x
  have hV_pos : 0 < V := by linarith only [hV1]
  have hK_pos : 0 < K := mul_pos hU_pos hV_pos
  have hK1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le hU1 hV1
  have hK_lo_Q : Q * x ^ κ ≤ K := by
    dsimp only [K]
    calc Q * x ^ κ = x ^ ((3 : ℝ) / 8 + κ) * (Q / x ^ ((3 : ℝ) / 8)) := by
          rw [Real.rpow_add hxpos]; field_simp [(Real.rpow_pos_of_pos hxpos _).ne']
      _ ≤ U * V := mul_le_mul hU_lo hV_lo (by positivity) (by positivity)
  have hK_hi_Q : K ≤ Q * x ^ (3 * κ) := by
    dsimp only [K]
    calc U * V ≤ x ^ ((3 : ℝ) / 8 + 2 * κ) * ((Q / x ^ ((3 : ℝ) / 8)) * x ^ κ) :=
          mul_le_mul hU_hi hV_hi (by positivity) (by positivity)
      _ = Q * x ^ (3 * κ) := by
          rw [Real.rpow_add hxpos]; field_simp [(Real.rpow_pos_of_pos hxpos _).ne']
          rw [← Real.rpow_add hxpos]; congr 1; ring
  have hK_hi_58 : K ≤ x ^ ((5 : ℝ) / 8) := by
    calc K ≤ Q * x ^ (3 * κ) := hK_hi_Q
      _ ≤ x ^ ((5 : ℝ) / 8 - ε) * x ^ (3 * κ) := by gcongr
      _ = x ^ ((5 : ℝ) / 8 - ε + 3 * κ) := (Real.rpow_add hxpos _ _).symm
      _ ≤ x ^ ((5 : ℝ) / 8) := Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [κ]; linarith only [hε])
  have hK_le_x : K ≤ x :=
    hK_hi_58.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans_eq (Real.rpow_one x))
  have hQK_le : Q / K ≤ x ^ (-κ) := by
    rw [div_le_iff₀ hK_pos, Real.rpow_neg hxpos.le]
    calc Q = (Q * x ^ κ) * (x ^ κ)⁻¹ := by field_simp [(Real.rpow_pos_of_pos hxpos _).ne']
      _ ≤ K * (x ^ κ)⁻¹ := mul_le_mul_of_nonneg_right hK_lo_Q (by positivity)
      _ = (x ^ κ)⁻¹ * K := by ring
  have hQ_le_K : Q ≤ K := (le_mul_of_one_le_right hQ_pos.le (Real.one_le_rpow hx1 hκ_pos.le)).trans hK_lo_Q
  have hM_lo_x : x ^ ((3 : ℝ) / 8 - 2 * w) ≤ M := by
    calc x ^ ((3 : ℝ) / 8 - 2 * w)
        = (x / x ^ ((5 : ℝ) / 8)) * x ^ (-2 * w) := by
            rw [show (3 : ℝ) / 8 - 2 * w = (1 - 5 / 8) + (-2 * w) by ring,
              Real.rpow_add hxpos, Real.rpow_sub hxpos, Real.rpow_one]
      _ ≤ (x / K) * x ^ (-2 * w) := by gcongr
      _ ≤ M := hM_lo
  have hM1 : 1 ≤ M := (Real.one_le_rpow hx1 (by dsimp only [w]; linarith only [hε1])).trans hM_lo_x
  have hM_pos : 0 < M := by linarith only [hM1]
  have hKM_hi : K * M ≤ x := by
    have := mul_le_mul_of_nonneg_left hM_hi hK_pos.le
    rwa [mul_div_cancel₀ _ hK_pos.ne'] at this
  have hKM_lo : x ^ (1 - 2 * w) ≤ K * M := by
    have h1 := mul_le_mul_of_nonneg_left hM_lo hK_pos.le
    refine (le_of_eq ?_).trans h1
    rw [← mul_assoc, mul_div_cancel₀ _ hK_pos.ne', Real.rpow_sub hxpos, Real.rpow_one,
      show (-2 : ℝ) * w = -(2 * w) by ring, Real.rpow_neg hxpos.le]; ring
  have hQM_le_V : max 1 (Q / M) ≤ V * x ^ (-ε + 3 * κ + 2 * w) := by
    have h1V : 1 ≤ V * x ^ (-ε + 3 * κ + 2 * w) := by
      calc (1 : ℝ) ≤ x ^ ((1 : ℝ) / 10 + (-ε + 3 * κ + 2 * w)) :=
            Real.one_le_rpow hx1 (by dsimp only [κ, w]; linarith only [hε, hε1])
        _ = x ^ ((1 : ℝ) / 10) * x ^ (-ε + 3 * κ + 2 * w) := Real.rpow_add hxpos _ _
        _ ≤ V * x ^ (-ε + 3 * κ + 2 * w) := by gcongr
    refine max_le h1V ?_
    calc Q / M = Q * K / (K * M) := by field_simp [hK_pos.ne', hM_pos.ne']
      _ ≤ Q * (Q * x ^ (3 * κ)) / x ^ (1 - 2 * w) := div_le_div₀ (by positivity) (by gcongr) (by positivity) hKM_lo
      _ = (Q / x ^ ((3 : ℝ) / 8)) * (Q / x ^ ((5 : ℝ) / 8)) * x ^ (3 * κ + 2 * w) := by
          have h1 : x ^ ((3 : ℝ) / 8) * x ^ ((5 : ℝ) / 8) = x := by
            rw [← Real.rpow_add hxpos, show (3 : ℝ) / 8 + 5 / 8 = 1 by norm_num, Real.rpow_one]
          rw [div_mul_div_comm, h1, Real.rpow_sub hxpos, Real.rpow_one, Real.rpow_add hxpos]
          field_simp [(Real.rpow_pos_of_pos hxpos _).ne', hxpos.ne']
      _ ≤ V * (x ^ ((5 : ℝ) / 8 - ε) / x ^ ((5 : ℝ) / 8)) * x ^ (3 * κ + 2 * w) := by gcongr
      _ = V * x ^ (-ε + 3 * κ + 2 * w) := by
          rw [← Real.rpow_sub hxpos, show (5 : ℝ) / 8 - ε - 5 / 8 = -ε by ring,
            mul_assoc, ← Real.rpow_add hxpos]; congr 2; ring
  have hQM_le_qtr : Q / M ≤ x ^ ((1 : ℝ) / 4) := by
    calc Q / M ≤ max 1 (Q / M) := le_max_right 1 _
      _ ≤ V * x ^ (-ε + 3 * κ + 2 * w) := hQM_le_V
      _ ≤ x ^ ((1 : ℝ) / 4 - ε + κ) * x ^ (-ε + 3 * κ + 2 * w) := by gcongr
      _ = x ^ ((1 : ℝ) / 4 - 2 * ε + 4 * κ + 2 * w) := by rw [← Real.rpow_add hxpos]; congr 1; ring
      _ ≤ x ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [κ, w]; linarith only [hε])
  -- Set `R_Q := ⌈3 * Q⌉₊`, `R_M := ⌈3 * M⌉₊`, `J_H := Nat.clog 2 ⌈max 1 (Q / M) * x^(2κ)⌉₊`:
  set R_Q : ℕ := ⌈3 * Q⌉₊
  set R_M : ℕ := ⌈3 * M⌉₊
  set J_H : ℕ := Nat.clog 2 ⌈max 1 (Q / M) * x ^ (2 * κ)⌉₊
  have hQsub_cs : ∀ q ∈ Qset, q ∈ Finset.Icc 1 R_Q ∧ Q ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2 * Q ∧ q.Coprime a.natAbs := fun q hq => by
    have h := hQset q hq
    refine ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast hQ1.trans h.1, ?_⟩, h.1, h.2.1, h.2.2⟩
    have : (q : ℝ) ≤ (R_Q : ℝ) := h.2.1.trans ((by linarith only [hQ_pos] : 2 * Q ≤ 3 * Q).trans (Nat.le_ceil _))
    exact_mod_cast this
  have hMsub_cs : ∀ m ∈ Mset, m ∈ Finset.Icc 1 R_M ∧ M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M ∧ |β m| ≤ 1 := fun m hm => by
    have h := hMset m hm
    refine ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast hM1.trans h.1, ?_⟩, h.1, h.2.1, h.2.2⟩
    have : (m : ℝ) ≤ (R_M : ℝ) := h.2.1.trans ((by linarith only [hM_pos] : 2 * M ≤ 3 * M).trans (Nat.le_ceil _))
    exact_mod_cast this
  have hcs := stage1_cs_le (Kset := Kset) (α := α) hQ_pos hM_pos hQsub_cs hMsub_cs
  -- Exact Stage-1 decomposition of `S₁ - 2 S₂ + S₃`:
  have hS1_off_re : stage1S1Off R_Q R_M Q M Kset α a =
      (stage1S1H0 R_Q Q M Kset α a - stage1S1H0Diag R_Q Q M Kset α a) +
      (stage1S1OffHnz R_Q Q M Kset α a).re := by
    have hC := stage1S1Off_poisson_eq (R_Q := R_Q) (R_M := R_M) (Q := Q) (Kset := Kset) (α := α) (a := a) hM_pos le_rfl
    have hre := congrArg Complex.re hC
    simpa using hre
  have hdisp_le :
      stage1S1 R_Q R_M Q M Kset α a - 2 * stage1S2 R_Q R_M Q M Kset α a + stage1S3 R_Q R_M Q M Kset α a ≤
      |stage1S3 R_Q R_M Q M Kset α a - stage1M0 R_Q Q M Kset α a| +
      2 * |stage1S2 R_Q R_M Q M Kset α a - stage1M0 R_Q Q M Kset α a| +
      |stage1S1Diag R_Q R_M Q M Kset α a| +
      |stage1S1H0Diag R_Q Q M Kset α a| +
      (stage1S1H0 R_Q Q M Kset α a - stage1M0 R_Q Q M Kset α a) +
      ‖stage1S1OffHnz R_Q Q M Kset α a - stage1S1OffSmoothTrunc R_Q J_H Q M Kset α a‖ +
      ‖stage1S1OffSmoothTrunc R_Q J_H Q M Kset α a - stage1S1OffSmoothRecip R_Q J_H Q M Kset α a‖ +
      ‖stage1S1OffSmoothRecip R_Q J_H Q M Kset α a‖ := by
    rw [stage1S1_eq_diag_add_off, hS1_off_re]
    have hhnz : (stage1S1OffHnz R_Q Q M Kset α a).re ≤
        ‖stage1S1OffHnz R_Q Q M Kset α a - stage1S1OffSmoothTrunc R_Q J_H Q M Kset α a‖ +
        ‖stage1S1OffSmoothTrunc R_Q J_H Q M Kset α a - stage1S1OffSmoothRecip R_Q J_H Q M Kset α a‖ +
        ‖stage1S1OffSmoothRecip R_Q J_H Q M Kset α a‖ := by
      refine (Complex.re_le_norm _).trans ?_
      have heq : stage1S1OffHnz R_Q Q M Kset α a =
          (stage1S1OffHnz R_Q Q M Kset α a - stage1S1OffSmoothTrunc R_Q J_H Q M Kset α a) +
          (stage1S1OffSmoothTrunc R_Q J_H Q M Kset α a - stage1S1OffSmoothRecip R_Q J_H Q M Kset α a) +
          stage1S1OffSmoothRecip R_Q J_H Q M Kset α a := by ring
      conv_lhs => rw [heq]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have h1 := le_abs_self (stage1S3 R_Q R_M Q M Kset α a - stage1M0 R_Q Q M Kset α a)
    have h2 := neg_le_abs (stage1S2 R_Q R_M Q M Kset α a - stage1M0 R_Q Q M Kset α a)
    have h3 := le_abs_self (stage1S1Diag R_Q R_M Q M Kset α a)
    have h4 := neg_le_abs (stage1S1H0Diag R_Q Q M Kset α a)
    linarith only [h1, h2, h3, h4, hhnz]
  have hKcard : (Kset.card : ℝ) ≤ 2 * K := by
    have hsub : Kset ⊆ Finset.Icc 1 ⌊2 * K⌋₊ := fun k hk =>
      Finset.mem_Icc.mpr ⟨by exact_mod_cast hK1.trans (hKset k hk).2.1, Nat.le_floor (hKset k hk).2.2.1⟩
    calc (Kset.card : ℝ) ≤ ((Finset.Icc 1 ⌊2 * K⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (⌊2 * K⌋₊ : ℝ) := by simp
      _ ≤ 2 * K := Nat.floor_le (by positivity)
  have hKset2 : ∀ k ∈ Kset, K ≤ (k : ℝ) ∧ (k : ℝ) ≤ 2 * K ∧ |α k| ≤ 1 :=
    fun k hk => ⟨(hKset k hk).2.1, (hKset k hk).2.2.1, (hKset k hk).2.2.2⟩
  have hKset4 : ∀ k ∈ Kset, K ≤ (k : ℝ) ∧ (k : ℝ) ≤ 4 * K ∧ |α k| ≤ 1 :=
    fun k hk => ⟨(hKset k hk).2.1, (hKset k hk).2.2.1.trans (by linarith only [hK_pos]), (hKset k hk).2.2.2⟩
  -- Bound each of the 8 terms by `C_i * (M / Q) * K^2 * x^(-9*κ/10)`:
  have hQ_le_x : Q ≤ x := hQ_hi.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])).trans_eq (Real.rpow_one x))
  have hT1 : |stage1S3 R_Q R_M Q M Kset α a - stage1M0 R_Q Q M Kset α a| ≤
      (4 * C3) * (M / Q) * K ^ 2 * x ^ (-(9 * κ / 10)) := by
    refine (hS3 hQ1 hM_pos le_rfl le_rfl (fun k hk => (hKset k hk).2.2.2)).trans ?_
    have hQd : Q ^ (δ - 1) = Q ^ δ / Q := by rw [Real.rpow_sub hQ_pos, Real.rpow_one]
    have hrat : Q ^ δ / M ≤ x ^ (-(9 * κ / 10)) := by
      calc Q ^ δ / M ≤ x ^ δ / x ^ ((3 : ℝ) / 8 - 2 * w) :=
            div_le_div₀ (by positivity) (Real.rpow_le_rpow hQ_pos.le hQ_le_x hδ_pos.le) (by positivity) hM_lo_x
        _ = x ^ (δ - ((3 : ℝ) / 8 - 2 * w)) := (Real.rpow_sub hxpos _ _).symm
        _ ≤ x ^ (-(9 * κ / 10)) := Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [δ, κ, w]; linarith only [hε, hε1])
    calc C3 * (Kset.card : ℝ) ^ 2 * Q ^ (δ - 1)
        ≤ C3 * (2 * K) ^ 2 * (Q ^ δ / Q) := by rw [hQd]; gcongr
      _ = (4 * C3) * (M / Q) * K ^ 2 * (Q ^ δ / M) := by field_simp [hQ_pos.ne', hM_pos.ne'] <;> ring
      _ ≤ (4 * C3) * (M / Q) * K ^ 2 * x ^ (-(9 * κ / 10)) := by gcongr
  have hT2 : 2 * |stage1S2 R_Q R_M Q M Kset α a - stage1M0 R_Q Q M Kset α a| ≤
      (2 * C2 * (2 * (a.natAbs : ℝ) ^ 3 + (a.natAbs : ℝ) ^ 5)) * (M / Q) * K ^ 2 * x ^ (-(9 * κ / 10)) := by
    have h2a_KQ : 2 * (a.natAbs : ℝ) ≤ K * Q := by
      have h1 : x ^ ((1 : ℝ) / 4) ≤ Q :=
        (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε1])).trans hQ_lo
      exact hx_2a.trans (h1.trans (le_mul_of_one_le_left hQ_pos.le hK1))
    refine (mul_le_mul_of_nonneg_left (hS2 ha hQ1 hK1 hM_pos h2a_KQ le_rfl le_rfl hKset2) (by norm_num)).trans ?_
    have hKQd : (K * Q) ^ δ ≤ x ^ (2 * δ) := by
      calc (K * Q) ^ δ ≤ (x * x) ^ δ := Real.rpow_le_rpow (by positivity) (mul_le_mul hK_le_x hQ_le_x hQ_pos.le hxpos.le) hδ_pos.le
        _ = (x ^ (2 : ℝ)) ^ δ := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
        _ = x ^ (2 * δ) := (Real.rpow_mul hxpos.le _ _).symm
    have hpart1 : (K * Q) ^ δ * K ≤ (M / Q) * K ^ 2 * x ^ (-(9 * κ / 10)) := by
      have hrat : x ^ (2 * δ) * Q / (K * M) ≤ x ^ (-(9 * κ / 10)) := by
        calc x ^ (2 * δ) * Q / (K * M)
            ≤ x ^ (2 * δ) * x ^ ((5 : ℝ) / 8 - ε) / x ^ (1 - 2 * w) :=
              div_le_div₀ (by positivity) (by gcongr) (by positivity) hKM_lo
          _ = x ^ (2 * δ + ((5 : ℝ) / 8 - ε) - (1 - 2 * w)) := by rw [← Real.rpow_add hxpos, ← Real.rpow_sub hxpos]
          _ ≤ x ^ (-(9 * κ / 10)) := Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [δ, κ, w]; linarith only [hε, hε1])
      calc (K * Q) ^ δ * K ≤ x ^ (2 * δ) * K := by gcongr
        _ = (M / Q) * K ^ 2 * (x ^ (2 * δ) * Q / (K * M)) := by field_simp [hQ_pos.ne', hK_pos.ne', hM_pos.ne'] <;> ring
        _ ≤ (M / Q) * K ^ 2 * x ^ (-(9 * κ / 10)) := by gcongr
    have hpart2 : (K * Q) ^ δ * (K ^ ((5 : ℝ) / 2) / Q) ≤ (M / Q) * K ^ 2 * x ^ (-(9 * κ / 10)) := by
      have hK52 : K ^ ((5 : ℝ) / 2) = K ^ 2 * K ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast K 2, ← Real.rpow_add hK_pos]; norm_num
      have hrat : x ^ (2 * δ) * K ^ ((1 : ℝ) / 2) / M ≤ x ^ (-(9 * κ / 10)) := by
        calc x ^ (2 * δ) * K ^ ((1 : ℝ) / 2) / M
            ≤ x ^ (2 * δ) * (x ^ ((5 : ℝ) / 8)) ^ ((1 : ℝ) / 2) / x ^ ((3 : ℝ) / 8 - 2 * w) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hK_pos.le hK_hi_58 (by norm_num)) (by positivity))
                (by positivity) hM_lo_x
          _ = x ^ (2 * δ + (5 : ℝ) / 16 - ((3 : ℝ) / 8 - 2 * w)) := by
              rw [← Real.rpow_mul hxpos.le, ← Real.rpow_add hxpos, ← Real.rpow_sub hxpos]; congr 1; ring
          _ ≤ x ^ (-(9 * κ / 10)) := Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [δ, κ, w]; linarith only [hε, hε1])
      calc (K * Q) ^ δ * (K ^ ((5 : ℝ) / 2) / Q)
          ≤ x ^ (2 * δ) * (K ^ 2 * K ^ ((1 : ℝ) / 2) / Q) := by rw [hK52]; gcongr
        _ = (M / Q) * K ^ 2 * (x ^ (2 * δ) * K ^ ((1 : ℝ) / 2) / M) := by field_simp [hQ_pos.ne', hM_pos.ne'] <;> ring
        _ ≤ (M / Q) * K ^ 2 * x ^ (-(9 * κ / 10)) := by gcongr
    have hpart3 : Q / (K ^ 3 * M ^ 5) ≤ (M / Q) * K ^ 2 * x ^ (-(9 * κ / 10)) := by
      have hrat : Q ^ 2 / (K ^ 5 * M ^ 6) ≤ x ^ (-(9 * κ / 10)) := by
        have hKM5 : x ^ (5 * (1 - 2 * w)) ≤ (K * M) ^ 5 := by
          refine (le_of_eq ?_).trans (pow_le_pow_left₀ (by positivity) hKM_lo 5)
          rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul hxpos.le]; congr 1; push_cast; ring
        calc Q ^ 2 / (K ^ 5 * M ^ 6)
            = Q ^ 2 / ((K * M) ^ 5 * M) := by ring
          _ ≤ (x ^ ((5 : ℝ) / 8 - ε)) ^ 2 / (x ^ (5 * (1 - 2 * w)) * 1) :=
              div_le_div₀ (by positivity) (pow_le_pow_left₀ hQ_pos.le hQ_hi 2) (by positivity)
                (mul_le_mul hKM5 hM1 zero_le_one (by positivity))
          _ = x ^ (2 * ((5 : ℝ) / 8 - ε) - 5 * (1 - 2 * w)) := by
              rw [mul_one, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hxpos.le, ← Real.rpow_sub hxpos]; congr 1; push_cast; ring
          _ ≤ x ^ (-(9 * κ / 10)) := Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [κ, w]; linarith only [hε, hε1])
      calc Q / (K ^ 3 * M ^ 5) = (M / Q) * K ^ 2 * (Q ^ 2 / (K ^ 5 * M ^ 6)) := by
            field_simp [hQ_pos.ne', hK_pos.ne', hM_pos.ne'] <;> ring
        _ ≤ (M / Q) * K ^ 2 * x ^ (-(9 * κ / 10)) := by gcongr
    calc 2 * (C2 * ((a.natAbs : ℝ) ^ 3 * (K * Q) ^ δ * (K + K ^ ((5 : ℝ) / 2) / Q) +
            (a.natAbs : ℝ) ^ 5 * Q / (K ^ 3 * M ^ 5)))
        = 2 * C2 * ((a.natAbs : ℝ) ^ 3 * ((K * Q) ^ δ * K + (K * Q) ^ δ * (K ^ ((5 : ℝ) / 2) / Q)) +
            (a.natAbs : ℝ) ^ 5 * (Q / (K ^ 3 * M ^ 5))) := by ring
      _ ≤ 2 * C2 * ((a.natAbs : ℝ) ^ 3 * ((M / Q) * K ^ 2 * x ^ (-(9 * κ / 10)) +
              (M / Q) * K ^ 2 * x ^ (-(9 * κ / 10))) +
            (a.natAbs : ℝ) ^ 5 * ((M / Q) * K ^ 2 * x ^ (-(9 * κ / 10)))) := by
          gcongr
      _ = _ := by ring
  have hT3 : |stage1S1Diag R_Q R_M Q M Kset α a| ≤ Cd * (M / Q) * K ^ 2 * x ^ (-(9 * κ / 10)) := by
    have h2a_KM : 2 * (a.natAbs : ℝ) < K * M := by
      have h1 : x ^ ((1 : ℝ) / 4) < x ^ (1 - 2 * w) := Real.rpow_lt_rpow_of_exponent_lt (by linarith only [hx16]) (by dsimp only [w]; linarith only [hε1])
      linarith only [hx_2a, hKM_lo, h1]
    refine (hS1d hQ_pos hK1 hM1 h2a_KM hKset2).trans ?_
    have hKMd : (K * M) ^ δ ≤ x ^ δ := Real.rpow_le_rpow (by positivity) hKM_hi hδ_pos.le
    have hrat : (Q / K) * (K * M) ^ δ ≤ x ^ (-(9 * κ / 10)) := by
      calc (Q / K) * (K * M) ^ δ ≤ x ^ (-κ) * x ^ δ := mul_le_mul hQK_le hKMd (by positivity) (by positivity)
        _ = x ^ (-κ + δ) := (Real.rpow_add hxpos _ _).symm
        _ = x ^ (-(9 * κ / 10)) := by congr 1; dsimp only [δ]; ring
    calc Cd * K * M * (K * M) ^ δ
        = Cd * (M / Q) * K ^ 2 * ((Q / K) * (K * M) ^ δ) := by field_simp [hQ_pos.ne', hK_pos.ne'] <;> ring
      _ ≤ Cd * (M / Q) * K ^ 2 * x ^ (-(9 * κ / 10)) := by gcongr
  have hT4 : |stage1S1H0Diag R_Q Q M Kset α a| ≤
      (10 * (∫ t : ℝ, dispPhi t)) * (M / Q) * K ^ 2 * x ^ (-(9 * κ / 10)) := by
    refine (stage1_S1_h0_diag_bound hQ1 hK1 hM_pos hKset2).trans ?_
    have hrat : Q / K ≤ x ^ (-(9 * κ / 10)) :=
      hQK_le.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hκ_pos]))
    calc 10 * (∫ t : ℝ, dispPhi t) * K * M
        = (10 * (∫ t : ℝ, dispPhi t)) * (M / Q) * K ^ 2 * (Q / K) := by field_simp [hQ_pos.ne', hK_pos.ne'] <;> ring
      _ ≤ (10 * (∫ t : ℝ, dispPhi t)) * (M / Q) * K ^ 2 * x ^ (-(9 * κ / 10)) := by gcongr
  have hT5 : stage1S1H0 R_Q Q M Kset α a - stage1M0 R_Q Q M Kset α a ≤
      (6 * Ch0) * (M / Q) * K ^ 2 * x ^ (-(9 * κ / 10)) := by
    set F₀ : ℕ := ⌊x ^ (2 * κ)⌋₊
    have hF0_ge2 : 2 ≤ F₀ := Nat.le_floor (by exact_mod_cast hx_F0)
    have hF0_ge1 : 1 ≤ F₀ := by omega
    have hF0_le : (F₀ : ℝ) ≤ x ^ (2 * κ) := Nat.floor_le (by positivity)
    have hF0_ge_half : x ^ (2 * κ) / 2 ≤ (F₀ : ℝ) := by
      have hlt := Nat.lt_floor_add_one (x ^ (2 * κ)); linarith only [hlt, hx_F0]
    set B_low : ℝ := 2 * Cu * K * x ^ (-(1 : ℝ) / 24)
    have hB_nn : 0 ≤ B_low := by dsimp only [B_low]; positivity
    have hCharLow : ∀ r ∈ Finset.Icc 2 F₀, ∀ ψ : DirichletCharacter ℂ r, ψ.IsPrimitive →
        ∀ q_cof ∈ Finset.Icc 1 (⌊5 * Q / 2⌋₊ / r),
          ‖∑ k ∈ Kset.filter (fun k => k.Coprime q_cof), (α k : ℂ) * ψ (k : ZMod r)‖ ≤ B_low := by
      intro r hr ψ hprim q_cof hqcof
      have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
      have hr_le_F0 : r ≤ F₀ := (Finset.mem_Icc.mp hr).2
      let : NeZero r := ⟨by omega⟩
      have hqcof1 : 1 ≤ q_cof := (Finset.mem_Icc.mp hqcof).1
      have hqcof_hi : (q_cof : ℝ) ≤ 3 * Q := by
        have h1 : q_cof ≤ ⌊5 * Q / 2⌋₊ := (Finset.mem_Icc.mp hqcof).2.trans (Nat.div_le_self _ _)
        exact (show (q_cof : ℝ) ≤ (⌊5 * Q / 2⌋₊ : ℝ) by exact_mod_cast h1).trans
          ((Nat.floor_le (by positivity)).trans (by linarith only [hQ_pos]))
      -- Factor `∑_{k ∈ Kset, (k, q_cof)=1} α(k) ψ(k) = (∑_{u ∈ Ubox, (u, q_cof)=1} ψ(u)) * (∑_{v ∈ Vbox, (v, q_cof)=1} α_V(v) ψ(v))`:
      have hfac' :
          (∑ k ∈ Kset.filter (fun k => k.Coprime q_cof), (α k : ℂ) * ψ (k : ZMod r)) =
          (∑ u ∈ Ubox.filter (fun u => u.Coprime q_cof), ψ (u : ZMod r)) *
          (∑ v ∈ Vbox.filter (fun v => v.Coprime q_cof), (α_V v : ℂ) * ψ (v : ZMod r)) := by
        have h1 : (∑ k ∈ Kset.filter (fun k => k.Coprime q_cof), (α k : ℂ) * ψ (k : ZMod r)) =
            ∑ p ∈ Ubox ×ˢ Vbox, if (p.1 * p.2).Coprime q_cof then
              (α_V p.2 : ℂ) * ψ ((p.1 * p.2 : ℕ) : ZMod r) else 0 := by
          rw [Finset.sum_filter]
          have hsub : ∀ k ∈ Kset,
              (if k.Coprime q_cof then (α k : ℂ) * ψ (k : ZMod r) else 0) =
              ∑ p ∈ Ubox ×ˢ Vbox, if p.1 * p.2 = k then
                (if (p.1 * p.2).Coprime q_cof then (α_V p.2 : ℂ) * ψ ((p.1 * p.2 : ℕ) : ZMod r) else 0) else 0 := fun k hk => by
            rw [hα_eq k hk]
            by_cases hkc : k.Coprime q_cof
            · rw [if_pos hkc, Complex.ofReal_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun p _ => ?_
              by_cases hp : p.1 * p.2 = k
              · rw [if_pos hp, if_pos hp, hp, if_pos hkc]
              · rw [if_neg hp, if_neg hp, Complex.ofReal_zero, zero_mul]
            · rw [if_neg hkc]
              symm; refine Finset.sum_eq_zero fun p _ => ?_
              by_cases hp : p.1 * p.2 = k
              · rw [if_pos hp, hp, if_neg hkc]
              · rw [if_neg hp]
          rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.sum_ite_eq, if_pos (hUV_in p hp)]
        rw [h1, Finset.sum_product, Finset.sum_filter, Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        dsimp only
        rw [Nat.cast_mul, map_mul]
        by_cases huc : u.Coprime q_cof <;> by_cases hvc : v.Coprime q_cof
        · have huv : (u * v).Coprime q_cof := huc.mul_left hvc
          rw [if_pos huv, if_pos huc, if_pos hvc]; ring
        · have huv : ¬ (u * v).Coprime q_cof := fun h => hvc (Nat.coprime_mul_iff_left.mp h).2
          rw [if_neg huv, if_neg hvc, mul_zero]
        · have huv : ¬ (u * v).Coprime q_cof := fun h => huc (Nat.coprime_mul_iff_left.mp h).1
          rw [if_neg huv, if_neg huc, zero_mul]
        · have huv : ¬ (u * v).Coprime q_cof := fun h => huc (Nat.coprime_mul_iff_left.mp h).1
          rw [if_neg huv, if_neg huc, zero_mul]
      rw [hfac', norm_mul]
      -- Bound V-sum trivially by `2 * V`:
      have hVsum : ‖∑ v ∈ Vbox.filter (fun v => v.Coprime q_cof), (α_V v : ℂ) * ψ (v : ZMod r)‖ ≤ 2 * V := by
        refine (norm_sum_le _ _).trans ?_
        have h1 : ∀ v ∈ Vbox.filter (fun v => v.Coprime q_cof), ‖(α_V v : ℂ) * ψ (v : ZMod r)‖ ≤ 1 := fun v hv => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hψ1 : ‖ψ (v : ZMod r)‖ ≤ 1 := by
            by_cases h0 : ψ (v : ZMod r) = 0
            · rw [h0, norm_zero]; exact zero_le_one
            · have hu : IsUnit (v : ZMod r) := by by_contra hnu; exact h0 (MulChar.map_nonunit ψ hnu)
              refine le_of_eq (Complex.norm_eq_one_of_pow_eq_one (n := Fintype.card (ZMod r)ˣ) ?_ Fintype.card_ne_zero)
              rw [← map_pow, ← hu.unit_spec, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
          have hαv := (hVbox v (Finset.mem_filter.mp hv).1).2.2.2.2
          nlinarith only [hαv, hψ1, abs_nonneg (α_V v), norm_nonneg (ψ (v : ZMod r))]
        have hVsub : Vbox.filter (fun v => v.Coprime q_cof) ⊆ Finset.Icc 1 ⌊2 * V⌋₊ := fun v hv => by
          have hv' := hVbox v (Finset.mem_filter.mp hv).1
          exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hV1.trans hv'.2.1, Nat.le_floor hv'.2.2.1⟩
        calc _ ≤ ((Vbox.filter (fun v => v.Coprime q_cof)).card : ℝ) := by
              simpa using Finset.sum_le_sum h1
          _ ≤ ((Finset.Icc 1 ⌊2 * V⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hVsub
          _ = (⌊2 * V⌋₊ : ℝ) := by simp
          _ ≤ 2 * V := Nat.floor_le (by positivity)
      -- Bound U-sum via `uBox_coprime_char_sum_bound`:
      have hR_lo : x ^ ((1 : ℝ) / 3) ≤ (R : ℝ) := by
        have h1 : U / (p₁ : ℝ) ≤ (R : ℝ) := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr hp1.pos)]
          have hL_le_R : (L : ℝ) ≤ (R : ℝ) := by exact_mod_cast hLR
          nlinarith only [hUL, hL_le_R, Nat.cast_nonneg (α := ℝ) p₁]
        calc x ^ ((1 : ℝ) / 3) ≤ x ^ ((3 : ℝ) / 8 + κ) / x ^ ((1 : ℝ) / 100) := by
              rw [← Real.rpow_sub hxpos]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hκ_pos])
          _ ≤ U / (p₁ : ℝ) := div_le_div₀ (by positivity) hU_lo (Nat.cast_pos.mpr hp1.pos) hp1_hi
          _ ≤ (R : ℝ) := h1
      have hR_le_x : (R : ℝ) ≤ x := by
        have h1 : (R : ℝ) ≤ 2 * U / (p₁ : ℝ) := (le_div_iff₀ (Nat.cast_pos.mpr hp1.pos)).mpr (by linarith only [hRU])
        have hp1_ge2 : (2 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast (show 2 ≤ p₁ by omega)
        have h2 : 2 * U / (p₁ : ℝ) ≤ U := by rw [div_le_iff₀ (by linarith only [hp1_ge2])]; nlinarith only [hp1_ge2, hU_pos]
        exact h1.trans (h2.trans (hU_hi.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by change (3 : ℝ) / 8 + 2 * (ε / 1000) ≤ 1; linarith only [hε1])).trans_eq (Real.rpow_one x))))
      have hR_pos : (0 : ℝ) < (R : ℝ) := lt_of_lt_of_le (by positivity) hR_lo
      have hR_1 : (1 : ℝ) ≤ (R : ℝ) := (Real.one_le_rpow hx1 (by norm_num)).trans hR_lo
      have hR_X0u : X₀_u ≤ R := by exact_mod_cast (by linarith only [hx_X0u, hR_lo] : (X₀_u : ℝ) ≤ (R : ℝ))
      have hlogR : (Real.log (R : ℝ)) ^ (250 : ℝ) ≤ (p₁ : ℝ) :=
        (Real.rpow_le_rpow (Real.log_nonneg hR_1) (Real.log_le_log hR_pos hR_le_x) (by norm_num)).trans hp1_lo
      have hp1_R18 : (p₁ : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 8) := by
        refine hp1_hi.trans ?_
        calc x ^ ((1 : ℝ) / 100) ≤ x ^ ((1 : ℝ) / 24) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
          _ = (x ^ ((1 : ℝ) / 3)) ^ ((1 : ℝ) / 8) := by rw [← Real.rpow_mul hxpos.le]; norm_num
          _ ≤ (R : ℝ) ^ ((1 : ℝ) / 8) := Real.rpow_le_rpow (by positivity) hR_lo (by norm_num)
      have hr_R18 : (r : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 8) := by
        have hr_x : (r : ℝ) ≤ x ^ (2 * κ) := (by exact_mod_cast hr_le_F0 : (r : ℝ) ≤ (F₀ : ℝ)).trans hF0_le
        refine hr_x.trans ?_
        calc x ^ (2 * κ) ≤ x ^ ((1 : ℝ) / 24) := Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [κ]; linarith only [hε1])
          _ = (x ^ ((1 : ℝ) / 3)) ^ ((1 : ℝ) / 8) := by rw [← Real.rpow_mul hxpos.le]; norm_num
          _ ≤ (R : ℝ) ^ ((1 : ℝ) / 8) := Real.rpow_le_rpow (by positivity) hR_lo (by norm_num)
      have hqcof_R2 : (q_cof : ℝ) ≤ (R : ℝ) ^ (2 : ℝ) := by
        refine hqcof_hi.trans ?_
        calc 3 * Q ≤ x ^ ((1 : ℝ) / 24) * x ^ ((5 : ℝ) / 8 - ε) := by gcongr
          _ = x ^ ((1 : ℝ) / 24 + ((5 : ℝ) / 8 - ε)) := (Real.rpow_add hxpos _ _).symm
          _ ≤ x ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])
          _ = (x ^ ((1 : ℝ) / 3)) ^ (2 : ℝ) := by rw [← Real.rpow_mul hxpos.le]; norm_num
          _ ≤ (R : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow (by positivity) hR_lo (by norm_num)
      have hUsum := huChar p₁ L R r q_cof ψ hp1 hp1_ge3 hL1 hLR hr2 hqcof1 hR_X0u hlogR hp1_R18 hr_R18 hqcof_R2 hprim
      have hR78 : (R : ℝ) ^ ((7 : ℝ) / 8) ≤ U * x ^ (-(1 : ℝ) / 24) := by
        have hR_le_U : (R : ℝ) ≤ U := by
          have hp1_ge2 : (2 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast (show 2 ≤ p₁ by omega)
          nlinarith only [hRU, hp1_ge2, hR_pos]
        calc (R : ℝ) ^ ((7 : ℝ) / 8)
            = (R : ℝ) * (R : ℝ) ^ (-(1 : ℝ) / 8) := by
                conv_lhs => rw [show (7 : ℝ) / 8 = 1 + (-(1 : ℝ) / 8) by norm_num]
                rw [Real.rpow_add hR_pos, Real.rpow_one]
          _ ≤ U * (x ^ ((1 : ℝ) / 3)) ^ (-(1 : ℝ) / 8) :=
                mul_le_mul hR_le_U (Real.rpow_le_rpow_of_nonpos (by positivity) hR_lo (by norm_num))
                  (by positivity) hU_pos.le
          _ = U * x ^ (-(1 : ℝ) / 24) := by rw [← Real.rpow_mul hxpos.le]; congr 2; ring
      calc ‖∑ u ∈ Ubox.filter (fun u => u.Coprime q_cof), ψ (u : ZMod r)‖ *
            ‖∑ v ∈ Vbox.filter (fun v => v.Coprime q_cof), (α_V v : ℂ) * ψ (v : ZMod r)‖
          ≤ (Cu * (R : ℝ) ^ ((7 : ℝ) / 8)) * (2 * V) :=
              mul_le_mul hUsum hVsum (norm_nonneg _) (by positivity)
        _ ≤ (Cu * (U * x ^ (-(1 : ℝ) / 24))) * (2 * V) := by gcongr
        _ = B_low := by dsimp only [B_low, K]; ring
    have hh0_app := (hS1h0 (R_Q := R_Q) (a := a) hQ1 hK1 hM_pos hF0_ge1 hB_nn hKset2 hCharLow).2
    refine hh0_app.trans ?_
    have h1 : (F₀ : ℝ) * (B_low / K) ^ 2 ≤ x ^ (-κ) := by
      have hBK : B_low / K = 2 * Cu * x ^ (-(1 : ℝ) / 24) := by dsimp only [B_low]; field_simp [hK_pos.ne']
      rw [hBK, mul_pow, mul_pow, ← Real.rpow_natCast (x ^ (-(1 : ℝ) / 24)) 2, ← Real.rpow_mul hxpos.le]
      calc (F₀ : ℝ) * ((2 : ℝ) ^ 2 * Cu ^ 2 * x ^ (-(1 : ℝ) / 24 * ((2 : ℕ) : ℝ)))
          ≤ x ^ (2 * κ) * (x ^ ((1 : ℝ) / 100) * x ^ (-(1 : ℝ) / 12)) := by
            have h4C : (2 : ℝ) ^ 2 * Cu ^ 2 ≤ x ^ ((1 : ℝ) / 100) := by linarith only [hx_Cu]
            have heq : (-(1 : ℝ) / 24) * ((2 : ℕ) : ℝ) = -(1 : ℝ) / 12 := by push_cast; ring
            rw [heq]; gcongr
        _ = x ^ (2 * κ + (1 : ℝ) / 100 + (-(1 : ℝ) / 12)) := by rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
        _ ≤ x ^ (-κ) := Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [κ]; linarith only [hε1])
    have h2 : 1 / (F₀ : ℝ) ≤ 2 * x ^ (-κ) := by
      calc 1 / (F₀ : ℝ) ≤ 1 / (x ^ (2 * κ) / 2) := div_le_div_of_nonneg_left zero_le_one (by positivity) hF0_ge_half
        _ = 2 * x ^ (-2 * κ) := by
            rw [show (-2 : ℝ) * κ = -(2 * κ) by ring, Real.rpow_neg hxpos.le]
            field_simp [(Real.rpow_pos_of_pos hxpos _).ne']
        _ ≤ 2 * x ^ (-κ) := by gcongr; linarith only [hκ_pos]
    have hQd : Q ^ δ ≤ x ^ δ := Real.rpow_le_rpow hQ_pos.le hQ_le_x hδ_pos.le
    have h3 : Q ^ δ * ((F₀ : ℝ) * (B_low / K) ^ 2 + 1 / (F₀ : ℝ) + Q / K) ≤ 6 * x ^ (-(9 * κ / 10)) := by
      calc Q ^ δ * ((F₀ : ℝ) * (B_low / K) ^ 2 + 1 / (F₀ : ℝ) + Q / K)
          ≤ x ^ δ * (x ^ (-κ) + 2 * x ^ (-κ) + x ^ (-κ)) := by gcongr
        _ = 4 * (x ^ δ * x ^ (-κ)) := by ring
        _ = 4 * x ^ (-(9 * κ / 10)) := by rw [← Real.rpow_add hxpos]; congr 2; dsimp only [δ]; ring
        _ ≤ 6 * x ^ (-(9 * κ / 10)) := by gcongr; norm_num
    calc Ch0 * M * (K ^ 2 / Q) * Q ^ δ * ((F₀ : ℝ) * (B_low / K) ^ 2 + 1 / (F₀ : ℝ) + Q / K)
        = Ch0 * (M / Q) * K ^ 2 * (Q ^ δ * ((F₀ : ℝ) * (B_low / K) ^ 2 + 1 / (F₀ : ℝ) + Q / K)) := by ring
      _ ≤ Ch0 * (M / Q) * K ^ 2 * (6 * x ^ (-(9 * κ / 10))) := by gcongr
      _ = (6 * Ch0) * (M / Q) * K ^ 2 * x ^ (-(9 * κ / 10)) := by ring
  -- Bounds on `2 ^ J_H`:
  have h2JH_lo : max 1 (Q / M) * x ^ (2 * κ) ≤ (2 : ℝ) ^ J_H := by
    have h1 : ⌈max 1 (Q / M) * x ^ (2 * κ)⌉₊ ≤ 2 ^ J_H := Nat.le_pow_clog (by decide) _
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have h2JH_hi : (2 : ℝ) ^ J_H ≤ 4 * max 1 (Q / M) * x ^ (2 * κ) := by
    have hY1 : 1 ≤ max 1 (Q / M) * x ^ (2 * κ) :=
      one_le_mul_of_one_le_of_one_le (le_max_left 1 _) (Real.one_le_rpow hx1 (by positivity))
    have hc_pos : 1 ≤ ⌈max 1 (Q / M) * x ^ (2 * κ)⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith only [hY1])).ne'
    have hpow := pow_clog_two_le ⌈max 1 (Q / M) * x ^ (2 * κ)⌉₊ hc_pos
    have hcl : (⌈max 1 (Q / M) * x ^ (2 * κ)⌉₊ : ℝ) ≤ 2 * (max 1 (Q / M) * x ^ (2 * κ)) := by
      have hcl_lt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ max 1 (Q / M) * x ^ (2 * κ) by positivity)
      linarith only [hcl_lt, hY1]
    change (2 : ℝ) ^ (Nat.clog 2 ⌈max 1 (Q / M) * x ^ (2 * κ)⌉₊) ≤ _
    linarith only [hpow, hcl]
  have hT6 : ‖stage1S1OffHnz R_Q Q M Kset α a - stage1S1OffSmoothTrunc R_Q J_H Q M Kset α a‖ ≤
      Ctr * (M / Q) * K ^ 2 * x ^ (-(9 * κ / 10)) := by
    refine (hS1tr hQ1 hM1 hK1 (by linarith only [hQ_le_K, hK_pos]) hKset4).trans ?_
    have hratio : Q / (M * (2 : ℝ) ^ J_H) ≤ x ^ (-2 * κ) := by
      rw [div_le_iff₀ (by positivity)]
      calc Q = (Q / M) * M := (div_mul_cancel₀ Q hM_pos.ne').symm
        _ ≤ max 1 (Q / M) * M := mul_le_mul_of_nonneg_right (le_max_right 1 _) hM_pos.le
        _ = x ^ (-2 * κ) * (M * (max 1 (Q / M) * x ^ (2 * κ))) := by
            rw [show (-2 : ℝ) * κ = -(2 * κ) by ring, Real.rpow_neg hxpos.le]
            field_simp [(Real.rpow_pos_of_pos hxpos _).ne']
        _ ≤ x ^ (-2 * κ) * (M * (2 : ℝ) ^ J_H) := by gcongr
    have hNpow : (Q / (M * (2 : ℝ) ^ J_H)) ^ (N_tr - 1) ≤ x ^ (-(1 : ℝ)) := by
      refine (pow_le_pow_left₀ (by positivity) hratio (N_tr - 1)).trans ?_
      rw [← Real.rpow_natCast _ (N_tr - 1), ← Real.rpow_mul hxpos.le]
      refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
      have hNge : 500 / ε ≤ ((N_tr - 1 : ℕ) : ℝ) := by
        have h1 : ⌈500 / ε⌉₊ + 1 ≤ N_tr - 1 := by
          have := le_max_right 2 (⌈500 / ε⌉₊ + 2); omega
        calc 500 / ε ≤ (⌈500 / ε⌉₊ : ℝ) := Nat.le_ceil _
          _ ≤ ((N_tr - 1 : ℕ) : ℝ) := by exact_mod_cast (show ⌈500 / ε⌉₊ ≤ N_tr - 1 by omega)
      have hmul : 2 * κ * ((N_tr - 1 : ℕ) : ℝ) ≥ 1 := by
        have h2k : 2 * κ = ε / 500 := by dsimp only [κ]; ring
        rw [h2k]
        calc ε / 500 * ((N_tr - 1 : ℕ) : ℝ) ≥ ε / 500 * (500 / ε) := by gcongr
          _ = 1 := by field_simp [hε.ne']
      linarith only [hmul]
    have hrat : (Q / M) * x ^ (-(1 : ℝ)) ≤ x ^ (-(9 * κ / 10)) := by
      calc (Q / M) * x ^ (-(1 : ℝ)) ≤ x ^ ((1 : ℝ) / 4) * x ^ (-(1 : ℝ)) := by gcongr
        _ = x ^ (-(3 : ℝ) / 4) := by rw [← Real.rpow_add hxpos]; norm_num
        _ ≤ x ^ (-(9 * κ / 10)) := Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [κ]; linarith only [hε1])
    calc Ctr * K ^ 2 * (Q / (M * (2 : ℝ) ^ J_H)) ^ (N_tr - 1)
        ≤ Ctr * K ^ 2 * x ^ (-(1 : ℝ)) := by gcongr
      _ = Ctr * (M / Q) * K ^ 2 * ((Q / M) * x ^ (-(1 : ℝ))) := by field_simp [hQ_pos.ne', hM_pos.ne'] <;> ring
      _ ≤ Ctr * (M / Q) * K ^ 2 * x ^ (-(9 * κ / 10)) := by gcongr
  have hT7 : ‖stage1S1OffSmoothTrunc R_Q J_H Q M Kset α a - stage1S1OffSmoothRecip R_Q J_H Q M Kset α a‖ ≤
      (16 * Crc * (a.natAbs : ℝ)) * (M / Q) * K ^ 2 * x ^ (-(9 * κ / 10)) := by
    refine (hS1rc hQ1 hM1 hK1 (by linarith only [hQ_le_K, hK_pos]) hKset4).trans ?_
    have h2JH_4V : (2 : ℝ) ^ J_H ≤ 4 * V := by
      refine h2JH_hi.trans ?_
      have h1 : x ^ (-ε + 5 * κ + 2 * w) ≤ 1 := by
        rw [← Real.rpow_zero x]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [κ, w]; linarith only [hε])
      calc 4 * max 1 (Q / M) * x ^ (2 * κ)
          ≤ 4 * (V * x ^ (-ε + 3 * κ + 2 * w)) * x ^ (2 * κ) := by gcongr
        _ = 4 * V * x ^ (-ε + 5 * κ + 2 * w) := by
            rw [mul_assoc 4, mul_assoc V, ← Real.rpow_add hxpos, ← mul_assoc]; congr 2; ring
        _ ≤ 4 * V * 1 := by gcongr
        _ = 4 * V := mul_one _
    have hrat : V / (U * Q) ≤ x ^ (-(9 * κ / 10)) := by
      calc V / (U * Q) ≤ x ^ ((1 : ℝ) / 4 - ε + κ) / (x ^ ((3 : ℝ) / 8 + κ) * x ^ ((1 : ℝ) / 2 - ε / 4)) :=
            div_le_div₀ (by positivity) hV_hi_x (by positivity) (mul_le_mul hU_lo hQ_lo (by positivity) (by positivity))
        _ = x ^ (-(5 : ℝ) / 8 - 3 * ε / 4) := by
            rw [← Real.rpow_add hxpos, ← Real.rpow_sub hxpos]; congr 1; ring
        _ ≤ x ^ (-(9 * κ / 10)) := Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [κ]; linarith only [hε])
    calc Crc * (a.natAbs : ℝ) * M * K * ((2 : ℝ) ^ J_H) ^ 2 / Q ^ 2
        ≤ Crc * (a.natAbs : ℝ) * M * K * (4 * V) ^ 2 / Q ^ 2 := by gcongr
      _ = (16 * Crc * (a.natAbs : ℝ)) * (M / Q) * K ^ 2 * (V / (U * Q)) := by
          dsimp only [K]; field_simp [hQ_pos.ne', hU_pos.ne', hV_pos.ne'] <;> ring
      _ ≤ (16 * Crc * (a.natAbs : ℝ)) * (M / Q) * K ^ 2 * x ^ (-(9 * κ / 10)) := by gcongr
  have hT8 : ‖stage1S1OffSmoothRecip R_Q J_H Q M Kset α a‖ ≤
      Cst2 * (M / Q) * K ^ 2 * x ^ (-(9 * κ / 10)) := by
    have hUbox_props : ∀ u ∈ Ubox, Odd u ∧ U ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * U ∧ |(fun _ => (1 : ℝ)) u| ≤ 1 := by
      intro u hu
      obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hu
      have hf := Finset.mem_filter.mp hu₀
      have hi := Finset.mem_Icc.mp hf.1
      have hp1_odd : Odd p₁ := hp1.odd_of_ne_two (by omega)
      refine ⟨hp1_odd.mul hf.2.2, ?_, ?_, by norm_num⟩
      · exact hUL.trans (by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hi.1) (Nat.cast_nonneg _))
      · exact le_trans (by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hi.2) (Nat.cast_nonneg _)) hRU
    have hKset_st2 : ∀ k ∈ Kset, Odd k ∧ K ≤ (k : ℝ) ∧ (k : ℝ) ≤ 4 * K ∧ |α k| ≤ 1 :=
      fun k hk => ⟨(hKset k hk).1, (hKset k hk).2.1, (hKset k hk).2.2.1.trans (by linarith only [hK_pos]), (hKset k hk).2.2.2⟩
    have hα_st2 : ∀ k ∈ Kset, α k = ∑ p ∈ Ubox ×ˢ Vbox, if p.1 * p.2 = k then (1 : ℝ) * α_V p.2 else 0 :=
      fun k hk => by simp only [one_mul]; exact hα_eq k hk
    have hRQ_fl : ⌊3 * Q⌋₊ ≤ R_Q := Nat.floor_le_ceil (3 * Q)
    refine (hSt2 hx_st2 hQ_lo hQ_hi hU_lo hU_hi hV_lo hV_hi hM_lo hM_hi hRQ_fl h2JH_hi
      hUbox_props hVbox hKset_st2 hUV_in hα_st2).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx1 (by change -ε / 5 ≤ -(9 * (ε / 1000) / 10); linarith only [hε]))
      (by positivity)
  -- Combine all 8 bounds and take square root!
  have hdisp_tot :
      stage1S1 R_Q R_M Q M Kset α a - 2 * stage1S2 R_Q R_M Q M Kset α a + stage1S3 R_Q R_M Q M Kset α a ≤
      C_sum * (M / Q) * K ^ 2 * x ^ (-(9 * κ / 10)) := by
    refine hdisp_le.trans ?_
    calc _ ≤ (4 * C3) * (M / Q) * K ^ 2 * x ^ (-(9 * κ / 10)) +
            (2 * C2 * (2 * (a.natAbs : ℝ) ^ 3 + (a.natAbs : ℝ) ^ 5)) * (M / Q) * K ^ 2 * x ^ (-(9 * κ / 10)) +
            Cd * (M / Q) * K ^ 2 * x ^ (-(9 * κ / 10)) +
            (10 * (∫ t : ℝ, dispPhi t)) * (M / Q) * K ^ 2 * x ^ (-(9 * κ / 10)) +
            (6 * Ch0) * (M / Q) * K ^ 2 * x ^ (-(9 * κ / 10)) +
            Ctr * (M / Q) * K ^ 2 * x ^ (-(9 * κ / 10)) +
            (16 * Crc * (a.natAbs : ℝ)) * (M / Q) * K ^ 2 * x ^ (-(9 * κ / 10)) +
            Cst2 * (M / Q) * K ^ 2 * x ^ (-(9 * κ / 10)) := by
          exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hT1 hT2) hT3) hT4) hT5) hT6) hT7) hT8
      _ = C_sum * (M / Q) * K ^ 2 * x ^ (-(9 * κ / 10)) := by rw [hCsum_eq]; ring
  have hQcard : (Qset.card : ℝ) ≤ 2 * Q := by
    have hsub : Qset ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := fun q hq =>
      Finset.mem_Icc.mpr ⟨by exact_mod_cast hQ1.trans (hQset q hq).1, Nat.le_floor (hQset q hq).2.1⟩
    calc (Qset.card : ℝ) ≤ ((Finset.Icc 1 ⌊2 * Q⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (⌊2 * Q⌋₊ : ℝ) := by simp
      _ ≤ 2 * Q := Nat.floor_le (by positivity)
  have hMcard : (Mset.card : ℝ) ≤ 2 * M := by
    have hsub : Mset ⊆ Finset.Icc 1 ⌊2 * M⌋₊ := fun m hm =>
      Finset.mem_Icc.mpr ⟨by exact_mod_cast hM1.trans (hMset m hm).1, Nat.le_floor (hMset m hm).2.1⟩
    calc (Mset.card : ℝ) ≤ ((Finset.Icc 1 ⌊2 * M⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (⌊2 * M⌋₊ : ℝ) := by simp
      _ ≤ 2 * M := Nat.floor_le (by positivity)
  have hsq_fin : (bilApDisc Qset Kset Mset α β a) ^ 2 ≤
      (2 * Real.sqrt C_sum * (K * M) * x ^ (-(9 * κ / 20))) ^ 2 := by
    have hrhs : (2 * Real.sqrt C_sum * (K * M) * x ^ (-(9 * κ / 20))) ^ 2 =
        4 * C_sum * (K * M) ^ 2 * x ^ (-(9 * κ / 10)) := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hCsum_pos.le,
        ← Real.rpow_natCast (x ^ (-(9 * κ / 20))) 2, ← Real.rpow_mul hxpos.le]
      have : (-(9 * κ / 20)) * ((2 : ℕ) : ℝ) = -(9 * κ / 10) := by push_cast; ring
      rw [this]; ring
    rw [hrhs]
    refine hcs.trans ?_
    by_cases hqm : (Qset.card : ℝ) * (Mset.card : ℝ) = 0
    · rw [hqm, zero_mul]; positivity
    · have hpos : 0 < (Qset.card : ℝ) * (Mset.card : ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm hqm)
      have hnn : 0 ≤ stage1S1 R_Q R_M Q M Kset α a - 2 * stage1S2 R_Q R_M Q M Kset α a + stage1S3 R_Q R_M Q M Kset α a := by
        nlinarith only [hcs, hpos, sq_nonneg (bilApDisc Qset Kset Mset α β a)]
      calc (Qset.card : ℝ) * (Mset.card : ℝ) *
            (stage1S1 R_Q R_M Q M Kset α a - 2 * stage1S2 R_Q R_M Q M Kset α a + stage1S3 R_Q R_M Q M Kset α a)
          ≤ (2 * Q) * (2 * M) * (C_sum * (M / Q) * K ^ 2 * x ^ (-(9 * κ / 10))) :=
            mul_le_mul (mul_le_mul hQcard hMcard (Nat.cast_nonneg _) (by positivity)) hdisp_tot hnn (by positivity)
        _ = 4 * C_sum * (K * M) ^ 2 * x ^ (-(9 * κ / 10)) := by field_simp [hQ_pos.ne'] <;> ring
  have hdisc_nn : 0 ≤ bilApDisc Qset Kset Mset α β a := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have := Real.sqrt_le_sqrt hsq_fin
  rwa [Real.sqrt_sq hdisc_nn, Real.sqrt_sq (by positivity)] at this

end MaynardPascadi.Part2BoxMain
end
