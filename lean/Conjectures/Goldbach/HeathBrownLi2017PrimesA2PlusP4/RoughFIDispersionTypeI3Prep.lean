import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIDispersionTypeI3Aux

/-!
# Type I Dispersion Closure (Preparation): Level `54/100`, Main Term Lower Bound, and Dyadic Partitions

Provides:
1. `boxRoughCount_typeI_54_full`: full `boxRoughCount` Type I bound up to `D0 = floor(X^(54/100))`.
2. `eventually_boxRoughMainTerm_ge`: `X^(3/4) / (log X)^(1/4) <= boxRoughMainTerm X z0`.
3. `sum_annulusBoxIntegral_eq_boxDensityUnit` and `boxRoughCount_dyadic_partition`: exact dyadic
   partitions over powers of 2.
-/

open scoped BigOperators Classical
open MeasureTheory

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

section Level54Full

/-- Non-coprime tail between full `boxRoughCount` and `copRoughCount` over `oddSqfModuli D`,
splitting `d <= boxK X` (where `rho(d/g)` is absorbed into `(boxK/g) * rho(d/g)/(d/g)`)
and `boxK X < d <= D` (where the quotient `m = n / d <= X / boxK X` is bounded via
`noncoprime_sqf_quotient_count_le`). -/
lemma boxRoughCount_sub_copRoughCount_tail_sharp_le {X z₀ D : ℕ} {Cd : ℝ}
    (hX : 100000 ≤ X) (hz₀ : 3 ≤ z₀) (hD : 1 ≤ D) (hCd_pos : 0 < Cd)
    (hdiv : ∀ n : ℕ, 1 ≤ n → ((Nat.divisors n).card : ℝ) ≤ Cd * (n : ℝ) ^ ((1 : ℝ) / 20)) :
    (∑ d ∈ oddSqfModuli D,
      |(((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughCount X z₀ n : ℕ) : ℝ) -
          ((rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀) -
        ((copRoughCount X z₀ d : ℝ) -
          ((rho d : ℝ) / (d : ℝ)) * (boxK X : ℝ) *
            (((boxRoughs X z₀).filter (fun b => Nat.Coprime b d)).card : ℝ))|) ≤
      136 * (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 *
        (Real.log (z₀ : ℝ) + 3) / (z₀ : ℝ) +
      8 * Cd * (36 * (boxK X : ℝ) * (Real.log ((X / boxK X : ℕ) : ℝ) + 2) + 9 * ((X / boxK X : ℕ) : ℝ)) *
        (boxP2 X : ℝ) / ((z₀ : ℝ) ^ ((9 : ℝ) / 20)) := by
  have hK1 : 1 ≤ boxK X := by unfold boxK; have : 100 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by omega); omega
  have hR1 : 1 ≤ X / boxK X := (Nat.le_div_iff_mul_le hK1).mpr (by
    unfold boxK; have : Nat.sqrt X ≤ X := Nat.sqrt_le_self X; omega)
  have hz₀_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 0 < z₀)
  have hlogD_nn : 0 ≤ Real.log (D : ℝ) + 1 := by
    have := Real.log_nonneg (by exact_mod_cast hD : (1 : ℝ) ≤ (D : ℝ)); linarith
  have hlogz_nn : 0 ≤ Real.log (z₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z₀))
  -- Step 1: Per-`d` split into main-term part + count part (`d <= boxK` vs `boxK < d`)
  have hper_d : ∀ d ∈ oddSqfModuli D,
      |(((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughCount X z₀ n : ℕ) : ℝ) -
          ((rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀) -
        ((copRoughCount X z₀ d : ℝ) -
          ((rho d : ℝ) / (d : ℝ)) * (boxK X : ℝ) *
            (((boxRoughs X z₀).filter (fun b => Nat.Coprime b d)).card : ℝ))| ≤
      (∑ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d), (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)) +
      (if d ≤ boxK X then
        ∑ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d),
          2 * ((boxK X / Nat.gcd b d : ℕ) : ℝ) * (rho (d / Nat.gcd b d) : ℝ) / ((d / Nat.gcd b d : ℕ) : ℝ)
       else
        ∑ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d), (countEvenCong (b ^ 2) d (boxK X) : ℝ)) := by
    intro d hd
    have hd' := mem_oddSqfModuli_iff3.mp hd
    have hd_pos : 0 < d := by omega
    rw [sum_boxRoughCount_dvd_eq X z₀ d]
    unfold copRoughCount boxRoughMainTerm
    have hsplit_cnt : (∑ b ∈ boxRoughs X z₀, countEvenCong (b ^ 2) d (boxK X)) =
        (∑ b ∈ (boxRoughs X z₀).filter (fun b => Nat.Coprime b d), countEvenCong (b ^ 2) d (boxK X)) +
        (∑ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d), countEvenCong (b ^ 2) d (boxK X)) :=
      (Finset.sum_filter_add_sum_filter_not (boxRoughs X z₀) (fun b => Nat.Coprime b d) _).symm
    have hsplit_card : (boxRoughs X z₀).card =
        ((boxRoughs X z₀).filter (fun b => Nat.Coprime b d)).card +
        ((boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d)).card := by
      have h1 := Finset.sum_filter_add_sum_filter_not (boxRoughs X z₀) (fun b => Nat.Coprime b d) (fun _ => (1 : ℕ))
      simpa [Finset.sum_const] using h1.symm
    have hdiff_eq :
        (((∑ b ∈ boxRoughs X z₀, countEvenCong (b ^ 2) d (boxK X) : ℕ) : ℝ) -
          ((rho d : ℝ) / (d : ℝ)) * ((boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ))) -
        (((∑ b ∈ (boxRoughs X z₀).filter (fun b => Nat.Coprime b d),
            countEvenCong (b ^ 2) d (boxK X) : ℕ) : ℝ) -
          ((rho d : ℝ) / (d : ℝ)) * (boxK X : ℝ) *
            (((boxRoughs X z₀).filter (fun b => Nat.Coprime b d)).card : ℝ)) =
        (∑ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d), (countEvenCong (b ^ 2) d (boxK X) : ℝ)) -
        (∑ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d), (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)) := by
      rw [hsplit_cnt, hsplit_card, Nat.cast_add, Nat.cast_add, Finset.sum_const, nsmul_eq_mul]
      simp_rw [Nat.cast_sum]; ring
    rw [hdiff_eq]
    have hA_nn : 0 ≤ ∑ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d),
        (countEvenCong (b ^ 2) d (boxK X) : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hB_nn : 0 ≤ ∑ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d),
        (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    have habs : |(∑ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d), (countEvenCong (b ^ 2) d (boxK X) : ℝ)) -
        (∑ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d), (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ))| ≤
        (∑ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d), (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)) +
        (∑ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d), (countEvenCong (b ^ 2) d (boxK X) : ℝ)) := by
      rw [abs_le]; constructor <;> linarith
    refine habs.trans ?_
    by_cases hdK : d ≤ boxK X
    · rw [ite_eq_left hdK]
      refine add_le_add le_rfl (Finset.sum_le_sum fun b _ => ?_)
      have hcnt := countEvenCong_sq_bound_of_gcd (b := b) (d := d) (M := boxK X) hd_pos hd'.2.2.1 hd'.2.2.2
      dsimp only at hcnt
      have hdiv_le : d / Nat.gcd b d ≤ boxK X / Nat.gcd b d := Nat.div_le_div_right hdK
      have hdg_pos : 0 < d / Nat.gcd b d :=
        Nat.div_pos (Nat.le_of_dvd hd_pos (Nat.gcd_dvd_right b d)) (Nat.gcd_pos_of_pos_right b hd_pos)
      have hrho_le : (rho (d / Nat.gcd b d) : ℝ) ≤
          ((boxK X / Nat.gcd b d : ℕ) : ℝ) * (rho (d / Nat.gcd b d) : ℝ) / ((d / Nat.gcd b d : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hdg_pos), mul_comm]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdiv_le) (Nat.cast_nonneg _)
      have hmul2 : 2 * ((boxK X / Nat.gcd b d : ℕ) : ℝ) * (rho (d / Nat.gcd b d) : ℝ) / ((d / Nat.gcd b d : ℕ) : ℝ) =
          ((boxK X / Nat.gcd b d : ℕ) : ℝ) * (rho (d / Nat.gcd b d) : ℝ) / ((d / Nat.gcd b d : ℕ) : ℝ) +
          ((boxK X / Nat.gcd b d : ℕ) : ℝ) * (rho (d / Nat.gcd b d) : ℝ) / ((d / Nat.gcd b d : ℕ) : ℝ) := by ring
      linarith
    · rw [ite_eq_right hdK]
  -- Helper: count of `b ∈ boxRoughs X z₀` divisible by `g`
  have hcard_dvd_P2 : ∀ g : ℕ, 0 < g →
      (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ) ≤ (boxP2 X : ℝ) / (g : ℝ) := by
    intro g hg
    have hsub : (boxRoughs X z₀).filter (fun b => g ∣ b) ⊆
        (Finset.Icc 1 (boxP2 X / g)).image (fun m => g * m) := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hbR, ⟨m, rfl⟩⟩
      have hb' := mem_boxRoughs_iff.mp hbR
      have hbI := Finset.mem_Icc.mp hb'.1
      have hm1 : 1 ≤ m := by
        by_contra h0; push Not at h0; interval_cases m; simp at hbI
        have := (box_params_ge hX).1; omega
      exact Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, (Nat.le_div_iff_mul_le hg).mpr (by linarith [hbI.2])⟩, rfl⟩
    have hcard : ((boxRoughs X z₀).filter (fun b => g ∣ b)).card ≤ boxP2 X / g := by
      calc _ ≤ ((Finset.Icc 1 (boxP2 X / g)).image (fun m => g * m)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (boxP2 X / g)).card := Finset.card_image_le
        _ = boxP2 X / g := by rw [Nat.card_Icc]; exact Nat.add_sub_cancel _ 1
    have hdiv : ((boxP2 X / g : ℕ) : ℝ) ≤ (boxP2 X : ℝ) / (g : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hg)]; exact_mod_cast Nat.div_mul_le_self (boxP2 X) g
    exact (by exact_mod_cast hcard : (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ) ≤ _).trans hdiv
  -- Step 2: Bound the main-term + `d <= boxK` sum via `g = Nat.gcd b d >= z₀`
  have hpart1 :
      (∑ d ∈ oddSqfModuli D,
        ((∑ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d), (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)) +
         if d ≤ boxK X then
           ∑ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d),
             2 * ((boxK X / Nat.gcd b d : ℕ) : ℝ) * (rho (d / Nat.gcd b d) : ℝ) / ((d / Nat.gcd b d : ℕ) : ℝ)
         else 0)) ≤
      136 * (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 *
        (Real.log (z₀ : ℝ) + 3) / (z₀ : ℝ) := by
    have hgroup_d : ∀ d ∈ oddSqfModuli D,
        ((∑ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d), (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)) +
         if d ≤ boxK X then
           ∑ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d),
             2 * ((boxK X / Nat.gcd b d : ℕ) : ℝ) * (rho (d / Nat.gcd b d) : ℝ) / ((d / Nat.gcd b d : ℕ) : ℝ)
         else 0) ≤
        ∑ g ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g ∧ g ∣ d),
          (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ) *
            ((boxK X : ℝ) * (rho d : ℝ) / (d : ℝ) +
              2 * ((boxK X / g : ℕ) : ℝ) * (rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ)) := by
      intro d hd
      have hd' := mem_oddSqfModuli_iff3.mp hd
      have hd_pos : 0 < d := by omega
      have hite_le : (if d ≤ boxK X then
          ∑ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d),
            2 * ((boxK X / Nat.gcd b d : ℕ) : ℝ) * (rho (d / Nat.gcd b d) : ℝ) / ((d / Nat.gcd b d : ℕ) : ℝ)
          else 0) ≤
          ∑ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d),
            2 * ((boxK X / Nat.gcd b d : ℕ) : ℝ) * (rho (d / Nat.gcd b d) : ℝ) / ((d / Nat.gcd b d : ℕ) : ℝ) := by
        split_ifs
        · exact le_rfl
        · exact Finset.sum_nonneg fun _ _ => by positivity
      have hcomb :
          (∑ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d), (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)) +
          (∑ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d),
            2 * ((boxK X / Nat.gcd b d : ℕ) : ℝ) * (rho (d / Nat.gcd b d) : ℝ) / ((d / Nat.gcd b d : ℕ) : ℝ)) =
          ∑ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d),
            ((boxK X : ℝ) * (rho d : ℝ) / (d : ℝ) +
              2 * ((boxK X / Nat.gcd b d : ℕ) : ℝ) * (rho (d / Nat.gcd b d) : ℝ) / ((d / Nat.gcd b d : ℕ) : ℝ)) :=
        (Finset.sum_add_distrib).symm
      have hmap : ∀ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d),
          Nat.gcd b d ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g ∧ g ∣ d) := by
        intro b hb
        simp only [Finset.mem_filter] at hb ⊢
        have hb' := mem_boxRoughs_iff.mp hb.1
        have hg_ne1 : Nat.gcd b d ≠ 1 := fun h => hb.2 (Nat.coprime_iff_gcd_eq_one.mpr h)
        have hg_pos : 0 < Nat.gcd b d := Nat.gcd_pos_of_pos_right b hd_pos
        have hg_dvd_b : Nat.gcd b d ∣ b := Nat.gcd_dvd_left b d
        have hg_dvd_d : Nat.gcd b d ∣ d := Nat.gcd_dvd_right b d
        have hmf_pr : Nat.Prime (Nat.gcd b d).minFac := Nat.minFac_prime hg_ne1
        have hmf_ge : z₀ ≤ (Nat.gcd b d).minFac := by
          by_contra hlt; exact hb'.2 _ hmf_pr (by omega) ((Nat.minFac_dvd _).trans hg_dvd_b)
        have hg_ge : z₀ ≤ Nat.gcd b d := le_trans hmf_ge (Nat.minFac_le hg_pos)
        have hg_le : Nat.gcd b d ≤ D := (Nat.le_of_dvd hd_pos hg_dvd_d).trans hd'.2.1
        have hg_odd : Odd (Nat.gcd b d) := by
          rcases hg_dvd_d with ⟨m, hm⟩; rw [hm] at hd'; exact (Nat.odd_mul.mp hd'.2.2.1).1
        have hg_sqf : Squarefree (Nat.gcd b d) := hd'.2.2.2.squarefree_of_dvd hg_dvd_d
        exact ⟨mem_oddSqfModuli_iff3.mpr ⟨hg_pos, hg_le, hg_odd, hg_sqf⟩, hg_ge, hg_dvd_d⟩
      refine (add_le_add le_rfl hite_le).trans ?_
      rw [hcomb, ← Finset.sum_fiberwise_of_maps_to hmap]
      refine Finset.sum_le_sum fun g _ => ?_
      have hsub : ((boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d)).filter (fun b => Nat.gcd b d = g) ⊆
          (boxRoughs X z₀).filter (fun b => g ∣ b) := by
        intro b hb; simp only [Finset.mem_filter] at hb ⊢; exact ⟨hb.1.1, hb.2 ▸ Nat.gcd_dvd_left b d⟩
      calc ∑ b ∈ ((boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d)).filter (fun b => Nat.gcd b d = g), _
          = ∑ _b ∈ ((boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d)).filter (fun b => Nat.gcd b d = g),
              ((boxK X : ℝ) * (rho d : ℝ) / (d : ℝ) +
                2 * ((boxK X / g : ℕ) : ℝ) * (rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ)) :=
            Finset.sum_congr rfl fun b hb => by rw [(Finset.mem_filter.mp hb).2]
        _ ≤ ∑ _b ∈ (boxRoughs X z₀).filter (fun b => g ∣ b),
              ((boxK X : ℝ) * (rho d : ℝ) / (d : ℝ) +
                2 * ((boxK X / g : ℕ) : ℝ) * (rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hswap :
        (∑ d ∈ oddSqfModuli D, ∑ g ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g ∧ g ∣ d),
          (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ) *
            ((boxK X : ℝ) * (rho d : ℝ) / (d : ℝ) +
              2 * ((boxK X / g : ℕ) : ℝ) * (rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ))) ≤
        ∑ g ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g),
          ((boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2) *
            ((rho g : ℝ) / (g : ℝ) ^ 2 + 2 / (g : ℝ) ^ 2) := by
      have hrew : ∀ d ∈ oddSqfModuli D,
          (∑ g ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g ∧ g ∣ d),
            (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ) *
              ((boxK X : ℝ) * (rho d : ℝ) / (d : ℝ) +
                2 * ((boxK X / g : ℕ) : ℝ) * (rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ))) =
          ∑ g ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g),
            if g ∣ d then
              (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ) *
                ((boxK X : ℝ) * (rho d : ℝ) / (d : ℝ) +
                  2 * ((boxK X / g : ℕ) : ℝ) * (rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ))
            else 0 := by
        intro d _; rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext g; simp only [Finset.mem_filter]; tauto) fun _ _ => rfl
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
      refine Finset.sum_le_sum fun g hg => ?_
      rcases Finset.mem_filter.mp hg with ⟨hg_odd, _⟩
      have hg' := mem_oddSqfModuli_iff3.mp hg_odd
      have hg_pos : 0 < g := by omega
      have hg_posR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      have hinj : (oddSqfModuli D).filter (fun d => g ∣ d) ⊆
          (oddSqfModuli (D / g)).image (fun m => g * m) := by
        intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hd_odd, ⟨m, rfl⟩⟩
        have hd' := mem_oddSqfModuli_iff3.mp hd_odd
        have hm1 : 1 ≤ m := by by_contra h; push Not at h; interval_cases m; simp at hd'
        exact Finset.mem_image.mpr ⟨m, mem_oddSqfModuli_iff3.mpr ⟨hm1,
          (Nat.le_div_iff_mul_le hg_pos).mpr (by linarith [hd'.2.1]),
          (Nat.odd_mul.mp hd'.2.2.1).2, hd'.2.2.2.squarefree_of_dvd ⟨g, by ring⟩⟩, rfl⟩
      have hinner :
          (∑ d ∈ (oddSqfModuli D).filter (fun d => g ∣ d),
            ((boxK X : ℝ) * (rho d : ℝ) / (d : ℝ) +
              2 * ((boxK X / g : ℕ) : ℝ) * (rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ))) ≤
          (boxK X : ℝ) * ((rho g : ℝ) / (g : ℝ) + 2 / (g : ℝ)) * (Real.log (D : ℝ) + 1) ^ 2 := by
        have hDg : 1 ≤ D / g := (Nat.le_div_iff_mul_le hg_pos).mpr (by linarith [hg'.2.1])
        have hlog_le : Real.log ((D / g : ℕ) : ℝ) + 1 ≤ Real.log (D : ℝ) + 1 := by
          have hpos : (0 : ℝ) < ((D / g : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < D / g)
          have hle : ((D / g : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.div_le_self D g
          linarith [Real.log_le_log hpos hle]
        have hlog_Dg_nn : 0 ≤ Real.log ((D / g : ℕ) : ℝ) + 1 := by
          have h1 : (1 : ℝ) ≤ ((D / g : ℕ) : ℝ) := by exact_mod_cast hDg
          linarith [Real.log_nonneg h1]
        have hs_rho : (∑ m ∈ oddSqfModuli (D / g), (rho m : ℝ) / (m : ℝ)) ≤ (Real.log (D : ℝ) + 1) ^ 2 :=
          (sum_rho_div_oddSqf_le hDg).trans (pow_le_pow_left₀ hlog_Dg_nn hlog_le 2)
        calc _ ≤ ∑ d ∈ (oddSqfModuli D).filter (fun d => g ∣ d),
                  ((boxK X : ℝ) * ((rho g : ℝ) / (g : ℝ) + 2 / (g : ℝ)) *
                    ((rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ))) := by
                refine Finset.sum_le_sum fun d hd => ?_
                rcases Finset.mem_filter.mp hd with ⟨hd_odd, ⟨m, rfl⟩⟩
                have hd' := mem_oddSqfModuli_iff3.mp hd_odd
                rw [Nat.mul_div_cancel_left m hg_pos]
                have hcop : Nat.Coprime g m := Nat.coprime_of_squarefree_mul hd'.2.2.2
                have hrho_mul : rho (g * m) = rho g * rho m := rho_mul_of_coprime hcop
                have hKg : ((boxK X / g : ℕ) : ℝ) ≤ (boxK X : ℝ) / (g : ℝ) := by
                  rw [le_div_iff₀ hg_posR]; exact_mod_cast Nat.div_mul_le_self (boxK X) g
                have ht1 : (boxK X : ℝ) * (rho (g * m) : ℝ) / ((g * m : ℕ) : ℝ) =
                    (boxK X : ℝ) * ((rho g : ℝ) / (g : ℝ)) * ((rho m : ℝ) / (m : ℝ)) := by
                  rw [hrho_mul, Nat.cast_mul, Nat.cast_mul]; ring
                have ht2 : 2 * ((boxK X / g : ℕ) : ℝ) * (rho m : ℝ) / (m : ℝ) ≤
                    (boxK X : ℝ) * (2 / (g : ℝ)) * ((rho m : ℝ) / (m : ℝ)) := by
                  have := mul_le_mul_of_nonneg_right hKg (show 0 ≤ 2 * ((rho m : ℝ) / (m : ℝ)) by positivity)
                  linarith [show 2 * ((boxK X / g : ℕ) : ℝ) * (rho m : ℝ) / (m : ℝ) =
                    ((boxK X / g : ℕ) : ℝ) * (2 * ((rho m : ℝ) / (m : ℝ))) by ring,
                    show (boxK X : ℝ) * (2 / (g : ℝ)) * ((rho m : ℝ) / (m : ℝ)) =
                    ((boxK X : ℝ) / (g : ℝ)) * (2 * ((rho m : ℝ) / (m : ℝ))) by ring]
                linarith
          _ ≤ ∑ d ∈ (oddSqfModuli (D / g)).image (fun m => g * m),
                ((boxK X : ℝ) * ((rho g : ℝ) / (g : ℝ) + 2 / (g : ℝ)) *
                  ((rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ))) :=
              Finset.sum_le_sum_of_subset_of_nonneg hinj fun _ _ _ => by positivity
          _ = (boxK X : ℝ) * ((rho g : ℝ) / (g : ℝ) + 2 / (g : ℝ)) *
                ∑ m ∈ oddSqfModuli (D / g), (rho m : ℝ) / (m : ℝ) := by
              rw [Finset.sum_image (fun m₁ _ m₂ _ h => Nat.eq_of_mul_eq_mul_left hg_pos h), ← Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun m _ => by rw [Nat.mul_div_cancel_left m hg_pos]
          _ ≤ (boxK X : ℝ) * ((rho g : ℝ) / (g : ℝ) + 2 / (g : ℝ)) * (Real.log (D : ℝ) + 1) ^ 2 :=
              mul_le_mul_of_nonneg_left hs_rho (by positivity)
      calc _ ≤ ((boxP2 X : ℝ) / (g : ℝ)) *
                ((boxK X : ℝ) * ((rho g : ℝ) / (g : ℝ) + 2 / (g : ℝ)) * (Real.log (D : ℝ) + 1) ^ 2) :=
              mul_le_mul (hcard_dvd_P2 g hg_pos) hinner (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = ((boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2) *
              ((rho g : ℝ) / (g : ℝ) ^ 2 + 2 / (g : ℝ) ^ 2) := by ring
    have htail_g :
        (∑ g ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g),
          ((rho g : ℝ) / (g : ℝ) ^ 2 + 2 / (g : ℝ) ^ 2)) ≤
        136 * (Real.log (z₀ : ℝ) + 3) / (z₀ : ℝ) := by
      rw [Finset.sum_add_distrib]
      have h1 : (∑ g ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g), (rho g : ℝ) / (g : ℝ) ^ 2) ≤
          64 * (Real.log (z₀ : ℝ) + 3) / (z₀ : ℝ) := sum_rho_div_sq_tail_le (by omega)
      have h2 : (∑ g ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g), (2 : ℝ) / (g : ℝ) ^ 2) ≤ 4 / (z₀ : ℝ) := by
        have hrew : ∀ g : ℕ, (2 : ℝ) / (g : ℝ) ^ 2 = 2 * ((1 : ℝ) / (g : ℝ) ^ 2) := fun g => by ring
        simp_rw [hrew, ← Finset.mul_sum]
        have hsub : (oddSqfModuli D).filter (fun g => z₀ ≤ g) ⊆ Finset.Icc z₀ D := fun g hg =>
          Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hg).2, (mem_oddSqfModuli_iff3.mp (Finset.mem_filter.mp hg).1).2.1⟩
        have hs : (∑ g ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g), (1 : ℝ) / (g : ℝ) ^ 2) ≤ 2 / (z₀ : ℝ) :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (sum_inv_sq_Icc_le (by omega))
        have hs2 := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2)
        linarith only [hs2, show 2 * (2 / (z₀ : ℝ)) = 4 / (z₀ : ℝ) by ring]
      have h4le : 4 / (z₀ : ℝ) ≤ 72 * (Real.log (z₀ : ℝ) + 3) / (z₀ : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hz₀_pos.le
      linarith only [h1, h2, h4le,
        show 64 * (Real.log (z₀ : ℝ) + 3) / (z₀ : ℝ) + 72 * (Real.log (z₀ : ℝ) + 3) / (z₀ : ℝ) =
          136 * (Real.log (z₀ : ℝ) + 3) / (z₀ : ℝ) by ring]
    calc _ ≤ _ := (Finset.sum_le_sum hgroup_d).trans hswap
      _ = ((boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2) *
            ∑ g ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g), ((rho g : ℝ) / (g : ℝ) ^ 2 + 2 / (g : ℝ) ^ 2) := by
          rw [← Finset.mul_sum]
      _ ≤ ((boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2) *
            (136 * (Real.log (z₀ : ℝ) + 3) / (z₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left htail_g (by positivity)
      _ = 136 * (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 *
            (Real.log (z₀ : ℝ) + 3) / (z₀ : ℝ) := by ring
  -- Step 3: Bound the `boxK X < d <= D` count via `noncoprime_sqf_quotient_count_le` at `R = X / boxK X`
  have hpart2 :
      (∑ d ∈ oddSqfModuli D,
        if ¬ d ≤ boxK X then
          ∑ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d), (countEvenCong (b ^ 2) d (boxK X) : ℝ)
        else 0) ≤
      8 * Cd * (36 * (boxK X : ℝ) * (Real.log ((X / boxK X : ℕ) : ℝ) + 2) + 9 * ((X / boxK X : ℕ) : ℝ)) *
        (boxP2 X : ℝ) / ((z₀ : ℝ) ^ ((9 : ℝ) / 20)) := by
    have hnat :
        (∑ d ∈ (oddSqfModuli D).filter (fun d => ¬ d ≤ boxK X),
          ∑ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d), countEvenCong (b ^ 2) d (boxK X)) ≤
        ∑ kb ∈ (Finset.Icc (1 : ℕ) (boxK X) ×ˢ boxRoughs X z₀).filter (fun kb => ¬ Nat.Coprime (2 * kb.1) kb.2),
          ((Finset.Icc (1 : ℕ) (X / boxK X)).filter (fun m =>
            m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4 ∧
            ((2 * kb.1) ^ 2 + kb.2 ^ 4) / m ∈ oddSqfModuli D)).card := by
      have hexp : ∀ d ∈ (oddSqfModuli D).filter (fun d => ¬ d ≤ boxK X),
          (∑ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d), countEvenCong (b ^ 2) d (boxK X)) =
          ∑ kb ∈ (Finset.Icc (1 : ℕ) (boxK X) ×ˢ boxRoughs X z₀).filter (fun kb => ¬ Nat.Coprime (2 * kb.1) kb.2),
            if d ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4 ∧ ¬ Nat.Coprime kb.2 d then 1 else 0 := by
        intro d hd
        have hd' := mem_oddSqfModuli_iff3.mp (Finset.mem_filter.mp hd).1
        have hrew : ∀ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d),
            countEvenCong (b ^ 2) d (boxK X) =
            ∑ k ∈ Finset.Icc (1 : ℕ) (boxK X), if d ∣ (2 * k) ^ 2 + b ^ 4 then 1 else 0 := by
          intro b _; unfold countEvenCong
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hpow : (b ^ 2) ^ 2 = b ^ 4 := by ring
          rw [hpow]
        rw [Finset.sum_congr rfl hrew, Finset.sum_filter]
        symm
        rw [Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b hbR => ?_
        by_cases hnc : ¬ Nat.Coprime b d
        · rw [ite_eq_left hnc]
          refine Finset.sum_congr rfl fun k hkI => ?_
          by_cases hdvd : d ∣ (2 * k) ^ 2 + b ^ 4
          · have hnc2 : ¬ Nat.Coprime (2 * k) b := by
              intro hcop
              have hg_ne1 : Nat.gcd b d ≠ 1 := fun h => hnc (Nat.coprime_iff_gcd_eq_one.mpr h)
              have hmf_pr : Nat.Prime (Nat.gcd b d).minFac := Nat.minFac_prime hg_ne1
              have hmf_b : (Nat.gcd b d).minFac ∣ b := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left b d)
              have hmf_d : (Nat.gcd b d).minFac ∣ d := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right b d)
              have hmf_sum : (Nat.gcd b d).minFac ∣ (2 * k) ^ 2 + b ^ 4 := hmf_d.trans hdvd
              have hmf_2k2 : (Nat.gcd b d).minFac ∣ (2 * k) ^ 2 := by
                have h1 : (Nat.gcd b d).minFac ∣ b ^ 4 := dvd_pow hmf_b (by norm_num)
                have := Nat.dvd_sub hmf_sum h1; simpa using this
              have hmf_2k : (Nat.gcd b d).minFac ∣ 2 * k := hmf_pr.dvd_of_dvd_pow hmf_2k2
              exact hmf_pr.ne_one (Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hmf_2k hmf_b))
            rw [ite_eq_left hnc2, ite_eq_left ⟨hdvd, hnc⟩, ite_eq_left hdvd]
          · rw [ite_eq_right hdvd]
            by_cases h1 : ¬ Nat.Coprime (2 * k) b
            · rw [ite_eq_left h1, ite_eq_right (fun h => hdvd h.1)]
            · rw [ite_eq_right h1]
        · rw [ite_eq_right hnc]
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases h1 : ¬ Nat.Coprime (2 * k) b
          · rw [ite_eq_left h1, ite_eq_right (fun h => hnc h.2)]
          · rw [ite_eq_right h1]
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      refine Finset.sum_le_sum fun kb hkb => ?_
      rcases Finset.mem_filter.mp hkb with ⟨hkbP, _⟩
      rcases Finset.mem_product.mp hkbP with ⟨hkI, hbR⟩
      have hbnd := box_pair_bounds_and_odd hX hz₀ hkI hbR
      rw [← Finset.card_filter]
      refine Finset.card_le_card_of_injOn (fun d => ((2 * kb.1) ^ 2 + kb.2 ^ 4) / d) ?_ ?_
      · intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hdF, hdvd, _⟩
        rcases Finset.mem_filter.mp hdF with ⟨hdOdd, hnotle⟩
        have hd_gt : boxK X < d := by omega
        have hd_pos : 0 < d := by omega
        set n := (2 * kb.1) ^ 2 + kb.2 ^ 4
        set m := n / d
        have hdm : m * d = n := Nat.div_mul_cancel hdvd
        have hm1 : 1 ≤ m := by by_contra h0; push Not at h0; interval_cases m; simp at hdm; omega
        have hm_le : m ≤ X / boxK X :=
          (Nat.le_div_iff_mul_le hK1).mpr (by calc m * boxK X ≤ m * d := Nat.mul_le_mul_left m (by omega)
            _ = n := hdm
            _ ≤ X := hbnd.2.1)
        have hndivm : n / m = d := by rw [← hdm, Nat.mul_div_cancel_left d (by omega : 0 < m)]
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hm_le⟩, ⟨d, hdm.symm⟩, ?_⟩)
        change n / m ∈ oddSqfModuli D
        rw [hndivm]; exact hdOdd
      · intro d₁ hd₁ d₂ hd₂ heq
        have hdvd1 : d₁ ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4 := (Finset.mem_filter.mp hd₁).2.1
        have hdvd2 : d₂ ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4 := (Finset.mem_filter.mp hd₂).2.1
        have h1 : (((2 * kb.1) ^ 2 + kb.2 ^ 4) / d₁) * d₁ = (2 * kb.1) ^ 2 + kb.2 ^ 4 := Nat.div_mul_cancel hdvd1
        have h2 : (((2 * kb.1) ^ 2 + kb.2 ^ 4) / d₂) * d₂ = (2 * kb.1) ^ 2 + kb.2 ^ 4 := Nat.div_mul_cancel hdvd2
        have hq_pos : 0 < ((2 * kb.1) ^ 2 + kb.2 ^ 4) / d₁ := by
          by_contra h0; push Not at h0; interval_cases (((2 * kb.1) ^ 2 + kb.2 ^ 4) / d₁); simp at h1; omega
        dsimp only at heq; rw [← heq] at h2
        exact Nat.eq_of_mul_eq_mul_left hq_pos (h1.trans h2.symm)
    have hrew_R : (∑ d ∈ oddSqfModuli D,
          if ¬ d ≤ boxK X then
            ∑ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d), (countEvenCong (b ^ 2) d (boxK X) : ℝ)
          else 0) =
        ((∑ d ∈ (oddSqfModuli D).filter (fun d => ¬ d ≤ boxK X),
          ∑ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d), countEvenCong (b ^ 2) d (boxK X) : ℕ) : ℝ) := by
      rw [← Finset.sum_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun _ _ => (Nat.cast_sum _ _).symm
    rw [hrew_R]
    exact (by exact_mod_cast hnat : _ ≤ ∑ kb ∈ _, _).trans
      (noncoprime_sqf_quotient_count_le hX hz₀ hR1 hCd_pos hdiv)
  -- Combine Step 1, Step 2, Step 3
  have hsplit_ite : ∀ d ∈ oddSqfModuli D,
      (if d ≤ boxK X then
        ∑ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d),
          2 * ((boxK X / Nat.gcd b d : ℕ) : ℝ) * (rho (d / Nat.gcd b d) : ℝ) / ((d / Nat.gcd b d : ℕ) : ℝ)
       else
        ∑ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d), (countEvenCong (b ^ 2) d (boxK X) : ℝ)) =
      (if d ≤ boxK X then
        ∑ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d),
          2 * ((boxK X / Nat.gcd b d : ℕ) : ℝ) * (rho (d / Nat.gcd b d) : ℝ) / ((d / Nat.gcd b d : ℕ) : ℝ)
       else 0) +
      (if ¬ d ≤ boxK X then
        ∑ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d), (countEvenCong (b ^ 2) d (boxK X) : ℝ)
       else 0) := by
    intro d _; by_cases h : d ≤ boxK X
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (not_not.mpr h), add_zero]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_left h, zero_add]
  have hsum_all : (∑ d ∈ oddSqfModuli D,
        |(((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughCount X z₀ n : ℕ) : ℝ) -
            ((rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀) -
          ((copRoughCount X z₀ d : ℝ) -
            ((rho d : ℝ) / (d : ℝ)) * (boxK X : ℝ) *
              (((boxRoughs X z₀).filter (fun b => Nat.Coprime b d)).card : ℝ))|) ≤
      (∑ d ∈ oddSqfModuli D,
        ((∑ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d), (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)) +
         if d ≤ boxK X then
           ∑ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d),
             2 * ((boxK X / Nat.gcd b d : ℕ) : ℝ) * (rho (d / Nat.gcd b d) : ℝ) / ((d / Nat.gcd b d : ℕ) : ℝ)
         else 0)) +
      (∑ d ∈ oddSqfModuli D,
        if ¬ d ≤ boxK X then
          ∑ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d), (countEvenCong (b ^ 2) d (boxK X) : ℝ)
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d hd => ?_
    have h1 := hper_d d hd
    rw [hsplit_ite d hd] at h1; linarith
  exact hsum_all.trans (add_le_add hpart1 hpart2)

/-- Full Type I remainder bound for `boxRoughCount X z₀` up to `D₀ = floor(X^(54/100))`:
bounded by `X^(3/4) / (log X)^10` for all sufficiently large `X`. -/
theorem boxRoughCount_typeI_54_full :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
      let D₀ := Nat.floor ((X : ℝ) ^ ((54 : ℝ) / 100))
      1 ≤ D₀ ∧
      (∑ d ∈ oddSqfModuli D₀,
        |((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughCount X z₀ n : ℕ) : ℝ) -
          ((rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀|) ≤
        (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 10 := by
  obtain ⟨X₁, hX₁, hcop54⟩ := boxRoughCount_coprime_typeI_54
  obtain ⟨Cd, hCd_pos, hdiv⟩ := divisor_card_le_rpow (ε := (1 : ℝ) / 20) (by norm_num)
  obtain ⟨X₂, hX₂, hpow⟩ := eventually_mul_log_add_one_pow_le_rpow 10000 30 (by norm_num : (0 : ℝ) < (1 : ℝ) / 100)
  have hev_log : ∀ᶠ X : ℕ in Filter.atTop, max 1000 (1000000 * Cd) ≤ Real.log (X : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop (max 1000 (1000000 * Cd)))
  rw [Filter.eventually_atTop] at hev_log
  rcases hev_log with ⟨X₃, hX₃⟩
  refine ⟨max (max X₁ X₂) (max X₃ 100000), le_trans (le_max_right _ _) (le_max_right _ _), fun X hX => ?_⟩
  dsimp only
  have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX2 : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX3 : X₃ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX100 : 100000 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlog_big := hX₃ X hX3
  have hlog1000 : (1000 : ℝ) ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlog_big
  have hlogCd : 1000000 * Cd ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) hlog_big
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
  have hpowX := hpow X hX2
  set z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
  set D₀ := Nat.floor ((X : ℝ) ^ ((54 : ℝ) / 100))
  have hD0_ge1 : 1 ≤ D₀ := Nat.le_floor (Real.one_le_rpow hX1R (by norm_num))
  have hlog30_big : (1000 : ℝ) ≤ (Real.log (X : ℝ)) ^ 30 := by
    have : (1000 : ℝ) ^ 30 ≤ (Real.log (X : ℝ)) ^ 30 := pow_le_pow_left₀ (by norm_num) hlog1000 30
    linarith [show (1000 : ℝ) ≤ (1000 : ℝ) ^ 30 by norm_num]
  have hz0_ge_half : (Real.log (X : ℝ)) ^ 30 / 2 ≤ (z₀ : ℝ) := by
    have hfl : (Real.log (X : ℝ)) ^ 30 - 1 < (z₀ : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hz0_ge3 : 3 ≤ z₀ := Nat.le_floor (by push_cast; linarith)
  have hz0_le : (z₀ : ℝ) ≤ (Real.log (X : ℝ)) ^ 30 := Nat.floor_le (by positivity)
  have hD0_le : (D₀ : ℝ) ≤ (X : ℝ) ^ ((54 : ℝ) / 100) := Nat.floor_le (by positivity)
  have hD0_leX : (D₀ : ℝ) ≤ (X : ℝ) :=
    hD0_le.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num : (54 : ℝ) / 100 ≤ 1))
  have hlogD_le : Real.log (D₀ : ℝ) + 1 ≤ 2 * Real.log (X : ℝ) := by
    have := Real.log_le_log (by exact_mod_cast hD0_ge1 : (0 : ℝ) < (D₀ : ℝ)) hD0_leX; linarith
  have hlogD_nn : 0 ≤ Real.log (D₀ : ℝ) + 1 := by
    have := Real.log_nonneg (by exact_mod_cast hD0_ge1 : (1 : ℝ) ≤ (D₀ : ℝ)); linarith
  have hlogz_le : Real.log (z₀ : ℝ) + 3 ≤ 31 * Real.log (X : ℝ) := by
    have h1 : Real.log (z₀ : ℝ) ≤ Real.log ((Real.log (X : ℝ)) ^ 30) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < z₀)) hz0_le
    rw [Real.log_pow] at h1
    have hll : Real.log (Real.log (X : ℝ)) ≤ Real.log (X : ℝ) :=
      (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)
    push_cast at h1; linarith
  have hP2_le : (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
    unfold boxP2
    have h1 : ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 2 : ℕ) : ℝ) ≤
        (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) := by exact_mod_cast Nat.div_le_self _ 2
    exact h1.trans (Nat.floor_le (by positivity))
  have hK_le : (boxK X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
    unfold boxK
    have h1 : ((Nat.sqrt X / 4 : ℕ) : ℝ) ≤ (Nat.sqrt X : ℝ) := by exact_mod_cast Nat.div_le_self _ 4
    have h2 : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) hXpos.le]; exact_mod_cast (by simpa [sq] using Nat.sqrt_le X : (Nat.sqrt X) ^ 2 ≤ X)
    rw [Real.sqrt_eq_rpow] at h2; linarith
  have hK_ge : (X : ℝ) ^ ((1 : ℝ) / 2) / 8 ≤ (boxK X : ℝ) := by
    unfold boxK
    have hsq : Real.sqrt (X : ℝ) - 1 ≤ (Nat.sqrt X : ℝ) := by
      have hlt : X < (Nat.sqrt X + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt X
      have hltR : (X : ℝ) < ((Nat.sqrt X : ℝ) + 1) ^ 2 := by exact_mod_cast hlt
      have hs := Real.sqrt_lt_sqrt hXpos.le hltR
      rw [Real.sqrt_sq (by positivity)] at hs; linarith
    have hmR : 4 * ((Nat.sqrt X / 4 : ℕ) : ℝ) + ((Nat.sqrt X % 4 : ℕ) : ℝ) = (Nat.sqrt X : ℝ) := by
      exact_mod_cast Nat.div_add_mod (Nat.sqrt X) 4
    have hmod : ((Nat.sqrt X % 4 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : Nat.sqrt X % 4 ≤ 3)
    have hbig : (100 : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hXpos.le]; exact_mod_cast (by omega : 10000 ≤ X)
    rw [Real.sqrt_eq_rpow] at hsq hbig; linarith
  have hXdivK_le : ((X / boxK X : ℕ) : ℝ) ≤ 8 * (X : ℝ) ^ ((1 : ℝ) / 2) := by
    have hKpos : (0 : ℝ) < (boxK X : ℝ) := by linarith [Real.rpow_pos_of_pos hXpos ((1 : ℝ) / 2)]
    have h1 : ((X / boxK X : ℕ) : ℝ) ≤ (X : ℝ) / (boxK X : ℝ) := by
      rw [le_div_iff₀ hKpos]; exact_mod_cast Nat.div_mul_le_self X (boxK X)
    have h2 : (X : ℝ) / (boxK X : ℝ) ≤ (X : ℝ) / ((X : ℝ) ^ ((1 : ℝ) / 2) / 8) :=
      div_le_div_of_nonneg_left hXpos.le (by positivity) hK_ge
    have h3 : (X : ℝ) / ((X : ℝ) ^ ((1 : ℝ) / 2) / 8) = 8 * (X : ℝ) ^ ((1 : ℝ) / 2) := by
      have hm : (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 2) = (X : ℝ) := by
        rw [← Real.rpow_add hXpos]; norm_num
      have hne : (X : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hXpos _).ne'
      field_simp [hne]; linarith
    linarith
  have hXdivK_pos : 1 ≤ X / boxK X := by
    have hK1 : 1 ≤ boxK X := by unfold boxK; have := Nat.le_sqrt.mpr (by omega : 100 * 100 ≤ X); omega
    exact (Nat.le_div_iff_mul_le hK1).mpr (by unfold boxK; have := Nat.sqrt_le_self X; omega)
  have hlogR_le : Real.log ((X / boxK X : ℕ) : ℝ) + 2 ≤ 2 * Real.log (X : ℝ) := by
    have hle : ((X / boxK X : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.div_le_self X (boxK X)
    have h := Real.log_le_log (by exact_mod_cast hXdivK_pos) hle; linarith
  have hPK : (boxP2 X : ℝ) * (boxK X : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) := by
    calc (boxP2 X : ℝ) * (boxK X : ℝ)
        ≤ (X : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 2) :=
          mul_le_mul hP2_le hK_le (Nat.cast_nonneg _) (by positivity)
      _ = (X : ℝ) ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_add hXpos]; congr 1; norm_num
  have hcop := hcop54 X hX1 D₀ hD0_ge1 le_rfl
  have htail := boxRoughCount_sub_copRoughCount_tail_sharp_le (X := X) (z₀ := z₀) (D := D₀)
    hX100 hz0_ge3 hD0_ge1 hCd_pos hdiv
  refine ⟨hD0_ge1, ?_⟩
  have htri : (∑ d ∈ oddSqfModuli D₀,
        |((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughCount X z₀ n : ℕ) : ℝ) -
          ((rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀|) ≤
      (∑ d ∈ oddSqfModuli D₀,
        |(((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughCount X z₀ n : ℕ) : ℝ) -
            ((rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀) -
          ((copRoughCount X z₀ d : ℝ) -
            ((rho d : ℝ) / (d : ℝ)) * (boxK X : ℝ) *
              (((boxRoughs X z₀).filter (fun b => Nat.Coprime b d)).card : ℝ))|) +
      (∑ d ∈ oddSqfModuli D₀,
        |(copRoughCount X z₀ d : ℝ) -
          ((rho d : ℝ) / (d : ℝ)) * (boxK X : ℝ) *
            (((boxRoughs X z₀).filter (fun b => Nat.Coprime b d)).card : ℝ)|) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ => ?_
    set A : ℝ := ((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughCount X z₀ n : ℕ) : ℝ) -
      ((rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀
    set B : ℝ := (copRoughCount X z₀ d : ℝ) -
      ((rho d : ℝ) / (d : ℝ)) * (boxK X : ℝ) * (((boxRoughs X z₀).filter (fun b => Nat.Coprime b d)).card : ℝ)
    have hAB : A = (A - B) + B := by ring
    conv_lhs => rw [hAB]
    exact abs_add_le (A - B) B
  -- Piece 1: `2 * X^(74/100) <= (1/3) * X^(3/4) / (log X)^10`
  have hb1 : 2 * (X : ℝ) ^ ((74 : ℝ) / 100) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 10 / 3 := by
    have hlog10_le : 6 * (Real.log (X : ℝ)) ^ 10 ≤ (X : ℝ) ^ ((1 : ℝ) / 100) := by
      have ha : (Real.log (X : ℝ)) ^ 10 ≤ (Real.log (X : ℝ) + 1) ^ 10 :=
        pow_le_pow_left₀ hlog_pos.le (by linarith) 10
      have hb : (Real.log (X : ℝ) + 1) ^ 10 ≤ (Real.log (X : ℝ) + 1) ^ 30 :=
        pow_le_pow_right₀ (by linarith) (by norm_num)
      have h30_nn : 0 ≤ (Real.log (X : ℝ) + 1) ^ 30 := pow_nonneg (by linarith) 30
      linarith only [ha, hb, hpowX, h30_nn]
    rw [div_div, le_div_iff₀ (by positivity)]
    have hm : (X : ℝ) ^ ((74 : ℝ) / 100) * (X : ℝ) ^ ((1 : ℝ) / 100) = (X : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add hXpos]; congr 1; norm_num
    calc 2 * (X : ℝ) ^ ((74 : ℝ) / 100) * ((Real.log (X : ℝ)) ^ 10 * 3)
        = (X : ℝ) ^ ((74 : ℝ) / 100) * (6 * (Real.log (X : ℝ)) ^ 10) := by ring
      _ ≤ (X : ℝ) ^ ((74 : ℝ) / 100) * (X : ℝ) ^ ((1 : ℝ) / 100) :=
          mul_le_mul_of_nonneg_left hlog10_le (by positivity)
      _ = (X : ℝ) ^ ((3 : ℝ) / 4) := hm
  -- Piece 2: `136 * P2 * K * (log D0 + 1)^2 * (log z0 + 3) / z0 <= (1/3) * X^(3/4) / (log X)^10`
  have hb2 : 136 * (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D₀ : ℝ) + 1) ^ 2 *
        (Real.log (z₀ : ℝ) + 3) / (z₀ : ℝ) ≤
      (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 10 / 3 := by
    have hnum : 136 * (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D₀ : ℝ) + 1) ^ 2 *
          (Real.log (z₀ : ℝ) + 3) ≤
        136 * (X : ℝ) ^ ((3 : ℝ) / 4) * (4 * (Real.log (X : ℝ)) ^ 2) * (31 * Real.log (X : ℝ)) := by
      have hsq : (Real.log (D₀ : ℝ) + 1) ^ 2 ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by
        have h := pow_le_pow_left₀ hlogD_nn hlogD_le 2
        linarith only [h, show (2 * Real.log (X : ℝ)) ^ 2 = 4 * (Real.log (X : ℝ)) ^ 2 by ring]
      calc 136 * (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D₀ : ℝ) + 1) ^ 2 * (Real.log (z₀ : ℝ) + 3)
          = 136 * ((boxP2 X : ℝ) * (boxK X : ℝ)) * (Real.log (D₀ : ℝ) + 1) ^ 2 * (Real.log (z₀ : ℝ) + 3) := by ring
        _ ≤ 136 * (X : ℝ) ^ ((3 : ℝ) / 4) * (4 * (Real.log (X : ℝ)) ^ 2) * (31 * Real.log (X : ℝ)) := by gcongr
    have hfrac : (136 * 4 * 31 * (Real.log (X : ℝ)) ^ 3) / ((Real.log (X : ℝ)) ^ 30 / 2) ≤
        1 / (3 * (Real.log (X : ℝ)) ^ 10) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h17 : (1000000 : ℝ) ≤ (Real.log (X : ℝ)) ^ 17 := by
        have h1 : (1000 : ℝ) ^ 17 ≤ (Real.log (X : ℝ)) ^ 17 := pow_le_pow_left₀ (by norm_num) hlog1000 17
        linarith only [h1, show (1000000 : ℝ) ≤ (1000 : ℝ) ^ 17 by norm_num]
      have h13 : 136 * 4 * 31 * (Real.log (X : ℝ)) ^ 3 * (3 * (Real.log (X : ℝ)) ^ 10) * 2 =
          101184 * (Real.log (X : ℝ)) ^ 13 := by ring
      have h30 : (Real.log (X : ℝ)) ^ 30 = (Real.log (X : ℝ)) ^ 17 * (Real.log (X : ℝ)) ^ 13 := by ring
      nlinarith only [h17, h13, h30, pow_nonneg hlog_pos.le 13]
    calc 136 * (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D₀ : ℝ) + 1) ^ 2 * (Real.log (z₀ : ℝ) + 3) / (z₀ : ℝ)
        ≤ (136 * (X : ℝ) ^ ((3 : ℝ) / 4) * (4 * (Real.log (X : ℝ)) ^ 2) * (31 * Real.log (X : ℝ))) /
            ((Real.log (X : ℝ)) ^ 30 / 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hz0_ge_half
      _ = (X : ℝ) ^ ((3 : ℝ) / 4) * ((136 * 4 * 31 * (Real.log (X : ℝ)) ^ 3) / ((Real.log (X : ℝ)) ^ 30 / 2)) := by ring
      _ ≤ (X : ℝ) ^ ((3 : ℝ) / 4) * (1 / (3 * (Real.log (X : ℝ)) ^ 10)) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 10 / 3 := by ring
  -- Piece 3: `8 * Cd * (36 * K * (log R + 2) + 9 * R) * P2 / z0^(9/20) <= (1/3) * X^(3/4) / (log X)^10`
  have hb3 : 8 * Cd * (36 * (boxK X : ℝ) * (Real.log ((X / boxK X : ℕ) : ℝ) + 2) + 9 * ((X / boxK X : ℕ) : ℝ)) *
        (boxP2 X : ℝ) / ((z₀ : ℝ) ^ ((9 : ℝ) / 20)) ≤
      (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 10 / 3 := by
    have hlin : 36 * (boxK X : ℝ) * (Real.log ((X / boxK X : ℕ) : ℝ) + 2) + 9 * ((X / boxK X : ℕ) : ℝ) ≤
        144 * (X : ℝ) ^ ((1 : ℝ) / 2) * Real.log (X : ℝ) := by
      have h1 : 36 * (boxK X : ℝ) * (Real.log ((X / boxK X : ℕ) : ℝ) + 2) ≤
          36 * (X : ℝ) ^ ((1 : ℝ) / 2) * (2 * Real.log (X : ℝ)) := by gcongr
      have h2 : 9 * ((X / boxK X : ℕ) : ℝ) ≤ 72 * (X : ℝ) ^ ((1 : ℝ) / 2) := by linarith only [hXdivK_le]
      have h3 : 72 * (X : ℝ) ^ ((1 : ℝ) / 2) ≤ 72 * (X : ℝ) ^ ((1 : ℝ) / 2) * Real.log (X : ℝ) := by
        nlinarith only [hlog1000, Real.rpow_nonneg hXpos.le ((1 : ℝ) / 2)]
      linarith only [h1, h2, h3]
    have hz_pow : (Real.log (X : ℝ)) ^ 13 / 2 ≤ (z₀ : ℝ) ^ ((9 : ℝ) / 20) := by
      have h1 : ((Real.log (X : ℝ)) ^ 30 / 2) ^ ((9 : ℝ) / 20) ≤ (z₀ : ℝ) ^ ((9 : ℝ) / 20) :=
        Real.rpow_le_rpow (by positivity) hz0_ge_half (by norm_num)
      have h2 : ((Real.log (X : ℝ)) ^ 30 / 2) ^ ((9 : ℝ) / 20) =
          (Real.log (X : ℝ)) ^ ((27 : ℝ) / 2) / (2 : ℝ) ^ ((9 : ℝ) / 20) := by
        rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast _ 30,
          ← Real.rpow_mul hlog_pos.le]; norm_num
      have h2le : (2 : ℝ) ^ ((9 : ℝ) / 20) ≤ 2 := by
        calc (2 : ℝ) ^ ((9 : ℝ) / 20) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have h13le : (Real.log (X : ℝ)) ^ (13 : ℕ) ≤ (Real.log (X : ℝ)) ^ ((27 : ℝ) / 2) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hlog1000]) (by norm_num)
      calc (Real.log (X : ℝ)) ^ 13 / 2
          ≤ (Real.log (X : ℝ)) ^ ((27 : ℝ) / 2) / (2 : ℝ) ^ ((9 : ℝ) / 20) :=
            div_le_div₀ (by positivity) h13le (by positivity) h2le
        _ = ((Real.log (X : ℝ)) ^ 30 / 2) ^ ((9 : ℝ) / 20) := h2.symm
        _ ≤ (z₀ : ℝ) ^ ((9 : ℝ) / 20) := h1
    have hnum : 8 * Cd * (36 * (boxK X : ℝ) * (Real.log ((X / boxK X : ℕ) : ℝ) + 2) + 9 * ((X / boxK X : ℕ) : ℝ)) *
          (boxP2 X : ℝ) ≤
        8 * Cd * (144 * (X : ℝ) ^ ((3 : ℝ) / 4) * Real.log (X : ℝ)) := by
      have hm : (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 4) = (X : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_add hXpos]; congr 1; norm_num
      calc 8 * Cd * (36 * (boxK X : ℝ) * (Real.log ((X / boxK X : ℕ) : ℝ) + 2) + 9 * ((X / boxK X : ℕ) : ℝ)) * (boxP2 X : ℝ)
          ≤ 8 * Cd * (144 * (X : ℝ) ^ ((1 : ℝ) / 2) * Real.log (X : ℝ)) * (X : ℝ) ^ ((1 : ℝ) / 4) := by gcongr
        _ = 8 * Cd * (144 * ((X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 4)) * Real.log (X : ℝ)) := by ring
        _ = 8 * Cd * (144 * (X : ℝ) ^ ((3 : ℝ) / 4) * Real.log (X : ℝ)) := by rw [hm]
    have hfrac : (8 * Cd * 144 * Real.log (X : ℝ)) / ((Real.log (X : ℝ)) ^ 13 / 2) ≤
        1 / (3 * (Real.log (X : ℝ)) ^ 10) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h11 : 8 * Cd * 144 * Real.log (X : ℝ) * (3 * (Real.log (X : ℝ)) ^ 10) * 2 =
          (6912 * Cd) * (Real.log (X : ℝ)) ^ 11 := by ring
      have h13 : (Real.log (X : ℝ)) ^ 13 = (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ 11 := by ring
      have h2ge : 6912 * Cd ≤ (Real.log (X : ℝ)) ^ 2 := by
        have h1 : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hlog1000]
        linarith only [h1, hlogCd, hCd_pos]
      nlinarith only [h11, h13, h2ge, pow_nonneg hlog_pos.le 11]
    calc _ ≤ (8 * Cd * (144 * (X : ℝ) ^ ((3 : ℝ) / 4) * Real.log (X : ℝ))) / ((Real.log (X : ℝ)) ^ 13 / 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hz_pow
      _ = (X : ℝ) ^ ((3 : ℝ) / 4) * ((8 * Cd * 144 * Real.log (X : ℝ)) / ((Real.log (X : ℝ)) ^ 13 / 2)) := by ring
      _ ≤ (X : ℝ) ^ ((3 : ℝ) / 4) * (1 / (3 * (Real.log (X : ℝ)) ^ 10)) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 10 / 3 := by ring
  linarith only [htri, htail, hcop, hb1, hb2, hb3]


end Level54Full

/-! ## Section 2: Main Term Lower Bound `boxRoughMainTerm X z₀ >= X^(3/4) / (log X)^(1/4)` -/

section MainTermLowerBound

private lemma exp_neg_two_div_le_one_sub_inv {p : ℕ} (hp : 2 ≤ p) :
    Real.exp (-(2 : ℝ) / (p : ℝ)) ≤ 1 - 1 / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h1 : 1 + 2 / (p : ℝ) ≤ Real.exp (2 / (p : ℝ)) := by
    linarith [Real.add_one_le_exp (2 / (p : ℝ))]
  have hprod : 1 ≤ (1 + 2 / (p : ℝ)) * (1 - 1 / (p : ℝ)) := by
    have hmul : (1 + 2 / (p : ℝ)) * (1 - 1 / (p : ℝ)) = 1 + ((p : ℝ) - 2) / (p : ℝ) ^ 2 := by
      field_simp [hp_pos.ne']; ring
    rw [hmul]; have : 0 ≤ ((p : ℝ) - 2) / (p : ℝ) ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hexp_pos : 0 < Real.exp (2 / (p : ℝ)) := Real.exp_pos _
  have hneg : Real.exp (-(2 : ℝ) / (p : ℝ)) = (Real.exp (2 / (p : ℝ)))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hneg, inv_eq_one_div, div_le_iff₀ hexp_pos]
  have h1sub_nn : 0 ≤ 1 - 1 / (p : ℝ) := by
    rw [sub_nonneg, div_le_one hp_pos]; linarith
  calc (1 : ℝ) ≤ (1 + 2 / (p : ℝ)) * (1 - 1 / (p : ℝ)) := hprod
    _ ≤ Real.exp (2 / (p : ℝ)) * (1 - 1 / (p : ℝ)) := mul_le_mul_of_nonneg_right h1 h1sub_nn
    _ = (1 - 1 / (p : ℝ)) * Real.exp (2 / (p : ℝ)) := by ring

private lemma primeCountAP_one_one_le_const_div_log :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, 16 ≤ N →
      (primeCountAP 1 1 (N : ℝ) : ℝ) ≤ C * (N : ℝ) / Real.log (N : ℝ) := by
  obtain ⟨C_pi, hCpi_pos, hgrh⟩ := primeCountAP_grh_bound
  refine ⟨max 1 (20 + 5 * C_pi), le_max_left _ _, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hgrhN := hgrh 1 1 N le_rfl (Nat.coprime_one_left 1) (by omega)
  simp only [Nat.totient_one, Nat.cast_one, div_one, Real.log_one, zero_add, mul_one] at hgrhN
  have hpi_le : (primeCountAP 1 1 (N : ℝ) : ℝ) ≤ liMain N + C_pi * (N : ℝ) ^ ((25 : ℝ) / 32) :=
    by linarith [(abs_le.mp hgrhN).2]
  -- Bound `liMain N <= 20 * N / log N` by splitting at `Nat.sqrt N`
  set s := Nat.sqrt N
  have hs4 : 4 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hs_le : s ≤ N := Nat.sqrt_le_self N
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log (2 : ℝ) := by linarith [Real.log_two_gt_d9]
  have hli_s : liMain s ≤ 4 * (N : ℝ) / Real.log (N : ℝ) := by
    have hli2 : liMain 2 = (2 : ℝ) / Real.log (2 : ℝ) := by
      unfold liMain; rw [ite_eq_right (by omega : ¬ 2 < 2)]
      have hemp : Finset.Icc 2 (2 - 1) = ∅ := by ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hemp, Finset.sum_empty, add_zero]; norm_num
    have hsub := (liMain_sub_bounds (by norm_num : 2 ≤ 2) (by omega : 2 ≤ s)).2
    have hli_s_le : liMain s ≤ 2 * (s : ℝ) := by
      have h1 : ((s - 2 : ℕ) : ℝ) / Real.log (2 : ℝ) ≤ 2 * ((s - 2 : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith only [hlog2_ge, Nat.cast_nonneg (α := ℝ) (s - 2)]
      have h2 : (2 : ℝ) / Real.log (2 : ℝ) ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
      have h3 : ((s - 2 : ℕ) : ℝ) = (s : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
      linarith
    have hlogN_le_sqrt : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      have h1 : Real.log (Real.sqrt (N : ℝ)) ≤ Real.sqrt (N : ℝ) :=
        (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hNpos)).trans (by linarith)
      rw [Real.log_sqrt hNpos.le] at h1; linarith
    have hs_le_sqrt : (s : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) hNpos.le]; exact_mod_cast (by simpa [sq] using Nat.sqrt_le N : s ^ 2 ≤ N)
    rw [le_div_iff₀ hlogN_pos]
    calc liMain s * Real.log (N : ℝ)
        ≤ (2 * Real.sqrt (N : ℝ)) * (2 * Real.sqrt (N : ℝ)) :=
          mul_le_mul (by linarith) hlogN_le_sqrt hlogN_pos.le (by positivity)
      _ = 4 * (Real.sqrt (N : ℝ)) ^ 2 := by ring
      _ = 4 * (N : ℝ) := by rw [Real.sq_sqrt hNpos.le]
  have hli_diff : liMain N - liMain s ≤ 4 * (N : ℝ) / Real.log (N : ℝ) := by
    have hsub := (liMain_sub_bounds (by omega : 2 ≤ s) hs_le).2
    have hN_le_s4 : N ≤ s ^ 4 := by
      have hlt : N < (s + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt N
      have h1 : s + 1 ≤ s * s := by nlinarith only [hs4]
      have h2 : (s + 1) ^ 2 ≤ s ^ 4 := by
        calc (s + 1) ^ 2 ≤ (s * s) ^ 2 := Nat.pow_le_pow_left h1 2
          _ = s ^ 4 := by ring
      omega
    have hlog_s : Real.log (N : ℝ) / 4 ≤ Real.log (s : ℝ) := by
      have h1 : Real.log (N : ℝ) ≤ Real.log ((s : ℝ) ^ 4) :=
        Real.log_le_log hNpos (by exact_mod_cast hN_le_s4)
      rw [Real.log_pow] at h1; push_cast at h1; linarith
    have hlogs_pos : 0 < Real.log (s : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < s))
    calc liMain N - liMain s
        ≤ ((N - s : ℕ) : ℝ) / Real.log (s : ℝ) := hsub
      _ ≤ (N : ℝ) / Real.log (s : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le N s) hlogs_pos.le
      _ ≤ (N : ℝ) / (Real.log (N : ℝ) / 4) :=
          div_le_div_of_nonneg_left hNpos.le (by positivity) hlog_s
      _ = 4 * (N : ℝ) / Real.log (N : ℝ) := by ring
  have hpow_le : (N : ℝ) ^ ((25 : ℝ) / 32) ≤ 5 * (N : ℝ) / Real.log (N : ℝ) := by
    have hlog7 : Real.log (N : ℝ) ≤ 5 * (N : ℝ) ^ ((7 : ℝ) / 32) := by
      have h1 : Real.log ((N : ℝ) ^ ((7 : ℝ) / 32)) ≤ (N : ℝ) ^ ((7 : ℝ) / 32) :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNpos _)).trans (by linarith)
      rw [Real.log_rpow hNpos] at h1; linarith
    rw [le_div_iff₀ hlogN_pos]
    have hm : (N : ℝ) ^ ((25 : ℝ) / 32) * (N : ℝ) ^ ((7 : ℝ) / 32) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    calc (N : ℝ) ^ ((25 : ℝ) / 32) * Real.log (N : ℝ)
        ≤ (N : ℝ) ^ ((25 : ℝ) / 32) * (5 * (N : ℝ) ^ ((7 : ℝ) / 32)) :=
          mul_le_mul_of_nonneg_left hlog7 (by positivity)
      _ = 5 * ((N : ℝ) ^ ((25 : ℝ) / 32) * (N : ℝ) ^ ((7 : ℝ) / 32)) := by ring
      _ = 5 * (N : ℝ) := by rw [hm]
  have hCge : 20 + 5 * C_pi ≤ max 1 (20 + 5 * C_pi) := le_max_right _ _
  have hcomb : (primeCountAP 1 1 (N : ℝ) : ℝ) ≤ (20 + 5 * C_pi) * (N : ℝ) / Real.log (N : ℝ) := by
    have hc := mul_le_mul_of_nonneg_left hpow_le hCpi_pos.le
    have hrw : (20 + 5 * C_pi) * (N : ℝ) / Real.log (N : ℝ) =
        20 * (N : ℝ) / Real.log (N : ℝ) + C_pi * (5 * (N : ℝ) / Real.log (N : ℝ)) := by ring
    have h8le20 : 8 * (N : ℝ) / Real.log (N : ℝ) ≤ 20 * (N : ℝ) / Real.log (N : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hlogN_pos.le
    have h44 : 4 * (N : ℝ) / Real.log (N : ℝ) + 4 * (N : ℝ) / Real.log (N : ℝ) =
        8 * (N : ℝ) / Real.log (N : ℝ) := by ring
    linarith only [hpi_le, hli_s, hli_diff, hc, hrw, h8le20, h44]
  exact hcomb.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCge hNpos.le) hlogN_pos.le)

/-- Mertens-style polynomial-in-`1/log z` lower bound on `allPrimesProd z`. -/
lemma allPrimesProd_ge_inv_log_rpow :
    ∃ (c A : ℝ), 0 < c ∧ 0 < A ∧ ∀ z : ℕ, 17 ≤ z →
      c / (Real.log (z : ℝ)) ^ A ≤ allPrimesProd z := by
  obtain ⟨C, hC1, hpi⟩ := primeCountAP_one_one_le_const_div_log
  have hsum_inv_primes : ∀ z : ℕ, 17 ≤ z →
      (∑ p ∈ allPrimesLt z, (1 : ℝ) / (p : ℝ)) ≤
        (16 + 2 * C) + C * Real.log (Real.log (z : ℝ)) := by
    intro z hz
    set S_lo := (allPrimesLt z).filter (fun p => p < 16)
    set S_hi := (allPrimesLt z).filter (fun p => 16 ≤ p)
    have hsplit : (∑ p ∈ allPrimesLt z, (1 : ℝ) / (p : ℝ)) =
        (∑ p ∈ S_lo, (1 : ℝ) / (p : ℝ)) + (∑ p ∈ S_hi, (1 : ℝ) / (p : ℝ)) := by
      have h1 := Finset.sum_filter_add_sum_filter_not (allPrimesLt z) (fun p => p < 16) (fun p => (1 : ℝ) / (p : ℝ))
      rw [← h1]; congr 1
      refine Finset.sum_congr (by ext p; simp only [S_hi, Finset.mem_filter]; exact and_congr_right fun _ => by omega) fun _ _ => rfl
    have hlo : (∑ p ∈ S_lo, (1 : ℝ) / (p : ℝ)) ≤ 16 := by
      have hsub : S_lo ⊆ Finset.range 16 := fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      calc ∑ p ∈ S_lo, (1 : ℝ) / (p : ℝ)
          ≤ ∑ _p ∈ S_lo, (1 : ℝ) := Finset.sum_le_sum fun p hp => by
            have hp2 : 2 ≤ p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.two_le
            rw [div_le_one (by exact_mod_cast (by omega : 0 < p))]; exact_mod_cast (by omega : 1 ≤ p)
        _ = (S_lo.card : ℝ) := by simp
        _ ≤ ((Finset.range 16).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        _ = 16 := by simp
    -- Abel summation on `S_hi = (Finset.Icc 16 (z - 1)).filter Nat.Prime`
    have hShi_eq : S_hi = (Finset.Icc 16 (z - 1)).filter Nat.Prime := by
      ext p; simp only [S_hi, allPrimesLt, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hpz, hpr⟩, hp16⟩; exact ⟨⟨hp16, by omega⟩, hpr⟩
      · rintro ⟨⟨hp16, hpz⟩, hpr⟩; exact ⟨⟨by omega, hpr⟩, hp16⟩
    have hpi_step : ∀ n : ℕ, 16 ≤ n →
        ((if Nat.Prime n then (1 : ℝ) else 0) : ℝ) =
        (primeCountAP 1 1 (n : ℝ) : ℝ) - (primeCountAP 1 1 ((n - 1 : ℕ) : ℝ) : ℝ) := by
      intro n hn
      have hcast : ∀ N : ℕ, primeCountAP 1 1 (N : ℝ) = ((Finset.Icc 1 N).filter Nat.Prime).card := by
        intro N; unfold primeCountAP; rw [Nat.floor_natCast]
        congr 1; ext p; simp only [Finset.mem_filter, Nat.mod_one, and_true]
      rw [hcast n, hcast (n - 1)]
      have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : n ∉ Finset.Icc 1 (n - 1) := by simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.filter_insert]
      by_cases hp : Nat.Prime n
      · rw [ite_eq_left hp, ite_eq_left hp, Finset.card_insert_of_notMem (fun h => hnot (Finset.mem_filter.mp h).1)]
        push_cast; ring
      · rw [ite_eq_right hp, ite_eq_right hp, sub_self]
    have habel : ∀ M : ℕ, 16 ≤ M →
        (∑ n ∈ Finset.Icc 16 M, ((primeCountAP 1 1 (n : ℝ) : ℝ) - (primeCountAP 1 1 ((n - 1 : ℕ) : ℝ) : ℝ)) / (n : ℝ)) =
        (primeCountAP 1 1 (M : ℝ) : ℝ) / (M : ℝ) - (primeCountAP 1 1 ((15 : ℕ) : ℝ) : ℝ) / (16 : ℝ) +
        ∑ n ∈ Finset.Icc 16 (M - 1), (primeCountAP 1 1 (n : ℝ) : ℝ) * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base =>
        have hemp : Finset.Icc 16 (16 - 1) = ∅ := by ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [Finset.Icc_self, Finset.sum_singleton, hemp, Finset.sum_empty, add_zero]
        norm_num; ring
      | succ k hk ih =>
        have hI1 : Finset.Icc 16 (k + 1) = insert (k + 1) (Finset.Icc 16 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hI2 : Finset.Icc 16 (k + 1 - 1) = insert k (Finset.Icc 16 (k - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot2 : k ∉ Finset.Icc 16 (k - 1) := by simp only [Finset.mem_Icc]; omega
        rw [hI1, Finset.sum_insert (by simp), ih, hI2, Finset.sum_insert hnot2, Nat.add_sub_cancel]
        ring
    have hhi_eq : (∑ p ∈ S_hi, (1 : ℝ) / (p : ℝ)) =
        ∑ n ∈ Finset.Icc 16 (z - 1),
          ((primeCountAP 1 1 (n : ℝ) : ℝ) - (primeCountAP 1 1 ((n - 1 : ℕ) : ℝ) : ℝ)) / (n : ℝ) := by
      rw [hShi_eq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn16 : 16 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [← hpi_step n hn16]; split_ifs <;> simp
    have hhi : (∑ p ∈ S_hi, (1 : ℝ) / (p : ℝ)) ≤ 2 * C + C * Real.log (Real.log (z : ℝ)) := by
      rw [hhi_eq, habel (z - 1) (by omega)]
      have hterm1 : (primeCountAP 1 1 ((z - 1 : ℕ) : ℝ) : ℝ) / ((z - 1 : ℕ) : ℝ) ≤ C := by
        have h1 := hpi (z - 1) (by omega)
        have hzm1_pos : (0 : ℝ) < ((z - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < z - 1)
        have hlog_ge1 : (1 : ℝ) ≤ Real.log ((z - 1 : ℕ) : ℝ) := by
          rw [Real.le_log_iff_exp_le hzm1_pos]
          have : (16 : ℝ) ≤ ((z - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 16 ≤ z - 1)
          linarith [Real.exp_one_lt_d9]
        calc _ ≤ (C * ((z - 1 : ℕ) : ℝ) / Real.log ((z - 1 : ℕ) : ℝ)) / ((z - 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right h1 hzm1_pos.le
          _ = C / Real.log ((z - 1 : ℕ) : ℝ) := by field_simp [hzm1_pos.ne']
          _ ≤ C / 1 := div_le_div_of_nonneg_left (by linarith) zero_lt_one hlog_ge1
          _ = C := div_one C
      have hterm2 : 0 ≤ (primeCountAP 1 1 ((15 : ℕ) : ℝ) : ℝ) / (16 : ℝ) := by positivity
      have hterm3 : (∑ n ∈ Finset.Icc 16 (z - 1 - 1),
            (primeCountAP 1 1 (n : ℝ) : ℝ) * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))) ≤
          C * (Real.log (Real.log (z : ℝ)) + 1) := by
        have hpt : ∀ n ∈ Finset.Icc 16 (z - 1 - 1),
            (primeCountAP 1 1 (n : ℝ) : ℝ) * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) ≤
            C * (1 / ((n : ℝ) * Real.log (n : ℝ))) := by
          intro n hn
          have hn16 : 16 ≤ n := (Finset.mem_Icc.mp hn).1
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
          have hdiff : 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by
            have h1 : 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
              push_cast; field_simp [hn_pos.ne', (show (n : ℝ) + 1 ≠ 0 by positivity)]
              ring
            rw [h1]
            exact one_div_le_one_div_of_le (sq_pos_of_pos hn_pos) (by nlinarith)
          have hdiff_nn : 0 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
            rw [sub_nonneg]; exact one_div_le_one_div_of_le hn_pos (by exact_mod_cast Nat.le_succ n)
          calc _ ≤ (C * (n : ℝ) / Real.log (n : ℝ)) * (1 / (n : ℝ) ^ 2) :=
                mul_le_mul (hpi n hn16) hdiff hdiff_nn (by positivity)
            _ = C * (1 / ((n : ℝ) * Real.log (n : ℝ))) := by field_simp [hn_pos.ne', hlogn_pos.ne']
        have hsub : Finset.Icc 16 (z - 1 - 1) ⊆ Finset.Icc 16 (z - 1) :=
          Finset.Icc_subset_Icc_right (by omega)
        have hsum_nn := (sum_inv_n_log_n_bounds (y := 16) (z := z) (by norm_num) (by omega)).2
        have hlog16_ge1 : (1 : ℝ) ≤ Real.log ((16 : ℕ) : ℝ) := by
          rw [Real.le_log_iff_exp_le (by norm_num)]; norm_num; linarith [Real.exp_one_lt_d9]
        have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
        have hdiv_le : Real.log (Real.log (z : ℝ) / Real.log ((16 : ℕ) : ℝ)) ≤ Real.log (Real.log (z : ℝ)) := by
          rw [Real.log_div hlogz_pos.ne' (by linarith)]
          linarith [Real.log_nonneg hlog16_ge1]
        have hinv16 : 1 / ((16 : ℝ) * Real.log ((16 : ℕ) : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        calc _ ≤ ∑ n ∈ Finset.Icc 16 (z - 1 - 1), C * (1 / ((n : ℝ) * Real.log (n : ℝ))) :=
              Finset.sum_le_sum hpt
          _ ≤ ∑ n ∈ Finset.Icc 16 (z - 1), C * (1 / ((n : ℝ) * Real.log (n : ℝ))) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => by
                have hn16 : 16 ≤ n := (Finset.mem_Icc.mp hn).1
                have : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
                positivity
          _ = C * ∑ n ∈ Finset.Icc 16 (z - 1), 1 / ((n : ℝ) * Real.log (n : ℝ)) := by rw [← Finset.mul_sum]
          _ ≤ C * (Real.log (Real.log (z : ℝ)) + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    linarith
  refine ⟨Real.exp (-(2 * (16 + 2 * C))), 2 * C, Real.exp_pos _, by linarith, fun z hz => ?_⟩
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hprod : Real.exp (-(2 * ∑ p ∈ allPrimesLt z, (1 : ℝ) / (p : ℝ))) ≤ allPrimesProd z := by
    unfold allPrimesProd
    have hexp_prod : Real.exp (-(2 * ∑ p ∈ allPrimesLt z, (1 : ℝ) / (p : ℝ))) =
        ∏ p ∈ allPrimesLt z, Real.exp (-(2 : ℝ) / (p : ℝ)) := by
      rw [← Real.exp_sum]; congr 1
      have hrew : ∀ p : ℕ, -(2 : ℝ) / (p : ℝ) = (-2 : ℝ) * ((1 : ℝ) / (p : ℝ)) := fun p => by ring
      simp_rw [hrew, ← Finset.mul_sum]; ring
    rw [hexp_prod]
    have hprod_le : ∀ (s : Finset ℕ) (f g : ℕ → ℝ),
        (∀ x ∈ s, 0 ≤ f x) → (∀ x ∈ s, f x ≤ g x) → (∏ x ∈ s, f x) ≤ ∏ x ∈ s, g x := by
      intro s f g hf hfg
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
          (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)) (fun x hx => hfg x (Finset.mem_insert_of_mem hx)))
          (Finset.prod_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx))
          ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))
    exact hprod_le (allPrimesLt z) _ _ (fun _ _ => (Real.exp_pos _).le) fun p hp =>
      exp_neg_two_div_le_one_sub_inv (Finset.mem_filter.mp hp).2.two_le
  have hlow : Real.exp (-(2 * (16 + 2 * C))) / (Real.log (z : ℝ)) ^ (2 * C) =
      Real.exp (-(2 * ((16 + 2 * C) + C * Real.log (Real.log (z : ℝ))))) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hlogz_pos.le, Real.rpow_def_of_pos hlogz_pos, ← Real.exp_add]
    congr 1; ring
  rw [hlow]
  exact (Real.exp_le_exp.mpr (by linarith [hsum_inv_primes z hz])).trans hprod

/-- For all sufficiently large `X`, `boxRoughMainTerm X (floor ((log X)^30)) >= X^(3/4) / (log X)^(1/4)`. -/
theorem eventually_boxRoughMainTerm_ge :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
      (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) ≤ boxRoughMainTerm X z₀ := by
  obtain ⟨c, A, hc_pos, hA_pos, hmert⟩ := allPrimesProd_ge_inv_log_rpow
  have hlim_log : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- `(log X)^(1/8) >= (128 / c) * (30 * log(log X))^A` eventually
  have hev_mert : ∀ᶠ X : ℕ in Filter.atTop,
      (128 / c) * (30 * Real.log (Real.log (X : ℝ))) ^ A ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) := by
    have hlo := (isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / (8 * A) by positivity)).bound
      (show (0 : ℝ) < (1 / 30) * (c / 128) ^ (1 / A) by positivity)
    have hcomp := hlim_log.eventually (hlo.and (Filter.eventually_ge_atTop (1000 : ℝ)))
    filter_upwards [hcomp] with X ⟨h1, hlog1000⟩
    have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
    have hll_nn : 0 ≤ Real.log (Real.log (X : ℝ)) := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg hll_nn, Real.norm_of_nonneg (by positivity)] at h1
    have h2 : 30 * Real.log (Real.log (X : ℝ)) ≤ (c / 128) ^ (1 / A) * (Real.log (X : ℝ)) ^ ((1 : ℝ) / (8 * A)) := by
      linarith
    have h3 := Real.rpow_le_rpow (by positivity) h2 hA_pos.le
    have h3rhs : ((c / 128) ^ (1 / A) * (Real.log (X : ℝ)) ^ ((1 : ℝ) / (8 * A))) ^ A =
        (c / 128) * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul hlog_pos.le]
      have hA1 : (1 / A) * A = 1 := by field_simp [hA_pos.ne']
      have hA2 : (1 / (8 * A)) * A = (1 : ℝ) / 8 := by field_simp [hA_pos.ne']
      rw [hA1, hA2, Real.rpow_one]
    rw [h3rhs] at h3
    have hc128 : (128 / c) * (c / 128) = 1 := by field_simp [hc_pos.ne']
    calc (128 / c) * (30 * Real.log (Real.log (X : ℝ))) ^ A
        ≤ (128 / c) * ((c / 128) * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) := by rw [← mul_assoc, hc128, one_mul]
  -- Brun error term `((2k+2) * z₀^(2k+1)) <= X^(1/8)` eventually:
  have hev_brun : ∀ᶠ X : ℕ in Filter.atTop,
      (6000 : ℝ) * (Real.log (Real.log (X : ℝ)) + 10) ^ 2 ≤ (1 : ℝ) / 8 * Real.log (X : ℝ) ∧
      (10000000000 : ℝ) ≤ Real.log (X : ℝ) ∧
      (1000000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 8) ∧
      (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) ≤ (X : ℝ) ^ ((1 : ℝ) / 16) := by
    have hlo := (isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / 4 by norm_num)).bound
      (show (0 : ℝ) < (1 : ℝ) / 1000 by norm_num)
    have hcomp := hlim_log.eventually (hlo.and (Filter.eventually_ge_atTop (10000000000 : ℝ)))
    have hx8 : ∀ᶠ X : ℕ in Filter.atTop, (1000000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 8) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 8)).comp tendsto_natCast_atTop_atTop).eventually
        (Filter.eventually_ge_atTop 1000000)
    have hx16 : ∀ᶠ X : ℕ in Filter.atTop, (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) ≤ (X : ℝ) ^ ((1 : ℝ) / 16) := by
      have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / 2 by norm_num)).bound
        (show (0 : ℝ) < 1 by norm_num)
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (h1.and (Filter.eventually_ge_atTop (2 : ℝ)))] with X ⟨h, h2⟩
      have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by linarith)
      rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (by positivity), one_mul] at h
      have h8 := Real.rpow_le_rpow hlog_nn h (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 8)
      rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ (X : ℝ)),
        show ((1 : ℝ) / 2) * ((1 : ℝ) / 8) = (1 : ℝ) / 16 by norm_num] at h8
      exact h8
    filter_upwards [hcomp, hx8, hx16] with X ⟨h1, hlogM⟩ hX8 hX16
    refine ⟨?_, hlogM, hX8, hX16⟩
    have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
    have hll_nn : 0 ≤ Real.log (Real.log (X : ℝ)) := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg hll_nn, Real.norm_of_nonneg (by positivity)] at h1
    have h10 : (10 : ℝ) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) / 2 := by
      have h20 : (20 : ℝ) ^ (4 : ℕ) ≤ Real.log (X : ℝ) := by linarith [show (20 : ℝ) ^ (4 : ℕ) = 160000 by norm_num]
      have h4 := Real.rpow_le_rpow (by positivity) h20 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 4)
      rw [← Real.rpow_natCast (20 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at h4
      norm_num at h4; linarith
    have hsum : Real.log (Real.log (X : ℝ)) + 10 ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) := by linarith
    have hsq : (Real.log (Real.log (X : ℝ)) + 10) ^ 2 ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) := by
      calc (Real.log (Real.log (X : ℝ)) + 10) ^ 2
          ≤ ((Real.log (X : ℝ)) ^ ((1 : ℝ) / 4)) ^ 2 := pow_le_pow_left₀ (by linarith) hsum 2
        _ = (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlog_pos.le]; norm_num
    have h48000 : (48000 : ℝ) * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) ≤ Real.log (X : ℝ) := by
      have hm : (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) = Real.log (X : ℝ) := by
        rw [← Real.rpow_add hlog_pos]; norm_num
      have h8 : (48000 : ℝ) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) := by
        have h2 : (48000 : ℝ) ^ (2 : ℕ) ≤ Real.log (X : ℝ) := by
          linarith [show (48000 : ℝ) ^ (2 : ℕ) = 2304000000 by norm_num]
        have hs := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
        rw [← Real.rpow_natCast (48000 : ℝ) 2, ← Real.rpow_mul (by norm_num)] at hs
        norm_num at hs; exact hs
      nlinarith only [hm, h8, Real.rpow_nonneg hlog_pos.le ((1 : ℝ) / 2)]
    linarith only [hsq, h48000]
  have hev_all := (hev_mert.and hev_brun).and (Filter.eventually_ge_atTop (100000 : ℕ))
  rw [Filter.eventually_atTop] at hev_all
  rcases hev_all with ⟨X₀, hX₀⟩
  refine ⟨max X₀ 100000, le_max_right _ _, fun X hX => ?_⟩
  dsimp only
  have hX100 : 100000 ≤ X := le_trans (le_max_right _ _) hX
  rcases hX₀ X (le_trans (le_max_left _ _) hX) with ⟨⟨hmertX, hbrunX, hlogM, hX8, hX16⟩, _⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
  set z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
  have hz0_le : (z₀ : ℝ) ≤ (Real.log (X : ℝ)) ^ 30 := Nat.floor_le (by positivity)
  have hz0_ge_half : (Real.log (X : ℝ)) ^ 30 / 2 ≤ (z₀ : ℝ) := by
    have hfl := Nat.sub_one_lt_floor ((Real.log (X : ℝ)) ^ 30)
    have h1 : (1000 : ℝ) ≤ (Real.log (X : ℝ)) ^ 30 := by
      have : (1000 : ℝ) ^ 30 ≤ (Real.log (X : ℝ)) ^ 30 := pow_le_pow_left₀ (by norm_num) (by linarith) 30
      linarith [show (1000 : ℝ) ≤ (1000 : ℝ) ^ 30 by norm_num]
    linarith
  have hz0_ge17 : 17 ≤ z₀ := Nat.le_floor (by
    have : (1000 : ℝ) ^ 30 ≤ (Real.log (X : ℝ)) ^ 30 := pow_le_pow_left₀ (by norm_num) (by linarith) 30
    push_cast; linarith [show (17 : ℝ) ≤ (1000 : ℝ) ^ 30 by norm_num])
  have hlogz_le : Real.log (z₀ : ℝ) ≤ 30 * Real.log (Real.log (X : ℝ)) := by
    have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < z₀)) hz0_le
    rw [Real.log_pow] at h1; push_cast at h1; exact h1
  have hlogz_pos : 0 < Real.log (z₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z₀))
  have hll_pos : 0 < Real.log (Real.log (X : ℝ)) := Real.log_pos (by linarith only [hlogM])
  have hall_ge : 128 / (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) ≤ allPrimesProd z₀ := by
    have hm1 := hmert z₀ hz0_ge17
    have hpow_le : (Real.log (z₀ : ℝ)) ^ A ≤ (30 * Real.log (Real.log (X : ℝ))) ^ A :=
      Real.rpow_le_rpow hlogz_pos.le hlogz_le hA_pos.le
    calc 128 / (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8)
        ≤ 128 / ((128 / c) * (30 * Real.log (Real.log (X : ℝ))) ^ A) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hmertX
      _ = c / (30 * Real.log (Real.log (X : ℝ))) ^ A := by field_simp [hc_pos.ne']
      _ ≤ c / (Real.log (z₀ : ℝ)) ^ A :=
          div_le_div_of_nonneg_left hc_pos.le (Real.rpow_pos_of_pos hlogz_pos _) hpow_le
      _ ≤ allPrimesProd z₀ := hm1
  -- Apply `roughInterval_card_brun_bounds` with `A = boxP1 X - 1`, `B = boxP2 X`, `k = Nat.ceil (3 * (Real.log z₀ + 1)) + 1`
  set k := Nat.ceil (3 * (Real.log (z₀ : ℝ) + 1)) + 1
  have hk_ge : 6 * (Real.log (z₀ : ℝ) + 1) ≤ (2 * k : ℝ) := by
    have hc : 3 * (Real.log (z₀ : ℝ) + 1) ≤ (Nat.ceil (3 * (Real.log (z₀ : ℝ) + 1)) : ℝ) := Nat.le_ceil _
    dsimp only [k]; push_cast; linarith
  have hk_le : (k : ℝ) ≤ 3 * Real.log (z₀ : ℝ) + 5 := by
    have hc : (Nat.ceil (3 * (Real.log (z₀ : ℝ) + 1)) : ℝ) < 3 * (Real.log (z₀ : ℝ) + 1) + 1 :=
      Nat.ceil_lt_add_one (by linarith [hlogz_pos])
    dsimp only [k]; push_cast; linarith
  have hP_params := box_params_ge hX100
  have hAB : boxP1 X - 1 ≤ boxP2 X := by omega
  have hbrun := (roughInterval_card_brun_bounds (A := boxP1 X - 1) (B := boxP2 X) (z := z₀) (k := k)
    hAB (by omega) hk_ge).1
  have hrough_eq : roughInterval (boxP1 X - 1) (boxP2 X) z₀ = boxRoughs X z₀ := by
    ext b; unfold roughInterval boxRoughs
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hP1 : 1 ≤ boxP1 X := by omega
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨by omega, h2⟩, fun q hq hlt => h3 q ⟨Finset.mem_range.mpr hlt, hq⟩⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨by omega, h2⟩, fun p hp => h3 p hp.2 (Finset.mem_range.mp hp.1)⟩
  rw [hrough_eq] at hbrun
  -- Bound `(1/2)^(2k) <= 1 / z₀^4 <= (1/2) * (128 / (log X)^(1/8))`
  have hhalf_le : ((1 : ℝ) / 2) ^ (2 * k) ≤ 64 / (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) := by
    have h2k_ge : (4 : ℝ) * Real.log (z₀ : ℝ) ≤ (2 * k : ℝ) * Real.log 2 := by
      have hlog2 : (2 : ℝ) / 3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith only [hk_ge, hlog2, hlogz_pos]
    have hpow_z : ((1 : ℝ) / 2) ^ (2 * k) ≤ 1 / (z₀ : ℝ) ^ (4 : ℕ) := by
      have h1 : Real.log (((1 : ℝ) / 2) ^ (2 * k)) ≤ Real.log (1 / (z₀ : ℝ) ^ (4 : ℕ)) := by
        rw [Real.log_pow, one_div, Real.log_inv, one_div, Real.log_inv, Real.log_pow]
        push_cast; linarith only [h2k_ge]
      exact (Real.log_le_log_iff (by positivity) (by positivity)).mp h1
    have hz4_ge : (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) ≤ (z₀ : ℝ) ^ (4 : ℕ) := by
      have hz_ge_log : Real.log (X : ℝ) ≤ (z₀ : ℝ) := by
        have h30 : (2 : ℝ) * Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 30 := by
          have : (Real.log (X : ℝ)) ^ 29 ≥ 2 := by
            have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (2 : ℝ) ≤ Real.log (X : ℝ)) 29
            linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ 29 by norm_num]
          nlinarith [show (Real.log (X : ℝ)) ^ 30 = Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ 29 by ring]
        linarith
      calc (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8)
          ≤ (Real.log (X : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = Real.log (X : ℝ) := Real.rpow_one _
        _ ≤ (z₀ : ℝ) := hz_ge_log
        _ ≤ (z₀ : ℝ) ^ (4 : ℕ) := le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ z₀)) (by norm_num)
    calc ((1 : ℝ) / 2) ^ (2 * k)
        ≤ 1 / (z₀ : ℝ) ^ (4 : ℕ) := hpow_z
      _ ≤ 1 / (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) :=
          one_div_le_one_div_of_le (by positivity) hz4_ge
      _ ≤ 64 / (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) :=
          div_le_div_of_nonneg_right (by norm_num) (by positivity)
  -- Bound `((2k+2) * z₀^(2k+1)) <= X^(1/8)`
  have herr_le : ((2 * k + 2 : ℕ) : ℝ) * (z₀ : ℝ) ^ (2 * k + 1) ≤ (X : ℝ) ^ ((1 : ℝ) / 8) := by
    have hlog_lhs : Real.log (((2 * k + 2 : ℕ) : ℝ) * (z₀ : ℝ) ^ (2 * k + 1)) ≤
        (1 : ℝ) / 8 * Real.log (X : ℝ) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have h1 : Real.log ((2 * k + 2 : ℕ) : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have h2 : ((2 * k + 2 : ℕ) : ℝ) ≤ 6 * Real.log (z₀ : ℝ) + 12 := by push_cast; linarith
      have h3 : ((2 * k + 1 : ℕ) : ℝ) ≤ 6 * Real.log (z₀ : ℝ) + 11 := by push_cast; linarith
      have hll_nn : 0 ≤ Real.log (Real.log (X : ℝ)) := Real.log_nonneg (by linarith)
      have h4 : Real.log (z₀ : ℝ) + 2 ≤ 30 * (Real.log (Real.log (X : ℝ)) + 10) := by linarith only [hlogz_le]
      have h5 : (6 * Real.log (z₀ : ℝ) + 12) + (6 * Real.log (z₀ : ℝ) + 11) * Real.log (z₀ : ℝ) ≤
          6000 * (Real.log (Real.log (X : ℝ)) + 10) ^ 2 := by
        nlinarith only [h4, hlogz_pos, hll_nn]
      have hmul3 : ((2 * k + 1 : ℕ) : ℝ) * Real.log (z₀ : ℝ) ≤ (6 * Real.log (z₀ : ℝ) + 11) * Real.log (z₀ : ℝ) :=
        mul_le_mul_of_nonneg_right h3 hlogz_pos.le
      linarith only [h1, h2, hmul3, h5, hbrunX]
    have hlog_rhs : Real.log ((X : ℝ) ^ ((1 : ℝ) / 8)) = (1 : ℝ) / 8 * Real.log (X : ℝ) := by
      rw [Real.log_rpow hXpos]
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp (hlog_lhs.trans_eq hlog_rhs.symm)
  -- Lower bound `boxP2 X - (boxP1 X - 1) >= X^(1/4) / 8` and `boxK X >= X^(1/2) / 8`
  have hX14_big : (1000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : (1000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 8) := by linarith
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num))
  have hL_ge : (X : ℝ) ^ ((1 : ℝ) / 4) / 8 ≤ ((boxP2 X - (boxP1 X - 1) : ℕ) : ℝ) := by
    have hP2_ge : (X : ℝ) ^ ((1 : ℝ) / 4) / 2 - 2 ≤ (boxP2 X : ℝ) := by
      unfold boxP2
      have hfl := Nat.sub_one_lt_floor ((X : ℝ) ^ ((1 : ℝ) / 4))
      have hmR : 2 * ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 2 : ℕ) : ℝ) +
          ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) % 2 : ℕ) : ℝ) =
          (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) := by
        exact_mod_cast Nat.div_add_mod (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4))) 2
      have hmod : ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) % 2 : ℕ) : ℝ) ≤ 1 := by
        exact_mod_cast (by omega : Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) % 2 ≤ 1)
      linarith
    have hP1_le : (boxP1 X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) / 4 := by
      unfold boxP1
      have hdiv : ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4 : ℕ) : ℝ) ≤
          (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) / 4 := by
        rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self _ 4
      linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4))]
    rw [Nat.cast_sub hAB, Nat.cast_sub (by omega : 1 ≤ boxP1 X), Nat.cast_one]
    linarith
  have hK_ge : (X : ℝ) ^ ((1 : ℝ) / 2) / 8 ≤ (boxK X : ℝ) := by
    unfold boxK
    have hsq : Real.sqrt (X : ℝ) - 1 ≤ (Nat.sqrt X : ℝ) := by
      have hlt : X < (Nat.sqrt X + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt X
      have hltR : (X : ℝ) < ((Nat.sqrt X : ℝ) + 1) ^ 2 := by exact_mod_cast hlt
      have hs := Real.sqrt_lt_sqrt hXpos.le hltR
      rw [Real.sqrt_sq (by positivity)] at hs; linarith
    have hmR : 4 * ((Nat.sqrt X / 4 : ℕ) : ℝ) + ((Nat.sqrt X % 4 : ℕ) : ℝ) = (Nat.sqrt X : ℝ) := by
      exact_mod_cast Nat.div_add_mod (Nat.sqrt X) 4
    have hmod : ((Nat.sqrt X % 4 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : Nat.sqrt X % 4 ≤ 3)
    have hbig : (100 : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hXpos.le]; exact_mod_cast (by omega : 10000 ≤ X)
    rw [Real.sqrt_eq_rpow] at hsq hbig; linarith
  have hR_ge : 8 * (X : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) - (X : ℝ) ^ ((1 : ℝ) / 8) ≤
      ((boxRoughs X z₀).card : ℝ) := by
    have hdiff_ge : 64 / (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) ≤ allPrimesProd z₀ - ((1 : ℝ) / 2) ^ (2 * k) := by
      linarith only [hall_ge, hhalf_le,
        show 128 / (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) - 64 / (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) =
          64 / (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) by ring]
    have hmul : ((X : ℝ) ^ ((1 : ℝ) / 4) / 8) * (64 / (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8)) ≤
        ((boxP2 X - (boxP1 X - 1) : ℕ) : ℝ) * (allPrimesProd z₀ - ((1 : ℝ) / 2) ^ (2 * k)) :=
      mul_le_mul hL_ge hdiff_ge (by positivity) (by positivity)
    have hrw : ((X : ℝ) ^ ((1 : ℝ) / 4) / 8) * (64 / (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8)) =
        8 * (X : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) := by ring
    linarith only [hbrun, herr_le, hmul, hrw]
  have hX8_small : (X : ℝ) ^ ((1 : ℝ) / 8) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : (X : ℝ) ^ ((1 : ℝ) / 8) * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) ≤
        (X : ℝ) ^ ((1 : ℝ) / 8) * (X : ℝ) ^ ((1 : ℝ) / 16) :=
      mul_le_mul_of_nonneg_left hX16 (by positivity)
    have h2 : (X : ℝ) ^ ((1 : ℝ) / 8) * (X : ℝ) ^ ((1 : ℝ) / 16) = (X : ℝ) ^ ((3 : ℝ) / 16) := by
      rw [← Real.rpow_add hXpos]; congr 1; norm_num
    have h3 : (X : ℝ) ^ ((3 : ℝ) / 16) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num)
    linarith only [h1, h2, h3]
  have hR_ge2 : 7 * (X : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) ≤ ((boxRoughs X z₀).card : ℝ) := by
    have hrw : 8 * (X : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) -
        (X : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) =
        7 * (X : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) := by ring
    linarith only [hR_ge, hX8_small, hrw]
  -- Multiply by `boxK X >= X^(1/2) / 8` and use `(log X)^(1/8) >= 2`
  have hlog8_ge2 : (2 : ℝ) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) := by
    have h2 : (2 : ℝ) ^ (8 : ℕ) ≤ Real.log (X : ℝ) := by linarith only [hlogM, show (2 : ℝ) ^ (8 : ℕ) = 256 by norm_num]
    have hs := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 8)
    rw [← Real.rpow_natCast (2 : ℝ) 8, ← Real.rpow_mul (by norm_num)] at hs
    norm_num at hs; exact hs
  have hlog_cmp : (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) * 2 ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) := by
    have hm : (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) =
        (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hlog_pos]; congr 1; norm_num
    nlinarith only [hm, hlog8_ge2, Real.rpow_nonneg hlog_pos.le ((1 : ℝ) / 8)]
  unfold boxRoughMainTerm
  have hmul_KR := mul_le_mul hK_ge hR_ge2 (by positivity) (by positivity)
  have hX34 : (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 4) = (X : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_add hXpos]; congr 1; norm_num
  calc (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4)
      ≤ (X : ℝ) ^ ((3 : ℝ) / 4) / ((Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) * 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_cmp
    _ ≤ (7 / 8) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8)) := by
        have hnn : 0 ≤ (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) := by positivity
        linarith [show (X : ℝ) ^ ((3 : ℝ) / 4) / ((Real.log (X : ℝ)) ^ ((1 : ℝ) / 8) * 2) =
          (1 / 2) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8)) by ring]
    _ = ((X : ℝ) ^ ((1 : ℝ) / 2) / 8) * (7 * (X : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (X : ℝ)) ^ ((1 : ℝ) / 8)) := by
        rw [← hX34]; ring
    _ ≤ (boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ) := hmul_KR

end MainTermLowerBound

/-! ## Section 3: Exact Dyadic Partitions for `annulusBoxIntegral` and `boxRoughCount` -/

section DyadicPartitions

/-- Any circle `{u : ℝ × ℝ | u.1^2 + u.2^2 = R}` has 2D Lebesgue measure zero. -/
lemma volume_circle_eq_zero (R : ℝ) :
    volume {u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 = R} = 0 := by
  have hmeas : MeasurableSet {u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 = R} := by
    have hcont : Continuous (fun u : ℝ × ℝ => u.1 ^ 2 + u.2 ^ 2) :=
      (continuous_fst.pow 2).add (continuous_snd.pow 2)
    exact isClosed_eq hcont continuous_const |>.measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  have hsec : ∀ x : ℝ, volume (Prod.mk x ⁻¹' {u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 = R}) = 0 := by
    intro x
    have hsub : Prod.mk x ⁻¹' {u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 = R} ⊆
        {Real.sqrt (R - x ^ 2), -Real.sqrt (R - x ^ 2)} := by
      intro y hy
      have hy' : x ^ 2 + y ^ 2 = R := hy
      have hsq : y ^ 2 = R - x ^ 2 := by linarith
      have hnn : 0 ≤ R - x ^ 2 := by linarith [sq_nonneg y]
      have hsq2 : y ^ 2 = (Real.sqrt (R - x ^ 2)) ^ 2 := by rw [Real.sq_sqrt hnn]; exact hsq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq2 with h | h
      · exact Or.inl h
      · exact Or.inr h
    exact measure_mono_null hsub (Set.Finite.measure_zero (Set.toFinite _) _)
  have hsec2 : ∀ x : ℝ, volume {a : ℝ | x ^ 2 + a ^ 2 = R} = 0 := hsec
  simp [hsec2]

/-- Exact dyadic annulus decomposition for `annulusBoxIntegral X z₀ H (2^i) d`:
when `2^i_lo * d <= (boxP1 X - 1)^4` and `(2 * boxK X)^2 + (boxP2 X)^4 <= 2^(i_hi + 1) * d`,
the sum of `annulusBoxIntegral X z₀ H (2^i) d` over `i ∈ Icc i_lo i_hi` equals
`(2 * boxK X - 2) * (boxRoughs X z₀).card`. -/
theorem sum_annulusBoxIntegral_eq_boxDensityUnit {X z₀ H d i_lo i_hi : ℕ}
    (hX : 100000 ≤ X) (hH : 1 ≤ H) (hH4 : 4 * H ≤ boxP2 X - (boxP1 X - 1))
    (hd : 1 ≤ d) (hlo_le : i_lo ≤ i_hi)
    (hlo : ((2 ^ i_lo : ℕ) : ℝ) * (d : ℝ) ≤ ((boxP1 X - 1 : ℕ) : ℝ) ^ 4)
    (hhi : (2 * (boxK X : ℝ)) ^ 2 + (boxP2 X : ℝ) ^ 4 ≤ ((2 ^ (i_hi + 1) : ℕ) : ℝ) * (d : ℝ)) :
    (∑ i ∈ Finset.Icc i_lo i_hi, annulusBoxIntegral X z₀ H (2 ^ i) d) =
      (2 * (boxK X : ℝ) - 2) * ((boxRoughs X z₀).card : ℝ) := by
  have hint_unit : Integrable (boxDensityUnit X z₀ H) volume := by
    have h1 := boxDensityF_integrable (X := X) (z₀ := z₀) (H := H) (w := 1) (by decide)
    have heq : boxDensityF X z₀ H 1 = boxDensityUnit X z₀ H := by
      ext u; rw [boxDensityF_eq_unit]; unfold reProdR imProdR; simp
    rwa [heq] at h1
  let A : ℕ → Set (ℝ × ℝ) := fun i =>
    {u : ℝ × ℝ | ((2 ^ i : ℕ) : ℝ) * (d : ℝ) ≤ u.1 ^ 2 + u.2 ^ 2 ∧
      u.1 ^ 2 + u.2 ^ 2 ≤ 2 * ((2 ^ i : ℕ) : ℝ) * (d : ℝ)}
  have hmeas_A : ∀ i : ℕ, MeasurableSet (A i) := fun i => by
    have hcont : Continuous (fun u : ℝ × ℝ => u.1 ^ 2 + u.2 ^ 2) :=
      (continuous_fst.pow 2).add (continuous_snd.pow 2)
    exact (isClosed_le continuous_const hcont).measurableSet.inter
      (isClosed_le hcont continuous_const).measurableSet
  have hint_A : ∀ i ∈ Finset.Icc i_lo i_hi,
      Integrable (fun u : ℝ × ℝ =>
        if ((2 ^ i : ℕ) : ℝ) * (d : ℝ) ≤ u.1 ^ 2 + u.2 ^ 2 ∧
           u.1 ^ 2 + u.2 ^ 2 ≤ 2 * ((2 ^ i : ℕ) : ℝ) * (d : ℝ) then
          boxDensityUnit X z₀ H u else 0) volume := fun i _ => by
    have heq : (fun u : ℝ × ℝ =>
        if ((2 ^ i : ℕ) : ℝ) * (d : ℝ) ≤ u.1 ^ 2 + u.2 ^ 2 ∧
           u.1 ^ 2 + u.2 ^ 2 ≤ 2 * ((2 ^ i : ℕ) : ℝ) * (d : ℝ) then
          boxDensityUnit X z₀ H u else 0) = (A i).indicator (boxDensityUnit X z₀ H) := by
      ext u
      by_cases h : ((2 ^ i : ℕ) : ℝ) * (d : ℝ) ≤ u.1 ^ 2 + u.2 ^ 2 ∧
          u.1 ^ 2 + u.2 ^ 2 ≤ 2 * ((2 ^ i : ℕ) : ℝ) * (d : ℝ)
      · rw [ite_eq_left h, Set.indicator_of_mem h]
      · rw [ite_eq_right h, Set.indicator_of_notMem h]
    rw [heq]; exact hint_unit.indicator (hmeas_A i)
  rw [← integral_boxDensityUnit_eq hX hH hH4]
  unfold annulusBoxIntegral
  rw [← integral_finsetSum _ hint_A]
  refine integral_congr_ae ?_
  set bad : Set (ℝ × ℝ) := ⋃ j ∈ Finset.Icc i_lo (i_hi + 1),
    {u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 = ((2 ^ j : ℕ) : ℝ) * (d : ℝ)}
  have hbad_zero : volume bad = 0 :=
    (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun j _ => volume_circle_eq_zero _
  filter_upwards [compl_mem_ae_iff.mpr hbad_zero] with u hu
  have hu_ne : ∀ j ∈ Finset.Icc i_lo (i_hi + 1), u.1 ^ 2 + u.2 ^ 2 ≠ ((2 ^ j : ℕ) : ℝ) * (d : ℝ) := by
    intro j hj heq; exact hu (Set.mem_biUnion hj heq)
  by_cases hsupp : boxDensityUnit X z₀ H u = 0
  · rw [hsupp]; exact Finset.sum_eq_zero fun i _ => by split_ifs <;> rfl
  · have hu_bounds : ((boxP1 X - 1 : ℕ) : ℝ) ^ 4 ≤ u.1 ^ 2 + u.2 ^ 2 ∧
        u.1 ^ 2 + u.2 ^ 2 ≤ (2 * (boxK X : ℝ)) ^ 2 + (boxP2 X : ℝ) ^ 4 := by
      unfold boxDensityUnit at hsupp
      by_cases hre : (2 : ℝ) ≤ u.1 ∧ u.1 ≤ 2 * (boxK X : ℝ)
      · rw [ite_eq_left hre] at hsupp
        have hex : ∃ j ∈ Finset.range H,
            (subLeft X H j : ℝ) ^ 2 < u.2 ∧ u.2 ≤ (subRight X H j : ℝ) ^ 2 := by
          by_contra hall; push Not at hall
          apply hsupp; exact Finset.sum_eq_zero fun j hj => by
            rw [ite_eq_right]; intro h; exact absurd h.2 (not_le.mpr (hall j hj h.1))
        rcases hex with ⟨j, hj, hlo_j, hhi_j⟩
        have hj_lt : j < H := Finset.mem_range.mp hj
        have hL_ge : ((boxP1 X - 1 : ℕ) : ℝ) ≤ (subLeft X H j : ℝ) := by
          unfold subLeft; exact_mod_cast Nat.le_add_right (boxP1 X - 1) _
        have hR_le : (subRight X H j : ℝ) ≤ (boxP2 X : ℝ) := by
          unfold subRight
          have hstep : (j + 1) * (boxP2 X - (boxP1 X - 1)) / H ≤ boxP2 X - (boxP1 X - 1) := by
            refine Nat.div_le_of_le_mul ?_
            exact Nat.mul_le_mul_right _ (by omega : j + 1 ≤ H)
          have hP1 : boxP1 X - 1 ≤ boxP2 X := by have := box_params_ge hX; omega
          exact_mod_cast (by omega : boxP1 X - 1 + (j + 1) * (boxP2 X - (boxP1 X - 1)) / H ≤ boxP2 X)
        have hu2_lo : ((boxP1 X - 1 : ℕ) : ℝ) ^ 2 ≤ u.2 :=
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hL_ge 2).trans hlo_j.le
        have hu2_hi : u.2 ≤ (boxP2 X : ℝ) ^ 2 :=
          hhi_j.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le 2)
        have hu1_sq : u.1 ^ 2 ≤ (2 * (boxK X : ℝ)) ^ 2 := pow_le_pow_left₀ (by linarith) hre.2 2
        have hu2_sq_lo : ((boxP1 X - 1 : ℕ) : ℝ) ^ 4 ≤ u.2 ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hu2_lo 2
          linarith [show (((boxP1 X - 1 : ℕ) : ℝ) ^ 2) ^ 2 = ((boxP1 X - 1 : ℕ) : ℝ) ^ 4 by ring]
        have hu2_sq_hi : u.2 ^ 2 ≤ (boxP2 X : ℝ) ^ 4 := by
          have h1 := pow_le_pow_left₀ (by linarith [sq_nonneg ((boxP1 X - 1 : ℕ) : ℝ)]) hu2_hi 2
          linarith [show ((boxP2 X : ℝ) ^ 2) ^ 2 = (boxP2 X : ℝ) ^ 4 by ring]
        exact ⟨by linarith [sq_nonneg u.1], by linarith⟩
      · rw [ite_eq_right hre] at hsupp; exact absurd rfl hsupp
    set r : ℝ := u.1 ^ 2 + u.2 ^ 2
    have hr_lo : ((2 ^ i_lo : ℕ) : ℝ) * (d : ℝ) < r :=
      lt_of_le_of_ne (hlo.trans hu_bounds.1) (hu_ne i_lo (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).symm
    have hr_hi : r < ((2 ^ (i_hi + 1) : ℕ) : ℝ) * (d : ℝ) :=
      lt_of_le_of_ne (hu_bounds.2.trans hhi) (hu_ne (i_hi + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
    -- Pick the largest `i ∈ Icc i_lo i_hi` with `2^i * d < r`
    set S_le := (Finset.Icc i_lo i_hi).filter (fun i => ((2 ^ i : ℕ) : ℝ) * (d : ℝ) < r)
    have hSne : S_le.Nonempty := ⟨i_lo, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hlo_le⟩, hr_lo⟩⟩
    set i₀ := S_le.max' hSne
    have hi₀_mem : i₀ ∈ S_le := Finset.max'_mem S_le hSne
    have hi₀_Icc : i₀ ∈ Finset.Icc i_lo i_hi := (Finset.mem_filter.mp hi₀_mem).1
    have hi₀_lo : ((2 ^ i₀ : ℕ) : ℝ) * (d : ℝ) < r := (Finset.mem_filter.mp hi₀_mem).2
    have hi₀_hi : r < 2 * ((2 ^ i₀ : ℕ) : ℝ) * (d : ℝ) := by
      have hpow_succ : 2 * ((2 ^ i₀ : ℕ) : ℝ) * (d : ℝ) = ((2 ^ (i₀ + 1) : ℕ) : ℝ) * (d : ℝ) := by
        push_cast [pow_succ]; ring
      rw [hpow_succ]
      have hne := hu_ne (i₀ + 1) (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hi₀_Icc).1; omega,
        by have := (Finset.mem_Icc.mp hi₀_Icc).2; omega⟩)
      by_cases hlast : i₀ = i_hi
      · rwa [hlast]
      · have hnotmem : i₀ + 1 ∉ S_le := fun hm => by
          have hle := Finset.le_max' S_le (i₀ + 1) hm; omega
        have hnotlt : ¬ ((2 ^ (i₀ + 1) : ℕ) : ℝ) * (d : ℝ) < r := fun hlt =>
          hnotmem (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hi₀_Icc).1; omega,
            by have := (Finset.mem_Icc.mp hi₀_Icc).2; omega⟩, hlt⟩)
        exact lt_of_le_of_ne (not_lt.mp hnotlt) hne
    rw [Finset.sum_eq_single i₀]
    · exact ite_eq_left ⟨hi₀_lo.le, hi₀_hi.le⟩
    · intro i hi hne
      rw [ite_eq_right]
      rintro ⟨h1, h2⟩
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : i + 1 ≤ i₀ := hlt
        have hpow : ((2 ^ (i + 1) : ℕ) : ℝ) ≤ ((2 ^ i₀ : ℕ) : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) hle
        have hmul : 2 * ((2 ^ i : ℕ) : ℝ) * (d : ℝ) ≤ ((2 ^ i₀ : ℕ) : ℝ) * (d : ℝ) := by
          have : 2 * ((2 ^ i : ℕ) : ℝ) = ((2 ^ (i + 1) : ℕ) : ℝ) := by push_cast [pow_succ]; ring
          rw [this]; exact mul_le_mul_of_nonneg_right hpow hd_pos.le
        linarith
      · have hle : i₀ + 1 ≤ i := hgt
        have hpow : ((2 ^ (i₀ + 1) : ℕ) : ℝ) ≤ ((2 ^ i : ℕ) : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) hle
        have hmul : 2 * ((2 ^ i₀ : ℕ) : ℝ) * (d : ℝ) ≤ ((2 ^ i : ℕ) : ℝ) * (d : ℝ) := by
          have : 2 * ((2 ^ i₀ : ℕ) : ℝ) = ((2 ^ (i₀ + 1) : ℕ) : ℝ) := by push_cast [pow_succ]; ring
          rw [this]; exact mul_le_mul_of_nonneg_right hpow hd_pos.le
        linarith
    · intro hnot; exact absurd hi₀_Icc hnot

/-- Exact dyadic partition of `boxRoughCount X z₀ (m * d)` over `M = 2^i` (`i ∈ Icc i_lo i_hi`)
for any odd `d >= 1` when `1 <= i_lo <= i_hi`, `2^i_lo * d < (boxP1 X)^4`, and `X < 2^(i_hi + 1) * d`.
Since every `n = (2k)^2 + b^4` is odd, `m = n / d` is odd and never hits the even boundary `2^i`. -/
theorem boxRoughCount_dyadic_partition {X z₀ d i_lo i_hi : ℕ}
    (hX : 100000 ≤ X) (hz₀ : 3 ≤ z₀) (hd : 1 ≤ d)
    (hilo1 : 1 ≤ i_lo)
    (hlo : 2 ^ i_lo * d < (boxP1 X) ^ 4)
    (hhi : X < 2 ^ (i_hi + 1) * d) :
    ((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughCount X z₀ n : ℕ) : ℝ) =
      ∑ i ∈ Finset.Icc i_lo i_hi,
        ∑ m ∈ Finset.Icc (2 ^ i) (2 * 2 ^ i),
          if 2 ≤ m * d ∧ m * d ≤ X then (boxRoughCount X z₀ (m * d) : ℝ) else 0 := by
  have hodd_of_pos : ∀ n : ℕ, 0 < boxRoughCount X z₀ n →
      Odd n ∧ (boxP1 X) ^ 4 ≤ n ∧ n ≤ X ∧ 2 ≤ n := by
    intro n hpos
    unfold boxRoughCount at hpos
    rcases Finset.card_pos.mp hpos with ⟨⟨k, b⟩, hmem⟩
    rcases Finset.mem_filter.mp hmem with ⟨hP, heq⟩
    rcases Finset.mem_product.mp hP with ⟨hkI, hbR⟩
    have hbnd := box_pair_bounds_and_odd hX hz₀ hkI hbR
    have hbI := Finset.mem_Icc.mp (mem_boxRoughs_iff.mp hbR).1
    have hge4 : (boxP1 X) ^ 4 ≤ (2 * k) ^ 2 + b ^ 4 := by
      have : (boxP1 X) ^ 4 ≤ b ^ 4 := Nat.pow_le_pow_left hbI.1 4
      omega
    have hodd_n : Odd ((2 * k) ^ 2 + b ^ 4) := by
      rcases hbnd.2.2 with ⟨u, hu⟩
      have hb4 : Odd (b ^ 4) := hbnd.2.2.pow
      rcases hb4 with ⟨v, hv⟩
      exact ⟨2 * k ^ 2 + v, by rw [hv]; ring⟩
    exact ⟨heq ▸ hodd_n, heq ▸ hge4, heq ▸ hbnd.2.1, heq ▸ hbnd.1⟩
  -- Rewrite LHS as sum over `m ∈ Icc 1 (X / d)` of `if 2 ≤ m * d ∧ m * d ≤ X then boxRoughCount (m * d) else 0`
  have hLHS_m : ((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughCount X z₀ n : ℕ) : ℝ) =
      ∑ m ∈ Finset.Icc 1 (X / d),
        if 2 ≤ m * d ∧ m * d ≤ X then (boxRoughCount X z₀ (m * d) : ℝ) else 0 := by
    rw [Nat.cast_sum, ← Finset.sum_filter]
    refine Finset.sum_bij (fun n _ => n / d) ?_ ?_ ?_ ?_
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, hdvd⟩
      have hnI' := Finset.mem_Icc.mp hnI
      have hmul : (n / d) * d = n := Nat.div_mul_cancel hdvd
      have hm1 : 1 ≤ n / d := by by_contra h0; push Not at h0; interval_cases (n / d); simp at hmul; omega
      have hm_le : n / d ≤ X / d := Nat.div_le_div_right hnI'.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hm_le⟩, hmul.symm ▸ hnI'.1, hmul.symm ▸ hnI'.2⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      have h1 := Nat.div_mul_cancel (Finset.mem_filter.mp hn₁).2
      have h2 := Nat.div_mul_cancel (Finset.mem_filter.mp hn₂).2
      rw [← h1, ← h2, heq]
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨_, hlo2, hhiX⟩
      exact ⟨m * d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo2, hhiX⟩, ⟨m, mul_comm m d⟩⟩,
        Nat.mul_div_cancel m (by omega)⟩
    · intro n hn; rw [Nat.div_mul_cancel (Finset.mem_filter.mp hn).2]
  rw [hLHS_m]
  -- Swap RHS and show each odd `m` with `boxRoughCount (m * d) > 0` lies in a unique `Icc (2^i) (2 * 2^i)`
  have hRHS_eq :
      (∑ i ∈ Finset.Icc i_lo i_hi,
        ∑ m ∈ Finset.Icc (2 ^ i) (2 * 2 ^ i),
          if 2 ≤ m * d ∧ m * d ≤ X then (boxRoughCount X z₀ (m * d) : ℝ) else 0) =
      ∑ i ∈ Finset.Icc i_lo i_hi,
        ∑ m ∈ Finset.Icc 1 (X / d),
          if 2 ^ i ≤ m ∧ m ≤ 2 * 2 ^ i ∧ 2 ≤ m * d ∧ m * d ≤ X then
            (boxRoughCount X z₀ (m * d) : ℝ)
          else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (∑ m ∈ Finset.Icc (2 ^ i) (2 * 2 ^ i),
          if 2 ≤ m * d ∧ m * d ≤ X then (boxRoughCount X z₀ (m * d) : ℝ) else 0) =
        ∑ m ∈ (Finset.Icc (2 ^ i) (2 * 2 ^ i)).filter (fun m => 2 ≤ m * d ∧ m * d ≤ X),
          (boxRoughCount X z₀ (m * d) : ℝ) := (Finset.sum_filter _ _).symm
    have h2 : (∑ m ∈ Finset.Icc 1 (X / d),
          if 2 ^ i ≤ m ∧ m ≤ 2 * 2 ^ i ∧ 2 ≤ m * d ∧ m * d ≤ X then
            (boxRoughCount X z₀ (m * d) : ℝ)
          else 0) =
        ∑ m ∈ (Finset.Icc 1 (X / d)).filter (fun m => 2 ^ i ≤ m ∧ m ≤ 2 * 2 ^ i ∧ 2 ≤ m * d ∧ m * d ≤ X),
          (boxRoughCount X z₀ (m * d) : ℝ) := (Finset.sum_filter _ _).symm
    rw [h1, h2]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext m; simp only [Finset.mem_filter, Finset.mem_Icc]
    have h2i_pos : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by norm_num)
    constructor
    · rintro ⟨⟨hm1, hm2⟩, hlo2, hhiX⟩
      exact ⟨⟨by omega, (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr hhiX⟩, hm1, hm2, hlo2, hhiX⟩
    · rintro ⟨_, hm1, hm2, hlo2, hhiX⟩
      exact ⟨⟨hm1, hm2⟩, hlo2, hhiX⟩
  rw [hRHS_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hcond : 2 ≤ m * d ∧ m * d ≤ X
  · rw [ite_eq_left hcond]
    by_cases hcnt0 : boxRoughCount X z₀ (m * d) = 0
    · rw [hcnt0, Nat.cast_zero]
      symm; exact Finset.sum_eq_zero fun i _ => by split_ifs <;> simp
    · have hpos : 0 < boxRoughCount X z₀ (m * d) := Nat.pos_of_ne_zero hcnt0
      rcases hodd_of_pos (m * d) hpos with ⟨hodd_md, hge4, hleX, _⟩
      have hodd_m : Odd m := (Nat.odd_mul.mp hodd_md).1
      have hm_gt_lo : 2 ^ i_lo < m := by nlinarith
      have hm_lt_hi : m < 2 ^ (i_hi + 1) := by nlinarith
      have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hm_gt_lo
      set i₀ := Nat.log 2 m
      have hi₀_lo : i_lo ≤ i₀ := Nat.le_log_of_pow_le (by norm_num) hm_gt_lo.le
      have hi₀_hi : i₀ ≤ i_hi := by
        by_contra hgt
        have h1 : 2 ^ (i_hi + 1) ≤ 2 ^ i₀ := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 2 ^ i₀ ≤ m := Nat.pow_log_le_self 2 hm_pos.ne'
        omega
      have hi₀_Icc : i₀ ∈ Finset.Icc i_lo i_hi := Finset.mem_Icc.mpr ⟨hi₀_lo, hi₀_hi⟩
      have hm_in : 2 ^ i₀ ≤ m ∧ m ≤ 2 * 2 ^ i₀ :=
        ⟨Nat.pow_log_le_self 2 hm_pos.ne', by
          have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
          have heq : 2 ^ (i₀ + 1) = 2 * 2 ^ i₀ := by rw [pow_succ']
          change m < 2 ^ (i₀ + 1) at hlt
          omega⟩
      symm
      rw [Finset.sum_eq_single i₀]
      · exact ite_eq_left ⟨hm_in.1, hm_in.2, hcond.1, hcond.2⟩
      · intro i hi hne
        rw [ite_eq_right]
        rintro ⟨h1, h2, _, _⟩
        have hi1 : 1 ≤ i := le_trans hilo1 (Finset.mem_Icc.mp hi).1
        have hev_pow : ∀ j : ℕ, 1 ≤ j → Even (2 ^ j) := fun j hj => by
          rw [← Nat.sub_add_cancel hj, pow_succ']; exact even_two_mul _
        have hne_lo : m ≠ 2 ^ i := fun heq => (Nat.not_even_iff_odd.mpr hodd_m) (heq ▸ hev_pow i hi1)
        have hne_hi : m ≠ 2 * 2 ^ i := fun heq => (Nat.not_even_iff_odd.mpr hodd_m) (heq ▸ even_two_mul _)
        have hlt_m : 2 ^ i < m := by omega
        have hm_lt : m < 2 ^ (i + 1) := by rw [pow_succ']; omega
        have hi_eq : i = i₀ := by
          have hge : i ≤ i₀ := Nat.le_log_of_pow_le (by norm_num) hlt_m.le
          have hle : i₀ ≤ i := by
            by_contra hgt'
            have hp1 : 2 ^ (i + 1) ≤ 2 ^ i₀ := Nat.pow_le_pow_right (by norm_num) (by omega)
            have hp2 : 2 ^ i₀ ≤ m := Nat.pow_log_le_self 2 (by omega)
            omega
          omega
        exact hne hi_eq
      · intro hnot; exact absurd hi₀_Icc hnot
  · rw [ite_eq_right hcond]
    symm; exact Finset.sum_eq_zero fun i _ => ite_eq_right (fun h => hcond ⟨h.2.2.1, h.2.2.2⟩)

end DyadicPartitions

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
