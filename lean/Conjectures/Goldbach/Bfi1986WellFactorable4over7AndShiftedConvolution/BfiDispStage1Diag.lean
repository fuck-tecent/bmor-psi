import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiDispStage1

/-!
Layer 2C (Part 2 — `BfiDispStage1Diag`):
Complete clearance of Diagonal 1 (`k₁ = k₂`) and large `c_k = gcd(k₁, k₂) ≥ ⌊X^(ε/20)⌋₊`
in `stage1S1Bfi - stage1M1Bfi` for 2-fold BFI `4/7 - ε` and signed `a : ℤ`, reducing
`S_1 - M_1` cleanly to `stage1S1GoodBfi - stage1M1GoodBfi` with power-saving error
`(1/16) * (M₁ K₁² / D₁) * X^(-ε/40)`.
-/

namespace Bfi47

open Finset ArithmeticFunction Filter Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap Classical

noncomputable section

/-- The good off-diagonal (`k₁ ≠ k₂` and `Nat.gcd k₁ k₂ < C₀`) part of `stage1S1Bfi`. -/
def stage1S1GoodBfi (a : ℤ) (M₁ C₀ : ℕ) (Dset Rset : Finset ℕ) (γr : ℕ → ℝ) (K₁ K₂ : ℕ) (β : ℕ → ℂ) : ℂ :=
  ∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
    ((γr r₁ * γr r₂ : ℝ) : ℂ) *
      ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
        ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
          if k₁ ≠ k₂ ∧ Nat.gcd k₁ k₂ < C₀ ∧ k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂) then
            β k₁ * starRingEnd ℂ (β k₂) *
              ∑ m ∈ Finset.Icc 1 (3 * M₁),
                if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                   (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then
                  dispPhiS ((m : ℝ) / (M₁ : ℝ))
                else 0
          else 0

/-- The good off-diagonal (`k₁ ≠ k₂` and `Nat.gcd k₁ k₂ < C₀`) part of `stage1M1Bfi`. -/
def stage1M1GoodBfi (M₁ C₀ : ℕ) (Dset Rset : Finset ℕ) (γr : ℕ → ℝ) (K₁ K₂ : ℕ) (β : ℕ → ℂ) : ℂ :=
  (M₁ : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
    ∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
      let g := Nat.gcd r₁ r₂
      ((γr r₁ * γr r₂ * ((g : ℝ) / ((d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ))) : ℝ) : ℂ) *
        ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
          ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
            if k₁ ≠ k₂ ∧ Nat.gcd k₁ k₂ < C₀ ∧ k₁ % (d * g) = k₂ % (d * g) then
              β k₁ * starRingEnd ℂ (β k₂)
            else 0

/-- Helper: number of integers `m ∈ Icc 1 R` with `(d : ℤ) ∣ (m * k : ℤ) - a` (when `k.Coprime d`) is `≤ R / d + 1`. -/
theorem card_Icc_mul_dvd_sub_le {a : ℤ} {k d R : ℕ} (hd : 1 ≤ d) (hcop : k.Coprime d) :
    ((Finset.Icc 1 R).filter (fun m : ℕ => (d : ℤ) ∣ (((m * k : ℕ) : ℤ) - a))).card ≤ R / d + 1 := by
  set S := (Finset.Icc 1 R).filter (fun m : ℕ => (d : ℤ) ∣ (((m * k : ℕ) : ℤ) - a))
  by_cases hne : S.Nonempty
  · obtain ⟨m₀, hm₀, hmin⟩ := S.exists_min_image id hne
    have hsub : S ⊆ (Finset.range (R / d + 1)).image (fun j => m₀ + j * d) := by
      intro m hm
      have hle0 : m₀ ≤ m := hmin m hm
      have hmodZ : ((m * k : ℕ) : ℤ) ≡ ((m₀ * k : ℕ) : ℤ) [ZMOD d] :=
        (dvd_sub_iff_modEqZ.mp (Finset.mem_filter.mp hm).2).trans
          (dvd_sub_iff_modEqZ.mp (Finset.mem_filter.mp hm₀).2).symm
      have hmod : m % d = m₀ % d :=
        Nat.ModEq.cancel_right_of_coprime hcop.symm (Int.natCast_modEq_iff.mp hmodZ)
      obtain ⟨j, hj⟩ : d ∣ m - m₀ := (Nat.modEq_iff_dvd' hle0).mp hmod.symm
      have hm_eq : m = m₀ + j * d := by rw [mul_comm] at hj; omega
      have hm_hi : m ≤ R := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
      have hj_le : j ≤ R / d :=
        (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by omega)
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le), hm_eq.symm⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

/-- Helper: `∑_{c ∈ Icc C₀ U} 1 / c² ≤ 2 / C₀` for `1 ≤ C₀`. -/
theorem sum_inv_sq_tail_le_bfi {C₀ U : ℕ} (hC₀ : 1 ≤ C₀) :
    (∑ c ∈ Finset.Icc C₀ U, (1 : ℝ) / ((c : ℝ) ^ 2)) ≤ 2 / (C₀ : ℝ) := by
  have hC₀_pos : (0 : ℝ) < (C₀ : ℝ) := by positivity
  by_cases hU : C₀ ≤ U
  · have hsplit : Finset.Icc C₀ U = insert C₀ (Finset.Icc (C₀ + 1) U) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hfirst : (1 : ℝ) / ((C₀ : ℝ) ^ 2) ≤ 1 / (C₀ : ℝ) := by
      rw [div_le_div_iff₀ (pow_pos hC₀_pos 2) hC₀_pos, one_mul, one_mul]
      have h1 : (1 : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast hC₀
      nlinarith only [h1]
    have hrest : (∑ c ∈ Finset.Icc (C₀ + 1) U, (1 : ℝ) / ((c : ℝ) ^ 2)) ≤ 1 / (C₀ : ℝ) := by
      have hterm : ∀ c ∈ Finset.Icc (C₀ + 1) U,
          (1 : ℝ) / ((c : ℝ) ^ 2) ≤ 1 / ((c - 1 : ℕ) : ℝ) - 1 / (c : ℝ) := by
        intro c hc
        have hc2 : 2 ≤ c := by have := (Finset.mem_Icc.mp hc).1; omega
        have hcR : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc2
        have hcpos : (0 : ℝ) < (c : ℝ) := by positivity
        have hcast : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_one]
        rw [hcast, div_sub_div _ _ (by linarith only [hcR] : (c : ℝ) - 1 ≠ 0) hcpos.ne']
        have hnum : 1 * (c : ℝ) - ((c : ℝ) - 1) * 1 = 1 := by ring
        rw [hnum]
        exact div_le_div_of_nonneg_left zero_le_one (mul_pos (by linarith only [hcR]) hcpos) (by nlinarith only [hcR])
      refine (Finset.sum_le_sum hterm).trans ?_
      have htele : ∀ K : ℕ, ∑ c ∈ Finset.Icc (C₀ + 1) (C₀ + K),
          (1 / ((c - 1 : ℕ) : ℝ) - 1 / (c : ℝ)) = 1 / (C₀ : ℝ) - 1 / ((C₀ + K : ℕ) : ℝ) := by
        intro K
        induction K with
        | zero => simp
        | succ k ih =>
          have h1 : Finset.Icc (C₀ + 1) (C₀ + (k + 1)) = insert (C₀ + k + 1) (Finset.Icc (C₀ + 1) (C₀ + k)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [h1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
          have h2 : C₀ + k + 1 - 1 = C₀ + k := by omega
          rw [h2]; push_cast; ring
      have heqU : U = C₀ + (U - C₀) := by omega
      conv_lhs => rw [heqU]
      rw [htele (U - C₀)]
      exact sub_le_self _ (by positivity)
    linarith only [hfirst, hrest, show (2 : ℝ) / (C₀ : ℝ) = 1 / (C₀ : ℝ) + 1 / (C₀ : ℝ) by ring]
  · have hemp : Finset.Icc C₀ U = ∅ := Finset.Icc_eq_empty hU
    rw [hemp, Finset.sum_empty]; positivity

/-- Count of off-diagonal pairs `(k₁, k₂) ∈ Icc K₁ K₂` coprime to `d` with `k₁ ≠ k₂`,
`C₀ ≤ Nat.gcd k₁ k₂`, and `k₁ % d = k₂ % d`: at most `32 K₁² / (D₁ C₀)`! -/
theorem card_badK_le_bfi {K₁ K₂ D₁ d C₀ : ℕ}
    (hK₁ : 1 ≤ K₁) (hK₂ : K₂ ≤ 2 * K₁) (hD₁ : 1 ≤ D₁) (hd : D₁ ≤ d) (hC₀ : 1 ≤ C₀) :
    let Kd := (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d)
    let BadK : Finset (ℕ × ℕ) := (Kd ×ˢ Kd).filter (fun p => p.1 ≠ p.2 ∧ C₀ ≤ Nat.gcd p.1 p.2 ∧ p.1 % d = p.2 % d)
    (BadK.card : ℝ) ≤ 32 * (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (C₀ : ℝ)) := by
  intro Kd BadK
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := by positivity
  have hd1 : 1 ≤ d := hD₁.trans hd
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := BadK) (t := Finset.Icc C₀ K₂) (f := fun p : ℕ × ℕ => Nat.gcd p.1 p.2)
    (fun p hp => by
      have h1 := (Finset.mem_filter.mp hp).1
      have h2 := (Finset.mem_filter.mp hp).2
      have hp1 := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).1
      exact Finset.mem_Icc.mpr ⟨h2.2.1, (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)).trans hp1.2⟩)
  have hfibR : (BadK.card : ℝ) = ∑ c ∈ Finset.Icc C₀ K₂,
      ((BadK.filter (fun p => Nat.gcd p.1 p.2 = c)).card : ℝ) := by exact_mod_cast hfib
  rw [hfibR]
  have hper_c : ∀ c ∈ Finset.Icc C₀ K₂,
      ((BadK.filter (fun p => Nat.gcd p.1 p.2 = c)).card : ℝ) ≤
        16 * (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (c : ℝ) ^ 2) := by
    intro c hc
    have hc1 : 1 ≤ c := hC₀.trans (Finset.mem_Icc.mp hc).1
    by_cases hcd_cop : c.Coprime d
    · set Fc := BadK.filter (fun p => Nat.gcd p.1 p.2 = c)
      let U := Finset.Icc 1 (K₂ / c)
      have hsub : Fc ⊆ (U.biUnion (fun u₁ =>
          ((U.filter (fun u₂ => u₂ ≠ u₁ ∧ u₂ % d = u₁ % d)).image (fun u₂ => (c * u₁, c * u₂))))) := by
        intro p hp
        obtain ⟨hpB, hgcd⟩ := Finset.mem_filter.mp hp
        obtain ⟨hprod, hne, _, hmod⟩ := Finset.mem_filter.mp hpB
        have hp1 := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hprod).1).1
        have hp2 := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hprod).2).1
        have hc_p1 : c ∣ p.1 := hgcd ▸ Nat.gcd_dvd_left p.1 p.2
        have hc_p2 : c ∣ p.2 := hgcd ▸ Nat.gcd_dvd_right p.1 p.2
        let u₁ := p.1 / c
        let u₂ := p.2 / c
        have hu1_eq : c * u₁ = p.1 := Nat.mul_div_cancel' hc_p1
        have hu2_eq : c * u₂ = p.2 := Nat.mul_div_cancel' hc_p2
        have hu1_mem : u₁ ∈ U := Finset.mem_Icc.mpr
          ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hc_p1) (by omega), Nat.div_le_div_right hp1.2⟩
        have hu2_mem : u₂ ∈ U := Finset.mem_Icc.mpr
          ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hc_p2) (by omega), Nat.div_le_div_right hp2.2⟩
        have hu_ne : u₂ ≠ u₁ := fun h => hne (by rw [← hu1_eq, ← hu2_eq, h])
        have hu_mod : u₂ % d = u₁ % d := by
          have h1 : (c * u₁) % d = (c * u₂) % d := by rw [hu1_eq, hu2_eq]; exact hmod
          exact (Nat.ModEq.cancel_left_of_coprime hcd_cop.symm h1).symm
        exact Finset.mem_biUnion.mpr ⟨u₁, hu1_mem, Finset.mem_image.mpr
          ⟨u₂, Finset.mem_filter.mpr ⟨hu2_mem, hu_ne, hu_mod⟩, Prod.ext hu1_eq hu2_eq⟩⟩
      have hcard_u2 : ∀ u₁ ∈ U, (U.filter (fun u₂ => u₂ ≠ u₁ ∧ u₂ % d = u₁ % d)).card ≤ 2 * (K₂ / c / d) := by
        intro u₁ hu₁
        have hu1_hi : u₁ ≤ K₂ / c := (Finset.mem_Icc.mp hu₁).2
        have hsub2 : U.filter (fun u₂ => u₂ ≠ u₁ ∧ u₂ % d = u₁ % d) ⊆
            (Finset.Icc 1 (K₂ / c / d)).image (fun j => u₁ + j * d) ∪
            (Finset.Icc 1 (K₂ / c / d)).image (fun j => u₁ - j * d) := by
          intro u₂ hu₂
          obtain ⟨hu2I, hne2, hmod2⟩ := Finset.mem_filter.mp hu₂
          have hu2_hi : u₂ ≤ K₂ / c := (Finset.mem_Icc.mp hu2I).2
          by_cases hgt : u₁ < u₂
          · obtain ⟨j, hj⟩ : d ∣ u₂ - u₁ := (Nat.modEq_iff_dvd' hgt.le).mp hmod2.symm
            have hj1 : 1 ≤ j := by
              rcases Nat.eq_zero_or_pos j with rfl | hpos
              · omega
              · exact hpos
            have hj_hi : j ≤ K₂ / c / d := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by rw [mul_comm] at hj; omega)
            exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hj_hi⟩, by rw [mul_comm] at hj; omega⟩)
          · have hlt : u₂ < u₁ := by omega
            obtain ⟨j, hj⟩ : d ∣ u₁ - u₂ := (Nat.modEq_iff_dvd' hlt.le).mp hmod2
            have hj1 : 1 ≤ j := by
              rcases Nat.eq_zero_or_pos j with rfl | hpos
              · omega
              · exact hpos
            have hj_hi : j ≤ K₂ / c / d := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by rw [mul_comm] at hj; omega)
            exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hj_hi⟩, by rw [mul_comm] at hj; omega⟩)
        calc (U.filter (fun u₂ => u₂ ≠ u₁ ∧ u₂ % d = u₁ % d)).card
            ≤ ((Finset.Icc 1 (K₂ / c / d)).image (fun j => u₁ + j * d) ∪
               (Finset.Icc 1 (K₂ / c / d)).image (fun j => u₁ - j * d)).card := Finset.card_le_card hsub2
          _ ≤ ((Finset.Icc 1 (K₂ / c / d)).image (fun j => u₁ + j * d)).card +
              ((Finset.Icc 1 (K₂ / c / d)).image (fun j => u₁ - j * d)).card := Finset.card_union_le _ _
          _ ≤ (Finset.Icc 1 (K₂ / c / d)).card + (Finset.Icc 1 (K₂ / c / d)).card :=
              Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ = 2 * (K₂ / c / d) := by rw [Nat.card_Icc]; omega
      have hcard_Fc : Fc.card ≤ (K₂ / c) * (2 * (K₂ / c / d)) := by
        calc Fc.card
            ≤ ∑ u₁ ∈ U, ((U.filter (fun u₂ => u₂ ≠ u₁ ∧ u₂ % d = u₁ % d)).image (fun u₂ => (c * u₁, c * u₂))).card :=
              (Finset.card_le_card hsub).trans Finset.card_biUnion_le
          _ ≤ ∑ _u₁ ∈ U, (2 * (K₂ / c / d)) :=
              Finset.sum_le_sum fun u₁ hu₁ => Finset.card_image_le.trans (hcard_u2 u₁ hu₁)
          _ = U.card * (2 * (K₂ / c / d)) := by simp
          _ = (K₂ / c) * (2 * (K₂ / c / d)) := by dsimp only [U]; rw [Nat.card_Icc, Nat.add_sub_cancel]
      have hK2c_le : ((K₂ / c : ℕ) : ℝ) ≤ 2 * (K₁ : ℝ) / (c : ℝ) :=
        (Nat.cast_div_le (m := K₂) (n := c)).trans
          (div_le_div_of_nonneg_right (by exact_mod_cast hK₂) (by positivity))
      have hK2cd_le : ((K₂ / c / d : ℕ) : ℝ) ≤ 2 * (K₁ : ℝ) / ((c : ℝ) * (D₁ : ℝ)) := by
        calc ((K₂ / c / d : ℕ) : ℝ) ≤ ((K₂ / c : ℕ) : ℝ) / (d : ℝ) := Nat.cast_div_le
          _ ≤ (2 * (K₁ : ℝ) / (c : ℝ)) / (D₁ : ℝ) :=
              div_le_div₀ (by positivity) hK2c_le hD₁_pos (by exact_mod_cast hd)
          _ = 2 * (K₁ : ℝ) / ((c : ℝ) * (D₁ : ℝ)) := by rw [div_div]
      calc (Fc.card : ℝ) ≤ ((K₂ / c : ℕ) : ℝ) * (2 * ((K₂ / c / d : ℕ) : ℝ)) := by exact_mod_cast hcard_Fc
        _ ≤ (2 * (K₁ : ℝ) / (c : ℝ)) * (2 * (2 * (K₁ : ℝ) / ((c : ℝ) * (D₁ : ℝ)))) :=
            mul_le_mul hK2c_le (mul_le_mul_of_nonneg_left hK2cd_le (by norm_num)) (by positivity) (by positivity)
        _ = 8 * (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (c : ℝ) ^ 2) := by
            have hcR : (c : ℝ) ≠ 0 := by positivity
            field_simp [hcR, hD₁_pos.ne']; ring
        _ ≤ 16 * (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (c : ℝ) ^ 2) := by
            have hnn : 0 ≤ (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (c : ℝ) ^ 2) := by positivity
            linarith only [hnn, show 8 * (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (c : ℝ) ^ 2) =
              8 * ((K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (c : ℝ) ^ 2)) by ring,
              show 16 * (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (c : ℝ) ^ 2) =
              16 * ((K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (c : ℝ) ^ 2)) by ring]
    · have hemp : BadK.filter (fun p => Nat.gcd p.1 p.2 = c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp hgcd
        have hp1_cop : p.1.Coprime d := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2
        exact hcd_cop (hp1_cop.coprime_dvd_left (hgcd ▸ Nat.gcd_dvd_left p.1 p.2))
      rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  calc ∑ c ∈ Finset.Icc C₀ K₂, ((BadK.filter (fun p => Nat.gcd p.1 p.2 = c)).card : ℝ)
      ≤ ∑ c ∈ Finset.Icc C₀ K₂, (16 * (K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * ((1 : ℝ) / ((c : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun c hc => (hper_c c hc).trans_eq (by ring)
    _ = (16 * (K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * ∑ c ∈ Finset.Icc C₀ K₂, (1 : ℝ) / ((c : ℝ) ^ 2) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (16 * (K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (2 / (C₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le_bfi hC₀) (by positivity)
    _ = 32 * (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (C₀ : ℝ)) := by ring

/-- Helper: `∑_{r₁, r₂ ∈ Rset} gcd(r₁, r₂) / (r₁ * r₂) ≤ 4 * (1 + log R₂)` for `R₁ ≤ R₂ ≤ 2 R₁`. -/
theorem sum_gcd_div_mul_le {R₁ R₂ : ℕ} (hR₁ : 1 ≤ R₁) (hR : R₁ ≤ R₂) (hR₂ : R₂ ≤ 2 * R₁)
    (Rset : Finset ℕ) (hRsub : Rset ⊆ Finset.Icc R₁ R₂) :
    ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ((Nat.gcd r₁ r₂ : ℝ) / ((r₁ : ℝ) * (r₂ : ℝ))) ≤
      4 * (1 + Real.log (R₂ : ℝ)) := by
  have hR₁_pos : (0 : ℝ) < (R₁ : ℝ) := by positivity
  have hR₂1 : 1 ≤ R₂ := hR₁.trans hR
  have h1 : ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ((Nat.gcd r₁ r₂ : ℝ) / ((r₁ : ℝ) * (r₂ : ℝ))) ≤
      ∑ g ∈ Finset.Icc 1 R₂, ((g : ℝ) / (R₁ : ℝ) ^ 2) *
        (((Rset.filter (fun r => g ∣ r)).card : ℝ) ^ 2) := by
    have hpt : ∀ r₁ ∈ Rset, ∀ r₂ ∈ Rset,
        (Nat.gcd r₁ r₂ : ℝ) / ((r₁ : ℝ) * (r₂ : ℝ)) ≤ (Nat.gcd r₁ r₂ : ℝ) / (R₁ : ℝ) ^ 2 := by
      intro r₁ hr₁ r₂ hr₂
      have h1' : (R₁ : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (hRsub hr₁)).1
      have h2' : (R₁ : ℝ) ≤ (r₂ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (hRsub hr₂)).1
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hR₁_pos 2)
        (by rw [sq]; exact mul_le_mul h1' h2' hR₁_pos.le (by positivity))
    calc ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ((Nat.gcd r₁ r₂ : ℝ) / ((r₁ : ℝ) * (r₂ : ℝ)))
        ≤ ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ((Nat.gcd r₁ r₂ : ℝ) / (R₁ : ℝ) ^ 2) :=
          Finset.sum_le_sum fun r₁ hr₁ => Finset.sum_le_sum fun r₂ hr₂ => hpt r₁ hr₁ r₂ hr₂
      _ = ∑ p ∈ Rset ×ˢ Rset, ((Nat.gcd p.1 p.2 : ℝ) / (R₁ : ℝ) ^ 2) := by rw [Finset.sum_product]
      _ = ∑ g ∈ Finset.Icc 1 R₂, ∑ p ∈ (Rset ×ˢ Rset).filter (fun p => Nat.gcd p.1 p.2 = g),
            ((Nat.gcd p.1 p.2 : ℝ) / (R₁ : ℝ) ^ 2) := by
          symm
          refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
          obtain ⟨h1', _⟩ := Finset.mem_product.mp hp
          have hI := Finset.mem_Icc.mp (hRsub h1')
          exact Finset.mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left p.2 (by omega),
            (Nat.gcd_le_left p.2 (by omega)).trans hI.2⟩
      _ ≤ ∑ g ∈ Finset.Icc 1 R₂, ((g : ℝ) / (R₁ : ℝ) ^ 2) * (((Rset.filter (fun r => g ∣ r)).card : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun g _ => ?_
          have hsub : (Rset ×ˢ Rset).filter (fun p => Nat.gcd p.1 p.2 = g) ⊆
              (Rset.filter (fun r => g ∣ r)) ×ˢ (Rset.filter (fun r => g ∣ r)) := by
            intro p hp
            obtain ⟨hpP, hg⟩ := Finset.mem_filter.mp hp
            obtain ⟨h1', h2'⟩ := Finset.mem_product.mp hpP
            exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h1', hg ▸ Nat.gcd_dvd_left p.1 p.2⟩,
              Finset.mem_filter.mpr ⟨h2', hg ▸ Nat.gcd_dvd_right p.1 p.2⟩⟩
          have hrew : ∑ p ∈ (Rset ×ˢ Rset).filter (fun p => Nat.gcd p.1 p.2 = g),
              ((Nat.gcd p.1 p.2 : ℝ) / (R₁ : ℝ) ^ 2) =
              (((Rset ×ˢ Rset).filter (fun p => Nat.gcd p.1 p.2 = g)).card : ℝ) * ((g : ℝ) / (R₁ : ℝ) ^ 2) := by
            calc _ = ∑ _p ∈ (Rset ×ˢ Rset).filter (fun p => Nat.gcd p.1 p.2 = g), ((g : ℝ) / (R₁ : ℝ) ^ 2) :=
                  Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
          rw [hrew, mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hc : ((Rset ×ˢ Rset).filter (fun p => Nat.gcd p.1 p.2 = g)).card ≤
              (Rset.filter (fun r => g ∣ r)).card * (Rset.filter (fun r => g ∣ r)).card :=
            (Finset.card_le_card hsub).trans_eq (Finset.card_product _ _)
          have hcR : (((Rset ×ˢ Rset).filter (fun p => Nat.gcd p.1 p.2 = g)).card : ℝ) ≤
              ((Rset.filter (fun r => g ∣ r)).card : ℝ) * ((Rset.filter (fun r => g ∣ r)).card : ℝ) := by
            exact_mod_cast hc
          rwa [sq]
  have hcard_g : ∀ g ∈ Finset.Icc 1 R₂, ((Rset.filter (fun r => g ∣ r)).card : ℝ) ≤ 2 * (R₁ : ℝ) / (g : ℝ) := by
    intro g hg
    have hg1 : 1 ≤ g := (Finset.mem_Icc.mp hg).1
    have hsub : Rset.filter (fun r => g ∣ r) ⊆ (Finset.Icc 1 (R₂ / g)).image (fun s => g * s) := by
      intro r hr
      obtain ⟨hrR, ⟨s, rfl⟩⟩ := Finset.mem_filter.mp hr
      have hrI := Finset.mem_Icc.mp (hRsub hrR)
      refine Finset.mem_image.mpr ⟨s, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos s with rfl | hs
        · omega
        · exact hs
      · exact (Nat.le_div_iff_mul_le (by omega : 0 < g)).mpr (by rw [mul_comm]; exact hrI.2)
    have hc : (Rset.filter (fun r => g ∣ r)).card ≤ R₂ / g :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Nat.card_Icc, Nat.add_sub_cancel]))
    exact (by exact_mod_cast hc : _ ≤ ((R₂ / g : ℕ) : ℝ)).trans
      ((Nat.cast_div_le : ((R₂ / g : ℕ) : ℝ) ≤ (R₂ : ℝ) / (g : ℝ)).trans
        (div_le_div_of_nonneg_right (by exact_mod_cast hR₂) (by positivity)))
  calc ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ((Nat.gcd r₁ r₂ : ℝ) / ((r₁ : ℝ) * (r₂ : ℝ)))
      ≤ ∑ g ∈ Finset.Icc 1 R₂, ((g : ℝ) / (R₁ : ℝ) ^ 2) * (((Rset.filter (fun r => g ∣ r)).card : ℝ) ^ 2) := h1
    _ ≤ ∑ g ∈ Finset.Icc 1 R₂, 4 * ((1 : ℝ) / (g : ℝ)) := by
        refine Finset.sum_le_sum fun g hg => ?_
        have hg1 : 1 ≤ g := (Finset.mem_Icc.mp hg).1
        have hgpos : (0 : ℝ) < (g : ℝ) := by positivity
        have hsq : ((Rset.filter (fun r => g ∣ r)).card : ℝ) ^ 2 ≤ (2 * (R₁ : ℝ) / (g : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (hcard_g g hg) 2
        calc ((g : ℝ) / (R₁ : ℝ) ^ 2) * (((Rset.filter (fun r => g ∣ r)).card : ℝ) ^ 2)
            ≤ ((g : ℝ) / (R₁ : ℝ) ^ 2) * (2 * (R₁ : ℝ) / (g : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = 4 * ((1 : ℝ) / (g : ℝ)) := by field_simp [hR₁_pos.ne', hgpos.ne']; ring
    _ = 4 * ∑ g ∈ Finset.Icc 1 R₂, (1 : ℝ) / (g : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ 4 * (1 + Real.log (R₂ : ℝ)) := mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log hR₂1) (by norm_num)

set_option maxHeartbeats 1200000 in
/-- Complete clearance of `k₁ = k₂` and `gcd(k₁, k₂) ≥ ⌊X^(ε/20)⌋₊` in `stage1S1Bfi - stage1M1Bfi`!
Returns error `≤ (1 / 16) * (M₁ K₁² / D₁) * X^(-ε/40)` for normalized `‖β k‖ ≤ 1`, `|γr r| ≤ 1`. -/
theorem stage1S1_sub_M1_diag_and_bad_ck_bound_bfi {a : ℤ} {ε : ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 100) :
    ∃ X₀ : ℝ, Real.exp 2000 ≤ X₀ ∧
      ∀ (X : ℕ), X₀ ≤ (X : ℝ) →
        ∀ (M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ : ℕ),
          1 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M₁ →
          1 ≤ K₁ → K₁ ≤ K₂ → K₂ ≤ 2 * K₁ →
          (X : ℝ) ^ ((1 : ℝ) / 3 - ε / 40) ≤ (K₁ : ℝ) →
          (K₂ : ℝ) ≤ 16 * (X : ℝ) ^ ((1 : ℝ) / 2) →
          (X : ℝ) ^ (1 - ε / 40) ≤ ((M₁ * K₁ : ℕ) : ℝ) →
          M₂ * K₂ ≤ X →
          1 ≤ D₁ → D₁ ≤ D₂ → D₂ ≤ 2 * D₁ →
          1 ≤ R₁ → R₁ ≤ R₂ → R₂ ≤ 2 * R₁ →
          (D₂ : ℝ) ≤ (K₁ : ℝ) / (X : ℝ) ^ (ε / 10) →
          ((D₂ * R₂ : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε) →
          ∀ (β : ℕ → ℂ) (γr : ℕ → ℝ),
            (∀ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ≤ 1) →
            (∀ r, |γr r| ≤ 1) →
            let Dset := (Finset.Icc D₁ D₂).filter (fun d => Odd d ∧ Nat.Coprime d a.natAbs)
            let Rset := (Finset.Icc R₁ R₂).filter (fun r => Odd r ∧ Nat.Coprime r a.natAbs)
            let C₀ : ℕ := ⌊(X : ℝ) ^ (ε / 20)⌋₊
            ‖(stage1S1Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1M1Bfi M₁ Dset Rset γr K₁ K₂ β) -
             (stage1S1GoodBfi a M₁ C₀ Dset Rset γr K₁ K₂ β - stage1M1GoodBfi M₁ C₀ Dset Rset γr K₁ K₂ β)‖ ≤
              (1 / 16 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 40)) := by
  let η : ℝ := ε / 2000
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨Cdiv, hCdiv_pos, hDiv⟩ := exists_divisors_card_le_rpow (η := η) hη
  have hCdiv1 : 1 ≤ Cdiv := by
    have h1 := hDiv 1 le_rfl; simp at h1; exact h1
  let K_tot : ℝ := 16 * (8 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * 66 + 6 * Cdiv ^ 3 * (7 : ℝ) ^ (3 * η) +
      512 * Cdiv ^ 2 * (7 : ℝ) ^ (2 * η) + 1)
  have hKtot_pos : 0 < K_tot := by positivity
  -- Threshold `X₀`: ensures `K₁ > |a|`, `D₂ ≤ 3 M₁`, `X^(ε/20) ≥ 2`, and `K_tot * (1 + log(2 X)) ≤ X^(ε/80)`!
  obtain ⟨X_log, hXlog⟩ := Filter.eventually_atTop.mp
    (isLittleO_log_rpow_atTop (show (0 : ℝ) < ε / 100 by positivity) |>.bound
      (show (0 : ℝ) < 1 / (4 * K_tot) by positivity))
  let X₀ : ℝ := max (Real.exp 2000)
    (max (max X_log ((2 * (a.natAbs : ℝ) + 4) ^ (4 : ℕ)))
      (max ((512 : ℝ) ^ (⌈40 / ε⌉₊ + 1)) ((4 * K_tot) ^ (⌈100 / ε⌉₊ + 1))))
  refine ⟨X₀, le_max_left _ _, ?_⟩
  intro X hX M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂
    hM₁ hM hM₂ hK₁ hK hK₂ hK_lo hK_hi hMK_lo hMK_hi
    hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hDR_hi
    β γr hβ1 hγr Dset Rset C₀
  have hX_exp : Real.exp 2000 ≤ (X : ℝ) := (le_max_left _ _).trans hX
  have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 2000) hX_exp
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by linarith [Real.add_one_le_exp (2000 : ℝ)]
  have hX_log : X_log ≤ (X : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hX)
  have hX_a : (2 * (a.natAbs : ℝ) + 4) ^ (4 : ℕ) ≤ (X : ℝ) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hX)
  have hX_512 : (512 : ℝ) ^ (⌈40 / ε⌉₊ + 1) ≤ (X : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hX)
  have hX_K : (4 * K_tot) ^ (⌈100 / ε⌉₊ + 1) ≤ (X : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hX)
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by positivity
  have hK₁_pos : (0 : ℝ) < (K₁ : ℝ) := by positivity
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := by positivity
  -- Elementary threshold consequences:
  have hXeps40_ge : (512 : ℝ) ≤ (X : ℝ) ^ (ε / 40) := by
    have hN : (40 : ℝ) / ε ≤ (⌈40 / ε⌉₊ + 1 : ℕ) := by
      push_cast; linarith [Nat.le_ceil (40 / ε)]
    have hexp_ge : 1 ≤ (ε / 40) * ((⌈40 / ε⌉₊ + 1 : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_left hN (by positivity : (0 : ℝ) ≤ ε / 40)
      have h1 : (ε / 40) * (40 / ε) = 1 := by field_simp [hε.ne']
      linarith only [this, h1]
    have hpow : (512 : ℝ) ^ (⌈40 / ε⌉₊ + 1) ≤ ((X : ℝ) ^ (ε / 40)) ^ (⌈40 / ε⌉₊ + 1) := by
      rw [← Real.rpow_natCast ((X : ℝ) ^ (ε / 40)) (⌈40 / ε⌉₊ + 1), ← Real.rpow_mul hXpos.le]
      exact hX_512.trans (by
        calc (X : ℝ) = (X : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (X : ℝ) ^ ((ε / 40) * ((⌈40 / ε⌉₊ + 1 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le hX1 hexp_ge)
    exact le_of_pow_le_pow_left₀ (Nat.succ_ne_zero _) (by positivity) hpow
  have hXeps20_ge2 : (2 : ℝ) ≤ (X : ℝ) ^ (ε / 20) := by
    calc (2 : ℝ) ≤ 512 := by norm_num
      _ ≤ (X : ℝ) ^ (ε / 40) := hXeps40_ge
      _ ≤ (X : ℝ) ^ (ε / 20) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])
  have hC₀_ge1 : 1 ≤ C₀ := Nat.le_floor (by linarith only [hXeps20_ge2])
  have hC₀_lo : (1 / 2 : ℝ) * (X : ℝ) ^ (ε / 20) ≤ (C₀ : ℝ) := by
    have h1 : (X : ℝ) ^ (ε / 20) - 1 ≤ (C₀ : ℝ) := by linarith [Nat.lt_floor_add_one ((X : ℝ) ^ (ε / 20))]
    linarith only [h1, hXeps20_ge2]
  have hC₀_inv : (1 : ℝ) / (C₀ : ℝ) ≤ 2 * (X : ℝ) ^ (-(ε / 20)) := by
    have hC₀_pos : (0 : ℝ) < (C₀ : ℝ) := by positivity
    rw [div_le_iff₀ hC₀_pos, Real.rpow_neg hXpos.le]
    have h2 := mul_le_mul_of_nonneg_left hC₀_lo (by positivity : (0 : ℝ) ≤ 2 * ((X : ℝ) ^ (ε / 20))⁻¹)
    have h3 : 2 * ((X : ℝ) ^ (ε / 20))⁻¹ * ((1 / 2 : ℝ) * (X : ℝ) ^ (ε / 20)) = 1 := by
      field_simp [(Real.rpow_pos_of_pos hXpos _).ne']
    linarith only [h2, h3]
  -- `K₁ > |a|` and `a.natAbs ≤ X` so `m * k - a > 0` for all `m ≥ 1, k ∈ Icc K₁ K₂`!
  have ha_lt_K₁ : a.natAbs < K₁ := by
    have h1 : 2 * (a.natAbs : ℝ) + 4 ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
      have hpow : (2 * (a.natAbs : ℝ) + 4) ^ (4 : ℕ) ≤ ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast ((X : ℝ) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hXpos.le,
          show ((1 : ℝ) / 4) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
        exact hX_a
      exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) hpow
    have h2 : (X : ℝ) ^ ((1 : ℝ) / 4) ≤ (K₁ : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε_le])).trans hK_lo
    have h3 : (a.natAbs : ℝ) < (K₁ : ℝ) := by linarith only [h1, h2, Nat.cast_nonneg (α := ℝ) a.natAbs]
    exact_mod_cast h3
  have ha_le_X : a.natAbs ≤ X := ha_lt_K₁.le.trans (hK.trans ((Nat.le_mul_of_pos_left K₂ (by omega : 0 < M₂)).trans hMK_hi))
  -- `D₂ ≤ 3 * M₁` (since `D₂ / M₁ ≤ 256 * X^(-3ε/40) ≤ 1`)!
  have hD₂_le_3M₁ : D₂ ≤ 3 * M₁ := by
    have hK1_hi : (K₁ : ℝ) ≤ 16 * (X : ℝ) ^ ((1 : ℝ) / 2) := (by exact_mod_cast hK : (K₁ : ℝ) ≤ (K₂ : ℝ)).trans hK_hi
    have hM1_lo : (X : ℝ) ^ (1 - ε / 40) / (K₁ : ℝ) ≤ (M₁ : ℝ) := by
      rw [div_le_iff₀ hK₁_pos]
      exact_mod_cast hMK_lo
    have hDM : (D₂ : ℝ) / (M₁ : ℝ) ≤ 256 * (X : ℝ) ^ (-(3 * ε / 40)) := by
      calc (D₂ : ℝ) / (M₁ : ℝ)
          ≤ ((K₁ : ℝ) / (X : ℝ) ^ (ε / 10)) / ((X : ℝ) ^ (1 - ε / 40) / (K₁ : ℝ)) :=
            div_le_div₀ (by positivity) hD_hi (by positivity) hM1_lo
        _ = (K₁ : ℝ) ^ 2 / ((X : ℝ) ^ (ε / 10) * (X : ℝ) ^ (1 - ε / 40)) := by
            field_simp [hK₁_pos.ne', (Real.rpow_pos_of_pos hXpos _).ne']
        _ ≤ (16 * (X : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 / ((X : ℝ) ^ (1 + 3 * ε / 40)) := by
            rw [← Real.rpow_add hXpos, show ε / 10 + (1 - ε / 40) = 1 + 3 * ε / 40 by ring]
            exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hK₁_pos.le hK1_hi 2) (by positivity)
        _ = 256 * (X : ℝ) / ((X : ℝ) ^ (1 + 3 * ε / 40)) := by
            rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hXpos.le]; norm_num
        _ = 256 * (X : ℝ) ^ (-(3 * ε / 40)) := by
            rw [mul_div_assoc]; congr 1
            conv_lhs => lhs; rw [← Real.rpow_one (X : ℝ)]
            rw [← Real.rpow_sub hXpos]; ring_nf
    have hle1 : 256 * (X : ℝ) ^ (-(3 * ε / 40)) ≤ 1 := by
      rw [Real.rpow_neg hXpos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hXpos _), one_mul]
      calc (256 : ℝ) ≤ 512 := by norm_num
        _ ≤ (X : ℝ) ^ (ε / 40) := hXeps40_ge
        _ ≤ (X : ℝ) ^ (3 * ε / 40) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])
    have hD2M1 : (D₂ : ℝ) ≤ (M₁ : ℝ) := (div_le_one hM₁_pos).mp (hDM.trans hle1)
    have : D₂ ≤ M₁ := by exact_mod_cast hD2M1
    omega
  -- `R₂ ≤ 2 * X` (for `log R₂ ≤ log(2 X)`):
  have hR₂_le_2X : (R₂ : ℝ) ≤ 2 * (X : ℝ) := by
    have h1 : ((D₂ * R₂ : ℕ) : ℝ) ≤ 2 * (X : ℝ) :=
      hDR_hi.trans (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])).trans_eq (Real.rpow_one _)) (by norm_num))
    have hD2_1 : (1 : ℝ) ≤ (D₂ : ℝ) := by exact_mod_cast (hD₁.trans hD)
    push_cast at h1; nlinarith only [h1, hD2_1, Nat.cast_nonneg (α := ℝ) R₂]
  -- 1. Main-term difference `‖stage1M1Bfi - stage1M1GoodBfi‖`:
  have hM1_diff : ‖stage1M1Bfi M₁ Dset Rset γr K₁ K₂ β - stage1M1GoodBfi M₁ C₀ Dset Rset γr K₁ K₂ β‖ ≤
      (8 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * 66) * (1 + Real.log (2 * (X : ℝ))) *
        (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 20)) := by
    unfold stage1M1Bfi stage1M1GoodBfi
    rw [← mul_sub, norm_mul, norm_mul, Complex.norm_natCast]
    have hsub_eq :
        (∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
          ((γr r₁ * γr r₂ * ((Nat.gcd r₁ r₂ : ℝ) / ((d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ))) : ℝ) : ℂ) *
            ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
              ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
                if k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂) then β k₁ * starRingEnd ℂ (β k₂) else 0) -
        (∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
          ((γr r₁ * γr r₂ * ((Nat.gcd r₁ r₂ : ℝ) / ((d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ))) : ℝ) : ℂ) *
            ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
              ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
                if k₁ ≠ k₂ ∧ Nat.gcd k₁ k₂ < C₀ ∧ k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂) then
                  β k₁ * starRingEnd ℂ (β k₂) else 0) =
        ∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
          ((γr r₁ * γr r₂ * ((Nat.gcd r₁ r₂ : ℝ) / ((d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ))) : ℝ) : ℂ) *
            ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
              ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
                if (k₁ = k₂ ∨ (k₁ ≠ k₂ ∧ C₀ ≤ Nat.gcd k₁ k₂)) ∧
                   k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂) then
                  β k₁ * starRingEnd ℂ (β k₂) else 0 := by
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
      rw [← mul_sub]; congr 1
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
      by_cases hmod : k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂)
      · by_cases heq : k₁ = k₂
        · simp [heq]
        · by_cases hlt : Nat.gcd k₁ k₂ < C₀
          · have hnot : ¬ C₀ ≤ Nat.gcd k₁ k₂ := by omega
            simp [hmod, heq, hlt, hnot]
          · have hge : C₀ ≤ Nat.gcd k₁ k₂ := by omega
            simp [hmod, heq, hlt, hge]
      · simp [hmod]
    rw [hsub_eq]
    have hinner_bd : ‖∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
        ((γr r₁ * γr r₂ * ((Nat.gcd r₁ r₂ : ℝ) / ((d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ))) : ℝ) : ℂ) *
          ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
            ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
              if (k₁ = k₂ ∨ (k₁ ≠ k₂ ∧ C₀ ≤ Nat.gcd k₁ k₂)) ∧
                 k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂) then
                β k₁ * starRingEnd ℂ (β k₂) else 0‖ ≤
        8 * (1 + Real.log (2 * (X : ℝ))) * (2 * (K₁ : ℝ) + 32 * (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (C₀ : ℝ))) := by
      have hper_d : ∀ d ∈ Dset,
          ‖∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
            ((γr r₁ * γr r₂ * ((Nat.gcd r₁ r₂ : ℝ) / ((d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ))) : ℝ) : ℂ) *
              ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
                ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
                  if (k₁ = k₂ ∨ (k₁ ≠ k₂ ∧ C₀ ≤ Nat.gcd k₁ k₂)) ∧
                     k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂) then
                    β k₁ * starRingEnd ℂ (β k₂) else 0‖ ≤
          (4 * (1 + Real.log (2 * (X : ℝ))) / (D₁ : ℝ)) *
            (2 * (K₁ : ℝ) + 32 * (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (C₀ : ℝ))) := by
        intro d hd
        have hd_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
        have hd_ge : (D₁ : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_icc.1
        let Kd := (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d)
        let BadK := (Kd ×ˢ Kd).filter (fun p => p.1 ≠ p.2 ∧ C₀ ≤ Nat.gcd p.1 p.2 ∧ p.1 % d = p.2 % d)
        have hBadK := card_badK_le_bfi hK₁ hK₂ hD₁ hd_icc.1 hC₀_ge1
        have hsum_k : ∀ r₁ ∈ Rset, ∀ r₂ ∈ Rset,
            ‖∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
              ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
                if (k₁ = k₂ ∨ (k₁ ≠ k₂ ∧ C₀ ≤ Nat.gcd k₁ k₂)) ∧
                   k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂) then
                  β k₁ * starRingEnd ℂ (β k₂) else 0‖ ≤
            2 * (K₁ : ℝ) + 32 * (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (C₀ : ℝ)) := by
          intro r₁ _ r₂ _
          have hsub1 : (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)) ⊆ Kd := fun k hk =>
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1,
              (Finset.mem_filter.mp hk).2.coprime_dvd_right (dvd_mul_right d r₁)⟩
          have hsub2 : (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)) ⊆ Kd := fun k hk =>
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1,
              (Finset.mem_filter.mp hk).2.coprime_dvd_right (dvd_mul_right d r₂)⟩
          calc _ ≤ ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
                ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
                  if (k₁ = k₂ ∨ (k₁ ≠ k₂ ∧ C₀ ≤ Nat.gcd k₁ k₂)) ∧ k₁ % d = k₂ % d then (1 : ℝ) else 0 := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₁ hk₁ => ?_)
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₂ hk₂ => ?_)
                by_cases hcond : (k₁ = k₂ ∨ (k₁ ≠ k₂ ∧ C₀ ≤ Nat.gcd k₁ k₂)) ∧
                    k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂)
                · have hmd : k₁ % d = k₂ % d := Nat.ModEq.of_dvd (dvd_mul_right d (Nat.gcd r₁ r₂)) hcond.2
                  rw [ite_eq_left hcond, ite_eq_left ⟨hcond.1, hmd⟩, norm_mul, RCLike.norm_conj]
                  exact (mul_le_mul (hβ1 k₁ (Finset.mem_filter.mp hk₁).1)
                    (hβ1 k₂ (Finset.mem_filter.mp hk₂).1) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
                · rw [ite_eq_right hcond, norm_zero]; split_ifs <;> norm_num
            _ ≤ ∑ k₁ ∈ Kd, ∑ k₂ ∈ Kd,
                  ((if k₁ = k₂ then (1 : ℝ) else 0) + (if k₁ ≠ k₂ ∧ C₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d then 1 else 0)) := by
                refine (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ =>
                  Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num).trans (Finset.sum_le_sum fun k₁ _ => ?_)
                refine (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => by split_ifs <;> norm_num).trans
                  (Finset.sum_le_sum fun k₂ _ => ?_)
                by_cases heq : k₁ = k₂
                · simp [heq]
                · by_cases hbad : C₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d
                  · simp [heq, hbad.1, hbad.2]
                  · have hnot : ¬ ((k₁ = k₂ ∨ (k₁ ≠ k₂ ∧ C₀ ≤ Nat.gcd k₁ k₂)) ∧ k₁ % d = k₂ % d) := fun h => by
                      rcases h.1 with rfl | ⟨_, hc⟩
                      · exact heq rfl
                      · exact hbad ⟨hc, h.2⟩
                    rw [ite_eq_right hnot]; positivity
            _ = (Kd.card : ℝ) + (BadK.card : ℝ) := by
                simp_rw [Finset.sum_add_distrib]
                congr 1
                · have hdiag : ∀ k₁ ∈ Kd, ∑ k₂ ∈ Kd, (if k₁ = k₂ then (1 : ℝ) else 0) = 1 := fun k₁ hk₁ => by
                    rw [Finset.sum_ite_eq Kd k₁ (fun _ => (1 : ℝ)), ite_eq_left hk₁]
                  rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul, mul_one]
                · rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            _ ≤ 2 * (K₁ : ℝ) + 32 * (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (C₀ : ℝ)) := by
                have hKd : (Kd.card : ℝ) ≤ 2 * (K₁ : ℝ) := by
                  have : Kd.card ≤ 2 * K₁ := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
                  exact_mod_cast this
                exact add_le_add hKd hBadK
        have hRsub : Rset ⊆ Finset.Icc R₁ R₂ := Finset.filter_subset _ _
        have hsum_r : ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ((Nat.gcd r₁ r₂ : ℝ) / ((r₁ : ℝ) * (r₂ : ℝ))) ≤
            4 * (1 + Real.log (2 * (X : ℝ))) := by
          refine (sum_gcd_div_mul_le hR₁ hR hR₂ Rset hRsub).trans ?_
          have hlogR : Real.log (R₂ : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
            Real.log_le_log (by exact_mod_cast (hR₁.trans hR)) hR₂_le_2X
          linarith only [hlogR]
        calc _ ≤ ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
              (((Nat.gcd r₁ r₂ : ℝ) / ((r₁ : ℝ) * (r₂ : ℝ))) / (D₁ : ℝ)) *
                (2 * (K₁ : ℝ) + 32 * (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (C₀ : ℝ))) := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₁ hr₁ => ?_)
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₂ hr₂ => ?_)
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
                abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (show (0 : ℝ) ≤ (d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ) by positivity))]
              have hγ1 : |γr r₁| * |γr r₂| ≤ 1 :=
                (mul_le_mul (hγr r₁) (hγr r₂) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
              have hdiv : (Nat.gcd r₁ r₂ : ℝ) / ((d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ)) ≤
                  ((Nat.gcd r₁ r₂ : ℝ) / ((r₁ : ℝ) * (r₂ : ℝ))) / (D₁ : ℝ) := by
                have hr₁_pos : (0 : ℝ) < (r₁ : ℝ) := by
                  exact_mod_cast (hR₁.trans (Finset.mem_Icc.mp (hRsub hr₁)).1)
                have hr₂_pos : (0 : ℝ) < (r₂ : ℝ) := by
                  exact_mod_cast (hR₁.trans (Finset.mem_Icc.mp (hRsub hr₂)).1)
                rw [div_div, mul_comm ((r₁ : ℝ) * (r₂ : ℝ)) (D₁ : ℝ), ← mul_assoc]
                exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd_ge hr₁_pos.le) hr₂_pos.le)
              exact mul_le_mul ((mul_le_mul hγ1 hdiv (div_nonneg (Nat.cast_nonneg _) (by positivity)) zero_le_one).trans_eq (one_mul _))
                (hsum_k r₁ hr₁ r₂ hr₂) (norm_nonneg _) (by positivity)
          _ = ((∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ((Nat.gcd r₁ r₂ : ℝ) / ((r₁ : ℝ) * (r₂ : ℝ)))) / (D₁ : ℝ)) *
                (2 * (K₁ : ℝ) + 32 * (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (C₀ : ℝ))) := by
              have h1 : ∀ r₁, ∑ r₂ ∈ Rset,
                  (((Nat.gcd r₁ r₂ : ℝ) / ((r₁ : ℝ) * (r₂ : ℝ))) / (D₁ : ℝ)) *
                    (2 * (K₁ : ℝ) + 32 * (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (C₀ : ℝ))) =
                  ((∑ r₂ ∈ Rset, ((Nat.gcd r₁ r₂ : ℝ) / ((r₁ : ℝ) * (r₂ : ℝ)))) / (D₁ : ℝ)) *
                    (2 * (K₁ : ℝ) + 32 * (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (C₀ : ℝ))) := fun r₁ => by
                rw [← Finset.sum_mul, Finset.sum_div]
              simp_rw [h1]; rw [← Finset.sum_mul, Finset.sum_div]
          _ ≤ (4 * (1 + Real.log (2 * (X : ℝ))) / (D₁ : ℝ)) *
                (2 * (K₁ : ℝ) + 32 * (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (C₀ : ℝ))) :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsum_r hD₁_pos.le) (by positivity)
      have hD_card : (Dset.card : ℝ) ≤ 2 * (D₁ : ℝ) := by
        have : Dset.card ≤ 2 * D₁ := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
        exact_mod_cast this
      have hlog2X_nn : 0 ≤ 1 + Real.log (2 * (X : ℝ)) := by
        linarith [Real.log_nonneg (by linarith only [hX1] : (1 : ℝ) ≤ 2 * (X : ℝ))]
      calc _ ≤ ∑ d ∈ Dset, (4 * (1 + Real.log (2 * (X : ℝ))) / (D₁ : ℝ)) *
              (2 * (K₁ : ℝ) + 32 * (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (C₀ : ℝ))) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum hper_d)
        _ = (Dset.card : ℝ) * ((4 * (1 + Real.log (2 * (X : ℝ))) / (D₁ : ℝ)) *
              (2 * (K₁ : ℝ) + 32 * (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (C₀ : ℝ)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (D₁ : ℝ)) * ((4 * (1 + Real.log (2 * (X : ℝ))) / (D₁ : ℝ)) *
              (2 * (K₁ : ℝ) + 32 * (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (C₀ : ℝ)))) :=
            mul_le_mul_of_nonneg_right hD_card (by positivity)
        _ = 8 * (1 + Real.log (2 * (X : ℝ))) * (2 * (K₁ : ℝ) + 32 * (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (C₀ : ℝ))) := by
            field_simp [hD₁_pos.ne']; ring
    have hbrack : 2 * (K₁ : ℝ) + 32 * (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (C₀ : ℝ)) ≤
        66 * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 20)) := by
      have hDK : (D₁ : ℝ) / (K₁ : ℝ) ≤ (X : ℝ) ^ (-(ε / 20)) := by
        calc (D₁ : ℝ) / (K₁ : ℝ) ≤ (D₂ : ℝ) / (K₁ : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hD) hK₁_pos.le
          _ ≤ ((K₁ : ℝ) / (X : ℝ) ^ (ε / 10)) / (K₁ : ℝ) := div_le_div_of_nonneg_right hD_hi hK₁_pos.le
          _ = (X : ℝ) ^ (-(ε / 10)) := by
              rw [div_div, mul_comm _ (K₁ : ℝ), ← div_div, div_self hK₁_pos.ne', one_div, Real.rpow_neg hXpos.le]
          _ ≤ (X : ℝ) ^ (-(ε / 20)) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])
      have hA : 2 * (K₁ : ℝ) ≤ 2 * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 20)) := by
        calc 2 * (K₁ : ℝ) = 2 * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * ((D₁ : ℝ) / (K₁ : ℝ)) := by
              field_simp [hK₁_pos.ne', hD₁_pos.ne']
          _ ≤ 2 * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 20)) :=
              mul_le_mul_of_nonneg_left hDK (by positivity)
      have hB : 32 * (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (C₀ : ℝ)) ≤
          64 * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 20)) := by
        calc 32 * (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (C₀ : ℝ))
            = 32 * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 / (C₀ : ℝ)) := by ring
          _ ≤ 32 * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (2 * (X : ℝ) ^ (-(ε / 20))) :=
              mul_le_mul_of_nonneg_left hC₀_inv (by positivity)
          _ = 64 * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 20)) := by ring
      linarith only [hA, hB, show 2 * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 20)) +
        64 * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 20)) =
        66 * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 20)) by ring]
    have hlog2X_nn : 0 ≤ Real.log (2 * (X : ℝ)) := Real.log_nonneg (by linarith only [hX1])
    calc (M₁ : ℝ) * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * _
        ≤ (M₁ : ℝ) * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ *
            (8 * (1 + Real.log (2 * (X : ℝ))) * (66 * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 20)))) :=
          mul_le_mul_of_nonneg_left (hinner_bd.trans (mul_le_mul_of_nonneg_left hbrack (by positivity))) (by positivity)
      _ = (8 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * 66) * (1 + Real.log (2 * (X : ℝ))) *
            (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 20)) := by ring
  -- 2. `stage1S1Bfi - stage1S1GoodBfi = DiagPart + BadCkPart`:
  have hS1_diff : ‖stage1S1Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1S1GoodBfi a M₁ C₀ Dset Rset γr K₁ K₂ β‖ ≤
      (6 * Cdiv ^ 3 * (7 : ℝ) ^ (3 * η) + 512 * Cdiv ^ 2 * (7 : ℝ) ^ (2 * η)) *
        (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 20) + 3 * η) := by
    have hS1_eq : stage1S1Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1S1GoodBfi a M₁ C₀ Dset Rset γr K₁ K₂ β =
        (∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ((γr r₁ * γr r₂ : ℝ) : ℂ) *
          ∑ k ∈ Finset.Icc K₁ K₂, β k * starRingEnd ℂ (β k) *
            ∑ m ∈ Finset.Icc 1 (3 * M₁),
              if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧
                 (((d * r₂ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) then
                dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0) +
        (∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ((γr r₁ * γr r₂ : ℝ) : ℂ) *
          ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
            ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
              if k₁ ≠ k₂ ∧ C₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d then
                β k₁ * starRingEnd ℂ (β k₂) *
                  ∑ m ∈ Finset.Icc 1 (3 * M₁),
                    if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                       (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then
                      dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0
              else 0) := by
      unfold stage1S1Bfi stage1S1GoodBfi
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun r₁ hr₁ => Finset.sum_congr rfl fun r₂ hr₂ => ?_
      rw [← mul_sub, ← mul_add]; congr 1
      have hd_cop : d.Coprime a.natAbs := (Finset.mem_filter.mp hd).2.2
      have hr₁_cop : r₁.Coprime a.natAbs := (Finset.mem_filter.mp hr₁).2.2
      have hr₂_cop : r₂.Coprime a.natAbs := (Finset.mem_filter.mp hr₂).2.2
      have hdr₁_cop : (d * r₁).Coprime a.natAbs := hd_cop.mul_left hr₁_cop
      have hdr₂_cop : (d * r₂).Coprime a.natAbs := hd_cop.mul_left hr₂_cop
      let T : ℕ → ℕ → ℂ := fun k₁ k₂ =>
        β k₁ * starRingEnd ℂ (β k₂) *
          ∑ m ∈ Finset.Icc 1 (3 * M₁),
            if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
               (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then
              dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0
      have hT_zero_of_not : ∀ k₁ k₂,
          ¬ (k₁.Coprime (d * r₁) ∧ k₂.Coprime (d * r₂) ∧ k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂)) →
          T k₁ k₂ = 0 := by
        intro k₁ k₂ hnot
        suffices h0 : (∑ m ∈ Finset.Icc 1 (3 * M₁),
            if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
               (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then
              dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0) = 0 by dsimp only [T]; rw [h0, mul_zero]
        refine Finset.sum_eq_zero fun m _ => ite_eq_right fun ⟨h1, h2⟩ => hnot ?_
        exact ⟨(coprime_of_dvd_sub_int hdr₁_cop h1).1, (coprime_of_dvd_sub_int hdr₂_cop h2).1,
          modEq_dg_of_joint_dvd hdr₁_cop h1 h2⟩
      have hGood_eq :
          (∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
            ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
              if k₁ ≠ k₂ ∧ Nat.gcd k₁ k₂ < C₀ ∧ k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂) then
                T k₁ k₂ else 0) =
          ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ Finset.Icc K₁ K₂,
            if k₁ ≠ k₂ ∧ Nat.gcd k₁ k₂ < C₀ then T k₁ k₂ else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        by_cases hk1 : k₁.Coprime (d * r₁)
        · rw [ite_eq_left hk1, Finset.sum_filter]
          refine Finset.sum_congr rfl fun k₂ _ => ?_
          by_cases hk2 : k₂.Coprime (d * r₂)
          · rw [ite_eq_left hk2]
            by_cases hc : k₁ ≠ k₂ ∧ Nat.gcd k₁ k₂ < C₀
            · by_cases hm : k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂)
              · rw [ite_eq_left ⟨hc.1, hc.2, hm⟩, ite_eq_left hc]
              · rw [ite_eq_right (fun h => hm h.2.2), ite_eq_left hc,
                  hT_zero_of_not k₁ k₂ (fun h => hm h.2.2)]
            · rw [ite_eq_right (fun h => hc ⟨h.1, h.2.1⟩), ite_eq_right hc]
          · rw [ite_eq_right hk2]
            by_cases hc : k₁ ≠ k₂ ∧ Nat.gcd k₁ k₂ < C₀
            · rw [ite_eq_left hc, hT_zero_of_not k₁ k₂ (fun h => hk2 h.2.1)]
            · rw [ite_eq_right hc]
        · rw [ite_eq_right hk1]; symm
          refine Finset.sum_eq_zero fun k₂ _ => by
            split_ifs
            · exact hT_zero_of_not k₁ k₂ (fun h => hk1 h.1)
            · rfl
      have hBad_eq :
          (∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
            ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
              if k₁ ≠ k₂ ∧ C₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d then T k₁ k₂ else 0) =
          ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ Finset.Icc K₁ K₂,
            if k₁ ≠ k₂ ∧ C₀ ≤ Nat.gcd k₁ k₂ then T k₁ k₂ else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        by_cases hk1 : k₁.Coprime d
        · rw [ite_eq_left hk1, Finset.sum_filter]
          refine Finset.sum_congr rfl fun k₂ _ => ?_
          by_cases hk2 : k₂.Coprime d
          · rw [ite_eq_left hk2]
            by_cases hc : k₁ ≠ k₂ ∧ C₀ ≤ Nat.gcd k₁ k₂
            · by_cases hm : k₁ % d = k₂ % d
              · rw [ite_eq_left ⟨hc.1, hc.2, hm⟩, ite_eq_left hc]
              · rw [ite_eq_right (fun h => hm h.2.2), ite_eq_left hc,
                  hT_zero_of_not k₁ k₂ (fun h => hm (Nat.ModEq.of_dvd (dvd_mul_right d _) h.2.2))]
            · rw [ite_eq_right (fun h => hc ⟨h.1, h.2.1⟩), ite_eq_right hc]
          · rw [ite_eq_right hk2]
            by_cases hc : k₁ ≠ k₂ ∧ C₀ ≤ Nat.gcd k₁ k₂
            · rw [ite_eq_left hc, hT_zero_of_not k₁ k₂ (fun h => hk2 (h.2.1.coprime_dvd_right (dvd_mul_right d r₂)))]
            · rw [ite_eq_right hc]
        · rw [ite_eq_right hk1]; symm
          refine Finset.sum_eq_zero fun k₂ _ => by
            split_ifs
            · exact hT_zero_of_not k₁ k₂ (fun h => hk1 (h.1.coprime_dvd_right (dvd_mul_right d r₁)))
            · rfl
      have hDiag_eq : (∑ k ∈ Finset.Icc K₁ K₂, T k k) =
          ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ Finset.Icc K₁ K₂, if k₁ = k₂ then T k₁ k₂ else 0 := by
        refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
        rw [Finset.sum_ite_eq (Finset.Icc K₁ K₂) k₁ (fun k₂ => T k₁ k₂), ite_eq_left hk₁]
      change (∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ Finset.Icc K₁ K₂, T k₁ k₂) - _ = _
      rw [hGood_eq, hBad_eq, hDiag_eq]
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
      by_cases heq : k₁ = k₂
      · simp [heq]
      · by_cases hlt : Nat.gcd k₁ k₂ < C₀
        · have hnot : ¬ C₀ ≤ Nat.gcd k₁ k₂ := by omega
          simp [heq, hlt, hnot]
        · have hge : C₀ ≤ Nat.gcd k₁ k₂ := by omega
          simp [heq, hlt, hge]
    rw [hS1_eq]
    have hdiv_mk : ∀ m ∈ Finset.Icc 1 (3 * M₁), ∀ k ∈ Finset.Icc K₁ K₂,
        (((m * k : ℕ) : ℤ) - a).natAbs ≠ 0 ∧
        ((((((m * k : ℕ) : ℤ) - a).natAbs).divisors.card : ℝ) ≤ Cdiv * (7 * (X : ℝ)) ^ η) := by
      intro m hm k hk
      have hmI := Finset.mem_Icc.mp hm
      have hkI := Finset.mem_Icc.mp hk
      have hmk_gt_a : a.natAbs < m * k := lt_of_lt_of_le ha_lt_K₁ (hkI.1.trans (Nat.le_mul_of_pos_left k (by omega)))
      have hne0 : (((m * k : ℕ) : ℤ) - a).natAbs ≠ 0 := by omega
      refine ⟨hne0, ?_⟩
      have hmk_le : m * k ≤ 6 * X := by
        calc m * k ≤ (3 * M₁) * K₂ := Nat.mul_le_mul hmI.2 hkI.2
          _ ≤ (3 * M₂) * K₂ := Nat.mul_le_mul_right K₂ (Nat.mul_le_mul_left 3 hM)
          _ = 3 * (M₂ * K₂) := by ring
          _ ≤ 3 * X := Nat.mul_le_mul_left 3 hMK_hi
          _ ≤ 6 * X := by omega
      have hN_le : (((m * k : ℕ) : ℤ) - a).natAbs ≤ 7 * X := by omega
      exact (hDiv _ (Nat.one_le_iff_ne_zero.mpr hne0)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
          (by exact_mod_cast hN_le : ((((m * k : ℕ) : ℤ) - a).natAbs : ℝ) ≤ 7 * (X : ℝ)) hη.le) hCdiv_pos.le)
    have hphi1 : ∀ m : ℕ, ‖dispPhiS ((m : ℝ) / (M₁ : ℝ))‖ ≤ 1 := fun m => by
      change ‖(dispPhi ((m : ℝ) / (M₁ : ℝ)) : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dispPhi_nonneg _)]
      exact dispPhi_le_one _
    -- 2A. Diagonal (`k₁ = k₂`) bound via divisor counting on `m * k - a`:
    have hDiag_bd :
        ‖∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ((γr r₁ * γr r₂ : ℝ) : ℂ) *
          ∑ k ∈ Finset.Icc K₁ K₂, β k * starRingEnd ℂ (β k) *
            ∑ m ∈ Finset.Icc 1 (3 * M₁),
              if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧
                 (((d * r₂ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) then
                dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0‖ ≤
        6 * Cdiv ^ 3 * (7 : ℝ) ^ (3 * η) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
          (X : ℝ) ^ (-(ε / 20) + 3 * η) := by
      have htri :
          ‖∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ((γr r₁ * γr r₂ : ℝ) : ℂ) *
            ∑ k ∈ Finset.Icc K₁ K₂, β k * starRingEnd ℂ (β k) *
              ∑ m ∈ Finset.Icc 1 (3 * M₁),
                if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧
                   (((d * r₂ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) then
                  dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0‖ ≤
          ∑ k ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc 1 (3 * M₁),
            ∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
              if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧
                 (((d * r₂ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) then (1 : ℝ) else 0 := by
        have hstep1 :
            ‖∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ((γr r₁ * γr r₂ : ℝ) : ℂ) *
              ∑ k ∈ Finset.Icc K₁ K₂, β k * starRingEnd ℂ (β k) *
                ∑ m ∈ Finset.Icc 1 (3 * M₁),
                  if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧
                     (((d * r₂ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) then
                    dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0‖ ≤
            ∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
              ∑ k ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc 1 (3 * M₁),
                if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧
                   (((d * r₂ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) then (1 : ℝ) else 0 := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₁ _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₂ _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          have hγ1 : |γr r₁| * |γr r₂| ≤ 1 :=
            (mul_le_mul (hγr r₁) (hγr r₂) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
          refine (mul_le_of_le_one_left (norm_nonneg _) hγ1).trans ?_
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
          rw [norm_mul, norm_mul, RCLike.norm_conj]
          have hβ2 : ‖β k‖ * ‖β k‖ ≤ 1 :=
            (mul_le_mul (hβ1 k hk) (hβ1 k hk) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
          refine (mul_le_of_le_one_left (norm_nonneg _) hβ2).trans ?_
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
          split_ifs
          · exact hphi1 m
          · rw [norm_zero]
        refine hstep1.trans_eq ?_
        -- Swap `(d, r₁, r₂)` inside `(k, m)`!
        have hsw : ∀ (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ),
            (∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ∑ k ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc 1 (3 * M₁), f d r₁ r₂ k m) =
            ∑ k ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc 1 (3 * M₁), ∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, f d r₁ r₂ k m := by
          intro f
          have s1 : ∀ d r₁, (∑ r₂ ∈ Rset, ∑ k ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc 1 (3 * M₁), f d r₁ r₂ k m) =
              ∑ k ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc 1 (3 * M₁), ∑ r₂ ∈ Rset, f d r₁ r₂ k m := fun d r₁ => by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          have s2 : ∀ d, (∑ r₁ ∈ Rset, ∑ k ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc 1 (3 * M₁), ∑ r₂ ∈ Rset, f d r₁ r₂ k m) =
              ∑ k ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc 1 (3 * M₁), ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, f d r₁ r₂ k m := fun d => by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          simp_rw [s1, s2]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        exact hsw _
      have hcount_km : ∀ k ∈ Finset.Icc K₁ K₂, ∀ m ∈ Finset.Icc 1 (3 * M₁),
          (∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
            if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧
               (((d * r₂ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) then (1 : ℝ) else 0) ≤
          (Cdiv * (7 * (X : ℝ)) ^ η) ^ 3 := by
        intro k hk m hm
        obtain ⟨hne0, hτ⟩ := hdiv_mk m hm k hk
        set N : ℕ := (((m * k : ℕ) : ℤ) - a).natAbs
        have hle_div : (∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
            if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧
               (((d * r₂ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) then (1 : ℝ) else 0) ≤
            (N.divisors.card : ℝ) ^ 3 := by
          have h1 : ∀ d ∈ Dset, ∀ r₁ ∈ Rset, ∀ r₂ ∈ Rset,
              (if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧
                  (((d * r₂ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) then (1 : ℝ) else 0) ≤
              (if d ∈ N.divisors then (1 : ℝ) else 0) *
              (if r₁ ∈ N.divisors then (1 : ℝ) else 0) *
              (if r₂ ∈ N.divisors then (1 : ℝ) else 0) := by
            intro d _ r₁ _ r₂ _
            by_cases h : (((d * r₁ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧
                (((d * r₂ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a))
            · have hd_N : d ∈ N.divisors := Nat.mem_divisors.mpr
                ⟨Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_right d r₁)) h.1)), hne0⟩
              have hr₁_N : r₁ ∈ N.divisors := Nat.mem_divisors.mpr
                ⟨Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_left r₁ d)) h.1)), hne0⟩
              have hr₂_N : r₂ ∈ N.divisors := Nat.mem_divisors.mpr
                ⟨Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_left r₂ d)) h.2)), hne0⟩
              simp only [hd_N, hr₁_N, hr₂_N, ↓reduceIte, mul_one]
              split_ifs <;> norm_num
            · rw [ite_eq_right h]; positivity
          calc _ ≤ ∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
                (if d ∈ N.divisors then (1 : ℝ) else 0) *
                (if r₁ ∈ N.divisors then (1 : ℝ) else 0) *
                (if r₂ ∈ N.divisors then (1 : ℝ) else 0) :=
                Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun r₁ hr₁ => Finset.sum_le_sum fun r₂ hr₂ => h1 d hd r₁ hr₁ r₂ hr₂
            _ = (∑ d ∈ Dset, if d ∈ N.divisors then (1 : ℝ) else 0) *
                (∑ r₁ ∈ Rset, if r₁ ∈ N.divisors then (1 : ℝ) else 0) *
                (∑ r₂ ∈ Rset, if r₂ ∈ N.divisors then (1 : ℝ) else 0) := by
                have hinner : ∀ d ∈ Dset,
                    (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
                      (if d ∈ N.divisors then (1 : ℝ) else 0) *
                      (if r₁ ∈ N.divisors then (1 : ℝ) else 0) *
                      (if r₂ ∈ N.divisors then (1 : ℝ) else 0)) =
                    (if d ∈ N.divisors then (1 : ℝ) else 0) *
                    (∑ r₁ ∈ Rset, if r₁ ∈ N.divisors then (1 : ℝ) else 0) *
                    (∑ r₂ ∈ Rset, if r₂ ∈ N.divisors then (1 : ℝ) else 0) := by
                  intro d _
                  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
                  rw [← Finset.mul_sum]
                rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← Finset.sum_mul]
            _ ≤ (N.divisors.card : ℝ) * (N.divisors.card : ℝ) * (N.divisors.card : ℝ) := by
                have hleS : ∀ S : Finset ℕ, (∑ x ∈ S, if x ∈ N.divisors then (1 : ℝ) else 0) ≤ (N.divisors.card : ℝ) := fun S => by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                  exact_mod_cast Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)
                exact mul_le_mul (mul_le_mul (hleS Dset) (hleS Rset) (Finset.sum_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _))
                  (hleS Rset) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
            _ = (N.divisors.card : ℝ) ^ 3 := by ring
        exact hle_div.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hτ 3)
      have hcardK : ((Finset.Icc K₁ K₂).card : ℝ) ≤ 2 * (K₁ : ℝ) := by
        have : (Finset.Icc K₁ K₂).card ≤ 2 * K₁ := by rw [Nat.card_Icc]; omega
        exact_mod_cast this
      have hcardM : ((Finset.Icc 1 (3 * M₁)).card : ℝ) = 3 * (M₁ : ℝ) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]; push_cast; ring
      have hDK : (D₁ : ℝ) / (K₁ : ℝ) ≤ (X : ℝ) ^ (-(ε / 20)) := by
        calc (D₁ : ℝ) / (K₁ : ℝ) ≤ (D₂ : ℝ) / (K₁ : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hD) hK₁_pos.le
          _ ≤ ((K₁ : ℝ) / (X : ℝ) ^ (ε / 10)) / (K₁ : ℝ) := div_le_div_of_nonneg_right hD_hi hK₁_pos.le
          _ = (X : ℝ) ^ (-(ε / 10)) := by
              rw [div_div, mul_comm _ (K₁ : ℝ), ← div_div, div_self hK₁_pos.ne', one_div, Real.rpow_neg hXpos.le]
          _ ≤ (X : ℝ) ^ (-(ε / 20)) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])
      have hpow3 : (Cdiv * (7 * (X : ℝ)) ^ η) ^ 3 = Cdiv ^ 3 * (7 : ℝ) ^ (3 * η) * (X : ℝ) ^ (3 * η) := by
        have h7p : ((7 : ℝ) ^ η) ^ (3 : ℕ) = (7 : ℝ) ^ (3 * η) := by
          rw [← Real.rpow_natCast ((7 : ℝ) ^ η) 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 7)]; norm_num; ring_nf
        have hXp : ((X : ℝ) ^ η) ^ (3 : ℕ) = (X : ℝ) ^ (3 * η) := by
          rw [← Real.rpow_natCast ((X : ℝ) ^ η) 3, ← Real.rpow_mul hXpos.le]; norm_num; ring_nf
        rw [Real.mul_rpow (by norm_num) hXpos.le, mul_pow, mul_pow, h7p, hXp]; ring
      calc _ ≤ ∑ _k ∈ Finset.Icc K₁ K₂, ∑ _m ∈ Finset.Icc 1 (3 * M₁), (Cdiv * (7 * (X : ℝ)) ^ η) ^ 3 :=
            htri.trans (Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun m hm => hcount_km k hk m hm)
        _ = ((Finset.Icc K₁ K₂).card : ℝ) * (((Finset.Icc 1 (3 * M₁)).card : ℝ) * (Cdiv * (7 * (X : ℝ)) ^ η) ^ 3) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (K₁ : ℝ)) * ((3 * (M₁ : ℝ)) * (Cdiv * (7 * (X : ℝ)) ^ η) ^ 3) := by
            rw [hcardM]; exact mul_le_mul_of_nonneg_right hcardK (by positivity)
        _ = 6 * Cdiv ^ 3 * (7 : ℝ) ^ (3 * η) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
              (((D₁ : ℝ) / (K₁ : ℝ)) * (X : ℝ) ^ (3 * η)) := by
            rw [hpow3]; field_simp [hD₁_pos.ne', hK₁_pos.ne']; ring
        _ ≤ 6 * Cdiv ^ 3 * (7 : ℝ) ^ (3 * η) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
              ((X : ℝ) ^ (-(ε / 20)) * (X : ℝ) ^ (3 * η)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hDK (by positivity)) (by positivity)
        _ = 6 * Cdiv ^ 3 * (7 : ℝ) ^ (3 * η) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
              (X : ℝ) ^ (-(ε / 20) + 3 * η) := by rw [← Real.rpow_add hXpos]
    -- 2B. Large `c_k ≥ C₀` (`k₁ ≠ k₂`) bound via `card_badK_le_bfi` + `card_Icc_mul_dvd_sub_le` + divisor counting on `r₁, r₂`:
    have hBadCk_bd :
        ‖∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ((γr r₁ * γr r₂ : ℝ) : ℂ) *
          ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
            ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
              if k₁ ≠ k₂ ∧ C₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d then
                β k₁ * starRingEnd ℂ (β k₂) *
                  ∑ m ∈ Finset.Icc 1 (3 * M₁),
                    if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                       (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then
                      dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0
              else 0‖ ≤
        512 * Cdiv ^ 2 * (7 : ℝ) ^ (2 * η) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
          (X : ℝ) ^ (-(ε / 20) + 3 * η) := by
      have hper_d : ∀ d ∈ Dset,
          ‖∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ((γr r₁ * γr r₂ : ℝ) : ℂ) *
            ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
              ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
                if k₁ ≠ k₂ ∧ C₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d then
                  β k₁ * starRingEnd ℂ (β k₂) *
                    ∑ m ∈ Finset.Icc 1 (3 * M₁),
                      if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                         (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then
                        dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0
                else 0‖ ≤
          (32 * (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (C₀ : ℝ))) * (4 * (M₁ : ℝ) / (D₁ : ℝ)) *
            (Cdiv * (7 * (X : ℝ)) ^ η) ^ 2 := by
        intro d hd
        have hd_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
        have hd1 : 1 ≤ d := hD₁.trans hd_icc.1
        have hd_le_3M : d ≤ 3 * M₁ := hd_icc.2.trans hD₂_le_3M₁
        let Kd := (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d)
        let BadK := (Kd ×ˢ Kd).filter (fun p => p.1 ≠ p.2 ∧ C₀ ≤ Nat.gcd p.1 p.2 ∧ p.1 % d = p.2 % d)
        have hBadK := card_badK_le_bfi hK₁ hK₂ hD₁ hd_icc.1 hC₀_ge1
        have htri_d :
            ‖∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ((γr r₁ * γr r₂ : ℝ) : ℂ) *
              ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
                ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
                  if k₁ ≠ k₂ ∧ C₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d then
                    β k₁ * starRingEnd ℂ (β k₂) *
                      ∑ m ∈ Finset.Icc 1 (3 * M₁),
                        if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                           (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then
                          dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0
                  else 0‖ ≤ ∑ p ∈ BadK,
            ∑ m ∈ (Finset.Icc 1 (3 * M₁)).filter (fun m : ℕ => (d : ℤ) ∣ (((m * p.1 : ℕ) : ℤ) - a)),
              ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
                if (((d * r₁ : ℕ) : ℤ) ∣ (((m * p.1 : ℕ) : ℤ) - a)) ∧
                   (((d * r₂ : ℕ) : ℤ) ∣ (((m * p.2 : ℕ) : ℤ) - a)) then (1 : ℝ) else 0 := by
          have h1 :
              ‖∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ((γr r₁ * γr r₂ : ℝ) : ℂ) *
                ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
                  ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
                    if k₁ ≠ k₂ ∧ C₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d then
                      β k₁ * starRingEnd ℂ (β k₂) *
                        ∑ m ∈ Finset.Icc 1 (3 * M₁),
                          if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                             (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then
                            dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0
                    else 0‖ ≤ ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ∑ p ∈ BadK,
              ∑ m ∈ (Finset.Icc 1 (3 * M₁)).filter (fun m : ℕ => (d : ℤ) ∣ (((m * p.1 : ℕ) : ℤ) - a)),
                if (((d * r₁ : ℕ) : ℤ) ∣ (((m * p.1 : ℕ) : ℤ) - a)) ∧
                   (((d * r₂ : ℕ) : ℤ) ∣ (((m * p.2 : ℕ) : ℤ) - a)) then (1 : ℝ) else 0 := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₁ _ => ?_)
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₂ _ => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
            have hγ1 : |γr r₁| * |γr r₂| ≤ 1 :=
              (mul_le_mul (hγr r₁) (hγr r₂) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
            refine (mul_le_of_le_one_left (norm_nonneg _) hγ1).trans ?_
            rw [← Finset.sum_product', ← Finset.sum_filter]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
            have hpP := (Finset.mem_filter.mp hp).1
            have hp1I := (Finset.mem_filter.mp (Finset.mem_product.mp hpP).1).1
            have hp2I := (Finset.mem_filter.mp (Finset.mem_product.mp hpP).2).1
            rw [norm_mul, norm_mul, RCLike.norm_conj]
            have hβ2 : ‖β p.1‖ * ‖β p.2‖ ≤ 1 :=
              (mul_le_mul (hβ1 p.1 hp1I) (hβ1 p.2 hp2I) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
            refine (mul_le_of_le_one_left (norm_nonneg _) hβ2).trans ?_
            rw [Finset.sum_filter]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
            by_cases hc : (((d * r₁ : ℕ) : ℤ) ∣ (((m * p.1 : ℕ) : ℤ) - a)) ∧
                (((d * r₂ : ℕ) : ℤ) ∣ (((m * p.2 : ℕ) : ℤ) - a))
            · have hmd : (d : ℤ) ∣ (((m * p.1 : ℕ) : ℤ) - a) :=
                dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_right d r₁)) hc.1
              rw [ite_eq_left hc, ite_eq_left hmd, ite_eq_left hc]
              exact hphi1 m
            · rw [ite_eq_right hc, norm_zero]; split_ifs <;> norm_num
          refine h1.trans_eq ?_
          have s1 : ∀ r₁, (∑ r₂ ∈ Rset, ∑ p ∈ BadK,
              ∑ m ∈ (Finset.Icc 1 (3 * M₁)).filter (fun m : ℕ => (d : ℤ) ∣ (((m * p.1 : ℕ) : ℤ) - a)),
                if (((d * r₁ : ℕ) : ℤ) ∣ (((m * p.1 : ℕ) : ℤ) - a)) ∧
                   (((d * r₂ : ℕ) : ℤ) ∣ (((m * p.2 : ℕ) : ℤ) - a)) then (1 : ℝ) else 0) =
              ∑ p ∈ BadK, ∑ m ∈ (Finset.Icc 1 (3 * M₁)).filter (fun m : ℕ => (d : ℤ) ∣ (((m * p.1 : ℕ) : ℤ) - a)),
                ∑ r₂ ∈ Rset, if (((d * r₁ : ℕ) : ℤ) ∣ (((m * p.1 : ℕ) : ℤ) - a)) ∧
                   (((d * r₂ : ℕ) : ℤ) ∣ (((m * p.2 : ℕ) : ℤ) - a)) then (1 : ℝ) else 0 := fun r₁ => by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          simp_rw [s1]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        have hcount_r : ∀ p ∈ BadK, ∀ m ∈ (Finset.Icc 1 (3 * M₁)).filter (fun m : ℕ => (d : ℤ) ∣ (((m * p.1 : ℕ) : ℤ) - a)),
            (∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
              if (((d * r₁ : ℕ) : ℤ) ∣ (((m * p.1 : ℕ) : ℤ) - a)) ∧
                 (((d * r₂ : ℕ) : ℤ) ∣ (((m * p.2 : ℕ) : ℤ) - a)) then (1 : ℝ) else 0) ≤
            (Cdiv * (7 * (X : ℝ)) ^ η) ^ 2 := by
          intro p hp m hm
          have hpP := (Finset.mem_filter.mp hp).1
          have hp1I := (Finset.mem_filter.mp (Finset.mem_product.mp hpP).1).1
          have hp2I := (Finset.mem_filter.mp (Finset.mem_product.mp hpP).2).1
          have hmI := (Finset.mem_filter.mp hm).1
          obtain ⟨hne1, hτ1⟩ := hdiv_mk m hmI p.1 hp1I
          obtain ⟨hne2, hτ2⟩ := hdiv_mk m hmI p.2 hp2I
          set N₁ := (((m * p.1 : ℕ) : ℤ) - a).natAbs
          set N₂ := (((m * p.2 : ℕ) : ℤ) - a).natAbs
          calc _ ≤ ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
                (if r₁ ∈ N₁.divisors then (1 : ℝ) else 0) * (if r₂ ∈ N₂.divisors then (1 : ℝ) else 0) := by
                refine Finset.sum_le_sum fun r₁ _ => Finset.sum_le_sum fun r₂ _ => ?_
                by_cases h : (((d * r₁ : ℕ) : ℤ) ∣ (((m * p.1 : ℕ) : ℤ) - a)) ∧
                    (((d * r₂ : ℕ) : ℤ) ∣ (((m * p.2 : ℕ) : ℤ) - a))
                · have h1 : r₁ ∈ N₁.divisors := Nat.mem_divisors.mpr
                    ⟨Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_left r₁ d)) h.1)), hne1⟩
                  have h2 : r₂ ∈ N₂.divisors := Nat.mem_divisors.mpr
                    ⟨Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_left r₂ d)) h.2)), hne2⟩
                  rw [ite_eq_left h, ite_eq_left h1, ite_eq_left h2, mul_one]
                · rw [ite_eq_right h]; positivity
            _ = (∑ r₁ ∈ Rset, if r₁ ∈ N₁.divisors then (1 : ℝ) else 0) *
                (∑ r₂ ∈ Rset, if r₂ ∈ N₂.divisors then (1 : ℝ) else 0) := by
                simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
            _ ≤ (N₁.divisors.card : ℝ) * (N₂.divisors.card : ℝ) := by
                have hleS : ∀ N : ℕ, (∑ r ∈ Rset, if r ∈ N.divisors then (1 : ℝ) else 0) ≤ (N.divisors.card : ℝ) := fun N => by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                  exact_mod_cast Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)
                exact mul_le_mul (hleS N₁) (hleS N₂) (Finset.sum_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _)
            _ ≤ (Cdiv * (7 * (X : ℝ)) ^ η) * (Cdiv * (7 * (X : ℝ)) ^ η) :=
                mul_le_mul hτ1 hτ2 (Nat.cast_nonneg _) (by positivity)
            _ = (Cdiv * (7 * (X : ℝ)) ^ η) ^ 2 := by ring
        have hcard_m : ∀ p ∈ BadK,
            (((Finset.Icc 1 (3 * M₁)).filter (fun m : ℕ => (d : ℤ) ∣ (((m * p.1 : ℕ) : ℤ) - a))).card : ℝ) ≤
            4 * (M₁ : ℝ) / (D₁ : ℝ) := by
          intro p hp
          have hp1_cop : p.1.Coprime d := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2
          have hc := card_Icc_mul_dvd_sub_le (a := a) (R := 3 * M₁) hd1 hp1_cop
          have h1 : (((Finset.Icc 1 (3 * M₁)).filter (fun m : ℕ => (d : ℤ) ∣ (((m * p.1 : ℕ) : ℤ) - a))).card : ℝ) ≤
              3 * (M₁ : ℝ) / (d : ℝ) + 1 := by
            have hcR : (((Finset.Icc 1 (3 * M₁)).filter (fun m : ℕ => (d : ℤ) ∣ (((m * p.1 : ℕ) : ℤ) - a))).card : ℝ) ≤
                ((3 * M₁ / d : ℕ) : ℝ) + 1 := by exact_mod_cast hc
            have hdiv : ((3 * M₁ / d : ℕ) : ℝ) ≤ 3 * (M₁ : ℝ) / (d : ℝ) := by
              have := Nat.cast_div_le (α := ℝ) (m := 3 * M₁) (n := d)
              push_cast at this; exact this
            linarith only [hcR, hdiv]
          have h2 : (1 : ℝ) ≤ (M₁ : ℝ) / (d : ℝ) := by
            -- Note `d ≤ D₂ ≤ M₁` from `hD₂_le_3M₁`? Wait: we have `d ≤ 3 M₁` so `1 ≤ 3 M₁ / d`; use `4 M₁ / d` or `6 M₁ / d`!
            have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
            have hDM_le : (d : ℝ) ≤ (M₁ : ℝ) := by
              -- Re-verify `d ≤ D₂ ≤ M₁` from `hD₂_le_3M₁`? Better: check `d ≤ M₁` directly!
              have hK1_hi : (K₁ : ℝ) ≤ 16 * (X : ℝ) ^ ((1 : ℝ) / 2) := (by exact_mod_cast hK : (K₁ : ℝ) ≤ (K₂ : ℝ)).trans hK_hi
              have hM1_lo : (X : ℝ) ^ (1 - ε / 40) / (K₁ : ℝ) ≤ (M₁ : ℝ) := by
                rw [div_le_iff₀ hK₁_pos]; exact_mod_cast hMK_lo
              have hDM : (D₂ : ℝ) / (M₁ : ℝ) ≤ 256 * (X : ℝ) ^ (-(3 * ε / 40)) := by
                calc (D₂ : ℝ) / (M₁ : ℝ)
                    ≤ ((K₁ : ℝ) / (X : ℝ) ^ (ε / 10)) / ((X : ℝ) ^ (1 - ε / 40) / (K₁ : ℝ)) :=
                      div_le_div₀ (by positivity) hD_hi (by positivity) hM1_lo
                  _ = (K₁ : ℝ) ^ 2 / ((X : ℝ) ^ (ε / 10) * (X : ℝ) ^ (1 - ε / 40)) := by
                      field_simp [hK₁_pos.ne', (Real.rpow_pos_of_pos hXpos _).ne']
                  _ ≤ (16 * (X : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 / ((X : ℝ) ^ (1 + 3 * ε / 40)) := by
                      rw [← Real.rpow_add hXpos, show ε / 10 + (1 - ε / 40) = 1 + 3 * ε / 40 by ring]
                      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hK₁_pos.le hK1_hi 2) (by positivity)
                  _ = 256 * (X : ℝ) / ((X : ℝ) ^ (1 + 3 * ε / 40)) := by
                      rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hXpos.le]; norm_num
                  _ = 256 * (X : ℝ) ^ (-(3 * ε / 40)) := by
                      rw [mul_div_assoc]; congr 1
                      rw [show -(3 * ε / 40) = 1 - (1 + 3 * ε / 40) by ring, Real.rpow_sub hXpos, Real.rpow_one]
              have hle1 : 256 * (X : ℝ) ^ (-(3 * ε / 40)) ≤ 1 := by
                rw [Real.rpow_neg hXpos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hXpos _), one_mul]
                calc (256 : ℝ) ≤ 512 := by norm_num
                  _ ≤ (X : ℝ) ^ (ε / 40) := hXeps40_ge
                  _ ≤ (X : ℝ) ^ (3 * ε / 40) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])
              exact (by exact_mod_cast hd_icc.2 : (d : ℝ) ≤ (D₂ : ℝ)).trans ((div_le_one hM₁_pos).mp (hDM.trans hle1))
            exact (one_le_div hd_pos).mpr hDM_le
          have h3 : 3 * (M₁ : ℝ) / (d : ℝ) + 1 ≤ 4 * (M₁ : ℝ) / (d : ℝ) := by
            linarith only [h2, show 3 * (M₁ : ℝ) / (d : ℝ) + (M₁ : ℝ) / (d : ℝ) = 4 * (M₁ : ℝ) / (d : ℝ) by ring]
          exact (h1.trans h3).trans (div_le_div_of_nonneg_left (by positivity) hD₁_pos (by exact_mod_cast hd_icc.1))
        calc _ ≤ ∑ p ∈ BadK, ∑ _m ∈ (Finset.Icc 1 (3 * M₁)).filter (fun m : ℕ => (d : ℤ) ∣ (((m * p.1 : ℕ) : ℤ) - a)),
              (Cdiv * (7 * (X : ℝ)) ^ η) ^ 2 :=
              htri_d.trans (Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun m hm => hcount_r p hp m hm)
          _ ≤ ∑ _p ∈ BadK, (4 * (M₁ : ℝ) / (D₁ : ℝ)) * (Cdiv * (7 * (X : ℝ)) ^ η) ^ 2 := by
              refine Finset.sum_le_sum fun p hp => ?_
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (hcard_m p hp) (by positivity)
          _ = (BadK.card : ℝ) * ((4 * (M₁ : ℝ) / (D₁ : ℝ)) * (Cdiv * (7 * (X : ℝ)) ^ η) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (32 * (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (C₀ : ℝ))) * ((4 * (M₁ : ℝ) / (D₁ : ℝ)) * (Cdiv * (7 * (X : ℝ)) ^ η) ^ 2) :=
              mul_le_mul_of_nonneg_right hBadK (by positivity)
          _ = _ := by ring
      have hD_card : (Dset.card : ℝ) ≤ 2 * (D₁ : ℝ) := by
        have : Dset.card ≤ 2 * D₁ := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
        exact_mod_cast this
      have hpow2 : (Cdiv * (7 * (X : ℝ)) ^ η) ^ 2 = Cdiv ^ 2 * (7 : ℝ) ^ (2 * η) * (X : ℝ) ^ (2 * η) := by
        rw [Real.mul_rpow (by norm_num) hXpos.le, mul_pow, mul_pow,
          ← Real.rpow_natCast ((7 : ℝ) ^ η) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 7),
          ← Real.rpow_natCast ((X : ℝ) ^ η) 2, ← Real.rpow_mul hXpos.le]; ring_nf
      calc _ ≤ ∑ _d ∈ Dset, (32 * (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (C₀ : ℝ))) * (4 * (M₁ : ℝ) / (D₁ : ℝ)) *
              (Cdiv * (7 * (X : ℝ)) ^ η) ^ 2 := (norm_sum_le _ _).trans (Finset.sum_le_sum hper_d)
        _ = (Dset.card : ℝ) * ((32 * (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (C₀ : ℝ))) * (4 * (M₁ : ℝ) / (D₁ : ℝ)) *
              (Cdiv * (7 * (X : ℝ)) ^ η) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (D₁ : ℝ)) * ((32 * (K₁ : ℝ) ^ 2 / ((D₁ : ℝ) * (C₀ : ℝ))) * (4 * (M₁ : ℝ) / (D₁ : ℝ)) *
              (Cdiv * (7 * (X : ℝ)) ^ η) ^ 2) := mul_le_mul_of_nonneg_right hD_card (by positivity)
        _ = 256 * Cdiv ^ 2 * (7 : ℝ) ^ (2 * η) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
              ((1 / (C₀ : ℝ)) * (X : ℝ) ^ (2 * η)) := by
            rw [hpow2]; field_simp [hD₁_pos.ne', (show (C₀ : ℝ) ≠ 0 by positivity)]; ring
        _ ≤ 256 * Cdiv ^ 2 * (7 : ℝ) ^ (2 * η) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
              ((2 * (X : ℝ) ^ (-(ε / 20))) * (X : ℝ) ^ (3 * η)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul hC₀_inv
              (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hη])) (by positivity) (by positivity)) (by positivity)
        _ = 512 * Cdiv ^ 2 * (7 : ℝ) ^ (2 * η) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
              (X : ℝ) ^ (-(ε / 20) + 3 * η) := by
            rw [show 256 * Cdiv ^ 2 * (7 : ℝ) ^ (2 * η) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
              ((2 * (X : ℝ) ^ (-(ε / 20))) * (X : ℝ) ^ (3 * η)) =
              512 * Cdiv ^ 2 * (7 : ℝ) ^ (2 * η) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
              ((X : ℝ) ^ (-(ε / 20)) * (X : ℝ) ^ (3 * η)) by ring, ← Real.rpow_add hXpos]
    exact (norm_add_le _ _).trans ((add_le_add hDiag_bd hBadCk_bd).trans_eq (by ring))
  -- 3. Combine `hS1_diff` and `hM1_diff` and absorb constants + `1 + log(2 X)` into `X^(ε/40 - ε/20 + 3η)`!
  have hlog_bound : K_tot * (1 + Real.log (2 * (X : ℝ))) ≤ (X : ℝ) ^ (ε / 50) := by
    have hlogX_bd : Real.log (X : ℝ) ≤ (1 / (4 * K_tot)) * (X : ℝ) ^ (ε / 100) := by
      have h := hXlog (X : ℝ) hX_log
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hX1), Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hXpos _)] at h
      exact h
    have hK_le : 4 * K_tot ≤ (X : ℝ) ^ (ε / 100) := by
      have hN : (100 : ℝ) / ε ≤ (⌈100 / ε⌉₊ + 1 : ℕ) := by
        push_cast; linarith [Nat.le_ceil (100 / ε)]
      have hexp_ge : 1 ≤ (ε / 100) * ((⌈100 / ε⌉₊ + 1 : ℕ) : ℝ) := by
        have := mul_le_mul_of_nonneg_left hN (by positivity : (0 : ℝ) ≤ ε / 100)
        have h1 : (ε / 100) * (100 / ε) = 1 := by field_simp [hε.ne']
        linarith only [this, h1]
      have hpow : (4 * K_tot) ^ (⌈100 / ε⌉₊ + 1) ≤ ((X : ℝ) ^ (ε / 100)) ^ (⌈100 / ε⌉₊ + 1) := by
        rw [← Real.rpow_natCast ((X : ℝ) ^ (ε / 100)) (⌈100 / ε⌉₊ + 1), ← Real.rpow_mul hXpos.le]
        exact hX_K.trans (by
          calc (X : ℝ) = (X : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (X : ℝ) ^ ((ε / 100) * ((⌈100 / ε⌉₊ + 1 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le hX1 hexp_ge)
      exact le_of_pow_le_pow_left₀ (Nat.succ_ne_zero _) (by positivity) hpow
    have h1log2X : 1 + Real.log (2 * (X : ℝ)) ≤ 2 * Real.log (X : ℝ) := by
      have hX2000 : (2000 : ℝ) ≤ Real.log (X : ℝ) := by
        rw [← Real.log_exp 2000]; exact Real.log_le_log (Real.exp_pos 2000) hX_exp
      rw [Real.log_mul (by norm_num) hXpos.ne']
      linarith only [hX2000, Real.log_two_lt_d9]
    have hKlog : K_tot * (1 + Real.log (2 * (X : ℝ))) ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (ε / 100) := by
      calc K_tot * (1 + Real.log (2 * (X : ℝ)))
          ≤ K_tot * (2 * Real.log (X : ℝ)) := mul_le_mul_of_nonneg_left h1log2X hKtot_pos.le
        _ ≤ K_tot * (2 * ((1 / (4 * K_tot)) * (X : ℝ) ^ (ε / 100))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogX_bd (by norm_num)) hKtot_pos.le
        _ = (1 / 2 : ℝ) * (X : ℝ) ^ (ε / 100) := by field_simp [hKtot_pos.ne']; ring
    have hX100 : (X : ℝ) ^ (ε / 100) ≤ (X : ℝ) ^ (ε / 50) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])
    have hXpos100 : 0 ≤ (X : ℝ) ^ (ε / 100) := by positivity
    linarith only [hKlog, hX100, hXpos100]
  have h1log2X_ge1 : (1 : ℝ) ≤ 1 + Real.log (2 * (X : ℝ)) := by
    have := Real.log_nonneg (by linarith only [hX1] : (1 : ℝ) ≤ 2 * (X : ℝ))
    linarith only [this]
  have hrew : (stage1S1Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1M1Bfi M₁ Dset Rset γr K₁ K₂ β) -
      (stage1S1GoodBfi a M₁ C₀ Dset Rset γr K₁ K₂ β - stage1M1GoodBfi M₁ C₀ Dset Rset γr K₁ K₂ β) =
      (stage1S1Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1S1GoodBfi a M₁ C₀ Dset Rset γr K₁ K₂ β) -
      (stage1M1Bfi M₁ Dset Rset γr K₁ K₂ β - stage1M1GoodBfi M₁ C₀ Dset Rset γr K₁ K₂ β) := by ring
  rw [hrew]
  calc ‖(stage1S1Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1S1GoodBfi a M₁ C₀ Dset Rset γr K₁ K₂ β) -
        (stage1M1Bfi M₁ Dset Rset γr K₁ K₂ β - stage1M1GoodBfi M₁ C₀ Dset Rset γr K₁ K₂ β)‖
      ≤ ‖stage1S1Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1S1GoodBfi a M₁ C₀ Dset Rset γr K₁ K₂ β‖ +
        ‖stage1M1Bfi M₁ Dset Rset γr K₁ K₂ β - stage1M1GoodBfi M₁ C₀ Dset Rset γr K₁ K₂ β‖ := norm_sub_le _ _
    _ ≤ (6 * Cdiv ^ 3 * (7 : ℝ) ^ (3 * η) + 512 * Cdiv ^ 2 * (7 : ℝ) ^ (2 * η)) *
          (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 20) + 3 * η) +
        (8 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * 66) * (1 + Real.log (2 * (X : ℝ))) *
          (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 20) + 3 * η) := by
          refine add_le_add hS1_diff (hM1_diff.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hη])) (by positivity)))
    _ ≤ (K_tot / 16) * (1 + Real.log (2 * (X : ℝ))) *
          (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 20) + 3 * η) := by
          have hcoef : (6 * Cdiv ^ 3 * (7 : ℝ) ^ (3 * η) + 512 * Cdiv ^ 2 * (7 : ℝ) ^ (2 * η)) +
              (8 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * 66) * (1 + Real.log (2 * (X : ℝ))) ≤
              (K_tot / 16) * (1 + Real.log (2 * (X : ℝ))) := by
            have hA : 6 * Cdiv ^ 3 * (7 : ℝ) ^ (3 * η) + 512 * Cdiv ^ 2 * (7 : ℝ) ^ (2 * η) ≤
                (6 * Cdiv ^ 3 * (7 : ℝ) ^ (3 * η) + 512 * Cdiv ^ 2 * (7 : ℝ) ^ (2 * η)) * (1 + Real.log (2 * (X : ℝ))) :=
              le_mul_of_one_le_right (by positivity) h1log2X_ge1
            dsimp only [K_tot]
            linarith only [hA, h1log2X_ge1]
          calc _ = ((6 * Cdiv ^ 3 * (7 : ℝ) ^ (3 * η) + 512 * Cdiv ^ 2 * (7 : ℝ) ^ (2 * η)) +
                (8 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * 66) * (1 + Real.log (2 * (X : ℝ)))) *
                ((((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 20) + 3 * η)) := by ring
            _ ≤ ((K_tot / 16) * (1 + Real.log (2 * (X : ℝ)))) *
                ((((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 20) + 3 * η)) :=
                mul_le_mul_of_nonneg_right hcoef (by positivity)
            _ = _ := by ring
    _ = (1 / 16 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
          ((K_tot * (1 + Real.log (2 * (X : ℝ)))) * (X : ℝ) ^ (-(ε / 20) + 3 * η)) := by ring
    _ ≤ (1 / 16 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
          ((X : ℝ) ^ (ε / 50) * (X : ℝ) ^ (-(ε / 20) + 3 * η)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog_bound (by positivity)) (by positivity)
    _ ≤ (1 / 16 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 40)) := by
          rw [← Real.rpow_add hXpos]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1
            (by dsimp only [η]; linarith only [hε])) (by positivity)

end
end Bfi47
