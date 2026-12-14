import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionSeamSepCoreFI

/-!
# Type II Dispersion Seam Separation Difference Bound (`TypeIIDispersionSeamSepDiffFI`)

Compares `seamGoodSwapSum` against `seamMainSepSum` on a single `t₀` slice `S`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical
open Complex Real


/-- Separated swapped sum `MainSepSum` on a single `t₀` slice `S` (using `seamFSwapTrunc`,
so there is NO cross-condition `gcd(|u₁|, |u₂|) ≤ B_u` on `(z₁, z₂)`!). -/
noncomputable def seamMainSepSum (D p G_bad E_bad B_sq T_bad R_small R_hi B_u t₀ : ℕ) (hp : 1 ≤ p)
    (S : Finset (ℤ × ℤ)) (α : ℤ × ℤ → ℂ) : ℂ :=
  ∑ g ∈ (Finset.Icc 1 G_bad).filter Odd,
    ∑ ℓ ∈ (Finset.Icc 1 G_bad).filter Odd, (ArithmeticFunction.moebius ℓ : ℂ) *
      ∑ e ∈ Finset.range (Nat.log 2 E_bad + 1),
        if 2 ^ e ≤ E_bad then
          ∑ z ∈ (S ×ˢ S).filter (fun z =>
              z2Det z.1 z.2 ≠ 0 ∧ seamUCoord p t₀ hp z.1 ≠ 0 ∧ seamUCoord p t₀ hp z.2 ≠ 0 ∧
              ((g * ℓ : ℕ) : ℤ) ∣ z.1.1 ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.2.1 ∧
              (2 ^ e * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs ∧
              ¬ (2 ^ (e + 1) * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs),
            α z.1 * starRingEnd ℂ (α z.2) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e hp z.1 z.2
        else 0

/-- Good-pair swapped sum `GoodSwapSum` on a single `t₀` slice `S`. -/
noncomputable def seamGoodSwapSum (D p G_bad E_bad B_sq T_bad Δ_cut R_small R_hi : ℕ)
    (S : Finset (ℤ × ℤ)) (α : ℤ × ℤ → ℂ) : ℂ :=
  ∑ z ∈ (S ×ˢ S).filter (fun z => IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2),
    let g := Nat.gcd z.1.1.natAbs z.2.1.natAbs
    let e := (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs.factorization 2
    α z.1 * starRingEnd ℂ (α z.2) * seamFSwap D p B_sq T_bad R_small R_hi g e z.1 z.2

set_option maxHeartbeats 800000 in
/-- Exact cancellation of `seamGoodSwapSum - seamMainSepSum` on good pairs with good `u`,
and `τ(|Δ|)^5` bound on all remaining pairs! -/
theorem seam_goodSwap_sub_mainSep_norm_le
    {L D p G_bad E_bad B_sq T_bad Δ_cut R_small R_hi B_u t₀ : ℕ}
    (hp : p.Prime) (hp_odd : Odd p)
    {S : Finset (ℤ × ℤ)}
    (hS : S ⊆ ((boxPrimOdd L).filter (fun ab => ¬ (p : ℤ) ∣ ab.1)).filter (fun ab => InCongLattice (p ^ 2) t₀ ab))
    {α : ℤ × ℤ → ℂ} (hα : ∀ z, ‖α z‖ ≤ 1) :
    ‖seamGoodSwapSum D p G_bad E_bad B_sq T_bad Δ_cut R_small R_hi S α -
      seamMainSepSum D p G_bad E_bad B_sq T_bad R_small R_hi B_u t₀ hp.one_le S α‖ ≤
      ∑ z ∈ (S ×ˢ S).filter (fun z => z2Det z.1 z.2 ≠ 0 ∧
          (¬ IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2 ∨
            seamUCoord p t₀ hp.one_le z.1 = 0 ∨ seamUCoord p t₀ hp.one_le z.2 = 0 ∨
            B_u < Nat.gcd (seamUCoord p t₀ hp.one_le z.1).natAbs (seamUCoord p t₀ hp.one_le z.2).natAbs)),
        ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) ^ 5 := by
  have hp1 : 1 ≤ p := hp.one_le
  set P_ne := (S ×ˢ S).filter (fun z => z2Det z.1 z.2 ≠ 0)
  let Gterm : (ℤ × ℤ) × (ℤ × ℤ) → ℂ := fun z =>
    if IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2 then
      let g := Nat.gcd z.1.1.natAbs z.2.1.natAbs
      let e := (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs.factorization 2
      α z.1 * starRingEnd ℂ (α z.2) * seamFSwap D p B_sq T_bad R_small R_hi g e z.1 z.2
    else 0
  let Mterm : (ℤ × ℤ) × (ℤ × ℤ) → ℂ := fun z =>
    if seamUCoord p t₀ hp1 z.1 ≠ 0 ∧ seamUCoord p t₀ hp1 z.2 ≠ 0 then
      ∑ g ∈ (Finset.Icc 1 G_bad).filter Odd,
        ∑ ℓ ∈ (Finset.Icc 1 G_bad).filter Odd, (ArithmeticFunction.moebius ℓ : ℂ) *
          ∑ e ∈ Finset.range (Nat.log 2 E_bad + 1),
            if 2 ^ e ≤ E_bad ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.1.1 ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.2.1 ∧
                (2 ^ e * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs ∧
                ¬ (2 ^ (e + 1) * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs then
              α z.1 * starRingEnd ℂ (α z.2) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e hp1 z.1 z.2
            else 0
    else 0
  have hG_eq : seamGoodSwapSum D p G_bad E_bad B_sq T_bad Δ_cut R_small R_hi S α = ∑ z ∈ P_ne, Gterm z := by
    unfold seamGoodSwapSum; dsimp only [Gterm]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext z; simp only [P_ne, Finset.mem_filter]
    exact ⟨fun ⟨h1, hg⟩ => ⟨⟨h1, hg.1⟩, hg⟩, fun ⟨⟨h1, _⟩, hg⟩ => ⟨h1, hg⟩⟩
  have hM_eq : seamMainSepSum D p G_bad E_bad B_sq T_bad R_small R_hi B_u t₀ hp1 S α = ∑ z ∈ P_ne, Mterm z := by
    unfold seamMainSepSum
    have hstep1 : ∀ g ∈ (Finset.Icc 1 G_bad).filter Odd, ∀ ℓ ∈ (Finset.Icc 1 G_bad).filter Odd,
        (ArithmeticFunction.moebius ℓ : ℂ) * ∑ e ∈ Finset.range (Nat.log 2 E_bad + 1),
          (if 2 ^ e ≤ E_bad then
            ∑ z ∈ (S ×ˢ S).filter (fun z =>
                z2Det z.1 z.2 ≠ 0 ∧ seamUCoord p t₀ hp1 z.1 ≠ 0 ∧ seamUCoord p t₀ hp1 z.2 ≠ 0 ∧
                ((g * ℓ : ℕ) : ℤ) ∣ z.1.1 ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.2.1 ∧
                (2 ^ e * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs ∧
                ¬ (2 ^ (e + 1) * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs),
              α z.1 * starRingEnd ℂ (α z.2) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e hp1 z.1 z.2
          else 0) =
        ∑ z ∈ P_ne, (ArithmeticFunction.moebius ℓ : ℂ) *
          ∑ e ∈ Finset.range (Nat.log 2 E_bad + 1),
            if seamUCoord p t₀ hp1 z.1 ≠ 0 ∧ seamUCoord p t₀ hp1 z.2 ≠ 0 then
              if 2 ^ e ≤ E_bad ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.1.1 ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.2.1 ∧
                  (2 ^ e * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs ∧
                  ¬ (2 ^ (e + 1) * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs then
                α z.1 * starRingEnd ℂ (α z.2) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e hp1 z.1 z.2
              else 0
            else 0 := by
      intro g _ ℓ _
      have he_rew : ∀ e ∈ Finset.range (Nat.log 2 E_bad + 1),
          (if 2 ^ e ≤ E_bad then
            ∑ z ∈ (S ×ˢ S).filter (fun z =>
                z2Det z.1 z.2 ≠ 0 ∧ seamUCoord p t₀ hp1 z.1 ≠ 0 ∧ seamUCoord p t₀ hp1 z.2 ≠ 0 ∧
                ((g * ℓ : ℕ) : ℤ) ∣ z.1.1 ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.2.1 ∧
                (2 ^ e * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs ∧
                ¬ (2 ^ (e + 1) * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs),
              α z.1 * starRingEnd ℂ (α z.2) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e hp1 z.1 z.2
          else 0) =
          ∑ z ∈ P_ne,
            if seamUCoord p t₀ hp1 z.1 ≠ 0 ∧ seamUCoord p t₀ hp1 z.2 ≠ 0 then
              if 2 ^ e ≤ E_bad ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.1.1 ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.2.1 ∧
                  (2 ^ e * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs ∧
                  ¬ (2 ^ (e + 1) * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs then
                α z.1 * starRingEnd ℂ (α z.2) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e hp1 z.1 z.2
              else 0
            else 0 := by
        intro e _
        by_cases he : 2 ^ e ≤ E_bad
        · rw [if_pos he]
          calc (∑ z ∈ (S ×ˢ S).filter (fun z =>
                  z2Det z.1 z.2 ≠ 0 ∧ seamUCoord p t₀ hp1 z.1 ≠ 0 ∧ seamUCoord p t₀ hp1 z.2 ≠ 0 ∧
                  ((g * ℓ : ℕ) : ℤ) ∣ z.1.1 ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.2.1 ∧
                  (2 ^ e * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs ∧
                  ¬ (2 ^ (e + 1) * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs),
                α z.1 * starRingEnd ℂ (α z.2) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e hp1 z.1 z.2)
              = ∑ z ∈ P_ne,
                  if seamUCoord p t₀ hp1 z.1 ≠ 0 ∧ seamUCoord p t₀ hp1 z.2 ≠ 0 ∧
                    ((g * ℓ : ℕ) : ℤ) ∣ z.1.1 ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.2.1 ∧
                    (2 ^ e * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs ∧
                    ¬ (2 ^ (e + 1) * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs then
                    α z.1 * starRingEnd ℂ (α z.2) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e hp1 z.1 z.2
                  else 0 := by
                rw [← Finset.sum_filter]
                refine Finset.sum_congr ?_ (fun _ _ => rfl)
                ext z; simp only [P_ne, Finset.mem_filter]; tauto
            _ = _ := Finset.sum_congr rfl (fun z _ => by split_ifs <;> first | rfl | (exfalso; tauto))
        · rw [if_neg he]; symm
          exact Finset.sum_eq_zero (fun z _ => by split_ifs with h1 h2 <;> [exact absurd h2.1 he; rfl; rfl])
      rw [Finset.sum_congr rfl he_rew, Finset.sum_comm, Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun g hg => Finset.sum_congr rfl (fun ℓ hℓ => hstep1 g hg ℓ hℓ))]
    have h1 : ∀ g ∈ (Finset.Icc 1 G_bad).filter Odd,
        (∑ ℓ ∈ (Finset.Icc 1 G_bad).filter Odd, ∑ z ∈ P_ne,
          (ArithmeticFunction.moebius ℓ : ℂ) *
            ∑ e ∈ Finset.range (Nat.log 2 E_bad + 1),
              if seamUCoord p t₀ hp1 z.1 ≠ 0 ∧ seamUCoord p t₀ hp1 z.2 ≠ 0 then
                if 2 ^ e ≤ E_bad ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.1.1 ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.2.1 ∧
                    (2 ^ e * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs ∧
                    ¬ (2 ^ (e + 1) * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs then
                  α z.1 * starRingEnd ℂ (α z.2) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e hp1 z.1 z.2
                else 0
              else 0) =
        ∑ z ∈ P_ne, ∑ ℓ ∈ (Finset.Icc 1 G_bad).filter Odd,
          (ArithmeticFunction.moebius ℓ : ℂ) *
            ∑ e ∈ Finset.range (Nat.log 2 E_bad + 1),
              if seamUCoord p t₀ hp1 z.1 ≠ 0 ∧ seamUCoord p t₀ hp1 z.2 ≠ 0 then
                if 2 ^ e ≤ E_bad ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.1.1 ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.2.1 ∧
                    (2 ^ e * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs ∧
                    ¬ (2 ^ (e + 1) * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs then
                  α z.1 * starRingEnd ℂ (α z.2) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e hp1 z.1 z.2
                else 0
              else 0 := fun _ _ => Finset.sum_comm
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    dsimp only [Mterm]
    by_cases hu : seamUCoord p t₀ hp1 z.1 ≠ 0 ∧ seamUCoord p t₀ hp1 z.2 ≠ 0
    · rw [if_pos hu]; refine Finset.sum_congr rfl (fun g _ => Finset.sum_congr rfl (fun ℓ _ =>
        congr_arg _ (Finset.sum_congr rfl (fun e _ => by rw [if_pos hu]))))
    · rw [if_neg hu]; exact Finset.sum_eq_zero (fun g _ => Finset.sum_eq_zero (fun ℓ _ => by
        have h0 : (∑ e ∈ Finset.range (Nat.log 2 E_bad + 1),
            if seamUCoord p t₀ hp1 z.1 ≠ 0 ∧ seamUCoord p t₀ hp1 z.2 ≠ 0 then
              if 2 ^ e ≤ E_bad ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.1.1 ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.2.1 ∧
                  (2 ^ e * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs ∧
                  ¬ (2 ^ (e + 1) * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs then
                α z.1 * starRingEnd ℂ (α z.2) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e hp1 z.1 z.2
              else 0
            else 0) = 0 := Finset.sum_eq_zero (fun e _ => if_neg hu)
        rw [h0, mul_zero]))
  rw [hG_eq, hM_eq, ← Finset.sum_sub_distrib]
  -- Pointwise comparison on `z ∈ P_ne`
  have hpt : ∀ z ∈ P_ne,
      ‖Gterm z - Mterm z‖ ≤
        if ¬ IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2 ∨
            seamUCoord p t₀ hp1 z.1 = 0 ∨ seamUCoord p t₀ hp1 z.2 = 0 ∨
            B_u < Nat.gcd (seamUCoord p t₀ hp1 z.1).natAbs (seamUCoord p t₀ hp1 z.2).natAbs then
          ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) ^ 5
        else 0 := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hpr, hdet_ne⟩
    rcases Finset.mem_product.mp hpr with ⟨hz1S, hz2S⟩
    have hz1 := Finset.mem_filter.mp (hS hz1S)
    have hz2 := Finset.mem_filter.mp (hS hz2S)
    have h1B := (Finset.mem_filter.mp hz1.1).1
    have h2B := (Finset.mem_filter.mp hz2.1).1
    have hodd1 : Odd z.1.1.natAbs := (Finset.mem_filter.mp h1B).2.2
    have hodd2 : Odd z.2.1.natAbs := (Finset.mem_filter.mp h2B).2.2
    have hL1 : InCongLattice (p ^ 2) t₀ z.1 := hz1.2
    have hL2 : InCongLattice (p ^ 2) t₀ z.2 := hz2.2
    have hnd1 : ¬ (p : ℤ) ∣ z.1.1 := (Finset.mem_filter.mp hz1.1).2
    set Δ := (z2Det z.1 z.2).natAbs
    have hΔ_pos : 0 < Δ := Int.natAbs_pos.mpr hdet_ne
    have htau_ge1 : (1 : ℝ) ≤ (Δ.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hΔ_pos.ne'⟩
    have hp2_dvd_Δ : p ^ 2 ∣ Δ := by
      have hdvd : ((p ^ 2 : ℕ) : ℤ) ∣ z2Det z.1 z.2 := by
        have hid : z2Det z.1 z.2 = z.1.1 * (z.2.2 - (t₀ : ℤ) * z.2.1) - z.2.1 * (z.1.2 - (t₀ : ℤ) * z.1.1) := by
          unfold z2Det; ring
        rw [hid]; exact dvd_sub (dvd_mul_of_dvd_right hL2 _) (dvd_mul_of_dvd_right hL1 _)
      exact Int.natCast_dvd.mp hdvd
    have hα12 : ‖α z.1 * starRingEnd ℂ (α z.2)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_conj]
      have h1 := hα z.1; have h2 := hα z.2; nlinarith [norm_nonneg (α z.1), norm_nonneg (α z.2)]
    set g₀ := Nat.gcd z.1.1.natAbs z.2.1.natAbs
    have hg0_odd : Odd g₀ := by
      rcases Nat.gcd_dvd_left z.1.1.natAbs z.2.1.natAbs with ⟨k, hk⟩
      exact (Nat.odd_mul.mp (hk ▸ hodd1)).1
    have hg0_pos : 1 ≤ g₀ := by rcases hg0_odd with ⟨k, hk⟩; omega
    have hg0_dvd1 : (g₀ : ℤ) ∣ z.1.1 := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hg0_dvd2 : (g₀ : ℤ) ∣ z.2.1 := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    have hΔ'_eq : ∀ g : ℕ, (g : ℤ) ∣ z.1.1 → (g : ℤ) ∣ z.2.1 →
        g * (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs = Δ := by
      intro g hd1 hd2
      have hmul : (g : ℤ) * gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩ = z2Det z.1 z.2 := by
        unfold gImDet z2Det
        simp only [Zsqrtd.im_mul, Zsqrtd.star_mk]
        have h1 : (g : ℤ) * (z.1.1 / (g : ℤ)) = z.1.1 := Int.mul_ediv_cancel' hd1
        have h2 : (g : ℤ) * (z.2.1 / (g : ℤ)) = z.2.1 := Int.mul_ediv_cancel' hd2
        have h3 : (g : ℤ) * ((z.1.1 / (g : ℤ)) * z.2.2 + -z.1.2 * (z.2.1 / (g : ℤ))) =
            ((g : ℤ) * (z.1.1 / (g : ℤ))) * z.2.2 - z.1.2 * ((g : ℤ) * (z.2.1 / (g : ℤ))) := by ring
        rw [h3, h1, h2]
      have := congr_arg Int.natAbs hmul; simpa [Int.natAbs_mul] using this
    -- Universal bound `‖Mterm z‖ ≤ τ(Δ)^5` (actually on `Good` pairs `Mterm z` has ONLY 1 term so `≤ τ(Δ)^3`!)
    have hM_bound_5 : ‖Mterm z‖ ≤ (Δ.divisors.card : ℝ) ^ 5 := by
      dsimp only [Mterm]
      split_ifs with hu
      · refine (norm_sum_le _ _).trans ?_
        have hfg : (∑ g ∈ (Finset.Icc 1 G_bad).filter Odd,
              ‖∑ ℓ ∈ (Finset.Icc 1 G_bad).filter Odd, (ArithmeticFunction.moebius ℓ : ℂ) *
                ∑ e ∈ Finset.range (Nat.log 2 E_bad + 1),
                  if 2 ^ e ≤ E_bad ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.1.1 ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.2.1 ∧
                      (2 ^ e * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs ∧
                      ¬ (2 ^ (e + 1) * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs then
                    α z.1 * starRingEnd ℂ (α z.2) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e hp1 z.1 z.2
                  else 0‖) =
            ∑ g ∈ ((Finset.Icc 1 G_bad).filter Odd).filter (fun g => g ∣ g₀),
              ‖∑ ℓ ∈ (Finset.Icc 1 G_bad).filter Odd, (ArithmeticFunction.moebius ℓ : ℂ) *
                ∑ e ∈ Finset.range (Nat.log 2 E_bad + 1),
                  if 2 ^ e ≤ E_bad ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.1.1 ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.2.1 ∧
                      (2 ^ e * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs ∧
                      ¬ (2 ^ (e + 1) * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs then
                    α z.1 * starRingEnd ℂ (α z.2) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e hp1 z.1 z.2
                  else 0‖ := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) (fun g hg hnot => ?_)
          have hnd : ¬ g ∣ g₀ := fun hd => hnot (Finset.mem_filter.mpr ⟨hg, hd⟩)
          have h0 : (∑ ℓ ∈ (Finset.Icc 1 G_bad).filter Odd, (ArithmeticFunction.moebius ℓ : ℂ) *
              ∑ e ∈ Finset.range (Nat.log 2 E_bad + 1),
                if 2 ^ e ≤ E_bad ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.1.1 ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.2.1 ∧
                    (2 ^ e * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs ∧
                    ¬ (2 ^ (e + 1) * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs then
                  α z.1 * starRingEnd ℂ (α z.2) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e hp1 z.1 z.2
                else 0) = 0 := Finset.sum_eq_zero (fun ℓ _ => by
            have hi0 : (∑ e ∈ Finset.range (Nat.log 2 E_bad + 1),
                if 2 ^ e ≤ E_bad ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.1.1 ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.2.1 ∧
                    (2 ^ e * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs ∧
                    ¬ (2 ^ (e + 1) * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs then
                  α z.1 * starRingEnd ℂ (α z.2) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e hp1 z.1 z.2
                else 0) = 0 := Finset.sum_eq_zero (fun e _ => if_neg (fun hc => hnd (Nat.dvd_gcd
              ((dvd_mul_right g ℓ).trans (Int.natCast_dvd.mp hc.2.1))
              ((dvd_mul_right g ℓ).trans (Int.natCast_dvd.mp hc.2.2.1)))))
            rw [hi0, mul_zero])
          rw [h0, norm_zero]
        rw [hfg]
        have hper_g : ∀ g ∈ ((Finset.Icc 1 G_bad).filter Odd).filter (fun g => g ∣ g₀),
            ‖∑ ℓ ∈ (Finset.Icc 1 G_bad).filter Odd, (ArithmeticFunction.moebius ℓ : ℂ) *
              ∑ e ∈ Finset.range (Nat.log 2 E_bad + 1),
                if 2 ^ e ≤ E_bad ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.1.1 ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.2.1 ∧
                    (2 ^ e * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs ∧
                    ¬ (2 ^ (e + 1) * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs then
                  α z.1 * starRingEnd ℂ (α z.2) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e hp1 z.1 z.2
                else 0‖ ≤ (Δ.divisors.card : ℝ) ^ 4 := by
          intro g hg
          have hg1 : 1 ≤ g := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1).1
          have hgd : g ∣ g₀ := (Finset.mem_filter.mp hg).2
          have hgd1 : (g : ℤ) ∣ z.1.1 := Int.natCast_dvd.mpr (hgd.trans (Nat.gcd_dvd_left _ _))
          have hgd2 : (g : ℤ) ∣ z.2.1 := Int.natCast_dvd.mpr (hgd.trans (Nat.gcd_dvd_right _ _))
          refine (norm_sum_le _ _).trans ?_
          have hfl : (∑ ℓ ∈ (Finset.Icc 1 G_bad).filter Odd,
                ‖(ArithmeticFunction.moebius ℓ : ℂ) *
                  ∑ e ∈ Finset.range (Nat.log 2 E_bad + 1),
                    if 2 ^ e ≤ E_bad ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.1.1 ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.2.1 ∧
                        (2 ^ e * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs ∧
                        ¬ (2 ^ (e + 1) * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs then
                      α z.1 * starRingEnd ℂ (α z.2) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e hp1 z.1 z.2
                    else 0‖) =
              ∑ ℓ ∈ ((Finset.Icc 1 G_bad).filter Odd).filter (fun ℓ => ℓ ∣ g₀),
                ‖(ArithmeticFunction.moebius ℓ : ℂ) *
                  ∑ e ∈ Finset.range (Nat.log 2 E_bad + 1),
                    if 2 ^ e ≤ E_bad ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.1.1 ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.2.1 ∧
                        (2 ^ e * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs ∧
                        ¬ (2 ^ (e + 1) * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs then
                      α z.1 * starRingEnd ℂ (α z.2) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e hp1 z.1 z.2
                    else 0‖ := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) (fun ℓ hℓ hnot => ?_)
            have hnd : ¬ ℓ ∣ g₀ := fun hd => hnot (Finset.mem_filter.mpr ⟨hℓ, hd⟩)
            have hi0 : (∑ e ∈ Finset.range (Nat.log 2 E_bad + 1),
                if 2 ^ e ≤ E_bad ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.1.1 ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.2.1 ∧
                    (2 ^ e * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs ∧
                    ¬ (2 ^ (e + 1) * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs then
                  α z.1 * starRingEnd ℂ (α z.2) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e hp1 z.1 z.2
                else 0) = 0 := Finset.sum_eq_zero (fun e _ => if_neg (fun hc => hnd (Nat.dvd_gcd
              ((dvd_mul_left ℓ g).trans (Int.natCast_dvd.mp hc.2.1))
              ((dvd_mul_left ℓ g).trans (Int.natCast_dvd.mp hc.2.2.1)))))
            rw [hi0, mul_zero, norm_zero]
          rw [hfl]
          have hper_l : ∀ ℓ ∈ ((Finset.Icc 1 G_bad).filter Odd).filter (fun ℓ => ℓ ∣ g₀),
              ‖(ArithmeticFunction.moebius ℓ : ℂ) *
                ∑ e ∈ Finset.range (Nat.log 2 E_bad + 1),
                  if 2 ^ e ≤ E_bad ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.1.1 ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.2.1 ∧
                      (2 ^ e * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs ∧
                      ¬ (2 ^ (e + 1) * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs then
                    α z.1 * starRingEnd ℂ (α z.2) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e hp1 z.1 z.2
                  else 0‖ ≤ (Δ.divisors.card : ℝ) ^ 3 := by
            intro ℓ _
            rw [norm_mul, Complex.norm_intCast]
            have hmu : |(ArithmeticFunction.moebius ℓ : ℝ)| ≤ 1 := by
              by_cases hs : Squarefree ℓ
              · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]; push_cast; simp
              · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
            set Δ'g := (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs
            have hΔ'g_ne : Δ'g ≠ 0 := by
              have h1 := hΔ'_eq g hgd1 hgd2
              change g * Δ'g = Δ at h1
              intro h0; rw [h0, mul_zero] at h1; omega
            have he_uniq : ∀ e : ℕ, (2 ^ e * p ^ 2) ∣ Δ'g ∧ ¬ (2 ^ (e + 1) * p ^ 2) ∣ Δ'g →
                e = Δ'g.factorization 2 := by
              intro e ⟨hd1, hnd2⟩
              have hle : e ≤ Δ'g.factorization 2 :=
                (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hΔ'g_ne).mp ((dvd_mul_right _ _).trans hd1)
              have hlt : ¬ e + 1 ≤ Δ'g.factorization 2 := by
                intro hge
                have h2e1 : 2 ^ (e + 1) ∣ Δ'g :=
                  (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hΔ'g_ne).mpr hge
                exact hnd2 (((Nat.coprime_two_left.mpr hp_odd).pow (e + 1) 2).mul_dvd_of_dvd_of_dvd h2e1
                  ((dvd_mul_left _ _).trans hd1))
              omega
            set e_star := Δ'g.factorization 2
            have hsum_e : ‖∑ e ∈ Finset.range (Nat.log 2 E_bad + 1),
                  if 2 ^ e ≤ E_bad ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.1.1 ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.2.1 ∧
                      (2 ^ e * p ^ 2) ∣ Δ'g ∧ ¬ (2 ^ (e + 1) * p ^ 2) ∣ Δ'g then
                    α z.1 * starRingEnd ℂ (α z.2) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e hp1 z.1 z.2
                  else 0‖ ≤ (Δ.divisors.card : ℝ) ^ 3 := by
              by_cases hmem : e_star ∈ Finset.range (Nat.log 2 E_bad + 1)
              · rw [Finset.sum_eq_single e_star]
                · split_ifs with hc
                  · rw [norm_mul]
                    have hf : ‖seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e_star hp1 z.1 z.2‖ ≤
                        (Δ.divisors.card : ℝ) ^ 3 :=
                      seamFSwapGen_norm_le (D := D) (B_sq := B_sq) (T_bad := T_bad)
                        (R_small := R_small) (R_hi := R_hi)
                        (fun h m' k r => Nat.gcd (r / Nat.gcd r (g * (Nat.lcm (k ^ 2) h * m' ^ 2)))
                          (seamUCoord p t₀ hp1 z.1).natAbs ≤ B_u)
                        hg1 hp1 hdet_ne hgd1 hgd2 hc.2.2.2.1
                    have hα12 : ‖α z.1 * starRingEnd ℂ (α z.2)‖ ≤ 1 := by
                      rw [norm_mul, Complex.norm_conj]
                      exact (mul_le_mul (hα z.1) (hα z.2) (norm_nonneg _) zero_le_one).trans (by norm_num)
                    calc ‖α z.1 * starRingEnd ℂ (α z.2)‖ * ‖seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e_star hp1 z.1 z.2‖
                        ≤ 1 * (Δ.divisors.card : ℝ) ^ 3 := mul_le_mul hα12 hf (norm_nonneg _) zero_le_one
                      _ = (Δ.divisors.card : ℝ) ^ 3 := one_mul _
                  · rw [norm_zero]; exact pow_nonneg (Nat.cast_nonneg _) 3
                · intro e _ hne; exact if_neg (fun hc => hne (he_uniq e hc.2.2.2))
                · intro hnm; exact absurd hmem hnm
              · have h0 : (∑ e ∈ Finset.range (Nat.log 2 E_bad + 1),
                    if 2 ^ e ≤ E_bad ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.1.1 ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.2.1 ∧
                        (2 ^ e * p ^ 2) ∣ Δ'g ∧ ¬ (2 ^ (e + 1) * p ^ 2) ∣ Δ'g then
                      α z.1 * starRingEnd ℂ (α z.2) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e hp1 z.1 z.2
                    else 0) = 0 :=
                  Finset.sum_eq_zero (fun e he => if_neg (fun ⟨_, _, _, hd1, hnd2⟩ => hmem (he_uniq e ⟨hd1, hnd2⟩ ▸ he)))
                rw [h0, norm_zero]; exact pow_nonneg (Nat.cast_nonneg _) 3
            nlinarith [norm_nonneg (∑ e ∈ Finset.range (Nat.log 2 E_bad + 1),
                  if 2 ^ e ≤ E_bad ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.1.1 ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.2.1 ∧
                      (2 ^ e * p ^ 2) ∣ Δ'g ∧ ¬ (2 ^ (e + 1) * p ^ 2) ∣ Δ'g then
                    α z.1 * starRingEnd ℂ (α z.2) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e hp1 z.1 z.2
                  else 0), abs_nonneg (ArithmeticFunction.moebius ℓ : ℝ)]
          have hl_card : ((((Finset.Icc 1 G_bad).filter Odd).filter (fun ℓ => ℓ ∣ g₀)).card : ℝ) ≤ (Δ.divisors.card : ℝ) := by
            have hg0_dvd_Δ : g₀ ∣ Δ := ⟨_, (hΔ'_eq g₀ hg0_dvd1 hg0_dvd2).symm⟩
            exact_mod_cast Finset.card_le_card (fun ℓ hℓ =>
              Nat.mem_divisors.mpr ⟨Nat.dvd_trans (Finset.mem_filter.mp hℓ).2 hg0_dvd_Δ, hΔ_pos.ne'⟩)
          calc (∑ ℓ ∈ ((Finset.Icc 1 G_bad).filter Odd).filter (fun ℓ => ℓ ∣ g₀), _)
              ≤ ∑ _ℓ ∈ ((Finset.Icc 1 G_bad).filter Odd).filter (fun ℓ => ℓ ∣ g₀), (Δ.divisors.card : ℝ) ^ 3 :=
                Finset.sum_le_sum hper_l
            _ = ((((Finset.Icc 1 G_bad).filter Odd).filter (fun ℓ => ℓ ∣ g₀)).card : ℝ) * (Δ.divisors.card : ℝ) ^ 3 := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (Δ.divisors.card : ℝ) * (Δ.divisors.card : ℝ) ^ 3 :=
                mul_le_mul_of_nonneg_right hl_card (by positivity)
            _ = (Δ.divisors.card : ℝ) ^ 4 := by ring
        have hg_card : ((((Finset.Icc 1 G_bad).filter Odd).filter (fun g => g ∣ g₀)).card : ℝ) ≤ (Δ.divisors.card : ℝ) := by
          have hg0_dvd_Δ : g₀ ∣ Δ := ⟨_, (hΔ'_eq g₀ hg0_dvd1 hg0_dvd2).symm⟩
          exact_mod_cast Finset.card_le_card (fun g hg =>
            Nat.mem_divisors.mpr ⟨Nat.dvd_trans (Finset.mem_filter.mp hg).2 hg0_dvd_Δ, hΔ_pos.ne'⟩)
        calc (∑ g ∈ ((Finset.Icc 1 G_bad).filter Odd).filter (fun g => g ∣ g₀), _)
            ≤ ∑ _g ∈ ((Finset.Icc 1 G_bad).filter Odd).filter (fun g => g ∣ g₀), (Δ.divisors.card : ℝ) ^ 4 :=
              Finset.sum_le_sum hper_g
          _ = ((((Finset.Icc 1 G_bad).filter Odd).filter (fun g => g ∣ g₀)).card : ℝ) * (Δ.divisors.card : ℝ) ^ 4 := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Δ.divisors.card : ℝ) * (Δ.divisors.card : ℝ) ^ 4 :=
              mul_le_mul_of_nonneg_right hg_card (by positivity)
          _ = (Δ.divisors.card : ℝ) ^ 5 := by ring
      · rw [norm_zero]; positivity
    -- On any `IsGoodSeamPair`, `Mterm z` collapses to `α z.1 * conj(α z.2) * seamFSwapTrunc g₀ e₀` (if `u₁, u₂ ≠ 0`)!
    have hM_collapse_good : IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2 →
        seamUCoord p t₀ hp1 z.1 ≠ 0 ∧ seamUCoord p t₀ hp1 z.2 ≠ 0 →
        Mterm z =
          let e₀ := (gImDet ⟨z.1.1 / (g₀ : ℤ), z.1.2⟩ ⟨z.2.1 / (g₀ : ℤ), z.2.2⟩).natAbs.factorization 2
          α z.1 * starRingEnd ℂ (α z.2) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g₀ e₀ hp1 z.1 z.2 := by
      intro hgood hu
      dsimp only [Mterm]; rw [if_pos hu]
      rcases hgood with ⟨_, _, hg0_le, he0_le, _, _, _⟩
      have hper_g : ∀ g ∈ (Finset.Icc 1 G_bad).filter Odd,
          (∑ ℓ ∈ (Finset.Icc 1 G_bad).filter Odd, (ArithmeticFunction.moebius ℓ : ℂ) *
            ∑ e ∈ Finset.range (Nat.log 2 E_bad + 1),
              if 2 ^ e ≤ E_bad ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.1.1 ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.2.1 ∧
                  (2 ^ e * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs ∧
                  ¬ (2 ^ (e + 1) * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs then
                α z.1 * starRingEnd ℂ (α z.2) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e hp1 z.1 z.2
              else 0) =
          if g = g₀ then
            let e₀ := (gImDet ⟨z.1.1 / (g₀ : ℤ), z.1.2⟩ ⟨z.2.1 / (g₀ : ℤ), z.2.2⟩).natAbs.factorization 2
            α z.1 * starRingEnd ℂ (α z.2) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g₀ e₀ hp1 z.1 z.2
          else 0 := by
        intro g hg
        by_cases hgd : g ∣ g₀
        · have hg_pos : 0 < g := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1).1; omega
          have hgl_iff : ∀ ℓ : ℕ, (((g * ℓ : ℕ) : ℤ) ∣ z.1.1 ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.2.1) ↔ ℓ ∣ (g₀ / g) := by
            intro ℓ
            constructor
            · intro ⟨h1, h2⟩
              rcases Nat.dvd_gcd (Int.natCast_dvd.mp h1) (Int.natCast_dvd.mp h2) with ⟨m, hm⟩
              refine ⟨m, ?_⟩
              have := congr_arg (· / g) hm
              rw [mul_assoc, Nat.mul_div_cancel_left _ hg_pos] at this; exact this
            · rintro ⟨m, hm⟩
              have hgl : g * ℓ ∣ g₀ := ⟨m, by
                have h1 := Nat.mul_div_cancel' hgd
                calc g₀ = g * (g₀ / g) := h1.symm
                  _ = g * (ℓ * m) := by rw [hm]
                  _ = g * ℓ * m := by ring⟩
              exact ⟨Int.natCast_dvd.mpr (hgl.trans (Nat.gcd_dvd_left _ _)),
                Int.natCast_dvd.mpr (hgl.trans (Nat.gcd_dvd_right _ _))⟩
          set E_g : ℂ := ∑ e ∈ Finset.range (Nat.log 2 E_bad + 1),
            if 2 ^ e ≤ E_bad ∧
                (2 ^ e * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs ∧
                ¬ (2 ^ (e + 1) * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs then
              α z.1 * starRingEnd ℂ (α z.2) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e hp1 z.1 z.2
            else 0
          have hfac_l : (∑ ℓ ∈ (Finset.Icc 1 G_bad).filter Odd, (ArithmeticFunction.moebius ℓ : ℂ) *
              ∑ e ∈ Finset.range (Nat.log 2 E_bad + 1),
                if 2 ^ e ≤ E_bad ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.1.1 ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.2.1 ∧
                    (2 ^ e * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs ∧
                    ¬ (2 ^ (e + 1) * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs then
                  α z.1 * starRingEnd ℂ (α z.2) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e hp1 z.1 z.2
                else 0) =
              (∑ ℓ ∈ (g₀ / g).divisors, (ArithmeticFunction.moebius ℓ : ℂ)) * E_g := by
            rw [Finset.sum_mul]
            have hq_pos : 0 < g₀ / g := Nat.div_pos (Nat.le_of_dvd hg0_pos hgd) hg_pos
            have hdiv_sub : (g₀ / g).divisors ⊆ (Finset.Icc 1 G_bad).filter Odd := by
              intro ℓ hℓ
              rcases Nat.mem_divisors.mp hℓ with ⟨hd, _⟩
              have hℓ_odd : Odd ℓ := by
                rcases hd.trans (Nat.div_dvd_of_dvd hgd) with ⟨m, hm⟩
                exact (Nat.odd_mul.mp (hm ▸ hg0_odd)).1
              exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd hq_pos,
                (Nat.le_of_dvd hq_pos hd).trans ((Nat.div_le_self g₀ g).trans hg0_le)⟩, hℓ_odd⟩
            rw [← Finset.sum_subset hdiv_sub]
            · refine Finset.sum_congr rfl (fun ℓ hℓ => ?_)
              have hgl := (hgl_iff ℓ).mpr (Nat.mem_divisors.mp hℓ).1
              apply congrArg ((ArithmeticFunction.moebius ℓ : ℂ) * ·)
              refine Finset.sum_congr rfl (fun e _ => ?_)
              split_ifs <;> first | rfl | (exfalso; tauto)
            · intro ℓ _ hnot
              have hnd : ¬ ℓ ∣ (g₀ / g) := fun hd => hnot (Nat.mem_divisors.mpr ⟨hd, hq_pos.ne'⟩)
              have h0 : (∑ e ∈ Finset.range (Nat.log 2 E_bad + 1),
                  if 2 ^ e ≤ E_bad ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.1.1 ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.2.1 ∧
                      (2 ^ e * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs ∧
                      ¬ (2 ^ (e + 1) * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs then
                    α z.1 * starRingEnd ℂ (α z.2) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e hp1 z.1 z.2
                  else 0) = 0 := Finset.sum_eq_zero (fun e _ => if_neg (fun hc => hnd ((hgl_iff ℓ).mp ⟨hc.2.1, hc.2.2.1⟩)))
              rw [h0, mul_zero]
          rw [hfac_l]
          have hmoeb : (∑ ℓ ∈ (g₀ / g).divisors, (ArithmeticFunction.moebius ℓ : ℂ)) =
              if g = g₀ then 1 else 0 := by
            have hq_pos : 0 < g₀ / g := Nat.div_pos (Nat.le_of_dvd hg0_pos hgd) hg_pos
            have h1 : (∑ ℓ ∈ (g₀ / g).divisors, (ArithmeticFunction.moebius ℓ : ℤ)) =
                if g₀ / g = 1 then 1 else 0 := by
              have hfz : ((ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) (g₀ / g)) =
                  (1 : ArithmeticFunction ℤ) (g₀ / g) :=
                congr_arg (fun f : ArithmeticFunction ℤ => f (g₀ / g)) ArithmeticFunction.moebius_mul_coe_zeta
              rw [ArithmeticFunction.mul_apply,
                Nat.sum_divisorsAntidiagonal (fun x y => ArithmeticFunction.moebius x * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) y),
                ArithmeticFunction.one_apply] at hfz
              have hsum_eq : (∑ d ∈ (g₀ / g).divisors, ArithmeticFunction.moebius d *
                    (ArithmeticFunction.zeta : ArithmeticFunction ℤ) ((g₀ / g) / d)) =
                  ∑ d ∈ (g₀ / g).divisors, ArithmeticFunction.moebius d :=
                Finset.sum_congr rfl (fun d hd => by
                  have hd_pos : 0 < (g₀ / g) / d :=
                    Nat.div_pos (Nat.le_of_dvd hq_pos (Nat.mem_divisors.mp hd).1)
                      (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hq_pos)
                  simp [ArithmeticFunction.zeta_apply, hd_pos.ne'])
              rw [hsum_eq] at hfz; exact hfz
            have heq_iff : g₀ / g = 1 ↔ g = g₀ :=
              ⟨fun hq1 => by have h2 := Nat.mul_div_cancel' hgd; rw [hq1, mul_one] at h2; exact h2,
               fun h => by subst h; exact Nat.div_self hg0_pos⟩
            have h1' : (∑ ℓ ∈ (g₀ / g).divisors, (ArithmeticFunction.moebius ℓ : ℤ)) =
                if g = g₀ then 1 else 0 := by
              rw [h1]
              by_cases h : g = g₀
              · rw [if_pos h, if_pos (heq_iff.mpr h)]
              · rw [if_neg h, if_neg (mt heq_iff.mp h)]
            have h1C : ((∑ ℓ ∈ (g₀ / g).divisors, (ArithmeticFunction.moebius ℓ : ℤ) : ℤ) : ℂ) =
                ((if g = g₀ then (1 : ℤ) else 0 : ℤ) : ℂ) := congr_arg Int.cast h1'
            simpa [Int.cast_sum] using h1C
          rw [hmoeb]
          by_cases hgg : g = g₀
          · subst hgg; rw [if_pos rfl, if_pos rfl, one_mul]
            set Δ'₀ := (gImDet ⟨z.1.1 / (g₀ : ℤ), z.1.2⟩ ⟨z.2.1 / (g₀ : ℤ), z.2.2⟩).natAbs
            set e₀ := Δ'₀.factorization 2
            have hΔ'₀_eq : Δ'₀ = Δ / g₀ := by
              rw [← hΔ'_eq g₀ hg0_dvd1 hg0_dvd2, Nat.mul_div_cancel_left _ hg0_pos]
            have hΔ'₀_ne : Δ'₀ ≠ 0 := by
              have h1 := hΔ'_eq g₀ hg0_dvd1 hg0_dvd2
              change g₀ * Δ'₀ = Δ at h1
              intro h0; rw [h0, mul_zero] at h1; omega
            have he0_le' : 2 ^ e₀ ≤ E_bad := by simpa [e₀, hΔ'₀_eq] using he0_le
            have he0_mem : e₀ ∈ Finset.range (Nat.log 2 E_bad + 1) := by
              rw [Finset.mem_range]
              have hlog : e₀ ≤ Nat.log 2 E_bad := by
                have h1 := Nat.log_mono_right (b := 2) he0_le'
                rw [Nat.log_pow (by norm_num : 1 < 2)] at h1; exact h1
              omega
            have hp2_dvd_Δ'₀ : p ^ 2 ∣ Δ'₀ := by
              have hcop : Nat.Coprime (p ^ 2) g₀ :=
                (hp.coprime_iff_not_dvd.mpr (fun hpd => hnd1 (Int.natCast_dvd.mpr (hpd.trans (Nat.gcd_dvd_left _ _))))).pow_left 2
              exact hcop.dvd_of_dvd_mul_left ((hΔ'_eq g₀ hg0_dvd1 hg0_dvd2).symm ▸ hp2_dvd_Δ)
            have he0_dvd : (2 ^ e₀ * p ^ 2) ∣ Δ'₀ :=
              ((Nat.coprime_two_left.mpr hp_odd).pow e₀ 2).mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd _ 2) hp2_dvd_Δ'₀
            have he0_ndvd : ¬ (2 ^ (e₀ + 1) * p ^ 2) ∣ Δ'₀ := by
              intro hd
              have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hΔ'₀_ne).mp ((dvd_mul_right _ _).trans hd)
              omega
            dsimp only [E_g]
            rw [Finset.sum_eq_single e₀]
            · exact if_pos ⟨he0_le', he0_dvd, he0_ndvd⟩
            · intro e _ hne
              refine if_neg (fun ⟨_, hd1, hnd2⟩ => hne ?_)
              have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hΔ'₀_ne).mp ((dvd_mul_right _ _).trans hd1)
              have hlt : ¬ e + 1 ≤ e₀ := by
                intro hge
                have h2e1 : 2 ^ (e + 1) ∣ Δ'₀ :=
                  (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hΔ'₀_ne).mpr hge
                exact hnd2 (((Nat.coprime_two_left.mpr hp_odd).pow (e + 1) 2).mul_dvd_of_dvd_of_dvd h2e1 hp2_dvd_Δ'₀)
              omega
            · intro hnm; exact absurd he0_mem hnm
          · rw [if_neg hgg, if_neg hgg, zero_mul]
        · rw [if_neg (fun heq : g = g₀ => hgd (heq ▸ dvd_refl _))]
          refine Finset.sum_eq_zero (fun ℓ _ => ?_)
          have h0 : (∑ e ∈ Finset.range (Nat.log 2 E_bad + 1),
              if 2 ^ e ≤ E_bad ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.1.1 ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.2.1 ∧
                  (2 ^ e * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs ∧
                  ¬ (2 ^ (e + 1) * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs then
                α z.1 * starRingEnd ℂ (α z.2) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e hp1 z.1 z.2
              else 0) = 0 := Finset.sum_eq_zero (fun e _ => if_neg (fun hc => hgd (Nat.dvd_gcd
            ((dvd_mul_right g ℓ).trans (Int.natCast_dvd.mp hc.2.1))
            ((dvd_mul_right g ℓ).trans (Int.natCast_dvd.mp hc.2.2.1)))))
          rw [h0, mul_zero]
      rw [Finset.sum_congr rfl hper_g]
      have hg0_mem : g₀ ∈ (Finset.Icc 1 G_bad).filter Odd :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hg0_pos, hg0_le⟩, hg0_odd⟩
      rw [Finset.sum_eq_single g₀]
      · exact if_pos rfl
      · intro g _ hne; exact if_neg hne
      · intro hnm; exact absurd hg0_mem hnm
    by_cases hbad : ¬ IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2 ∨
        seamUCoord p t₀ hp1 z.1 = 0 ∨ seamUCoord p t₀ hp1 z.2 = 0 ∨
        B_u < Nat.gcd (seamUCoord p t₀ hp1 z.1).natAbs (seamUCoord p t₀ hp1 z.2).natAbs
    · rw [if_pos hbad]
      by_cases hgood : IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2
      · -- `hgood` holds! Both `Gterm z` and `Mterm z` have norm `≤ τ(Δ)^3`, and `‖Gterm - Mterm‖ ≤ 2 τ(Δ)^3 ≤ τ(Δ)^5` (since `Δ ≥ 2` as `p^2 ∣ Δ` ⇒ `τ(Δ) ≥ 3`!)
        set e₀ := (gImDet ⟨z.1.1 / (g₀ : ℤ), z.1.2⟩ ⟨z.2.1 / (g₀ : ℤ), z.2.2⟩).natAbs.factorization 2
        have hp2_dvd_Δ' : p ^ 2 ∣ (gImDet ⟨z.1.1 / (g₀ : ℤ), z.1.2⟩ ⟨z.2.1 / (g₀ : ℤ), z.2.2⟩).natAbs := by
          have hcop : Nat.Coprime (p ^ 2) g₀ :=
            (hp.coprime_iff_not_dvd.mpr (fun hpd => hnd1 (Int.natCast_dvd.mpr (hpd.trans (Nat.gcd_dvd_left _ _))))).pow_left 2
          exact hcop.dvd_of_dvd_mul_left ((hΔ'_eq g₀ hg0_dvd1 hg0_dvd2).symm ▸ hp2_dvd_Δ)
        have he_dvd : (2 ^ e₀ * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g₀ : ℤ), z.1.2⟩ ⟨z.2.1 / (g₀ : ℤ), z.2.2⟩).natAbs :=
          ((Nat.coprime_two_left.mpr hp_odd).pow e₀ 2).mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd _ 2) hp2_dvd_Δ'
        have hα12 : ‖α z.1 * starRingEnd ℂ (α z.2)‖ ≤ 1 := by
          rw [norm_mul, Complex.norm_conj]
          exact (mul_le_mul (hα z.1) (hα z.2) (norm_nonneg _) zero_le_one).trans (by norm_num)
        have hG_le3 : ‖Gterm z‖ ≤ (Δ.divisors.card : ℝ) ^ 3 := by
          dsimp only [Gterm]; rw [if_pos hgood, norm_mul]
          have hf : ‖seamFSwap D p B_sq T_bad R_small R_hi g₀ e₀ z.1 z.2‖ ≤ (Δ.divisors.card : ℝ) ^ 3 :=
            seamFSwapGen_norm_le (D := D) (B_sq := B_sq) (T_bad := T_bad)
              (R_small := R_small) (R_hi := R_hi) (fun _ _ _ _ => True) hg0_pos hp1 hdet_ne hg0_dvd1 hg0_dvd2 he_dvd
          calc ‖α z.1 * starRingEnd ℂ (α z.2)‖ * ‖seamFSwap D p B_sq T_bad R_small R_hi g₀ e₀ z.1 z.2‖
              ≤ 1 * (Δ.divisors.card : ℝ) ^ 3 := mul_le_mul hα12 hf (norm_nonneg _) zero_le_one
            _ = (Δ.divisors.card : ℝ) ^ 3 := one_mul _
        have hM_le3 : ‖Mterm z‖ ≤ (Δ.divisors.card : ℝ) ^ 3 := by
          by_cases hu : seamUCoord p t₀ hp1 z.1 ≠ 0 ∧ seamUCoord p t₀ hp1 z.2 ≠ 0
          · rw [hM_collapse_good hgood hu, norm_mul]
            have hf : ‖seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g₀ e₀ hp1 z.1 z.2‖ ≤
                (Δ.divisors.card : ℝ) ^ 3 :=
              seamFSwapGen_norm_le (D := D) (B_sq := B_sq) (T_bad := T_bad)
                (R_small := R_small) (R_hi := R_hi)
                (fun h m' k r => Nat.gcd (r / Nat.gcd r (g₀ * (Nat.lcm (k ^ 2) h * m' ^ 2)))
                  (seamUCoord p t₀ hp1 z.1).natAbs ≤ B_u)
                hg0_pos hp1 hdet_ne hg0_dvd1 hg0_dvd2 he_dvd
            calc ‖α z.1 * starRingEnd ℂ (α z.2)‖ * ‖seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g₀ e₀ hp1 z.1 z.2‖
                ≤ 1 * (Δ.divisors.card : ℝ) ^ 3 := mul_le_mul hα12 hf (norm_nonneg _) zero_le_one
              _ = (Δ.divisors.card : ℝ) ^ 3 := one_mul _
          · have : Mterm z = 0 := if_neg hu
            rw [this, norm_zero]; exact pow_nonneg (Nat.cast_nonneg _) 3
        have htau_ge2 : (2 : ℝ) ≤ (Δ.divisors.card : ℝ) := by
          have hsub : ({1, p} : Finset ℕ) ⊆ Δ.divisors := by
            intro d hd
            simp only [Finset.mem_insert, Finset.mem_singleton] at hd
            rcases hd with hd1 | hdp
            · rw [hd1]; exact Nat.one_mem_divisors.mpr hΔ_pos.ne'
            · rw [hdp]; exact Nat.mem_divisors.mpr ⟨(dvd_pow_self p (by norm_num : 2 ≠ 0)).trans hp2_dvd_Δ, hΔ_pos.ne'⟩
          have hc : 2 ≤ Δ.divisors.card := by
            have hne : (1 : ℕ) ≠ p := hp.ne_one.symm
            have : ({1, p} : Finset ℕ).card = 2 := Finset.card_pair hne
            exact this ▸ Finset.card_le_card hsub
          exact_mod_cast hc
        calc ‖Gterm z - Mterm z‖ ≤ ‖Gterm z‖ + ‖Mterm z‖ := norm_sub_le _ _
          _ ≤ (Δ.divisors.card : ℝ) ^ 3 + (Δ.divisors.card : ℝ) ^ 3 := add_le_add hG_le3 hM_le3
          _ = 2 * (Δ.divisors.card : ℝ) ^ 3 := by ring
          _ ≤ (Δ.divisors.card : ℝ) ^ 2 * (Δ.divisors.card : ℝ) ^ 3 := by
              have hnn : (0 : ℝ) ≤ (Δ.divisors.card : ℝ) := Nat.cast_nonneg _
              exact mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg hnn 3)
          _ = (Δ.divisors.card : ℝ) ^ 5 := by ring
      · have hG0 : Gterm z = 0 := if_neg hgood
        rw [hG0, zero_sub, norm_neg]; exact hM_bound_5
    · -- Good pair AND good `u`: `Gterm z = Mterm z` IDENTICALLY!
      rw [if_neg hbad]
      have hgood : IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2 := by
        by_contra hng; exact hbad (Or.inl hng)
      have hu1_ne : seamUCoord p t₀ hp1 z.1 ≠ 0 := fun h => hbad (Or.inr (Or.inl h))
      have hu2_ne : seamUCoord p t₀ hp1 z.2 ≠ 0 := fun h => hbad (Or.inr (Or.inr (Or.inl h)))
      have hBu_le : Nat.gcd (seamUCoord p t₀ hp1 z.1).natAbs (seamUCoord p t₀ hp1 z.2).natAbs ≤ B_u := by
        by_contra hgt; exact hbad (Or.inr (Or.inr (Or.inr (not_le.mp hgt))))
      rw [hM_collapse_good hgood ⟨hu1_ne, hu2_ne⟩]
      dsimp only [Gterm]; rw [if_pos hgood]
      -- Show `seamFSwapTrunc = seamFSwap` at `(g₀, e₀)` because `r₃ ∣ gcd(|u₁|, |u₂|) ≤ B_u`!
      set e₀ := (gImDet ⟨z.1.1 / (g₀ : ℤ), z.1.2⟩ ⟨z.2.1 / (g₀ : ℤ), z.2.2⟩).natAbs.factorization 2
      have htrunc_eq : seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g₀ e₀ hp1 z.1 z.2 =
          seamFSwap D p B_sq T_bad R_small R_hi g₀ e₀ z.1 z.2 := by
        unfold seamFSwapTrunc seamFSwap seamFSwapGen; dsimp only
        apply congrArg (fun x => (seamSpinFac g₀ e₀ z.1 z.2 : ℂ) * x)
        refine Finset.sum_congr rfl (fun h _ => congr_arg _ (Finset.sum_congr rfl (fun m' _ =>
          Finset.sum_congr rfl (fun k _ => congr_arg _ ?_))))
        have hc1 := seamCoord_spec hp1 hL1
        have hc2 := seamCoord_spec hp1 hL2
        have hprim1 := seamCoord_prim hp1 hL1 (Finset.mem_filter.mp h1B).2.1
        have hprim2 := seamCoord_prim hp1 hL2 (Finset.mem_filter.mp h2B).2.1
        have hdet_uv : z2Det z.1 z.2 = ((p ^ 2 : ℕ) : ℤ) *
            z2Det (seamUCoord p t₀ hp1 z.1, seamVCoord p t₀ hp1 z.1)
              (seamUCoord p t₀ hp1 z.2, seamVCoord p t₀ hp1 z.2) := by
          conv_lhs => rw [hc1.1, hc2.1]
          rw [z2Det_basis_mul, (seamBasis_spec p t₀ hp1).2.2.1]; unfold z2Det; ring
        have hΔ'_dvd_uv : (gImDet ⟨z.1.1 / (g₀ : ℤ), z.1.2⟩ ⟨z.2.1 / (g₀ : ℤ), z.2.2⟩).natAbs / (2 ^ e₀ * p ^ 2) ∣
            (z2Det (seamUCoord p t₀ hp1 z.1, seamVCoord p t₀ hp1 z.1)
              (seamUCoord p t₀ hp1 z.2, seamVCoord p t₀ hp1 z.2)).natAbs := by
          have h1 : g₀ * (gImDet ⟨z.1.1 / (g₀ : ℤ), z.1.2⟩ ⟨z.2.1 / (g₀ : ℤ), z.2.2⟩).natAbs =
              p ^ 2 * (z2Det (seamUCoord p t₀ hp1 z.1, seamVCoord p t₀ hp1 z.1)
                (seamUCoord p t₀ hp1 z.2, seamVCoord p t₀ hp1 z.2)).natAbs := by
            rw [hΔ'_eq g₀ hg0_dvd1 hg0_dvd2]
            have := congr_arg Int.natAbs hdet_uv; simpa [Int.natAbs_mul] using this
          have hcop : Nat.Coprime (p ^ 2) g₀ :=
            (hp.coprime_iff_not_dvd.mpr (fun hpd => hnd1 (Int.natCast_dvd.mpr (hpd.trans (Nat.gcd_dvd_left _ _))))).pow_left 2
          have hp2_d : p ^ 2 ∣ (gImDet ⟨z.1.1 / (g₀ : ℤ), z.1.2⟩ ⟨z.2.1 / (g₀ : ℤ), z.2.2⟩).natAbs :=
            hcop.dvd_of_dvd_mul_left ⟨_, h1⟩
          have hq_d : (gImDet ⟨z.1.1 / (g₀ : ℤ), z.1.2⟩ ⟨z.2.1 / (g₀ : ℤ), z.2.2⟩).natAbs / (2 ^ e₀ * p ^ 2) ∣
              (gImDet ⟨z.1.1 / (g₀ : ℤ), z.1.2⟩ ⟨z.2.1 / (g₀ : ℤ), z.2.2⟩).natAbs / p ^ 2 := by
            rw [mul_comm (2 ^ e₀) (p ^ 2), ← Nat.div_div_eq_div_mul]
            have h2e : 2 ^ e₀ ∣ (gImDet ⟨z.1.1 / (g₀ : ℤ), z.1.2⟩ ⟨z.2.1 / (g₀ : ℤ), z.2.2⟩).natAbs / p ^ 2 := by
              have hcop2 : Nat.Coprime (2 ^ e₀) (p ^ 2) := (Nat.coprime_two_left.mpr hp_odd).pow e₀ 2
              have hmul := hcop2.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd _ 2) hp2_d
              rcases hmul with ⟨t, ht⟩
              refine ⟨t, ?_⟩
              have := congr_arg (· / p ^ 2) ht
              rw [mul_comm (2 ^ e₀) (p ^ 2), mul_assoc, Nat.mul_div_cancel_left _ (by positivity : 0 < p ^ 2)] at this
              exact this
            exact Nat.div_dvd_of_dvd h2e
          have hdiv_p2 : g₀ * ((gImDet ⟨z.1.1 / (g₀ : ℤ), z.1.2⟩ ⟨z.2.1 / (g₀ : ℤ), z.2.2⟩).natAbs / p ^ 2) =
              (z2Det (seamUCoord p t₀ hp1 z.1, seamVCoord p t₀ hp1 z.1)
                (seamUCoord p t₀ hp1 z.2, seamVCoord p t₀ hp1 z.2)).natAbs := by
            have := congr_arg (· / p ^ 2) h1
            rw [Nat.mul_div_assoc _ hp2_d, Nat.mul_div_cancel_left _ (by positivity : 0 < p ^ 2)] at this
            exact this
          exact hq_d.trans ⟨g₀, by rw [mul_comm, hdiv_p2]⟩
        -- Both sides sum over `r_sf` dividing `q_odd`, where `r₃ ≤ B_u` holds automatically!
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun r_sf hr_sf => ?_)
        by_cases hdv : (Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf) ∣
            ((gImDet ⟨z.1.1 / (g₀ : ℤ), z.1.2⟩ ⟨z.2.1 / (g₀ : ℤ), z.2.2⟩).natAbs / (2 ^ e₀ * p ^ 2))
        · have hsq_r : Squarefree r_sf := by simp only [oddSqf, Finset.mem_filter] at hr_sf; exact hr_sf.2.2
          set r_rest := r_sf / Nat.gcd r_sf (g₀ * (Nat.lcm (k ^ 2) h * m' ^ 2))
          have hrest_dvd : r_rest ∣ r_sf := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
          have hsq_rest : Squarefree r_rest := hsq_r.squarefree_of_dvd hrest_dvd
          have hrest_det : (r_rest : ℤ) ∣ z2Det (seamUCoord p t₀ hp1 z.1, seamVCoord p t₀ hp1 z.1)
              (seamUCoord p t₀ hp1 z.2, seamVCoord p t₀ hp1 z.2) :=
            Int.natCast_dvd.mpr (hrest_dvd.trans (((dvd_mul_left r_sf _).trans hdv).trans hΔ'_dvd_uv))
          have heq_u2 := seam_sqf_gcd_u_eq hsq_rest hprim1 hprim2 hrest_det
          have hr3_le : Nat.gcd r_rest (seamUCoord p t₀ hp1 z.1).natAbs ≤ B_u := by
            have h1 : Nat.gcd r_rest (seamUCoord p t₀ hp1 z.1).natAbs ∣
                Nat.gcd (seamUCoord p t₀ hp1 z.1).natAbs (seamUCoord p t₀ hp1 z.2).natAbs :=
              Nat.dvd_gcd (Nat.gcd_dvd_right _ _) (heq_u2.symm ▸ Nat.gcd_dvd_right _ _)
            exact (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hu1_ne)) h1).trans hBu_le
          by_cases hbase : R_small ≤ m' ^ 2 * r_sf ∧ m' ^ 2 * r_sf ≤ R_hi ∧ r_sf.divisors.card ≤ T_bad
          · rw [if_pos ⟨hbase.1, hbase.2.1, hbase.2.2, hr3_le⟩, if_pos hdv,
              if_pos ⟨hbase.1, hbase.2.1, hbase.2.2, trivial⟩]
          · rw [if_neg (fun h => hbase ⟨h.1, h.2.1, h.2.2.1⟩), if_neg (fun h => hbase ⟨h.1, h.2.1, h.2.2.1⟩)]
        · split_ifs <;> simp [hdv]
      rw [htrunc_eq, sub_self, norm_zero]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hpt).trans ?_)
  rw [← Finset.sum_filter]
  refine le_of_eq (Finset.sum_congr ?_ (fun _ _ => rfl))
  ext z; simp only [P_ne, Finset.mem_filter]; tauto


end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
