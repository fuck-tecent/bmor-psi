import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionBootstrap

/-!
# Four-Variable Exponential Sum Major-Arc Extraction
-/

namespace MrtTt2018

open Finset

noncomputable section
/-! ## Four-Variable Exponential Sum Major-Arc Theorem -/

private lemma four_var_markov_triples {α₁ α₂ : Type*} [DecidableEq α₁] [DecidableEq α₂]
    (I₁ : Finset α₁) (I₂ : Finset α₂)
    {δ : ℝ} (hδ : 0 < δ) (g : α₁ → α₂ → ℝ) (hg_le : ∀ x ∈ I₁, ∀ y ∈ I₂, g x y ≤ 1)
    (hsum : δ * (I₁.card : ℝ) * (I₂.card : ℝ) ≤ ∑ x ∈ I₁, ∑ y ∈ I₂, g x y) :
    (δ / 2) * (I₁.card : ℝ) * (I₂.card : ℝ) ≤
      (((I₁ ×ˢ I₂).filter (fun p => δ / 2 ≤ g p.1 p.2)).card : ℝ) := by
  set P := I₁ ×ˢ I₂
  set G := P.filter (fun p => δ / 2 ≤ g p.1 p.2)
  have hPcard : (P.card : ℝ) = (I₁.card : ℝ) * (I₂.card : ℝ) := by simp [P]
  have hbad : ∑ p ∈ P.filter (fun p => ¬ δ / 2 ≤ g p.1 p.2), g p.1 p.2 ≤
      (δ / 2) * (I₁.card : ℝ) * (I₂.card : ℝ) := by
    calc _ ≤ ∑ _p ∈ P.filter (fun p => ¬ δ / 2 ≤ g p.1 p.2), (δ / 2) :=
          Finset.sum_le_sum fun p hp => (not_le.mp (Finset.mem_filter.mp hp).2).le
      _ = ((P.filter (fun p => ¬ δ / 2 ≤ g p.1 p.2)).card : ℝ) * (δ / 2) := by simp
      _ ≤ (P.card : ℝ) * (δ / 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le P _) (by positivity)
      _ = (δ / 2) * (I₁.card : ℝ) * (I₂.card : ℝ) := by rw [hPcard]; ring
  have hgood : ∑ p ∈ G, g p.1 p.2 ≤ (G.card : ℝ) := by
    calc _ ≤ ∑ _p ∈ G, (1 : ℝ) := Finset.sum_le_sum fun p hp =>
          hg_le p.1 (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
            p.2 (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
      _ = (G.card : ℝ) := by simp
  have hsp : ∑ x ∈ I₁, ∑ y ∈ I₂, g x y = (∑ p ∈ G, g p.1 p.2) +
      ∑ p ∈ P.filter (fun p => ¬ δ / 2 ≤ g p.1 p.2), g p.1 p.2 := by
    rw [← Finset.sum_product', Finset.sum_filter_add_sum_filter_not]
  linarith

private lemma pair_pigeonhole_dense {α₁ α₂ : Type*} [DecidableEq α₁] [DecidableEq α₂]
    (A : Finset α₁) (B : Finset α₂) (hA : A.Nonempty) (G : Finset (α₁ × α₂)) (hG : G ⊆ A ×ˢ B)
    {η : ℝ} (hη : 0 < η) (hGcard : η * (A.card : ℝ) * (B.card : ℝ) ≤ (G.card : ℝ)) :
    (η / 2) * (B.card : ℝ) ≤
      ((B.filter (fun b => (η / 2) * (A.card : ℝ) ≤ ((A.filter (fun a => (a, b) ∈ G)).card : ℝ))).card : ℝ) := by
  have hfiber : (G.card : ℝ) = ∑ b ∈ B, ((A.filter (fun a => (a, b) ∈ G)).card : ℝ) := by
    have h1 : G.card = ∑ b ∈ B, (A.filter (fun a => (a, b) ∈ G)).card := by
      have h2 : G = (A ×ˢ B).filter (fun p => p ∈ G) := by
        ext p; simp only [Finset.mem_filter]; exact ⟨fun hp => ⟨hG hp, hp⟩, fun h => h.2⟩
      conv_lhs => rw [h2]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
    exact_mod_cast h1
  set B_good := B.filter (fun b => (η / 2) * (A.card : ℝ) ≤ ((A.filter (fun a => (a, b) ∈ G)).card : ℝ))
  have hbad : ∑ b ∈ B.filter (fun b => ¬ (η / 2) * (A.card : ℝ) ≤ ((A.filter (fun a => (a, b) ∈ G)).card : ℝ)),
      ((A.filter (fun a => (a, b) ∈ G)).card : ℝ) ≤ (η / 2) * (A.card : ℝ) * (B.card : ℝ) := by
    calc _ ≤ ∑ _b ∈ B.filter (fun b => ¬ (η / 2) * (A.card : ℝ) ≤ ((A.filter (fun a => (a, b) ∈ G)).card : ℝ)),
            ((η / 2) * (A.card : ℝ)) :=
          Finset.sum_le_sum fun b hb => (not_le.mp (Finset.mem_filter.mp hb).2).le
      _ ≤ (B.card : ℝ) * ((η / 2) * (A.card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le B _) (by positivity)
      _ = (η / 2) * (A.card : ℝ) * (B.card : ℝ) := by ring
  have hgood : ∑ b ∈ B_good, ((A.filter (fun a => (a, b) ∈ G)).card : ℝ) ≤ (B_good.card : ℝ) * (A.card : ℝ) := by
    calc _ ≤ ∑ _b ∈ B_good, (A.card : ℝ) :=
          Finset.sum_le_sum fun b _ => by exact_mod_cast Finset.card_filter_le A _
      _ = (B_good.card : ℝ) * (A.card : ℝ) := by simp
  have hsp := (Finset.sum_filter_add_sum_filter_not B
    (fun b => (η / 2) * (A.card : ℝ) ≤ ((A.filter (fun a => (a, b) ∈ G)).card : ℝ))
    (fun b => ((A.filter (fun a => (a, b) ∈ G)).card : ℝ))).symm
  rw [← hfiber] at hsp
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hfin : (η / 2) * (A.card : ℝ) * (B.card : ℝ) ≤ (B_good.card : ℝ) * (A.card : ℝ) := by linarith
  nlinarith

set_option maxHeartbeats 800000 in
/-- Four-variable exponential sum major-arc extraction via three applications of
`linear_torusDist_bootstrap`. From `‖∑ eR(θ u₁ u₂ v₁ v₂ + bilinear + linear)‖ ≥ δ U² V²`
on four `ℤ`-intervals of lengths `U, U, V, V` (with `U, V ≥ C_UV / δ^12`), produces
`1 ≤ q ≤ 10^8 / δ^7` with `torusDist (q * θ) ≤ 10^25 / (δ^22 * U^2 * V^2)`. -/
theorem four_var_exp_sum_major_arc {a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℤ}
    (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) (h3 : c₁ ≤ d₁) (h4 : c₂ ≤ d₂)
    {U V : ℕ} (hU1 : (Icc a₁ b₁).card = U) (hU2 : (Icc a₂ b₂).card = U)
    (hV1 : (Icc c₁ d₁).card = V) (hV2 : (Icc c₂ d₂).card = V)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hU_big : (10 : ℝ) ^ 16 / δ ^ 12 ≤ (U : ℝ))
    (hV_big : (10 : ℝ) ^ 16 / δ ^ 12 ≤ (V : ℝ))
    (θ c₁₁ c₁₂ c₂₁ c₂₂ d₁_c d₂_c e₁ e₂ : ℝ)
    (hsum : δ * (U : ℝ) ^ 2 * (V : ℝ) ^ 2 ≤
      ‖∑ u₁ ∈ Icc a₁ b₁, ∑ u₂ ∈ Icc a₂ b₂, ∑ v₁ ∈ Icc c₁ d₁, ∑ v₂ ∈ Icc c₂ d₂,
        eR (θ * (u₁ : ℝ) * (u₂ : ℝ) * (v₁ : ℝ) * (v₂ : ℝ) +
          c₁₁ * (u₁ : ℝ) * (v₁ : ℝ) + c₁₂ * (u₁ : ℝ) * (v₂ : ℝ) +
          c₂₁ * (u₂ : ℝ) * (v₁ : ℝ) + c₂₂ * (u₂ : ℝ) * (v₂ : ℝ) +
          d₁_c * (u₁ : ℝ) + d₂_c * (u₂ : ℝ) + e₁ * (v₁ : ℝ) + e₂ * (v₂ : ℝ))‖) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (10 : ℝ) ^ 14 / δ ^ 7 ∧
      torusDist ((q : ℝ) * θ) ≤ (10 : ℝ) ^ 40 / (δ ^ 22 * (U : ℝ) ^ 2 * (V : ℝ) ^ 2) := by
  classical
  set I₁ := Icc a₁ b₁; set I₂ := Icc a₂ b₂; set J₁ := Icc c₁ d₁; set J₂ := Icc c₂ d₂
  have hI₁ne : I₁.Nonempty := ⟨a₁, mem_Icc.mpr ⟨le_rfl, h1⟩⟩
  have hI₂ne : I₂.Nonempty := ⟨a₂, mem_Icc.mpr ⟨le_rfl, h2⟩⟩
  have hJ₁ne : J₁.Nonempty := ⟨c₁, mem_Icc.mpr ⟨le_rfl, h3⟩⟩
  have hJ₂ne : J₂.Nonempty := ⟨c₂, mem_Icc.mpr ⟨le_rfl, h4⟩⟩
  have hUpos : 1 ≤ U := hU1 ▸ hI₁ne.card_pos
  have hVpos : 1 ≤ V := hV1 ▸ hJ₁ne.card_pos
  have hUR : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr hUpos
  have hVR : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr hVpos
  -- Step 0: sum over `u₁` using 1D linear Weyl bound
  let linSum : ℤ → ℤ × ℤ → ℂ := fun u₂ p =>
    ∑ u₁ ∈ I₁, eR ((θ * (u₂ : ℝ) * (p.1 : ℝ) * (p.2 : ℝ) + c₁₁ * (p.1 : ℝ) + c₁₂ * (p.2 : ℝ) + d₁_c) * (u₁ : ℝ))
  have hstep0_lb : δ * (U : ℝ) * ((J₁ ×ˢ J₂).card : ℝ) ≤
      ∑ u₂ ∈ I₂, ∑ p ∈ J₁ ×ˢ J₂, ‖linSum u₂ p‖ / (U : ℝ) := by
    have hcardJ : ((J₁ ×ˢ J₂).card : ℝ) = (V : ℝ) ^ 2 := by
      rw [Finset.card_product, hV1, hV2, Nat.cast_mul, sq]
    have hswap : ∑ u₁ ∈ I₁, ∑ u₂ ∈ I₂, ∑ v₁ ∈ J₁, ∑ v₂ ∈ J₂,
          eR (θ * (u₁ : ℝ) * (u₂ : ℝ) * (v₁ : ℝ) * (v₂ : ℝ) +
            c₁₁ * (u₁ : ℝ) * (v₁ : ℝ) + c₁₂ * (u₁ : ℝ) * (v₂ : ℝ) +
            c₂₁ * (u₂ : ℝ) * (v₁ : ℝ) + c₂₂ * (u₂ : ℝ) * (v₂ : ℝ) +
            d₁_c * (u₁ : ℝ) + d₂_c * (u₂ : ℝ) + e₁ * (v₁ : ℝ) + e₂ * (v₂ : ℝ)) =
        ∑ u₂ ∈ I₂, ∑ p ∈ J₁ ×ˢ J₂,
          eR (c₂₁ * (u₂ : ℝ) * (p.1 : ℝ) + c₂₂ * (u₂ : ℝ) * (p.2 : ℝ) + d₂_c * (u₂ : ℝ) +
              e₁ * (p.1 : ℝ) + e₂ * (p.2 : ℝ)) * linSum u₂ p := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u₂ _ => ?_
      have h23 : ∀ u₁ ∈ I₁, ∑ v₁ ∈ J₁, ∑ v₂ ∈ J₂,
            eR (θ * (u₁ : ℝ) * (u₂ : ℝ) * (v₁ : ℝ) * (v₂ : ℝ) +
              c₁₁ * (u₁ : ℝ) * (v₁ : ℝ) + c₁₂ * (u₁ : ℝ) * (v₂ : ℝ) +
              c₂₁ * (u₂ : ℝ) * (v₁ : ℝ) + c₂₂ * (u₂ : ℝ) * (v₂ : ℝ) +
              d₁_c * (u₁ : ℝ) + d₂_c * (u₂ : ℝ) + e₁ * (v₁ : ℝ) + e₂ * (v₂ : ℝ)) =
          ∑ p ∈ J₁ ×ˢ J₂,
            eR (θ * (u₁ : ℝ) * (u₂ : ℝ) * (p.1 : ℝ) * (p.2 : ℝ) +
              c₁₁ * (u₁ : ℝ) * (p.1 : ℝ) + c₁₂ * (u₁ : ℝ) * (p.2 : ℝ) +
              c₂₁ * (u₂ : ℝ) * (p.1 : ℝ) + c₂₂ * (u₂ : ℝ) * (p.2 : ℝ) +
              d₁_c * (u₁ : ℝ) + d₂_c * (u₂ : ℝ) + e₁ * (p.1 : ℝ) + e₂ * (p.2 : ℝ)) :=
        fun _ _ => (Finset.sum_product' _ _ _).symm
      rw [Finset.sum_congr rfl h23, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [linSum]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u₁ _ => by rw [← eR_add]; congr 1; ring
    have hnorm_le : ‖∑ u₂ ∈ I₂, ∑ p ∈ J₁ ×ˢ J₂,
          eR (c₂₁ * (u₂ : ℝ) * (p.1 : ℝ) + c₂₂ * (u₂ : ℝ) * (p.2 : ℝ) + d₂_c * (u₂ : ℝ) +
              e₁ * (p.1 : ℝ) + e₂ * (p.2 : ℝ)) * linSum u₂ p‖ ≤
        ∑ u₂ ∈ I₂, ∑ p ∈ J₁ ×ˢ J₂, ‖linSum u₂ p‖ := by
      calc _ ≤ ∑ u₂ ∈ I₂, ∑ p ∈ J₁ ×ˢ J₂, ‖eR _ * linSum u₂ p‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [norm_mul, norm_eR, one_mul]
    rw [hswap] at hsum
    have hdiv := mul_le_mul_of_nonneg_right (hsum.trans hnorm_le) (inv_nonneg.mpr hUR.le)
    simp_rw [Finset.sum_mul, ← div_eq_mul_inv] at hdiv
    rw [hcardJ]; linarith [show δ * (U : ℝ) ^ 2 * (V : ℝ) ^ 2 / (U : ℝ) = δ * (U : ℝ) * (V : ℝ) ^ 2 by
      field_simp [hUR.ne']]
  have hlin_le1 : ∀ u₂ ∈ I₂, ∀ p ∈ J₁ ×ˢ J₂, ‖linSum u₂ p‖ / (U : ℝ) ≤ 1 := fun u₂ _ p _ => by
    rw [div_le_one hUR]
    calc ‖linSum u₂ p‖ ≤ ∑ _u₁ ∈ I₁, (1 : ℝ) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => by rw [norm_eR])
      _ = (U : ℝ) := by simp [hU1]
  have hG0 := four_var_markov_triples I₂ (J₁ ×ˢ J₂) hδ
    (fun u₂ p => ‖linSum u₂ p‖ / (U : ℝ)) hlin_le1 (by rwa [hU2])
  set G₀ := (I₂ ×ˢ (J₁ ×ˢ J₂)).filter (fun t => δ / 2 ≤ ‖linSum t.1 t.2‖ / (U : ℝ))
  have hG0_td : ∀ u₂ ∈ I₂, ∀ p ∈ J₁ ×ˢ J₂, (u₂, p) ∈ G₀ →
      torusDist ((u₂ : ℝ) * (θ * (p.1 : ℝ) * (p.2 : ℝ)) + (c₁₁ * (p.1 : ℝ) + c₁₂ * (p.2 : ℝ) + d₁_c)) ≤
        1 / (δ * (U : ℝ)) := by
    intro u₂ _ p _ hmem
    have hlb : (δ / 2) * (U : ℝ) ≤ ‖linSum u₂ p‖ := (le_div_iff₀ hUR).mp (Finset.mem_filter.mp hmem).2
    set τ : ℝ := θ * (u₂ : ℝ) * (p.1 : ℝ) * (p.2 : ℝ) + c₁₁ * (p.1 : ℝ) + c₁₂ * (p.2 : ℝ) + d₁_c
    have hτ_eq : (u₂ : ℝ) * (θ * (p.1 : ℝ) * (p.2 : ℝ)) + (c₁₁ * (p.1 : ℝ) + c₁₂ * (p.2 : ℝ) + d₁_c) = τ := by
      dsimp only [τ]; ring
    rw [hτ_eq]
    have hshift : ‖linSum u₂ p‖ = ‖∑ k ∈ Icc 1 U, eR (τ * (k : ℝ) + τ * ((a₁ : ℝ) - 1))‖ := by
      have hU_eq : (U : ℤ) = b₁ + 1 - a₁ := by rw [← hU1, Int.card_Icc]; omega
      have hbij : linSum u₂ p = ∑ k ∈ Icc 1 U, eR (τ * (k : ℝ) + τ * ((a₁ : ℝ) - 1)) := by
        dsimp only [linSum]
        refine Finset.sum_nbij (fun m : ℤ => (m - a₁ + 1).toNat)
          (fun m hm => mem_Icc.mpr (by have := mem_Icc.mp hm; omega))
          (fun m₁ hm₁ m₂ hm₂ hEq => by
            dsimp only at hEq; have := mem_Icc.mp hm₁; have := mem_Icc.mp hm₂; omega)
          (fun k hk => ⟨a₁ + (k : ℤ) - 1, mem_Icc.mpr (by have := mem_Icc.mp hk; omega),
            by dsimp only; have := mem_Icc.mp hk; omega⟩)
          (fun m hm => by
            have hma := (mem_Icc.mp hm).1
            have hcast : (((m - a₁ + 1).toNat : ℕ) : ℝ) = (m : ℝ) - (a₁ : ℝ) + 1 := by
              have hz : (((m - a₁ + 1).toNat : ℕ) : ℤ) = m - a₁ + 1 := Int.toNat_of_nonneg (by omega)
              exact_mod_cast hz
            rw [hcast]; congr 1; dsimp only [τ]; ring)
      rw [hbij]
    have hwb := norm_sum_eR_linear_Icc_le 1 U τ (τ * ((a₁ : ℝ) - 1))
    rw [Nat.card_Icc, Nat.add_sub_cancel, ← hshift] at hwb
    by_cases h0 : torusDist τ = 0
    · rw [h0]; positivity
    · have hpos : 0 < torusDist τ := lt_of_le_of_ne (torusDist_nonneg τ) (Ne.symm h0)
      have hcomb : (δ / 2) * (U : ℝ) ≤ 1 / (2 * torusDist τ) :=
        hlb.trans (hwb.trans (weylLinearBound_le_inv hpos))
      have hmul := (le_div_iff₀ (by positivity)).mp hcomb
      rw [le_div_iff₀ (mul_pos hδ hUR)]; linarith
  -- Step A: eliminate `u₂` using `linear_torusDist_bootstrap`
  have hP1 := pair_pigeonhole_dense I₂ (J₁ ×ˢ J₂) hI₂ne G₀ (Finset.filter_subset _ _) (half_pos hδ) hG0
  set α₁ : ℝ := δ / 4
  have hα₁_pos : 0 < α₁ := by dsimp [α₁]; positivity
  have hα₁_1 : α₁ ≤ 1 := by dsimp [α₁]; linarith
  set P₁ := (J₁ ×ˢ J₂).filter (fun p => α₁ * (I₂.card : ℝ) ≤ ((I₂.filter (fun u₂ => (u₂, p) ∈ G₀)).card : ℝ))
  have hP1_card : α₁ * (V : ℝ) ^ 2 ≤ (P₁.card : ℝ) := by
    have hcardJ : ((J₁ ×ˢ J₂).card : ℝ) = (V : ℝ) ^ 2 := by
      rw [Finset.card_product, hV1, hV2, Nat.cast_mul, sq]
    have hrew : δ / 2 / 2 = α₁ := by dsimp [α₁]; ring
    rw [hrew, hcardJ] at hP1; exact hP1
  have hbootA : ∀ p ∈ P₁, ∃ j₁ : ℕ, 1 ≤ j₁ ∧ (j₁ : ℝ) ≤ 68 / δ ∧
      torusDist ((j₁ : ℝ) * (θ * (p.1 : ℝ) * (p.2 : ℝ))) ≤ 96000 / (δ ^ 4 * (U : ℝ) ^ 2) := by
    intro p hp
    have hcard_u : α₁ * (I₂.card : ℝ) ≤ ((I₂.filter (fun u₂ => (u₂, p) ∈ G₀)).card : ℝ) :=
      (Finset.mem_filter.mp hp).2
    have hsmallA : 16 * ((⌈16 / α₁⌉₊ : ℕ) : ℝ) * (1 / (δ * (U : ℝ))) ≤ 1 := by
      have hceil : ((⌈16 / α₁⌉₊ : ℕ) : ℝ) ≤ 68 / δ := by
        have hlt : ((⌈16 / α₁⌉₊ : ℕ) : ℝ) < 16 / α₁ + 1 := Nat.ceil_lt_add_one (show 0 ≤ 16 / α₁ by positivity)
        have h1δ : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ).mpr hδ1
        have h16 : 16 / α₁ = 64 / δ := by dsimp [α₁]; ring
        have h68 : (68 : ℝ) / δ = 64 / δ + 4 * (1 / δ) := by ring
        linarith
      have hU2 : 16 * (68 / δ) / δ ≤ (U : ℝ) := by
        have hδ10 : δ ^ 12 ≤ δ ^ 2 := pow_le_pow_of_le_one hδ.le hδ1 (by norm_num)
        have h1 : 16 * (68 / δ) / δ = 1088 / δ ^ 2 := by field_simp [hδ.ne']; ring
        rw [h1]
        exact (div_le_div₀ (by norm_num) (by norm_num) (pow_pos hδ 12) hδ10).trans hU_big
      calc 16 * ((⌈16 / α₁⌉₊ : ℕ) : ℝ) * (1 / (δ * (U : ℝ)))
          ≤ 16 * (68 / δ) * (1 / (δ * (U : ℝ))) := by gcongr
        _ = (16 * (68 / δ) / δ) / (U : ℝ) := by field_simp [hδ.ne', hUR.ne']
        _ ≤ 1 := (div_le_one hUR).mpr hU2
    have hLA : 42 / α₁ ^ 2 ≤ (I₂.card : ℝ) := by
      rw [hU2]; dsimp only [α₁]
      have h1 : 42 / (δ / 4) ^ 2 = 672 / δ ^ 2 := by field_simp [hδ.ne']; ring
      rw [h1]
      exact (div_le_div₀ (by norm_num) (by norm_num) (pow_pos hδ 12)
        (pow_le_pow_of_le_one hδ.le hδ1 (by norm_num))).trans hU_big
    obtain ⟨j₁, hj₁1, hj₁_le, htd₁⟩ := linear_torusDist_bootstrap h2
      (I₂.filter (fun u₂ => (u₂, p) ∈ G₀)) (Finset.filter_subset _ _) hα₁_pos hα₁_1 (by positivity)
      hcard_u hsmallA hLA (fun u₂ hu₂ => hG0_td u₂ (Finset.mem_filter.mp hu₂).1 p (Finset.mem_filter.mp hp).1
        (Finset.mem_filter.mp hu₂).2)
    rw [hU2] at htd₁
    refine ⟨j₁, hj₁1, hj₁_le.trans_eq (by dsimp [α₁]; ring), htd₁.trans_eq ?_⟩
    dsimp only [α₁]; field_simp [hδ.ne', hUR.ne']; ring
  -- Pigeonhole `j₁ ∈ [1, ⌊68 / δ⌋₊]`
  set J₁box : Finset ℕ := Icc 1 ⌊68 / δ⌋₊
  have hJ₁box_ne : J₁box.Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hδ]; linarith)⟩⟩
  have hJ₁box_card : (J₁box.card : ℝ) ≤ 68 / δ := by rw [Nat.card_Icc, Nat.add_sub_cancel]; exact Nat.floor_le (by positivity)
  let j₁_of : ℤ × ℤ → ℕ := fun p => if h : p ∈ P₁ then (hbootA p h).choose else 1
  have hmaps1 : ∀ p ∈ P₁, j₁_of p ∈ J₁box := fun p hp => by
    have hs := (hbootA p hp).choose_spec
    have heq : j₁_of p = (hbootA p hp).choose := by simp [j₁_of, hp]
    rw [heq]; exact mem_Icc.mpr ⟨hs.1, Nat.le_floor hs.2.1⟩
  set α₂ : ℝ := δ ^ 2 / 272
  have hα₂_pos : 0 < α₂ := by dsimp [α₂]; positivity
  have hex_j₁ : ∃ j₁ ∈ J₁box, α₂ * (V : ℝ) ^ 2 ≤ ((P₁.filter (fun p => j₁_of p = j₁)).card : ℝ) := by
    by_contra hno; push Not at hno
    have hsc : (P₁.card : ℝ) = ∑ j₁ ∈ J₁box, ((P₁.filter (fun p => j₁_of p = j₁)).card : ℝ) := by
      exact_mod_cast (Finset.card_eq_sum_card_fiberwise hmaps1)
    have hlt : (P₁.card : ℝ) < α₁ * (V : ℝ) ^ 2 := by
      rw [hsc]
      calc _ < ∑ _j₁ ∈ J₁box, (α₂ * (V : ℝ) ^ 2) := Finset.sum_lt_sum_of_nonempty hJ₁box_ne hno
        _ = (J₁box.card : ℝ) * (α₂ * (V : ℝ) ^ 2) := by simp
        _ ≤ (68 / δ) * (α₂ * (V : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hJ₁box_card (by positivity)
        _ = α₁ * (V : ℝ) ^ 2 := by dsimp [α₁, α₂]; field_simp [hδ.ne']; ring
    linarith
  obtain ⟨j₁, hj₁_mem, hj₁_card⟩ := hex_j₁
  have hj₁1 : 1 ≤ j₁ := (mem_Icc.mp hj₁_mem).1
  have hj₁_le : (j₁ : ℝ) ≤ 68 / δ :=
    (by exact_mod_cast (mem_Icc.mp hj₁_mem).2 : (j₁ : ℝ) ≤ (⌊68 / δ⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
  set G₁ := P₁.filter (fun p => j₁_of p = j₁)
  -- Step B: eliminate `v₁` using `linear_torusDist_bootstrap`
  have hP2 := pair_pigeonhole_dense J₁ J₂ hJ₁ne G₁ ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
    hα₂_pos (by rw [hV1, hV2]; linarith [show α₂ * (V : ℝ) ^ 2 = α₂ * (V : ℝ) * (V : ℝ) by ring])
  set α₃ : ℝ := δ ^ 2 / 544
  have hα₃_pos : 0 < α₃ := by dsimp [α₃]; positivity
  have hα₃_1 : α₃ ≤ 1 := by dsimp [α₃]; nlinarith
  set P₂ := J₂.filter (fun v₂ => α₃ * (J₁.card : ℝ) ≤ ((J₁.filter (fun v₁ => (v₁, v₂) ∈ G₁)).card : ℝ))
  have hP2_card : α₃ * (V : ℝ) ≤ (P₂.card : ℝ) := by
    have hrew : α₂ / 2 = α₃ := by dsimp [α₂, α₃]; ring
    rw [hrew, hV2] at hP2; exact hP2
  have hbootB : ∀ v₂ ∈ P₂, ∃ j₂ : ℕ, 1 ≤ j₂ ∧ (j₂ : ℝ) ≤ 9248 / δ ^ 2 ∧
      torusDist ((j₂ : ℝ) * ((j₁ : ℝ) * θ * (v₂ : ℝ))) ≤
        25000000000000000 / (δ ^ 10 * (U : ℝ) ^ 2 * (V : ℝ)) := by
    intro v₂ hv₂
    have hcard_v₁ : α₃ * (J₁.card : ℝ) ≤ ((J₁.filter (fun v₁ => (v₁, v₂) ∈ G₁)).card : ℝ) :=
      (Finset.mem_filter.mp hv₂).2
    have hsmallB : 16 * ((⌈16 / α₃⌉₊ : ℕ) : ℝ) * (96000 / (δ ^ 4 * (U : ℝ) ^ 2)) ≤ 1 := by
      have hceil : ((⌈16 / α₃⌉₊ : ℕ) : ℝ) ≤ 9248 / δ ^ 2 := by
        have hlt : ((⌈16 / α₃⌉₊ : ℕ) : ℝ) < 16 / α₃ + 1 := Nat.ceil_lt_add_one (show 0 ≤ 16 / α₃ by positivity)
        have h1δ : (1 : ℝ) ≤ 1 / δ ^ 2 := (one_le_div (sq_pos_of_pos hδ)).mpr (by nlinarith)
        have h16 : 16 / α₃ = 8704 / δ ^ 2 := by dsimp [α₃]; ring
        have h9248 : (9248 : ℝ) / δ ^ 2 = 8704 / δ ^ 2 + 544 * (1 / δ ^ 2) := by ring
        linarith
      have hU2 : 16 * 9248 * 96000 / δ ^ 6 ≤ (U : ℝ) ^ 2 := by
        have h1 : (10 : ℝ) ^ 16 / δ ^ 6 ≤ (U : ℝ) :=
          (div_le_div₀ (by norm_num) (by norm_num) (pow_pos hδ 12)
            (pow_le_pow_of_le_one hδ.le hδ1 (by norm_num))).trans hU_big
        have h3 : ((10 : ℝ) ^ 16 / δ ^ 6) ^ 2 ≤ (U : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        have h4 : 16 * 9248 * 96000 / δ ^ 6 ≤ ((10 : ℝ) ^ 16 / δ ^ 6) ^ 2 := by
          rw [div_pow, ← pow_mul, ← pow_mul, show 6 * 2 = 12 by norm_num]
          exact div_le_div₀ (by norm_num) (by norm_num) (pow_pos hδ 12)
            (pow_le_pow_of_le_one hδ.le hδ1 (by norm_num))
        linarith
      calc 16 * ((⌈16 / α₃⌉₊ : ℕ) : ℝ) * (96000 / (δ ^ 4 * (U : ℝ) ^ 2))
          ≤ 16 * (9248 / δ ^ 2) * (96000 / (δ ^ 4 * (U : ℝ) ^ 2)) := by gcongr
        _ = (16 * 9248 * 96000 / δ ^ 6) / (U : ℝ) ^ 2 := by field_simp [hδ.ne', hUR.ne']
        _ ≤ 1 := (div_le_one (sq_pos_of_pos hUR)).mpr hU2
    have hLB : 42 / α₃ ^ 2 ≤ (J₁.card : ℝ) := by
      rw [hV1]; dsimp only [α₃]
      have h1 : 42 / (δ ^ 2 / 544) ^ 2 = 42 * 544 ^ 2 / δ ^ 4 := by field_simp [hδ.ne']
      rw [h1]
      exact (div_le_div₀ (by norm_num) (by norm_num) (pow_pos hδ 12)
        (pow_le_pow_of_le_one hδ.le hδ1 (by norm_num))).trans hV_big
    have hG₁_td : ∀ v₁ ∈ J₁.filter (fun v₁ => (v₁, v₂) ∈ G₁),
        torusDist ((v₁ : ℝ) * ((j₁ : ℝ) * θ * (v₂ : ℝ)) + 0) ≤ 96000 / (δ ^ 4 * (U : ℝ) ^ 2) := by
      intro v₁ hv₁
      have hmem := (Finset.mem_filter.mp hv₁).2
      rcases Finset.mem_filter.mp hmem with ⟨hpP₁, hj₁eq⟩
      have hs := (hbootA (v₁, v₂) hpP₁).choose_spec
      have hj_val : j₁ = (hbootA (v₁, v₂) hpP₁).choose := by rw [← hj₁eq]; simp [j₁_of, hpP₁]
      have harg : (v₁ : ℝ) * ((j₁ : ℝ) * θ * (v₂ : ℝ)) + 0 =
          (((hbootA (v₁, v₂) hpP₁).choose : ℕ) : ℝ) * (θ * (v₁ : ℝ) * (v₂ : ℝ)) := by
        rw [hj_val]; ring
      rw [harg]; exact hs.2.2
    obtain ⟨j₂, hj₂1, hj₂_le, htd₂⟩ := linear_torusDist_bootstrap h3
      (J₁.filter (fun v₁ => (v₁, v₂) ∈ G₁)) (Finset.filter_subset _ _) hα₃_pos hα₃_1 (by positivity)
      hcard_v₁ hsmallB hLB hG₁_td
    rw [hV1] at htd₂
    refine ⟨j₂, hj₂1, hj₂_le.trans_eq (by dsimp [α₃]; ring), htd₂.trans ?_⟩
    have hrew : 1500 * (96000 / (δ ^ 4 * (U : ℝ) ^ 2)) / (α₃ ^ 3 * (V : ℝ)) =
        1500 * 96000 * 544 ^ 3 / (δ ^ 10 * (U : ℝ) ^ 2 * (V : ℝ)) := by
      dsimp only [α₃]; field_simp [hδ.ne', hUR.ne', hVR.ne']
    rw [hrew]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  -- Pigeonhole `j₂ ∈ [1, ⌊9248 / δ^2⌋₊]`
  set J₂box : Finset ℕ := Icc 1 ⌊9248 / δ ^ 2⌋₊
  have hJ₂box_ne : J₂box.Nonempty :=
    ⟨1, mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ (sq_pos_of_pos hδ)]; nlinarith)⟩⟩
  have hJ₂box_card : (J₂box.card : ℝ) ≤ 9248 / δ ^ 2 := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]; exact Nat.floor_le (by positivity)
  let j₂_of : ℤ → ℕ := fun v₂ => if h : v₂ ∈ P₂ then (hbootB v₂ h).choose else 1
  have hmaps2 : ∀ v₂ ∈ P₂, j₂_of v₂ ∈ J₂box := fun v₂ hv₂ => by
    have hs := (hbootB v₂ hv₂).choose_spec
    have heq : j₂_of v₂ = (hbootB v₂ hv₂).choose := by simp [j₂_of, hv₂]
    rw [heq]; exact mem_Icc.mpr ⟨hs.1, Nat.le_floor hs.2.1⟩
  set α₄ : ℝ := δ ^ 4 / 5030912
  have hα₄_pos : 0 < α₄ := by dsimp [α₄]; positivity
  have hα₄_1 : α₄ ≤ 1 := by dsimp [α₄]; have : δ ^ 4 ≤ 1 := pow_le_one₀ hδ.le hδ1; linarith
  have hex_j₂ : ∃ j₂ ∈ J₂box, α₄ * (V : ℝ) ≤ ((P₂.filter (fun v₂ => j₂_of v₂ = j₂)).card : ℝ) := by
    by_contra hno; push Not at hno
    have hsc : (P₂.card : ℝ) = ∑ j₂ ∈ J₂box, ((P₂.filter (fun v₂ => j₂_of v₂ = j₂)).card : ℝ) := by
      exact_mod_cast (Finset.card_eq_sum_card_fiberwise hmaps2)
    have hlt : (P₂.card : ℝ) < α₃ * (V : ℝ) := by
      rw [hsc]
      calc _ < ∑ _j₂ ∈ J₂box, (α₄ * (V : ℝ)) := Finset.sum_lt_sum_of_nonempty hJ₂box_ne hno
        _ = (J₂box.card : ℝ) * (α₄ * (V : ℝ)) := by simp
        _ ≤ (9248 / δ ^ 2) * (α₄ * (V : ℝ)) := mul_le_mul_of_nonneg_right hJ₂box_card (by positivity)
        _ = α₃ * (V : ℝ) := by dsimp [α₃, α₄]; field_simp [hδ.ne']; ring
    linarith
  obtain ⟨j₂, hj₂_mem, hj₂_card⟩ := hex_j₂
  have hj₂1 : 1 ≤ j₂ := (mem_Icc.mp hj₂_mem).1
  have hj₂_le : (j₂ : ℝ) ≤ 9248 / δ ^ 2 :=
    (by exact_mod_cast (mem_Icc.mp hj₂_mem).2 : (j₂ : ℝ) ≤ (⌊9248 / δ ^ 2⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
  -- Step C: eliminate `v₂` using `linear_torusDist_bootstrap`
  set G₂ := P₂.filter (fun v₂ => j₂_of v₂ = j₂)
  have hsmallC : 16 * ((⌈16 / α₄⌉₊ : ℕ) : ℝ) *
      (25000000000000000 / (δ ^ 10 * (U : ℝ) ^ 2 * (V : ℝ))) ≤ 1 := by
    have hceil : ((⌈16 / α₄⌉₊ : ℕ) : ℝ) ≤ 100000000 / δ ^ 4 := by
      have hlt : ((⌈16 / α₄⌉₊ : ℕ) : ℝ) < 16 / α₄ + 1 := Nat.ceil_lt_add_one (show 0 ≤ 16 / α₄ by positivity)
      have h1δ : (1 : ℝ) ≤ 1 / δ ^ 4 := (one_le_div (pow_pos hδ 4)).mpr (pow_le_one₀ hδ.le hδ1)
      have h16 : 16 / α₄ = 80494592 / δ ^ 4 := by dsimp [α₄]; ring
      have h1e8 : (100000000 : ℝ) / δ ^ 4 = 80494592 / δ ^ 4 + 19505408 * (1 / δ ^ 4) := by ring
      linarith
    have hUV : 16 * 100000000 * 25000000000000000 / δ ^ 14 ≤ (U : ℝ) ^ 2 * (V : ℝ) := by
      have hU3 : ((10 : ℝ) ^ 16 / δ ^ 12) ^ 2 * ((10 : ℝ) ^ 16 / δ ^ 12) ≤ (U : ℝ) ^ 2 * (V : ℝ) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hU_big 2) hV_big (by positivity) (sq_nonneg _)
      have h1 : ((10 : ℝ) ^ 16 / δ ^ 12) ^ 2 * ((10 : ℝ) ^ 16 / δ ^ 12) =
          (10 : ℝ) ^ 48 / δ ^ 36 := by field_simp [hδ.ne']
      rw [h1] at hU3
      have h2 : 16 * 100000000 * 25000000000000000 / δ ^ 14 ≤ (10 : ℝ) ^ 48 / δ ^ 36 :=
        div_le_div₀ (by norm_num) (by norm_num) (pow_pos hδ 36)
          (pow_le_pow_of_le_one hδ.le hδ1 (by norm_num))
      linarith
    calc 16 * ((⌈16 / α₄⌉₊ : ℕ) : ℝ) * (25000000000000000 / (δ ^ 10 * (U : ℝ) ^ 2 * (V : ℝ)))
        ≤ 16 * (100000000 / δ ^ 4) * (25000000000000000 / (δ ^ 10 * (U : ℝ) ^ 2 * (V : ℝ))) := by gcongr
      _ = (16 * 100000000 * 25000000000000000 / δ ^ 14) / ((U : ℝ) ^ 2 * (V : ℝ)) := by
          field_simp [hδ.ne', hUR.ne', hVR.ne']
      _ ≤ 1 := (div_le_one (by positivity)).mpr hUV
  have hLC : 42 / α₄ ^ 2 ≤ (J₂.card : ℝ) := by
    rw [hV2]; dsimp only [α₄]
    have h1 : 42 / (δ ^ 4 / 5030912) ^ 2 = 42 * 5030912 ^ 2 / δ ^ 8 := by field_simp [hδ.ne']
    rw [h1]
    exact (div_le_div₀ (by norm_num) (by norm_num) (pow_pos hδ 12)
      (pow_le_pow_of_le_one hδ.le hδ1 (by norm_num))).trans hV_big
  have hG₂_td : ∀ v₂ ∈ G₂,
      torusDist ((v₂ : ℝ) * ((j₂ : ℝ) * (j₁ : ℝ) * θ) + 0) ≤
        25000000000000000 / (δ ^ 10 * (U : ℝ) ^ 2 * (V : ℝ)) := by
    intro v₂ hv₂
    rcases Finset.mem_filter.mp hv₂ with ⟨hv₂P₂, hj₂eq⟩
    have hs := (hbootB v₂ hv₂P₂).choose_spec
    have hj_val : j₂ = (hbootB v₂ hv₂P₂).choose := by rw [← hj₂eq]; simp [j₂_of, hv₂P₂]
    have harg : (v₂ : ℝ) * ((j₂ : ℝ) * (j₁ : ℝ) * θ) + 0 =
        (((hbootB v₂ hv₂P₂).choose : ℕ) : ℝ) * ((j₁ : ℝ) * θ * (v₂ : ℝ)) := by
      rw [hj_val]; ring
    rw [harg]; exact hs.2.2
  obtain ⟨j₃, hj₃1, hj₃_le, htd₃⟩ := linear_torusDist_bootstrap h4 G₂
    ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) hα₄_pos hα₄_1 (by positivity)
    (hV2.symm ▸ hj₂_card) hsmallC hLC hG₂_td
  rw [hV2] at htd₃
  refine ⟨j₃ * j₂ * j₁, Nat.mul_pos (Nat.mul_pos hj₃1 hj₂1) hj₁1, ?_, ?_⟩
  · push_cast
    have hj₃_bd : (j₃ : ℝ) ≤ 17 * 5030912 / δ ^ 4 := hj₃_le.trans_eq (by dsimp [α₄]; ring)
    calc (j₃ : ℝ) * (j₂ : ℝ) * (j₁ : ℝ)
        ≤ (17 * 5030912 / δ ^ 4) * (9248 / δ ^ 2) * (68 / δ) := by
          have h1 := mul_le_mul hj₃_bd hj₂_le (Nat.cast_nonneg j₂) (by positivity)
          exact mul_le_mul h1 hj₁_le (Nat.cast_nonneg j₁) (by positivity)
      _ = 17 * 5030912 * 9248 * 68 / δ ^ 7 := by field_simp [hδ.ne']
      _ ≤ (10 : ℝ) ^ 14 / δ ^ 7 := div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hδ.le 7)
  · have harg : ((j₃ * j₂ * j₁ : ℕ) : ℝ) * θ = (j₃ : ℝ) * ((j₂ : ℝ) * (j₁ : ℝ) * θ) := by push_cast; ring
    rw [harg]
    refine htd₃.trans ?_
    have hrew : 1500 * (25000000000000000 / (δ ^ 10 * (U : ℝ) ^ 2 * (V : ℝ))) / (α₄ ^ 3 * (V : ℝ)) =
        1500 * 25000000000000000 * 5030912 ^ 3 / (δ ^ 22 * (U : ℝ) ^ 2 * (V : ℝ) ^ 2) := by
      dsimp only [α₄]; field_simp [hδ.ne', hUR.ne', hVR.ne']
    rw [hrew]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

end

end MrtTt2018
