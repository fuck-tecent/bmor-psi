import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.TypeITypeIIBohr

/-!
# Type II Bilinear Bounds on Bohr-Localized Locally Quadratic Phases (Leng Prop 6.1)

Proves Cauchy-Schwarz extraction of a dense off-diagonal pair set `G ⊆ [M, 2M]^2`,
1-step Weyl differencing in `v` producing large correlation with a locally linear
Bohr-localized phase, Bohr-progression Weyl major-arc extraction for the quadratic
bracket difference `quadBracket φ (u₁ q_step) (u₁ q_step) - quadBracket φ (u₂ q_step) (u₂ q_step)`,
and the hyperbola-cutoff wrapper `typeII_locQuad_bohr_cutoff` via `fourierL1_interval_le`.
-/

namespace MrtTt2018

open Finset

noncomputable section

/-- Inner correlation sum over `v ∈ [K, 2K]` for a pair `(u₁, u₂)` after Cauchy-Schwarz. -/
def typeIIPairSum {P : ℕ} [NeZero P] (ψ₀ : ZMod P → ℂ) (φ : ZMod P → ℝ)
    (K u₁ u₂ : ℕ) : ℂ :=
  ∑ v ∈ Icc K (2 * K),
    ψ₀ ((u₁ * v : ℕ) : ZMod P) * starRingEnd ℂ (ψ₀ ((u₂ * v : ℕ) : ZMod P)) *
      eR (φ ((u₁ * v : ℕ) : ZMod P) - φ ((u₂ * v : ℕ) : ZMod P))

lemma norm_typeIIPairSum_le {P : ℕ} [NeZero P] (ψ₀ : ZMod P → ℂ) (φ : ZMod P → ℝ)
    {M₁ : ℝ} (hM₁ : 0 < M₁) (hψ₀ : fourierL1 P ψ₀ ≤ M₁) {K : ℕ} (hK : 1 ≤ K) (u₁ u₂ : ℕ) :
    ‖typeIIPairSum ψ₀ φ K u₁ u₂‖ ≤ 2 * (K : ℝ) * M₁ ^ 2 := by
  have hcard : ((Icc K (2 * K)).card : ℝ) ≤ 2 * (K : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : 2 * K + 1 - K ≤ 2 * K)
  calc ‖typeIIPairSum ψ₀ φ K u₁ u₂‖
      ≤ ∑ v ∈ Icc K (2 * K),
          ‖ψ₀ ((u₁ * v : ℕ) : ZMod P) * starRingEnd ℂ (ψ₀ ((u₂ * v : ℕ) : ZMod P)) *
            eR (φ ((u₁ * v : ℕ) : ZMod P) - φ ((u₂ * v : ℕ) : ZMod P))‖ := norm_sum_le _ _
    _ ≤ ∑ _v ∈ Icc K (2 * K), M₁ ^ 2 := Finset.sum_le_sum fun v _ => by
        rw [norm_mul, norm_mul, norm_eR, mul_one, starRingEnd_apply, norm_star, sq]
        exact mul_le_mul ((norm_le_fourierL1 P ψ₀ _).trans hψ₀)
          ((norm_le_fourierL1 P ψ₀ _).trans hψ₀) (norm_nonneg _) hM₁.le
    _ = ((Icc K (2 * K)).card : ℝ) * M₁ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (K : ℝ) * M₁ ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg M₁)

/-- Cauchy-Schwarz in `v` extracts a dense set `G` of off-diagonal pairs `(u₁, u₂) ∈ [M, 2M]^2`
with `‖typeIIPairSum ψ₀ φ K u₁ u₂‖ ≥ (δ² / 32) K`. -/
theorem typeII_cauchy_schwarz_good_pairs {P : ℕ} [NeZero P]
    (ψ₀ : ZMod P → ℂ) (φ : ZMod P → ℝ) {M₁ : ℝ} (hM₁ : 0 < M₁) (hψ₀ : fourierL1 P ψ₀ ≤ M₁)
    {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K)
    (α β : ℕ → ℂ) {U₀ V₀ δ : ℝ} (hU₀ : 0 < U₀) (hV₀ : 0 < V₀) (hδ : 0 < δ)
    (hα : ∀ u ∈ Icc M (2 * M), ‖α u‖ ≤ U₀)
    (hβ : ∀ v ∈ Icc K (2 * K), ‖β v‖ ≤ V₀)
    (hM_big : 16 * M₁ ^ 2 ≤ δ ^ 2 * (M : ℝ))
    (hsum : δ * U₀ * V₀ * (M : ℝ) * (K : ℝ) ≤
      ‖∑ u ∈ Icc M (2 * M), ∑ v ∈ Icc K (2 * K),
        α u * β v * ψ₀ ((u * v : ℕ) : ZMod P) * eR (φ ((u * v : ℕ) : ZMod P))‖) :
    let G := ((Icc M (2 * M)) ×ˢ (Icc M (2 * M))).filter fun p =>
      p.1 ≠ p.2 ∧ (δ ^ 2 / 32) * (K : ℝ) ≤ ‖typeIIPairSum ψ₀ φ K p.1 p.2‖
    (δ ^ 2 / (16 * M₁ ^ 2)) * (M : ℝ) ^ 2 ≤ (G.card : ℝ) := by
  intro G
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hIM_card : ((Icc M (2 * M)).card : ℝ) ≤ 2 * (M : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : 2 * M + 1 - M ≤ 2 * M)
  have hIK_card : ((Icc K (2 * K)).card : ℝ) ≤ 2 * (K : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : 2 * K + 1 - K ≤ 2 * K)
  let A : ℕ → ℂ := fun v =>
    ∑ u ∈ Icc M (2 * M), α u * ψ₀ ((u * v : ℕ) : ZMod P) * eR (φ ((u * v : ℕ) : ZMod P))
  have hswap : ∑ u ∈ Icc M (2 * M), ∑ v ∈ Icc K (2 * K),
        α u * β v * ψ₀ ((u * v : ℕ) : ZMod P) * eR (φ ((u * v : ℕ) : ZMod P)) =
      ∑ v ∈ Icc K (2 * K), β v * A v := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [A]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hcs_norm : (δ * U₀ * V₀ * (M : ℝ) * (K : ℝ)) ^ 2 ≤
      (∑ v ∈ Icc K (2 * K), ‖β v‖ ^ 2) * ∑ v ∈ Icc K (2 * K), ‖A v‖ ^ 2 := by
    have h1 : δ * U₀ * V₀ * (M : ℝ) * (K : ℝ) ≤ ∑ v ∈ Icc K (2 * K), ‖β v‖ * ‖A v‖ := by
      rw [hswap] at hsum
      exact hsum.trans ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _))
    calc (δ * U₀ * V₀ * (M : ℝ) * (K : ℝ)) ^ 2
        ≤ (∑ v ∈ Icc K (2 * K), ‖β v‖ * ‖A v‖) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ ≤ (∑ v ∈ Icc K (2 * K), ‖β v‖ ^ 2) * ∑ v ∈ Icc K (2 * K), ‖A v‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hβ_L2 : ∑ v ∈ Icc K (2 * K), ‖β v‖ ^ 2 ≤ 2 * (K : ℝ) * V₀ ^ 2 := by
    calc ∑ v ∈ Icc K (2 * K), ‖β v‖ ^ 2
        ≤ ∑ _v ∈ Icc K (2 * K), V₀ ^ 2 :=
          Finset.sum_le_sum fun v hv => pow_le_pow_left₀ (norm_nonneg _) (hβ v hv) 2
      _ = ((Icc K (2 * K)).card : ℝ) * V₀ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (K : ℝ) * V₀ ^ 2 := mul_le_mul_of_nonneg_right hIK_card (sq_nonneg V₀)
  have hA_L2 : ∑ v ∈ Icc K (2 * K), ‖A v‖ ^ 2 ≤
      U₀ ^ 2 * ∑ p ∈ (Icc M (2 * M)) ×ˢ (Icc M (2 * M)), ‖typeIIPairSum ψ₀ φ K p.1 p.2‖ := by
    have hA_C : ((∑ v ∈ Icc K (2 * K), ‖A v‖ ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ (Icc M (2 * M)) ×ˢ (Icc M (2 * M)),
          α p.1 * starRingEnd ℂ (α p.2) * typeIIPairSum ψ₀ φ K p.1 p.2 := by
      rw [Complex.ofReal_sum, Finset.sum_product]
      calc ∑ v ∈ Icc K (2 * K), ((‖A v‖ ^ 2 : ℝ) : ℂ)
          = ∑ v ∈ Icc K (2 * K), ∑ u₁ ∈ Icc M (2 * M), ∑ u₂ ∈ Icc M (2 * M),
              α u₁ * starRingEnd ℂ (α u₂) *
                (ψ₀ ((u₁ * v : ℕ) : ZMod P) * starRingEnd ℂ (ψ₀ ((u₂ * v : ℕ) : ZMod P)) *
                  eR (φ ((u₁ * v : ℕ) : ZMod P) - φ ((u₂ * v : ℕ) : ZMod P))) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
            simp only [A, map_sum, map_mul, star_eR]
            rw [Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => ?_
            have he : eR (φ ((u₁ * v : ℕ) : ZMod P)) * eR (-φ ((u₂ * v : ℕ) : ZMod P)) =
                eR (φ ((u₁ * v : ℕ) : ZMod P) - φ ((u₂ * v : ℕ) : ZMod P)) := by
              rw [← eR_add, sub_eq_add_neg]
            linear_combination α u₁ * starRingEnd ℂ (α u₂) *
              ψ₀ ((u₁ * v : ℕ) : ZMod P) * starRingEnd ℂ (ψ₀ ((u₂ * v : ℕ) : ZMod P)) * he
        _ = ∑ u₁ ∈ Icc M (2 * M), ∑ v ∈ Icc K (2 * K), ∑ u₂ ∈ Icc M (2 * M),
              α u₁ * starRingEnd ℂ (α u₂) *
                (ψ₀ ((u₁ * v : ℕ) : ZMod P) * starRingEnd ℂ (ψ₀ ((u₂ * v : ℕ) : ZMod P)) *
                  eR (φ ((u₁ * v : ℕ) : ZMod P) - φ ((u₂ * v : ℕ) : ZMod P))) := Finset.sum_comm
        _ = ∑ u₁ ∈ Icc M (2 * M), ∑ u₂ ∈ Icc M (2 * M),
              α u₁ * starRingEnd ℂ (α u₂) * typeIIPairSum ψ₀ φ K u₁ u₂ := by
            refine Finset.sum_congr rfl fun u₁ _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun u₂ _ => by unfold typeIIPairSum; rw [Finset.mul_sum]
    have hnn : 0 ≤ ∑ v ∈ Icc K (2 * K), ‖A v‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnormC : ∑ v ∈ Icc K (2 * K), ‖A v‖ ^ 2 = ‖((∑ v ∈ Icc K (2 * K), ‖A v‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    rw [hnormC, hA_C]
    calc _ ≤ ∑ p ∈ (Icc M (2 * M)) ×ˢ (Icc M (2 * M)),
            ‖α p.1 * starRingEnd ℂ (α p.2) * typeIIPairSum ψ₀ φ K p.1 p.2‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ (Icc M (2 * M)) ×ˢ (Icc M (2 * M)),
            U₀ ^ 2 * ‖typeIIPairSum ψ₀ φ K p.1 p.2‖ := by
          refine Finset.sum_le_sum fun p hp => ?_
          rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
          rw [norm_mul, norm_mul, starRingEnd_apply, norm_star, sq]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hα p.1 h1) (hα p.2 h2) (norm_nonneg _) hU₀.le) (norm_nonneg _)
      _ = U₀ ^ 2 * ∑ p ∈ (Icc M (2 * M)) ×ˢ (Icc M (2 * M)), ‖typeIIPairSum ψ₀ φ K p.1 p.2‖ := by
          rw [← Finset.mul_sum]
  have hpair_tot : (δ ^ 2 / 2) * (M : ℝ) ^ 2 * (K : ℝ) ≤
      ∑ p ∈ (Icc M (2 * M)) ×ˢ (Icc M (2 * M)), ‖typeIIPairSum ψ₀ φ K p.1 p.2‖ := by
    have hcomb : (δ * U₀ * V₀ * (M : ℝ) * (K : ℝ)) ^ 2 ≤
        (2 * (K : ℝ) * V₀ ^ 2) *
          (U₀ ^ 2 * ∑ p ∈ (Icc M (2 * M)) ×ˢ (Icc M (2 * M)), ‖typeIIPairSum ψ₀ φ K p.1 p.2‖) :=
      hcs_norm.trans (mul_le_mul hβ_L2 hA_L2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    have hfac : (0 : ℝ) < 2 * U₀ ^ 2 * V₀ ^ 2 * (K : ℝ) := by positivity
    nlinarith [show (δ * U₀ * V₀ * (M : ℝ) * (K : ℝ)) ^ 2 =
        (2 * U₀ ^ 2 * V₀ ^ 2 * (K : ℝ)) * ((δ ^ 2 / 2) * (M : ℝ) ^ 2 * (K : ℝ)) by ring,
      show (2 * (K : ℝ) * V₀ ^ 2) *
        (U₀ ^ 2 * ∑ p ∈ (Icc M (2 * M)) ×ˢ (Icc M (2 * M)), ‖typeIIPairSum ψ₀ φ K p.1 p.2‖) =
        (2 * U₀ ^ 2 * V₀ ^ 2 * (K : ℝ)) *
          ∑ p ∈ (Icc M (2 * M)) ×ˢ (Icc M (2 * M)), ‖typeIIPairSum ψ₀ φ K p.1 p.2‖ by ring]
  set P2 := (Icc M (2 * M)) ×ˢ (Icc M (2 * M))
  have hdiag_card : (P2.filter (fun p => p.1 = p.2)).card ≤ (Icc M (2 * M)).card := by
    refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1) ?_
    intro p₁ hp₁ p₂ hp₂ hEq
    exact Prod.ext hEq ((Finset.mem_filter.mp hp₁).2.symm.trans (hEq.trans (Finset.mem_filter.mp hp₂).2))
  have hdiag : ∑ p ∈ P2.filter (fun p => p.1 = p.2), ‖typeIIPairSum ψ₀ φ K p.1 p.2‖ ≤
      (δ ^ 2 / 4) * (M : ℝ) ^ 2 * (K : ℝ) := by
    calc _ ≤ ∑ _p ∈ P2.filter (fun p => p.1 = p.2), (2 * (K : ℝ) * M₁ ^ 2) :=
          Finset.sum_le_sum fun p _ => norm_typeIIPairSum_le ψ₀ φ hM₁ hψ₀ hK p.1 p.2
      _ = ((P2.filter (fun p => p.1 = p.2)).card : ℝ) * (2 * (K : ℝ) * M₁ ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (M : ℝ)) * (2 * (K : ℝ) * M₁ ^ 2) :=
          mul_le_mul_of_nonneg_right
            ((by exact_mod_cast hdiag_card : ((P2.filter (fun p => p.1 = p.2)).card : ℝ) ≤
              ((Icc M (2 * M)).card : ℝ)).trans hIM_card) (by positivity)
      _ = 4 * (M : ℝ) * (K : ℝ) * M₁ ^ 2 := by ring
      _ ≤ (δ ^ 2 / 4) * (M : ℝ) ^ 2 * (K : ℝ) := by
          have : 4 * M₁ ^ 2 ≤ (δ ^ 2 / 4) * (M : ℝ) := by linarith
          nlinarith [mul_pos hMR hKR]
  have hoff_lb : (δ ^ 2 / 4) * (M : ℝ) ^ 2 * (K : ℝ) ≤
      ∑ p ∈ P2.filter (fun p => p.1 ≠ p.2), ‖typeIIPairSum ψ₀ φ K p.1 p.2‖ := by
    have hsp : ∑ p ∈ P2, ‖typeIIPairSum ψ₀ φ K p.1 p.2‖ =
        (∑ p ∈ P2.filter (fun p => p.1 = p.2), ‖typeIIPairSum ψ₀ φ K p.1 p.2‖) +
        (∑ p ∈ P2.filter (fun p => p.1 ≠ p.2), ‖typeIIPairSum ψ₀ φ K p.1 p.2‖) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    linarith
  have hP2_card : (P2.card : ℝ) ≤ 4 * (M : ℝ) ^ 2 := by
    rw [Finset.card_product, Nat.cast_mul]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Icc M (2 * M)).card]
  have hbad_off : ∑ p ∈ (P2.filter (fun p => p.1 ≠ p.2)).filter
      (fun p => ¬ (δ ^ 2 / 32) * (K : ℝ) ≤ ‖typeIIPairSum ψ₀ φ K p.1 p.2‖),
      ‖typeIIPairSum ψ₀ φ K p.1 p.2‖ ≤ (δ ^ 2 / 8) * (M : ℝ) ^ 2 * (K : ℝ) := by
    calc _ ≤ ∑ _p ∈ (P2.filter (fun p => p.1 ≠ p.2)).filter
              (fun p => ¬ (δ ^ 2 / 32) * (K : ℝ) ≤ ‖typeIIPairSum ψ₀ φ K p.1 p.2‖),
              ((δ ^ 2 / 32) * (K : ℝ)) :=
          Finset.sum_le_sum fun p hp => (not_le.mp (Finset.mem_filter.mp hp).2).le
      _ ≤ (P2.card : ℝ) * ((δ ^ 2 / 32) * (K : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
      _ ≤ (4 * (M : ℝ) ^ 2) * ((δ ^ 2 / 32) * (K : ℝ)) :=
          mul_le_mul_of_nonneg_right hP2_card (by positivity)
      _ = (δ ^ 2 / 8) * (M : ℝ) ^ 2 * (K : ℝ) := by ring
  have hG_eq : (P2.filter (fun p => p.1 ≠ p.2)).filter
      (fun p => (δ ^ 2 / 32) * (K : ℝ) ≤ ‖typeIIPairSum ψ₀ φ K p.1 p.2‖) = G := by
    ext p; simp [G, P2, and_assoc]
  have hG_lb : (δ ^ 2 / 8) * (M : ℝ) ^ 2 * (K : ℝ) ≤
      ∑ p ∈ G, ‖typeIIPairSum ψ₀ φ K p.1 p.2‖ := by
    have hsp := (Finset.sum_filter_add_sum_filter_not (P2.filter (fun p => p.1 ≠ p.2))
      (fun p => (δ ^ 2 / 32) * (K : ℝ) ≤ ‖typeIIPairSum ψ₀ φ K p.1 p.2‖)
      (fun p => ‖typeIIPairSum ψ₀ φ K p.1 p.2‖)).symm
    rw [hG_eq] at hsp; linarith
  have hG_ub : ∑ p ∈ G, ‖typeIIPairSum ψ₀ φ K p.1 p.2‖ ≤ (G.card : ℝ) * (2 * (K : ℝ) * M₁ ^ 2) := by
    calc _ ≤ ∑ _p ∈ G, (2 * (K : ℝ) * M₁ ^ 2) :=
          Finset.sum_le_sum fun p _ => norm_typeIIPairSum_le ψ₀ φ hM₁ hψ₀ hK p.1 p.2
      _ = (G.card : ℝ) * (2 * (K : ℝ) * M₁ ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hfin : (δ ^ 2 / 8) * (M : ℝ) ^ 2 * (K : ℝ) ≤ (G.card : ℝ) * (2 * (K : ℝ) * M₁ ^ 2) :=
    hG_lb.trans hG_ub
  have hmul : (δ ^ 2 / (16 * M₁ ^ 2)) * (M : ℝ) ^ 2 * (2 * (K : ℝ) * M₁ ^ 2) =
      (δ ^ 2 / 8) * (M : ℝ) ^ 2 * (K : ℝ) := by field_simp [hM₁.ne']; ring
  nlinarith [show (0 : ℝ) < 2 * (K : ℝ) * M₁ ^ 2 by positivity]

/-- 1-step Weyl differencing in `v` for a good pair `(u₁, u₂)`: large `typeIIPairSum` forces
a nonzero Bohr shift `h ∈ [1, K]` with `u₁ h, u₂ h ∈ BohrSet S (2 * ρ)` and large correlation
against the locally linear phase `v ↦ quadBracket φ (u₁ v) (u₁ h) - quadBracket φ (u₂ v) (u₂ h)`. -/
theorem typeII_pair_locQuad_linear {P : ℕ} [NeZero P] (S : Finset (ZMod P))
    {ρ : ℝ} (hρ : 0 < ρ) {φ : ZMod P → ℝ} (hφ : IsLocQuad S ρ φ)
    (ψ₀ : ZMod P → ℂ) {M₁ : ℝ} (hM₁ : 0 < M₁)
    (hψ₀_supp : ∀ x, x ∉ BohrSet S ρ → ψ₀ x = 0)
    (hψ₀_L1 : fourierL1 P ψ₀ ≤ M₁)
    {K u₁ u₂ : ℕ} (hK : 1 ≤ K) {η : ℝ} (hη : 0 < η)
    (hK_big : 4 * M₁ ^ 4 ≤ η ^ 2 * (K : ℝ))
    (hpair : η * (K : ℝ) ≤ ‖typeIIPairSum ψ₀ φ K u₁ u₂‖) :
    let W : ZMod P → ℂ := fun v =>
      ψ₀ ((u₁ : ZMod P) * v) * starRingEnd ℂ (ψ₀ ((u₂ : ZMod P) * v))
    ∃ h ∈ Icc 1 K,
      ((u₁ * h : ℕ) : ZMod P) ∈ BohrSet S (2 * ρ) ∧
      ((u₂ * h : ℕ) : ZMod P) ∈ BohrSet S (2 * ρ) ∧
      (∀ v₁ v₂ : ZMod P,
        (u₁ : ZMod P) * v₁ ∈ BohrSet S (20 * ρ) → (u₁ : ZMod P) * v₂ ∈ BohrSet S (20 * ρ) →
        (u₂ : ZMod P) * v₁ ∈ BohrSet S (20 * ρ) → (u₂ : ZMod P) * v₂ ∈ BohrSet S (20 * ρ) →
        eR (quadBracket φ ((u₁ : ZMod P) * (v₁ + v₂)) ((u₁ * h : ℕ) : ZMod P) -
            quadBracket φ ((u₂ : ZMod P) * (v₁ + v₂)) ((u₂ * h : ℕ) : ZMod P)) =
        eR (quadBracket φ ((u₁ : ZMod P) * v₁) ((u₁ * h : ℕ) : ZMod P) -
            quadBracket φ ((u₂ : ZMod P) * v₁) ((u₂ * h : ℕ) : ZMod P)) *
        eR (quadBracket φ ((u₁ : ZMod P) * v₂) ((u₁ * h : ℕ) : ZMod P) -
            quadBracket φ ((u₂ : ZMod P) * v₂) ((u₂ * h : ℕ) : ZMod P))) ∧
      (η ^ 2 / 4) * (K : ℝ) ≤
        ‖∑ v ∈ Icc K (2 * K - h),
          W ((v + h : ℕ) : ZMod P) * starRingEnd ℂ (W (v : ZMod P)) *
            eR (quadBracket φ ((u₁ * v : ℕ) : ZMod P) ((u₁ * h : ℕ) : ZMod P) -
                quadBracket φ ((u₂ * v : ℕ) : ZMod P) ((u₂ * h : ℕ) : ZMod P))‖ := by
  intro W
  have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hW_le : ∀ v : ZMod P, ‖W v‖ ≤ M₁ ^ 2 := fun v => by
    dsimp [W]; rw [norm_mul, starRingEnd_apply, norm_star, sq]
    exact mul_le_mul ((norm_le_fourierL1 P ψ₀ _).trans hψ₀_L1)
      ((norm_le_fourierL1 P ψ₀ _).trans hψ₀_L1) (norm_nonneg _) hM₁.le
  let t : ℕ → ℂ := fun v =>
    W (v : ZMod P) * eR (φ ((u₁ * v : ℕ) : ZMod P) - φ ((u₂ * v : ℕ) : ZMod P))
  have hT_eq : typeIIPairSum ψ₀ φ K u₁ u₂ = ∑ v ∈ Icc K (2 * K), t v :=
    Finset.sum_congr rfl fun v _ => by simp [W, t, Nat.cast_mul]
  let g : ℕ → ℕ → ℂ := fun v₁ v₂ => t v₁ * starRingEnd ℂ (t v₂)
  have hsqC : ((‖typeIIPairSum ψ₀ φ K u₁ u₂‖ ^ 2 : ℝ) : ℂ) =
      ∑ v₁ ∈ Icc K (2 * K), ∑ v₂ ∈ Icc K (2 * K), g v₁ v₂ := by
    rw [hT_eq, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
  have hsplit : ∑ v₁ ∈ Icc K (2 * K), ∑ v₂ ∈ Icc K (2 * K), g v₁ v₂ =
      (∑ v₁ ∈ Icc K (2 * K), ∑ v₂ ∈ (Icc K (2 * K)).filter (fun v₂ => v₁ = v₂), g v₁ v₂) +
      ((∑ v₁ ∈ Icc K (2 * K), ∑ v₂ ∈ (Icc K (2 * K)).filter (fun v₂ => v₂ < v₁), g v₁ v₂) +
       (∑ v₁ ∈ Icc K (2 * K), ∑ v₂ ∈ (Icc K (2 * K)).filter (fun v₂ => v₁ < v₂), g v₁ v₂)) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v₁ _ => ?_
    rw [← Finset.sum_filter_add_sum_filter_not (Icc K (2 * K)) (fun v₂ => v₁ = v₂)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not ((Icc K (2 * K)).filter (fun v₂ => ¬ v₁ = v₂))
      (fun v₂ => v₂ < v₁)]
    congr 1 <;> refine Finset.sum_congr (by ext v₂; simp; omega) fun _ _ => rfl
  have hdiag : ‖∑ v₁ ∈ Icc K (2 * K), ∑ v₂ ∈ (Icc K (2 * K)).filter (fun v₂ => v₁ = v₂), g v₁ v₂‖ ≤
      2 * (K : ℝ) * M₁ ^ 4 := by
    have heq : ∑ v₁ ∈ Icc K (2 * K), ∑ v₂ ∈ (Icc K (2 * K)).filter (fun v₂ => v₁ = v₂), g v₁ v₂ =
        ∑ v₁ ∈ Icc K (2 * K), g v₁ v₁ := Finset.sum_congr rfl fun v₁ hv₁ =>
      Finset.sum_eq_single v₁ (fun v₂ hv₂ hne => (hne (Finset.mem_filter.mp hv₂).2.symm).elim)
        (fun h => (h (Finset.mem_filter.mpr ⟨hv₁, rfl⟩)).elim)
    rw [heq]
    have hcard : ((Icc K (2 * K)).card : ℝ) ≤ 2 * (K : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : 2 * K + 1 - K ≤ 2 * K)
    calc ‖∑ v₁ ∈ Icc K (2 * K), g v₁ v₁‖
        ≤ ∑ v₁ ∈ Icc K (2 * K), ‖g v₁ v₁‖ := norm_sum_le _ _
      _ ≤ ∑ _v₁ ∈ Icc K (2 * K), M₁ ^ 4 := Finset.sum_le_sum fun v₁ _ => by
          dsimp [g, t]; rw [norm_mul, starRingEnd_apply, norm_star, norm_mul, norm_eR, mul_one]
          have h1 := hW_le (v₁ : ZMod P)
          calc ‖W (v₁ : ZMod P)‖ * ‖W (v₁ : ZMod P)‖ ≤ M₁ ^ 2 * M₁ ^ 2 :=
                mul_le_mul h1 h1 (norm_nonneg _) (sq_nonneg M₁)
            _ = M₁ ^ 4 := by ring
      _ = ((Icc K (2 * K)).card : ℝ) * M₁ ^ 4 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (K : ℝ) * M₁ ^ 4 := mul_le_mul_of_nonneg_right hcard (by positivity)
  set U : ℂ := ∑ v₁ ∈ Icc K (2 * K), ∑ v₂ ∈ (Icc K (2 * K)).filter (fun v₂ => v₂ < v₁), g v₁ v₂
  have hlt_eq : ∑ v₁ ∈ Icc K (2 * K), ∑ v₂ ∈ (Icc K (2 * K)).filter (fun v₂ => v₁ < v₂), g v₁ v₂ =
      starRingEnd ℂ U := by
    dsimp only [U]; rw [map_sum]; simp_rw [map_sum]
    trans ∑ v₁ ∈ Icc K (2 * K), ∑ v₂ ∈ Icc K (2 * K), if v₁ < v₂ then g v₁ v₂ else 0
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_filter _ _
    rw [Finset.sum_comm]
    trans ∑ v₂ ∈ Icc K (2 * K), ∑ v₁ ∈ Icc K (2 * K), if v₁ < v₂ then starRingEnd ℂ (g v₂ v₁) else 0
    · refine Finset.sum_congr rfl fun v₂ _ => Finset.sum_congr rfl fun v₁ _ => ?_
      split_ifs
      · simp [g, mul_comm]
      · rfl
    · exact Finset.sum_congr rfl fun _ _ => (Finset.sum_filter _ _).symm
  have hU_lb : (η ^ 2 / 4) * (K : ℝ) ^ 2 ≤ ‖U‖ := by
    have hsq : η ^ 2 * (K : ℝ) ^ 2 ≤ ‖typeIIPairSum ψ₀ φ K u₁ u₂‖ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hpair 2; linarith [show (η * (K : ℝ)) ^ 2 = η ^ 2 * (K : ℝ) ^ 2 by ring]
    have hnormC : ‖typeIIPairSum ψ₀ φ K u₁ u₂‖ ^ 2 =
        ‖((‖typeIIPairSum ψ₀ φ K u₁ u₂‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have htri : ‖typeIIPairSum ψ₀ φ K u₁ u₂‖ ^ 2 ≤ 2 * (K : ℝ) * M₁ ^ 4 + 2 * ‖U‖ := by
      rw [hnormC, hsqC, hsplit, hlt_eq]
      calc _ ≤ ‖∑ v₁ ∈ Icc K (2 * K), ∑ v₂ ∈ (Icc K (2 * K)).filter (fun v₂ => v₁ = v₂), g v₁ v₂‖ +
              ‖U + starRingEnd ℂ U‖ := norm_add_le _ _
        _ ≤ 2 * (K : ℝ) * M₁ ^ 4 + (‖U‖ + ‖starRingEnd ℂ U‖) := add_le_add hdiag (norm_add_le _ _)
        _ = 2 * (K : ℝ) * M₁ ^ 4 + 2 * ‖U‖ := by rw [starRingEnd_apply, norm_star]; ring
    nlinarith
  let Lsum : ℕ → ℂ := fun h =>
    ∑ v ∈ Icc K (2 * K - h),
      W ((v + h : ℕ) : ZMod P) * starRingEnd ℂ (W (v : ZMod P)) *
        eR (quadBracket φ ((u₁ * v : ℕ) : ZMod P) ((u₁ * h : ℕ) : ZMod P) -
            quadBracket φ ((u₂ * v : ℕ) : ZMod P) ((u₂ * h : ℕ) : ZMod P))
  have hU_eq : U = ∑ h ∈ Icc 1 K,
      eR (φ ((u₁ * h : ℕ) : ZMod P) - φ ((u₂ * h : ℕ) : ZMod P)) * Lsum h := by
    have h1 : U = ∑ p ∈ ((Icc K (2 * K)) ×ˢ (Icc K (2 * K))).filter (fun p => p.2 < p.1),
        g p.1 p.2 := by
      dsimp only [U]; rw [Finset.sum_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_filter _ _
    have h2 : ∑ h ∈ Icc 1 K,
          eR (φ ((u₁ * h : ℕ) : ZMod P) - φ ((u₂ * h : ℕ) : ZMod P)) * Lsum h =
        ∑ q ∈ ((Icc 1 K) ×ˢ (Icc K (2 * K))).filter (fun q => q.2 ≤ 2 * K - q.1),
          eR (φ ((u₁ * q.1 : ℕ) : ZMod P) - φ ((u₂ * q.1 : ℕ) : ZMod P)) *
            (W ((q.2 + q.1 : ℕ) : ZMod P) * starRingEnd ℂ (W (q.2 : ZMod P)) *
              eR (quadBracket φ ((u₁ * q.2 : ℕ) : ZMod P) ((u₁ * q.1 : ℕ) : ZMod P) -
                  quadBracket φ ((u₂ * q.2 : ℕ) : ZMod P) ((u₂ * q.1 : ℕ) : ZMod P))) := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun h _ => ?_
      dsimp only [Lsum]; rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr (by ext v; simp only [mem_Icc, Finset.mem_filter]; omega) fun _ _ => rfl
    rw [h1, h2]
    refine Finset.sum_bij (fun p _ => (p.1 - p.2, p.2)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_product, mem_Icc] at hp ⊢; omega
    · intro p₁ hp₁ p₂ hp₂ hEq
      simp only [Prod.mk.injEq] at hEq
      simp only [Finset.mem_filter, Finset.mem_product, mem_Icc] at hp₁ hp₂
      exact Prod.ext (by omega) hEq.2
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, mem_Icc] at hq
      exact ⟨(q.2 + q.1, q.2),
        by simp only [Finset.mem_filter, Finset.mem_product, mem_Icc]; omega,
        Prod.ext (by omega) rfl⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, mem_Icc] at hp
      have hp1 : p.2 + (p.1 - p.2) = p.1 := by omega
      dsimp only [g, t]
      rw [hp1, map_mul, star_eR]
      have hphase : eR (φ ((u₁ * p.1 : ℕ) : ZMod P) - φ ((u₂ * p.1 : ℕ) : ZMod P)) *
          eR (-(φ ((u₁ * p.2 : ℕ) : ZMod P) - φ ((u₂ * p.2 : ℕ) : ZMod P))) =
          eR (φ ((u₁ * (p.1 - p.2) : ℕ) : ZMod P) - φ ((u₂ * (p.1 - p.2) : ℕ) : ZMod P)) *
            eR (quadBracket φ ((u₁ * p.2 : ℕ) : ZMod P) ((u₁ * (p.1 - p.2) : ℕ) : ZMod P) -
                quadBracket φ ((u₂ * p.2 : ℕ) : ZMod P) ((u₂ * (p.1 - p.2) : ℕ) : ZMod P)) := by
        rw [← eR_add, ← eR_add]
        congr 1
        have ha1 : ((u₁ * p.1 : ℕ) : ZMod P) =
            ((u₁ * p.2 : ℕ) : ZMod P) + ((u₁ * (p.1 - p.2) : ℕ) : ZMod P) := by
          rw [← Nat.cast_add, ← Nat.mul_add, hp1]
        have ha2 : ((u₂ * p.1 : ℕ) : ZMod P) =
            ((u₂ * p.2 : ℕ) : ZMod P) + ((u₂ * (p.1 - p.2) : ℕ) : ZMod P) := by
          rw [← Nat.cast_add, ← Nat.mul_add, hp1]
        unfold quadBracket; rw [ha1, ha2]; ring
      linear_combination W (p.1 : ZMod P) * starRingEnd ℂ (W (p.2 : ZMod P)) * hphase
  have hex_h : ∃ h ∈ Icc 1 K, (η ^ 2 / 4) * (K : ℝ) ≤ ‖Lsum h‖ := by
    by_contra hno; push Not at hno
    have hne : (Icc 1 K).Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, hK⟩⟩
    have hlt : ‖U‖ < (η ^ 2 / 4) * (K : ℝ) ^ 2 := by
      rw [hU_eq]
      calc ‖∑ h ∈ Icc 1 K, eR (φ ((u₁ * h : ℕ) : ZMod P) - φ ((u₂ * h : ℕ) : ZMod P)) * Lsum h‖
          ≤ ∑ h ∈ Icc 1 K, ‖Lsum h‖ :=
            (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => by rw [norm_mul, norm_eR, one_mul])
        _ < ∑ _h ∈ Icc 1 K, ((η ^ 2 / 4) * (K : ℝ)) := Finset.sum_lt_sum_of_nonempty hne hno
        _ = (η ^ 2 / 4) * (K : ℝ) ^ 2 := by simp [sq]; ring
    linarith
  obtain ⟨h, hh_mem, hh_lb⟩ := hex_h
  have hex_v : ∃ v ∈ Icc K (2 * K - h),
      W ((v + h : ℕ) : ZMod P) ≠ 0 ∧ W (v : ZMod P) ≠ 0 := by
    by_contra hno; push Not at hno
    have h0 : Lsum h = 0 := Finset.sum_eq_zero fun v hv => by
      by_cases h1 : W ((v + h : ℕ) : ZMod P) = 0
      · rw [h1, zero_mul, zero_mul]
      · rw [hno v hv h1, map_zero, mul_zero, zero_mul]
    rw [h0, norm_zero] at hh_lb
    linarith [show 0 < (η ^ 2 / 4) * (K : ℝ) by positivity]
  obtain ⟨v, _, hv1, hv2⟩ := hex_v
  have hu1_v : ((u₁ * v : ℕ) : ZMod P) ∈ BohrSet S ρ := by
    by_contra hnot; apply hv2; dsimp [W]; rw [← Nat.cast_mul, hψ₀_supp _ hnot, zero_mul]
  have hu1_vh : ((u₁ * (v + h) : ℕ) : ZMod P) ∈ BohrSet S ρ := by
    by_contra hnot; apply hv1; dsimp [W]; rw [← Nat.cast_mul, hψ₀_supp _ hnot, zero_mul]
  have hu2_v : ((u₂ * v : ℕ) : ZMod P) ∈ BohrSet S ρ := by
    by_contra hnot; apply hv2; dsimp [W]; rw [← Nat.cast_mul u₂ v, hψ₀_supp _ hnot, map_zero, mul_zero]
  have hu2_vh : ((u₂ * (v + h) : ℕ) : ZMod P) ∈ BohrSet S ρ := by
    by_contra hnot; apply hv1; dsimp [W]; rw [← Nat.cast_mul u₂ (v + h), hψ₀_supp _ hnot, map_zero, mul_zero]
  have hu1_h : ((u₁ * h : ℕ) : ZMod P) ∈ BohrSet S (2 * ρ) := by
    have hsub := sub_mem_bohrSet hu1_vh hu1_v
    have heq : ((u₁ * (v + h) : ℕ) : ZMod P) - ((u₁ * v : ℕ) : ZMod P) = ((u₁ * h : ℕ) : ZMod P) := by
      push_cast; ring
    rw [heq, show ρ + ρ = 2 * ρ by ring] at hsub; exact hsub
  have hu2_h : ((u₂ * h : ℕ) : ZMod P) ∈ BohrSet S (2 * ρ) := by
    have hsub := sub_mem_bohrSet hu2_vh hu2_v
    have heq : ((u₂ * (v + h) : ℕ) : ZMod P) - ((u₂ * v : ℕ) : ZMod P) = ((u₂ * h : ℕ) : ZMod P) := by
      push_cast; ring
    rw [heq, show ρ + ρ = 2 * ρ by ring] at hsub; exact hsub
  have hlin : ∀ v₁ v₂ : ZMod P,
      (u₁ : ZMod P) * v₁ ∈ BohrSet S (20 * ρ) → (u₁ : ZMod P) * v₂ ∈ BohrSet S (20 * ρ) →
      (u₂ : ZMod P) * v₁ ∈ BohrSet S (20 * ρ) → (u₂ : ZMod P) * v₂ ∈ BohrSet S (20 * ρ) →
      eR (quadBracket φ ((u₁ : ZMod P) * (v₁ + v₂)) ((u₁ * h : ℕ) : ZMod P) -
          quadBracket φ ((u₂ : ZMod P) * (v₁ + v₂)) ((u₂ * h : ℕ) : ZMod P)) =
      eR (quadBracket φ ((u₁ : ZMod P) * v₁) ((u₁ * h : ℕ) : ZMod P) -
          quadBracket φ ((u₂ : ZMod P) * v₁) ((u₂ * h : ℕ) : ZMod P)) *
      eR (quadBracket φ ((u₁ : ZMod P) * v₂) ((u₁ * h : ℕ) : ZMod P) -
          quadBracket φ ((u₂ : ZMod P) * v₂) ((u₂ * h : ℕ) : ZMod P)) := by
    intro v₁ v₂ h11 h12 h21 h22
    have h1 := eR_quadBracket_add_left hρ hφ h11 h12 (bohrSet_mono S (by linarith) hu1_h)
    have h2 := eR_quadBracket_add_left hρ hφ h21 h22 (bohrSet_mono S (by linarith) hu2_h)
    rw [mul_add, mul_add, sub_eq_add_neg, eR_add, eR_neg, h1, h2, mul_inv]
    rw [sub_eq_add_neg, sub_eq_add_neg, eR_add, eR_add, eR_neg, eR_neg]
    ring
  exact ⟨h, hh_mem, hu1_h, hu2_h, hlin, hh_lb⟩

end

end MrtTt2018
