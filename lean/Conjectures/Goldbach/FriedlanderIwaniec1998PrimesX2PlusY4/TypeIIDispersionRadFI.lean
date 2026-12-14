import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeII2AdicDefsFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIPoissonDualFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionLocal2FI

/-!
# Type II Dispersion: Smooth Radial Majorant, Diagonal, and Small-Cross Reduction (FI 1998)

Reduces the 2-adic layer `k` dispersion sum
`∑_{w ∈ gBoxPrimary M₀ M₁} (fiOddInnerSumK k δ_ang D₀ D₁ α w - fiSmoothInnerSumK k δ_ang D₀ D₁ α w)^2`
to the radially smoothed off-diagonal bilinear sum over pairs `(z₁, z₂)` with
`|gCross z₁ z₂| > Δ_min = ⌊x^(1/4 - δ/2)⌋₊`:

1. `smoothStep` and `radBump`: explicit `C²` quintic-Hermite radial majorant satisfying
   `0 ≤ radBump M₀ M₁ t ≤ 1`, `radBump = 1` on `[M₀, M₁]`, and `radBump = 0` outside `(M₀/2, 2 M₁)`.
2. `card_sq_eq_unit_zmod_le`: elementary CRT bound `#{x : ZMod m | x^2 = u} ≤ 2 * m.divisors.card`.
3. `card_small_cross_pairs_le`: at most `72 * D₁` pairs `(z₁, z₂) ∈ (gBoxAll D₀ D₁)^2` have
   `|gCross z₁ z₂| = c` for any `c ≥ 1`.
4. `radPairS2`, `radPairS1`, `radPairS0` and exact algebraic expansion with `radBump`.
5. `dispersion_k_reduce_to_smooth_offdiag`: bounds `Δ = 0` (diagonal) and `1 ≤ |Δ| ≤ Δ_min`
   (small cross) by `(D₁ * √x) / (576 * (log x)^42)` for all `x ≥ X_diag`, saving a full power of `x`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

/-! ### Section 1: Explicit `C²` Quintic-Hermite Radial Majorant `radBump` -/

/-- `C²` quintic Hermite step on `[0, 1]`: `0` for `u ≤ 0`, `1` for `1 ≤ u`,
and `u^3 * (10 - 15 * u + 6 * u^2)` on `(0, 1)`. -/
noncomputable def smoothStep (u : ℝ) : ℝ :=
  if u ≤ 0 then 0
  else if 1 ≤ u then 1
  else u ^ 3 * (10 - 15 * u + 6 * u ^ 2)

lemma smoothStep_nonneg (u : ℝ) : 0 ≤ smoothStep u := by
  unfold smoothStep
  split_ifs with h1 h2
  · exact le_rfl
  · norm_num
  · have hu0 : 0 < u := lt_of_not_ge h1
    have hu1 : u < 1 := lt_of_not_ge h2
    have hpoly : 0 ≤ 10 - 15 * u + 6 * u ^ 2 := by nlinarith [sq_nonneg (2 * u - 5 / 2)]
    exact mul_nonneg (pow_nonneg hu0.le 3) hpoly

lemma smoothStep_le_one (u : ℝ) : smoothStep u ≤ 1 := by
  unfold smoothStep
  split_ifs with h1 h2
  · norm_num
  · exact le_rfl
  · have hu0 : 0 < u := lt_of_not_ge h1
    have hu1 : u < 1 := lt_of_not_ge h2
    have hdiff : 1 - u ^ 3 * (10 - 15 * u + 6 * u ^ 2) =
        (1 - u) ^ 3 * (1 + 3 * u + 6 * u ^ 2) := by ring
    have hnn : 0 ≤ (1 - u) ^ 3 * (1 + 3 * u + 6 * u ^ 2) :=
      mul_nonneg (pow_nonneg (by linarith) 3) (by nlinarith)
    linarith

/-- Explicit `C²` radial majorant on `t = w.norm`: equals `1` on `[M₀, M₁]`,
vanishes outside `(M₀ / 2, 2 * M₁)`, and lies in `[0, 1]` everywhere. -/
noncomputable def radBump (M₀ M₁ : ℝ) (t : ℝ) : ℝ :=
  if t ≤ M₀ / 2 then 0
  else if t ≤ M₀ then smoothStep ((t - M₀ / 2) / (M₀ / 2))
  else if t ≤ M₁ then 1
  else if t ≤ 2 * M₁ then smoothStep ((2 * M₁ - t) / M₁)
  else 0

lemma radBump_nonneg (M₀ M₁ t : ℝ) : 0 ≤ radBump M₀ M₁ t := by
  unfold radBump
  split_ifs
  · exact le_rfl
  · exact smoothStep_nonneg _
  · norm_num
  · exact smoothStep_nonneg _
  · exact le_rfl

lemma radBump_le_one (M₀ M₁ t : ℝ) : radBump M₀ M₁ t ≤ 1 := by
  unfold radBump
  split_ifs
  · norm_num
  · exact smoothStep_le_one _
  · exact le_rfl
  · exact smoothStep_le_one _
  · norm_num

lemma radBump_eq_one_of_mem {M₀ M₁ t : ℝ} (hM₀ : 0 < M₀) (hlo : M₀ ≤ t) (hhi : t ≤ M₁) :
    radBump M₀ M₁ t = 1 := by
  unfold radBump
  have h1 : ¬ t ≤ M₀ / 2 := by linarith
  rw [if_neg h1]
  by_cases heq : t = M₀
  · rw [heq, if_pos le_rfl]
    have harg : (M₀ - M₀ / 2) / (M₀ / 2) = 1 := by field_simp [hM₀.ne']; ring
    rw [harg]
    unfold smoothStep
    norm_num
  · have h2 : ¬ t ≤ M₀ := fun h => heq (le_antisymm h hlo)
    rw [if_neg h2, if_pos hhi]

lemma radBump_eq_zero_of_le {M₀ M₁ t : ℝ} (hle : t ≤ M₀ / 2) :
    radBump M₀ M₁ t = 0 := by
  unfold radBump; exact if_pos hle

lemma radBump_eq_zero_of_ge {M₀ M₁ t : ℝ} (hM₀ : 0 < M₀) (hM₀₁ : M₀ ≤ M₁) (hge : 2 * M₁ ≤ t) :
    radBump M₀ M₁ t = 0 := by
  unfold radBump
  have h1 : ¬ t ≤ M₀ / 2 := by linarith
  have h2 : ¬ t ≤ M₀ := by linarith
  have h3 : ¬ t ≤ M₁ := by linarith
  rw [if_neg h1, if_neg h2, if_neg h3]
  by_cases heq : t = 2 * M₁
  · subst heq
    rw [if_pos le_rfl]
    have harg : (2 * M₁ - 2 * M₁) / M₁ = 0 := by simp
    rw [harg]; unfold smoothStep; norm_num
  · rw [if_neg (fun h => heq (le_antisymm h hge))]

/-! ### Section 2: Radially Smoothed Dispersion Pair Sums `radPairS2`, `radPairS1`, `radPairS0` -/

/-- Radially smoothed `S₂` pair sum for layer `k` and pair `(z₁, z₂)`. -/
noncomputable def radPairS2 (k : ℕ) (δ_ang : ℝ) (M₀ M₁ : ℕ) (z₁ z₂ : GaussianInt) : ℝ :=
  ∑ w ∈ gBoxPrimary (M₀ / 2) (2 * M₁),
    radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) *
      (if IsFIPairK k δ_ang w z₁ ∧ IsFIPairK k δ_ang w z₂ then 1 else 0)

/-- Radially smoothed `S₁` pair sum for layer `k` and pair `(z₁, z₂)`. -/
noncomputable def radPairS1 (k : ℕ) (δ_ang : ℝ) (M₀ M₁ : ℕ) (z₁ z₂ : GaussianInt) : ℝ :=
  ∑ w ∈ gBoxPrimary (M₀ / 2) (2 * M₁),
    radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) *
      (if IsFIPairK k δ_ang w z₁ ∧ IsCompPairK k δ_ang w z₂ then
        (2 * (2 ^ k : ℝ)) / Real.sqrt ((w * z₂).im : ℝ) else 0)

/-- Radially smoothed `S₀` pair sum for layer `k` and pair `(z₁, z₂)`. -/
noncomputable def radPairS0 (k : ℕ) (δ_ang : ℝ) (M₀ M₁ : ℕ) (z₁ z₂ : GaussianInt) : ℝ :=
  ∑ w ∈ gBoxPrimary (M₀ / 2) (2 * M₁),
    radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) *
      (if IsCompPairK k δ_ang w z₁ ∧ IsCompPairK k δ_ang w z₂ then
        (4 * (4 ^ k : ℝ)) / Real.sqrt (((w * z₁).im : ℝ) * ((w * z₂).im : ℝ)) else 0)

lemma radPairS2_nonneg (k : ℕ) (δ_ang : ℝ) (M₀ M₁ : ℕ) (z₁ z₂ : GaussianInt) :
    0 ≤ radPairS2 k δ_ang M₀ M₁ z₁ z₂ := by
  unfold radPairS2
  refine Finset.sum_nonneg (fun w _ => mul_nonneg (radBump_nonneg _ _ _) ?_)
  split_ifs <;> norm_num

lemma radPairS1_nonneg (k : ℕ) (δ_ang : ℝ) (M₀ M₁ : ℕ) (z₁ z₂ : GaussianInt) :
    0 ≤ radPairS1 k δ_ang M₀ M₁ z₁ z₂ := by
  unfold radPairS1
  refine Finset.sum_nonneg (fun w _ => mul_nonneg (radBump_nonneg _ _ _) ?_)
  split_ifs <;> positivity

lemma radPairS0_nonneg (k : ℕ) (δ_ang : ℝ) (M₀ M₁ : ℕ) (z₁ z₂ : GaussianInt) :
    0 ≤ radPairS0 k δ_ang M₀ M₁ z₁ z₂ := by
  unfold radPairS0
  refine Finset.sum_nonneg (fun w _ => mul_nonneg (radBump_nonneg _ _ _) ?_)
  split_ifs <;> positivity

/-- Exact majorization and bilinear expansion of the sharp `w ∈ gBoxPrimary M₀ M₁`
layer-`k` dispersion sum into the radially smoothed pair sums `radPairS2 - 2 radPairS1 + radPairS0`. -/
theorem dispersion_k_le_radPair_expand (k : ℕ) (δ_ang : ℝ) {D₀ D₁ M₀ M₁ : ℕ}
    (hM₀ : 2 ≤ M₀) (hM₀₁ : M₀ ≤ M₁) (α : ℕ → ℝ) :
    (∑ w ∈ gBoxPrimary M₀ M₁,
      (fiOddInnerSumK k δ_ang D₀ D₁ α w - fiSmoothInnerSumK k δ_ang D₀ D₁ α w) ^ 2) ≤
    ∑ zz ∈ gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁,
      α zz.1.norm.toNat * α zz.2.norm.toNat *
        (radPairS2 k δ_ang M₀ M₁ zz.1 zz.2 -
         2 * radPairS1 k δ_ang M₀ M₁ zz.1 zz.2 +
         radPairS0 k δ_ang M₀ M₁ zz.1 zz.2) := by
  have hsub : gBoxPrimary M₀ M₁ ⊆ gBoxPrimary (M₀ / 2) (2 * M₁) := by
    intro w hw
    rcases mem_gBoxPrimary_iff.mp hw with ⟨h1, h2, h3, h4, h5⟩
    rw [mem_gBoxPrimary_iff]
    exact ⟨h1, h2, h3, le_trans (by exact_mod_cast Nat.div_le_self M₀ 2) h4,
      le_trans h5 (by exact_mod_cast (by omega : M₁ ≤ 2 * M₁))⟩
  have hstep1 : (∑ w ∈ gBoxPrimary M₀ M₁,
      (fiOddInnerSumK k δ_ang D₀ D₁ α w - fiSmoothInnerSumK k δ_ang D₀ D₁ α w) ^ 2) ≤
      ∑ w ∈ gBoxPrimary (M₀ / 2) (2 * M₁),
        radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) *
          (fiOddInnerSumK k δ_ang D₀ D₁ α w - fiSmoothInnerSumK k δ_ang D₀ D₁ α w) ^ 2 := by
    calc (∑ w ∈ gBoxPrimary M₀ M₁,
            (fiOddInnerSumK k δ_ang D₀ D₁ α w - fiSmoothInnerSumK k δ_ang D₀ D₁ α w) ^ 2)
        = ∑ w ∈ gBoxPrimary M₀ M₁,
            radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) *
              (fiOddInnerSumK k δ_ang D₀ D₁ α w - fiSmoothInnerSumK k δ_ang D₀ D₁ α w) ^ 2 := by
          apply Finset.sum_congr rfl; intro w hw
          rcases mem_gBoxPrimary_iff.mp hw with ⟨_, _, _, h4, h5⟩
          have h1 : radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) = 1 :=
            radBump_eq_one_of_mem (by exact_mod_cast (by omega : 0 < M₀))
              (by exact_mod_cast h4) (by exact_mod_cast h5)
          rw [h1, one_mul]
      _ ≤ ∑ w ∈ gBoxPrimary (M₀ / 2) (2 * M₁),
            radBump (M₀ : ℝ) (M₁ : ℝ) (w.norm : ℝ) *
              (fiOddInnerSumK k δ_ang D₀ D₁ α w - fiSmoothInnerSumK k δ_ang D₀ D₁ α w) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ =>
            mul_nonneg (radBump_nonneg _ _ _) (sq_nonneg _))
  refine hstep1.trans (le_of_eq ?_)
  -- Expand `(F - G)^2 = F^2 - 2 F G + G^2` for each `w` and swap sums with `gBoxAll ×ˢ gBoxAll`!
  have hpoint : ∀ w : GaussianInt,
      (fiOddInnerSumK k δ_ang D₀ D₁ α w - fiSmoothInnerSumK k δ_ang D₀ D₁ α w) ^ 2 =
      ∑ zz ∈ gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁,
        α zz.1.norm.toNat * α zz.2.norm.toNat *
          ((if IsFIPairK k δ_ang w zz.1 ∧ IsFIPairK k δ_ang w zz.2 then (1 : ℝ) else 0) -
           2 * (if IsFIPairK k δ_ang w zz.1 ∧ IsCompPairK k δ_ang w zz.2 then
             (2 * (2 ^ k : ℝ)) / Real.sqrt ((w * zz.2).im : ℝ) else 0) +
           (if IsCompPairK k δ_ang w zz.1 ∧ IsCompPairK k δ_ang w zz.2 then
             (4 * (4 ^ k : ℝ)) / Real.sqrt (((w * zz.1).im : ℝ) * ((w * zz.2).im : ℝ)) else 0)) := by
    intro w
    set F := fiOddInnerSumK k δ_ang D₀ D₁ α w
    set G := fiSmoothInnerSumK k δ_ang D₀ D₁ α w
    have hF : F = ∑ z ∈ gBoxAll D₀ D₁, α z.norm.toNat * (if IsFIPairK k δ_ang w z then (1 : ℝ) else 0) := by
      dsimp only [F, fiOddInnerSumK]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      split_ifs <;> ring
    have hG : G = ∑ z ∈ gBoxAll D₀ D₁,
        α z.norm.toNat * (if IsCompPairK k δ_ang w z then (2 * (2 ^ k : ℝ)) / Real.sqrt ((w * z).im : ℝ) else 0) := by
      dsimp only [G, fiSmoothInnerSumK]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      split_ifs <;> ring
    have hF2 : F ^ 2 = ∑ zz ∈ gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁,
        α zz.1.norm.toNat * α zz.2.norm.toNat *
          (if IsFIPairK k δ_ang w zz.1 ∧ IsFIPairK k δ_ang w zz.2 then (1 : ℝ) else 0) := by
      rw [sq, hF, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl (fun zz _ => ?_)
      split_ifs <;> simp_all <;> ring
    have hFG : F * G = ∑ zz ∈ gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁,
        α zz.1.norm.toNat * α zz.2.norm.toNat *
          (if IsFIPairK k δ_ang w zz.1 ∧ IsCompPairK k δ_ang w zz.2 then
            (2 * (2 ^ k : ℝ)) / Real.sqrt ((w * zz.2).im : ℝ) else 0) := by
      rw [hF, hG, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl (fun zz _ => ?_)
      split_ifs <;> simp_all <;> ring
    have hG2 : G ^ 2 = ∑ zz ∈ gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁,
        α zz.1.norm.toNat * α zz.2.norm.toNat *
          (if IsCompPairK k δ_ang w zz.1 ∧ IsCompPairK k δ_ang w zz.2 then
            (4 * (4 ^ k : ℝ)) / Real.sqrt (((w * zz.1).im : ℝ) * ((w * zz.2).im : ℝ)) else 0) := by
      rw [sq, hG, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl (fun zz _ => ?_)
      by_cases h1 : IsCompPairK k δ_ang w zz.1 <;> by_cases h2 : IsCompPairK k δ_ang w zz.2
      · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]
        have him1 : (0 : ℝ) ≤ ((w * zz.1).im : ℝ) := by exact_mod_cast le_of_lt h1.1.2.2.1
        rw [Real.sqrt_mul him1]
        have h4k : (4 ^ k : ℝ) = (2 ^ k : ℝ) * (2 ^ k : ℝ) := by
          rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
        rw [h4k]; ring
      · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2)]; ring
      · rw [if_neg h1, if_pos h2, if_neg (fun h => h1 h.1)]; ring
      · rw [if_neg h1, if_neg h2, if_neg (fun h => h1 h.1)]; ring
    have hexp : (F - G) ^ 2 = F ^ 2 - 2 * (F * G) + G ^ 2 := by ring
    rw [hexp, hF2, hFG, hG2, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun zz _ => by ring)
  simp_rw [hpoint, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun zz _ => ?_)
  unfold radPairS2 radPairS1 radPairS0
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun w _ => by ring)

/-! ### Section 3: Elementary Square-Root Count `#{x : ZMod m | x^2 = u} ≤ 2 * τ(m)` -/

/-- For an odd prime power `p^e` (`e ≥ 1`) and any unit `u`, `x^2 = u` has at most `2` solutions. -/
private lemma card_sq_eq_unit_odd_prime_pow {p e : ℕ} (hp : p.Prime) (hodd : Odd p) (he : 1 ≤ e)
    [NeZero (p ^ e)] (u : (ZMod (p ^ e))ˣ) :
    (Finset.univ.filter (fun x : ZMod (p ^ e) => x * x = (u : ZMod (p ^ e)))).card ≤ 2 := by
  set S := Finset.univ.filter (fun x : ZMod (p ^ e) => x * x = (u : ZMod (p ^ e)))
  by_cases hemp : S = ∅
  · rw [hemp, Finset.card_empty]; norm_num
  obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
  have hx0_sq : x₀ * x₀ = (u : ZMod (p ^ e)) := (Finset.mem_filter.mp hx₀).2
  have hsub : S ⊆ ({x₀, -x₀} : Finset (ZMod (p ^ e))) := by
    intro y hy
    have hy_sq : y * y = (u : ZMod (p ^ e)) := (Finset.mem_filter.mp hy).2
    have hdiff : (y - x₀) * (y + x₀) = 0 := by
      have : (y - x₀) * (y + x₀) = y * y - x₀ * x₀ := by ring
      rw [this, hy_sq, hx0_sq, sub_self]
    have hdvd_prod : ((p ^ e : ℕ) : ℤ) ∣ (((y - x₀).val : ℤ) * ((y + x₀).val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simpa using hdiff
    have hnat_prod : p ^ e ∣ (y - x₀).val * (y + x₀).val := by exact_mod_cast hdvd_prod
    have hnot_both : ¬ (p ∣ (y - x₀).val ∧ p ∣ (y + x₀).val) := by
      rintro ⟨h1, h2⟩
      have hdvd1 : p ∣ p ^ e := dvd_pow_self p (by omega : e ≠ 0)
      have hcast1 : ZMod.castHom hdvd1 (ZMod p) (y - x₀) = 0 := (p_dvd_zmod_val_iff he _).mp h1
      have hcast2 : ZMod.castHom hdvd1 (ZMod p) (y + x₀) = 0 := (p_dvd_zmod_val_iff he _).mp h2
      have h2x0 : ZMod.castHom hdvd1 (ZMod p) (2 * x₀) = 0 := by
        have : (2 : ZMod (p ^ e)) * x₀ = (y + x₀) - (y - x₀) := by ring
        rw [this, map_sub, hcast2, hcast1, sub_self]
      have : Fact p.Prime := ⟨hp⟩
      rw [map_mul, map_ofNat] at h2x0
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h20
        have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
        have h2p : 2 ≤ p := hp.two_le
        rcases hodd with ⟨k, rfl⟩
        have := Nat.le_of_dvd (by norm_num) hp2; omega
      have hx0_0 : ZMod.castHom hdvd1 (ZMod p) x₀ = 0 := (mul_eq_zero.mp h2x0).resolve_left h2ne
      have hu0 : ZMod.castHom hdvd1 (ZMod p) (u : ZMod (p ^ e)) = 0 := by
        rw [← hx0_sq, map_mul, hx0_0, zero_mul]
      have h10 := congrArg (ZMod.castHom hdvd1 (ZMod p)) u.mul_inv
      rw [map_mul, map_one, hu0, zero_mul] at h10
      exact zero_ne_one h10
    have hor : p ^ e ∣ (y - x₀).val ∨ p ^ e ∣ (y + x₀).val := by
      by_cases h1 : p ∣ (y - x₀).val
      · have h2 : ¬ p ∣ (y + x₀).val := fun h => hnot_both ⟨h1, h⟩
        have hcop : Nat.Coprime (p ^ e) (y + x₀).val :=
          (hp.coprime_iff_not_dvd.mpr h2).pow_left e
        exact Or.inl (hcop.dvd_of_dvd_mul_right hnat_prod)
      · have hcop : Nat.Coprime (p ^ e) (y - x₀).val :=
          (hp.coprime_iff_not_dvd.mpr h1).pow_left e
        exact Or.inr (hcop.dvd_of_dvd_mul_left hnat_prod)
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases hor with h1 | h2
    · left
      have h0 : ((y - x₀).val : ZMod (p ^ e)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h1
      rw [ZMod.natCast_zmod_val] at h0
      exact sub_eq_zero.mp h0
    · right
      have h0 : ((y + x₀).val : ZMod (p ^ e)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h2
      rw [ZMod.natCast_zmod_val] at h0
      exact eq_neg_of_add_eq_zero_left h0
  exact (Finset.card_le_card hsub).trans (Finset.card_le_two)

/-- For any power of `2` (`2^e`, `e ≥ 1`) and any unit `u`, `x^2 = u` has at most `4` solutions. -/
private lemma card_sq_eq_unit_two_pow {e : ℕ} (he : 1 ≤ e) [NeZero (2 ^ e)]
    (u : (ZMod (2 ^ e))ˣ) :
    (Finset.univ.filter (fun x : ZMod (2 ^ e) => x * x = (u : ZMod (2 ^ e)))).card ≤ 4 := by
  set S := Finset.univ.filter (fun x : ZMod (2 ^ e) => x * x = (u : ZMod (2 ^ e)))
  by_cases hemp : S = ∅
  · rw [hemp, Finset.card_empty]; norm_num
  obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
  have hx0_sq : x₀ * x₀ = (u : ZMod (2 ^ e)) := (Finset.mem_filter.mp hx₀).2
  have hhalf : 2 ^ (e - 1) + 2 ^ (e - 1) = 2 ^ e := by
    have : 2 ^ e = 2 * 2 ^ (e - 1) := by conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ']
    omega
  set h : ZMod (2 ^ e) := ((2 ^ (e - 1) : ℕ) : ZMod (2 ^ e))
  have hsub : S ⊆ ({x₀, x₀ + h, -x₀, -x₀ + h} : Finset (ZMod (2 ^ e))) := by
    intro y hy
    have hy_sq : y * y = (u : ZMod (2 ^ e)) := (Finset.mem_filter.mp hy).2
    have hdiff : (y - x₀) * (y + x₀) = 0 := by
      have : (y - x₀) * (y + x₀) = y * y - x₀ * x₀ := by ring
      rw [this, hy_sq, hx0_sq, sub_self]
    have hnat_prod : 2 ^ e ∣ (y - x₀).val * (y + x₀).val := by
      have hZ : ((2 ^ e : ℕ) : ℤ) ∣ (((y - x₀).val : ℤ) * ((y + x₀).val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; simpa using hdiff
      exact_mod_cast hZ
    -- Either `2^(e-1) ∣ (y - x₀).val` or `2^(e-1) ∣ (y + x₀).val`!
    have hor : 2 ^ (e - 1) ∣ (y - x₀).val ∨ 2 ^ (e - 1) ∣ (y + x₀).val := by
      by_cases he1 : e = 1
      · subst he1; left; norm_num
      have he2 : 2 ≤ e := by omega
      have h4dvd : 4 ∣ 2 ^ e := by
        have : 2 ^ e = 4 * 2 ^ (e - 2) := by
          have hk : e = 2 + (e - 2) := by omega
          conv_lhs => rw [hk, pow_add]; norm_num
        exact ⟨2 ^ (e - 2), this⟩
      -- Note `x₀` is odd (since `x₀^2 = u` is a unit), so `2 ∣ x₀.val` is false.
      have hx0_odd : ¬ 2 ∣ x₀.val := by
        intro h2x
        have hdvd1 : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega : e ≠ 0)
        have hx0_0 : ZMod.castHom hdvd1 (ZMod 2) x₀ = 0 := (p_dvd_zmod_val_iff he _).mp h2x
        have hu0 : ZMod.castHom hdvd1 (ZMod 2) (u : ZMod (2 ^ e)) = 0 := by
          rw [← hx0_sq, map_mul, hx0_0, zero_mul]
        have h10 := congrArg (ZMod.castHom hdvd1 (ZMod 2)) u.mul_inv
        rw [map_mul, map_one, hu0, zero_mul] at h10
        exact zero_ne_one h10
      -- Therefore `¬ (4 ∣ (y - x₀).val ∧ 4 ∣ (y + x₀).val)` (else `4 ∣ 2 * x₀`, so `2 ∣ x₀`)!
      have hnot4 : ¬ (4 ∣ (y - x₀).val ∧ 4 ∣ (y + x₀).val) := by
        rintro ⟨h1, h2⟩
        have hcast1 : ZMod.castHom h4dvd (ZMod 4) (y - x₀) = 0 := by
          have : ((y - x₀).val : ZMod 4) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h1
          calc ZMod.castHom h4dvd (ZMod 4) (y - x₀)
              = ZMod.castHom h4dvd (ZMod 4) ((y - x₀).val : ZMod (2 ^ e)) := by rw [ZMod.natCast_zmod_val]
            _ = ((y - x₀).val : ZMod 4) := map_natCast _ _
            _ = 0 := this
        have hcast2 : ZMod.castHom h4dvd (ZMod 4) (y + x₀) = 0 := by
          have : ((y + x₀).val : ZMod 4) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h2
          calc ZMod.castHom h4dvd (ZMod 4) (y + x₀)
              = ZMod.castHom h4dvd (ZMod 4) ((y + x₀).val : ZMod (2 ^ e)) := by rw [ZMod.natCast_zmod_val]
            _ = ((y + x₀).val : ZMod 4) := map_natCast _ _
            _ = 0 := this
        have h2x0 : ZMod.castHom h4dvd (ZMod 4) (2 * x₀) = 0 := by
          have : (2 : ZMod (2 ^ e)) * x₀ = (y + x₀) - (y - x₀) := by ring
          rw [this, map_sub, hcast2, hcast1, sub_self]
        have hval4 : ((2 * x₀.val : ℕ) : ZMod 4) = 0 := by
          have h1' : ZMod.castHom h4dvd (ZMod 4) ((2 * x₀.val : ℕ) : ZMod (2 ^ e)) = 0 := by
            simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using h2x0
          rwa [map_natCast] at h1'
        have h4mul : 4 ∣ 2 * x₀.val := (ZMod.natCast_eq_zero_iff _ _).mp hval4
        rcases h4mul with ⟨k, hk⟩
        exact hx0_odd ⟨k, by omega⟩
      -- If `¬ 4 ∣ a` and `2^e ∣ a * b`, then `2^(e-1) ∣ b`!
      have hdiv_step : ∀ a b : ℕ, ¬ 4 ∣ a → 2 ^ e ∣ a * b → 2 ^ (e - 1) ∣ b := by
        intro a b hna hprod
        have h2pow_eq : 2 ^ e = 2 * 2 ^ (e - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ']
        by_cases h2a : 2 ∣ a
        · rcases h2a with ⟨a', rfl⟩
          have ha'_odd : ¬ 2 ∣ a' := fun ⟨k, hk⟩ => hna ⟨k, by rw [hk]; ring⟩
          rw [h2pow_eq, mul_assoc] at hprod
          have hred : 2 ^ (e - 1) ∣ a' * b := Nat.dvd_of_mul_dvd_mul_left (by norm_num) hprod
          have hcop : Nat.Coprime (2 ^ (e - 1)) a' :=
            (Nat.prime_two.coprime_iff_not_dvd.mpr ha'_odd).pow_left (e - 1)
          exact hcop.dvd_of_dvd_mul_left hred
        · have hcop : Nat.Coprime (2 ^ e) a :=
            (Nat.prime_two.coprime_iff_not_dvd.mpr h2a).pow_left e
          have hbe : 2 ^ e ∣ b := hcop.dvd_of_dvd_mul_left hprod
          exact dvd_trans (pow_dvd_pow 2 (Nat.sub_le e 1)) hbe
      by_cases h4_1 : 4 ∣ (y - x₀).val
      · exact Or.inl (hdiv_step (y + x₀).val (y - x₀).val (fun h => hnot4 ⟨h4_1, h⟩) (by rwa [mul_comm]))
      · exact Or.inr (hdiv_step (y - x₀).val (y + x₀).val h4_1 hnat_prod)
    have hval_cases : ∀ z : ZMod (2 ^ e), 2 ^ (e - 1) ∣ z.val → z = 0 ∨ z = h := by
      intro z ⟨k, hk⟩
      have hlt : z.val < 2 ^ e := z.val_lt
      have hk_lt : k < 2 := by nlinarith
      interval_cases k
      · left
        rw [← ZMod.natCast_zmod_val z, hk, mul_zero, Nat.cast_zero]
      · right
        rw [← ZMod.natCast_zmod_val z, hk, mul_one]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hor with h1 | h2
    · rcases hval_cases (y - x₀) h1 with h0 | hh
      · exact Or.inl (sub_eq_zero.mp h0)
      · exact Or.inr (Or.inl (eq_add_of_sub_eq' hh))
    · rcases hval_cases (y + x₀) h2 with h0 | hh
      · exact Or.inr (Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h0)))
      · exact Or.inr (Or.inr (Or.inr (by
          have : y = -x₀ + (y + x₀) := by ring
          rw [this, hh])))
  have hcard4 : ({x₀, x₀ + h, -x₀, -x₀ + h} : Finset (ZMod (2 ^ e))).card ≤ 4 := by
    calc ({x₀, x₀ + h, -x₀, -x₀ + h} : Finset (ZMod (2 ^ e))).card
        ≤ ({x₀ + h, -x₀, -x₀ + h} : Finset (ZMod (2 ^ e))).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({-x₀, -x₀ + h} : Finset (ZMod (2 ^ e))).card + 1 + 1 := by
          gcongr; exact Finset.card_insert_le _ _
      _ ≤ 2 + 1 + 1 := by gcongr; exact Finset.card_le_two
      _ = 4 := by norm_num
  exact (Finset.card_le_card hsub).trans hcard4

/-- **Elementary Universal Square-Root Count Bound**:
For every `m ≥ 1` and every unit `u : (ZMod m)ˣ`,
`#{x : ZMod m | x * x = u} ≤ 2 * m.divisors.card`. -/
theorem card_sq_eq_unit_zmod_le :
    ∀ (m : ℕ), 1 ≤ m → ∀ [NeZero m] (u : (ZMod m)ˣ),
      (Finset.univ.filter (fun x : ZMod m => x * x = (u : ZMod m))).card ≤
        2 * m.divisors.card := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm _ u
    by_cases hm1 : m = 1
    · subst hm1
      have hle : (Finset.univ.filter (fun x : ZMod 1 => x * x = (u : ZMod 1))).card ≤ 1 := by
        calc _ ≤ (Finset.univ : Finset (ZMod 1)).card := Finset.card_filter_le _ _
          _ = 1 := by simp
      have hd1 : (1 : ℕ).divisors.card = 1 := by norm_num
      omega
    -- Peel off a prime power `p^e ∥ m` (using `p = m.minFac`, `e = m.factorization p`)!
    have hm_gt1 : 1 < m := by omega
    set p : ℕ := m.minFac
    have hp : p.Prime := Nat.minFac_prime hm1
    set e : ℕ := m.factorization p
    have he : 1 ≤ e := by
      have hpd : p ∣ m := Nat.minFac_dvd m
      exact Nat.pos_of_ne_zero ((Nat.Prime.dvd_iff_one_le_factorization hp (by omega)).mp hpd |> Nat.pos_iff_ne_zero.mp)
    have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
    set m' : ℕ := m / p ^ e
    have hm_eq : m = p ^ e * m' := (Nat.mul_div_cancel' hpe_dvd).symm
    have hcop : Nat.Coprime (p ^ e) m' := by
      have hnp : ¬ p ∣ m' := Nat.not_dvd_ordCompl hp (by omega)
      exact (hp.coprime_iff_not_dvd.mpr hnp).pow_left e
    have hm'_pos : 1 ≤ m' := by
      by_contra h0
      have hm'0 : m' = 0 := Nat.lt_one_iff.mp (lt_of_not_ge h0)
      rw [hm'0, mul_zero] at hm_eq; omega
    haveI : NeZero (p ^ e) := ⟨(pow_pos hp.pos e).ne'⟩
    haveI : NeZero m' := ⟨by omega⟩
    -- CRT isomorphism `ZMod m ≃+* ZMod (p^e) × ZMod m'`.
    let eCRT : ZMod m ≃+* ZMod (p ^ e) × ZMod m' :=
      (ZMod.ringEquivCongr hm_eq).trans (ZMod.chineseRemainder hcop)
    set u₁ : (ZMod (p ^ e))ˣ := Units.map (RingHom.fst (ZMod (p ^ e)) (ZMod m') |>.comp eCRT.toRingHom).toMonoidHom u
    set u₂ : (ZMod m')ˣ := Units.map (RingHom.snd (ZMod (p ^ e)) (ZMod m') |>.comp eCRT.toRingHom).toMonoidHom u
    have hbij : (Finset.univ.filter (fun x : ZMod m => x * x = (u : ZMod m))).card =
        (Finset.univ.filter (fun x : ZMod (p ^ e) => x * x = (u₁ : ZMod (p ^ e)))).card *
        (Finset.univ.filter (fun y : ZMod m' => y * y = (u₂ : ZMod m'))).card := by
      rw [← Finset.card_product]
      refine Finset.card_bij (fun x _ => eCRT x) ?_ ?_ ?_
      · intro x hx
        have hsq : x * x = (u : ZMod m) := (Finset.mem_filter.mp hx).2
        have hmap := congrArg eCRT hsq
        rw [map_mul] at hmap
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, congrArg Prod.fst hmap⟩, ⟨Finset.mem_univ _, congrArg Prod.snd hmap⟩⟩
      · intro x₁ _ x₂ _ h; exact eCRT.injective h
      · intro ab hab
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hab
        refine ⟨eCRT.symm ab, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eCRT.apply_symm_apply ab⟩
        apply eCRT.injective
        rw [map_mul, eCRT.apply_symm_apply ab]
        exact Prod.ext hab.1.2 hab.2.2
    rw [hbij]
    have hdiv_mul : m.divisors.card = (p ^ e).divisors.card * m'.divisors.card := by
      rw [hm_eq]; exact hcop.card_divisors_mul
    have hpe_div : (p ^ e).divisors.card = e + 1 := by
      rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
    by_cases hm'1 : m' = 1
    · -- `m = p^e` is a prime power!
      have hcard2 : (Finset.univ.filter (fun y : ZMod m' => y * y = (u₂ : ZMod m'))).card ≤ 1 := by
        calc _ ≤ (Finset.univ : Finset (ZMod m')).card := Finset.card_filter_le _ _
          _ = m' := ZMod.card m'
          _ = 1 := hm'1
      have hcard1 : (Finset.univ.filter (fun x : ZMod (p ^ e) => x * x = (u₁ : ZMod (p ^ e)))).card ≤
          2 * (e + 1) := by
        rcases hp.eq_two_or_odd with hp2 | hodd_mod
        · have hpe2 : p ^ e = 2 ^ e := by rw [hp2]
          haveI : NeZero (2 ^ e) := ⟨(pow_pos (by norm_num : 0 < 2) e).ne'⟩
          let e2 : ZMod (p ^ e) ≃+* ZMod (2 ^ e) := ZMod.ringEquivCongr hpe2
          set u2 : (ZMod (2 ^ e))ˣ := Units.map e2.toRingHom.toMonoidHom u₁
          have hbij2 : (Finset.univ.filter (fun x : ZMod (p ^ e) => x * x = (u₁ : ZMod (p ^ e)))).card =
              (Finset.univ.filter (fun x : ZMod (2 ^ e) => x * x = (u2 : ZMod (2 ^ e)))).card := by
            refine Finset.card_bij (fun x _ => e2 x) ?_ ?_ ?_
            · intro x hx
              rw [Finset.mem_filter] at hx ⊢
              exact ⟨Finset.mem_univ _, by rw [← map_mul, hx.2]; rfl⟩
            · intro x₁ _ x₂ _ h; exact e2.injective h
            · intro y hy
              rw [Finset.mem_filter] at hy
              refine ⟨e2.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e2.apply_symm_apply y⟩
              apply e2.injective; rw [map_mul, e2.apply_symm_apply y]; exact hy.2
          rw [hbij2]
          exact (card_sq_eq_unit_two_pow he u2).trans (by omega)
        · have hodd : Odd p := Nat.odd_iff.mpr hodd_mod
          exact (card_sq_eq_unit_odd_prime_pow hp hodd he u₁).trans (by omega)
      have hdiv_m : m.divisors.card = e + 1 := by
        rw [hdiv_mul, hpe_div, hm'1]; norm_num
      rw [hdiv_m]
      calc _ ≤ (2 * (e + 1)) * 1 := Nat.mul_le_mul hcard1 hcard2
        _ = 2 * (e + 1) := mul_one _
    · -- `m' > 1`, so `p` is the SMALLEST prime factor of `m`!
      -- If `p = 2`: `m'` is odd, so `p = 2` contributes `≤ 4 = 2 * 2 ≤ 2 * (e + 1)` and we need
      -- `card(m') ≤ m'.divisors.card`!
      -- Instead, peel off an ODD prime factor of `m` whenever one exists!
      -- Check: since `p = m.minFac`, if `m'` has an odd prime factor `q`, we have `q ∣ m` and `q` odd!
      have hrec : (Finset.univ.filter (fun y : ZMod m' => y * y = (u₂ : ZMod m'))).card ≤
          2 * m'.divisors.card := by
        have hm'_lt : m' < m := by
          have hpe_gt1 : 1 < p ^ e := Nat.one_lt_pow (by omega) hp.one_lt
          calc m' = 1 * m' := (one_mul m').symm
            _ < p ^ e * m' := Nat.mul_lt_mul_of_pos_right hpe_gt1 (by omega)
            _ = m := hm_eq.symm
        exact ih m' hm'_lt hm'_pos u₂
      rcases hp.eq_two_or_odd with hp2 | hodd_mod
      · -- `p = 2` and `m' > 1` is ODD! Better: peel off `q = m'.minFac` (which is ODD!) from `m` directly!
        set q : ℕ := m'.minFac
        have hq : q.Prime := Nat.minFac_prime hm'1
        have hq_odd : Odd q := by
          rcases hq.eq_two_or_odd with hq2 | hqodd
          · exfalso
            have h2m' : 2 ∣ m' := hq2 ▸ Nat.minFac_dvd m'
            have h2pe : 2 ∣ p ^ e := by rw [hp2]; exact dvd_pow_self 2 (by omega : e ≠ 0)
            have h2g : 2 ∣ Nat.gcd (p ^ e) m' := Nat.dvd_gcd h2pe h2m'
            rw [hcop.gcd_eq_one] at h2g; omega
          · exact Nat.odd_iff.mpr hqodd
        set f : ℕ := m.factorization q
        have hq_dvd_m : q ∣ m := dvd_trans (Nat.minFac_dvd m') (hm_eq ▸ dvd_mul_left m' (p ^ e))
        have hf : 1 ≤ f := Nat.pos_of_ne_zero ((Nat.Prime.dvd_iff_one_le_factorization hq (by omega)).mp hq_dvd_m |> Nat.pos_iff_ne_zero.mp)
        have hqf_dvd : q ^ f ∣ m := Nat.ordProj_dvd m q
        set m'' : ℕ := m / q ^ f
        have hm_eq2 : m = q ^ f * m'' := (Nat.mul_div_cancel' hqf_dvd).symm
        have hcop2 : Nat.Coprime (q ^ f) m'' :=
          (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hq (by omega))).pow_left f
        have hm''_pos : 1 ≤ m'' := by
          by_contra h0
          have hm''0 : m'' = 0 := Nat.lt_one_iff.mp (lt_of_not_ge h0)
          rw [hm''0, mul_zero] at hm_eq2; omega
        have hm''_lt : m'' < m := by
          have hqf_gt1 : 1 < q ^ f := Nat.one_lt_pow (by omega) hq.one_lt
          calc m'' = 1 * m'' := (one_mul m'').symm
            _ < q ^ f * m'' := Nat.mul_lt_mul_of_pos_right hqf_gt1 (by omega)
            _ = m := hm_eq2.symm
        haveI : NeZero (q ^ f) := ⟨(pow_pos hq.pos f).ne'⟩
        haveI : NeZero m'' := ⟨by omega⟩
        let eCRT2 : ZMod m ≃+* ZMod (q ^ f) × ZMod m'' :=
          (ZMod.ringEquivCongr hm_eq2).trans (ZMod.chineseRemainder hcop2)
        set v₁ : (ZMod (q ^ f))ˣ := Units.map (RingHom.fst (ZMod (q ^ f)) (ZMod m'') |>.comp eCRT2.toRingHom).toMonoidHom u
        set v₂ : (ZMod m'')ˣ := Units.map (RingHom.snd (ZMod (q ^ f)) (ZMod m'') |>.comp eCRT2.toRingHom).toMonoidHom u
        have hbij2 : (Finset.univ.filter (fun x : ZMod m => x * x = (u : ZMod m))).card =
            (Finset.univ.filter (fun x : ZMod (q ^ f) => x * x = (v₁ : ZMod (q ^ f)))).card *
            (Finset.univ.filter (fun y : ZMod m'' => y * y = (v₂ : ZMod m''))).card := by
          rw [← Finset.card_product]
          refine Finset.card_bij (fun x _ => eCRT2 x) ?_ ?_ ?_
          · intro x hx
            have hsq : x * x = (u : ZMod m) := (Finset.mem_filter.mp hx).2
            have hmap := congrArg eCRT2 hsq
            rw [map_mul] at hmap
            rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
            exact ⟨⟨Finset.mem_univ _, congrArg Prod.fst hmap⟩, ⟨Finset.mem_univ _, congrArg Prod.snd hmap⟩⟩
          · intro x₁ _ x₂ _ h; exact eCRT2.injective h
          · intro ab hab
            rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hab
            refine ⟨eCRT2.symm ab, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eCRT2.apply_symm_apply ab⟩
            apply eCRT2.injective
            rw [map_mul, eCRT2.apply_symm_apply ab]
            exact Prod.ext hab.1.2 hab.2.2
        have hrec2 := ih m'' hm''_lt hm''_pos v₂
        have hq_bd := card_sq_eq_unit_odd_prime_pow hq hq_odd hf v₁
        have hdiv2 : m.divisors.card = (f + 1) * m''.divisors.card := by
          rw [hm_eq2, hcop2.card_divisors_mul, Nat.divisors_prime_pow hq, Finset.card_map, Finset.card_range]
        rw [← hbij, hbij2, hdiv2]
        calc _ ≤ 2 * (2 * m''.divisors.card) := Nat.mul_le_mul hq_bd hrec2
          _ ≤ (f + 1) * (2 * m''.divisors.card) := Nat.mul_le_mul_right _ (by omega)
          _ = 2 * ((f + 1) * m''.divisors.card) := by ring
      · -- `p` is ODD! So `card(p^e) ≤ 2 ≤ e + 1 = (p^e).divisors.card` and `card(m') ≤ 2 * m'.divisors.card`!
        have hodd : Odd p := Nat.odd_iff.mpr hodd_mod
        have hp_bd := card_sq_eq_unit_odd_prime_pow hp hodd he u₁
        rw [hdiv_mul, hpe_div]
        calc _ ≤ 2 * (2 * m'.divisors.card) := Nat.mul_le_mul hp_bd hrec
          _ ≤ (e + 1) * (2 * m'.divisors.card) := Nat.mul_le_mul_right _ (by omega)
          _ = 2 * ((e + 1) * m'.divisors.card) := by ring

/-- Count of integer solutions `x ∈ Finset.Icc a b` to `x^2 ≡ u (mod m)` for `gcd(u, m) = 1`:
at most `2 * m.divisors.card * ((b - a).toNat / m + 1)`. -/
lemma card_Icc_sq_congr_unit_le {m : ℕ} (hm : 1 ≤ m) {u : ℤ} (hcop : IsCoprime u (m : ℤ))
    (a b : ℤ) (hab : a ≤ b) :
    ((Finset.Icc a b).filter (fun x : ℤ => (m : ℤ) ∣ (x ^ 2 - u))).card ≤
      2 * m.divisors.card * ((b - a).toNat / m + 1) := by
  haveI : NeZero m := ⟨by omega⟩
  have hu_unit : IsUnit (u : ZMod m) := by
    rcases hcop with ⟨r, s, hrs⟩
    refine isUnit_iff_exists_inv.mpr ⟨(r : ZMod m), ?_⟩
    have h0 := congrArg (Int.cast (R := ZMod m)) hrs
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
      Int.cast_one] at h0
    rw [mul_comm]; simpa using h0
  rcases hu_unit with ⟨uu, huu⟩
  set R := Finset.univ.filter (fun r : ZMod m => r * r = (uu : ZMod m))
  have hR_le : R.card ≤ 2 * m.divisors.card := card_sq_eq_unit_zmod_le m hm uu
  -- Fiber `x ∈ Icc a b` by `(x : ZMod m) ∈ R`!
  set S := (Finset.Icc a b).filter (fun x : ℤ => (m : ℤ) ∣ (x ^ 2 - u))
  have hmaps : ∀ x ∈ S, (x : ZMod m) ∈ R := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h0 : ((x ^ 2 - u : ℤ) : ZMod m) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hx.2
    push_cast at h0
    rw [sq, ← huu] at h0
    exact sub_eq_zero.mp h0
  have hfiber_le : ∀ r ∈ R, (S.filter (fun x : ℤ => (x : ZMod m) = r)).card ≤
      (b - a).toNat / m + 1 := by
    intro r _
    set F := S.filter (fun x : ℤ => (x : ZMod m) = r)
    by_cases hemp : F = ∅
    · rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have hx0_mem : x₀ ∈ Finset.Icc a b := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₀).1).1
    have hx0_r : (x₀ : ZMod m) = r := (Finset.mem_filter.mp hx₀).2
    -- Map `x ∈ F` injectively to `((x - a).toNat / m) ∈ Finset.range ((b - a).toNat / m + 1)`!
    have hinj : Set.InjOn (fun x : ℤ => (x - a).toNat / m) (F : Set ℤ) := by
      intro x₁ hx₁ x₂ hx₂ hdiv
      have h1a : a ≤ x₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).1).1
      have h2a : a ≤ x₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).1).1).1
      have hmod : (m : ℤ) ∣ (x₁ - x₂) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [(Finset.mem_filter.mp hx₁).2, (Finset.mem_filter.mp hx₂).2, sub_self]
      have hrem : (x₁ - a).toNat % m = (x₂ - a).toNat % m := by
        have hsub : ((x₁ - a).toNat : ℤ) - ((x₂ - a).toNat : ℤ) = x₁ - x₂ := by
          rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; ring
        rw [← hsub] at hmod
        have hZ : (((x₁ - a).toNat : ℕ) : ZMod m) = (((x₂ - a).toNat : ℕ) : ZMod m) := by
          rw [← sub_eq_zero]
          have h0 : ((((x₁ - a).toNat : ℤ) - ((x₂ - a).toNat : ℤ) : ℤ) : ZMod m) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hmod
          push_cast at h0; exact h0
        exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hZ
      have hdiv' : (x₁ - a).toNat / m = (x₂ - a).toNat / m := hdiv
      have heq_nat : (x₁ - a).toNat = (x₂ - a).toNat := by
        have h1 := Nat.div_add_mod (x₁ - a).toNat m
        have h2 := Nat.div_add_mod (x₂ - a).toNat m
        rw [hdiv', hrem] at h1
        linarith
      have : x₁ - a = x₂ - a := by
        rw [← Int.toNat_of_nonneg (by omega : 0 ≤ x₁ - a),
            ← Int.toNat_of_nonneg (by omega : 0 ≤ x₂ - a), heq_nat]
      omega
    have hmap_sub : F.image (fun x : ℤ => (x - a).toNat / m) ⊆ Finset.range ((b - a).toNat / m + 1) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
      rw [Finset.mem_range]
      have hxb : x ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).2
      have hle : (x - a).toNat ≤ (b - a).toNat := Int.toNat_le_toNat (by omega)
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hle)
    calc F.card = (F.image (fun x : ℤ => (x - a).toNat / m)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range ((b - a).toNat / m + 1)).card := Finset.card_le_card hmap_sub
      _ = (b - a).toNat / m + 1 := Finset.card_range _
  calc S.card = ∑ r ∈ R, (S.filter (fun x : ℤ => (x : ZMod m) = r)).card :=
        (Finset.card_eq_sum_card_fiberwise hmaps)
    _ ≤ ∑ _r ∈ R, ((b - a).toNat / m + 1) := Finset.sum_le_sum hfiber_le
    _ = R.card * ((b - a).toNat / m + 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 * m.divisors.card * ((b - a).toNat / m + 1) := Nat.mul_le_mul_right _ hR_le

/-- Count of pairs `(b₁, b₂)` with `1 ≤ b₁ ≤ B`, `b₂ ∈ [a(b₁), a(b₁) + L]` satisfying
`c ∣ (b₂^2 - u * b₁^2)` for `gcd(u, c) = 1`: at most `6 * τ(c)^2 * (B * L / c + B)`. -/
theorem card_sq_pair_congr_in_band_le {c : ℕ} (hc : 1 ≤ c) {u : ℤ} (hcop : IsCoprime u (c : ℤ))
    (B L : ℕ) (a : ℕ → ℤ) :
    (∑ b₁ ∈ Finset.Icc 1 B,
      ((Finset.Icc (a b₁) (a b₁ + (L : ℤ))).filter
        (fun b₂ : ℤ => (c : ℤ) ∣ (b₂ ^ 2 - u * (b₁ : ℤ) ^ 2))).card : ℝ) ≤
      6 * ((c.divisors.card : ℝ) ^ 2) * (((B : ℝ) * (L : ℝ)) / (c : ℝ) + (B : ℝ)) := by
  -- Partition `b₁ ∈ Icc 1 B` by `g = Nat.gcd b₁ c ∈ c.divisors`!
  have hmaps : ∀ b₁ ∈ Finset.Icc 1 B, Nat.gcd b₁ c ∈ c.divisors := fun b₁ _ =>
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right b₁ c, by omega⟩
  have hpart : (∑ b₁ ∈ Finset.Icc 1 B,
      ((Finset.Icc (a b₁) (a b₁ + (L : ℤ))).filter
        (fun b₂ : ℤ => (c : ℤ) ∣ (b₂ ^ 2 - u * (b₁ : ℤ) ^ 2))).card) =
      ∑ g ∈ c.divisors, ∑ b₁ ∈ (Finset.Icc 1 B).filter (fun b₁ => Nat.gcd b₁ c = g),
        ((Finset.Icc (a b₁) (a b₁ + (L : ℤ))).filter
          (fun b₂ : ℤ => (c : ℤ) ∣ (b₂ ^ 2 - u * (b₁ : ℤ) ^ 2))).card :=
    (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  rw [← Nat.cast_sum, hpart, Nat.cast_sum]
  -- Bound each divisor `g ∈ c.divisors` by `6 * τ(c) * (B * L / c + B)`!
  have hdiv_bound : ∀ g ∈ c.divisors,
      ((∑ b₁ ∈ (Finset.Icc 1 B).filter (fun b₁ => Nat.gcd b₁ c = g),
        ((Finset.Icc (a b₁) (a b₁ + (L : ℤ))).filter
          (fun b₂ : ℤ => (c : ℤ) ∣ (b₂ ^ 2 - u * (b₁ : ℤ) ^ 2))).card : ℕ) : ℝ) ≤
      6 * (c.divisors.card : ℝ) * (((B : ℝ) * (L : ℝ)) / (c : ℝ) + (B : ℝ)) := by
    intro g hg
    have hgc : g ∣ c := (Nat.mem_divisors.mp hg).1
    have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos hgc (by omega)
    set d : ℕ := Nat.gcd (g ^ 2) c
    have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_right _ (by omega)
    have hdc : d ∣ c := Nat.gcd_dvd_right (g ^ 2) c
    have hdg2 : d ∣ g ^ 2 := Nat.gcd_dvd_left (g ^ 2) c
    set m : ℕ := c / d
    have hm_pos : 1 ≤ m := by
      have hmul := Nat.mul_div_cancel' hdc
      by_contra h0
      have hm0 : m = 0 := Nat.lt_one_iff.mp (lt_of_not_ge h0)
      have hdm0 : d * m = c := hmul
      rw [hm0, mul_zero] at hdm0; omega
    -- Define `g₂ = ∏_{p ∈ d.primeFactors} p ^ ((d.factorization p + 1) / 2)`:
    -- satisfies `d ∣ g₂ ^ 2`, `d ∣ g * g₂`, and `Nat.Coprime (g₂ ^ 2 / d) m`!
    set g₂ : ℕ := ∏ p ∈ d.primeFactors, p ^ ((d.factorization p + 1) / 2)
    have hg2_pos : 1 ≤ g₂ := Finset.one_le_prod' (fun p hp =>
      Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos)
    have hfact_g2 : ∀ p : ℕ, p.Prime → g₂.factorization p = (d.factorization p + 1) / 2 := by
      intro p hp
      have h1 : g₂.factorization p =
          ∑ q ∈ d.primeFactors, (q ^ ((d.factorization q + 1) / 2)).factorization p := by
        dsimp only [g₂]
        rw [Nat.factorization_prod (fun q hq => (pow_pos (Nat.prime_of_mem_primeFactors hq).pos _).ne')]
        simp
      rw [h1]
      by_cases hmem : p ∈ d.primeFactors
      · rw [Finset.sum_eq_single p]
        · rw [Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self, smul_eq_mul, mul_one]
        · intro q hq hne
          rw [Nat.factorization_pow, Finsupp.smul_apply,
              Nat.factorization_eq_zero_of_not_dvd (fun hd =>
                hne ((Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq)).mp hd).symm),
              smul_eq_mul, mul_zero]
        · intro h; exact absurd hmem h
      · have hd0 : d.factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (fun hd => hmem (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩))
        rw [hd0, Finset.sum_eq_zero]
        · norm_num
        · intro q hq
          have hne : q ≠ p := fun h => hmem (h ▸ hq)
          rw [Nat.factorization_pow, Finsupp.smul_apply,
              Nat.factorization_eq_zero_of_not_dvd (fun hd =>
                hne ((Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq)).mp hd).symm),
              smul_eq_mul, mul_zero]
    have hd_dvd_g2sq : d ∣ g₂ ^ 2 := by
      rw [← Nat.factorization_le_iff_dvd (by omega) (by positivity)]
      intro p
      by_cases hp : p.Prime
      · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hfact_g2 p hp]; omega
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    have hd_dvd_gg2 : d ∣ g * g₂ := by
      rw [← Nat.factorization_le_iff_dvd (by omega) (by positivity)]
      intro p
      by_cases hp : p.Prime
      · rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hfact_g2 p hp]
        have hle : d.factorization p ≤ (g ^ 2).factorization p :=
          (Nat.factorization_le_iff_dvd (by omega) (by positivity)).mpr hdg2 p
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hle
        omega
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    have hcop_g2d_m : Nat.Coprime (g₂ ^ 2 / d) m := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      set q := (Nat.gcd (g₂ ^ 2 / d) m).minFac
      have hq : q.Prime := Nat.minFac_prime hne
      have hq1 : q ∣ g₂ ^ 2 / d := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
      have hq2 : q ∣ m := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
      have hfm : 1 ≤ m.factorization q :=
        Nat.pos_of_ne_zero ((Nat.Prime.dvd_iff_one_le_factorization hq (by omega)).mp hq2 |> Nat.pos_iff_ne_zero.mp)
      have hfc : c.factorization q = d.factorization q + m.factorization q := by
        have hcm : c = d * m := (Nat.mul_div_cancel' hdc).symm
        conv_lhs => rw [hcm]
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
      have hfd_eq : d.factorization q = min (2 * g.factorization q) (c.factorization q) := by
        dsimp only [d]
        rw [Nat.factorization_gcd (by positivity) (by omega), Finsupp.inf_apply,
            Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      have hfd_even : d.factorization q = 2 * g.factorization q := by omega
      have hfg2 : (g₂ ^ 2 / d).factorization q = 0 := by
        rw [Nat.factorization_div hd_dvd_g2sq, Finsupp.tsub_apply,
            Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hfact_g2 q hq, hfd_even]
        omega
      have hfg2_pos : 1 ≤ (g₂ ^ 2 / d).factorization q :=
        Nat.pos_of_ne_zero ((Nat.Prime.dvd_iff_one_le_factorization hq
          (Nat.div_pos (Nat.le_of_dvd (by positivity) hd_dvd_g2sq) (by omega)).ne').mp hq1 |> Nat.pos_iff_ne_zero.mp)
      omega
    have hg2_dvd_b2 : ∀ b₂ : ℤ, (d : ℤ) ∣ b₂ ^ 2 → (g₂ : ℤ) ∣ b₂ := by
      intro b₂ hb₂
      have hnat : d ∣ b₂.natAbs ^ 2 := by
        have : (d : ℤ) ∣ (b₂.natAbs : ℤ) ^ 2 := by simpa [Int.natAbs_sq] using hb₂
        exact_mod_cast this
      have hg2_nat : g₂ ∣ b₂.natAbs := by
        by_cases h0 : b₂.natAbs = 0
        · rw [h0]; exact dvd_zero _
        rw [← Nat.factorization_le_iff_dvd (by omega) h0]
        intro p
        by_cases hp : p.Prime
        · rw [hfact_g2 p hp]
          have hle := (Nat.factorization_le_iff_dvd (by omega) (pow_ne_zero 2 h0)).mpr hnat p
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hle
          omega
        · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
      have : (g₂ : ℤ) ∣ (b₂.natAbs : ℤ) := by exact_mod_cast hg2_nat
      exact Int.dvd_natAbs.mp this
    have hm_div_le : m.divisors.card ≤ c.divisors.card :=
      Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) (Nat.div_dvd_of_dvd hdc))
    have hb1_card : ∀ b₁ ∈ (Finset.Icc 1 B).filter (fun b₁ => Nat.gcd b₁ c = g),
        (((Finset.Icc (a b₁) (a b₁ + (L : ℤ))).filter
          (fun b₂ : ℤ => (c : ℤ) ∣ (b₂ ^ 2 - u * (b₁ : ℤ) ^ 2))).card : ℝ) ≤
        6 * (c.divisors.card : ℝ) * ((L : ℝ) / ((g₂ : ℝ) * (m : ℝ)) + 1) := by
      intro b₁ hb₁
      have hgcd_eq : Nat.gcd b₁ c = g := (Finset.mem_filter.mp hb₁).2
      have hgb1 : g ∣ b₁ := hgcd_eq ▸ Nat.gcd_dvd_left b₁ c
      set b₁' : ℕ := b₁ / g
      have hb1_eq : b₁ = g * b₁' := (Nat.mul_div_cancel' hgb1).symm
      have hcop_b1'_m : Nat.Coprime b₁' m := by
        have hcop_cg : Nat.Coprime b₁' (c / g) := by
          have := Nat.coprime_div_gcd_div_gcd (by omega : 0 < Nat.gcd b₁ c)
          simpa [hgcd_eq, b₁'] using this
        have hmdvd : m ∣ c / g := by
          have hgd : g ∣ d := Nat.dvd_gcd (dvd_pow_self g (by norm_num)) hgc
          rcases hgd with ⟨t, ht⟩
          refine ⟨t, ?_⟩
          have h1 : g * (c / g) = g * (m * t) := by
            calc g * (c / g) = c := Nat.mul_div_cancel' hgc
              _ = d * m := (Nat.mul_div_cancel' hdc).symm
              _ = g * (m * t) := by rw [ht]; ring
          exact Nat.eq_of_mul_eq_mul_left (by omega) h1
        exact hcop_cg.coprime_dvd_right hmdvd
      have hcop_g2_m : Nat.Coprime (g ^ 2 / d) m := by
        have := Nat.coprime_div_gcd_div_gcd (m := g ^ 2) (n := c) (by omega : 0 < d)
        simpa [d, m] using this
      have hcop_g2d_Z : IsCoprime ((g₂ ^ 2 / d : ℕ) : ℤ) (m : ℤ) := by
        exact_mod_cast hcop_g2d_m
      rcases hcop_g2d_Z with ⟨invG, sG, hinvG⟩
      set u_eff : ℤ := invG * u * ((g ^ 2 / d : ℕ) : ℤ) * (b₁' : ℤ) ^ 2
      have hcop_ueff : IsCoprime u_eff (m : ℤ) := by
        have hinv_cop : IsCoprime invG (m : ℤ) := ⟨((g₂ ^ 2 / d : ℕ) : ℤ), sG, by linarith⟩
        have hu_m : IsCoprime u (m : ℤ) := by
          rcases hcop with ⟨r, s, hrs⟩
          have hcm : (c : ℤ) = (d : ℤ) * (m : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' hdc).symm
          exact ⟨r, s * (d : ℤ), by rw [hcm] at hrs; linarith⟩
        have hg2d_cop : IsCoprime ((g ^ 2 / d : ℕ) : ℤ) (m : ℤ) := by exact_mod_cast hcop_g2_m
        have hb1'_cop : IsCoprime ((b₁' : ℤ) ^ 2) (m : ℤ) :=
          (show IsCoprime (b₁' : ℤ) (m : ℤ) by exact_mod_cast hcop_b1'_m).pow_left
        exact ((hinv_cop.mul_left hu_m).mul_left hg2d_cop).mul_left hb1'_cop
      set A₀ : ℤ := a b₁ / (g₂ : ℤ)
      set B₀ : ℤ := (a b₁ + (L : ℤ)) / (g₂ : ℤ)
      have hAB : A₀ ≤ B₀ :=
        Int.ediv_le_ediv (by exact_mod_cast (by omega : 0 < g₂)) (by omega)
      set S2 := (Finset.Icc (a b₁) (a b₁ + (L : ℤ))).filter
        (fun b₂ : ℤ => (c : ℤ) ∣ (b₂ ^ 2 - u * (b₁ : ℤ) ^ 2))
      set T2 := (Finset.Icc A₀ B₀).filter (fun t : ℤ => (m : ℤ) ∣ (t ^ 2 - u_eff))
      have hinj_t : S2.card ≤ T2.card := by
        refine Finset.card_le_card_of_injOn (fun b₂ : ℤ => b₂ / (g₂ : ℤ)) ?_ ?_
        · intro b₂ hb₂
          rcases Finset.mem_filter.mp hb₂ with ⟨hmem, hcdvd⟩
          rcases Finset.mem_Icc.mp hmem with ⟨hlo, hhi⟩
          have hd_b2 : (d : ℤ) ∣ b₂ ^ 2 := by
            have h1 : (d : ℤ) ∣ b₂ ^ 2 - u * (b₁ : ℤ) ^ 2 :=
              dvd_trans (by exact_mod_cast hdc) hcdvd
            have h2 : (d : ℤ) ∣ u * (b₁ : ℤ) ^ 2 := by
              rw [hb1_eq, Nat.cast_mul, mul_pow]
              exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by exact_mod_cast hdg2) _) _
            have : b₂ ^ 2 = (b₂ ^ 2 - u * (b₁ : ℤ) ^ 2) + u * (b₁ : ℤ) ^ 2 := by ring
            rw [this]; exact dvd_add h1 h2
          have hg2_b2 : (g₂ : ℤ) ∣ b₂ := hg2_dvd_b2 b₂ hd_b2
          set t : ℤ := b₂ / (g₂ : ℤ)
          have hb2_eq : b₂ = (g₂ : ℤ) * t := (Int.mul_ediv_cancel' hg2_b2).symm
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨Int.ediv_le_ediv (by exact_mod_cast (by omega : 0 < g₂)) hlo,
            Int.ediv_le_ediv (by exact_mod_cast (by omega : 0 < g₂)) hhi⟩, ?_⟩
          have hdm : (c : ℤ) = (d : ℤ) * (m : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' hdc).symm
          have hg2_sq : ((g₂ : ℤ) ^ 2) = (d : ℤ) * ((g₂ ^ 2 / d : ℕ) : ℤ) := by
            exact_mod_cast (Nat.mul_div_cancel' hd_dvd_g2sq).symm
          have hg_sq : ((g : ℤ) ^ 2) = (d : ℤ) * ((g ^ 2 / d : ℕ) : ℤ) := by
            exact_mod_cast (Nat.mul_div_cancel' hdg2).symm
          have hrew : b₂ ^ 2 - u * (b₁ : ℤ) ^ 2 =
              (d : ℤ) * (((g₂ ^ 2 / d : ℕ) : ℤ) * t ^ 2 - u * ((g ^ 2 / d : ℕ) : ℤ) * (b₁' : ℤ) ^ 2) := by
            rw [hb2_eq, hb1_eq, Nat.cast_mul, mul_pow, mul_pow, hg2_sq, hg_sq]; ring
          rw [hdm, hrew] at hcdvd
          have hmdvd : (m : ℤ) ∣ (((g₂ ^ 2 / d : ℕ) : ℤ) * t ^ 2 - u * ((g ^ 2 / d : ℕ) : ℤ) * (b₁' : ℤ) ^ 2) :=
            (mul_dvd_mul_iff_left (by exact_mod_cast (by omega : d ≠ 0))).mp hcdvd
          have hmul_inv : (m : ℤ) ∣ (invG * (((g₂ ^ 2 / d : ℕ) : ℤ) * t ^ 2 -
              u * ((g ^ 2 / d : ℕ) : ℤ) * (b₁' : ℤ) ^ 2) + sG * (m : ℤ) * t ^ 2) :=
            dvd_add (dvd_mul_of_dvd_right hmdvd invG) ⟨sG * t ^ 2, by ring⟩
          have hid : invG * (((g₂ ^ 2 / d : ℕ) : ℤ) * t ^ 2 -
              u * ((g ^ 2 / d : ℕ) : ℤ) * (b₁' : ℤ) ^ 2) + sG * (m : ℤ) * t ^ 2 =
              (invG * ((g₂ ^ 2 / d : ℕ) : ℤ) + sG * (m : ℤ)) * t ^ 2 - u_eff := by
            dsimp only [u_eff]; ring
          rw [hid, hinvG, one_mul] at hmul_inv
          exact hmul_inv
        · intro x₁ hx₁ x₂ hx₂ heq
          have hx1_d : (g₂ : ℤ) ∣ x₁ := hg2_dvd_b2 x₁ (by
            have hcdvd := (Finset.mem_filter.mp hx₁).2
            have h1 : (d : ℤ) ∣ x₁ ^ 2 - u * (b₁ : ℤ) ^ 2 := dvd_trans (by exact_mod_cast hdc) hcdvd
            have h2 : (d : ℤ) ∣ u * (b₁ : ℤ) ^ 2 := by
              rw [hb1_eq, Nat.cast_mul, mul_pow]
              exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by exact_mod_cast hdg2) _) _
            have : x₁ ^ 2 = (x₁ ^ 2 - u * (b₁ : ℤ) ^ 2) + u * (b₁ : ℤ) ^ 2 := by ring
            rw [this]; exact dvd_add h1 h2)
          have hx2_d : (g₂ : ℤ) ∣ x₂ := hg2_dvd_b2 x₂ (by
            have hcdvd := (Finset.mem_filter.mp hx₂).2
            have h1 : (d : ℤ) ∣ x₂ ^ 2 - u * (b₁ : ℤ) ^ 2 := dvd_trans (by exact_mod_cast hdc) hcdvd
            have h2 : (d : ℤ) ∣ u * (b₁ : ℤ) ^ 2 := by
              rw [hb1_eq, Nat.cast_mul, mul_pow]
              exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by exact_mod_cast hdg2) _) _
            have : x₂ ^ 2 = (x₂ ^ 2 - u * (b₁ : ℤ) ^ 2) + u * (b₁ : ℤ) ^ 2 := by ring
            rw [this]; exact dvd_add h1 h2)
          have hx1_eq := Int.mul_ediv_cancel' hx1_d
          have hx2_eq := Int.mul_ediv_cancel' hx2_d
          have heq' : x₁ / (g₂ : ℤ) = x₂ / (g₂ : ℤ) := heq
          rw [← hx1_eq, ← hx2_eq, heq']
      have hT2_le := card_Icc_sq_congr_unit_le hm_pos hcop_ueff A₀ B₀ hAB
      have hspan : (((B₀ - A₀).toNat / m : ℕ) : ℝ) + 1 ≤ 3 * ((L : ℝ) / ((g₂ : ℝ) * (m : ℝ)) + 1) := by
        have hg2Z : (0 : ℤ) < (g₂ : ℤ) := by exact_mod_cast (by omega : 0 < g₂)
        have hba_le : B₀ - A₀ ≤ (L : ℤ) / (g₂ : ℤ) + 1 := by
          dsimp only [A₀, B₀]
          have h1 := Int.emod_add_mul_ediv (a b₁) (g₂ : ℤ)
          have h2 := Int.emod_add_mul_ediv (a b₁ + (L : ℤ)) (g₂ : ℤ)
          have h3 := Int.emod_add_mul_ediv (L : ℤ) (g₂ : ℤ)
          have hr1 := Int.emod_lt_of_pos (a b₁) hg2Z
          have hr1' := Int.emod_nonneg (a b₁) hg2Z.ne'
          have hr2 := Int.emod_nonneg (a b₁ + (L : ℤ)) hg2Z.ne'
          have hr2' := Int.emod_lt_of_pos (a b₁ + (L : ℤ)) hg2Z
          have hr3 := Int.emod_nonneg (L : ℤ) hg2Z.ne'
          have hr3' := Int.emod_lt_of_pos (L : ℤ) hg2Z
          nlinarith
        have hnat_le : (B₀ - A₀).toNat ≤ L / g₂ + 1 := by
          have : ((B₀ - A₀).toNat : ℤ) ≤ ((L / g₂ + 1 : ℕ) : ℤ) := by
            rw [Int.toNat_of_nonneg (by omega)]
            push_cast
            exact hba_le
          exact_mod_cast this
        have hdiv_le : (((B₀ - A₀).toNat / m : ℕ) : ℝ) ≤ ((L / g₂ + 1 : ℕ) : ℝ) / (m : ℝ) := by
          have h1 : (B₀ - A₀).toNat / m ≤ (L / g₂ + 1) / m := Nat.div_le_div_right hnat_le
          calc (((B₀ - A₀).toNat / m : ℕ) : ℝ) ≤ (((L / g₂ + 1) / m : ℕ) : ℝ) := by exact_mod_cast h1
            _ ≤ ((L / g₂ + 1 : ℕ) : ℝ) / (m : ℝ) := Nat.cast_div_le
        have hlg2 : ((L / g₂ : ℕ) : ℝ) ≤ (L : ℝ) / (g₂ : ℝ) := Nat.cast_div_le
        have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
        have h1m : 1 / (m : ℝ) ≤ 1 := div_le_self (by norm_num) hm_ge1
        have hnonneg : 0 ≤ (L : ℝ) / ((g₂ : ℝ) * (m : ℝ)) := by positivity
        have h2 : (((B₀ - A₀).toNat / m : ℕ) : ℝ) ≤ (L : ℝ) / ((g₂ : ℝ) * (m : ℝ)) + 1 := by
          calc (((B₀ - A₀).toNat / m : ℕ) : ℝ) ≤ (((L / g₂ : ℕ) : ℝ) + 1) / (m : ℝ) := by
                simpa [Nat.cast_add] using hdiv_le
            _ ≤ ((L : ℝ) / (g₂ : ℝ) + 1) / (m : ℝ) := by gcongr
            _ = (L : ℝ) / ((g₂ : ℝ) * (m : ℝ)) + 1 / (m : ℝ) := by rw [add_div, div_div]
            _ ≤ (L : ℝ) / ((g₂ : ℝ) * (m : ℝ)) + 1 := by linarith
        linarith
      calc (S2.card : ℝ) ≤ (T2.card : ℝ) := by exact_mod_cast hinj_t
        _ ≤ ((2 * m.divisors.card * ((B₀ - A₀).toNat / m + 1) : ℕ) : ℝ) := by exact_mod_cast hT2_le
        _ = 2 * (m.divisors.card : ℝ) * ((((B₀ - A₀).toNat / m : ℕ) : ℝ) + 1) := by
            simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
        _ ≤ 2 * (c.divisors.card : ℝ) * (3 * ((L : ℝ) / ((g₂ : ℝ) * (m : ℝ)) + 1)) := by
            have hm_divR : (m.divisors.card : ℝ) ≤ (c.divisors.card : ℝ) := by exact_mod_cast hm_div_le
            exact mul_le_mul (by linarith) hspan
              (add_nonneg (Nat.cast_nonneg _) zero_le_one)
              (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        _ = 6 * (c.divisors.card : ℝ) * ((L : ℝ) / ((g₂ : ℝ) * (m : ℝ)) + 1) := by ring
    -- Count of `b₁ ∈ Icc 1 B` with `g ∣ b₁` is `≤ B / g`!
    have hcard_b1 : (((Finset.Icc 1 B).filter (fun b₁ => Nat.gcd b₁ c = g)).card : ℝ) ≤ (B : ℝ) / (g : ℝ) := by
      have hsub : ((Finset.Icc 1 B).filter (fun b₁ => Nat.gcd b₁ c = g)) ⊆
          (Finset.Icc 1 (B / g)).image (fun t => g * t) := by
        intro b₁ hb₁
        rcases Finset.mem_filter.mp hb₁ with ⟨hmem, hgcd⟩
        rcases Finset.mem_Icc.mp hmem with ⟨hb1_lo, hb1_hi⟩
        have hgb1 : g ∣ b₁ := hgcd ▸ Nat.gcd_dvd_left b₁ c
        rw [Finset.mem_image]
        refine ⟨b₁ / g, Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hb1_hi⟩, Nat.mul_div_cancel' hgb1⟩
        have h1 : 1 ≤ b₁ / g := by
          by_contra h0
          have hq0 : b₁ / g = 0 := Nat.lt_one_iff.mp (lt_of_not_ge h0)
          have hmul := Nat.mul_div_cancel' hgb1
          rw [hq0, mul_zero] at hmul; omega
        exact h1
      have hle : ((Finset.Icc 1 B).filter (fun b₁ => Nat.gcd b₁ c = g)).card ≤ B / g := by
        calc _ ≤ ((Finset.Icc 1 (B / g)).image (fun t => g * t)).card := Finset.card_le_card hsub
          _ ≤ (Finset.Icc 1 (B / g)).card := Finset.card_image_le
          _ = B / g := by rw [Nat.card_Icc]; exact Nat.add_sub_cancel (B / g) 1
      calc (((Finset.Icc 1 B).filter (fun b₁ => Nat.gcd b₁ c = g)).card : ℝ)
          ≤ ((B / g : ℕ) : ℝ) := by exact_mod_cast hle
        _ ≤ (B : ℝ) / (g : ℝ) := Nat.cast_div_le
    -- Combine: `(B / g) * (L / (g₂ * m) + 1) ≤ B * L / c + B` since `c = d * m ≤ g * g₂ * m`!
    have hc_le_gg2m : (c : ℝ) ≤ (g : ℝ) * (g₂ : ℝ) * (m : ℝ) := by
      have hd_le : d ≤ g * g₂ := Nat.le_of_dvd (by positivity) hd_dvd_gg2
      have hcm : c = d * m := (Nat.mul_div_cancel' hdc).symm
      have hnat : c ≤ g * g₂ * m := by rw [hcm]; exact Nat.mul_le_mul_right m hd_le
      exact_mod_cast hnat
    have hcomb : ((B : ℝ) / (g : ℝ)) * ((L : ℝ) / ((g₂ : ℝ) * (m : ℝ)) + 1) ≤
        ((B : ℝ) * (L : ℝ)) / (c : ℝ) + (B : ℝ) := by
      have hg_ge1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
      have h1 : ((B : ℝ) / (g : ℝ)) * ((L : ℝ) / ((g₂ : ℝ) * (m : ℝ))) ≤ ((B : ℝ) * (L : ℝ)) / (c : ℝ) := by
        have hrew : ((B : ℝ) / (g : ℝ)) * ((L : ℝ) / ((g₂ : ℝ) * (m : ℝ))) =
            ((B : ℝ) * (L : ℝ)) / ((g : ℝ) * (g₂ : ℝ) * (m : ℝ)) := by ring
        rw [hrew]
        exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (by omega : 0 < c)) hc_le_gg2m
      have h2 : (B : ℝ) / (g : ℝ) ≤ (B : ℝ) := div_le_self (by positivity) hg_ge1
      nlinarith
    calc ((∑ b₁ ∈ (Finset.Icc 1 B).filter (fun b₁ => Nat.gcd b₁ c = g),
            ((Finset.Icc (a b₁) (a b₁ + (L : ℤ))).filter
              (fun b₂ : ℤ => (c : ℤ) ∣ (b₂ ^ 2 - u * (b₁ : ℤ) ^ 2))).card : ℕ) : ℝ)
        = ∑ b₁ ∈ (Finset.Icc 1 B).filter (fun b₁ => Nat.gcd b₁ c = g),
            (((Finset.Icc (a b₁) (a b₁ + (L : ℤ))).filter
              (fun b₂ : ℤ => (c : ℤ) ∣ (b₂ ^ 2 - u * (b₁ : ℤ) ^ 2))).card : ℝ) := by
          rw [Nat.cast_sum]
      _ ≤ ∑ _b₁ ∈ (Finset.Icc 1 B).filter (fun b₁ => Nat.gcd b₁ c = g),
            (6 * (c.divisors.card : ℝ) * ((L : ℝ) / ((g₂ : ℝ) * (m : ℝ)) + 1)) :=
          Finset.sum_le_sum hb1_card
      _ = (((Finset.Icc 1 B).filter (fun b₁ => Nat.gcd b₁ c = g)).card : ℝ) *
            (6 * (c.divisors.card : ℝ) * ((L : ℝ) / ((g₂ : ℝ) * (m : ℝ)) + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((B : ℝ) / (g : ℝ)) * (6 * (c.divisors.card : ℝ) * ((L : ℝ) / ((g₂ : ℝ) * (m : ℝ)) + 1)) := by
          gcongr
      _ = 6 * (c.divisors.card : ℝ) * (((B : ℝ) / (g : ℝ)) * ((L : ℝ) / ((g₂ : ℝ) * (m : ℝ)) + 1)) := by ring
      _ ≤ 6 * (c.divisors.card : ℝ) * (((B : ℝ) * (L : ℝ)) / (c : ℝ) + (B : ℝ)) := by gcongr
  calc (∑ g ∈ c.divisors, ((∑ b₁ ∈ (Finset.Icc 1 B).filter (fun b₁ => Nat.gcd b₁ c = g),
          ((Finset.Icc (a b₁) (a b₁ + (L : ℤ))).filter
            (fun b₂ : ℤ => (c : ℤ) ∣ (b₂ ^ 2 - u * (b₁ : ℤ) ^ 2))).card : ℕ) : ℝ))
      ≤ ∑ _g ∈ c.divisors, (6 * (c.divisors.card : ℝ) * (((B : ℝ) * (L : ℝ)) / (c : ℝ) + (B : ℝ))) :=
        Finset.sum_le_sum hdiv_bound
    _ = (c.divisors.card : ℝ) * (6 * (c.divisors.card : ℝ) * (((B : ℝ) * (L : ℝ)) / (c : ℝ) + (B : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = 6 * ((c.divisors.card : ℝ) ^ 2) * (((B : ℝ) * (L : ℝ)) / (c : ℝ) + (B : ℝ)) := by ring


end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

