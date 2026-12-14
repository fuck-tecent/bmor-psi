import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPairMainTerm
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIBoxModel

/-!
# Positive Bilinear Reduction and Off-Diagonal Main Term Error Bound

Completes the positive-weight Gaussian bilinear infrastructure for `boxRoughCount X z₀`:
1. `boxRoughCount_bilinear_sub_gaussPos_le`: positive counterpart of `typeII_diff_sub_gauss_le`.
2. `gaussPos_diag_sum_le`: diagonal L2 bound for `gaussPosWeight`.
3. `canonicalLam2`, `canonicalLam2_spec`, `canonicalPairMainTerm`: unique canonical `lam₂ < 2 q`
   and off-diagonal main term for every off-diagonal pair `(w₁, w₂) ∈ primaryPrimitiveSet M^2`.
4. `offdiag_pos_mainTerm_error_bound`: full summed L1 discrepancy bound between the exact
   off-diagonal `zBox` inner sums and `canonicalPairMainTerm` in terms of `posOffdiagBoundTerm`.
-/

open scoped BigOperators Classical

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

section BilinearReduction

/-- Positive counterpart of `typeII_diff_sub_gauss_le` for `boxRoughCount X z₀`. -/
theorem boxRoughCount_bilinear_sub_gaussPos_le {X z₀ M C_div C_gauss : ℕ} {B : ℝ}
    (hX : 100000 ≤ X) (hz₀ : 3 ≤ z₀) (hM : 1 ≤ M) (hB : 0 ≤ B)
    (α β : ℕ → ℝ) (hα : ∀ m, |α m| ≤ B) (hβ : ∀ r, |β r| ≤ B)
    (hC_div : ∀ n ∈ Finset.Icc 2 X,
      ((Finset.Icc M (2 * M)).filter (fun m => α m ≠ 0 ∧ m ∣ n)).card ≤ C_div)
    (hC_gauss : ∀ n ∈ Finset.Icc 2 X,
      ((primaryPrimitiveSet M).filter (fun w => α w.norm.natAbs ≠ 0 ∧ w.norm.natAbs ∣ n)).card ≤ C_gauss) :
    |(∑ m ∈ Finset.Icc M (2 * M), ∑ r ∈ Finset.Icc 1 (X / M),
        if 2 ≤ m * r ∧ m * r ≤ X then
          α m * β r * (boxRoughCount X z₀ (m * r) : ℝ)
        else 0) -
      (∑ z ∈ zBox X M, β z.norm.natAbs *
        ∑ w ∈ primaryPrimitiveSet M, α w.norm.natAbs * gaussPosWeight X z₀ w z)| ≤
      B ^ 2 * ((C_div : ℝ) + (C_gauss : ℝ)) * (2 * (boxK X : ℝ) * (boxP2 X : ℝ) / (z₀ : ℝ)) := by
  set boxPairs := Finset.Icc 1 (boxK X) ×ˢ boxRoughs X z₀
  set S_arith : ℝ := ∑ kb ∈ boxPairs,
    ∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4),
      α m * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / m)
  have hLHS_eq : (∑ m ∈ Finset.Icc M (2 * M), ∑ r ∈ Finset.Icc 1 (X / M),
        if 2 ≤ m * r ∧ m * r ≤ X then α m * β r * (boxRoughCount X z₀ (m * r) : ℝ) else 0) =
      S_arith := by
    have h1 : ∀ m ∈ Finset.Icc M (2 * M), ∀ r ∈ Finset.Icc 1 (X / M),
        (if 2 ≤ m * r ∧ m * r ≤ X then α m * β r * (boxRoughCount X z₀ (m * r) : ℝ) else 0) =
        ∑ kb ∈ boxPairs,
          if (2 * kb.1) ^ 2 + kb.2 ^ 4 = m * r then α m * β r else 0 := by
      intro m _ r _
      by_cases hmr : 2 ≤ m * r ∧ m * r ≤ X
      · rw [if_pos hmr, boxRoughCount_eq_sum_pairs]
        dsimp only [boxPairs]
        rw [Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
      · rw [if_neg hmr]
        symm; apply Finset.sum_eq_zero; intro kb hkb
        have hkb' := Finset.mem_product.mp hkb
        have hbnd := box_pair_bounds_and_odd hX hz₀ hkb'.1 hkb'.2
        rw [if_neg]; intro heq; exact hmr ⟨heq ▸ hbnd.1, heq ▸ hbnd.2.1⟩
    rw [Finset.sum_congr rfl (fun m hm => Finset.sum_congr rfl (fun r hr => h1 m hm r hr))]
    have hinner_swap : ∀ m ∈ Finset.Icc M (2 * M),
        (∑ r ∈ Finset.Icc 1 (X / M), ∑ kb ∈ boxPairs,
          if (2 * kb.1) ^ 2 + kb.2 ^ 4 = m * r then α m * β r else 0) =
        ∑ kb ∈ boxPairs, ∑ r ∈ Finset.Icc 1 (X / M),
          if (2 * kb.1) ^ 2 + kb.2 ^ 4 = m * r then α m * β r else 0 := fun _ _ => Finset.sum_comm
    rw [Finset.sum_congr rfl hinner_swap, Finset.sum_comm]
    dsimp only [S_arith]
    refine Finset.sum_congr rfl fun kb hkb => ?_
    have hkb' := Finset.mem_product.mp hkb
    have hbnd := box_pair_bounds_and_odd hX hz₀ hkb'.1 hkb'.2
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_pos : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
    by_cases hdvd : m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4
    · rw [if_pos hdvd]
      set r0 := ((2 * kb.1) ^ 2 + kb.2 ^ 4) / m
      have hr0_mem : r0 ∈ Finset.Icc 1 (X / M) := by
        refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hm_pos, ?_⟩
        have hmM : M ≤ m := (Finset.mem_Icc.mp hm).1
        exact (Nat.div_le_div_right hbnd.2.1).trans (Nat.div_le_div_left hmM (by omega))
      rw [Finset.sum_eq_single r0]
      · rw [if_pos (Nat.mul_div_cancel' hdvd).symm]
      · intro r _ hne; rw [if_neg]; intro heq
        exact hne (by dsimp only [r0]; rw [heq, Nat.mul_div_cancel_left r hm_pos])
      · intro hnot; exact absurd hr0_mem hnot
    · rw [if_neg hdvd]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [if_neg]; intro heq; exact hdvd ⟨r, heq⟩
  set S_gauss : ℝ := ∑ kb ∈ boxPairs,
    ∑ w ∈ (primaryPrimitiveSet M).filter (fun w => w ∣ (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt)),
      α w.norm.natAbs * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs)
  have hRHS_eq : (∑ z ∈ zBox X M, β z.norm.natAbs *
        ∑ w ∈ primaryPrimitiveSet M, α w.norm.natAbs * gaussPosWeight X z₀ w z) = S_gauss := by
    have hexp : (∑ z ∈ zBox X M, β z.norm.natAbs *
          ∑ w ∈ primaryPrimitiveSet M, α w.norm.natAbs * gaussPosWeight X z₀ w z) =
        ∑ w ∈ primaryPrimitiveSet M, ∑ kb ∈ boxPairs, ∑ z ∈ zBox X M,
          if w * z = (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt) then
            α w.norm.natAbs * β z.norm.natAbs else 0 := by
      have h1 : ∀ z ∈ zBox X M,
          β z.norm.natAbs * ∑ w ∈ primaryPrimitiveSet M, α w.norm.natAbs * gaussPosWeight X z₀ w z =
          ∑ w ∈ primaryPrimitiveSet M, ∑ kb ∈ boxPairs,
            if w * z = (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt) then
              α w.norm.natAbs * β z.norm.natAbs else 0 := by
        intro z _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        unfold gaussPosWeight
        dsimp only [boxPairs]
        rw [Finset.sum_product, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hexp, Finset.sum_comm]
    dsimp only [S_gauss]
    refine Finset.sum_congr rfl fun kb hkb => ?_
    have hkb' := Finset.mem_product.mp hkb
    have hbnd := box_pair_bounds_and_odd hX hz₀ hkb'.1 hkb'.2
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hw' := mem_primaryPrimitiveSet_iff.mp hw
    have hw_ne0 : w ≠ 0 := by intro h0; subst h0; simp [Zsqrtd.norm] at hw'; omega
    have hwn_pos : (0 : ℤ) < w.norm := by omega
    by_cases hdvd : w ∣ (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt)
    · rw [if_pos hdvd]
      rcases hdvd with ⟨z0, hz0_eq⟩
      have hnorm_eq : w.norm * z0.norm = ((2 * kb.1) ^ 2 + kb.2 ^ 4 : ℤ) := by
        have h1 : (w * z0).norm = w.norm * z0.norm := Zsqrtd.norm_mul w z0
        rw [← hz0_eq, gnorm_eq] at h1; dsimp only at h1
        linarith [show ((kb.2 : ℤ) ^ 2) ^ 2 = (kb.2 : ℤ) ^ 4 by ring]
      have hz0_norm_pos : (1 : ℤ) ≤ z0.norm := by
        have hpos : (0 : ℤ) < w.norm * z0.norm := by
          rw [hnorm_eq]; have := hbnd.1; exact_mod_cast (by omega : 0 < (2 * kb.1) ^ 2 + kb.2 ^ 4)
        nlinarith
      have hnat_mul : w.norm.natAbs * z0.norm.natAbs = (2 * kb.1) ^ 2 + kb.2 ^ 4 := by
        have h1 : ((w.norm.natAbs * z0.norm.natAbs : ℕ) : ℤ) = ((2 * kb.1) ^ 2 + kb.2 ^ 4 : ℤ) := by
          push_cast; rw [abs_of_nonneg hwn_pos.le, abs_of_nonneg (by omega : 0 ≤ z0.norm)]; exact hnorm_eq
        exact_mod_cast h1
      have hz0_norm_le : z0.norm ≤ (X / M : ℤ) := by
        have hwM : M ≤ w.norm.natAbs := by
          have : (M : ℤ) ≤ (w.norm.natAbs : ℤ) := by rw [Int.natAbs_of_nonneg hwn_pos.le]; exact hw'.1
          exact_mod_cast this
        have hle_nat : z0.norm.natAbs ≤ X / M := by
          have h1 : M * z0.norm.natAbs ≤ X := by
            calc M * z0.norm.natAbs ≤ w.norm.natAbs * z0.norm.natAbs := Nat.mul_le_mul_right _ hwM
              _ = (2 * kb.1) ^ 2 + kb.2 ^ 4 := hnat_mul
              _ ≤ X := hbnd.2.1
          exact (Nat.le_div_iff_mul_le (by omega : 0 < M)).mpr (by linarith)
        have : (z0.norm.natAbs : ℤ) ≤ (X / M : ℤ) := by exact_mod_cast hle_nat
        rwa [Int.natAbs_of_nonneg (by omega : 0 ≤ z0.norm)] at this
      have hz0_mem : z0 ∈ zBox X M := mem_zBox_iff.mpr ⟨hz0_norm_pos, hz0_norm_le⟩
      have hz0_div : z0.norm.natAbs = ((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs := by
        rw [← hnat_mul, Nat.mul_div_cancel_left _ (by omega : 0 < w.norm.natAbs)]
      rw [Finset.sum_eq_single z0]
      · rw [if_pos hz0_eq.symm, hz0_div]
      · intro z _ hne; rw [if_neg]; intro heq
        exact hne (mul_left_cancel₀ hw_ne0 (heq.trans hz0_eq))
      · intro hnot; exact absurd hz0_mem hnot
    · rw [if_neg hdvd]
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [if_neg]; intro heq; exact hdvd ⟨z, heq.symm⟩
  rw [hLHS_eq, hRHS_eq]
  dsimp only [S_arith, S_gauss]
  rw [← Finset.sum_sub_distrib]
  have hcop_cancel : ∀ kb ∈ boxPairs, Nat.Coprime (2 * kb.1) kb.2 →
      (∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4),
          α m * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / m)) -
      (∑ w ∈ (primaryPrimitiveSet M).filter (fun w => w ∣ (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt)),
          α w.norm.natAbs * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs)) = 0 := by
    intro kb hkb hcop
    have hkb' := Finset.mem_product.mp hkb
    have hbnd := box_pair_bounds_and_odd hX hz₀ hkb'.1 hkb'.2
    have heq_sum : (∑ w ∈ (primaryPrimitiveSet M).filter (fun w => w ∣ (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt)),
          α w.norm.natAbs * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs)) =
        ∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4),
          α m * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / m) := by
      refine Finset.sum_bij (fun w _ => w.norm.natAbs) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro w hw
        have hw' := Finset.mem_filter.mp hw
        have hpp := mem_primaryPrimitiveSet_iff.mp hw'.1
        have hwn_nn : 0 ≤ w.norm := by omega
        have hm_icc : w.norm.natAbs ∈ Finset.Icc M (2 * M) := by
          refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
          · have : (M : ℤ) ≤ (w.norm.natAbs : ℤ) := by rw [Int.natAbs_of_nonneg hwn_nn]; exact hpp.1
            exact_mod_cast this
          · have : (w.norm.natAbs : ℤ) ≤ (2 * M : ℤ) := by rw [Int.natAbs_of_nonneg hwn_nn]; exact hpp.2.1
            exact_mod_cast this
        have hdvd : w.norm.natAbs ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4 := by
          rcases hw'.2 with ⟨z, hz⟩
          refine ⟨z.norm.natAbs, ?_⟩
          have h1 : (w * z).norm = w.norm * z.norm := Zsqrtd.norm_mul w z
          rw [← hz, gnorm_eq] at h1; dsimp only at h1
          have h2 : ((2 * kb.1 : ℤ) ^ 2 + ((kb.2 : ℤ) ^ 2) ^ 2) = (((2 * kb.1) ^ 2 + kb.2 ^ 4 : ℕ) : ℤ) := by
            push_cast; ring
          rw [h2] at h1
          have hzn_nn : 0 ≤ z.norm := by
            have : 0 ≤ w.norm * z.norm := by rw [← h1]; exact_mod_cast Nat.zero_le _
            nlinarith
          have h3 : ((w.norm.natAbs * z.norm.natAbs : ℕ) : ℤ) = (((2 * kb.1) ^ 2 + kb.2 ^ 4 : ℕ) : ℤ) := by
            push_cast; rw [abs_of_nonneg hwn_nn, abs_of_nonneg hzn_nn]; exact h1.symm
          exact_mod_cast h3.symm
        exact Finset.mem_filter.mpr ⟨hm_icc, hdvd⟩
      · intro w₁ hw₁ w₂ hw₂ heq
        have hw1' := Finset.mem_filter.mp hw₁
        have hw2' := Finset.mem_filter.mp hw₂
        have hpp1 := mem_primaryPrimitiveSet_iff.mp hw1'.1
        have hpp2 := mem_primaryPrimitiveSet_iff.mp hw2'.1
        have hwn1_nn : 0 ≤ w₁.norm := by omega
        have hwn2_nn : 0 ≤ w₂.norm := by omega
        have hdvd : w₁.norm.natAbs ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4 := by
          rcases hw1'.2 with ⟨z, hz⟩
          have h1 : (w₁ * z).norm = w₁.norm * z.norm := Zsqrtd.norm_mul w₁ z
          rw [← hz, gnorm_eq] at h1; dsimp only at h1
          have h2 : ((2 * kb.1 : ℤ) ^ 2 + ((kb.2 : ℤ) ^ 2) ^ 2) = (((2 * kb.1) ^ 2 + kb.2 ^ 4 : ℕ) : ℤ) := by
            push_cast; ring
          rw [h2] at h1
          have hzn_nn : 0 ≤ z.norm := by
            have : 0 ≤ w₁.norm * z.norm := by rw [← h1]; exact_mod_cast Nat.zero_le _
            nlinarith
          refine ⟨z.norm.natAbs, ?_⟩
          have h3 : ((w₁.norm.natAbs * z.norm.natAbs : ℕ) : ℤ) = (((2 * kb.1) ^ 2 + kb.2 ^ 4 : ℕ) : ℤ) := by
            push_cast; rw [abs_of_nonneg hwn1_nn, abs_of_nonneg hzn_nn]; exact h1.symm
          exact_mod_cast h3.symm
        obtain ⟨w0, _, huniq⟩ := gaussian_factorization_of_a2_plus_b4 (a := 2 * kb.1) (b := kb.2)
          (d := w₁.norm.natAbs) (even_two_mul kb.1) hbnd.2.2 hcop hdvd
        have h1eq : w₁ = w0 := huniq w₁ ⟨hpp1.2.2.1, hw1'.2, (Int.natAbs_of_nonneg hwn1_nn).symm⟩
        have h2eq : w₂ = w0 := huniq w₂ ⟨hpp2.2.2.1, hw2'.2, by rw [← Int.natAbs_of_nonneg hwn2_nn, heq]⟩
        exact h1eq.trans h2eq.symm
      · intro m hm
        have hm' := Finset.mem_filter.mp hm
        have hm_icc := Finset.mem_Icc.mp hm'.1
        obtain ⟨w, ⟨hw_prim, hw_dvd, hw_norm⟩, _⟩ :=
          gaussian_factorization_of_a2_plus_b4 (a := 2 * kb.1) (b := kb.2) (d := m)
            (even_two_mul kb.1) hbnd.2.2 hcop hm'.2
        have hα_prim : IsPrimitive (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt) := by
          unfold IsPrimitive
          have hcop2 : Nat.Coprime (2 * kb.1) (kb.2 ^ 2) := hcop.pow_right 2
          rw [Int.gcd]
          have h1' : (2 * (kb.1 : ℤ)).natAbs = 2 * kb.1 := by exact_mod_cast Int.natAbs_natCast (2 * kb.1)
          have h2' : ((kb.2 : ℤ) ^ 2).natAbs = kb.2 ^ 2 := by exact_mod_cast Int.natAbs_natCast (kb.2 ^ 2)
          rw [h1', h2']; exact hcop2
        have hw_pp : w ∈ primaryPrimitiveSet M :=
          mem_primaryPrimitiveSet_iff.mpr
            ⟨by rw [hw_norm]; exact_mod_cast hm_icc.1,
             by rw [hw_norm]; exact_mod_cast hm_icc.2,
             hw_prim, isPrimitive_of_dvd hw_dvd hα_prim⟩
        exact ⟨w, Finset.mem_filter.mpr ⟨hw_pp, hw_dvd⟩, by rw [hw_norm]; exact Int.natAbs_natCast m⟩
    rw [heq_sum, sub_self]
  have hfilt : (∑ kb ∈ boxPairs,
        ((∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4),
            α m * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / m)) -
         (∑ w ∈ (primaryPrimitiveSet M).filter (fun w => w ∣ (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt)),
            α w.norm.natAbs * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs)))) =
      ∑ kb ∈ boxPairs.filter (fun kb => ¬ Nat.Coprime (2 * kb.1) kb.2),
        ((∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4),
            α m * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / m)) -
         (∑ w ∈ (primaryPrimitiveSet M).filter (fun w => w ∣ (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt)),
            α w.norm.natAbs * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs))) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun kb hkb => ?_
    by_cases hc : Nat.Coprime (2 * kb.1) kb.2
    · rw [if_neg (not_not.mpr hc)]; exact hcop_cancel kb hkb hc
    · rw [if_pos hc]
  rw [hfilt]
  have hterm : ∀ kb ∈ boxPairs.filter (fun kb => ¬ Nat.Coprime (2 * kb.1) kb.2),
      |(∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4),
            α m * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / m)) -
       (∑ w ∈ (primaryPrimitiveSet M).filter (fun w => w ∣ (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt)),
            α w.norm.natAbs * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs))| ≤
      B ^ 2 * ((C_div : ℝ) + (C_gauss : ℝ)) := by
    intro kb hkb
    have hkb' := Finset.mem_product.mp (Finset.mem_filter.mp hkb).1
    have hbnd := box_pair_bounds_and_odd hX hz₀ hkb'.1 hkb'.2
    have hn_mem : (2 * kb.1) ^ 2 + kb.2 ^ 4 ∈ Finset.Icc 2 X := Finset.mem_Icc.mpr ⟨hbnd.1, hbnd.2.1⟩
    have h1 : |∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4),
          α m * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / m)| ≤ B ^ 2 * (C_div : ℝ) := by
      have hrew : (∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4),
            α m * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / m)) =
          ∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => α m ≠ 0 ∧ m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4),
            α m * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / m) := by
        symm; refine Finset.sum_subset (fun m hm => ?_) (fun m hm hnot => ?_)
        · simp only [Finset.mem_filter] at hm ⊢; exact ⟨hm.1, hm.2.2⟩
        · simp only [Finset.mem_filter] at hm hnot
          have h0 : α m = 0 := by by_contra hne; exact hnot ⟨hm.1, hne, hm.2⟩
          rw [h0, zero_mul]
      rw [hrew]
      calc |∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => α m ≠ 0 ∧ m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4),
              α m * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / m)|
          ≤ ∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => α m ≠ 0 ∧ m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4),
              |α m * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / m)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ (Finset.Icc M (2 * M)).filter (fun m => α m ≠ 0 ∧ m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4), B ^ 2 := by
            refine Finset.sum_le_sum fun m _ => ?_
            calc |α m * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / m)|
                = |α m| * |β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / m)| := abs_mul _ _
              _ ≤ B * B := mul_le_mul (hα m) (hβ _) (abs_nonneg _) hB
              _ = B ^ 2 := by ring
        _ = (((Finset.Icc M (2 * M)).filter (fun m => α m ≠ 0 ∧ m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4)).card : ℝ) * B ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C_div : ℝ) * B ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hC_div _ hn_mem) (sq_nonneg _)
        _ = B ^ 2 * (C_div : ℝ) := by ring
    have h2 : |∑ w ∈ (primaryPrimitiveSet M).filter (fun w => w ∣ (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt)),
          α w.norm.natAbs * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs)| ≤ B ^ 2 * (C_gauss : ℝ) := by
      have hsub : (primaryPrimitiveSet M).filter
            (fun w => α w.norm.natAbs ≠ 0 ∧ w ∣ (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt)) ⊆
          (primaryPrimitiveSet M).filter (fun w => α w.norm.natAbs ≠ 0 ∧ w.norm.natAbs ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4) := by
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwPP, hne, hdvd⟩
        have hpp := mem_primaryPrimitiveSet_iff.mp hwPP
        have hwn_nn : 0 ≤ w.norm := by omega
        rcases hdvd with ⟨z, hz⟩
        have h1' : (w * z).norm = w.norm * z.norm := Zsqrtd.norm_mul w z
        rw [← hz, gnorm_eq] at h1'; dsimp only at h1'
        have h2' : ((2 * kb.1 : ℤ) ^ 2 + ((kb.2 : ℤ) ^ 2) ^ 2) = (((2 * kb.1) ^ 2 + kb.2 ^ 4 : ℕ) : ℤ) := by
          push_cast; ring
        rw [h2'] at h1'
        have hzn_nn : 0 ≤ z.norm := by
          have : 0 ≤ w.norm * z.norm := by rw [← h1']; exact_mod_cast Nat.zero_le _
          nlinarith
        have h3' : ((w.norm.natAbs * z.norm.natAbs : ℕ) : ℤ) = (((2 * kb.1) ^ 2 + kb.2 ^ 4 : ℕ) : ℤ) := by
          push_cast; rw [abs_of_nonneg hwn_nn, abs_of_nonneg hzn_nn]; exact h1'.symm
        have h3'' : w.norm.natAbs * z.norm.natAbs = (2 * kb.1) ^ 2 + kb.2 ^ 4 := by exact_mod_cast h3'
        exact Finset.mem_filter.mpr ⟨hwPP, hne, ⟨z.norm.natAbs, h3''.symm⟩⟩
      have hrew : (∑ w ∈ (primaryPrimitiveSet M).filter (fun w => w ∣ (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt)),
            α w.norm.natAbs * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs)) =
          ∑ w ∈ (primaryPrimitiveSet M).filter
              (fun w => α w.norm.natAbs ≠ 0 ∧ w ∣ (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt)),
            α w.norm.natAbs * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs) := by
        symm; refine Finset.sum_subset (fun w hw => ?_) (fun w hw hnot => ?_)
        · simp only [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.2⟩
        · simp only [Finset.mem_filter] at hw hnot
          have h0 : α w.norm.natAbs = 0 := by by_contra hne; exact hnot ⟨hw.1, hne, hw.2⟩
          rw [h0, zero_mul]
      rw [hrew]
      calc |∑ w ∈ (primaryPrimitiveSet M).filter
              (fun w => α w.norm.natAbs ≠ 0 ∧ w ∣ (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt)),
              α w.norm.natAbs * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs)|
          ≤ ∑ w ∈ (primaryPrimitiveSet M).filter
              (fun w => α w.norm.natAbs ≠ 0 ∧ w ∣ (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt)), B ^ 2 :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ =>
              calc |α w.norm.natAbs * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs)|
                  = |α w.norm.natAbs| * |β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs)| := abs_mul _ _
                _ ≤ B * B := mul_le_mul (hα _) (hβ _) (abs_nonneg _) hB
                _ = B ^ 2 := by ring)
        _ = (((primaryPrimitiveSet M).filter
              (fun w => α w.norm.natAbs ≠ 0 ∧ w ∣ (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt))).card : ℝ) * B ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C_gauss : ℝ) * B ^ 2 := mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.card_le_card hsub).trans (hC_gauss _ hn_mem)) (sq_nonneg _)
        _ = B ^ 2 * (C_gauss : ℝ) := by ring
    exact (abs_sub _ _).trans (by linarith)
  calc |∑ kb ∈ boxPairs.filter (fun kb => ¬ Nat.Coprime (2 * kb.1) kb.2),
          ((∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => m ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4),
              α m * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / m)) -
           (∑ w ∈ (primaryPrimitiveSet M).filter (fun w => w ∣ (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt)),
              α w.norm.natAbs * β (((2 * kb.1) ^ 2 + kb.2 ^ 4) / w.norm.natAbs)))|
      ≤ ∑ kb ∈ boxPairs.filter (fun kb => ¬ Nat.Coprime (2 * kb.1) kb.2),
          B ^ 2 * ((C_div : ℝ) + (C_gauss : ℝ)) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    _ = ((boxPairs.filter (fun kb => ¬ Nat.Coprime (2 * kb.1) kb.2)).card : ℝ) *
          (B ^ 2 * ((C_div : ℝ) + (C_gauss : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (boxK X : ℝ) * (boxP2 X : ℝ) / (z₀ : ℝ)) *
          (B ^ 2 * ((C_div : ℝ) + (C_gauss : ℝ))) :=
        mul_le_mul_of_nonneg_right (sum_noncoprime_box_pairs_le hX hz₀) (by positivity)
    _ = B ^ 2 * ((C_div : ℝ) + (C_gauss : ℝ)) * (2 * (boxK X : ℝ) * (boxP2 X : ℝ) / (z₀ : ℝ)) := by ring

/-- Diagonal bound for `gaussPosWeight` with arbitrary bounded weights `|γ w| ≤ B`. -/
lemma gaussPos_diag_sum_le {X z₀ M C_gauss : ℕ} {B : ℝ}
    (hX : 100000 ≤ X) (hz₀ : 3 ≤ z₀) (hM : 1 ≤ M) (hB : 0 ≤ B)
    (γ : GaussianInt → ℝ) (hγ : ∀ w, |γ w| ≤ B)
    (hC_gauss : ∀ n ∈ Finset.Icc 2 X,
      ((primaryPrimitiveSet M).filter (fun w => γ w ≠ 0 ∧ w.norm.natAbs ∣ n)).card ≤ C_gauss) :
    (∑ z ∈ zBox X M, ∑ w ∈ primaryPrimitiveSet M, (γ w) ^ 2 * (gaussPosWeight X z₀ w z) ^ 2) ≤
      B ^ 2 * (C_gauss : ℝ) * boxRoughMainTerm X z₀ := by
  have hstep1 : (∑ z ∈ zBox X M, ∑ w ∈ primaryPrimitiveSet M, (γ w) ^ 2 * (gaussPosWeight X z₀ w z) ^ 2) ≤
      ∑ z ∈ zBox X M, ∑ w ∈ (primaryPrimitiveSet M).filter (fun w => γ w ≠ 0),
        B ^ 2 * gaussPosWeight X z₀ w z := by
    refine Finset.sum_le_sum fun z _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun w _ => ?_
    by_cases h0 : γ w = 0
    · rw [if_neg (not_not.mpr h0), h0]; simp
    · rw [if_pos h0]
      have hgw_nn := gaussPosWeight_nonneg X z₀ w z
      have hgw_le := gaussPosWeight_le_one X z₀ w z
      have hgw_sq : (gaussPosWeight X z₀ w z) ^ 2 ≤ gaussPosWeight X z₀ w z := by nlinarith
      have hγ_sq : (γ w) ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hγ w) 2
      exact mul_le_mul hγ_sq hgw_sq (sq_nonneg _) (sq_nonneg _)
  set boxPairs := Finset.Icc 1 (boxK X) ×ˢ boxRoughs X z₀
  have hstep2 : (∑ z ∈ zBox X M, ∑ w ∈ (primaryPrimitiveSet M).filter (fun w => γ w ≠ 0),
        gaussPosWeight X z₀ w z) ≤
      (C_gauss : ℝ) * boxRoughMainTerm X z₀ := by
    have hexp : (∑ z ∈ zBox X M, ∑ w ∈ (primaryPrimitiveSet M).filter (fun w => γ w ≠ 0),
          gaussPosWeight X z₀ w z) =
        ∑ kb ∈ boxPairs, ∑ w ∈ (primaryPrimitiveSet M).filter (fun w => γ w ≠ 0),
          ∑ z ∈ zBox X M,
            if w * z = (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0 := by
      have h1 : ∀ z ∈ zBox X M,
          (∑ w ∈ (primaryPrimitiveSet M).filter (fun w => γ w ≠ 0), gaussPosWeight X z₀ w z) =
          ∑ kb ∈ boxPairs, ∑ w ∈ (primaryPrimitiveSet M).filter (fun w => γ w ≠ 0),
            if w * z = (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0 := by
        intro z _
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        unfold gaussPosWeight; dsimp only [boxPairs]; rw [Finset.sum_product]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hexp]
    have hper_kb : ∀ kb ∈ boxPairs,
        (∑ w ∈ (primaryPrimitiveSet M).filter (fun w => γ w ≠ 0),
          ∑ z ∈ zBox X M,
            if w * z = (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0) ≤
        (C_gauss : ℝ) := by
      intro kb hkb
      have hkb' := Finset.mem_product.mp hkb
      have hbnd := box_pair_bounds_and_odd hX hz₀ hkb'.1 hkb'.2
      have hn_mem : (2 * kb.1) ^ 2 + kb.2 ^ 4 ∈ Finset.Icc 2 X := Finset.mem_Icc.mpr ⟨hbnd.1, hbnd.2.1⟩
      have hle_ind : (∑ w ∈ (primaryPrimitiveSet M).filter (fun w => γ w ≠ 0),
          ∑ z ∈ zBox X M,
            if w * z = (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0) ≤
          ∑ w ∈ (primaryPrimitiveSet M).filter (fun w => γ w ≠ 0),
            if w.norm.natAbs ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4 then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun w hw => ?_
        have hwPP := (Finset.mem_filter.mp hw).1
        have hpp := mem_primaryPrimitiveSet_iff.mp hwPP
        have hw_ne0 : w ≠ 0 := by intro h0; subst h0; simp [Zsqrtd.norm] at hpp; omega
        have hwn_nn : 0 ≤ w.norm := by omega
        by_cases hex : ∃ z ∈ zBox X M, w * z = (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt)
        · rcases hex with ⟨z0, _, hz0⟩
          have hdvd : w.norm.natAbs ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4 := by
            have h1 : (w * z0).norm = w.norm * z0.norm := Zsqrtd.norm_mul w z0
            rw [hz0, gnorm_eq] at h1; dsimp only at h1
            have h2 : ((2 * kb.1 : ℤ) ^ 2 + ((kb.2 : ℤ) ^ 2) ^ 2) = (((2 * kb.1) ^ 2 + kb.2 ^ 4 : ℕ) : ℤ) := by
              push_cast; ring
            rw [h2] at h1
            have hzn_nn : 0 ≤ z0.norm := by
              have : 0 ≤ w.norm * z0.norm := by rw [← h1]; exact_mod_cast Nat.zero_le _
              nlinarith
            refine ⟨z0.norm.natAbs, ?_⟩
            have h3 : ((w.norm.natAbs * z0.norm.natAbs : ℕ) : ℤ) = (((2 * kb.1) ^ 2 + kb.2 ^ 4 : ℕ) : ℤ) := by
              push_cast; rw [abs_of_nonneg hwn_nn, abs_of_nonneg hzn_nn]; exact h1.symm
            exact_mod_cast h3.symm
          rw [if_pos hdvd]
          have hcard : (((zBox X M).filter (fun z => w * z = (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt))).card : ℝ) ≤ 1 := by
            have hc : ((zBox X M).filter (fun z => w * z = (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt))).card ≤ 1 := by
              rw [Finset.card_le_one]
              intro z₁ hz₁ z₂ hz₂
              exact mul_left_cancel₀ hw_ne0 ((Finset.mem_filter.mp hz₁).2.trans (Finset.mem_filter.mp hz₂).2.symm)
            exact_mod_cast hc
          have hrew : (∑ z ∈ zBox X M, if w * z = (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0) =
              (((zBox X M).filter (fun z => w * z = (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt))).card : ℝ) := by
            rw [Finset.card_filter, Nat.cast_sum]
            exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
          linarith
        · push_neg at hex
          have hzero : (∑ z ∈ zBox X M, if w * z = (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun z hz => if_neg (hex z hz)
          rw [hzero]; split_ifs <;> norm_num
      refine hle_ind.trans ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hfilt_eq : ((primaryPrimitiveSet M).filter (fun w => γ w ≠ 0)).filter
            (fun w => w.norm.natAbs ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4) =
          (primaryPrimitiveSet M).filter (fun w => γ w ≠ 0 ∧ w.norm.natAbs ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4) := by
        ext w; simp [and_assoc]
      rw [hfilt_eq]; exact_mod_cast hC_gauss _ hn_mem
    calc (∑ kb ∈ boxPairs, ∑ w ∈ (primaryPrimitiveSet M).filter (fun w => γ w ≠ 0),
            ∑ z ∈ zBox X M,
              if w * z = (⟨(2 * kb.1 : ℤ), (kb.2 ^ 2 : ℤ)⟩ : GaussianInt) then (1 : ℝ) else 0)
        ≤ ∑ _kb ∈ boxPairs, (C_gauss : ℝ) := Finset.sum_le_sum hper_kb
      _ = (boxPairs.card : ℝ) * (C_gauss : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (C_gauss : ℝ) * boxRoughMainTerm X z₀ := by
          dsimp only [boxPairs]; unfold boxRoughMainTerm
          rw [Finset.card_product, Nat.card_Icc, Nat.cast_mul]; simp; ring
  calc (∑ z ∈ zBox X M, ∑ w ∈ primaryPrimitiveSet M, (γ w) ^ 2 * (gaussPosWeight X z₀ w z) ^ 2)
      ≤ ∑ z ∈ zBox X M, ∑ w ∈ (primaryPrimitiveSet M).filter (fun w => γ w ≠ 0),
          B ^ 2 * gaussPosWeight X z₀ w z := hstep1
    _ = B ^ 2 * (∑ z ∈ zBox X M, ∑ w ∈ (primaryPrimitiveSet M).filter (fun w => γ w ≠ 0),
          gaussPosWeight X z₀ w z) := by simp_rw [← Finset.mul_sum]
    _ ≤ B ^ 2 * ((C_gauss : ℝ) * boxRoughMainTerm X z₀) :=
        mul_le_mul_of_nonneg_left hstep2 (sq_nonneg _)
    _ = B ^ 2 * (C_gauss : ℝ) * boxRoughMainTerm X z₀ := by ring

end BilinearReduction

section CanonicalPairMainTerm

/-- Uniqueness of `lam₂ < 2 * q` satisfying `gaussPairCong2 q lam₂ w₁ w₂` for primary primitive `w₁`. -/
lemma gaussPairCong2_unique {q lam₂ lam₂' : ℕ} {w₁ w₂ : GaussianInt}
    (hpri1 : IsPrimary w₁) (hprim1 : IsPrimitive w₁) (hq : 1 ≤ q)
    (hlt : lam₂ < 2 * q) (hlt' : lam₂' < 2 * q)
    (hc : gaussPairCong2 q lam₂ w₁ w₂) (hc' : gaussPairCong2 q lam₂' w₁ w₂) :
    lam₂ = lam₂' := by
  have hre : ((2 * q : ℕ) : ℤ) ∣ (((lam₂ : ℤ) - (lam₂' : ℤ)) * w₁.re) := by
    have hsub := dvd_sub hc'.2.1 hc.2.1
    have hid : (w₂.re - (lam₂' : ℤ) * w₁.re) - (w₂.re - (lam₂ : ℤ) * w₁.re) =
        ((lam₂ : ℤ) - (lam₂' : ℤ)) * w₁.re := by ring
    rwa [hid] at hsub
  have him : (q : ℤ) ∣ (((lam₂ : ℤ) - (lam₂' : ℤ)) * w₁.im) := by
    have hsub := dvd_sub hc'.2.2 hc.2.2
    have hid : (w₂.im - (lam₂' : ℤ) * w₁.im) - (w₂.im - (lam₂ : ℤ) * w₁.im) =
        ((lam₂ : ℤ) - (lam₂' : ℤ)) * w₁.im := by ring
    rwa [hid] at hsub
  have hre_q : (q : ℤ) ∣ (((lam₂ : ℤ) - (lam₂' : ℤ)) * w₁.re) :=
    dvd_trans (by exact_mod_cast (dvd_mul_left q 2 : q ∣ 2 * q)) hre
  have hcop : IsCoprime w₁.re w₁.im := Int.isCoprime_iff_gcd_eq_one.mpr hprim1
  rcases hcop with ⟨u, v, huv⟩
  have hq_dvd : (q : ℤ) ∣ ((lam₂ : ℤ) - (lam₂' : ℤ)) := by
    have hlin := dvd_add (dvd_mul_of_dvd_right hre_q u) (dvd_mul_of_dvd_right him v)
    have hid : u * (((lam₂ : ℤ) - (lam₂' : ℤ)) * w₁.re) + v * (((lam₂ : ℤ) - (lam₂' : ℤ)) * w₁.im) =
        ((lam₂ : ℤ) - (lam₂' : ℤ)) * (u * w₁.re + v * w₁.im) := by ring
    rwa [hid, huv, mul_one] at hlin
  rcases hq_dvd with ⟨k, hk⟩
  have h2_dvd : (2 : ℤ) ∣ k * w₁.re := by
    rcases hre with ⟨m, hm⟩
    rw [hk] at hm
    have hq_ne : (q : ℤ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have h2m : k * w₁.re = 2 * m := by
      have : (q : ℤ) * (k * w₁.re) = (q : ℤ) * (2 * m) := by push_cast at hm; linarith
      exact mul_left_cancel₀ hq_ne this
    exact ⟨m, h2m⟩
  have hodd_re : Odd w₁.re := by rcases hpri1 with ⟨h, _⟩; rw [Int.odd_iff]; omega
  have h2_k : (2 : ℤ) ∣ k := by
    rcases h2_dvd with ⟨m, hm⟩
    rcases hodd_re with ⟨t, ht⟩
    refine ⟨m - k * t, ?_⟩
    rw [ht] at hm; linarith
  rcases h2_k with ⟨j, rfl⟩
  have hdiff : (lam₂ : ℤ) - (lam₂' : ℤ) = (2 * q : ℤ) * j := by rw [hk]; ring
  have hj0 : j = 0 := by
    by_contra hjne
    have habs : (2 * q : ℤ) ≤ |(lam₂ : ℤ) - (lam₂' : ℤ)| := by
      rw [hdiff, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 * q)]
      have : 1 ≤ |j| := Int.one_le_abs hjne
      nlinarith
    have hlt_abs : |(lam₂ : ℤ) - (lam₂' : ℤ)| < (2 * q : ℤ) := by
      rw [abs_lt]; constructor <;> omega
    omega
  rw [hj0, mul_zero] at hdiff; omega

/-- Canonical congruence parameter `lam₂ < 2 * |detIm w₁ w₂|` for a Gaussian integer pair. -/
noncomputable def canonicalLam2 (w₁ w₂ : GaussianInt) : ℕ :=
  let q := (detIm w₁ w₂).natAbs
  if h : ∃ lam₂, lam₂ < 2 * q ∧ Nat.Coprime lam₂ q ∧ gaussPairCong2 q lam₂ w₁ w₂ then
    Classical.choose h
  else 0

lemma canonicalLam2_spec {M : ℕ} {w₁ w₂ : GaussianInt}
    (hw₁ : w₁ ∈ primaryPrimitiveSet M) (hw₂ : w₂ ∈ primaryPrimitiveSet M)
    (hdet : detIm w₁ w₂ ≠ 0) :
    let q := (detIm w₁ w₂).natAbs
    1 ≤ q ∧ q ≤ 2 * M ∧
    canonicalLam2 w₁ w₂ < 2 * q ∧
    Nat.Coprime (canonicalLam2 w₁ w₂) q ∧
    gaussPairCong2 q (canonicalLam2 w₁ w₂) w₁ w₂ := by
  dsimp only
  set q := (detIm w₁ w₂).natAbs
  have hq_ge : 1 ≤ q := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hdet)
  have hq_le : q ≤ 2 * M := detIm_natAbs_le_two_mul hw₁ hw₂
  have hpri1 : IsPrimary w₁ := (mem_primaryPrimitiveSet_iff.mp hw₁).2.2.1
  have hprim1 : IsPrimitive w₁ := (mem_primaryPrimitiveSet_iff.mp hw₁).2.2.2
  have hprim2 : IsPrimitive w₂ := (mem_primaryPrimitiveSet_iff.mp hw₂).2.2.2
  obtain ⟨lam, ⟨hlam_lt, hcong⟩, _⟩ := exists_unique_lam_of_detIm hprim1 hq_ge rfl
  obtain ⟨lam₂, hlam₂_lt, _, hcong2⟩ := exists_lam2_of_gaussPairCong hpri1 hq_ge hlam_lt hcong
  have hcop := coprime_lam2_of_gaussPairCong2 hprim2 hq_ge hcong2
  have hex : ∃ l, l < 2 * q ∧ Nat.Coprime l q ∧ gaussPairCong2 q l w₁ w₂ := ⟨lam₂, hlam₂_lt, hcop, hcong2⟩
  have hspec := Classical.choose_spec hex
  have hdef : canonicalLam2 w₁ w₂ = Classical.choose hex := by unfold canonicalLam2; exact dif_pos hex
  rw [hdef]
  exact ⟨hq_ge, hq_le, hspec.1, hspec.2.1, hspec.2.2⟩

lemma canonicalLam2_eq_of_cong2 {M q lam₂ : ℕ} {w₁ w₂ : GaussianInt}
    (hw₁ : w₁ ∈ primaryPrimitiveSet M) (hw₂ : w₂ ∈ primaryPrimitiveSet M)
    (hq : 1 ≤ q) (hlt : lam₂ < 2 * q) (hcong : gaussPairCong2 q lam₂ w₁ w₂) :
    canonicalLam2 w₁ w₂ = lam₂ := by
  have hdet_ne : detIm w₁ w₂ ≠ 0 := by
    intro h0; have := hcong.1; rw [h0] at this; simp at this; omega
  have hsp := canonicalLam2_spec hw₁ hw₂ hdet_ne
  dsimp only at hsp
  have hq_eq : (detIm w₁ w₂).natAbs = q := hcong.1
  rw [hq_eq] at hsp
  exact gaussPairCong2_unique (mem_primaryPrimitiveSet_iff.mp hw₁).2.2.1
    (mem_primaryPrimitiveSet_iff.mp hw₁).2.2.2 hq hsp.2.2.1 hlt hsp.2.2.2.2 hcong

/-- Canonical off-diagonal main term for `(w₁, w₂) ∈ primaryPrimitiveSet M^2`. -/
noncomputable def canonicalPairMainTerm (X z₀ H : ℕ) (w₁ w₂ : GaussianInt) : ℝ :=
  pairMainTerm X z₀ H w₁ w₂ (detIm w₁ w₂).natAbs (canonicalLam2 w₁ w₂)

set_option maxHeartbeats 800000 in
/-- Complete summed L1 discrepancy bound between the exact positive off-diagonal inner sums
and `canonicalPairMainTerm`, matching `offdiag_gauss_sum_bound`. -/
theorem offdiag_pos_mainTerm_error_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C_off : ℝ, 0 < C_off ∧ ∀ (X z₀ H M k Q₀ : ℕ),
      100000 ≤ X → 3 ≤ z₀ → z₀ ≤ boxP1 X → 1 ≤ H →
      4 * H ≤ boxP2 X - (boxP1 X - 1) → 1 ≤ M → 2 ≤ Q₀ → Q₀ ≤ 2 * M →
      (∑ w₁ ∈ primaryPrimitiveSet M,
        ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          |(∑ z ∈ zBox X M, gaussPosWeight X z₀ w₁ z * gaussPosWeight X z₀ w₂ z) -
            canonicalPairMainTerm X z₀ H w₁ w₂|) ≤
      C_off * posOffdiagBoundTerm ε X z₀ H M k Q₀ := by
  obtain ⟨Cd, hCd_pos, hdiv⟩ := divisor_card_le_rpow (ε := ε) hε
  obtain ⟨C_pair, hCpair_pos, hpair⟩ := subBox_pair_l2_sum_le ε hε
  obtain ⟨C_nc, hCnc_pos, hnc⟩ := sum_gaussPairMult2_boxNonCopCongCount_le ε hε
  set K_l2 : ℝ := 2 * Real.sqrt (691200 * Cd * C_pair)
  set C_off : ℝ := max (max (2 * max 92160 C_nc) 368640) K_l2
  have hCoff_pos : 0 < C_off := by positivity
  refine ⟨C_off, hCoff_pos, fun X z₀ H M k Q₀ hX hz₀ _hz_le hH hLH hM hQ₀ hQ₀Q => ?_⟩
  set P₂ := boxP2 X
  set W : ℕ := (P₂ - (boxP1 X - 1)) / H + 1
  set Q := 2 * M
  set Q4 := 4 * M
  set E : ℝ := (Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)
  have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q)
  have hQ4_ge1 : (1 : ℝ) ≤ (Q4 : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q4)
  have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) + 1 := by linarith [Real.log_nonneg hQ_ge1]
  have hlogQ4_nn : 0 ≤ Real.log (Q4 : ℝ) + 1 := by linarith [Real.log_nonneg hQ4_ge1]
  let f : ℕ → ℕ → ℝ := fun q lam₂ =>
    2 * (boxNonCopCongCount X z₀ q lam₂ : ℝ) +
    8 * (H : ℝ) ^ 2 * (((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) *
      (Real.log (Q4 : ℝ) + 1) * (W : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1) +
    32 * (H : ℝ) * (2 * ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) * (W : ℝ) ^ 2 +
    2 * ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H, ∑ u ∈ sqRoots (2 * q) lam₂,
      pairErr (subRoughs X z₀ H j₁) (subRoughs X z₀ H j₂) (2 * q) u
  have hf_nn : ∀ q lam₂, 0 ≤ f q lam₂ := fun q lam₂ => by
    dsimp only [f]
    have h4 : 0 ≤ 2 * ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H, ∑ u ∈ sqRoots (2 * q) lam₂,
        pairErr (subRoughs X z₀ H j₁) (subRoughs X z₀ H j₂) (2 * q) u :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => by unfold pairErr; exact abs_nonneg _)
    have h123 : 0 ≤ 2 * (boxNonCopCongCount X z₀ q lam₂ : ℝ) +
      8 * (H : ℝ) ^ 2 * (((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) *
        (Real.log (Q4 : ℝ) + 1) * (W : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1) +
      32 * (H : ℝ) * (2 * ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) * (W : ℝ) ^ 2 := by
      positivity
    exact add_nonneg h123 h4
  have hg_le : ∀ w₁ ∈ primaryPrimitiveSet M, ∀ w₂ ∈ primaryPrimitiveSet M,
      ∀ q lam₂, 1 ≤ q → q ≤ 2 * M → lam₂ < 2 * q → Nat.Coprime lam₂ q →
        gaussPairCong2 q lam₂ w₁ w₂ →
        |(∑ z ∈ zBox X M, gaussPosWeight X z₀ w₁ z * gaussPosWeight X z₀ w₂ z) -
          canonicalPairMainTerm X z₀ H w₁ w₂| ≤ f q lam₂ := by
    intro w₁ hw₁ w₂ hw₂ q lam₂ hq hq_le hlt hcop hcong
    have hcl := canonicalLam2_eq_of_cong2 hw₁ hw₂ hq hlt hcong
    unfold canonicalPairMainTerm
    rw [hcong.1, hcl]
    exact abs_offdiag_pos_sub_pairMainTerm_le hX hz₀ hH hLH hM hq hq_le hcop hw₁ hw₂ hcong
  have hgroup := offdiag_sum_le_sum_gaussPairMult2 (M := M)
    (fun w₁ w₂ => |(∑ z ∈ zBox X M, gaussPosWeight X z₀ w₁ z * gaussPosWeight X z₀ w₂ z) -
      canonicalPairMainTerm X z₀ H w₁ w₂|) f hf_nn hg_le
  set S1 : ℝ := ∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
    if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) * (2 * (boxNonCopCongCount X z₀ q lam₂ : ℝ)) else 0
  set S2 : ℝ := ∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
    if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) *
      (8 * (H : ℝ) ^ 2 * (((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) *
        (Real.log (Q4 : ℝ) + 1) * (W : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1)) else 0
  set S3 : ℝ := ∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
    if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) *
      (32 * (H : ℝ) * (2 * ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) * (W : ℝ) ^ 2) else 0
  set S4 : ℝ := ∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
    if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) *
      (2 * ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H, ∑ u ∈ sqRoots (2 * q) lam₂,
        pairErr (subRoughs X z₀ H j₁) (subRoughs X z₀ H j₂) (2 * q) u) else 0
  have hsplit4 : (∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
      if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) * f q lam₂ else 0) =
      S1 + S2 + S3 + S4 := by
    dsimp only [S1, S2, S3, S4, f]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun lam₂ _ => by split_ifs <;> ring
  set T1 : ℝ := (M : ℝ) ^ 2
  set T2 : ℝ := (M : ℝ) * (P₂ : ℝ) ^ 2 * (Real.log (Q : ℝ) + 1) ^ 2 / (Nat.sqrt z₀ : ℝ)
  set T3 : ℝ := (Q : ℝ) ^ (2 * ε) * (M : ℝ) * (Real.log (Q : ℝ) + 1) *
    (Real.sqrt (Q₀ : ℝ) * (P₂ : ℝ) ^ 2 * E ^ 2 / (Nat.sqrt z₀ : ℝ) +
      Real.sqrt (Q₀ : ℝ) * Real.sqrt (Real.log (P₂ : ℝ) + 1) *
        (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 2 * (P₂ : ℝ) * (Real.log (P₂ : ℝ) + 1) +
      (P₂ : ℝ) ^ (3 * ε) * (P₂ : ℝ) ^ 2 / (Real.sqrt (Q₀ : ℝ) * (Nat.sqrt z₀ : ℝ)) +
      (P₂ : ℝ) ^ (3 * ε) * Real.sqrt (Q : ℝ) * (P₂ : ℝ) * (Real.log (P₂ : ℝ) + 1) ^ 2)
  set T4 : ℝ := (M : ℝ) * (H : ℝ) ^ 2 * (Real.log (Q4 : ℝ) + 1) ^ 4 * ((W : ℝ) / (z₀ : ℝ) + 2) ^ 2
  set T5 : ℝ := (M : ℝ) * (H : ℝ) * (W : ℝ) ^ 2 * (Real.log (Q4 : ℝ) + 1) ^ 2
  set T6 : ℝ := (H : ℝ) ^ 2 * Real.sqrt ((Q4 : ℝ) ^ ε * (M : ℝ) ^ 2 *
    (Real.log (Q : ℝ) + 1) * offdiagL2Term ε X z₀ M k Q₀)
  set T7 : ℝ := (M : ℝ) * (H : ℝ) ^ 2 * (Real.log (Q4 : ℝ) + 1) ^ 3 * (W : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1)
  have hpos_eq : posOffdiagBoundTerm ε X z₀ H M k Q₀ = (T1 + T2 + T3 + T4 + T5 + T6) + T7 := rfl
  have hS1 : S1 ≤ 38880 * T1 + 184320 * T2 + (2 * C_nc) * T3 := by
    have hnc_app := hnc X z₀ M k Q₀ hX hz₀ hM hQ₀ hQ₀Q
    dsimp only at hnc_app
    have hS1_eq : S1 = 2 * (∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
        if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) * (boxNonCopCongCount X z₀ q lam₂ : ℝ) else 0) := by
      dsimp only [S1]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun lam₂ _ => by split_ifs <;> ring
    rw [hS1_eq]
    have hnc_app' : (∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
        if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) * (boxNonCopCongCount X z₀ q lam₂ : ℝ) else 0) ≤
        19440 * T1 + 92160 * T2 + C_nc * T3 := by
      refine hnc_app.trans_eq ?_; dsimp only [T1, T2, T3, P₂, Q, E]; ring
    linarith
  have htau_sum : (∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
      if Nat.Coprime lam₂ q then
        (gaussPairMult2 M q lam₂ : ℝ) * (((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ))
      else 0) ≤ 5760 * (M : ℝ) * (Real.log (Q4 : ℝ) + 1) ^ 2 := by
    have h1 : (∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
        if Nat.Coprime lam₂ q then
          (gaussPairMult2 M q lam₂ : ℝ) * (((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ))
        else 0) ≤
        ∑ q ∈ Finset.Icc 1 Q, (360 * (M : ℝ)) * (((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) := by
      refine Finset.sum_le_sum fun q hq => ?_
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hinner : (∑ lam₂ ∈ Finset.range (2 * q),
          if Nat.Coprime lam₂ q then
            (gaussPairMult2 M q lam₂ : ℝ) * (((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ))
          else 0) ≤
          (∑ lam₂ ∈ Finset.range (2 * q), (gaussPairMult2 M q lam₂ : ℝ)) *
            (((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun lam₂ _ => by split_ifs; exact le_rfl; positivity
      have hgm : (∑ lam₂ ∈ Finset.range (2 * q), (gaussPairMult2 M q lam₂ : ℝ)) ≤ 360 * (M : ℝ) := by
        exact_mod_cast sum_gaussPairMult2_fixed_q_le hM hq1
      exact hinner.trans (mul_le_mul_of_nonneg_right hgm (by positivity))
    rw [← Finset.mul_sum] at h1
    have h2 : (∑ q ∈ Finset.Icc 1 Q, ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) ≤
        16 * (Real.log ((2 * Q : ℕ) : ℝ) + 1) ^ 2 := sum_divisors_div_totient_two_mul_le (by omega : 1 ≤ Q)
    have h2Q : ((2 * Q : ℕ) : ℝ) = (Q4 : ℝ) := by dsimp only [Q, Q4]; push_cast; ring
    rw [h2Q] at h2
    calc _ ≤ (360 * (M : ℝ)) * (16 * (Real.log (Q4 : ℝ) + 1) ^ 2) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = 5760 * (M : ℝ) * (Real.log (Q4 : ℝ) + 1) ^ 2 := by ring
  have hS2 : S2 ≤ 46080 * T7 := by
    have hS2_eq : S2 = (8 * (H : ℝ) ^ 2 * (Real.log (Q4 : ℝ) + 1) * (W : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1)) *
        (∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
          if Nat.Coprime lam₂ q then
            (gaussPairMult2 M q lam₂ : ℝ) * (((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ))
          else 0) := by
      dsimp only [S2]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun lam₂ _ => by split_ifs <;> ring
    rw [hS2_eq]
    calc _ ≤ (8 * (H : ℝ) ^ 2 * (Real.log (Q4 : ℝ) + 1) * (W : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1)) *
          (5760 * (M : ℝ) * (Real.log (Q4 : ℝ) + 1) ^ 2) := mul_le_mul_of_nonneg_left htau_sum (by positivity)
      _ = 46080 * T7 := by dsimp only [T7]; ring
  have hS3 : S3 ≤ 368640 * T5 := by
    have hS3_eq : S3 = (64 * (H : ℝ) * (W : ℝ) ^ 2) *
        (∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
          if Nat.Coprime lam₂ q then
            (gaussPairMult2 M q lam₂ : ℝ) * (((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ))
          else 0) := by
      dsimp only [S3]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun lam₂ _ => by split_ifs <;> ring
    rw [hS3_eq]
    calc _ ≤ (64 * (H : ℝ) * (W : ℝ) ^ 2) * (5760 * (M : ℝ) * (Real.log (Q4 : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left htau_sum (by positivity)
      _ = 368640 * T5 := by dsimp only [T5]; ring
  have hS4_single : ∀ (j₁ j₂ : ℕ), j₁ < H → j₂ < H →
      (∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
        (if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) else 0) *
          ∑ u ∈ sqRoots (2 * q) lam₂, pairErr (subRoughs X z₀ H j₁) (subRoughs X z₀ H j₂) (2 * q) u) ≤
      Real.sqrt (691200 * Cd * C_pair) *
        Real.sqrt ((Q4 : ℝ) ^ ε * (M : ℝ) ^ 2 * (Real.log (Q : ℝ) + 1) * offdiagL2Term ε X z₀ M k Q₀) := by
    intro j₁ j₂ hj₁ hj₂
    set A₁ := subRoughs X z₀ H j₁
    set A₂ := subRoughs X z₀ H j₂
    set w : ℕ → ℕ → ℝ := fun q lam₂ => if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) else 0
    have hw_nn : ∀ q lam₂, 0 ≤ w q lam₂ := fun q lam₂ => by dsimp only [w]; split_ifs; positivity; exact le_rfl
    have hw_le : ∀ q lam₂, w q lam₂ ≤ (gaussPairMult M q (lam₂ % q) : ℝ) := fun q lam₂ => by
      dsimp only [w]; split_ifs; exact_mod_cast gaussPairMult2_le_gaussPairMult M q lam₂; exact Nat.cast_nonneg _
    have hcs := sum_weighted_sqRoots_err_sq_le hε hCd_pos hdiv hM (by norm_num : 1 ≤ 1) A₁ A₂ w hw_nn hw_le
    have hfilt : (Finset.Icc 1 (2 * M)).filter (fun q => 1 ∣ q) = Finset.Icc 1 Q := by ext q; simp [Q]
    rw [hfilt] at hcs
    have hl2 := hpair X z₀ H j₁ j₂ k Q₀ Q4 hX (by omega) hH hj₁ hj₂ hQ₀ (by omega) A₁ A₂ (Or.inr rfl) (Or.inr rfl)
    have hB_l2_nn : 0 ≤ offdiagL2Term ε X z₀ M k Q₀ := by
      unfold offdiagL2Term
      have hP2_ge1 : (1 : ℝ) ≤ (P₂ : ℝ) := by
        have := (box_params_ge hX).1; have := (box_params_ge hX).2.1; exact_mod_cast (by omega : 1 ≤ P₂)
      have hQ0_ge1 : (1 : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q₀)
      have hlogP2_nn : 0 ≤ Real.log (P₂ : ℝ) + 1 := by linarith [Real.log_nonneg hP2_ge1]
      have hlogQ0_nn : 0 ≤ Real.log (Q₀ : ℝ) + 1 := by linarith [Real.log_nonneg hQ0_ge1]
      positivity
    have hl2' : (∑ m ∈ Finset.Icc 1 (4 * M),
        ∑ u ∈ (Finset.range m).filter (fun u => Nat.Coprime u m),
          ((setPairCount A₁ A₂ m u : ℝ) -
            ((coprimeCard A₁ m : ℝ) * (coprimeCard A₂ m : ℝ)) / (Nat.totient m : ℝ)) ^ 2) ≤
        C_pair * offdiagL2Term ε X z₀ M k Q₀ := by
      have hrew : C_pair * offdiagL2Term ε X z₀ M k Q₀ =
          C_pair * (Q4 : ℝ) ^ (3 * ε) * (Real.log (Q4 : ℝ) + 1) *
            ((Q₀ : ℝ) ^ 6 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (P₂ : ℝ) ^ ((25 : ℝ) / 8) +
              (Q₀ : ℝ) * ((P₂ : ℝ) * E) ^ 4 +
              (Q₀ : ℝ) * (Real.log (P₂ : ℝ) + 1) * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4 +
              (P₂ : ℝ) ^ (6 * ε) * ((P₂ : ℝ) ^ 4 / (Q₀ : ℝ) + (Q4 : ℝ) * (P₂ : ℝ) ^ 2) +
              (Q4 : ℝ) * (Real.log (Q4 : ℝ) + 1) ^ 4) := by
        unfold offdiagL2Term; dsimp only [P₂, Q4, E]; ring
      rw [hrew]; exact hl2
    have hsq_le : (∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
        w q lam₂ * ∑ u ∈ sqRoots (2 * q) lam₂, pairErr A₁ A₂ (2 * q) u) ^ 2 ≤
        (691200 * Cd * C_pair) * ((Q4 : ℝ) ^ ε * (M : ℝ) ^ 2 *
          (Real.log (Q : ℝ) + 1) * offdiagL2Term ε X z₀ M k Q₀) := by
      have hfac_nn : 0 ≤ 4 * Cd * ((4 * M : ℕ) : ℝ) ^ ε *
          (172800 * (M : ℝ) ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1) / ((1 : ℕ) : ℝ)) := by
        have : 0 ≤ Real.log ((2 * M : ℕ) : ℝ) + 1 := hlogQ_nn; positivity
      refine (hcs.trans (mul_le_mul_of_nonneg_left hl2' hfac_nn)).trans_eq ?_
      simp only [Nat.cast_one, div_one]; ring
    have hprod_nn : 0 ≤ (Q4 : ℝ) ^ ε * (M : ℝ) ^ 2 * (Real.log (Q : ℝ) + 1) * offdiagL2Term ε X z₀ M k Q₀ := by
      positivity
    have hsq_rhs : (Real.sqrt (691200 * Cd * C_pair) *
        Real.sqrt ((Q4 : ℝ) ^ ε * (M : ℝ) ^ 2 * (Real.log (Q : ℝ) + 1) * offdiagL2Term ε X z₀ M k Q₀)) ^ 2 =
        (691200 * Cd * C_pair) * ((Q4 : ℝ) ^ ε * (M : ℝ) ^ 2 *
          (Real.log (Q : ℝ) + 1) * offdiagL2Term ε X z₀ M k Q₀) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hprod_nn]
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) (by rw [hsq_rhs]; exact hsq_le)
  have hS4 : S4 ≤ K_l2 * T6 := by
    have hS4_rew : S4 = 2 * ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
        ∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
          (if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) else 0) *
            ∑ u ∈ sqRoots (2 * q) lam₂, pairErr (subRoughs X z₀ H j₁) (subRoughs X z₀ H j₂) (2 * q) u := by
      dsimp only [S4]
      have h1 : ∀ q lam₂, (if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) *
          (2 * ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H, ∑ u ∈ sqRoots (2 * q) lam₂,
            pairErr (subRoughs X z₀ H j₁) (subRoughs X z₀ H j₂) (2 * q) u) else 0) =
          2 * ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
            (if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) else 0) *
              ∑ u ∈ sqRoots (2 * q) lam₂, pairErr (subRoughs X z₀ H j₁) (subRoughs X z₀ H j₂) (2 * q) u := by
        intro q lam₂
        by_cases hc : Nat.Coprime lam₂ q
        · rw [if_pos hc, if_pos hc]; simp_rw [← Finset.mul_sum]; ring
        · rw [if_neg hc, if_neg hc]; simp
      simp_rw [h1, ← Finset.mul_sum]
      congr 1
      have hpush : ∀ q lam₂,
          (if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) else 0) *
            (∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
              ∑ u ∈ sqRoots (2 * q) lam₂, pairErr (subRoughs X z₀ H j₁) (subRoughs X z₀ H j₂) (2 * q) u) =
          ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
            (if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) else 0) *
              ∑ u ∈ sqRoots (2 * q) lam₂, pairErr (subRoughs X z₀ H j₁) (subRoughs X z₀ H j₂) (2 * q) u := by
        intro q lam₂; simp_rw [Finset.mul_sum]
      simp_rw [hpush]
      calc (∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
              ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
                (if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) else 0) *
                  ∑ u ∈ sqRoots (2 * q) lam₂, pairErr (subRoughs X z₀ H j₁) (subRoughs X z₀ H j₂) (2 * q) u)
          = ∑ q ∈ Finset.Icc 1 Q, ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
              ∑ lam₂ ∈ Finset.range (2 * q),
                (if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) else 0) *
                  ∑ u ∈ sqRoots (2 * q) lam₂, pairErr (subRoughs X z₀ H j₁) (subRoughs X z₀ H j₂) (2 * q) u := by
            refine Finset.sum_congr rfl fun q _ => ?_
            calc (∑ lam₂ ∈ Finset.range (2 * q), ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
                    (if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) else 0) *
                      ∑ u ∈ sqRoots (2 * q) lam₂, pairErr (subRoughs X z₀ H j₁) (subRoughs X z₀ H j₂) (2 * q) u)
                = ∑ j₁ ∈ Finset.range H, ∑ lam₂ ∈ Finset.range (2 * q), ∑ j₂ ∈ Finset.range H,
                    (if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) else 0) *
                      ∑ u ∈ sqRoots (2 * q) lam₂, pairErr (subRoughs X z₀ H j₁) (subRoughs X z₀ H j₂) (2 * q) u :=
                  Finset.sum_comm
              _ = ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H, ∑ lam₂ ∈ Finset.range (2 * q),
                    (if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) else 0) *
                      ∑ u ∈ sqRoots (2 * q) lam₂, pairErr (subRoughs X z₀ H j₁) (subRoughs X z₀ H j₂) (2 * q) u :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ j₁ ∈ Finset.range H, ∑ q ∈ Finset.Icc 1 Q, ∑ j₂ ∈ Finset.range H,
              ∑ lam₂ ∈ Finset.range (2 * q),
                (if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) else 0) *
                  ∑ u ∈ sqRoots (2 * q) lam₂, pairErr (subRoughs X z₀ H j₁) (subRoughs X z₀ H j₂) (2 * q) u :=
            Finset.sum_comm
        _ = ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H, ∑ q ∈ Finset.Icc 1 Q,
              ∑ lam₂ ∈ Finset.range (2 * q),
                (if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) else 0) *
                  ∑ u ∈ sqRoots (2 * q) lam₂, pairErr (subRoughs X z₀ H j₁) (subRoughs X z₀ H j₂) (2 * q) u :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hS4_rew]
    calc 2 * ∑ j₁ ∈ Finset.range H, ∑ j₂ ∈ Finset.range H,
          ∑ q ∈ Finset.Icc 1 Q, ∑ lam₂ ∈ Finset.range (2 * q),
            (if Nat.Coprime lam₂ q then (gaussPairMult2 M q lam₂ : ℝ) else 0) *
              ∑ u ∈ sqRoots (2 * q) lam₂, pairErr (subRoughs X z₀ H j₁) (subRoughs X z₀ H j₂) (2 * q) u
        ≤ 2 * ∑ _j₁ ∈ Finset.range H, ∑ _j₂ ∈ Finset.range H,
            (Real.sqrt (691200 * Cd * C_pair) *
              Real.sqrt ((Q4 : ℝ) ^ ε * (M : ℝ) ^ 2 * (Real.log (Q : ℝ) + 1) * offdiagL2Term ε X z₀ M k Q₀)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j₁ hj₁ => Finset.sum_le_sum fun j₂ hj₂ =>
            hS4_single j₁ j₂ (Finset.mem_range.mp hj₁) (Finset.mem_range.mp hj₂)) (by norm_num)
      _ = K_l2 * T6 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          dsimp only [K_l2, T6]; ring
  have hT1_nn : 0 ≤ T1 := by positivity
  have hT2_nn : 0 ≤ T2 := by positivity
  have hT3_nn : 0 ≤ T3 := by
    have hP2_ge1 : (1 : ℝ) ≤ (P₂ : ℝ) := by
      have := (box_params_ge hX).1; have := (box_params_ge hX).2.1; exact_mod_cast (by omega : 1 ≤ P₂)
    have hlogP2_nn : 0 ≤ Real.log (P₂ : ℝ) + 1 := by linarith [Real.log_nonneg hP2_ge1]
    have hlogz0_nn : 0 ≤ Real.log (z₀ : ℝ) + 1 := by
      linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z₀) : (1 : ℝ) ≤ (z₀ : ℝ))]
    positivity
  have hT4_nn : 0 ≤ T4 := by positivity
  have hT5_nn : 0 ≤ T5 := by positivity
  have hT6_nn : 0 ≤ T6 := by positivity
  have hT7_nn : 0 ≤ T7 := by positivity
  have hC2 : (184320 : ℝ) ≤ C_off := by
    have h1 : (184320 : ℝ) = 2 * 92160 := by norm_num
    rw [h1]; exact le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
      (le_trans (le_max_left _ _) (le_max_left _ _))
  have hC1 : (38880 : ℝ) ≤ C_off := le_trans (by norm_num) hC2
  have hC3 : 2 * C_nc ≤ C_off :=
    le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
      (le_trans (le_max_left _ _) (le_max_left _ _))
  have hC5 : (368640 : ℝ) ≤ C_off := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC6 : K_l2 ≤ C_off := le_max_right _ _
  have hC7 : (46080 : ℝ) ≤ C_off := le_trans (by norm_num) hC5
  rw [hpos_eq]
  calc (∑ w₁ ∈ primaryPrimitiveSet M,
        ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          |(∑ z ∈ zBox X M, gaussPosWeight X z₀ w₁ z * gaussPosWeight X z₀ w₂ z) -
            canonicalPairMainTerm X z₀ H w₁ w₂|)
      ≤ S1 + S2 + S3 + S4 := hgroup.trans_eq hsplit4
    _ ≤ (38880 * T1 + 184320 * T2 + (2 * C_nc) * T3) + 46080 * T7 + 368640 * T5 + K_l2 * T6 := by
        linarith
    _ ≤ (C_off * T1 + C_off * T2 + C_off * T3) + C_off * T7 + C_off * T5 + C_off * T6 + C_off * T4 := by
        nlinarith
    _ = C_off * ((T1 + T2 + T3 + T4 + T5 + T6) + T7) := by ring

end CanonicalPairMainTerm

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
