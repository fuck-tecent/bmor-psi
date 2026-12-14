import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPositivityAssemblyTypeIExt
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.BoxRoughTypeI

/-!
# Extended Type I Estimate for Coprime-Filtered `boxRoughCount`

Proves the dyadic and full extended Type I remainder bound up to `D <= floor(X^(51/100))`
for the coprime-filtered `boxRoughCount` sum:
`copRoughCount X z₀ d = ∑ b ∈ (boxRoughs X z₀).filter (Nat.Coprime · d), countEvenCong (b^2) d (boxK X)`.
-/

open scoped BigOperators

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

/-- Coprime-filtered congruence count for `boxRoughs X z₀` modulo `d`. -/
noncomputable def copRoughCount (X z₀ d : ℕ) : ℕ :=
  ∑ b ∈ (boxRoughs X z₀).filter (fun b => Nat.Coprime b d),
    countEvenCong (b ^ 2) d (boxK X)

section CoprimeTypeIHelpers

/-- Elementary harmonic-sqrt sum bound: `∑_{g=1}^G 1 / sqrt g <= 2 * sqrt G`. -/
lemma sum_inv_sqrt_Icc_le (G : ℕ) :
    (∑ g ∈ Finset.Icc 1 G, (1 : ℝ) / Real.sqrt (g : ℝ)) ≤ 2 * Real.sqrt (G : ℝ) := by
  induction G with
  | zero => simp
  | succ G ih =>
    have hIcc : Finset.Icc 1 (G + 1) = insert (G + 1) (Finset.Icc 1 G) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hstep : (1 : ℝ) / Real.sqrt ((G + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((G + 1 : ℕ) : ℝ) - 2 * Real.sqrt (G : ℝ) := by
      have hG1_pos : (0 : ℝ) < ((G + 1 : ℕ) : ℝ) := by positivity
      have hs1_pos : 0 < Real.sqrt ((G + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hG1_pos
      have hsG_le : Real.sqrt (G : ℝ) ≤ Real.sqrt ((G + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ G)
      have hdiff : (Real.sqrt ((G + 1 : ℕ) : ℝ) - Real.sqrt (G : ℝ)) *
          (Real.sqrt ((G + 1 : ℕ) : ℝ) + Real.sqrt (G : ℝ)) = 1 := by
        have h1 : Real.sqrt ((G + 1 : ℕ) : ℝ) ^ 2 = ((G + 1 : ℕ) : ℝ) :=
          Real.sq_sqrt hG1_pos.le
        have h2 : Real.sqrt (G : ℝ) ^ 2 = (G : ℝ) := Real.sq_sqrt (Nat.cast_nonneg G)
        push_cast at h1 ⊢
        nlinarith
      have hsum_le : Real.sqrt ((G + 1 : ℕ) : ℝ) + Real.sqrt (G : ℝ) ≤
          2 * Real.sqrt ((G + 1 : ℕ) : ℝ) := by linarith
      rw [div_le_iff₀ hs1_pos]
      nlinarith [Real.sqrt_nonneg (G : ℝ)]
    linarith

/-- Elementary tail bound `∑_{k=G}^M 1 / k^2 <= 2 / G` for `1 <= G`. -/
lemma sum_inv_sq_Icc_le {G M : ℕ} (hG : 1 ≤ G) :
    (∑ k ∈ Finset.Icc G M, (1 : ℝ) / ((k : ℝ) ^ 2)) ≤ 2 / (G : ℝ) := by
  by_cases hGM : G ≤ M
  · have hG_pos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG
    have hsplit : Finset.Icc G M = insert G (Finset.Icc (G + 1) M) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have htail : (∑ k ∈ Finset.Icc (G + 1) M, (1 : ℝ) / ((k : ℝ) ^ 2)) ≤
        ∑ k ∈ Finset.Icc (G + 1) M, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ)) := by
      apply Finset.sum_le_sum; intro k hk
      have hk1 : G + 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
      have hkm1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      rw [hkm1_cast]
      have hsub_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      rw [div_sub_div _ _ hsub_pos.ne' hk_pos.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have htele : (∑ k ∈ Finset.Icc (G + 1) M,
        ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ))) ≤ (1 : ℝ) / (G : ℝ) := by
      have h1 : ∀ n : ℕ, G ≤ n →
          (∑ k ∈ Finset.Icc (G + 1) n,
            ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ))) =
          (1 : ℝ) / (G : ℝ) - (1 : ℝ) / (n : ℝ) := by
        intro n hn
        induction n with
        | zero => omega
        | succ r ihr =>
          by_cases hr : G ≤ r
          · have hIr : Finset.Icc (G + 1) (r + 1) = insert (r + 1) (Finset.Icc (G + 1) r) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIr, Finset.sum_insert (by simp), ihr hr]
            simp only [Nat.add_sub_cancel]
            ring
          · have hGr : r + 1 = G := by omega
            rw [hGr]
            have hempty : Finset.Icc (G + 1) G = ∅ := by
              ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
            rw [hempty, Finset.sum_empty, sub_self]
      rw [h1 M hGM]
      have hM_nn : (0 : ℝ) ≤ (1 : ℝ) / (M : ℝ) := by positivity
      linarith
    have hGsq : (1 : ℝ) / ((G : ℝ) ^ 2) ≤ (1 : ℝ) / (G : ℝ) := by
      have hG1 : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG
      rw [div_le_div_iff₀ (by positivity) hG_pos]; nlinarith
    have htwo : (1 : ℝ) / (G : ℝ) + (1 : ℝ) / (G : ℝ) = 2 / (G : ℝ) := by ring
    linarith
  · have hempty : Finset.Icc G M = ∅ := by
      ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty]; positivity

/-- Tail bound for `∑_{g ∈ oddSqfModuli M, G < g} rho g / g^2 <= 5 * (log M + 1) / G`. -/
lemma sum_rho_div_sq_tail_le_aux {G M : ℕ} (hG : 1 ≤ G) (hM : 1 ≤ M) :
    (∑ g ∈ (oddSqfModuli M).filter (fun g => G < g),
      (rho g : ℝ) / ((g : ℝ) ^ 2)) ≤
    5 * (Real.log (M : ℝ) + 1) / (G : ℝ) := by
  have hG_pos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hlogM_ge1 : 1 ≤ Real.log (M : ℝ) + 1 := by
    linarith [Real.log_nonneg (by exact_mod_cast hM : (1 : ℝ) ≤ (M : ℝ))]
  by_cases hGM : G < M
  · -- Rewrite `1 / g^2 = 1 / M^2 + ∑_{k=g}^{M-1} (1 / k^2 - 1 / (k+1)^2)`
    have htele_g : ∀ g : ℕ, 1 ≤ g → g ≤ M →
        (1 : ℝ) / ((g : ℝ) ^ 2) =
        (1 : ℝ) / ((M : ℝ) ^ 2) +
        ∑ k ∈ Finset.Icc g (M - 1),
          ((1 : ℝ) / ((k : ℝ) ^ 2) - (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2)) := by
      intro g hg hgM
      have hind : ∀ n : ℕ, g ≤ n →
          (∑ k ∈ Finset.Icc g (n - 1),
            ((1 : ℝ) / ((k : ℝ) ^ 2) - (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2))) =
          (1 : ℝ) / ((g : ℝ) ^ 2) - (1 : ℝ) / ((n : ℝ) ^ 2) := by
        intro n hn
        induction n with
        | zero => omega
        | succ r ihr =>
          by_cases hr : g ≤ r
          · have hIr : Finset.Icc g r = insert r (Finset.Icc g (r - 1)) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            simp only [Nat.add_sub_cancel]
            rw [hIr, Finset.sum_insert (by simp; omega), ihr hr]
            ring
          · have hgr : g = r + 1 := by omega
            subst hgr
            have hempty : Finset.Icc (r + 1) r = ∅ := by
              ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
            simp only [Nat.add_sub_cancel, hempty, Finset.sum_empty, sub_self]
      linarith [hind M hgM]
    set S := (oddSqfModuli M).filter (fun g => G < g)
    have hrew : (∑ g ∈ S, (rho g : ℝ) / ((g : ℝ) ^ 2)) =
        ((1 : ℝ) / ((M : ℝ) ^ 2)) * (∑ g ∈ S, (rho g : ℝ)) +
        ∑ k ∈ Finset.Icc (G + 1) (M - 1),
          ((1 : ℝ) / ((k : ℝ) ^ 2) - (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2)) *
            (∑ g ∈ S.filter (fun g => g ≤ k), (rho g : ℝ)) := by
      have h1 : (∑ g ∈ S, (rho g : ℝ) / ((g : ℝ) ^ 2)) =
          ∑ g ∈ S, ((rho g : ℝ) * ((1 : ℝ) / ((M : ℝ) ^ 2)) +
            ∑ k ∈ Finset.Icc g (M - 1),
              (rho g : ℝ) * ((1 : ℝ) / ((k : ℝ) ^ 2) - (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2))) := by
        apply Finset.sum_congr rfl; intro g hg
        simp only [S, oddSqfModuli, Finset.mem_filter, Finset.mem_Icc] at hg
        rw [div_eq_mul_inv, ← one_div, htele_g g hg.1.1.1 hg.1.1.2, mul_add, Finset.mul_sum]
      rw [h1, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro g _; ring
      · have hswap : (∑ g ∈ S, ∑ k ∈ Finset.Icc g (M - 1),
            (rho g : ℝ) * ((1 : ℝ) / ((k : ℝ) ^ 2) - (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2))) =
            ∑ g ∈ S, ∑ k ∈ Finset.Icc (G + 1) (M - 1),
              if g ≤ k then
                (rho g : ℝ) * ((1 : ℝ) / ((k : ℝ) ^ 2) - (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2))
              else 0 := by
          apply Finset.sum_congr rfl; intro g hg
          have hgG : G + 1 ≤ g := (Finset.mem_filter.mp hg).2
          rw [← Finset.sum_filter]
          apply Finset.sum_congr
          · ext k; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
          · intro k _; rfl
        rw [hswap, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k _
        rw [Finset.mul_sum, ← Finset.sum_filter]
        apply Finset.sum_congr rfl; intro g _; ring
    rw [hrew]
    -- Term 1: `(1 / M^2) * sum_{g in S} rho g <= (log M + 1) / M <= (log M + 1) / G`
    have hT1 : ((1 : ℝ) / ((M : ℝ) ^ 2)) * (∑ g ∈ S, (rho g : ℝ)) ≤
        (Real.log (M : ℝ) + 1) / (G : ℝ) := by
      have hsub : S ⊆ oddSqfModuli M := Finset.filter_subset _ _
      have hsum_le : (∑ g ∈ S, (rho g : ℝ)) ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)).trans
          (sum_rho_oddSqf_le hM)
      have hGM_r : (G : ℝ) ≤ (M : ℝ) := by exact_mod_cast hGM.le
      calc ((1 : ℝ) / ((M : ℝ) ^ 2)) * (∑ g ∈ S, (rho g : ℝ))
          ≤ ((1 : ℝ) / ((M : ℝ) ^ 2)) * ((M : ℝ) * (Real.log (M : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (Real.log (M : ℝ) + 1) / (M : ℝ) := by field_simp [hM_pos.ne']
        _ ≤ (Real.log (M : ℝ) + 1) / (G : ℝ) :=
            div_le_div_of_nonneg_left (by linarith) hG_pos hGM_r
    -- Term 2: `<= 2 * (log M + 1) * ∑_{k=G+1}^{M-1} 1 / k^2 <= 4 * (log M + 1) / G`
    have hT2 : (∑ k ∈ Finset.Icc (G + 1) (M - 1),
          ((1 : ℝ) / ((k : ℝ) ^ 2) - (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2)) *
            (∑ g ∈ S.filter (fun g => g ≤ k), (rho g : ℝ))) ≤
        4 * (Real.log (M : ℝ) + 1) / (G : ℝ) := by
      have hper_k : ∀ k ∈ Finset.Icc (G + 1) (M - 1),
          ((1 : ℝ) / ((k : ℝ) ^ 2) - (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2)) *
            (∑ g ∈ S.filter (fun g => g ≤ k), (rho g : ℝ)) ≤
          2 * (Real.log (M : ℝ) + 1) * ((1 : ℝ) / ((k : ℝ) ^ 2)) := by
        intro k hk
        have hkI := Finset.mem_Icc.mp hk
        have hk1 : 1 ≤ k := by omega
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have hk_le_M : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : k ≤ M)
        have hdiff_le : (1 : ℝ) / ((k : ℝ) ^ 2) - (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2) ≤
            2 / ((k : ℝ) ^ 3) := by
          have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have hk1_eq : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
          rw [hk1_eq, div_sub_div _ _ (by positivity) (by positivity),
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [hk_pos]
        have hdiff_nn : 0 ≤ (1 : ℝ) / ((k : ℝ) ^ 2) - (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2) := by
          have hk_lt : (k : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
            have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
            nlinarith
          have := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num) (by positivity) hk_lt
          linarith
        have hsub_k : S.filter (fun g => g ≤ k) ⊆ oddSqfModuli k := by
          intro g hg
          have hg1 := Finset.mem_filter.mp hg
          have hg2 := Finset.mem_filter.mp hg1.1
          simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc] at hg2 ⊢
          exact ⟨⟨hg2.1.1.1, hg1.2⟩, hg2.1.2⟩
        have hsum_k : (∑ g ∈ S.filter (fun g => g ≤ k), (rho g : ℝ)) ≤
            (k : ℝ) * (Real.log (M : ℝ) + 1) := by
          calc (∑ g ∈ S.filter (fun g => g ≤ k), (rho g : ℝ))
              ≤ ∑ g ∈ oddSqfModuli k, (rho g : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_k (fun _ _ _ => Nat.cast_nonneg _)
            _ ≤ (k : ℝ) * (Real.log (k : ℝ) + 1) := sum_rho_oddSqf_le hk1
            _ ≤ (k : ℝ) * (Real.log (M : ℝ) + 1) := by
                have := Real.log_le_log hk_pos hk_le_M
                nlinarith
        calc ((1 : ℝ) / ((k : ℝ) ^ 2) - (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2)) *
              (∑ g ∈ S.filter (fun g => g ≤ k), (rho g : ℝ))
            ≤ (2 / ((k : ℝ) ^ 3)) * ((k : ℝ) * (Real.log (M : ℝ) + 1)) :=
              mul_le_mul hdiff_le hsum_k
                (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) (by positivity)
          _ = 2 * (Real.log (M : ℝ) + 1) * ((1 : ℝ) / ((k : ℝ) ^ 2)) := by
              field_simp [hk_pos.ne']
      calc (∑ k ∈ Finset.Icc (G + 1) (M - 1),
              ((1 : ℝ) / ((k : ℝ) ^ 2) - (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2)) *
                (∑ g ∈ S.filter (fun g => g ≤ k), (rho g : ℝ)))
          ≤ ∑ k ∈ Finset.Icc (G + 1) (M - 1),
              2 * (Real.log (M : ℝ) + 1) * ((1 : ℝ) / ((k : ℝ) ^ 2)) :=
            Finset.sum_le_sum hper_k
        _ = 2 * (Real.log (M : ℝ) + 1) *
              (∑ k ∈ Finset.Icc (G + 1) (M - 1), (1 : ℝ) / ((k : ℝ) ^ 2)) := by
            rw [← Finset.mul_sum]
        _ ≤ 2 * (Real.log (M : ℝ) + 1) * (2 / ((G + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le (by omega)) (by positivity)
        _ ≤ 2 * (Real.log (M : ℝ) + 1) * (2 / (G : ℝ)) := by
            have hle : (2 : ℝ) / ((G + 1 : ℕ) : ℝ) ≤ 2 / (G : ℝ) :=
              div_le_div_of_nonneg_left (by norm_num) hG_pos (by exact_mod_cast Nat.le_succ G)
            exact mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 4 * (Real.log (M : ℝ) + 1) / (G : ℝ) := by ring
    have h5 : (Real.log (M : ℝ) + 1) / (G : ℝ) + 4 * (Real.log (M : ℝ) + 1) / (G : ℝ) =
        5 * (Real.log (M : ℝ) + 1) / (G : ℝ) := by ring
    linarith
  · have hempty : (oddSqfModuli M).filter (fun g => G < g) = ∅ := by
      ext g; simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty,
        iff_false]; omega
    rw [hempty, Finset.sum_empty]; positivity

/-- Tail sum of `rho d * ∑_{g | d, g > G} |(boxRoughs X z₀).filter (g | ·)|` over `oddSqfModuli M`. -/
lemma sum_oddSqf_rho_mul_rough_tail_le {X z₀ M G : ℕ} (hX : 100000 ≤ X)
    (hM : 1 ≤ M) (hG : 1 ≤ G) :
    (∑ d ∈ oddSqfModuli M, (rho d : ℝ) *
      ∑ g ∈ d.divisors.filter (fun g => G < g),
        (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ)) ≤
    5 * (M : ℝ) * (boxP2 X : ℝ) * (Real.log (M : ℝ) + 1) ^ 2 / (G : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hG_pos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG
  have hlogM_ge1 : 1 ≤ Real.log (M : ℝ) + 1 := by
    linarith [Real.log_nonneg (by exact_mod_cast hM : (1 : ℝ) ≤ (M : ℝ))]
  -- Swap `∑ d ∈ oddSqfModuli M` and `∑ g ∈ (oddSqfModuli M).filter (G < ·)`
  have hswap : (∑ d ∈ oddSqfModuli M, (rho d : ℝ) *
        ∑ g ∈ d.divisors.filter (fun g => G < g),
          (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ)) =
      ∑ g ∈ (oddSqfModuli M).filter (fun g => G < g),
        (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ) *
          ∑ d ∈ (oddSqfModuli M).filter (fun d => g ∣ d), (rho d : ℝ) := by
    have h1 : ∀ d ∈ oddSqfModuli M,
        (rho d : ℝ) * (∑ g ∈ d.divisors.filter (fun g => G < g),
          (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ)) =
        ∑ g ∈ (oddSqfModuli M).filter (fun g => G < g),
          if g ∣ d then (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ) * (rho d : ℝ)
          else 0 := by
      intro d hd
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have hset : d.divisors.filter (fun g => G < g) =
          ((oddSqfModuli M).filter (fun g => G < g)).filter (fun g => g ∣ d) := by
        ext g
        simp only [Finset.mem_filter, Nat.mem_divisors, oddSqfModuli, Finset.mem_Icc] at hd ⊢
        constructor
        · rintro ⟨⟨hgd, hd0⟩, hgG⟩
          have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos hgd (by omega)
          have hgM : g ≤ M := (Nat.le_of_dvd (by omega) hgd).trans hd.1.2
          have hg_odd : Odd g := by
            rcases Nat.even_or_odd g with ⟨r, hr⟩ | ho
            · exfalso
              have h2d : 2 ∣ d := dvd_trans ⟨r, by omega⟩ hgd
              rcases hd.2.1 with ⟨t, ht⟩; rcases h2d with ⟨c, hc⟩; omega
            · exact ho
          have hg_sqf : Squarefree g := hd.2.2.squarefree_of_dvd hgd
          exact ⟨⟨⟨⟨hg1, hgM⟩, hg_odd, hg_sqf⟩, hgG⟩, hgd⟩
        · rintro ⟨⟨⟨⟨_, _⟩, _, _⟩, hgG⟩, hgd⟩
          exact ⟨⟨hgd, by omega⟩, hgG⟩
      rw [hset]
      apply Finset.sum_congr rfl; intro g _; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro g _
    rw [← Finset.sum_filter, Finset.mul_sum]
  rw [hswap]
  -- Bound inner sum for each `g ∈ (oddSqfModuli M).filter (G < ·)`
  have hper_g : ∀ g ∈ (oddSqfModuli M).filter (fun g => G < g),
      (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ) *
        (∑ d ∈ (oddSqfModuli M).filter (fun d => g ∣ d), (rho d : ℝ)) ≤
      ((boxP2 X : ℝ) * (M : ℝ) * (Real.log (M : ℝ) + 1)) * ((rho g : ℝ) / ((g : ℝ) ^ 2)) := by
    intro g hg
    have hg1 := Finset.mem_filter.mp hg
    have hgm := hg1.1
    simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc] at hgm
    have hg_pos_n : 1 ≤ g := hgm.1.1
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos_n
    have hcard_b : (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ) ≤
        (boxP2 X : ℝ) / (g : ℝ) := by
      have hc := card_boxRoughs_dvd_le hX hg_pos_n (z₀ := z₀)
      have h1 : (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ) ≤
          ((boxP2 X / g : ℕ) : ℝ) := by exact_mod_cast hc
      have h2 : ((boxP2 X / g : ℕ) : ℝ) ≤ (boxP2 X : ℝ) / (g : ℝ) :=
        Nat.cast_div_le
      exact h1.trans h2
    -- Map `d ↦ d / g` into `oddSqfModuli (M / g)`
    have hinner : (∑ d ∈ (oddSqfModuli M).filter (fun d => g ∣ d), (rho d : ℝ)) ≤
        (rho g : ℝ) * (((M : ℝ) / (g : ℝ)) * (Real.log (M : ℝ) + 1)) := by
      have hsub_cop : (oddSqfModuli M).filter (fun d => g ∣ d) ⊆
          ((oddSqfModuli (M / g)).filter (fun m => Nat.Coprime g m)).image (fun m => g * m) := by
        intro d hd
        have hd1 := Finset.mem_filter.mp hd
        have hdm := hd1.1
        simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc] at hdm
        rcases hd1.2 with ⟨m, rfl⟩
        refine Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
        · simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc]
          have hm1 : 1 ≤ m := by
            by_contra h0
            have hm0 : m = 0 := by omega
            subst hm0; simp at hdm
          have hm_le : m ≤ M / g := (Nat.le_div_iff_mul_le hg_pos_n).mpr (by linarith [hdm.1.2])
          have hm_odd : Odd m := by
            rcases Nat.even_or_odd m with ⟨r, hr⟩ | ho
            · exfalso
              have h2gm : 2 ∣ g * m := dvd_mul_of_dvd_right ⟨r, by omega⟩ g
              rcases hdm.2.1 with ⟨t, ht⟩; rcases h2gm with ⟨c, hc⟩; omega
            · exact ho
          exact ⟨⟨hm1, hm_le⟩, hm_odd, hdm.2.2.squarefree_of_dvd (dvd_mul_left m g)⟩
        · exact Nat.coprime_of_squarefree_mul hdm.2.2
      have hle_cop : (∑ d ∈ (oddSqfModuli M).filter (fun d => g ∣ d), (rho d : ℝ)) ≤
          ∑ m ∈ (oddSqfModuli (M / g)).filter (fun m => Nat.Coprime g m),
            (rho (g * m) : ℝ) := by
        have hinj2 : Set.InjOn (fun m => g * m)
            (↑((oddSqfModuli (M / g)).filter (fun m => Nat.Coprime g m)) : Set ℕ) :=
          fun m₁ _ m₂ _ h => Nat.eq_of_mul_eq_mul_left hg_pos_n h
        calc _ ≤ ∑ d ∈ ((oddSqfModuli (M / g)).filter (fun m => Nat.Coprime g m)).image
                  (fun m => g * m), (rho d : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_cop (fun _ _ _ => Nat.cast_nonneg _)
          _ = _ := Finset.sum_image (fun x hx y hy h => hinj2 hx hy h)
      have hmul_rho : (∑ m ∈ (oddSqfModuli (M / g)).filter (fun m => Nat.Coprime g m),
            (rho (g * m) : ℝ)) ≤
          (rho g : ℝ) * ∑ m ∈ oddSqfModuli (M / g), (rho m : ℝ) := by
        have heq : (∑ m ∈ (oddSqfModuli (M / g)).filter (fun m => Nat.Coprime g m),
              (rho (g * m) : ℝ)) =
            (rho g : ℝ) * ∑ m ∈ (oddSqfModuli (M / g)).filter (fun m => Nat.Coprime g m),
              (rho m : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro m hm
          have hcop := (Finset.mem_filter.mp hm).2
          rw [rho_mul_of_coprime hcop, Nat.cast_mul]
        rw [heq]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      have hMg_sum : (∑ m ∈ oddSqfModuli (M / g), (rho m : ℝ)) ≤
          ((M : ℝ) / (g : ℝ)) * (Real.log (M : ℝ) + 1) := by
        by_cases hMg : 1 ≤ M / g
        · have h1 := sum_rho_oddSqf_le hMg
          have hMg_le : ((M / g : ℕ) : ℝ) ≤ (M : ℝ) / (g : ℝ) := Nat.cast_div_le
          have hMg_le_M : ((M / g : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.div_le_self M g
          have hlog_le : Real.log ((M / g : ℕ) : ℝ) + 1 ≤ Real.log (M : ℝ) + 1 := by
            linarith [Real.log_le_log (by exact_mod_cast hMg) hMg_le_M]
          have hlog_nn : 0 ≤ Real.log ((M / g : ℕ) : ℝ) + 1 := by
            linarith [Real.log_nonneg (by exact_mod_cast hMg : (1 : ℝ) ≤ ((M / g : ℕ) : ℝ))]
          exact h1.trans (mul_le_mul hMg_le hlog_le hlog_nn (by positivity))
        · have hMg0 : M / g = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp hMg)
          rw [hMg0]
          have hempty : oddSqfModuli 0 = ∅ := by
            ext m; simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc,
              Finset.notMem_empty, iff_false]; omega
          rw [hempty, Finset.sum_empty]; positivity
      exact (hle_cop.trans hmul_rho).trans (mul_le_mul_of_nonneg_left hMg_sum (Nat.cast_nonneg _))
    calc (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ) *
          (∑ d ∈ (oddSqfModuli M).filter (fun d => g ∣ d), (rho d : ℝ))
        ≤ ((boxP2 X : ℝ) / (g : ℝ)) *
            ((rho g : ℝ) * (((M : ℝ) / (g : ℝ)) * (Real.log (M : ℝ) + 1))) :=
          mul_le_mul hcard_b hinner (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) (by positivity)
      _ = ((boxP2 X : ℝ) * (M : ℝ) * (Real.log (M : ℝ) + 1)) * ((rho g : ℝ) / ((g : ℝ) ^ 2)) := by
          ring
  calc (∑ g ∈ (oddSqfModuli M).filter (fun g => G < g),
          (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ) *
            ∑ d ∈ (oddSqfModuli M).filter (fun d => g ∣ d), (rho d : ℝ))
      ≤ ∑ g ∈ (oddSqfModuli M).filter (fun g => G < g),
          ((boxP2 X : ℝ) * (M : ℝ) * (Real.log (M : ℝ) + 1)) * ((rho g : ℝ) / ((g : ℝ) ^ 2)) :=
        Finset.sum_le_sum hper_g
    _ = ((boxP2 X : ℝ) * (M : ℝ) * (Real.log (M : ℝ) + 1)) *
          ∑ g ∈ (oddSqfModuli M).filter (fun g => G < g), (rho g : ℝ) / ((g : ℝ) ^ 2) := by
        rw [← Finset.mul_sum]
    _ ≤ ((boxP2 X : ℝ) * (M : ℝ) * (Real.log (M : ℝ) + 1)) *
          (5 * (Real.log (M : ℝ) + 1) / (G : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_rho_div_sq_tail_le_aux hG hM) (by positivity)
    _ = 5 * (M : ℝ) * (boxP2 X : ℝ) * (Real.log (M : ℝ) + 1) ^ 2 / (G : ℝ) := by ring

end CoprimeTypeIHelpers

section DyadicCoprimeTypeI

set_option maxHeartbeats 600000 in
/-- Dyadic extended Type I bound for `copRoughCount X z₀` over `D₀ <= d <= 2 * D₀`. -/
theorem dyadic_boxRoughCount_coprime_typeI_bound {X z₀ D₀ L G : ℕ}
    (hX : 100000 ≤ X) (hD₀ : 1 ≤ D₀) (hL : 1 ≤ L) (h2L : 2 * L < boxK X)
    (hG : 1 ≤ G) (hG_le : G ≤ boxP2 X) :
    let Dset := (oddSqfModuli (2 * D₀)).filter (fun d => D₀ ≤ d)
    let N := (boxP2 X) ^ 2
    let H₀ := max 1 (D₀ / L)
    let log2D := Real.log ((2 * D₀ : ℕ) : ℝ) + 1
    (∑ d ∈ Dset,
      |(copRoughCount X z₀ d : ℝ) -
        ((rho d : ℝ) / (d : ℝ)) * (boxK X : ℝ) *
          (((boxRoughs X z₀).filter (fun b => Nat.Coprime b d)).card : ℝ)|) ≤
      4 * (L : ℝ) * ((boxRoughs X z₀).card : ℝ) * log2D +
      8000 * Real.sqrt ((D₀ : ℝ) * (2 * (boxP2 X : ℝ))) * Real.sqrt (G : ℝ) *
        (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
        (Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + Real.sqrt (D₀ : ℝ)) * log2D ^ 3 +
      50 * (D₀ : ℝ) * (boxP2 X : ℝ) * log2D ^ 3 / (G : ℝ) := by
  intro Dset N H₀ log2D
  have hD0_pos : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hG_pos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG
  have h2D0_ge1 : 1 ≤ 2 * D₀ := by omega
  have hlog_ge1 : 1 ≤ log2D := by
    dsimp only [log2D]
    linarith [Real.log_nonneg (by exact_mod_cast h2D0_ge1 : (1 : ℝ) ≤ ((2 * D₀ : ℕ) : ℝ))]
  have hH0_ge1 : 1 ≤ H₀ := le_max_left 1 _
  have hH0_le_D0 : H₀ ≤ D₀ := max_le hD₀ (Nat.div_le_self D₀ L)
  have hD0_div_L : (D₀ : ℝ) / (L : ℝ) ≤ 2 * (H₀ : ℝ) := by
    have h1 : D₀ ≤ (D₀ / L + 1) * L := by
      have := Nat.div_add_mod D₀ L
      have hlt := Nat.mod_lt D₀ (by omega : 0 < L)
      nlinarith
    have h2 : (D₀ : ℝ) ≤ ((D₀ / L : ℕ) + 1 : ℝ) * (L : ℝ) := by exact_mod_cast h1
    have h3 : ((D₀ / L : ℕ) : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast le_max_right 1 (D₀ / L)
    have h4 : (1 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast hH0_ge1
    rw [div_le_iff₀ hL_pos]; nlinarith
  have hN_ge1 : 1 ≤ N := by
    have hp := box_params_ge hX
    have : 4 ≤ boxP2 X := le_trans hp.1 hp.2.1
    dsimp only [N]; nlinarith
  let w : ℕ → ℝ := fun r =>
    ((1 : ℝ) / ((r : ℝ) * (L : ℝ) ^ 2)) * (min (L : ℝ) ((D₀ : ℝ) / (r : ℝ))) ^ 2
  have hw_nn : ∀ r : ℕ, 0 ≤ w r := fun r => by dsimp only [w]; positivity
  -- Step 1: Pointwise bound for each `d ∈ Dset`
  have hpt_d : ∀ d ∈ Dset,
      |(copRoughCount X z₀ d : ℝ) -
        ((rho d : ℝ) / (d : ℝ)) * (boxK X : ℝ) *
          (((boxRoughs X z₀).filter (fun b => Nat.Coprime b d)).card : ℝ)| ≤
      ((rho d : ℝ) / (d : ℝ)) * (2 * (L : ℝ)) * ((boxRoughs X z₀).card : ℝ) +
      (∑ r ∈ Finset.Icc 1 D₀, w r *
        ((∑ g ∈ Finset.Icc 1 G, ∑ ν ∈ negOneSqRoots d,
            ‖∑ n ∈ Finset.Icc 1 N,
              boxRoughDivSqInd X z₀ g n *
                eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) +
          (rho d : ℝ) *
            ∑ g ∈ d.divisors.filter (fun g => G < g),
              (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ))) := by
    intro d hd
    have hdf := Finset.mem_filter.mp hd
    have hdm := hdf.1
    simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc] at hdm
    have hd1 : 1 ≤ d := hdm.1.1
    have hd_le2 : d ≤ 2 * D₀ := hdm.1.2
    have hd_odd : Odd d := hdm.2.1
    set S := (boxRoughs X z₀).filter (fun b => Nat.Coprime b d)
    have hcop_cast : (copRoughCount X z₀ d : ℝ) =
        ∑ b ∈ S, (countEvenCong (b ^ 2) d (boxK X) : ℝ) := by
      unfold copRoughCount; push_cast; rfl
    rw [hcop_cast]
    have hsand := sum_countEvenCong_rough_coprime_sandwich (X := X) (z₀ := z₀) hd1 hd_odd hL (le_of_lt h2L)
    have hfour_up := abs_smoothedCongSum_rough_sub_main_le (X := X) (z₀ := z₀) (G := G)
      (A := 1 - 2 * (L : ℤ)) (B := (boxK X : ℤ)) hX hd1 hd_odd (by omega) hL
    have hfour_lo := abs_smoothedCongSum_rough_sub_main_le (X := X) (z₀ := z₀) (G := G)
      (A := 1) (B := (boxK X : ℤ) - 2 * (L : ℤ)) hX hd1 hd_odd (by omega) hL
    -- Widen `g ∈ d.divisors.filter (· ≤ G)` to `g ∈ Icc 1 G` and `r ∈ Icc 1 (d/2)` to `Icc 1 D₀`
    have hferr_le : (∑ r ∈ Finset.Icc 1 (d / 2),
        ((1 : ℝ) / ((r : ℝ) * (L : ℝ) ^ 2)) * (min (L : ℝ) ((d : ℝ) / (2 * (r : ℝ)))) ^ 2 *
          ((∑ g ∈ d.divisors.filter (fun g => g ≤ G),
              ∑ ν ∈ negOneSqRoots d,
                ‖∑ n ∈ Finset.Icc 1 N,
                  boxRoughDivSqInd X z₀ g n *
                    eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) +
            (rho d : ℝ) *
              ∑ g ∈ d.divisors.filter (fun g => G < g),
                (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ))) ≤
        ∑ r ∈ Finset.Icc 1 D₀, w r *
          ((∑ g ∈ Finset.Icc 1 G, ∑ ν ∈ negOneSqRoots d,
              ‖∑ n ∈ Finset.Icc 1 N,
                boxRoughDivSqInd X z₀ g n *
                  eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) +
            (rho d : ℝ) *
              ∑ g ∈ d.divisors.filter (fun g => G < g),
                (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ)) := by
      have hsub_r : Finset.Icc 1 (d / 2) ⊆ Finset.Icc 1 D₀ :=
        Finset.Icc_subset_Icc_right (by omega)
      have hsub_g : d.divisors.filter (fun g => g ≤ G) ⊆ Finset.Icc 1 G := by
        intro g hg
        have hg1 := Finset.mem_filter.mp hg
        have hg2 := Nat.mem_divisors.mp hg1.1
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hg2.1 (by omega), hg1.2⟩
      calc _ ≤ ∑ r ∈ Finset.Icc 1 (d / 2), w r *
            ((∑ g ∈ Finset.Icc 1 G, ∑ ν ∈ negOneSqRoots d,
                ‖∑ n ∈ Finset.Icc 1 N,
                  boxRoughDivSqInd X z₀ g n *
                    eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) +
              (rho d : ℝ) *
                ∑ g ∈ d.divisors.filter (fun g => G < g),
                  (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ)) := by
            apply Finset.sum_le_sum; intro r hr
            have hr1 := (Finset.mem_Icc.mp hr).1
            have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
            have hd_div : (d : ℝ) / (2 * (r : ℝ)) ≤ (D₀ : ℝ) / (r : ℝ) := by
              have h1 : (d : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hd_le2
              rw [div_le_div_iff₀ (by positivity) hr_pos]; nlinarith
            have hmin : min (L : ℝ) ((d : ℝ) / (2 * (r : ℝ))) ≤
                min (L : ℝ) ((D₀ : ℝ) / (r : ℝ)) := min_le_min le_rfl hd_div
            have hsq := pow_le_pow_left₀ (le_min (by positivity) (by positivity)) hmin 2
            have hw_le : ((1 : ℝ) / ((r : ℝ) * (L : ℝ) ^ 2)) *
                (min (L : ℝ) ((d : ℝ) / (2 * (r : ℝ)))) ^ 2 ≤ w r :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
            have hg_le : (∑ g ∈ d.divisors.filter (fun g => g ≤ G), ∑ ν ∈ negOneSqRoots d,
                  ‖∑ n ∈ Finset.Icc 1 N,
                    boxRoughDivSqInd X z₀ g n *
                      eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) ≤
                ∑ g ∈ Finset.Icc 1 G, ∑ ν ∈ negOneSqRoots d,
                  ‖∑ n ∈ Finset.Icc 1 N,
                    boxRoughDivSqInd X z₀ g n *
                      eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_g
                (fun _ _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
            exact mul_le_mul hw_le (add_le_add hg_le le_rfl)
              (add_nonneg (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
                (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))))
              (hw_nn r)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub_r (fun r _ _ =>
            mul_nonneg (hw_nn r)
              (add_nonneg (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
                (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)))))
    have hS_card_le : (S.card : ℝ) ≤ ((boxRoughs X z₀).card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    have hup_m : (((boxK X : ℤ) - (1 - 2 * (L : ℤ)) + 1 : ℤ) : ℝ) = (boxK X : ℝ) + 2 * (L : ℝ) := by
      push_cast; ring
    have hlo_m : ((((boxK X : ℤ) - 2 * (L : ℤ)) - 1 + 1 : ℤ) : ℝ) = (boxK X : ℝ) - 2 * (L : ℝ) := by
      push_cast; ring
    rw [hup_m] at hfour_up
    rw [hlo_m] at hfour_lo
    have hsm_le : ((rho d : ℝ) / (d : ℝ)) * (2 * (L : ℝ)) * (S.card : ℝ) ≤
        ((rho d : ℝ) / (d : ℝ)) * (2 * (L : ℝ)) * ((boxRoughs X z₀).card : ℝ) :=
      mul_le_mul_of_nonneg_left hS_card_le (by positivity)
    have hup_b := (abs_le.mp hfour_up).2
    have hlo_b := (abs_le.mp hfour_lo).1
    rw [abs_le]; constructor <;> linarith [hsand.1, hsand.2]
  -- Step 2: Sum over `d ∈ Dset`
  have hsum_step := Finset.sum_le_sum hpt_d
  rw [Finset.sum_add_distrib] at hsum_step
  -- Piece A: Smoothing loss
  have hPieceA : (∑ d ∈ Dset, ((rho d : ℝ) / (d : ℝ)) * (2 * (L : ℝ)) * ((boxRoughs X z₀).card : ℝ)) ≤
      4 * (L : ℝ) * ((boxRoughs X z₀).card : ℝ) * log2D := by
    have hsum_rho : (∑ d ∈ Dset, (rho d : ℝ) / (d : ℝ)) ≤ 2 * log2D := by
      calc (∑ d ∈ Dset, (rho d : ℝ) / (d : ℝ))
          ≤ ∑ d ∈ Dset, (rho d : ℝ) / (D₀ : ℝ) := by
            apply Finset.sum_le_sum; intro d hd
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hD0_pos
              (by exact_mod_cast (Finset.mem_filter.mp hd).2)
        _ = (1 / (D₀ : ℝ)) * ∑ d ∈ Dset, (rho d : ℝ) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; ring
        _ ≤ (1 / (D₀ : ℝ)) * ∑ d ∈ oddSqfModuli (2 * D₀), (rho d : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => Nat.cast_nonneg _)) (by positivity)
        _ ≤ (1 / (D₀ : ℝ)) * (((2 * D₀ : ℕ) : ℝ) * log2D) :=
            mul_le_mul_of_nonneg_left (sum_rho_oddSqf_le h2D0_ge1) (by positivity)
        _ = 2 * log2D := by push_cast; field_simp
    calc (∑ d ∈ Dset, ((rho d : ℝ) / (d : ℝ)) * (2 * (L : ℝ)) * ((boxRoughs X z₀).card : ℝ))
        = (2 * (L : ℝ) * ((boxRoughs X z₀).card : ℝ)) * ∑ d ∈ Dset, (rho d : ℝ) / (d : ℝ) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; ring
      _ ≤ (2 * (L : ℝ) * ((boxRoughs X z₀).card : ℝ)) * (2 * log2D) :=
          mul_le_mul_of_nonneg_left hsum_rho (by positivity)
      _ = 4 * (L : ℝ) * ((boxRoughs X z₀).card : ℝ) * log2D := by ring
  -- Split Piece B into Fourier L2 sum (g <= G) and tail (g > G)
  have hPieceB_split : (∑ d ∈ Dset, ∑ r ∈ Finset.Icc 1 D₀, w r *
        ((∑ g ∈ Finset.Icc 1 G, ∑ ν ∈ negOneSqRoots d,
            ‖∑ n ∈ Finset.Icc 1 N,
              boxRoughDivSqInd X z₀ g n *
                eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) +
          (rho d : ℝ) *
            ∑ g ∈ d.divisors.filter (fun g => G < g),
              (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ))) =
      (∑ g ∈ Finset.Icc 1 G, ∑ r ∈ Finset.Icc 1 D₀, w r * ∑ d ∈ Dset, ∑ ν ∈ negOneSqRoots d,
        ‖∑ n ∈ Finset.Icc 1 N,
          boxRoughDivSqInd X z₀ g n *
            eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) +
      (∑ r ∈ Finset.Icc 1 D₀, w r) *
        (∑ d ∈ Dset, (rho d : ℝ) *
          ∑ g ∈ d.divisors.filter (fun g => G < g),
            (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ)) := by
    rw [Finset.sum_comm]
    have h1 : ∀ r ∈ Finset.Icc 1 D₀,
        (∑ d ∈ Dset, w r * ((∑ g ∈ Finset.Icc 1 G, ∑ ν ∈ negOneSqRoots d,
            ‖∑ n ∈ Finset.Icc 1 N,
              boxRoughDivSqInd X z₀ g n *
                eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) +
          (rho d : ℝ) *
            ∑ g ∈ d.divisors.filter (fun g => G < g),
              (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ))) =
        (∑ g ∈ Finset.Icc 1 G, w r * ∑ d ∈ Dset, ∑ ν ∈ negOneSqRoots d,
            ‖∑ n ∈ Finset.Icc 1 N,
              boxRoughDivSqInd X z₀ g n *
                eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) +
        w r * (∑ d ∈ Dset, (rho d : ℝ) *
          ∑ g ∈ d.divisors.filter (fun g => G < g),
            (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ)) := by
      intro r _
      rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_add]
      congr 1
      rw [Finset.sum_comm, Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_mul]
  -- Piece B1: Fourier L2 sum over `g ∈ Icc 1 G`
  have hPieceB1 : (∑ g ∈ Finset.Icc 1 G, ∑ r ∈ Finset.Icc 1 D₀, w r * ∑ d ∈ Dset, ∑ ν ∈ negOneSqRoots d,
        ‖∑ n ∈ Finset.Icc 1 N,
          boxRoughDivSqInd X z₀ g n *
            eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) ≤
      8000 * Real.sqrt ((D₀ : ℝ) * (2 * (boxP2 X : ℝ))) * Real.sqrt (G : ℝ) *
        (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
        (Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + Real.sqrt (D₀ : ℝ)) * log2D ^ 3 := by
    have hper_g : ∀ g ∈ Finset.Icc 1 G,
        (∑ r ∈ Finset.Icc 1 D₀, w r * ∑ d ∈ Dset, ∑ ν ∈ negOneSqRoots d,
          ‖∑ n ∈ Finset.Icc 1 N,
            boxRoughDivSqInd X z₀ g n *
              eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) ≤
        (4000 * Real.sqrt ((D₀ : ℝ) * (2 * (boxP2 X : ℝ))) *
          (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
          (Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + Real.sqrt (D₀ : ℝ)) * log2D ^ 3) *
          ((1 : ℝ) / Real.sqrt (g : ℝ)) := by
      intro g hg
      have hgI := Finset.mem_Icc.mp hg
      have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hgI.1
      have hg_le_P2 : (g : ℝ) ≤ (boxP2 X : ℝ) := by exact_mod_cast (hgI.2.trans hG_le)
      have hc_l2 : (∑ n ∈ Finset.Icc 1 N, ‖boxRoughDivSqInd X z₀ g n‖ ^ 2) ≤
          2 * (boxP2 X : ℝ) / (g : ℝ) := by
        rw [sum_norm_sq_boxRoughDivSqInd hX]
        have hc := card_boxRoughs_dvd_le hX hgI.1 (z₀ := z₀)
        have h1 : (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ) ≤
            ((boxP2 X / g : ℕ) : ℝ) := by exact_mod_cast hc
        have h2 : ((boxP2 X / g : ℕ) : ℝ) ≤ (boxP2 X : ℝ) / (g : ℝ) := Nat.cast_div_le
        have h3 : (boxP2 X : ℝ) / (g : ℝ) ≤ 2 * (boxP2 X : ℝ) / (g : ℝ) :=
          div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) (boxP2 X)]) hg_pos.le
        exact (h1.trans h2).trans h3
      have hbd := dyadic_fourier_l2_sum_bound_general hN_ge1 hD₀ hL
        (boxRoughDivSqInd X z₀ g) (show (0 : ℝ) ≤ 2 * (boxP2 X : ℝ) / (g : ℝ) by positivity) hc_l2
      have hsqrt_eq : Real.sqrt ((D₀ : ℝ) * (2 * (boxP2 X : ℝ) / (g : ℝ))) =
          Real.sqrt ((D₀ : ℝ) * (2 * (boxP2 X : ℝ))) * ((1 : ℝ) / Real.sqrt (g : ℝ)) := by
        rw [show (D₀ : ℝ) * (2 * (boxP2 X : ℝ) / (g : ℝ)) =
            ((D₀ : ℝ) * (2 * (boxP2 X : ℝ))) / (g : ℝ) by ring,
          Real.sqrt_div (by positivity), div_eq_mul_one_div]
      refine hbd.trans (le_of_eq ?_)
      rw [hsqrt_eq]; ring
    calc _ ≤ ∑ g ∈ Finset.Icc 1 G,
            (4000 * Real.sqrt ((D₀ : ℝ) * (2 * (boxP2 X : ℝ))) *
              (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
              (Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + Real.sqrt (D₀ : ℝ)) * log2D ^ 3) *
              ((1 : ℝ) / Real.sqrt (g : ℝ)) := Finset.sum_le_sum hper_g
      _ = (4000 * Real.sqrt ((D₀ : ℝ) * (2 * (boxP2 X : ℝ))) *
            (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
            (Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + Real.sqrt (D₀ : ℝ)) * log2D ^ 3) *
            ∑ g ∈ Finset.Icc 1 G, (1 : ℝ) / Real.sqrt (g : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (4000 * Real.sqrt ((D₀ : ℝ) * (2 * (boxP2 X : ℝ))) *
            (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
            (Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + Real.sqrt (D₀ : ℝ)) * log2D ^ 3) *
            (2 * Real.sqrt (G : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sqrt_Icc_le G) (by positivity)
      _ = 8000 * Real.sqrt ((D₀ : ℝ) * (2 * (boxP2 X : ℝ))) * Real.sqrt (G : ℝ) *
            (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
            (Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + Real.sqrt (D₀ : ℝ)) * log2D ^ 3 := by ring
  -- Piece B2: `∑ w_r <= 5 * log2D` and tail sum over `Dset`
  have hw_sum : (∑ r ∈ Finset.Icc 1 D₀, w r) ≤ 5 * log2D := by
    have hsplit_r : (∑ r ∈ Finset.Icc 1 D₀, w r) =
        (∑ r ∈ Finset.Icc 1 H₀, w r) + (∑ r ∈ Finset.Icc (H₀ + 1) D₀, w r) := by
      have hdisj : Disjoint (Finset.Icc 1 H₀) (Finset.Icc (H₀ + 1) D₀) :=
        Finset.disjoint_left.mpr (fun r hr1 hr2 => by
          rw [Finset.mem_Icc] at hr1 hr2; omega)
      have hunion : Finset.Icc 1 H₀ ∪ Finset.Icc (H₀ + 1) D₀ = Finset.Icc 1 D₀ := by
        ext r; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      rw [← Finset.sum_union hdisj, hunion]
    rw [hsplit_r]
    have hlo : (∑ r ∈ Finset.Icc 1 H₀, w r) ≤ log2D := by
      have h1 : ∀ r ∈ Finset.Icc 1 H₀, w r ≤ 1 / (r : ℝ) := by
        intro r hr
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
        dsimp only [w]
        have hsq := pow_le_pow_left₀ (le_min (by positivity) (by positivity))
          (min_le_left (L : ℝ) ((D₀ : ℝ) / (r : ℝ))) 2
        calc ((1 : ℝ) / ((r : ℝ) * (L : ℝ) ^ 2)) * (min (L : ℝ) ((D₀ : ℝ) / (r : ℝ))) ^ 2
            ≤ ((1 : ℝ) / ((r : ℝ) * (L : ℝ) ^ 2)) * (L : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = 1 / (r : ℝ) := by field_simp [hL_pos.ne']
      calc _ ≤ ∑ r ∈ Finset.Icc 1 H₀, (1 : ℝ) / (r : ℝ) := Finset.sum_le_sum h1
        _ ≤ Real.log (H₀ : ℝ) + 1 := sum_inv_Icc_le_log_add_one hH0_ge1
        _ ≤ log2D := by
            dsimp only [log2D]
            have hle : (H₀ : ℝ) ≤ ((2 * D₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : H₀ ≤ 2 * D₀)
            linarith [Real.log_le_log (by exact_mod_cast hH0_ge1) hle]
    have hhi : (∑ r ∈ Finset.Icc (H₀ + 1) D₀, w r) ≤ 4 := by
      have h1 : ∀ r ∈ Finset.Icc (H₀ + 1) D₀, w r ≤ 4 * (H₀ : ℝ) ^ 2 / ((r : ℝ) ^ 3) := by
        intro r hr
        have hr_pos : (0 : ℝ) < (r : ℝ) := by
          have := (Finset.mem_Icc.mp hr).1; exact_mod_cast (by omega : 0 < r)
        dsimp only [w]
        have hsq := pow_le_pow_left₀ (le_min (by positivity) (by positivity))
          (min_le_right (L : ℝ) ((D₀ : ℝ) / (r : ℝ))) 2
        have hdl : ((D₀ : ℝ) / (L : ℝ)) ^ 2 ≤ 4 * (H₀ : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hD0_div_L 2; linarith
        calc ((1 : ℝ) / ((r : ℝ) * (L : ℝ) ^ 2)) * (min (L : ℝ) ((D₀ : ℝ) / (r : ℝ))) ^ 2
            ≤ ((1 : ℝ) / ((r : ℝ) * (L : ℝ) ^ 2)) * ((D₀ : ℝ) / (r : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = ((D₀ : ℝ) / (L : ℝ)) ^ 2 / ((r : ℝ) ^ 3) := by ring
          _ ≤ 4 * (H₀ : ℝ) ^ 2 / ((r : ℝ) ^ 3) := div_le_div_of_nonneg_right hdl (by positivity)
      calc _ ≤ ∑ r ∈ Finset.Icc (H₀ + 1) D₀, 4 * (H₀ : ℝ) ^ 2 / ((r : ℝ) ^ 3) :=
            Finset.sum_le_sum h1
        _ = 4 * (H₀ : ℝ) ^ 2 * ∑ r ∈ Finset.Icc (H₀ + 1) D₀, (1 : ℝ) / ((r : ℝ) ^ 3) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
        _ ≤ 4 * (H₀ : ℝ) ^ 2 * (1 / ((H₀ : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (sum_inv_cube_tail_le (M := D₀) hH0_ge1) (by positivity)
        _ = 4 := by
            have hH0_pos : (0 : ℝ) < (H₀ : ℝ) := by exact_mod_cast hH0_ge1
            field_simp [hH0_pos.ne']
    linarith
  have hPieceB2 : (∑ r ∈ Finset.Icc 1 D₀, w r) *
        (∑ d ∈ Dset, (rho d : ℝ) *
          ∑ g ∈ d.divisors.filter (fun g => G < g),
            (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ)) ≤
      50 * (D₀ : ℝ) * (boxP2 X : ℝ) * log2D ^ 3 / (G : ℝ) := by
    have htail_d : (∑ d ∈ Dset, (rho d : ℝ) *
          ∑ g ∈ d.divisors.filter (fun g => G < g),
            (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ)) ≤
        10 * (D₀ : ℝ) * (boxP2 X : ℝ) * log2D ^ 2 / (G : ℝ) := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset (fun d => D₀ ≤ d) (oddSqfModuli (2 * D₀)))
        (f := fun d => (rho d : ℝ) *
          ∑ g ∈ d.divisors.filter (fun g => G < g),
            (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ))
        (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)))
      have hbd := sum_oddSqf_rho_mul_rough_tail_le (X := X) (z₀ := z₀) hX h2D0_ge1 hG
      refine (hsub.trans hbd).trans (le_of_eq ?_)
      have h2D : ((2 * D₀ : ℕ) : ℝ) = 2 * (D₀ : ℝ) := by push_cast; ring
      dsimp only [log2D]; rw [h2D]; ring
    calc _ ≤ (5 * log2D) * (10 * (D₀ : ℝ) * (boxP2 X : ℝ) * log2D ^ 2 / (G : ℝ)) :=
          mul_le_mul hw_sum htail_d
            (Finset.sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _)
              (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))))
            (by positivity)
      _ = 50 * (D₀ : ℝ) * (boxP2 X : ℝ) * log2D ^ 3 / (G : ℝ) := by ring
  linarith [hsum_step, hPieceA, hPieceB_split, hPieceB1, hPieceB2]

end DyadicCoprimeTypeI

section ExtendedCoprimeTypeI

/-- Asymptotic parameter inequalities for the extended coprime Type I theorem at `D <= X^(51/100)`. -/
lemma eventually_rough_extended_params :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let D₁ := Nat.floor ((X : ℝ) ^ ((48 : ℝ) / 100))
      let G := Nat.floor ((X : ℝ) ^ ((4 : ℝ) / 100))
      let logX := Real.log (X : ℝ) + 1
      1 ≤ D₁ ∧
      (1 : ℝ) / 2 * (X : ℝ) ^ ((48 : ℝ) / 100) ≤ (D₁ : ℝ) ∧
      2 * D₁ < boxK X ∧
      1 ≤ G ∧
      (1 : ℝ) / 2 * (X : ℝ) ^ ((4 : ℝ) / 100) ≤ (G : ℝ) ∧
      G ≤ boxP2 X ∧
      2000000 * logX ^ 4 ≤ (X : ℝ) ^ ((1 : ℝ) / 100) := by
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      (100000 : ℝ) ≤ x ∧
      (2 : ℝ) ≤ x ^ ((48 : ℝ) / 100) ∧
      (2 : ℝ) ≤ x ^ ((4 : ℝ) / 100) ∧
      2 * x ^ ((48 : ℝ) / 100) + 5 ≤ x ^ ((1 : ℝ) / 2) / 4 ∧
      x ^ ((4 : ℝ) / 100) + 2 ≤ x ^ ((1 : ℝ) / 4) / 2 ∧
      2000000 * (Real.log x + 1) ^ 4 ≤ x ^ ((1 : ℝ) / 100) := by
    have h1 := Filter.eventually_ge_atTop (100000 : ℝ)
    have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 48 / 100)).eventually_ge_atTop 2
    have h3 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 100)).eventually_ge_atTop 2
    have h4 : ∀ᶠ x : ℝ in Filter.atTop, 2 * x ^ ((48 : ℝ) / 100) + 5 ≤ x ^ ((1 : ℝ) / 2) / 4 := by
      filter_upwards [(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 100)).eventually_ge_atTop 28,
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 48 / 100)).eventually_ge_atTop 1,
        Filter.eventually_gt_atTop (0 : ℝ)] with x hx1 hx2 hx0
      have hmul : x ^ ((48 : ℝ) / 100) * x ^ ((2 : ℝ) / 100) = x ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hx0]; norm_num
      nlinarith
    have h5 : ∀ᶠ x : ℝ in Filter.atTop, x ^ ((4 : ℝ) / 100) + 2 ≤ x ^ ((1 : ℝ) / 4) / 2 := by
      filter_upwards [(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 21 / 100)).eventually_ge_atTop 6,
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 100)).eventually_ge_atTop 1,
        Filter.eventually_gt_atTop (0 : ℝ)] with x hx1 hx2 hx0
      have hmul : x ^ ((4 : ℝ) / 100) * x ^ ((21 : ℝ) / 100) = x ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_add hx0]; norm_num
      nlinarith
    have h6 : ∀ᶠ x : ℝ in Filter.atTop,
        2000000 * (Real.log x + 1) ^ 4 ≤ x ^ ((1 : ℝ) / 100) := by
      have ht := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 400)
      have hbd := ht.bound (show (0 : ℝ) < 1 / 100 by norm_num)
      filter_upwards [hbd, Filter.eventually_ge_atTop (Real.exp 1),
        Filter.eventually_gt_atTop (0 : ℝ)] with x hx hxe hx0
      have hlog_ge1 : 1 ≤ Real.log x := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) hxe
      rw [Real.norm_of_nonneg (by linarith),
        Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx
      have h1 : Real.log x + 1 ≤ 2 * (1 / 100 * x ^ ((1 : ℝ) / 400)) := by linarith
      have hpow := pow_le_pow_left₀ (by linarith) h1 4
      have hr4 : (x ^ ((1 : ℝ) / 400)) ^ 4 = x ^ ((1 : ℝ) / 100) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
      have hmul : (2 * (1 / 100 * x ^ ((1 : ℝ) / 400))) ^ 4 =
          (16 / 100000000 : ℝ) * x ^ ((1 : ℝ) / 100) := by
        rw [mul_pow, mul_pow, hr4]; ring
      rw [hmul] at hpow
      have hnn : 0 ≤ x ^ ((1 : ℝ) / 100) := Real.rpow_nonneg hx0.le _
      nlinarith
    filter_upwards [h1, h2, h3, h4, h5, h6] with x a b c d e f
    exact ⟨a, b, c, d, e, f⟩
  rcases Filter.eventually_atTop.mp hev with ⟨X_r, hXr⟩
  refine ⟨max 100000 (Nat.ceil X_r), le_max_left _ _, fun X hX => ?_⟩
  have hXrX : X_r ≤ (X : ℝ) :=
    (Nat.le_ceil X_r).trans (by exact_mod_cast le_trans (le_max_right _ _) hX)
  rcases hXr (X : ℝ) hXrX with ⟨hX100r, hD1_ge2, hG_ge2, h2D1_r, hG_r, hlog4⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  set D₁ := Nat.floor ((X : ℝ) ^ ((48 : ℝ) / 100))
  set G := Nat.floor ((X : ℝ) ^ ((4 : ℝ) / 100))
  have hD1_ge1 : 1 ≤ D₁ := by
    have : 2 ≤ D₁ := Nat.le_floor hD1_ge2; omega
  have hD1_half : (1 : ℝ) / 2 * (X : ℝ) ^ ((48 : ℝ) / 100) ≤ (D₁ : ℝ) := by
    have hfl := (Nat.sub_one_lt_floor ((X : ℝ) ^ ((48 : ℝ) / 100))).le
    dsimp only [D₁]; linarith
  have hG_ge1 : 1 ≤ G := by
    have : 2 ≤ G := Nat.le_floor hG_ge2; omega
  have hG_half : (1 : ℝ) / 2 * (X : ℝ) ^ ((4 : ℝ) / 100) ≤ (G : ℝ) := by
    have hfl := (Nat.sub_one_lt_floor ((X : ℝ) ^ ((4 : ℝ) / 100))).le
    dsimp only [G]; linarith
  have h2D1_lt : 2 * D₁ < boxK X := by
    unfold boxK
    have hsqrt : (X : ℝ) ^ ((1 : ℝ) / 2) - 1 < (Nat.sqrt X : ℝ) := by
      have hsq : (X : ℝ) < ((Nat.sqrt X : ℝ) + 1) ^ 2 := by
        have := Nat.lt_succ_sqrt X
        exact_mod_cast (by nlinarith : X < (Nat.sqrt X + 1) ^ 2)
      have hsq2 : ((X : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (X : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
      nlinarith [Real.rpow_nonneg hX_pos.le ((1 : ℝ) / 2), (Nat.cast_nonneg (Nat.sqrt X) : (0 : ℝ) ≤ _)]
    have hdiv : (Nat.sqrt X : ℝ) / 4 - 1 < ((Nat.sqrt X / 4 : ℕ) : ℝ) := by
      have := Nat.div_add_mod (Nat.sqrt X) 4
      have hlt := Nat.mod_lt (Nat.sqrt X) (by norm_num : 0 < 4)
      have h1 : (Nat.sqrt X : ℝ) < 4 * ((Nat.sqrt X / 4 : ℕ) : ℝ) + 4 := by exact_mod_cast (by omega : Nat.sqrt X < 4 * (Nat.sqrt X / 4) + 4)
      linarith
    have hD1_le : (D₁ : ℝ) ≤ (X : ℝ) ^ ((48 : ℝ) / 100) := Nat.floor_le (by positivity)
    have hlt_r : (2 * D₁ : ℝ) < ((Nat.sqrt X / 4 : ℕ) : ℝ) := by linarith
    exact_mod_cast hlt_r
  have hG_le : G ≤ boxP2 X := by
    unfold boxP2
    have hfl : (X : ℝ) ^ ((1 : ℝ) / 4) - 1 < (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) :=
      Nat.sub_one_lt_floor _
    have hdiv : (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) / 2 - 1 <
        ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 2 : ℕ) : ℝ) := by
      have := Nat.div_add_mod (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4))) 2
      have hlt := Nat.mod_lt (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4))) (by norm_num : 0 < 2)
      have h1 : (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) <
          2 * ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 2 : ℕ) : ℝ) + 2 := by
        exact_mod_cast (by omega : Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) <
          2 * (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 2) + 2)
      linarith
    have hG_fl : (G : ℝ) ≤ (X : ℝ) ^ ((4 : ℝ) / 100) := Nat.floor_le (by positivity)
    have hle_r : (G : ℝ) ≤ ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 2 : ℕ) : ℝ) := by linarith
    exact_mod_cast hle_r
  exact ⟨hD1_ge1, hD1_half, h2D1_lt, hG_ge1, hG_half, hG_le, hlog4⟩

set_option maxHeartbeats 1200000 in
/-- Extended Type I level of distribution `theta = 51/100` for `copRoughCount X z₀`:
    summed remainder over `oddSqfModuli D` for all `1 <= D <= floor(X^(51/100))`
    is at most `X^(74/100)` for all sufficiently large `X`. -/
theorem boxRoughCount_coprime_typeI_extended :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
      ∀ D : ℕ, 1 ≤ D → D ≤ Nat.floor ((X : ℝ) ^ ((51 : ℝ) / 100)) →
        (∑ d ∈ oddSqfModuli D,
          |(copRoughCount X z₀ d : ℝ) -
            ((rho d : ℝ) / (d : ℝ)) * (boxK X : ℝ) *
              (((boxRoughs X z₀).filter (fun b => Nat.Coprime b d)).card : ℝ)|) ≤
        (X : ℝ) ^ ((74 : ℝ) / 100) := by
  rcases eventually_rough_extended_params with ⟨X₀, hX₀, hparams⟩
  refine ⟨X₀, hX₀, fun X hX => ?_⟩
  intro z₀ D hD hD_le
  have hX100 : 100000 ≤ X := le_trans hX₀ hX
  rcases hparams X hX with ⟨hD1_ge1, hD1_half, h2D1_lt, hG_ge1, hG_half, hG_le, hlog4⟩
  set D₁ := Nat.floor ((X : ℝ) ^ ((48 : ℝ) / 100))
  set G := Nat.floor ((X : ℝ) ^ ((4 : ℝ) / 100))
  set logX := Real.log (X : ℝ) + 1
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_ge1 : 1 ≤ logX := by dsimp only [logX]; linarith [Real.log_nonneg hX_ge1]
  have hD_le_r : (D : ℝ) ≤ (X : ℝ) ^ ((51 : ℝ) / 100) :=
    le_trans (by exact_mod_cast hD_le) (Nat.floor_le (by positivity))
  have hP2_le : (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((25 : ℝ) / 100) := by
    unfold boxP2
    have h1 : (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 2 : ℕ) ≤
        Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) := Nat.div_le_self _ 2
    have h2 : (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
      Nat.floor_le (by positivity)
    have h25 : ((1 : ℝ) / 4) = ((25 : ℝ) / 100) := by norm_num
    rw [← h25]; exact le_trans (by exact_mod_cast h1) h2
  have hcard_le : ((boxRoughs X z₀).card : ℝ) ≤ (X : ℝ) ^ ((25 : ℝ) / 100) := by
    have hsub : boxRoughs X z₀ ⊆ Finset.Icc 1 (boxP2 X) := by
      intro b hb
      have hb' := mem_boxRoughs_iff.mp hb
      have hp := box_params_ge hX100
      have hb1 := Finset.mem_Icc.mp hb'.1
      exact Finset.mem_Icc.mpr ⟨by omega, hb1.2⟩
    have hc : (boxRoughs X z₀).card ≤ boxP2 X := by
      calc (boxRoughs X z₀).card ≤ (Finset.Icc 1 (boxP2 X)).card := Finset.card_le_card hsub
        _ = boxP2 X := by rw [Nat.card_Icc]; omega
    exact le_trans (by exact_mod_cast hc) hP2_le
  let err : ℕ → ℝ := fun d =>
    |(copRoughCount X z₀ d : ℝ) -
      ((rho d : ℝ) / (d : ℝ)) * (boxK X : ℝ) *
        (((boxRoughs X z₀).filter (fun b => Nat.Coprime b d)).card : ℝ)|
  have herr_nn : ∀ d : ℕ, 0 ≤ err d := fun _ => abs_nonneg _
  have hsplit : (∑ d ∈ oddSqfModuli D, err d) =
      (∑ d ∈ (oddSqfModuli D).filter (fun d => d ≤ D₁), err d) +
      (∑ d ∈ (oddSqfModuli D).filter (fun d => ¬ d ≤ D₁), err d) :=
    (Finset.sum_filter_add_sum_filter_not (oddSqfModuli D) (fun d => d ≤ D₁) err).symm
  -- Small moduli `d <= D₁` via pointwise `countEvenCong_sq_bound_of_gcd`
  have hsmall : (∑ d ∈ (oddSqfModuli D).filter (fun d => d ≤ D₁), err d) ≤
      (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 3 := by
    have hsub : (oddSqfModuli D).filter (fun d => d ≤ D₁) ⊆ oddSqfModuli D₁ := by
      intro d hd
      simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc] at hd ⊢
      exact ⟨⟨hd.1.1.1, hd.2⟩, hd.1.2⟩
    have hpt : ∀ d ∈ oddSqfModuli D₁,
        err d ≤ (rho d : ℝ) * ((boxRoughs X z₀).card : ℝ) := by
      intro d hd
      simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc] at hd
      dsimp only [err]
      unfold copRoughCount
      set S := (boxRoughs X z₀).filter (fun b => Nat.Coprime b d)
      have hmain : ((rho d : ℝ) / (d : ℝ)) * (boxK X : ℝ) * (S.card : ℝ) =
          ∑ _b ∈ S, ((rho d : ℝ) / (d : ℝ)) * (boxK X : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      rw [Nat.cast_sum, hmain, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hper_b : ∀ b ∈ S,
          |(countEvenCong (b ^ 2) d (boxK X) : ℝ) - ((rho d : ℝ) / (d : ℝ)) * (boxK X : ℝ)| ≤
          (rho d : ℝ) := by
        intro b hb
        have hcop := (Finset.mem_filter.mp hb).2
        have hbd := abs_countEvenCong_sub_main_le (c := b ^ 2) (d := d) (M := boxK X)
          hd.1.1 hd.2.1 (hcop.pow_left 2)
        rw [show ((rho d : ℝ) / (d : ℝ)) * (boxK X : ℝ) =
            (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ) by ring]
        exact hbd
      calc _ ≤ ∑ _b ∈ S, (rho d : ℝ) := Finset.sum_le_sum hper_b
        _ = (S.card : ℝ) * (rho d : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((boxRoughs X z₀).card : ℝ) * (rho d : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (Nat.cast_nonneg _)
        _ = (rho d : ℝ) * ((boxRoughs X z₀).card : ℝ) := by ring
    have hD1_le : (D₁ : ℝ) ≤ (X : ℝ) ^ ((48 : ℝ) / 100) := Nat.floor_le (by positivity)
    have hD1_le_X : (D₁ : ℝ) ≤ (X : ℝ) := hD1_le.trans (by
      calc (X : ℝ) ^ ((48 : ℝ) / 100) ≤ (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _)
    have hlogD1_le : Real.log (D₁ : ℝ) + 1 ≤ logX := by
      dsimp only [logX]; linarith [Real.log_le_log (by exact_mod_cast hD1_ge1) hD1_le_X]
    have hlogD1_ge1 : 1 ≤ Real.log (D₁ : ℝ) + 1 := by
      linarith [Real.log_nonneg (by exact_mod_cast hD1_ge1 : (1 : ℝ) ≤ (D₁ : ℝ))]
    calc (∑ d ∈ (oddSqfModuli D).filter (fun d => d ≤ D₁), err d)
        ≤ ∑ d ∈ oddSqfModuli D₁, err d :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => herr_nn _)
      _ ≤ ∑ d ∈ oddSqfModuli D₁, (rho d : ℝ) * ((boxRoughs X z₀).card : ℝ) :=
          Finset.sum_le_sum hpt
      _ = (∑ d ∈ oddSqfModuli D₁, (rho d : ℝ)) * ((boxRoughs X z₀).card : ℝ) := by
          rw [← Finset.sum_mul]
      _ ≤ ((D₁ : ℝ) * (Real.log (D₁ : ℝ) + 1)) * ((boxRoughs X z₀).card : ℝ) :=
          mul_le_mul_of_nonneg_right (sum_rho_oddSqf_le hD1_ge1) (Nat.cast_nonneg _)
      _ ≤ ((X : ℝ) ^ ((48 : ℝ) / 100) * logX ^ 3) * (X : ℝ) ^ ((25 : ℝ) / 100) := by
          have hl : Real.log (D₁ : ℝ) + 1 ≤ logX ^ 3 :=
            hlogD1_le.trans (le_self_pow₀ hlogX_ge1 (by norm_num))
          exact mul_le_mul (mul_le_mul hD1_le hl (by linarith) (by positivity))
            hcard_le (Nat.cast_nonneg _) (by positivity)
      _ = (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 3 := by
          have hadd : (X : ℝ) ^ ((48 : ℝ) / 100) * (X : ℝ) ^ ((25 : ℝ) / 100) =
              (X : ℝ) ^ ((73 : ℝ) / 100) := by rw [← Real.rpow_add hX_pos]; norm_num
          rw [show ((X : ℝ) ^ ((48 : ℝ) / 100) * logX ^ 3) * (X : ℝ) ^ ((25 : ℝ) / 100) =
            ((X : ℝ) ^ ((48 : ℝ) / 100) * (X : ℝ) ^ ((25 : ℝ) / 100)) * logX ^ 3 by ring, hadd]
  -- Large moduli `D₁ < d <= D`: cover by dyadic blocks `D₀ = 2^j * D₁` for `j < 2 * Nat.log 2 X + 2`
  have hlarge : (∑ d ∈ (oddSqfModuli D).filter (fun d => ¬ d ≤ D₁), err d) ≤
      1500000 * (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 4 := by
    by_cases hD_gt : D₁ < D
    · set J := Nat.log 2 (D / D₁) + 1
      have hJ_le : (J : ℝ) ≤ 2 * logX := by
        have hD_le_X : D ≤ X := by
          have h1 : (D : ℝ) ≤ (X : ℝ) := hD_le_r.trans (by
            calc (X : ℝ) ^ ((51 : ℝ) / 100) ≤ (X : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
              _ = (X : ℝ) := Real.rpow_one _)
          exact_mod_cast h1
        have hdd_le : D / D₁ ≤ X := (Nat.div_le_self D D₁).trans hD_le_X
        have hlog2 : (Nat.log 2 (D / D₁) : ℝ) ≤ Real.log (X : ℝ) / Real.log 2 := by
          have h2pow : (2 : ℝ) ^ (Nat.log 2 (D / D₁)) ≤ (X : ℝ) := by
            have h1 : 2 ^ Nat.log 2 (D / D₁) ≤ D / D₁ :=
              Nat.pow_log_le_self 2 (by
                have : 1 ≤ D / D₁ := (Nat.le_div_iff_mul_le hD1_ge1).mpr (by omega)
                omega)
            exact_mod_cast h1.trans hdd_le
          have hlg := Real.log_le_log (by positivity) h2pow
          rw [Real.log_pow] at hlg
          exact (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr (by linarith)
        have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hdiv_le : Real.log (X : ℝ) / Real.log 2 ≤ 2 * Real.log (X : ℝ) := by
          rw [div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
          have : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX_ge1
          nlinarith
        dsimp only [J, logX]; push_cast; linarith
      -- Every `d` with `D₁ < d <= D` lies in some dyadic block `j ∈ range J`
      have hcover : (oddSqfModuli D).filter (fun d => ¬ d ≤ D₁) ⊆
          (Finset.range J).biUnion (fun j =>
            (oddSqfModuli (2 * (2 ^ j * D₁))).filter (fun d => 2 ^ j * D₁ ≤ d)) := by
        intro d hd
        have hd1 := Finset.mem_filter.mp hd
        have hdm := hd1.1
        simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc] at hdm
        have hd_gt : D₁ < d := by omega
        set j := Nat.log 2 (d / D₁)
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr ?_, ?_⟩
        · have hle : d / D₁ ≤ D / D₁ := Nat.div_le_div_right hdm.1.2
          have := Nat.log_mono_right hle (b := 2)
          dsimp only [J]; omega
        · simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc]
          have hq_pos : 1 ≤ d / D₁ := (Nat.le_div_iff_mul_le hD1_ge1).mpr (by omega)
          have hlo_j : 2 ^ j ≤ d / D₁ := Nat.pow_log_le_self 2 (by omega)
          have hhi_j : d / D₁ < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) (d / D₁)
          have hlo_d : 2 ^ j * D₁ ≤ d :=
            (Nat.mul_le_mul_right D₁ hlo_j).trans (Nat.div_mul_le_self d D₁)
          have hhi_d : d ≤ 2 * (2 ^ j * D₁) := by
            have h1 : d < (d / D₁ + 1) * D₁ := by
              have := Nat.div_add_mod d D₁
              have hlt := Nat.mod_lt d hD1_ge1
              nlinarith
            have h2 : d / D₁ + 1 ≤ 2 ^ (j + 1) := hhi_j
            have h3 : (d / D₁ + 1) * D₁ ≤ 2 ^ (j + 1) * D₁ := Nat.mul_le_mul_right D₁ h2
            rw [pow_succ'] at h3
            nlinarith
          exact ⟨⟨⟨hdm.1.1, hhi_d⟩, hdm.2.1, hdm.2.2⟩, hlo_d⟩
      have hper_j : ∀ j ∈ Finset.range J,
          (∑ d ∈ (oddSqfModuli (2 * (2 ^ j * D₁))).filter (fun d => 2 ^ j * D₁ ≤ d), err d) ≤
          600000 * (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 3 := by
        intro j hj
        set D₀ := 2 ^ j * D₁
        have hD0_ge_D1 : D₁ ≤ D₀ := by
          have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
          dsimp only [D₀]; nlinarith
        have hD0_ge1 : 1 ≤ D₀ := le_trans hD1_ge1 hD0_ge_D1
        have hD0_le_D : D₀ ≤ D := by
          have hj_lt : j ≤ Nat.log 2 (D / D₁) := by
            have := Finset.mem_range.mp hj; dsimp only [J] at this; omega
          have h1 : 2 ^ j ≤ D / D₁ :=
            (Nat.pow_le_pow_right (by norm_num) hj_lt).trans
              (Nat.pow_log_le_self 2 (by
                have : 1 ≤ D / D₁ := (Nat.le_div_iff_mul_le hD1_ge1).mpr (by omega)
                omega))
          exact (Nat.mul_le_mul_right D₁ h1).trans (Nat.div_mul_le_self D D₁)
        have hD0_le_r : (D₀ : ℝ) ≤ (X : ℝ) ^ ((51 : ℝ) / 100) :=
          le_trans (by exact_mod_cast hD0_le_D) hD_le_r
        have hD0_ge_r : (1 : ℝ) / 2 * (X : ℝ) ^ ((48 : ℝ) / 100) ≤ (D₀ : ℝ) :=
          hD1_half.trans (by exact_mod_cast hD0_ge_D1)
        have hD1_le_r : (D₁ : ℝ) ≤ (X : ℝ) ^ ((48 : ℝ) / 100) := Nat.floor_le (by positivity)
        have hG_le_r : (G : ℝ) ≤ (X : ℝ) ^ ((4 : ℝ) / 100) := Nat.floor_le (by positivity)
        have hdy := dyadic_boxRoughCount_coprime_typeI_bound (X := X) (z₀ := z₀)
          (D₀ := D₀) (L := D₁) (G := G) hX100 hD0_ge1 hD1_ge1 h2D1_lt hG_ge1 hG_le
        set N := (boxP2 X) ^ 2
        set H₀ := max 1 (D₀ / D₁)
        set log2D := Real.log ((2 * D₀ : ℕ) : ℝ) + 1
        have hlog2D_le : log2D ≤ logX := by
          have h2D0_le : ((2 * D₀ : ℕ) : ℝ) ≤ (X : ℝ) := by
            push_cast
            have h1 : (2 : ℝ) * (X : ℝ) ^ ((51 : ℝ) / 100) ≤ (X : ℝ) := by
              have h49 : (2 : ℝ) ≤ (X : ℝ) ^ ((49 : ℝ) / 100) := by
                have hX100_r : (100000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX100
                have h23 : (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3) := by
                  have h8 : (2 : ℝ) ^ (3 : ℕ) ≤ (X : ℝ) := by linarith
                  have hr : ((X : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = (X : ℝ) := by
                    rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
                  exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0)
                    (Real.rpow_nonneg hX_pos.le _) (by linarith)
                exact h23.trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num))
              have hmul : (X : ℝ) ^ ((49 : ℝ) / 100) * (X : ℝ) ^ ((51 : ℝ) / 100) = (X : ℝ) := by
                rw [← Real.rpow_add hX_pos]; norm_num
              nlinarith [Real.rpow_nonneg hX_pos.le ((51 : ℝ) / 100)]
            linarith
          dsimp only [log2D, logX]
          linarith [Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * D₀)) h2D0_le]
        have hlog2D_ge1 : 1 ≤ log2D := by
          dsimp only [log2D]
          linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * D₀) : (1 : ℝ) ≤ ((2 * D₀ : ℕ) : ℝ))]
        have hN_le : (N : ℝ) ≤ (X : ℝ) ^ ((50 : ℝ) / 100) := by
          dsimp only [N]; push_cast
          have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hP2_le 2
          have hr : ((X : ℝ) ^ ((25 : ℝ) / 100)) ^ 2 = (X : ℝ) ^ ((50 : ℝ) / 100) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
          linarith
        have hH0_le : (H₀ : ℝ) ≤ 2 * (X : ℝ) ^ ((3 : ℝ) / 100) := by
          dsimp only [H₀]
          have h1 : (1 : ℝ) ≤ 2 * (X : ℝ) ^ ((3 : ℝ) / 100) := by
            have := Real.one_le_rpow hX_ge1 (by norm_num : (0 : ℝ) ≤ 3 / 100); linarith
          have h2 : ((D₀ / D₁ : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((3 : ℝ) / 100) := by
            have hd1 : ((D₀ / D₁ : ℕ) : ℝ) ≤ (D₀ : ℝ) / (D₁ : ℝ) := Nat.cast_div_le
            have hd2 : (D₀ : ℝ) / (D₁ : ℝ) ≤ (X : ℝ) ^ ((51 : ℝ) / 100) / ((1 : ℝ) / 2 * (X : ℝ) ^ ((48 : ℝ) / 100)) :=
              div_le_div₀ (by positivity) hD0_le_r (by positivity) hD1_half
            have hdiv : (X : ℝ) ^ ((51 : ℝ) / 100) / ((1 : ℝ) / 2 * (X : ℝ) ^ ((48 : ℝ) / 100)) =
                2 * (X : ℝ) ^ ((3 : ℝ) / 100) := by
              have hmul : (X : ℝ) ^ ((48 : ℝ) / 100) * (X : ℝ) ^ ((3 : ℝ) / 100) =
                  (X : ℝ) ^ ((51 : ℝ) / 100) := by rw [← Real.rpow_add hX_pos]; norm_num
              have hne : (X : ℝ) ^ ((48 : ℝ) / 100) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
              field_simp [hne]; linarith
            linarith
          have hmax : (max 1 (D₀ / D₁) : ℕ) = max 1 (D₀ / D₁) := rfl
          rcases max_cases 1 (D₀ / D₁) with ⟨h, _⟩ | ⟨h, _⟩
          · rw [h]; exact_mod_cast h1
          · rw [h]; exact h2
        -- Term 1: `4 * D₁ * |(boxRoughs X z₀)| * log2D <= 4 * X^(73/100) * logX^3`
        have hT1 : 4 * (D₁ : ℝ) * ((boxRoughs X z₀).card : ℝ) * log2D ≤
            4 * (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 3 := by
          have hm1 : (D₁ : ℝ) * ((boxRoughs X z₀).card : ℝ) ≤ (X : ℝ) ^ ((73 : ℝ) / 100) := by
            calc (D₁ : ℝ) * ((boxRoughs X z₀).card : ℝ)
                ≤ (X : ℝ) ^ ((48 : ℝ) / 100) * (X : ℝ) ^ ((25 : ℝ) / 100) :=
                  mul_le_mul hD1_le_r hcard_le (Nat.cast_nonneg _) (by positivity)
              _ = (X : ℝ) ^ ((73 : ℝ) / 100) := by rw [← Real.rpow_add hX_pos]; norm_num
          have hl : log2D ≤ logX ^ 3 := hlog2D_le.trans (le_self_pow₀ hlogX_ge1 (by norm_num))
          have hprod := mul_le_mul hm1 hl (by linarith) (by positivity)
          nlinarith
        -- Term 2: Fourier L2 term `<= 500000 * X^(73/100) * logX^3`
        have hT2 : 8000 * Real.sqrt ((D₀ : ℝ) * (2 * (boxP2 X : ℝ))) * Real.sqrt (G : ℝ) *
              (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
              (Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + Real.sqrt (D₀ : ℝ)) * log2D ^ 3 ≤
            500000 * (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 3 := by
          have hs1 : Real.sqrt ((D₀ : ℝ) * (2 * (boxP2 X : ℝ))) ≤
              2 * (X : ℝ) ^ ((38 : ℝ) / 100) := by
            have h1 : (D₀ : ℝ) * (2 * (boxP2 X : ℝ)) ≤ 4 * ((X : ℝ) ^ ((38 : ℝ) / 100)) ^ 2 := by
              have hr : ((X : ℝ) ^ ((38 : ℝ) / 100)) ^ 2 = (X : ℝ) ^ ((76 : ℝ) / 100) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
              have hm : (D₀ : ℝ) * (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((76 : ℝ) / 100) := by
                calc (D₀ : ℝ) * (boxP2 X : ℝ)
                    ≤ (X : ℝ) ^ ((51 : ℝ) / 100) * (X : ℝ) ^ ((25 : ℝ) / 100) :=
                      mul_le_mul hD0_le_r hP2_le (Nat.cast_nonneg _) (by positivity)
                  _ = (X : ℝ) ^ ((76 : ℝ) / 100) := by rw [← Real.rpow_add hX_pos]; norm_num
              rw [hr]; nlinarith [Real.rpow_nonneg hX_pos.le ((76 : ℝ) / 100)]
            calc Real.sqrt ((D₀ : ℝ) * (2 * (boxP2 X : ℝ)))
                ≤ Real.sqrt (4 * ((X : ℝ) ^ ((38 : ℝ) / 100)) ^ 2) := Real.sqrt_le_sqrt h1
              _ = Real.sqrt ((2 * (X : ℝ) ^ ((38 : ℝ) / 100)) ^ 2) := by congr 1; ring
              _ = 2 * (X : ℝ) ^ ((38 : ℝ) / 100) := Real.sqrt_sq (by positivity)
          have hsG : Real.sqrt (G : ℝ) ≤ (X : ℝ) ^ ((2 : ℝ) / 100) := by
            have hr : ((X : ℝ) ^ ((2 : ℝ) / 100)) ^ 2 = (X : ℝ) ^ ((4 : ℝ) / 100) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
            calc Real.sqrt (G : ℝ) ≤ Real.sqrt ((X : ℝ) ^ ((4 : ℝ) / 100)) := Real.sqrt_le_sqrt hG_le_r
              _ = Real.sqrt (((X : ℝ) ^ ((2 : ℝ) / 100)) ^ 2) := by rw [hr]
              _ = (X : ℝ) ^ ((2 : ℝ) / 100) := Real.sqrt_sq (by positivity)
          have hf1 : 1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ) ≤ 5 * (X : ℝ) ^ ((5 : ℝ) / 100) := by
            have hNH : (N : ℝ) * (H₀ : ℝ) ≤ 2 * (X : ℝ) ^ ((53 : ℝ) / 100) := by
              calc (N : ℝ) * (H₀ : ℝ)
                  ≤ (X : ℝ) ^ ((50 : ℝ) / 100) * (2 * (X : ℝ) ^ ((3 : ℝ) / 100)) :=
                    mul_le_mul hN_le hH0_le (Nat.cast_nonneg _) (by positivity)
                _ = 2 * ((X : ℝ) ^ ((50 : ℝ) / 100) * (X : ℝ) ^ ((3 : ℝ) / 100)) := by ring
                _ = 2 * (X : ℝ) ^ ((53 : ℝ) / 100) := by rw [← Real.rpow_add hX_pos]; norm_num
            have hdiv : (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ) ≤ 4 * (X : ℝ) ^ ((5 : ℝ) / 100) := by
              have h1 := div_le_div₀ (by positivity) hNH (by positivity) hD0_ge_r
              have h2 : 2 * (X : ℝ) ^ ((53 : ℝ) / 100) / ((1 : ℝ) / 2 * (X : ℝ) ^ ((48 : ℝ) / 100)) =
                  4 * (X : ℝ) ^ ((5 : ℝ) / 100) := by
                have hmul : (X : ℝ) ^ ((48 : ℝ) / 100) * (X : ℝ) ^ ((5 : ℝ) / 100) =
                    (X : ℝ) ^ ((53 : ℝ) / 100) := by rw [← Real.rpow_add hX_pos]; norm_num
                have hne : (X : ℝ) ^ ((48 : ℝ) / 100) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
                field_simp [hne]; linarith
              linarith
            have h1le : (1 : ℝ) ≤ (X : ℝ) ^ ((5 : ℝ) / 100) :=
              Real.one_le_rpow hX_ge1 (by norm_num)
            linarith
          have hf2 : Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + Real.sqrt (D₀ : ℝ) ≤
              3 * (X : ℝ) ^ ((28 : ℝ) / 100) := by
            have hNH_le : (N : ℝ) * (H₀ : ℝ) ≤ 4 * ((X : ℝ) ^ ((28 : ℝ) / 100)) ^ 2 := by
              have hr : ((X : ℝ) ^ ((28 : ℝ) / 100)) ^ 2 = (X : ℝ) ^ ((56 : ℝ) / 100) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
              have h53_56 : (X : ℝ) ^ ((53 : ℝ) / 100) ≤ (X : ℝ) ^ ((56 : ℝ) / 100) :=
                Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
              have hNH : (N : ℝ) * (H₀ : ℝ) ≤ 2 * (X : ℝ) ^ ((53 : ℝ) / 100) := by
                calc (N : ℝ) * (H₀ : ℝ)
                    ≤ (X : ℝ) ^ ((50 : ℝ) / 100) * (2 * (X : ℝ) ^ ((3 : ℝ) / 100)) :=
                      mul_le_mul hN_le hH0_le (Nat.cast_nonneg _) (by positivity)
                  _ = 2 * ((X : ℝ) ^ ((50 : ℝ) / 100) * (X : ℝ) ^ ((3 : ℝ) / 100)) := by ring
                  _ = 2 * (X : ℝ) ^ ((53 : ℝ) / 100) := by rw [← Real.rpow_add hX_pos]; norm_num
              rw [hr]; linarith [Real.rpow_nonneg hX_pos.le ((56 : ℝ) / 100)]
            have ha : Real.sqrt ((N : ℝ) * (H₀ : ℝ)) ≤ 2 * (X : ℝ) ^ ((28 : ℝ) / 100) := by
              calc Real.sqrt ((N : ℝ) * (H₀ : ℝ))
                  ≤ Real.sqrt ((2 * (X : ℝ) ^ ((28 : ℝ) / 100)) ^ 2) :=
                    Real.sqrt_le_sqrt (by linarith)
                _ = 2 * (X : ℝ) ^ ((28 : ℝ) / 100) := Real.sqrt_sq (by positivity)
            have hb : Real.sqrt (D₀ : ℝ) ≤ (X : ℝ) ^ ((28 : ℝ) / 100) := by
              have hr : ((X : ℝ) ^ ((28 : ℝ) / 100)) ^ 2 = (X : ℝ) ^ ((56 : ℝ) / 100) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
              have h51_56 : (X : ℝ) ^ ((51 : ℝ) / 100) ≤ (X : ℝ) ^ ((56 : ℝ) / 100) :=
                Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
              calc Real.sqrt (D₀ : ℝ)
                  ≤ Real.sqrt (((X : ℝ) ^ ((28 : ℝ) / 100)) ^ 2) :=
                    Real.sqrt_le_sqrt (by rw [hr]; linarith)
                _ = (X : ℝ) ^ ((28 : ℝ) / 100) := Real.sqrt_sq (by positivity)
            linarith
          have hlog3 : log2D ^ 3 ≤ logX ^ 3 := pow_le_pow_left₀ (by linarith) hlog2D_le 3
          have hm1 := mul_le_mul hs1 hsG (Real.sqrt_nonneg _) (by positivity)
          have hm2 := mul_le_mul hm1 hf1 (by positivity) (by positivity)
          have hm3 := mul_le_mul hm2 hf2 (by positivity) (by positivity)
          have hm4 := mul_le_mul hm3 hlog3 (by positivity) (by positivity)
          have hexp : (X : ℝ) ^ ((38 : ℝ) / 100) * (X : ℝ) ^ ((2 : ℝ) / 100) *
              (X : ℝ) ^ ((5 : ℝ) / 100) * (X : ℝ) ^ ((28 : ℝ) / 100) =
              (X : ℝ) ^ ((73 : ℝ) / 100) := by
            rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]; norm_num
          have hprod_le : (8000 : ℝ) * (Real.sqrt ((D₀ : ℝ) * (2 * (boxP2 X : ℝ))) *
                Real.sqrt (G : ℝ) * (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
                (Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + Real.sqrt (D₀ : ℝ)) * log2D ^ 3) ≤
              8000 * ((2 * (X : ℝ) ^ ((38 : ℝ) / 100) * (X : ℝ) ^ ((2 : ℝ) / 100) *
                (5 * (X : ℝ) ^ ((5 : ℝ) / 100)) * (3 * (X : ℝ) ^ ((28 : ℝ) / 100))) * logX ^ 3) :=
            mul_le_mul_of_nonneg_left hm4 (by norm_num)
          have hrew_r : 8000 * ((2 * (X : ℝ) ^ ((38 : ℝ) / 100) * (X : ℝ) ^ ((2 : ℝ) / 100) *
                (5 * (X : ℝ) ^ ((5 : ℝ) / 100)) * (3 * (X : ℝ) ^ ((28 : ℝ) / 100))) * logX ^ 3) =
              240000 * (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 3 := by
            calc _ = 240000 * ((X : ℝ) ^ ((38 : ℝ) / 100) * (X : ℝ) ^ ((2 : ℝ) / 100) *
                  (X : ℝ) ^ ((5 : ℝ) / 100) * (X : ℝ) ^ ((28 : ℝ) / 100)) * logX ^ 3 := by ring
              _ = 240000 * (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 3 := by rw [hexp]
          have hnn : 0 ≤ (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 3 := by positivity
          linarith
        -- Term 3: Tail `50 * D₀ * boxP2 X * log2D^3 / G <= 100 * X^(73/100) * logX^3`
        have hT3 : 50 * (D₀ : ℝ) * (boxP2 X : ℝ) * log2D ^ 3 / (G : ℝ) ≤
            100 * (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 3 := by
          have hnum : (D₀ : ℝ) * (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((76 : ℝ) / 100) := by
            calc (D₀ : ℝ) * (boxP2 X : ℝ)
                ≤ (X : ℝ) ^ ((51 : ℝ) / 100) * (X : ℝ) ^ ((25 : ℝ) / 100) :=
                  mul_le_mul hD0_le_r hP2_le (Nat.cast_nonneg _) (by positivity)
              _ = (X : ℝ) ^ ((76 : ℝ) / 100) := by rw [← Real.rpow_add hX_pos]; norm_num
          have hdiv : (D₀ : ℝ) * (boxP2 X : ℝ) / (G : ℝ) ≤ 2 * (X : ℝ) ^ ((72 : ℝ) / 100) := by
            have h1 := div_le_div₀ (by positivity) hnum (by positivity) hG_half
            have h2 : (X : ℝ) ^ ((76 : ℝ) / 100) / ((1 : ℝ) / 2 * (X : ℝ) ^ ((4 : ℝ) / 100)) =
                2 * (X : ℝ) ^ ((72 : ℝ) / 100) := by
              have hmul : (X : ℝ) ^ ((4 : ℝ) / 100) * (X : ℝ) ^ ((72 : ℝ) / 100) =
                  (X : ℝ) ^ ((76 : ℝ) / 100) := by rw [← Real.rpow_add hX_pos]; norm_num
              have hne : (X : ℝ) ^ ((4 : ℝ) / 100) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
              field_simp [hne]; linarith
            linarith
          have h72_73 : (X : ℝ) ^ ((72 : ℝ) / 100) ≤ (X : ℝ) ^ ((73 : ℝ) / 100) :=
            Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
          have hdiv' : (D₀ : ℝ) * (boxP2 X : ℝ) / (G : ℝ) ≤ 2 * (X : ℝ) ^ ((73 : ℝ) / 100) :=
            hdiv.trans (by linarith)
          have hlog3 : log2D ^ 3 ≤ logX ^ 3 := pow_le_pow_left₀ (by linarith) hlog2D_le 3
          have hprod : ((D₀ : ℝ) * (boxP2 X : ℝ) / (G : ℝ)) * log2D ^ 3 ≤
              (2 * (X : ℝ) ^ ((73 : ℝ) / 100)) * logX ^ 3 :=
            mul_le_mul hdiv' hlog3 (by positivity) (by positivity)
          have heq : 50 * (D₀ : ℝ) * (boxP2 X : ℝ) * log2D ^ 3 / (G : ℝ) =
              50 * (((D₀ : ℝ) * (boxP2 X : ℝ) / (G : ℝ)) * log2D ^ 3) := by ring
          rw [heq]; linarith
        have hnn : 0 ≤ (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 3 := by positivity
        linarith only [hdy, hT1, hT2, hT3, hnn]
      have hbiUnion_le : ∀ s : Finset ℕ,
          (∑ d ∈ s.biUnion (fun j =>
              (oddSqfModuli (2 * (2 ^ j * D₁))).filter (fun d => 2 ^ j * D₁ ≤ d)), err d) ≤
          ∑ j ∈ s, ∑ d ∈ (oddSqfModuli (2 * (2 ^ j * D₁))).filter (fun d => 2 ^ j * D₁ ≤ d),
            err d := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          set s₁ := (oddSqfModuli (2 * (2 ^ a * D₁))).filter (fun d => 2 ^ a * D₁ ≤ d)
          set s₂ := s.biUnion (fun j =>
              (oddSqfModuli (2 * (2 ^ j * D₁))).filter (fun d => 2 ^ j * D₁ ≤ d))
          have h1 := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := err)
          have h2 : 0 ≤ ∑ d ∈ s₁ ∩ s₂, err d := Finset.sum_nonneg (fun d _ => herr_nn d)
          linarith
      calc (∑ d ∈ (oddSqfModuli D).filter (fun d => ¬ d ≤ D₁), err d)
          ≤ ∑ d ∈ (Finset.range J).biUnion (fun j =>
              (oddSqfModuli (2 * (2 ^ j * D₁))).filter (fun d => 2 ^ j * D₁ ≤ d)), err d :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => herr_nn _)
        _ ≤ ∑ j ∈ Finset.range J,
              ∑ d ∈ (oddSqfModuli (2 * (2 ^ j * D₁))).filter (fun d => 2 ^ j * D₁ ≤ d), err d :=
            hbiUnion_le (Finset.range J)
        _ ≤ ∑ _j ∈ Finset.range J, 600000 * (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 3 :=
            Finset.sum_le_sum hper_j
        _ = (J : ℝ) * (600000 * (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 3) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (2 * logX) * (600000 * (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 3) :=
            mul_le_mul_of_nonneg_right hJ_le (by positivity)
        _ = 1200000 * (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 4 := by ring
        _ ≤ 1500000 * (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 4 := by
            have : 0 ≤ (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 4 := by positivity
            linarith
    · have hempty : (oddSqfModuli D).filter (fun d => ¬ d ≤ D₁) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr (fun d hd => ?_)
        simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc] at hd
        exact hd.2 (le_trans hd.1.1.2 (not_lt.mp hD_gt))
      rw [hempty, Finset.sum_empty]; positivity
  -- Combine small + large and use `2000000 * logX^4 <= X^(1/100)`
  have hlog3_le4 : logX ^ 3 ≤ logX ^ 4 := by
    have : logX ^ 3 * 1 ≤ logX ^ 3 * logX :=
      mul_le_mul_of_nonneg_left hlogX_ge1 (by positivity)
    linarith
  have hcomb : (∑ d ∈ oddSqfModuli D, err d) ≤
      2000000 * (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 4 := by
    have hsm' : (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 3 ≤ (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 4 :=
      mul_le_mul_of_nonneg_left hlog3_le4 (by positivity)
    have hnn : 0 ≤ (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 4 := by positivity
    linarith [hsplit, hsmall, hlarge, hsm']
  calc (∑ d ∈ oddSqfModuli D, err d)
      ≤ (X : ℝ) ^ ((73 : ℝ) / 100) * (2000000 * logX ^ 4) := by linarith
    _ ≤ (X : ℝ) ^ ((73 : ℝ) / 100) * (X : ℝ) ^ ((1 : ℝ) / 100) :=
        mul_le_mul_of_nonneg_left hlog4 (by positivity)
    _ = (X : ℝ) ^ ((74 : ℝ) / 100) := by rw [← Real.rpow_add hX_pos]; norm_num

end ExtendedCoprimeTypeI

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
