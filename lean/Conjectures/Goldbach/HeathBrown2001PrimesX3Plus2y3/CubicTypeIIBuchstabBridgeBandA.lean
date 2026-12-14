import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicTypeIIBuchstabBridgeCore

/-!
# Band A (`r ≥ 2`) Cancellation Module for the Buchstab-to-Dyadic Bridge

Proves `bandA_ge_two_topSlice_bound` for every depth `r ≥ 2` in Band A by:
1. Uniformly extracting `(Y_dyad, C_Y_max)` and `(C_N_max, N_dyad)` from `hDyadic` across
   `k ∈ Finset.Icc 1 K_max`.
2. Partitioning `p = d.minFac` across `J_A = O(1 / δ)` power intervals `(P_j, P_{j+1}]`.
3. Excising dyadic edges, cutpoint strips, `u`-collisions (`sum_buchstabW6_grid_r_coll_le`),
   non-squarefree pairs, and `m`-collisions (`abs_sum_collision_pairs_le_multi_brun`),
   and reducing the decoupled core via `bandA_ge_two_slice_eq` to `hDyadic`.
-/

namespace HeathBrown2001

open Filter Topology Complex BigOperators Finset
open scoped Classical

noncomputable section

private lemma exists_uniform_dyadic_for_Icc (hDyadic : TypeIIDyadicConvDiffHyp)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ12 : τ < 1 / 12) (K_max : ℕ) :
    ∃ (Y_dyad : ℕ) (C_Y_max : ℝ), 24 ≤ Y_dyad ∧ 0 < C_Y_max ∧
      ∀ {Y : ℕ}, Y_dyad ≤ Y →
        ∃ (C_N_max : ℝ) (N_dyad : ℕ), 0 < C_N_max ∧ 16 ≤ N_dyad ∧
          ∀ k ∈ Finset.Icc 1 K_max, ∀ (N : ℕ), N_dyad ≤ N →
            let X : ℝ := ((3 * N ^ 3 : ℕ) : ℝ)
            let L : ℝ := Real.log (N : ℝ)
            ∀ {D : ℝ} {U_lo P_hi : ℕ},
              X ^ ((1 : ℝ) / 3 + τ) ≤ D → D ≤ X ^ ((1 : ℝ) / 2 - τ) →
              X ^ (2 * τ) ≤ (U_lo : ℝ) → (P_hi : ℝ) ≤ X →
              (k = 1 → (U_lo : ℝ) ≤ (X / (Real.log X) ^ 4) / (2 * D) ∧ X / D ≤ (P_hi : ℝ)) →
              ∀ (S_prev : Finset ℕ),
                (∀ u ∈ S_prev, 1 ≤ u ∧ (u : ℝ) ≤ D / D ^ (2 * τ) ∧
                  (∀ q : ℕ, q.Prime → q < zStar D → ¬ q ∣ u) ∧
                  (∀ q : ℕ, q.Prime → q ∣ u → 2 * D / (u : ℝ) < (q : ℝ))) →
                let M_set := primeProdSet k U_lo P_hi
                let A0 := (fundDomainFinset (D / D ^ (2 * τ))).filter (fun α₀ => α₀.norm.natAbs ∈ S_prev)
                let S_A0 : ℝ := ∑ α₀ ∈ A0, (1 : ℝ) / (α₀.norm.natAbs : ℝ)
                |∑ m ∈ M_set, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
                      (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
                    idealDiffWeight N Y (m * d) *
                      (if ∃ u ∈ S_prev, ∃ p : ℕ, p.Prime ∧ d = u * p then (1 : ℝ) else 0)| ≤
                  C_Y_max * (1 / (Y : ℝ)) * S_A0 * ((N : ℝ) ^ 2 / L ^ 2) +
                  C_N_max * (S_A0 + 1) * ((N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3) := by
  induction K_max with
  | zero =>
    refine ⟨24, 1, le_rfl, zero_lt_one, fun {_} _ => ⟨1, 16, zero_lt_one, le_rfl, fun k hk => ?_⟩⟩
    simp at hk
  | succ K ih =>
    obtain ⟨Y1, CY1, hY1, hCY1, h1⟩ := ih
    obtain ⟨Y2, CY2, hY2, hCY2, h2⟩ := hDyadic hτ0 hτ12 (r := K + 1) (by omega)
    refine ⟨max Y1 Y2, max CY1 CY2, le_trans hY1 (le_max_left _ _), lt_of_lt_of_le hCY1 (le_max_left _ _), ?_⟩
    intro Y hY
    obtain ⟨CN1, N1, hCN1, hN1, hb1⟩ := h1 (le_trans (le_max_left _ _) hY)
    obtain ⟨CN2, N2, hCN2, hN2, hb2⟩ := h2 (le_trans (le_max_right _ _) hY)
    refine ⟨max CN1 CN2, max N1 N2, lt_of_lt_of_le hCN1 (le_max_left _ _), le_trans hN1 (le_max_left _ _), ?_⟩
    intro k hk N hN X L D U_lo P_hi hD1 hD2 hU hP h1c S_prev hS M_set A0 S_A0
    have hSA0_nn : 0 ≤ S_A0 := Finset.sum_nonneg fun _ _ => by positivity
    have hN16 : 16 ≤ N := le_trans (le_trans hN1 (le_max_left _ _)) hN
    have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    by_cases hkK : k ≤ K
    · have hb := hb1 k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, hkK⟩) N (le_trans (le_max_left _ _) hN)
        hD1 hD2 hU hP h1c S_prev hS
      have h1a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left CY1 CY2)
        (show 0 ≤ 1 / (Y : ℝ) by positivity)) hSA0_nn) (show 0 ≤ (N : ℝ) ^ 2 / L ^ 2 by positivity)
      have h1b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left CN1 CN2) (show 0 ≤ S_A0 + 1 by linarith))
        (show 0 ≤ (N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3 by positivity)
      exact le_trans hb (add_le_add h1a h1b)
    · have hkeq : k = K + 1 := by have := (Finset.mem_Icc.mp hk).2; omega
      subst hkeq
      have hb := hb2 N (le_trans (le_max_right _ _) hN) hD1 hD2 hU hP h1c S_prev hS
      have h2a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right CY1 CY2)
        (show 0 ≤ 1 / (Y : ℝ) by positivity)) hSA0_nn) (show 0 ≤ (N : ℝ) ^ 2 / L ^ 2 by positivity)
      have h2b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right CN1 CN2) (show 0 ≤ S_A0 + 1 by linarith))
        (show 0 ≤ (N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3 by positivity)
      exact le_trans hb (add_le_add h2a h2b)

private lemma sum_buchstabW6_grid_r_coll_le {N z₀ P_hi r J : ℕ} {α γ : ℝ} {P : ℕ → ℝ}
    (hr : 2 ≤ r) (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ0 : 0 < γ)
    (hN2 : 2 ≤ N) (hz₀2 : 2 ≤ z₀)
    (hz₀_lo : (N : ℝ) ^ (2 * α) ≤ (z₀ : ℝ)) (hz₀_e : Real.exp 1 ≤ (z₀ : ℝ))
    (hPhi : (P_hi : ℝ) ≤ (N : ℝ) ^ (4 : ℝ))
    (hP_mono : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → P j₁ ≤ P j₂)
    (hP_lo : ∀ j < J, (N : ℝ) ^ (2 * α) ≤ P j)
    (hP_step : ∀ j < J, P (j + 1) ≤ (P j) ^ (1 + γ))
    {Dset : Finset ℕ}
    (hD : ∀ d ∈ Dset, d ∈ primeProdSet r z₀ P_hi ∧
      ∃ j < J, P j < (d.minFac : ℝ) ∧ ∃ q ∈ (d / d.minFac).primeFactors, (q : ℝ) ≤ P (j + 1)) :
    ∑ d ∈ Dset, buchstabW6 d ≤
      (Real.exp 48 * (2 / α) ^ (48 : ℕ)) *
        ((48 * Real.log (2 / α) + 48) * (48 * (γ + 1 / (2 * α * Real.log (N : ℝ))))) := by
  set D_pair := (primeProdSet 2 z₀ P_hi).filter
    (fun s => ∃ j < J, P j < (s.minFac : ℝ) ∧ ((s / s.minFac : ℕ) : ℝ) ≤ P (j + 1))
  set W := primeProdSet (r - 2) z₀ P_hi
  have hsub : Dset ⊆ ((W ×ˢ D_pair).filter (fun ws => Nat.Coprime ws.1 ws.2)).image (fun ws => ws.1 * ws.2) := by
    intro d hd
    obtain ⟨hdP, j, hjJ, hlo, q, hq_mem, hq_hi⟩ := hD d hd
    have ⟨hd1, _, hsqf, hcard, hpf⟩ := mem_primeProdSet_iff.mp hdP
    have ⟨hp_pr, _, hp_z0, hp_hi⟩ := minFac_mem_of_mem_primeProdSet (by omega) hdP
    set p := d.minFac
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_dvd_div : q ∣ d / p := Nat.dvd_of_mem_primeFactors hq_mem
    have hd_eq_p : d = p * (d / p) := (Nat.mul_div_cancel' (Nat.minFac_dvd d)).symm
    have hq_dvd_d : q ∣ d := dvd_trans hq_dvd_div ⟨p, by linarith⟩
    have hq_rng := hpf q (Nat.mem_primeFactors.mpr ⟨hq_pr, hq_dvd_d, by omega⟩)
    have hp_ne_q : p ≠ q := fun he => hp_pr.not_isUnit (hsqf p (by
      subst he; rcases hq_dvd_div with ⟨k, hk⟩; exact ⟨k, by rw [hd_eq_p, hk]; ring⟩))
    have hp_lt_q : p < q := by have := Nat.minFac_le_of_dvd hq_pr.two_le hq_dvd_d; omega
    set s := p * q; set w := (d / p) / q
    have hd_eq : d = w * s := by rw [hd_eq_p, (Nat.mul_div_cancel' hq_dvd_div).symm]; dsimp only [s]; ring
    have hs1 : 1 ≤ s := Nat.mul_pos hp_pr.pos hq_pr.pos
    have hw1 : 1 ≤ w := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hd_eq; omega
    have hs_pf : s.primeFactors = {p, q} := by
      rw [Nat.primeFactors_mul hp_pr.ne_zero hq_pr.ne_zero, hp_pr.primeFactors, hq_pr.primeFactors]; ext x; simp
    have hs_P2 : s ∈ primeProdSet 2 z₀ P_hi := mem_primeProdSet_iff.mpr
      ⟨hs1, by rw [sq]; exact Nat.mul_le_mul hp_hi hq_rng.2,
       (Nat.squarefree_mul ((Nat.coprime_primes hp_pr hq_pr).mpr hp_ne_q)).mpr ⟨hp_pr.squarefree, hq_pr.squarefree⟩,
       by rw [hs_pf, Finset.card_pair hp_ne_q], fun r' hr' => by
         rw [hs_pf, Finset.mem_insert, Finset.mem_singleton] at hr'
         rcases hr' with rfl | rfl; exact ⟨hp_z0, hp_hi⟩; exact hq_rng⟩
    have hs_mf : s.minFac = p ∧ s / s.minFac = q := by
      have h := minFac_mul_prime_of_lt hq_pr.one_le hq_pr.ne_one hp_pr (by rw [hq_pr.minFac_eq]; exact hp_lt_q)
      rwa [mul_comm] at h
    have hs_mem : s ∈ D_pair := Finset.mem_filter.mpr ⟨hs_P2, j, hjJ, by rw [hs_mf.1]; exact hlo, by rw [hs_mf.2]; exact hq_hi⟩
    have hcop_ws : Nat.Coprime w s := by
      rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne1
      have hg_pr := Nat.minFac_prime hne1
      exact hg_pr.not_isUnit (hsqf (Nat.gcd w s).minFac (by
        rw [hd_eq]; exact Nat.mul_dvd_mul (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left w s))
          (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right w s))))
    have hw_sqf : Squarefree w := hsqf.squarefree_of_dvd ⟨s, hd_eq⟩
    have hw_pf_sub : w.primeFactors ⊆ d.primeFactors := fun r' hr' =>
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr', dvd_trans (Nat.dvd_of_mem_primeFactors hr') ⟨s, hd_eq⟩, by omega⟩
    have hdisj_ws : Disjoint w.primeFactors s.primeFactors := by
      rw [Finset.disjoint_left]; intro r' hrw hrs
      exact (Nat.prime_of_mem_primeFactors hrw).not_isUnit (hsqf r'
        (by rw [hd_eq]; exact Nat.mul_dvd_mul (Nat.dvd_of_mem_primeFactors hrw) (Nat.dvd_of_mem_primeFactors hrs)))
    have hw_card : w.primeFactors.card = r - 2 := by
      have hc := Finset.card_union_of_disjoint hdisj_ws
      rw [← Nat.primeFactors_mul (by omega) (by omega), ← hd_eq, hcard, hs_pf, Finset.card_pair hp_ne_q] at hc; omega
    have hw_le : w ≤ P_hi ^ (r - 2) := by
      calc w = ∏ r' ∈ w.primeFactors, r' := (Nat.prod_primeFactors_of_squarefree hw_sqf).symm
        _ ≤ ∏ _r' ∈ w.primeFactors, P_hi := Finset.prod_le_prod fun r' hr' => (hpf r' (hw_pf_sub hr')).2
        _ = P_hi ^ (r - 2) := by rw [Finset.prod_const, hw_card]
    exact Finset.mem_image.mpr ⟨(w, s), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨mem_primeProdSet_iff.mpr ⟨hw1, hw_le, hw_sqf, hw_card, fun r' hr' => hpf r' (hw_pf_sub hr')⟩, hs_mem⟩, hcop_ws⟩, hd_eq.symm⟩
  have hpt : ∀ ws ∈ (W ×ˢ D_pair).filter (fun ws => Nat.Coprime ws.1 ws.2),
      buchstabW6 (ws.1 * ws.2) = buchstabW6 ws.1 * buchstabW6 ws.2 := by
    rintro ⟨w, s⟩ hws; have ⟨hprod, hcop⟩ := Finset.mem_filter.mp hws; have ⟨hw, hs⟩ := Finset.mem_product.mp hprod
    have hdisj : Disjoint w.primeFactors s.primeFactors := by
      rw [Finset.disjoint_left]; intro p hpw hps
      exact (Nat.prime_of_mem_primeFactors hpw).not_dvd_one
        (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpw) (Nat.dvd_of_mem_primeFactors hps))
    unfold buchstabW6
    rw [Nat.primeFactors_mul (by have := (mem_primeProdSet_iff.mp hw).1; omega)
      (by have := (mem_primeProdSet_iff.mp (Finset.mem_filter.mp hs).1).1; omega), Finset.prod_union hdisj]
  calc ∑ d ∈ Dset, buchstabW6 d
      ≤ ∑ d ∈ ((W ×ˢ D_pair).filter (fun ws => Nat.Coprime ws.1 ws.2)).image (fun ws => ws.1 * ws.2), buchstabW6 d :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => buchstabW6_nonneg _
    _ ≤ ∑ ws ∈ (W ×ˢ D_pair).filter (fun ws => Nat.Coprime ws.1 ws.2), buchstabW6 (ws.1 * ws.2) :=
        Finset.sum_image_le_of_nonneg fun _ _ => buchstabW6_nonneg _
    _ = ∑ ws ∈ (W ×ˢ D_pair).filter (fun ws => Nat.Coprime ws.1 ws.2), buchstabW6 ws.1 * buchstabW6 ws.2 := Finset.sum_congr rfl hpt
    _ ≤ ∑ ws ∈ W ×ˢ D_pair, buchstabW6 ws.1 * buchstabW6 ws.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => mul_nonneg (buchstabW6_nonneg _) (buchstabW6_nonneg _)
    _ = (∑ w ∈ W, buchstabW6 w) * (∑ s ∈ D_pair, buchstabW6 s) := by
        rw [Finset.sum_product, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm
    _ ≤ (Real.exp 48 * (2 / α) ^ (48 : ℕ)) * ((48 * Real.log (2 / α) + 48) * (48 * (γ + 1 / (2 * α * Real.log (N : ℝ))))) :=
        mul_le_mul (sum_buchstabW6_primeProdSet_le (s := r - 2) hα0 hα1 hN2 hz₀2 hz₀_lo hz₀_e hPhi)
          (sum_buchstabW6_grid_pair_le hα0 hα1 hγ0 hN2 hz₀2 hz₀_lo hz₀_e hPhi hP_mono hP_lo hP_step
            (Dset := D_pair) (fun s hs => Finset.mem_filter.mp hs))
          (Finset.sum_nonneg fun _ _ => buchstabW6_nonneg _) (by positivity)

private def gridA (X_R : ℝ) (z₀ : ℕ) (α δ : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then (z₀ : ℝ) - 1 / 2 else X_R ^ (α + (j : ℝ) * δ)

private lemma bandA_ge_two_slice_eq {N Y r k : ℕ} {α τ δ D P_lo P_hi_j : ℝ}
    (hr : 2 ≤ r) (hk1 : 1 ≤ k) (hα0 : 0 < α) (hτ0 : 0 < τ) (hτ_60 : τ ≤ 1 / 60) (hG : BridgeGeom N Y α τ δ)
    (hD_lo : ((3 * N ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 3 + τ) ≤ D)
    (h2D_hi : 2 * D ≤ ((3 * N ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - τ))
    (hPlo_z0 : (⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊ : ℝ) - 1 / 2 ≤ P_lo)
    (hPlo_lt : P_lo < P_hi_j)
    (hPhi_le : P_hi_j ≤ ((3 * N ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 4 - τ / 4)) :
    let X : ℕ := 3 * N ^ 3
    let X_R : ℝ := ((3 * N ^ 3 : ℕ) : ℝ)
    let V_lo : ℝ := X_R / (Real.log X_R) ^ (4 : ℕ)
    let z₀ : ℕ := ⌊X_R ^ α⌋₊
    let z_top : ℕ := buchstabZTop N
    let U_lo : ℕ := ⌊P_hi_j⌋₊ + 1
    let M_set := primeProdSet k U_lo X
    let S_prev := (primeProdSet (r - 1) U_lo (z_top - 1)).filter
      (fun u : ℕ => (u : ℝ) < X_R ^ ((1 : ℝ) / 3 - τ) ∧ 2 * D / P_hi_j < (u : ℝ) ∧ (u : ℝ) ≤ D / P_lo)
    let D_good := ((buchstabTypeIIBandA z₀ z_top τ X_R r).filter (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D)).filter
      (fun d : ℕ => P_lo < (d.minFac : ℝ) ∧ (d.minFac : ℝ) ≤ P_hi_j ∧
        (∀ q ∈ (d / d.minFac).primeFactors, P_hi_j < (q : ℝ)) ∧
        2 * D / P_hi_j < ((d / d.minFac : ℕ) : ℝ) ∧ ((d / d.minFac : ℕ) : ℝ) ≤ D / P_lo)
    (∑ d ∈ D_good, ∑ m ∈ ((harmanSiftSet (X / d) d.minFac).filter
        (fun m => V_lo < ((d * m : ℕ) : ℝ) ∧ Squarefree (d * m) ∧
          (∀ q ∈ m.primeFactors, P_hi_j < (q : ℝ)) ∧ m.primeFactors.card = k)),
        idealDiffWeight N Y (d * m)) =
    (∑ m ∈ M_set, ∑ d ∈ (harmanSiftSet (X / m) (zStar D)).filter (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
        idealDiffWeight N Y (m * d) *
          (if ∃ u ∈ S_prev, ∃ p : ℕ, p.Prime ∧ d = u * p then (1 : ℝ) else 0)) -
    (∑ d ∈ D_good, ∑ m ∈ M_set.filter (fun m => d * m ≤ X ∧ ¬ V_lo < ((d * m : ℕ) : ℝ)),
        idealDiffWeight N Y (d * m)) -
    (∑ d ∈ D_good, ∑ m ∈ M_set.filter (fun m => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ ¬ Squarefree (d * m)),
        idealDiffWeight N Y (d * m)) := by
  intro X X_R V_lo z₀ z_top U_lo M_set S_prev D_good
  have hXpos : 0 < X_R := by linarith [hG.hX1]
  have hD_ge1 : 1 ≤ D := le_trans (Real.one_le_rpow hG.hX1 (by positivity)) hD_lo
  have hD_leX : D ≤ X_R := by
    have h1 := le_trans (Real.rpow_le_rpow_of_exponent_le hG.hX1 (show (1 : ℝ) / 2 - τ ≤ 1 by linarith)) (Real.rpow_one X_R).le
    linarith
  have hzStar_lt : zStar D < z₀ := hG.hzStar_lt hD_ge1 hD_leX
  have hPlo_pos : 0 < P_lo := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (2 * α) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by have := hG.hN16; omega)) (by positivity)
    linarith [hG.hz₀_sub_half]
  have hPhi_pos : 0 < P_hi_j := lt_trans hPlo_pos hPlo_lt
  have hU_gt : P_hi_j < (U_lo : ℝ) := by dsimp only [U_lo]; push_cast; exact Nat.lt_floor_add_one P_hi_j
  have hz₀_le_U : z₀ ≤ U_lo := by
    by_contra hlt; push Not at hlt
    have : (U_lo : ℝ) + 1 ≤ (z₀ : ℝ) := by exact_mod_cast hlt
    linarith
  have hD_iff : ∀ d : ℕ, d ∈ D_good ↔
      1 ≤ d ∧ d ≤ X ∧ D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D ∧
      (∀ q : ℕ, q.Prime → q < zStar D → ¬ q ∣ d) ∧
      (∃ u ∈ S_prev, ∃ p : ℕ, p.Prime ∧ d = u * p) := by
    intro d; constructor
    · intro hd
      have ⟨hd1', hPlo_d, hPhi_d, hq_u, hu_lo, hu_hi⟩ := Finset.mem_filter.mp hd
      have ⟨hdA, hlo, hhi⟩ := Finset.mem_filter.mp hd1'
      have ⟨hdP, hpar_lt, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hdA).1
      have ⟨hd1, _, hsq, hcard, hpf⟩ := mem_primeProdSet_iff.mp hdP
      have ⟨hp_pr, _, _, _⟩ := minFac_mem_of_mem_primeProdSet (by omega) hdP
      have hdX : d ≤ X := by
        have h1 : (d : ℝ) ≤ X_R := le_trans hhi (le_trans h2D_hi
          (le_trans (Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith)) (Real.rpow_one X_R).le))
        dsimp only [X, X_R] at h1 ⊢; exact_mod_cast h1
      set p := d.minFac; set u := d / p
      have hd_eq : d = u * p := (Nat.div_mul_cancel (Nat.minFac_dvd d)).symm
      have hu1 : 1 ≤ u := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.minFac_dvd d)) hp_pr.pos
      have hcop : Nat.Coprime u p := ((Nat.Prime.coprime_iff_not_dvd hp_pr).mpr fun ⟨m, hm⟩ =>
        hp_pr.not_isUnit (hsq p ⟨m, by rw [hd_eq, hm]; ring⟩)).symm
      have hu_sqf : Squarefree u := hsq.squarefree_of_dvd ⟨p, hd_eq⟩
      have hpf_eq : d.primeFactors = insert p u.primeFactors := by
        rw [hd_eq, Nat.primeFactors_mul (by omega) hp_pr.ne_zero, hp_pr.primeFactors]; ext x; simp
      have hu_card : u.primeFactors.card = r - 1 := by
        have hp_not : p ∉ u.primeFactors := fun h => (Nat.Prime.coprime_iff_not_dvd hp_pr).mp hcop.symm (Nat.dvd_of_mem_primeFactors h)
        rw [hpf_eq, Finset.card_insert_of_notMem hp_not] at hcard; omega
      have hu_pf : ∀ q ∈ u.primeFactors, U_lo ≤ q ∧ q ≤ z_top - 1 := fun q hq =>
        ⟨(Nat.floor_lt hPhi_pos.le).mpr (hq_u q hq), (hpf q (hpf_eq ▸ Finset.mem_insert_of_mem hq)).2⟩
      have hu_le : u ≤ (z_top - 1) ^ (r - 1) := by
        calc u = ∏ q ∈ u.primeFactors, q := (Nat.prod_primeFactors_of_squarefree hu_sqf).symm
          _ ≤ ∏ _q ∈ u.primeFactors, (z_top - 1) := Finset.prod_le_prod fun q hq => (hu_pf q hq).2
          _ = (z_top - 1) ^ (r - 1) := by rw [Finset.prod_const, hu_card]
      exact ⟨hd1, hdX, hlo, hhi, fun q hq hq_lt hqd => by
          have := (hpf q (Nat.mem_primeFactors.mpr ⟨hq, hqd, by omega⟩)).1; omega,
        ⟨u, Finset.mem_filter.mpr ⟨mem_primeProdSet_iff.mpr ⟨hu1, hu_le, hu_sqf, hu_card, hu_pf⟩, hpar_lt, hu_lo, hu_hi⟩, p, hp_pr, hd_eq⟩⟩
    · rintro ⟨_, _, hlo, hhi, _, u, huS, p, hp_pr, rfl⟩
      have ⟨huP, hu_cut, hu_lo, hu_hi⟩ := Finset.mem_filter.mp huS
      have ⟨hu1, hu_le, hu_sqf, hu_card, hu_pf⟩ := mem_primeProdSet_iff.mp huP
      have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu1
      have hp_gt_Plo : P_lo < (p : ℝ) := by
        have h1 := (le_div_iff₀ hPlo_pos).mp hu_hi; have h2 : D < (u : ℝ) * (p : ℝ) := by push_cast at hlo; exact hlo
        nlinarith
      have hp_le_Phi : (p : ℝ) ≤ P_hi_j := by
        have h1 := (div_lt_iff₀ hPhi_pos).mp hu_lo; have h2 : (u : ℝ) * (p : ℝ) ≤ 2 * D := by push_cast at hhi; exact hhi
        nlinarith
      have hu_ne1 : u ≠ 1 := by intro h1; subst h1; simp at hu_card; omega
      have hp_lt_umf : p < u.minFac := by
        have ⟨_, _, humf_ge, _⟩ := minFac_mem_of_mem_primeProdSet (by omega) huP
        have h1 : (p : ℝ) < (u.minFac : ℝ) := lt_of_le_of_lt hp_le_Phi (lt_of_lt_of_le hU_gt (by exact_mod_cast humf_ge))
        exact_mod_cast h1
      have ⟨hmf, hdiv⟩ := minFac_mul_prime_of_lt hu1 hu_ne1 hp_pr hp_lt_umf
      have hp_z0 : z₀ ≤ p := by
        have h1 : (z₀ : ℝ) - 1 / 2 < (p : ℝ) := lt_of_le_of_lt hPlo_z0 hp_gt_Plo
        by_contra hlt; push Not at hlt
        have : (p : ℝ) + 1 ≤ (z₀ : ℝ) := by exact_mod_cast hlt
        linarith
      have hp_ztop : p ≤ z_top - 1 := by
        exact_mod_cast le_trans hp_le_Phi (le_trans hPhi_le (le_trans (Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith)) hG.hztop_ge_half))
      have hp_not_u : p ∉ u.primeFactors := fun h => by
        have := Nat.minFac_le_of_dvd hp_pr.two_le (Nat.dvd_of_mem_primeFactors h); omega
      have hcop : Nat.Coprime u p := ((Nat.Prime.coprime_iff_not_dvd hp_pr).mpr fun h =>
        hp_not_u (Nat.mem_primeFactors.mpr ⟨hp_pr, h, by omega⟩)).symm
      have hpf_eq : (u * p).primeFactors = insert p u.primeFactors := by
        rw [Nat.primeFactors_mul (by omega) hp_pr.ne_zero, hp_pr.primeFactors]; ext x; simp
      have hd_P : u * p ∈ primeProdSet r z₀ (z_top - 1) := by
        refine mem_primeProdSet_iff.mpr ⟨Nat.mul_pos hu1 hp_pr.pos, ?_, (Nat.squarefree_mul hcop).mpr ⟨hu_sqf, hp_pr.squarefree⟩,
          by rw [hpf_eq, Finset.card_insert_of_notMem hp_not_u, hu_card]; omega, fun q hq => ?_⟩
        · rw [show r = r - 1 + 1 by omega, pow_succ]; exact Nat.mul_le_mul hu_le hp_ztop
        · rw [hpf_eq, Finset.mem_insert] at hq
          rcases hq with rfl | hq'; exact ⟨hp_z0, hp_ztop⟩; exact ⟨le_trans hz₀_le_U (hu_pf q hq').1, (hu_pf q hq').2⟩
      have hd_A : u * p ∈ buchstabTypeIIBandA z₀ z_top τ X_R r := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hd_P, by rw [hdiv]; exact hu_cut,
          le_trans (Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith)) (le_trans hD_lo hlo.le)⟩,
         le_trans hD_lo hlo.le, le_trans hhi h2D_hi⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hd_A, hlo, hhi⟩,
        by rwa [hmf], by rwa [hmf], ?_, by rwa [hdiv], by rwa [hdiv]⟩
      rw [hdiv]; exact fun q hq => lt_of_lt_of_le hU_gt (by exact_mod_cast (hu_pf q hq).1)
  rw [dyadic_conv_sum_eq_swap (idealDiffWeight N Y) M_set S_prev D_good
    (fun m hm => (mem_primeProdSet_iff.mp hm).1) hD_iff]
  have hmatch : ∀ d ∈ D_good,
      (∑ m ∈ ((harmanSiftSet (X / d) d.minFac).filter
          (fun m => V_lo < ((d * m : ℕ) : ℝ) ∧ Squarefree (d * m) ∧
            (∀ q ∈ m.primeFactors, P_hi_j < (q : ℝ)) ∧ m.primeFactors.card = k)), idealDiffWeight N Y (d * m)) =
      (∑ m ∈ M_set.filter (fun m => d * m ≤ X), idealDiffWeight N Y (d * m)) -
      (∑ m ∈ M_set.filter (fun m => d * m ≤ X ∧ ¬ V_lo < ((d * m : ℕ) : ℝ)), idealDiffWeight N Y (d * m)) -
      (∑ m ∈ M_set.filter (fun m => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ ¬ Squarefree (d * m)), idealDiffWeight N Y (d * m)) := by
    intro d hd
    have hsp1 := (Finset.sum_filter_add_sum_filter_not (M_set.filter (fun m => d * m ≤ X))
      (fun m => V_lo < ((d * m : ℕ) : ℝ)) (fun m => idealDiffWeight N Y (d * m))).symm
    have hsp2 := (Finset.sum_filter_add_sum_filter_not ((M_set.filter (fun m => d * m ≤ X)).filter (fun m => V_lo < ((d * m : ℕ) : ℝ)))
      (fun m => Squarefree (d * m)) (fun m => idealDiffWeight N Y (d * m))).symm
    rw [show (M_set.filter (fun m => d * m ≤ X)).filter (fun m => ¬ V_lo < ((d * m : ℕ) : ℝ)) =
      M_set.filter (fun m => d * m ≤ X ∧ ¬ V_lo < ((d * m : ℕ) : ℝ)) by ext m; simp [and_assoc]] at hsp1
    rw [show ((M_set.filter (fun m => d * m ≤ X)).filter (fun m => V_lo < ((d * m : ℕ) : ℝ))).filter (fun m => ¬ Squarefree (d * m)) =
      M_set.filter (fun m => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ ¬ Squarefree (d * m)) by ext m; simp [and_assoc]] at hsp2
    suffices hgood_eq : (harmanSiftSet (X / d) d.minFac).filter
          (fun m => V_lo < ((d * m : ℕ) : ℝ) ∧ Squarefree (d * m) ∧
            (∀ q ∈ m.primeFactors, P_hi_j < (q : ℝ)) ∧ m.primeFactors.card = k) =
        ((M_set.filter (fun m => d * m ≤ X)).filter (fun m => V_lo < ((d * m : ℕ) : ℝ))).filter (fun m => Squarefree (d * m)) by
      rw [hgood_eq]; linarith
    have hd1 : 1 ≤ d := ((hD_iff d).mp hd).1
    have hdmf_le : (d.minFac : ℝ) ≤ P_hi_j := (Finset.mem_filter.mp hd).2.2.1
    ext m; simp only [M_set, Finset.mem_filter, mem_harmanSiftSet_iff, mem_primeProdSet_iff]; constructor
    · rintro ⟨⟨hm1, hm_div, _⟩, htop, hsq_dm, hq_gt, hcard⟩
      have hdm : d * m ≤ X := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd1).mp hm_div
      have hm_leX : m ≤ X := le_trans (Nat.le_mul_of_pos_left m hd1) hdm
      refine ⟨⟨⟨⟨hm1, le_trans hm_leX (Nat.le_self_pow (by omega) X), hsq_dm.squarefree_of_dvd (dvd_mul_left m d), hcard,
        fun q hq => ⟨(Nat.floor_lt hPhi_pos.le).mpr (hq_gt q hq), le_trans (Nat.le_of_dvd hm1 (Nat.dvd_of_mem_primeFactors hq)) hm_leX⟩⟩,
        hdm⟩, htop⟩, hsq_dm⟩
    · rintro ⟨⟨⟨⟨hm1, _, _, hcard, hpf⟩, hdm⟩, htop⟩, hsq_dm⟩
      refine ⟨⟨hm1, (Nat.le_div_iff_mul_le hd1).mpr (by rwa [mul_comm]), fun q hq hq_lt hqm => ?_⟩,
        htop, hsq_dm, fun q hq => lt_of_lt_of_le hU_gt (by exact_mod_cast (hpf q hq).1), hcard⟩
      have : (q : ℝ) < (d.minFac : ℝ) := by exact_mod_cast hq_lt
      have : (U_lo : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hpf q (Nat.mem_primeFactors.mpr ⟨hq, hqm, by omega⟩)).1
      linarith
  rw [Finset.sum_congr rfl hmatch, Finset.sum_sub_distrib, Finset.sum_sub_distrib]

set_option maxHeartbeats 2000000 in
theorem bandA_ge_two_topSlice_bound
    (hDyadic : TypeIIDyadicConvDiffHyp)
    {α τ ε : ℝ} (hα0 : 0 < α) (hα_le : α ≤ 1 / 12000)
    (hτ0 : 0 < τ) (hτ_60 : τ ≤ 1 / 60) (h8τ : 8 * τ ≤ α) (hε : 0 < ε)
    {r : ℕ} (hr : 2 ≤ r) :
    ∃ Y_min : ℕ, 24 ≤ Y_min ∧
      ∀ {Y : ℕ}, Y_min ≤ Y →
        ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
          let X : ℕ := 3 * N ^ 3
          let X_R : ℝ := ((3 * N ^ 3 : ℕ) : ℝ)
          let V_lo : ℝ := X_R / (Real.log X_R) ^ (4 : ℕ)
          let z₀ : ℕ := ⌊X_R ^ α⌋₊
          let z_top : ℕ := buchstabZTop N
          |∑ d ∈ buchstabTypeIIBandA z₀ z_top τ X_R r,
            harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac| ≤
            ε * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
  set K_max : ℕ := ⌊2 / α⌋₊
  have hK_pos : 1 ≤ K_max := Nat.le_floor (by rw [le_div_iff₀ hα0]; push_cast; linarith)
  obtain ⟨Y_dyad, C_Y_max, hYd24, hCY_pos, hDyadU⟩ := exists_uniform_dyadic_for_Icc hDyadic hτ0 (by linarith) K_max
  obtain ⟨C_strip, hCstrip_pos, hStrip⟩ := exists_multi_brun_thin_strip_upper_ab
  obtain ⟨C_sq, hCsq_pos, hSqB⟩ := card_fundDomainFinset_sq_prime_dvd_le
  obtain ⟨C_web, hCweb_pos, hWeb⟩ := weber_ideal_count
  set M_mult : ℕ := 2 ^ ⌊2 / α⌋₊
  set C_W : ℝ := Real.exp 48 * (2 / α) ^ (48 : ℕ)
  set C_P : ℝ := 48 * Real.log (2 / α) + 48
  set C_A0 : ℝ := (3 : ℝ) ^ (r - 1) * C_W
  have hCW_pos : 0 < C_W := by positivity
  have hCP_pos : 0 < C_P := by
    have := Real.log_nonneg ((one_le_div hα0).mpr (by linarith : α ≤ 2)); dsimp only [C_P]; linarith
  have hCA0_pos : 0 < C_A0 := by positivity
  set C_ucoll : ℝ := (2 * C_strip / α) * C_W * C_P * (192 / α)
  set C_mcoll : ℝ := (M_mult : ℝ) * (2 * C_strip / α) * C_P * (192 / α)
  have hCu_pos : 0 < C_ucoll := by positivity
  have hCm_pos : 0 < C_mcoll := by positivity
  set δ : ℝ := min (min (τ / 8) (α / 64)) (min ((ε / 12) / C_ucoll) ((ε / 12) / C_mcoll))
  have hδ0 : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
  have hδ_τ8 : δ ≤ τ / 8 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_α64 : δ ≤ α / 64 := le_trans (min_le_left _ _) (min_le_right _ _)
  set J_A : ℕ := ⌈((1 : ℝ) / 4 - τ / 2 - α) / δ⌉₊ + 1
  have hJA1 : 1 ≤ J_A := by omega
  have hJA_pos : (0 : ℝ) < (J_A : ℝ) := by exact_mod_cast hJA1
  set C_Y_tot : ℝ := 8 * (J_A : ℝ) * (K_max : ℝ) * C_Y_max * C_A0
  have hCYtot_pos : 0 < C_Y_tot := by
    have : (0 : ℝ) < (K_max : ℝ) := by exact_mod_cast hK_pos
    positivity
  set Y_min : ℕ := max Y_dyad (⌈C_Y_tot / (ε / 12)⌉₊ + 1)
  refine ⟨Y_min, le_trans hYd24 (le_max_left _ _), fun {Y} hY_ge => ?_⟩
  have hYd_le : Y_dyad ≤ Y := le_trans (le_max_left _ _) hY_ge
  have hY24 : 24 ≤ Y := le_trans hYd24 hYd_le
  obtain ⟨C_N_max, N_dyad, hCN_pos, _, hDyad_N⟩ := hDyadU hYd_le
  obtain ⟨C_rem, θ, N_st, hCrem_pos, hθ_pos, _, hSt_N⟩ := hStrip hY24 hα0 hα_le
  obtain ⟨N_geom, _, hGeom⟩ := exists_bridge_geom hα0 hα_le hτ0 hτ_60 hδ0 (by linarith) hY24
  set C_edge : ℝ := (2 * C_strip / α) * (2 * (C_W * (24 * (Real.log 2 + 1) / α)))
  set C_cut : ℝ := (2 * C_strip / α) * (2 * (J_A : ℝ) * C_W * (24 * (Real.log 2 + 1) / α))
  set C_u_sub : ℝ := (2 * C_strip / α) * C_W * C_P * (24 / α)
  set C_m_sub : ℝ := (M_mult : ℝ) * (2 * C_strip / α) * C_P * (24 / α)
  set C_nsq1 : ℝ := (1 + (J_A : ℝ) * (K_max : ℝ)) * ((M_mult : ℝ) * (2 * (12 + idealMainTermConst Y * C_sq)))
  set C_nsq2 : ℝ := (1 + (J_A : ℝ) * (K_max : ℝ)) * ((M_mult : ℝ) * 150)
  set C_low : ℝ := ((J_A : ℝ) * (K_max : ℝ)) * ((M_mult : ℝ) * (4 + idealMainTermConst Y * (gamma0 + C_web)))
  set C_cn_tot : ℝ := 8 * (J_A : ℝ) * (K_max : ℝ) * C_N_max * (C_A0 + 1)
  obtain ⟨N_log2, _, hNlog2⟩ := bridge_eventually_div_log_rpow_le (C_edge + C_cut + C_u_sub + C_m_sub) (p := 2) (ε := ε / 4) (by norm_num) (by positivity)
  obtain ⟨N_rem, _, hNrem⟩ := bridge_eventually_rpow_le_div_log ((3 + (M_mult : ℝ)) * C_rem) (η := θ) (ε := ε / 6) hθ_pos (by positivity)
  obtain ⟨N_nsq1, _, hNnsq1⟩ := bridge_eventually_rpow_le_div_log C_nsq1 (η := 2 * α) (ε := ε / 12) (by positivity) (by positivity)
  obtain ⟨N_nsq2, _, hNnsq2⟩ := bridge_eventually_rpow_le_div_log C_nsq2 (η := (1 : ℝ) / 2) (ε := ε / 12) (by norm_num) (by positivity)
  obtain ⟨N_low, _, hNlow⟩ := bridge_eventually_div_log_rpow_le C_low (p := (8 : ℝ) / 3) (ε := ε / 12) (by norm_num) (by positivity)
  obtain ⟨N_cn, _, hNcn⟩ := bridge_eventually_log_add_one_sq_div_log_sq_le C_cn_tot (ε := ε / 12) (by positivity)
  set N₀ : ℕ := max (max (max N_dyad N_st) (max N_geom N_cn)) (max (max N_log2 N_rem) (max (max N_nsq1 N_nsq2) (max N_low 16)))
  refine ⟨N₀, le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))), fun N hN => ?_⟩
  intro X X_R V_lo z₀ z_top
  have hN_L := le_trans (le_max_left _ _) hN
  have hN_R := le_trans (le_max_right _ _) hN
  have hG := hGeom N (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN_L))
  have hst := hSt_N N (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN_L))
  have hN_dy : N_dyad ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN_L)
  have hN16 : 16 ≤ N := hG.hN16
  have hL_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hXpos : 0 < X_R := by linarith [hG.hX1]
  have hz2 : 2 ≤ z₀ := by have := hG.hYz₀; dsimp only [z₀, X_R]; omega
  have hV_ge : 4 * X_R ^ (1 - τ / 2) ≤ V_lo := by
    have hlog_pos : 0 < (Real.log X_R) ^ (4 : ℕ) := by
      have := hG.hXτ2_ge8
      have := le_trans (Real.rpow_le_rpow_of_exponent_le hG.hX1 (show τ / 2 ≤ 1 by linarith)) (Real.rpow_one X_R).le
      exact pow_pos (Real.log_pos (by linarith)) 4
    dsimp only [V_lo]; rw [le_div_iff₀ hlog_pos]
    have h1 := mul_le_mul_of_nonneg_left hG.hlog4_le (Real.rpow_nonneg hXpos.le (1 - τ / 2))
    have h2 : X_R ^ (1 - τ / 2) * X_R ^ (τ / 2) = X_R := by rw [← Real.rpow_add hXpos]; ring_nf; exact Real.rpow_one X_R
    linarith
  set A : ℝ := X_R ^ ((1 : ℝ) / 3 + τ)
  set B : ℝ := X_R ^ ((1 : ℝ) / 2 - τ)
  have hA1 : 1 ≤ A := Real.one_le_rpow hG.hX1 (by positivity)
  have hApos : 0 < A := by linarith
  have hAB : A ≤ B := Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith)
  have hBX : B ≤ X_R := le_trans (Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith)) (Real.rpow_one X_R).le
  set T : ℕ := ⌊Real.log (B / A) / Real.log 2⌋₊
  have ⟨hAT_le, hB_lt, hT_slices⟩ := dyadic_slice_count_props hApos hAB
  have hT_le_L : (T : ℝ) ≤ 8 * Real.log (N : ℝ) := dyadic_slice_count_le_log hN16 hA1 hAB hBX
  set P : ℕ → ℝ := gridA X_R z₀ α δ
  set γ : ℝ := 4 * δ / α
  have hγ0 : 0 < γ := by positivity
  have hP0_eq : P 0 = (z₀ : ℝ) - 1 / 2 := by dsimp only [P, gridA]; simp only [↓reduceIte]
  have hP_succ : ∀ j : ℕ, P (j + 1) = X_R ^ (α + ((j + 1 : ℕ) : ℝ) * δ) := fun j => by
    dsimp only [P, gridA]; simp only [Nat.succ_ne_zero, ↓reduceIte]
  have hP_mono : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → P j₁ ≤ P j₂ := by
    intro j₁ j₂ hle; dsimp only [P, gridA]; split_ifs with h1 h2
    · exact le_rfl
    · have hz_le : (z₀ : ℝ) ≤ X_R ^ α := Nat.floor_le (by positivity)
      have h2' : X_R ^ α ≤ X_R ^ (α + (j₂ : ℝ) * δ) :=
        Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j₂) hδ0.le])
      linarith
    · omega
    · exact Real.rpow_le_rpow_of_exponent_le hG.hX1 (by gcongr)
  have hP_lo : ∀ j < J_A, (N : ℝ) ^ (2 * α) ≤ P j := fun j _ =>
    le_trans (by rw [hP0_eq]; exact hG.hz₀_sub_half) (hP_mono 0 j (Nat.zero_le j))
  have hP_step : ∀ j < J_A, P (j + 1) ≤ (P j) ^ (1 + γ) := by
    intro j _; by_cases hj0 : j = 0
    · subst hj0
      have h1 : X_R ^ (α - δ) ≤ P 0 := by rw [hP0_eq]; exact hG.hz₀_sub_rpow
      have hexp : α + ((0 + 1 : ℕ) : ℝ) * δ ≤ (α - δ) * (1 + γ) := by
        dsimp only [γ]; have hrew : (α - δ) * (1 + 4 * δ / α) - (α + ((0 + 1 : ℕ) : ℝ) * δ) = δ * (2 - 4 * δ / α) := by
          push_cast; field_simp [hα0.ne']; ring
        have hdiv_le : 4 * δ / α ≤ 1 := (div_le_one hα0).mpr (by linarith)
        linarith [mul_nonneg hδ0.le (show 0 ≤ 2 - 4 * δ / α by linarith)]
      calc P 1 = X_R ^ (α + ((0 + 1 : ℕ) : ℝ) * δ) := hP_succ 0
        _ ≤ X_R ^ ((α - δ) * (1 + γ)) := Real.rpow_le_rpow_of_exponent_le hG.hX1 hexp
        _ = (X_R ^ (α - δ)) ^ (1 + γ) := Real.rpow_mul hXpos.le _ _
        _ ≤ (P 0) ^ (1 + γ) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    · have hexp : α + ((j + 1 : ℕ) : ℝ) * δ ≤ (α + (j : ℝ) * δ) * (1 + γ) := by
        dsimp only [γ]; push_cast
        have : (α + (j : ℝ) * δ) * (1 + 4 * δ / α) - (α + ((j : ℝ) + 1) * δ) = 3 * δ + 4 * (j : ℝ) * δ ^ 2 / α := by
          field_simp [hα0.ne']; ring
        linarith [show 0 ≤ 4 * (j : ℝ) * δ ^ 2 / α by positivity]
      calc P (j + 1) = X_R ^ (α + ((j + 1 : ℕ) : ℝ) * δ) := hP_succ j
        _ ≤ X_R ^ ((α + (j : ℝ) * δ) * (1 + γ)) := Real.rpow_le_rpow_of_exponent_le hG.hX1 hexp
        _ = (P j) ^ (1 + γ) := by dsimp only [P, gridA]; simp only [hj0, ↓reduceIte]; exact Real.rpow_mul hXpos.le _ _
  have hP_lt : ∀ j < J_A, P j < P (j + 1) := by
    intro j _; by_cases hj0 : j = 0
    · subst hj0
      have h1 : P 0 < X_R ^ α := by rw [hP0_eq]; linarith [Nat.floor_le (show 0 ≤ X_R ^ α by positivity)]
      have h2 : X_R ^ α ≤ P 1 := by
        rw [hP_succ 0]; exact Real.rpow_le_rpow_of_exponent_le hG.hX1 (by push_cast; linarith)
      linarith
    · rw [hP_succ j]; dsimp only [P, gridA]; simp only [hj0, ↓reduceIte]
      have hprod : X_R ^ (α + (j : ℝ) * δ) * X_R ^ δ = X_R ^ (α + ((j + 1 : ℕ) : ℝ) * δ) := by
        rw [← Real.rpow_add hXpos]; congr 1; push_cast; ring
      have hpos : 0 < X_R ^ (α + (j : ℝ) * δ) := Real.rpow_pos_of_pos hXpos _
      have hm := mul_le_mul_of_nonneg_left hG.hXδ_ge8 hpos.le
      linarith
  have hPJA_ge : X_R ^ ((1 : ℝ) / 4 - τ / 2) ≤ P J_A := by
    dsimp only [P, gridA]; simp only [show J_A ≠ 0 by omega, ↓reduceIte]
    refine Real.rpow_le_rpow_of_exponent_le hG.hX1 ?_
    have hmul := mul_le_mul_of_nonneg_right (Nat.le_ceil (((1 : ℝ) / 4 - τ / 2 - α) / δ)) hδ0.le
    rw [div_mul_cancel₀ _ hδ0.ne'] at hmul; dsimp only [J_A]; push_cast; linarith
  have hPJA_le : P J_A ≤ X_R ^ ((1 : ℝ) / 4 - τ / 4) := by
    dsimp only [P, gridA]; simp only [show J_A ≠ 0 by omega, ↓reduceIte]
    refine Real.rpow_le_rpow_of_exponent_le hG.hX1 ?_
    have hmul := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg (by linarith) hδ0.le : 0 ≤ ((1 : ℝ) / 4 - τ / 2 - α) / δ)) hδ0
    rw [add_mul, div_mul_cancel₀ _ hδ0.ne', one_mul] at hmul; dsimp only [J_A]; push_cast; linarith
  have hz₀_le_U : ∀ j : ℕ, z₀ ≤ ⌊P (j + 1)⌋₊ + 1 := fun j => by
    have hfl := Nat.lt_floor_add_one (P (j + 1))
    have hp0 : (z₀ : ℝ) - 1 / 2 ≤ P (j + 1) := by rw [← hP0_eq]; exact hP_mono 0 (j + 1) (Nat.zero_le _)
    by_contra hlt; push Not at hlt
    have : ((⌊P (j + 1)⌋₊ + 1 : ℕ) : ℝ) + 1 ≤ (z₀ : ℝ) := by exact_mod_cast hlt
    push_cast at this; linarith
  set BAr := buchstabTypeIIBandA z₀ z_top τ X_R r
  have hBAr_sub_X : BAr ⊆ primeProdSet r z₀ X := by
    intro d hd
    have ⟨hd1, hdle, hsq, hcard, hpf⟩ := mem_primeProdSet_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
    have hzt_X : z_top - 1 ≤ X := by
      rw [show z_top - 1 = Nat.sqrt (3 * N ^ 3) by dsimp only [z_top]; unfold buchstabZTop; omega]
      exact Nat.sqrt_le_self (3 * N ^ 3)
    exact mem_primeProdSet_iff.mpr ⟨hd1, le_trans hdle (Nat.pow_le_pow_left hzt_X r),
      hsq, hcard, fun p hp => ⟨(hpf p hp).1, le_trans (hpf p hp).2 hzt_X⟩⟩
  have hBAr_N85 : ∀ d ∈ BAr, 1 ≤ d ∧ (d : ℝ) ≤ (N : ℝ) ^ ((8 : ℝ) / 5) ∧ Squarefree d ∧
      ∀ p ∈ d.primeFactors, z₀ ≤ p := fun d hd => by
    have ⟨hdL, _, hd_leB⟩ := Finset.mem_filter.mp hd
    have ⟨hd1, _, hsq, _, hpf⟩ := mem_primeProdSet_iff.mp (Finset.mem_filter.mp hdL).1
    exact ⟨hd1, le_trans hd_leB (le_trans (Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith)) hG.hXhalf_N85), hsq, fun p hp => (hpf p hp).1⟩
  have hminFac_in_grid : ∀ d ∈ BAr, ∃ j < J_A, P j < (d.minFac : ℝ) ∧ (d.minFac : ℝ) ≤ P (j + 1) := by
    intro d hd
    have ⟨hdL, _, hd_leB⟩ := Finset.mem_filter.mp hd
    have hdP := (Finset.mem_filter.mp hdL).1
    have ⟨hd1, _, _, hcard, _⟩ := mem_primeProdSet_iff.mp hdP
    have ⟨hp_pr, _, hp_z0, _⟩ := minFac_mem_of_mem_primeProdSet (by omega) hdP
    have hP0_lt : P 0 < (d.minFac : ℝ) := by rw [hP0_eq]; linarith [show (z₀ : ℝ) ≤ (d.minFac : ℝ) by exact_mod_cast hp_z0]
    have hle_PJA : (d.minFac : ℝ) ≤ P J_A := by
      set p := d.minFac; set u := d / p
      have hd_eq : d = u * p := (Nat.div_mul_cancel (Nat.minFac_dvd d)).symm
      have hu1 : 1 ≤ u := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.minFac_dvd d)) hp_pr.pos
      have hu_ne1 : u ≠ 1 := fun h1 => by rw [h1, one_mul] at hd_eq; rw [hd_eq, hp_pr.primeFactors, Finset.card_singleton] at hcard; omega
      have hp_le_u : p ≤ u := le_trans (Nat.minFac_le_of_dvd (Nat.minFac_prime hu_ne1).two_le (dvd_trans (Nat.minFac_dvd u) ⟨p, hd_eq⟩)) (Nat.minFac_le hu1)
      have hp2_le : (p : ℝ) ^ 2 ≤ (X_R ^ ((1 : ℝ) / 4 - τ / 2)) ^ 2 := by
        have h1 : (p : ℝ) ^ 2 ≤ (d : ℝ) := by exact_mod_cast (show p ^ 2 ≤ d by rw [sq, hd_eq]; exact Nat.mul_le_mul_right p hp_le_u)
        have h2 : (X_R ^ ((1 : ℝ) / 4 - τ / 2)) ^ 2 = B := by dsimp only [B]; rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; push_cast; ring
        linarith
      have hp_le_4 : (p : ℝ) ≤ X_R ^ ((1 : ℝ) / 4 - τ / 2) := by
        by_contra hlt; push Not at hlt; linarith [pow_lt_pow_left₀ hlt (Real.rpow_nonneg hXpos.le _) (by norm_num : 2 ≠ 0)]
      exact le_trans hp_le_4 hPJA_ge
    have hne : ((Finset.range J_A).filter (fun j => (d.minFac : ℝ) ≤ P (j + 1))).Nonempty :=
      ⟨J_A - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hJA1; omega), by rwa [show J_A - 1 + 1 = J_A by have := hJA1; omega]⟩⟩
    set j0 := ((Finset.range J_A).filter (fun j => (d.minFac : ℝ) ≤ P (j + 1))).min' hne
    have hj0_mem := Finset.min'_mem _ hne
    have hj0_lt : j0 < J_A := Finset.mem_range.mp (Finset.mem_filter.mp hj0_mem).1
    refine ⟨j0, hj0_lt, ?_, (Finset.mem_filter.mp hj0_mem).2⟩
    by_cases h0 : j0 = 0
    · rw [h0]; exact hP0_lt
    · by_contra hle; push Not at hle
      have hprev : j0 - 1 ∈ (Finset.range J_A).filter (fun j => (d.minFac : ℝ) ≤ P (j + 1)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rwa [show j0 - 1 + 1 = j0 by omega]⟩
      have := Finset.min'_le _ _ hprev; omega
  set D_core := BAr.filter (fun d : ℕ => A < (d : ℝ) ∧ (d : ℝ) ≤ A * (2 : ℝ) ^ T)
  set D_edge := BAr.filter (fun d : ℕ => ¬ (A < (d : ℝ) ∧ (d : ℝ) ≤ A * (2 : ℝ) ^ T))
  let D_good : ℕ → ℕ → Finset ℕ := fun t j =>
    (BAr.filter (fun d : ℕ => A * (2 : ℝ) ^ t < (d : ℝ) ∧ (d : ℝ) ≤ 2 * (A * (2 : ℝ) ^ t))).filter
      (fun d : ℕ => P j < (d.minFac : ℝ) ∧ (d.minFac : ℝ) ≤ P (j + 1) ∧
        (∀ q ∈ (d / d.minFac).primeFactors, P (j + 1) < (q : ℝ)) ∧
        2 * (A * (2 : ℝ) ^ t) / P (j + 1) < ((d / d.minFac : ℕ) : ℝ) ∧
        ((d / d.minFac : ℕ) : ℝ) ≤ (A * (2 : ℝ) ^ t) / P j)
  set D_good_all : Finset ℕ := (Finset.range T).biUnion (fun t => (Finset.range J_A).biUnion (D_good t))
  set D_bad_core : Finset ℕ := D_core.filter (fun d => d ∉ D_good_all)
  have hDgood_sub : D_good_all ⊆ D_core := by
    intro d hd; obtain ⟨t, ht, hd_j⟩ := Finset.mem_biUnion.mp hd; obtain ⟨j, _, hd_tj⟩ := Finset.mem_biUnion.mp hd_j
    have ⟨hdB, hlo, hhi⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hd_tj).1
    have htT : t < T := Finset.mem_range.mp ht
    have h2 : 2 * (A * (2 : ℝ) ^ t) ≤ A * (2 : ℝ) ^ T := by
      rw [show 2 * (A * (2 : ℝ) ^ t) = A * (2 : ℝ) ^ (t + 1) by rw [pow_succ]; ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hApos.le
    exact Finset.mem_filter.mpr ⟨hdB, lt_of_le_of_lt (hT_slices t htT).1 hlo, le_trans hhi h2⟩
  have hDgood_disj_j : ∀ t : ℕ, Set.PairwiseDisjoint (↑(Finset.range J_A) : Set ℕ) (D_good t) := by
    intro t j₁ _ j₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro d h1 h2
    have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hP_mono (j₁ + 1) j₂ (by omega)]
    · linarith [hP_mono (j₂ + 1) j₁ (by omega)]
  have hDgood_disj_t : Set.PairwiseDisjoint (↑(Finset.range T) : Set ℕ) (fun t => (Finset.range J_A).biUnion (D_good t)) := by
    intro t₁ _ t₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro d h1 h2
    obtain ⟨_, _, hd1⟩ := Finset.mem_biUnion.mp h1; obtain ⟨_, _, hd2⟩ := Finset.mem_biUnion.mp h2
    have ⟨_, hlo1, hhi1⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hd1).1
    have ⟨_, hlo2, hhi2⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hd2).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 * (A * (2 : ℝ) ^ t₁) ≤ A * (2 : ℝ) ^ t₂ := by
        rw [show 2 * (A * (2 : ℝ) ^ t₁) = A * (2 : ℝ) ^ (t₁ + 1) by rw [pow_succ]; ring]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hApos.le
      linarith
    · have : 2 * (A * (2 : ℝ) ^ t₂) ≤ A * (2 : ℝ) ^ t₁ := by
        rw [show 2 * (A * (2 : ℝ) ^ t₂) = A * (2 : ℝ) ^ (t₂ + 1) by rw [pow_succ]; ring]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hApos.le
      linarith
  set D_ucoll : Finset ℕ := (primeProdSet r z₀ (z_top - 1)).filter
    (fun d => ∃ j < J_A, P j < (d.minFac : ℝ) ∧ ∃ q ∈ (d / d.minFac).primeFactors, (q : ℝ) ≤ P (j + 1))
  set D_cut : Finset ℕ := (Finset.range J_A).biUnion (fun j =>
    (primeProdSet r z₀ (z_top - 1)).filter (fun d : ℕ => P j < (d.minFac : ℝ) ∧ (d.minFac : ℝ) ≤ 2 * P j) ∪
    (primeProdSet r z₀ (z_top - 1)).filter (fun d : ℕ => (1 / 2 : ℝ) * P (j + 1) < (d.minFac : ℝ) ∧ (d.minFac : ℝ) ≤ P (j + 1)))
  have hbad_sub : D_bad_core ⊆ D_ucoll ∪ D_cut := by
    intro d hd; have ⟨hd_core, hd_not⟩ := Finset.mem_filter.mp hd
    have ⟨hdB, hlo_A, hhi_AT⟩ := Finset.mem_filter.mp hd_core
    have hdP := (Finset.mem_filter.mp (Finset.mem_filter.mp hdB).1).1
    obtain ⟨j, hjJ, hPj_lt, hPj_hi⟩ := hminFac_in_grid d hdB
    have hex_t : ∃ t < T, A * (2 : ℝ) ^ t < (d : ℝ) ∧ (d : ℝ) ≤ 2 * (A * (2 : ℝ) ^ t) := by
      have hne_t : ((Finset.range T).filter (fun t => (d : ℝ) ≤ 2 * (A * (2 : ℝ) ^ t))).Nonempty := by
        by_cases hT0 : T = 0
        · rw [hT0, pow_zero, mul_one] at hhi_AT; linarith
        · refine ⟨T - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
          have heq : 2 * (A * (2 : ℝ) ^ (T - 1)) = A * (2 : ℝ) ^ T := by
            conv_rhs => rw [show T = (T - 1) + 1 by omega]
            rw [pow_succ]; ring
          linarith
      set t0 := ((Finset.range T).filter (fun t => (d : ℝ) ≤ 2 * (A * (2 : ℝ) ^ t))).min' hne_t
      have ht0_mem := Finset.min'_mem _ hne_t
      have ht0_lt : t0 < T := Finset.mem_range.mp (Finset.mem_filter.mp ht0_mem).1
      refine ⟨t0, ht0_lt, ?_, (Finset.mem_filter.mp ht0_mem).2⟩
      by_cases h0 : t0 = 0
      · rw [h0, pow_zero, mul_one]; exact hlo_A
      · by_contra hle; push Not at hle
        have hprev : t0 - 1 ∈ (Finset.range T).filter (fun t => (d : ℝ) ≤ 2 * (A * (2 : ℝ) ^ t)) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
          have heq : 2 * (A * (2 : ℝ) ^ (t0 - 1)) = A * (2 : ℝ) ^ t0 := by
            conv_rhs => rw [show t0 = (t0 - 1) + 1 by omega]
            rw [pow_succ]; ring
          linarith
        have := Finset.min'_le _ _ hprev; omega
    obtain ⟨t, htT, hDt_lo, hDt_hi⟩ := hex_t
    by_cases huc : ∃ q ∈ (d / d.minFac).primeFactors, (q : ℝ) ≤ P (j + 1)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hdP, j, hjJ, hPj_lt, huc⟩)
    · push Not at huc; refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjJ, ?_⟩)
      have hd_not_tj : d ∉ D_good t j := fun hmem =>
        hd_not (Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr htT, Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjJ, hmem⟩⟩)
      have hmul_eq : ((d / d.minFac : ℕ) : ℝ) * (d.minFac : ℝ) = (d : ℝ) := by exact_mod_cast Nat.div_mul_cancel (Nat.minFac_dvd d)
      have hPj_pos : 0 < P j := lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _) (hP_lo j hjJ)
      have hPj1_pos : 0 < P (j + 1) := lt_trans hPj_pos (hP_lt j hjJ)
      by_cases h1 : 2 * (A * (2 : ℝ) ^ t) / P (j + 1) < ((d / d.minFac : ℕ) : ℝ)
      · have h2 : (A * (2 : ℝ) ^ t) / P j < ((d / d.minFac : ℕ) : ℝ) := by
          by_contra hle; push Not at hle
          exact hd_not_tj (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hdB, hDt_lo, hDt_hi⟩, hPj_lt, hPj_hi, huc, h1, hle⟩)
        have ha := (div_lt_iff₀ hPj_pos).mp h2
        have hdmf_le : (d.minFac : ℝ) ≤ 2 * P j := by
          have hu_pos : (0 : ℝ) < ((d / d.minFac : ℕ) : ℝ) := by
            by_contra h0; push Not at h0
            have : ((d / d.minFac : ℕ) : ℝ) * P j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 hPj_pos.le
            have : 0 < A * (2 : ℝ) ^ t := by positivity
            linarith
          have hm : ((d / d.minFac : ℕ) : ℝ) * (d.minFac : ℝ) ≤ ((d / d.minFac : ℕ) : ℝ) * (2 * P j) := by linarith
          exact le_of_mul_le_mul_left hm hu_pos
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hdP, hPj_lt, hdmf_le⟩)
      · push Not at h1; have ha := (le_div_iff₀ hPj1_pos).mp h1
        have hdmf_gt : (1 / 2 : ℝ) * P (j + 1) < (d.minFac : ℝ) := by
          have hu_pos : (0 : ℝ) < ((d / d.minFac : ℕ) : ℝ) := by
            by_contra h0; push Not at h0
            have : ((d / d.minFac : ℕ) : ℝ) * (d.minFac : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 (Nat.cast_nonneg _)
            have : 0 < A * (2 : ℝ) ^ t := by positivity
            linarith
          have hm : ((d / d.minFac : ℕ) : ℝ) * ((1 / 2 : ℝ) * P (j + 1)) < ((d / d.minFac : ℕ) : ℝ) * (d.minFac : ℝ) := by linarith
          exact lt_of_mul_lt_mul_left hm hu_pos.le
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hdP, hdmf_gt, hPj_hi⟩)
  have hbad_edge_bd : |∑ d ∈ D_edge, harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac| +
      |∑ d ∈ D_bad_core, harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac| ≤
      (2 * C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) *
        ((∑ d ∈ D_edge, buchstabW6 d) + (∑ d ∈ D_bad_core, buchstabW6 d)) + 2 * C_rem * (N : ℝ) ^ (2 - θ) := by
    have hmb1 := abs_sum_pairs_le_multi_brun hCstrip_pos hα0 hN16 hG.hYz₀ hst (Dset := D_edge)
      (M := fun d => (harmanSiftSet (X / d) d.minFac).filter (fun m => V_lo < ((d * m : ℕ) : ℝ)))
      (fun d hd => hBAr_N85 d (Finset.mem_filter.mp hd).1)
      (fun d hd m hm => by
        have hmf_ge := (minFac_mem_of_mem_primeProdSet (by omega) (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1).2.2.1
        have ⟨hm1, hmle, hrough⟩ := mem_harmanSiftSet_iff.mp (Finset.mem_filter.mp hm).1
        exact mem_harmanSiftSet_iff.mpr ⟨hm1, hmle, fun q hq hqz => hrough q hq (lt_of_lt_of_le hqz hmf_ge)⟩)
    have hmb2 := abs_sum_pairs_le_multi_brun hCstrip_pos hα0 hN16 hG.hYz₀ hst (Dset := D_bad_core)
      (M := fun d => (harmanSiftSet (X / d) d.minFac).filter (fun m => V_lo < ((d * m : ℕ) : ℝ)))
      (fun d hd => hBAr_N85 d (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1)
      (fun d hd m hm => by
        have hmf_ge := (minFac_mem_of_mem_primeProdSet (by omega) (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1).1).2.2.1
        have ⟨hm1, hmle, hrough⟩ := mem_harmanSiftSet_iff.mp (Finset.mem_filter.mp hm).1
        exact mem_harmanSiftSet_iff.mpr ⟨hm1, hmle, fun q hq hqz => hrough q hq (lt_of_lt_of_le hqz hmf_ge)⟩)
    unfold harmanSiftSumTop; dsimp only [X, X_R, z₀] at hmb1 hmb2 ⊢; linarith
  have hW_edge : ∑ d ∈ D_edge, buchstabW6 d ≤ 2 * (C_W * (24 * (Real.log 2 + 1) / (α * Real.log (N : ℝ)))) := by
    set S1 := (primeProdSet r z₀ (z_top - 1)).filter (fun d : ℕ => A ≤ (d : ℝ) ∧ (d : ℝ) ≤ 2 * A)
    set S2 := (primeProdSet r z₀ (z_top - 1)).filter (fun d : ℕ => B / 2 ≤ (d : ℝ) ∧ (d : ℝ) ≤ B)
    have hsub : D_edge ⊆ S1 ∪ S2 := fun d hd => by
      have ⟨hdA, hnot⟩ := Finset.mem_filter.mp hd; have ⟨hdL, hgeA, hleB⟩ := Finset.mem_filter.mp hdA
      have hdP := (Finset.mem_filter.mp hdL).1
      by_cases hgtA : A < (d : ℝ)
      · have hgtAT : A * (2 : ℝ) ^ T < (d : ℝ) := by by_contra h; push Not at h; exact hnot ⟨hgtA, h⟩
        have : B < 2 * (A * (2 : ℝ) ^ T) := by linarith [show A * (2 : ℝ) ^ (T + 1) = 2 * (A * (2 : ℝ) ^ T) by rw [pow_succ]; ring]
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hdP, by linarith, hleB⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hdP, hgeA, by linarith⟩)
    have h1 := sum_buchstabW6_band_le (N := N) (z₀ := z₀) (P_hi := z_top - 1) (r := r) (by omega) hα0 (by linarith) (by omega) hz2 hG.hz₀_lo hG.hz₀_e hG.hztop_N4 hApos (by norm_num : (1 : ℝ) ≤ 2) le_rfl
    have h2 := sum_buchstabW6_band_le (N := N) (z₀ := z₀) (P_hi := z_top - 1) (r := r) (by omega) hα0 (by linarith) (by omega) hz2 hG.hz₀_lo hG.hz₀_e hG.hztop_N4 (show 0 < B / 2 by positivity) (by norm_num : (1 : ℝ) ≤ 2) (by ring_nf; exact le_rfl)
    have hu := Finset.sum_union_inter (s₁ := S1) (s₂ := S2) (f := buchstabW6)
    have hnn : 0 ≤ ∑ d ∈ S1 ∩ S2, buchstabW6 d := Finset.sum_nonneg fun _ _ => buchstabW6_nonneg _
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := buchstabW6) hsub fun d _ _ => buchstabW6_nonneg d
    dsimp only [C_W]; linarith
  have hW_ucoll : ∑ d ∈ D_ucoll, buchstabW6 d ≤ C_W * (C_P * (48 * (γ + 1 / (2 * α * Real.log (N : ℝ))))) :=
    sum_buchstabW6_grid_r_coll_le hr hα0 (by linarith) hγ0 (by omega) hz2 hG.hz₀_lo hG.hz₀_e hG.hztop_N4
      hP_mono hP_lo hP_step (Dset := D_ucoll) (fun d hd => Finset.mem_filter.mp hd)
  have hW_cut : ∑ d ∈ D_cut, buchstabW6 d ≤ 2 * (J_A : ℝ) * (C_W * (24 * (Real.log 2 + 1) / (α * Real.log (N : ℝ)))) := by
    refine le_trans (sum_biUnion_le_sum_nonneg (Finset.range J_A) _ buchstabW6 buchstabW6_nonneg) ?_
    have hper : ∀ j ∈ Finset.range J_A,
        ∑ d ∈ (primeProdSet r z₀ (z_top - 1)).filter (fun d : ℕ => P j < (d.minFac : ℝ) ∧ (d.minFac : ℝ) ≤ 2 * P j) ∪
              (primeProdSet r z₀ (z_top - 1)).filter (fun d : ℕ => (1 / 2 : ℝ) * P (j + 1) < (d.minFac : ℝ) ∧ (d.minFac : ℝ) ≤ P (j + 1)),
            buchstabW6 d ≤ 2 * (C_W * (24 * (Real.log 2 + 1) / (α * Real.log (N : ℝ)))) := by
      intro j hj; have hjJ := Finset.mem_range.mp hj
      have hPj_pos : 0 < P j := lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _) (hP_lo j hjJ)
      have hPj1_pos : 0 < P (j + 1) := lt_trans hPj_pos (hP_lt j hjJ)
      set F1 := (primeProdSet r z₀ (z_top - 1)).filter (fun d : ℕ => P j < (d.minFac : ℝ) ∧ (d.minFac : ℝ) ≤ 2 * P j)
      set F2 := (primeProdSet r z₀ (z_top - 1)).filter (fun d : ℕ => (1 / 2 : ℝ) * P (j + 1) < (d.minFac : ℝ) ∧ (d.minFac : ℝ) ≤ P (j + 1))
      have h1 : ∑ d ∈ F1, buchstabW6 d ≤ C_W * (24 * (Real.log 2 + 1) / (α * Real.log (N : ℝ))) :=
        sum_buchstabW6_minFac_band_le (N := N) (z₀ := z₀) (P_hi := z_top - 1) (r := r) (by omega)
          hα0 (by linarith) (by omega) hz2 hG.hz₀_lo hG.hz₀_e hG.hztop_N4 hPj_pos (by norm_num : (1 : ℝ) ≤ 2) le_rfl
      have h2 : ∑ d ∈ F2, buchstabW6 d ≤ C_W * (24 * (Real.log 2 + 1) / (α * Real.log (N : ℝ))) :=
        sum_buchstabW6_minFac_band_le (N := N) (z₀ := z₀) (P_hi := z_top - 1) (r := r) (by omega)
          hα0 (by linarith) (by omega) hz2 hG.hz₀_lo hG.hz₀_e hG.hztop_N4 (show 0 < (1 / 2 : ℝ) * P (j + 1) by positivity)
          (by norm_num : (1 : ℝ) ≤ 2) (by ring_nf; exact le_rfl)
      have hu := Finset.sum_union_inter (f := buchstabW6) (s₁ := F1) (s₂ := F2)
      have hnn : 0 ≤ ∑ d ∈ F1 ∩ F2, buchstabW6 d := Finset.sum_nonneg fun _ _ => buchstabW6_nonneg _
      linarith
    refine le_trans (Finset.sum_le_sum hper) ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring_nf; exact le_rfl
  have hW_bad : ∑ d ∈ D_bad_core, buchstabW6 d ≤ (∑ d ∈ D_ucoll, buchstabW6 d) + ∑ d ∈ D_cut, buchstabW6 d := by
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := buchstabW6) hbad_sub fun d _ _ => buchstabW6_nonneg d
    have hu := Finset.sum_union_inter (s₁ := D_ucoll) (s₂ := D_cut) (f := buchstabW6)
    have hnn : 0 ≤ ∑ d ∈ D_ucoll ∩ D_cut, buchstabW6 d := Finset.sum_nonneg fun _ _ => buchstabW6_nonneg _
    linarith
  let M_top : ℕ → Finset ℕ := fun d => (harmanSiftSet (X / d) d.minFac).filter (fun m => V_lo < ((d * m : ℕ) : ℝ))
  let M_nsq : ℕ → Finset ℕ := fun d => (M_top d).filter (fun m => ¬ Squarefree (d * m))
  let M_mcoll : ℕ → ℕ → Finset ℕ := fun j d =>
    ((M_top d).filter (fun m => Squarefree (d * m))).filter (fun m : ℕ => ¬ ∀ q ∈ m.primeFactors, P (j + 1) < (q : ℝ))
  let M_good : ℕ → ℕ → ℕ → Finset ℕ := fun j k d =>
    (harmanSiftSet (X / d) d.minFac).filter (fun m : ℕ =>
      V_lo < ((d * m : ℕ) : ℝ) ∧ Squarefree (d * m) ∧ (∀ q ∈ m.primeFactors, P (j + 1) < (q : ℝ)) ∧ m.primeFactors.card = k)
  have hsplit_good_d : ∀ t < T, ∀ j < J_A, ∀ d ∈ D_good t j,
      harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac =
        (∑ m ∈ M_nsq d, idealDiffWeight N Y (d * m)) + (∑ m ∈ M_mcoll j d, idealDiffWeight N Y (d * m)) +
        ∑ k ∈ Finset.Icc 1 K_max, ∑ m ∈ M_good j k d, idealDiffWeight N Y (d * m) := by
    intro t _ j _ d hd
    have h1 : harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac =
        (∑ m ∈ (M_top d).filter (fun m => Squarefree (d * m)), idealDiffWeight N Y (d * m)) +
        (∑ m ∈ M_nsq d, idealDiffWeight N Y (d * m)) := by
      unfold harmanSiftSumTop; exact (Finset.sum_filter_add_sum_filter_not (M_top d) (fun m => Squarefree (d * m)) _).symm
    have h2 : (∑ m ∈ (M_top d).filter (fun m => Squarefree (d * m)), idealDiffWeight N Y (d * m)) =
        (∑ m ∈ ((M_top d).filter (fun m => Squarefree (d * m))).filter
            (fun m : ℕ => ∀ q ∈ m.primeFactors, P (j + 1) < (q : ℝ)), idealDiffWeight N Y (d * m)) +
        (∑ m ∈ M_mcoll j d, idealDiffWeight N Y (d * m)) :=
      (Finset.sum_filter_add_sum_filter_not _ (fun m : ℕ => ∀ q ∈ m.primeFactors, P (j + 1) < (q : ℝ)) _).symm
    have h3 : (∑ m ∈ ((M_top d).filter (fun m => Squarefree (d * m))).filter
            (fun m : ℕ => ∀ q ∈ m.primeFactors, P (j + 1) < (q : ℝ)), idealDiffWeight N Y (d * m)) =
        ∑ k ∈ Finset.Icc 1 K_max, ∑ m ∈ M_good j k d, idealDiffWeight N Y (d * m) := by
      set S_mg := ((M_top d).filter (fun m => Squarefree (d * m))).filter (fun m : ℕ => ∀ q ∈ m.primeFactors, P (j + 1) < (q : ℝ))
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 K_max) (g := fun m : ℕ => m.primeFactors.card)]
      · refine Finset.sum_congr rfl fun k _ => ?_
        congr 1; ext m; simp only [S_mg, M_good, M_top, Finset.mem_filter]; tauto
      · intro m hm
        have ⟨hm1', _⟩ := Finset.mem_filter.mp hm
        have ⟨hm_top, hsq_dm⟩ := Finset.mem_filter.mp hm1'
        have ⟨hm_sift, hV_lt⟩ := Finset.mem_filter.mp hm_top
        have ⟨hm1, hm_div, hm_rough⟩ := mem_harmanSiftSet_iff.mp hm_sift
        have hdB := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
        have hd_leB := (Finset.mem_filter.mp hdB).2.2
        have hdP := (Finset.mem_filter.mp (Finset.mem_filter.mp hdB).1).1
        have hd1 := (mem_primeProdSet_iff.mp hdP).1
        have hdmf_ge := (minFac_mem_of_mem_primeProdSet (by omega) hdP).2.2.1
        have hm_ne1 : m ≠ 1 := by
          intro h1; subst h1; rw [mul_one] at hV_lt
          have : B ≤ X_R ^ (1 - τ / 2) := Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith)
          linarith [Real.rpow_pos_of_pos hXpos (1 - τ / 2)]
        have hcard1 : 1 ≤ m.primeFactors.card :=
          Finset.card_pos.mpr ⟨m.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hm_ne1, Nat.minFac_dvd m, by omega⟩⟩
        have hcard_le : m.primeFactors.card ≤ K_max := by
          have hm_leX : m ≤ X := le_trans (Nat.le_mul_of_pos_left m hd1) (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd1).mp hm_div)
          have hz_pow : z₀ ^ m.primeFactors.card ≤ m := by
            calc z₀ ^ m.primeFactors.card = ∏ _q ∈ m.primeFactors, z₀ := (Finset.prod_const z₀).symm
              _ ≤ ∏ q ∈ m.primeFactors, q := Finset.prod_le_prod fun q hq => by
                  have hq_ge : d.minFac ≤ q := by by_contra hlt; push Not at hlt; exact hm_rough q (Nat.prime_of_mem_primeFactors hq) hlt (Nat.dvd_of_mem_primeFactors hq)
                  omega
              _ = m := Nat.prod_primeFactors_of_squarefree (hsq_dm.squarefree_of_dvd (dvd_mul_left m d))
          have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
          have hrpow : (N : ℝ) ^ (2 * α * (m.primeFactors.card : ℝ)) ≤ (N : ℝ) ^ (4 : ℝ) := by
            calc (N : ℝ) ^ (2 * α * (m.primeFactors.card : ℝ)) = ((N : ℝ) ^ (2 * α)) ^ m.primeFactors.card := by rw [Real.rpow_mul hNpos.le, Real.rpow_natCast]
              _ ≤ (z₀ : ℝ) ^ m.primeFactors.card := pow_le_pow_left₀ (by positivity) hG.hz₀_lo _
              _ ≤ (m : ℝ) := by exact_mod_cast hz_pow
              _ ≤ X_R := by dsimp only [X, X_R] at hm_leX ⊢; exact_mod_cast hm_leX
              _ ≤ (N : ℝ) ^ (4 : ℝ) := hG.hX_N4
          have hexp := (Real.rpow_le_rpow_left_iff (by exact_mod_cast (show 1 < N by omega) : (1 : ℝ) < (N : ℝ))).mp hrpow
          refine Nat.le_floor ?_; rw [le_div_iff₀ hα0]; linarith
        exact Finset.mem_Icc.mpr ⟨hcard1, hcard_le⟩
    linarith
  have hnsq_core_bd : |∑ d ∈ D_good_all, ∑ m ∈ M_nsq d, idealDiffWeight N Y (d * m)| ≤
      ((M_mult : ℝ) * (2 * (12 + idealMainTermConst Y * C_sq))) * (N : ℝ) ^ (2 - 2 * α) +
      ((M_mult : ℝ) * 150) * (N : ℝ) ^ (2 - (1 : ℝ) / 2) :=
    abs_sum_nonSquarefree_of_subset_primeProdSet hα0 hN16 hCsq_pos hSqB hG.hz₀_lo (by have := hG.hYz₀; omega) hG.hz₀m1_lo
      (fun d hd => hBAr_sub_X (Finset.mem_filter.mp (hDgood_sub hd)).1) (M := M_nsq) fun d hd m hm => by
        have ⟨hm_top, hnsq⟩ := Finset.mem_filter.mp hm
        have ⟨hm1, hm_div, hm_rough⟩ := mem_harmanSiftSet_iff.mp (Finset.mem_filter.mp hm_top).1
        have hdP := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hDgood_sub hd)).1).1).1
        have ⟨hd1, _, _, _, hd_pf⟩ := mem_primeProdSet_iff.mp hdP
        have hdmf_ge := (minFac_mem_of_mem_primeProdSet (by omega) hdP).2.2.1
        refine ⟨hm1, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd1).mp hm_div,
          (not_squarefree_iff_exists_sq_prime_gt (Nat.mul_pos hd1 hm1) hz2 fun q hq hqdm => ?_).mp hnsq⟩
        rcases hq.dvd_mul.mp hqdm with hqd | hqm
        · exact (hd_pf q (Nat.mem_primeFactors.mpr ⟨hq, hqd, by omega⟩)).1
        · by_contra hlt; push Not at hlt; exact hm_rough q hq (lt_of_lt_of_le hlt hdmf_ge) hqm
  set D_pair_m := (primeProdSet 2 z₀ (z_top - 1)).filter
    (fun s => ∃ j < J_A, P j < (s.minFac : ℝ) ∧ ((s / s.minFac : ℕ) : ℝ) ≤ P (j + 1))
  have hmcoll_bd : |∑ t ∈ Finset.range T, ∑ j ∈ Finset.range J_A,
      ∑ d ∈ D_good t j, ∑ m ∈ M_mcoll j d, idealDiffWeight N Y (d * m)| ≤
      (M_mult : ℝ) * ((2 * C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) *
        (C_P * (48 * (γ + 1 / (2 * α * Real.log (N : ℝ))))) + C_rem * (N : ℝ) ^ (2 - θ)) := by
    let M_mcoll_all : ℕ → Finset ℕ := fun d =>
      ((M_top d).filter (fun m => Squarefree (d * m))).filter
        (fun m : ℕ => ∃ j < J_A, P j < (d.minFac : ℝ) ∧ (d.minFac : ℝ) ≤ P (j + 1) ∧ ∃ q ∈ m.primeFactors, (q : ℝ) ≤ P (j + 1))
    have hcollapse : ∑ t ∈ Finset.range T, ∑ j ∈ Finset.range J_A, ∑ d ∈ D_good t j, ∑ m ∈ M_mcoll j d, idealDiffWeight N Y (d * m) =
        ∑ d ∈ D_good_all, ∑ m ∈ M_mcoll_all d, idealDiffWeight N Y (d * m) := by
      dsimp only [D_good_all]; rw [Finset.sum_biUnion hDgood_disj_t]
      refine Finset.sum_congr rfl fun t _ => by
        rw [Finset.sum_biUnion (hDgood_disj_j t)]
        refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun d hd => ?_
        congr 1; ext m; simp only [M_mcoll, M_mcoll_all, Finset.mem_filter, not_forall, not_lt]
        have hjJ := Finset.mem_range.mp hj; have ⟨hlo_d, hhi_d, _⟩ := (Finset.mem_filter.mp hd).2
        refine ⟨fun ⟨h1, q, hq, hqle⟩ => ⟨h1, j, hjJ, hlo_d, hhi_d, q, hq, hqle⟩, fun ⟨h1, j', _, hlo', hhi', q, hq, hqle⟩ => ?_⟩
        have hj_eq : j' = j := by
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
          · linarith [hP_mono (j' + 1) j (by omega)]
          · linarith [hP_mono (j + 1) j' (by omega)]
        subst hj_eq; exact ⟨h1, q, hq, hqle⟩
    rw [hcollapse]
    have hDpair_mb : ∀ s ∈ D_pair_m, 1 ≤ s ∧ (s : ℝ) ≤ (N : ℝ) ^ ((8 : ℝ) / 5) ∧ Squarefree s ∧ ∀ p ∈ s.primeFactors, z₀ ≤ p := by
      intro s hs; obtain ⟨hsP, j, hjJ, _, hhi_q⟩ := Finset.mem_filter.mp hs
      have ⟨hs1, _, hsq, _, hpf⟩ := mem_primeProdSet_iff.mp hsP
      have h1 : (s.minFac : ℝ) ≤ ((s / s.minFac : ℕ) : ℝ) := by
        have ⟨hp_pr, _, _, _⟩ := minFac_mem_of_mem_primeProdSet (by norm_num) hsP
        have hq1 : 1 ≤ s / s.minFac := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.minFac_dvd s)) hp_pr.pos
        have hq_ne1 : s / s.minFac ≠ 1 := fun h1 => by
          have heq := (Nat.mul_div_cancel' (Nat.minFac_dvd s)).symm; rw [h1, mul_one] at heq
          have hc := (mem_primeProdSet_iff.mp hsP).2.2.2.1; rw [heq, hp_pr.primeFactors, Finset.card_singleton] at hc; omega
        exact_mod_cast le_trans (Nat.minFac_le_of_dvd (Nat.minFac_prime hq_ne1).two_le
          (dvd_trans (Nat.minFac_dvd _) ⟨s.minFac, by rw [mul_comm]; exact (Nat.mul_div_cancel' (Nat.minFac_dvd s)).symm⟩)) (Nat.minFac_le hq1)
      have hP_le := le_trans (hP_mono (j + 1) J_A (by omega)) hPJA_le
      have hsq_le : (s : ℝ) ≤ (X_R ^ ((1 : ℝ) / 4 - τ / 4)) ^ (2 : ℕ) := by
        rw [show (s : ℝ) = (s.minFac : ℝ) * ((s / s.minFac : ℕ) : ℝ) by exact_mod_cast (Nat.mul_div_cancel' (Nat.minFac_dvd s)).symm, sq]
        exact mul_le_mul (le_trans h1 (le_trans hhi_q hP_le)) (le_trans hhi_q hP_le) (Nat.cast_nonneg _) (by positivity)
      have hpow2 : (X_R ^ ((1 : ℝ) / 4 - τ / 4)) ^ (2 : ℕ) ≤ X_R ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; exact Real.rpow_le_rpow_of_exponent_le hG.hX1 (by push_cast; linarith)
      exact ⟨hs1, le_trans hsq_le (le_trans hpow2 hG.hXhalf_N85), hsq, fun p hp => (hpf p hp).1⟩
    have hmb := abs_sum_collision_pairs_le_multi_brun hCstrip_pos hα0 hN16 hG.hz₀_lo hG.hYz₀ hst
      (D_outer := D_good_all) (D_pair := D_pair_m) (M_coll := M_mcoll_all)
      (fun d hd => hBAr_sub_X (Finset.mem_filter.mp (hDgood_sub hd)).1) hDpair_mb fun d hd m hm => by
        have ⟨hm_1, hj_ex⟩ := Finset.mem_filter.mp hm
        have ⟨hm_top, hsq_dm⟩ := Finset.mem_filter.mp hm_1
        obtain ⟨j, hjJ, hlo_p, hhi_p, q, hq_m, hq_le⟩ := hj_ex
        have ⟨hm1, hm_div, hm_rough⟩ := mem_harmanSiftSet_iff.mp (Finset.mem_filter.mp hm_top).1
        have hdP := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hDgood_sub hd)).1).1).1
        have ⟨hd1, _, _, _, hd_pf⟩ := mem_primeProdSet_iff.mp hdP
        have ⟨hp_pr, _, hp_z0, hp_hi⟩ := minFac_mem_of_mem_primeProdSet (by omega) hdP
        set p := d.minFac; have hq_pr := Nat.prime_of_mem_primeFactors hq_m; have hq_dvd_m := Nat.dvd_of_mem_primeFactors hq_m
        have hp_le_q : p ≤ q := by by_contra hlt; push Not at hlt; exact hm_rough q hq_pr hlt hq_dvd_m
        have hp_ne_q : p ≠ q := fun he => hp_pr.not_isUnit (hsq_dm p (by subst he; exact Nat.mul_dvd_mul (Nat.minFac_dvd d) hq_dvd_m))
        have hq_ztop : q ≤ z_top - 1 := by
          exact_mod_cast le_trans hq_le (le_trans (hP_mono (j + 1) J_A (by omega))
            (le_trans hPJA_le (le_trans (Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith)) hG.hztop_ge_half)))
        set s := p * q
        have hs_pf : s.primeFactors = {p, q} := by
          rw [Nat.primeFactors_mul hp_pr.ne_zero hq_pr.ne_zero, hp_pr.primeFactors, hq_pr.primeFactors]; ext x; simp
        have hs_P2 : s ∈ primeProdSet 2 z₀ (z_top - 1) := mem_primeProdSet_iff.mpr
          ⟨Nat.mul_pos hp_pr.pos hq_pr.pos, by rw [sq]; exact Nat.mul_le_mul hp_hi hq_ztop,
           (Nat.squarefree_mul ((Nat.coprime_primes hp_pr hq_pr).mpr hp_ne_q)).mpr ⟨hp_pr.squarefree, hq_pr.squarefree⟩,
           by rw [hs_pf, Finset.card_pair hp_ne_q], fun r' hr' => by
             rw [hs_pf, Finset.mem_insert, Finset.mem_singleton] at hr'
             rcases hr' with rfl | rfl; exact ⟨hp_z0, hp_hi⟩; exact ⟨le_trans hp_z0 hp_le_q, hq_ztop⟩⟩
        have hs_mf : s.minFac = p ∧ s / s.minFac = q := by
          have h := minFac_mul_prime_of_lt hq_pr.one_le hq_pr.ne_one hp_pr (by rw [hq_pr.minFac_eq]; exact lt_of_le_of_ne hp_le_q hp_ne_q)
          rwa [mul_comm] at h
        have hs_dvd : s ∣ d * m := Nat.mul_dvd_mul (Nat.minFac_dvd d) hq_dvd_m
        set m' := (d * m) / s; have heq : d * m = s * m' := (Nat.mul_div_cancel' hs_dvd).symm
        have hdm_le : d * m ≤ X := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd1).mp hm_div
        refine ⟨s, Finset.mem_filter.mpr ⟨hs_P2, j, hjJ, by rw [hs_mf.1]; exact hlo_p, by rw [hs_mf.2]; exact hq_le⟩, m',
          mem_harmanSiftSet_iff.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hd1 hm1) hs_dvd) (Nat.mul_pos hp_pr.pos hq_pr.pos),
            (Nat.le_div_iff_mul_le (Nat.mul_pos hp_pr.pos hq_pr.pos)).mpr (by rw [mul_comm, ← heq]; exact hdm_le), fun r' hr' hr'_lt hr'_dvd => ?_⟩, heq⟩
        have hr'_dm : r' ∣ d * m := by rw [heq]; exact dvd_trans hr'_dvd (dvd_mul_left m' s)
        rcases hr'.dvd_mul.mp hr'_dm with h1 | h2
        · exact not_lt.mpr (hd_pf r' (Nat.mem_primeFactors.mpr ⟨hr', h1, by omega⟩)).1 hr'_lt
        · exact hm_rough r' hr' (lt_of_lt_of_le hr'_lt hp_z0) h2
    have hW_pair := sum_buchstabW6_grid_pair_le hα0 (by linarith) hγ0 (by omega) hz2 hG.hz₀_lo hG.hz₀_e hG.hztop_N4
      hP_mono hP_lo hP_step (Dset := D_pair_m) (fun s hs => Finset.mem_filter.mp hs)
    exact le_trans hmb (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hW_pair (show 0 ≤ (2 * C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) by positivity)) le_rfl) (Nat.cast_nonneg _))
  have hdec_bd : |∑ t ∈ Finset.range T, ∑ j ∈ Finset.range J_A, ∑ k ∈ Finset.Icc 1 K_max,
      ∑ d ∈ D_good t j, ∑ m ∈ M_good j k d, idealDiffWeight N Y (d * m)| ≤
      (ε / 4) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) +
      ((J_A : ℝ) * (K_max : ℝ)) * ((M_mult : ℝ) * (2 * (12 + idealMainTermConst Y * C_sq))) * (N : ℝ) ^ (2 - 2 * α) +
      ((J_A : ℝ) * (K_max : ℝ)) * ((M_mult : ℝ) * 150) * (N : ℝ) ^ (2 - (1 : ℝ) / 2) := by
    let U_of : ℕ → ℕ := fun j => ⌊P (j + 1)⌋₊ + 1
    let S_prev_of : ℕ → ℕ → Finset ℕ := fun t j =>
      (primeProdSet (r - 1) (U_of j) (z_top - 1)).filter
        (fun u : ℕ => (u : ℝ) < X_R ^ ((1 : ℝ) / 3 - τ) ∧ 2 * (A * (2 : ℝ) ^ t) / P (j + 1) < (u : ℝ) ∧ (u : ℝ) ≤ (A * (2 : ℝ) ^ t) / P j)
    let dyadTerm : ℕ → ℕ → ℕ → ℝ := fun t j k =>
      ∑ m ∈ primeProdSet k (U_of j) X,
        ∑ d ∈ (harmanSiftSet (X / m) (zStar (A * (2 : ℝ) ^ t))).filter
            (fun d : ℕ => A * (2 : ℝ) ^ t < (d : ℝ) ∧ (d : ℝ) ≤ 2 * (A * (2 : ℝ) ^ t)),
          idealDiffWeight N Y (m * d) * (if ∃ u ∈ S_prev_of t j, ∃ p : ℕ, p.Prime ∧ d = u * p then (1 : ℝ) else 0)
    let lowTerm : ℕ → ℕ → ℕ → ℝ := fun t j k =>
      ∑ d ∈ D_good t j, ∑ m ∈ (primeProdSet k (U_of j) X).filter (fun m => d * m ≤ X ∧ ¬ V_lo < ((d * m : ℕ) : ℝ)), idealDiffWeight N Y (d * m)
    let nsqTerm : ℕ → ℕ → ℕ → ℝ := fun t j k =>
      ∑ d ∈ D_good t j, ∑ m ∈ (primeProdSet k (U_of j) X).filter
          (fun m => d * m ≤ X ∧ V_lo < ((d * m : ℕ) : ℝ) ∧ ¬ Squarefree (d * m)), idealDiffWeight N Y (d * m)
    have hrewrite : ∑ t ∈ Finset.range T, ∑ j ∈ Finset.range J_A, ∑ k ∈ Finset.Icc 1 K_max,
          ∑ d ∈ D_good t j, ∑ m ∈ M_good j k d, idealDiffWeight N Y (d * m) =
        (∑ t ∈ Finset.range T, ∑ j ∈ Finset.range J_A, ∑ k ∈ Finset.Icc 1 K_max, dyadTerm t j k) -
        (∑ j ∈ Finset.range J_A, ∑ k ∈ Finset.Icc 1 K_max, ∑ t ∈ Finset.range T, lowTerm t j k) -
        (∑ j ∈ Finset.range J_A, ∑ k ∈ Finset.Icc 1 K_max, ∑ t ∈ Finset.range T, nsqTerm t j k) := by
      have hper : ∀ t ∈ Finset.range T, ∀ j ∈ Finset.range J_A, ∀ k ∈ Finset.Icc 1 K_max,
          ∑ d ∈ D_good t j, ∑ m ∈ M_good j k d, idealDiffWeight N Y (d * m) = dyadTerm t j k - lowTerm t j k - nsqTerm t j k := by
        intro t ht j hj k hk
        have ⟨hlo, hhi⟩ := hT_slices t (Finset.mem_range.mp ht); have hjJ := Finset.mem_range.mp hj
        exact bandA_ge_two_slice_eq hr (Finset.mem_Icc.mp hk).1 hα0 hτ0 hτ_60 hG hlo hhi
          (by rw [← hP0_eq]; exact hP_mono 0 j (Nat.zero_le j)) (hP_lt j hjJ) (le_trans (hP_mono (j + 1) J_A (by omega)) hPJA_le)
      have h1 : ∑ t ∈ Finset.range T, ∑ j ∈ Finset.range J_A, ∑ k ∈ Finset.Icc 1 K_max,
            ∑ d ∈ D_good t j, ∑ m ∈ M_good j k d, idealDiffWeight N Y (d * m) =
          (∑ t ∈ Finset.range T, ∑ j ∈ Finset.range J_A, ∑ k ∈ Finset.Icc 1 K_max, dyadTerm t j k) -
          (∑ t ∈ Finset.range T, ∑ j ∈ Finset.range J_A, ∑ k ∈ Finset.Icc 1 K_max, lowTerm t j k) -
          (∑ t ∈ Finset.range T, ∑ j ∈ Finset.range J_A, ∑ k ∈ Finset.Icc 1 K_max, nsqTerm t j k) := by
        simp_rw [Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => hper t ht j hj k hk,
          Finset.sum_sub_distrib]
      rw [h1]
      have hsw : ∀ f : ℕ → ℕ → ℕ → ℝ, ∑ t ∈ Finset.range T, ∑ j ∈ Finset.range J_A, ∑ k ∈ Finset.Icc 1 K_max, f t j k =
          ∑ j ∈ Finset.range J_A, ∑ k ∈ Finset.Icc 1 K_max, ∑ t ∈ Finset.range T, f t j k := fun f => by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hsw lowTerm, hsw nsqTerm]
    have hdy_sum_bd : |∑ t ∈ Finset.range T, ∑ j ∈ Finset.range J_A, ∑ k ∈ Finset.Icc 1 K_max, dyadTerm t j k| ≤
        (ε / 6) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
      have hper_tjk : ∀ t ∈ Finset.range T, ∀ j ∈ Finset.range J_A, ∀ k ∈ Finset.Icc 1 K_max,
          |dyadTerm t j k| ≤
          C_Y_max * (1 / (Y : ℝ)) * C_A0 * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) +
          C_N_max * (C_A0 + 1) * ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 3) := by
        intro t ht j hj k hk; set D := A * (2 : ℝ) ^ t
        have ⟨hD_lo, h2D_hi⟩ := hT_slices t (Finset.mem_range.mp ht); have hD_hi : D ≤ B := by linarith [show 0 < D by positivity]
        have hjJ := Finset.mem_range.mp hj
        have hU_ge : X_R ^ (2 * τ) ≤ (U_of j : ℝ) := by
          have h1 : X_R ^ (2 * τ) ≤ P (j + 1) := by
            rw [hP_succ j]; exact Real.rpow_le_rpow_of_exponent_le hG.hX1 (by push_cast; linarith [show 0 ≤ ((j : ℝ) + 1) * δ by positivity])
          have h2 : P (j + 1) < (U_of j : ℝ) := by dsimp only [U_of]; push_cast; exact Nat.lt_floor_add_one _
          linarith
        have hU_hi_1 : k = 1 → (U_of j : ℝ) ≤ V_lo / (2 * D) ∧ X_R / D ≤ (X : ℝ) := fun _ => by
          refine ⟨?_, div_le_self hXpos.le (le_trans hA1 hD_lo)⟩
          rw [le_div_iff₀ (show 0 < 2 * D by positivity)]
          have hU_le2 : (U_of j : ℝ) ≤ 2 * X_R ^ ((1 : ℝ) / 4 - τ / 4) := by
            have hfl : (⌊P (j + 1)⌋₊ : ℝ) ≤ P (j + 1) := Nat.floor_le (by
              have : 0 < (N : ℝ) ^ (2 * α) := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) (2 * α)
              linarith [hP_lo 0 hJA1, hP_mono 0 (j + 1) (Nat.zero_le _)])
            have hle_j := le_trans (hP_mono (j + 1) J_A (by omega)) hPJA_le
            have hge1 : 1 ≤ X_R ^ ((1 : ℝ) / 4 - τ / 4) := Real.one_le_rpow hG.hX1 (by linarith)
            dsimp only [U_of]; push_cast; linarith
          have hprod : X_R ^ ((1 : ℝ) / 4 - τ / 4) * X_R ^ ((1 : ℝ) / 2 - τ) ≤ X_R ^ (1 - τ / 2) := by
            rw [← Real.rpow_add hXpos]; exact Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith)
          calc (U_of j : ℝ) * (2 * D) ≤ (2 * X_R ^ ((1 : ℝ) / 4 - τ / 4)) * X_R ^ ((1 : ℝ) / 2 - τ) := mul_le_mul hU_le2 h2D_hi (by positivity) (by positivity)
            _ ≤ 2 * X_R ^ (1 - τ / 2) := by linarith
            _ ≤ V_lo := by linarith [Real.rpow_pos_of_pos hXpos (1 - τ / 2)]
        have hS_spec : ∀ u ∈ S_prev_of t j, 1 ≤ u ∧ (u : ℝ) ≤ D / D ^ (2 * τ) ∧
            (∀ q : ℕ, q.Prime → q < zStar D → ¬ q ∣ u) ∧ (∀ q : ℕ, q.Prime → q ∣ u → 2 * D / (u : ℝ) < (q : ℝ)) := by
          intro u hu; have ⟨huP, _, hu_lo, hu_hi⟩ := Finset.mem_filter.mp hu
          have ⟨hu1, _, _, _, hu_pf⟩ := mem_primeProdSet_iff.mp huP
          have hD1 : 1 ≤ D := le_trans hA1 hD_lo
          have hD2τ_le : D ^ (2 * τ) ≤ P j := by
            have h1 : D ^ (2 * τ) ≤ (X_R ^ ((1 : ℝ) / 2)) ^ (2 * τ) :=
              Real.rpow_le_rpow (by positivity) (le_trans hD_hi (Real.rpow_le_rpow_of_exponent_le hG.hX1 (by linarith))) (by positivity)
            rw [← Real.rpow_mul hXpos.le, show ((1 : ℝ) / 2) * (2 * τ) = τ by ring] at h1
            exact le_trans h1 (le_trans (Real.rpow_le_rpow_of_exponent_le hG.hX1 (show τ ≤ α - δ by linarith))
              (le_trans (by rw [hP0_eq]; exact hG.hz₀_sub_rpow) (hP_mono 0 j (Nat.zero_le j))))
          have hzStar_lt := hG.hzStar_lt hD1 (le_trans hD_hi hBX)
          have hzU := hz₀_le_U j
          refine ⟨hu1, le_trans hu_hi (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by linarith) _) hD2τ_le),
            fun q hq hq_lt hqu => by
              have hq1 := (hu_pf q (Nat.mem_primeFactors.mpr ⟨hq, hqu, by omega⟩)).1
              dsimp only [U_of] at hq1; dsimp only [z₀, X_R] at hzU hzStar_lt ⊢; omega,
            fun q hq hqu => ?_⟩
          have hqU : U_of j ≤ q := (hu_pf q (Nat.mem_primeFactors.mpr ⟨hq, hqu, by omega⟩)).1
          have hfl : P (j + 1) < (U_of j : ℝ) := by dsimp only [U_of]; push_cast; exact Nat.lt_floor_add_one _
          have hP_lt_q : P (j + 1) < (q : ℝ) := lt_of_lt_of_le hfl (by exact_mod_cast hqU)
          have hP1_pos : 0 < P (j + 1) := lt_trans (lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _) (hP_lo j hjJ)) (hP_lt j hjJ)
          have h2Du : 2 * D / (u : ℝ) < P (j + 1) := by rw [div_lt_iff₀ (by exact_mod_cast hu1)]; linarith [(div_lt_iff₀ hP1_pos).mp hu_lo]
          exact lt_trans h2Du hP_lt_q
        have hdy := hDyad_N k hk N hN_dy hD_lo hD_hi hU_ge le_rfl hU_hi_1 (S_prev_of t j) hS_spec
        have hS_sub : S_prev_of t j ⊆ primeProdSet (r - 1) z₀ (z_top - 1) := fun u hu => by
          have ⟨hu1, hule, husq, hucard, hupf⟩ := mem_primeProdSet_iff.mp (Finset.mem_filter.mp hu).1
          exact mem_primeProdSet_iff.mpr ⟨hu1, hule, husq, hucard, fun q hq => ⟨le_trans (hz₀_le_U j) (hupf q hq).1, (hupf q hq).2⟩⟩
        set S_A0 : ℝ := ∑ α₀ ∈ (fundDomainFinset (D / D ^ (2 * τ))).filter (fun α₀ => α₀.norm.natAbs ∈ S_prev_of t j), (1 : ℝ) / (α₀.norm.natAbs : ℝ)
        have hSA0_le : S_A0 ≤ C_A0 := le_trans (S_A0_le_three_pow_mul_buchstabW6 hS_sub)
          (mul_le_mul_of_nonneg_left (sum_buchstabW6_primeProdSet_le hα0 (by linarith) (by omega) hz2 hG.hz₀_lo hG.hz₀_e hG.hztop_N4) (by positivity))
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSA0_le (show 0 ≤ C_Y_max * (1 / (Y : ℝ)) by positivity))
          (show 0 ≤ (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 by positivity)
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show S_A0 + 1 ≤ C_A0 + 1 by linarith) hCN_pos.le)
          (show 0 ≤ (N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 3 by positivity)
        exact le_trans hdy (add_le_add h1 h2)
      have hsum_all : |∑ t ∈ Finset.range T, ∑ j ∈ Finset.range J_A, ∑ k ∈ Finset.Icc 1 K_max, dyadTerm t j k| ≤
          (T : ℝ) * (J_A : ℝ) * (K_max : ℝ) *
            (C_Y_max * (1 / (Y : ℝ)) * C_A0 * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) +
              C_N_max * (C_A0 + 1) * ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 3)) := by
        calc |∑ t ∈ Finset.range T, ∑ j ∈ Finset.range J_A, ∑ k ∈ Finset.Icc 1 K_max, dyadTerm t j k|
            ≤ ∑ t ∈ Finset.range T, ∑ j ∈ Finset.range J_A, ∑ k ∈ Finset.Icc 1 K_max, |dyadTerm t j k| :=
              le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ => le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _))
          _ ≤ ∑ _t ∈ Finset.range T, ∑ _j ∈ Finset.range J_A, ∑ _k ∈ Finset.Icc 1 K_max,
                (C_Y_max * (1 / (Y : ℝ)) * C_A0 * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) +
                  C_N_max * (C_A0 + 1) * ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 3)) :=
              Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => hper_tjk t ht j hj k hk
          _ = _ := by simp only [Finset.sum_const, Finset.card_range, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
      have hT_mul : (T : ℝ) * (J_A : ℝ) * (K_max : ℝ) *
            (C_Y_max * (1 / (Y : ℝ)) * C_A0 * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) +
              C_N_max * (C_A0 + 1) * ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 3)) ≤
          (C_Y_tot / (Y : ℝ)) * (((N : ℝ) ^ 2) / Real.log (N : ℝ)) +
          C_cn_tot * ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 2) := by
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT_le_L hJA_pos.le) (Nat.cast_nonneg K_max))
          (show 0 ≤ C_Y_max * (1 / (Y : ℝ)) * C_A0 * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) +
            C_N_max * (C_A0 + 1) * ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 3) by positivity)
        have heq : 8 * Real.log (N : ℝ) * (J_A : ℝ) * (K_max : ℝ) *
              (C_Y_max * (1 / (Y : ℝ)) * C_A0 * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) +
                C_N_max * (C_A0 + 1) * ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 3)) =
            (C_Y_tot / (Y : ℝ)) * (((N : ℝ) ^ 2) / Real.log (N : ℝ)) +
            C_cn_tot * ((N : ℝ) ^ 2 * (Real.log (Real.log (N : ℝ)) + 1) ^ 2 / (Real.log (N : ℝ)) ^ 2) := by
          dsimp only [C_Y_tot, C_cn_tot]; field_simp [hL_pos.ne']
        linarith
      have hY_coeff : C_Y_tot / (Y : ℝ) ≤ ε / 12 := by
        have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
        have h1 : C_Y_tot / (ε / 12) ≤ (Y : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hY_ge))
        rw [div_le_iff₀ hYpos]; have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ ε / 12 by positivity)
        rwa [mul_div_cancel₀ _ (by positivity)] at hm
      have hp1 : (C_Y_tot / (Y : ℝ)) * (((N : ℝ) ^ 2) / Real.log (N : ℝ)) ≤ (ε / 12) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
        rw [show (ε / 12) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) = (ε / 12) * (((N : ℝ) ^ 2) / Real.log (N : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_right hY_coeff (by positivity)
      have hp2 := hNcn N (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN_L))
      linarith [show ε / 12 * (N : ℝ) ^ 2 / Real.log (N : ℝ) + ε / 12 * (N : ℝ) ^ 2 / Real.log (N : ℝ) = ε / 6 * (N : ℝ) ^ 2 / Real.log (N : ℝ) by ring]
    have hdisj_t_j : ∀ j < J_A, Set.PairwiseDisjoint (↑(Finset.range T) : Set ℕ) (fun t => D_good t j) := by
      intro j hj t₁ ht₁ t₂ ht₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro d h1 h2
      exact Finset.disjoint_left.mp (hDgood_disj_t ht₁ ht₂ hne)
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, h1⟩) (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, h2⟩)
    have hlow_sum_bd : |∑ j ∈ Finset.range J_A, ∑ k ∈ Finset.Icc 1 K_max, ∑ t ∈ Finset.range T, lowTerm t j k| ≤
        (ε / 12) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
      have hper_jk : ∀ j ∈ Finset.range J_A, ∀ k ∈ Finset.Icc 1 K_max,
          |∑ t ∈ Finset.range T, lowTerm t j k| ≤
          ((M_mult : ℝ) * (4 + idealMainTermConst Y * (gamma0 + C_web))) * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ ((8 : ℝ) / 3)) := by
        intro j hj k _; dsimp only [lowTerm]; rw [← Finset.sum_biUnion (hdisj_t_j j (Finset.mem_range.mp hj))]
        exact abs_sum_lowSlice_of_subset_primeProdSet hα0 hN16 hCweb_pos hWeb hG.hz₀_lo
          (fun d hd => by obtain ⟨t, _, hdt⟩ := Finset.mem_biUnion.mp hd; exact hBAr_sub_X (Finset.mem_filter.mp (Finset.mem_filter.mp hdt).1).1)
          (fun d _ m hm => ⟨(mem_primeProdSet_iff.mp (Finset.mem_filter.mp hm).1).1, not_lt.mp (Finset.mem_filter.mp hm).2.2⟩)
      have h1 : |∑ j ∈ Finset.range J_A, ∑ k ∈ Finset.Icc 1 K_max, ∑ t ∈ Finset.range T, lowTerm t j k| ≤
          C_low * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ ((8 : ℝ) / 3)) := by
        calc |∑ j ∈ Finset.range J_A, ∑ k ∈ Finset.Icc 1 K_max, ∑ t ∈ Finset.range T, lowTerm t j k|
            ≤ ∑ j ∈ Finset.range J_A, ∑ k ∈ Finset.Icc 1 K_max, |∑ t ∈ Finset.range T, lowTerm t j k| :=
              le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ _j ∈ Finset.range J_A, ∑ _k ∈ Finset.Icc 1 K_max,
                ((M_mult : ℝ) * (4 + idealMainTermConst Y * (gamma0 + C_web))) * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ ((8 : ℝ) / 3)) :=
              Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => hper_jk j hj k hk
          _ = C_low * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ ((8 : ℝ) / 3)) := by
              simp only [Finset.sum_const, Finset.card_range, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; dsimp only [C_low]; ring
      exact le_trans h1 (hNlow N (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN_R))))
    have hnsq_sum_bd : |∑ j ∈ Finset.range J_A, ∑ k ∈ Finset.Icc 1 K_max, ∑ t ∈ Finset.range T, nsqTerm t j k| ≤
        ((J_A : ℝ) * (K_max : ℝ)) * ((M_mult : ℝ) * (2 * (12 + idealMainTermConst Y * C_sq))) * (N : ℝ) ^ (2 - 2 * α) +
        ((J_A : ℝ) * (K_max : ℝ)) * ((M_mult : ℝ) * 150) * (N : ℝ) ^ (2 - (1 : ℝ) / 2) := by
      have hper_jk : ∀ j ∈ Finset.range J_A, ∀ k ∈ Finset.Icc 1 K_max,
          |∑ t ∈ Finset.range T, nsqTerm t j k| ≤
          ((M_mult : ℝ) * (2 * (12 + idealMainTermConst Y * C_sq))) * (N : ℝ) ^ (2 - 2 * α) + ((M_mult : ℝ) * 150) * (N : ℝ) ^ (2 - (1 : ℝ) / 2) := by
        intro j hj k _; dsimp only [nsqTerm]; rw [← Finset.sum_biUnion (hdisj_t_j j (Finset.mem_range.mp hj))]
        have hsubX : (Finset.range T).biUnion (fun t => D_good t j) ⊆ primeProdSet r z₀ X := fun d hd => by
          obtain ⟨t, _, hdt⟩ := Finset.mem_biUnion.mp hd; exact hBAr_sub_X (Finset.mem_filter.mp (Finset.mem_filter.mp hdt).1).1
        exact abs_sum_nonSquarefree_of_subset_primeProdSet hα0 hN16 hCsq_pos hSqB hG.hz₀_lo (by have := hG.hYz₀; omega) hG.hz₀m1_lo hsubX fun d hd m hm => by
          have ⟨hmM, hdm_le, _, hnsq⟩ := Finset.mem_filter.mp hm
          have ⟨hm1, _, _, _, hm_pf⟩ := mem_primeProdSet_iff.mp hmM; have ⟨hd1, _, _, _, hd_pf⟩ := mem_primeProdSet_iff.mp (hsubX hd)
          refine ⟨hm1, hdm_le, (not_squarefree_iff_exists_sq_prime_gt (Nat.mul_pos hd1 hm1) hz2 fun q hq hqdm => ?_).mp hnsq⟩
          rcases hq.dvd_mul.mp hqdm with hqd | hqm
          · exact (hd_pf q (Nat.mem_primeFactors.mpr ⟨hq, hqd, by omega⟩)).1
          · exact le_trans (hz₀_le_U j) (hm_pf q (Nat.mem_primeFactors.mpr ⟨hq, hqm, by omega⟩)).1
      calc |∑ j ∈ Finset.range J_A, ∑ k ∈ Finset.Icc 1 K_max, ∑ t ∈ Finset.range T, nsqTerm t j k|
          ≤ ∑ j ∈ Finset.range J_A, ∑ k ∈ Finset.Icc 1 K_max, |∑ t ∈ Finset.range T, nsqTerm t j k| :=
            le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _j ∈ Finset.range J_A, ∑ _k ∈ Finset.Icc 1 K_max,
              (((M_mult : ℝ) * (2 * (12 + idealMainTermConst Y * C_sq))) * (N : ℝ) ^ (2 - 2 * α) + ((M_mult : ℝ) * 150) * (N : ℝ) ^ (2 - (1 : ℝ) / 2)) :=
            Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => hper_jk j hj k hk
        _ = _ := by simp only [Finset.sum_const, Finset.card_range, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
    rw [hrewrite]
    have ht1 := abs_sub
      ((∑ t ∈ Finset.range T, ∑ j ∈ Finset.range J_A, ∑ k ∈ Finset.Icc 1 K_max, dyadTerm t j k) -
       (∑ j ∈ Finset.range J_A, ∑ k ∈ Finset.Icc 1 K_max, ∑ t ∈ Finset.range T, lowTerm t j k))
      (∑ j ∈ Finset.range J_A, ∑ k ∈ Finset.Icc 1 K_max, ∑ t ∈ Finset.range T, nsqTerm t j k)
    have ht2 := abs_sub
      (∑ t ∈ Finset.range T, ∑ j ∈ Finset.range J_A, ∑ k ∈ Finset.Icc 1 K_max, dyadTerm t j k)
      (∑ j ∈ Finset.range J_A, ∑ k ∈ Finset.Icc 1 K_max, ∑ t ∈ Finset.range T, lowTerm t j k)
    linarith [show ε / 6 * (N : ℝ) ^ 2 / Real.log (N : ℝ) + ε / 12 * (N : ℝ) ^ 2 / Real.log (N : ℝ) = ε / 4 * (N : ℝ) ^ 2 / Real.log (N : ℝ) by ring]
  have hfull_eq : ∑ d ∈ BAr, harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac =
      (∑ d ∈ D_edge, harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac) +
      (∑ d ∈ D_bad_core, harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac) +
      (∑ d ∈ D_good_all, ∑ m ∈ M_nsq d, idealDiffWeight N Y (d * m)) +
      (∑ t ∈ Finset.range T, ∑ j ∈ Finset.range J_A, ∑ d ∈ D_good t j, ∑ m ∈ M_mcoll j d, idealDiffWeight N Y (d * m)) +
      (∑ t ∈ Finset.range T, ∑ j ∈ Finset.range J_A, ∑ k ∈ Finset.Icc 1 K_max,
        ∑ d ∈ D_good t j, ∑ m ∈ M_good j k d, idealDiffWeight N Y (d * m)) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not BAr (fun d : ℕ => A < (d : ℝ) ∧ (d : ℝ) ≤ A * (2 : ℝ) ^ T)
      (fun d => harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac)).symm
    have h2 : ∑ d ∈ D_core, harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac =
        (∑ d ∈ D_good_all, harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac) +
        (∑ d ∈ D_bad_core, harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac) := by
      have hf : D_core.filter (fun d => d ∈ D_good_all) = D_good_all := by
        ext d; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hDgood_sub h, h⟩⟩
      have hsp := (Finset.sum_filter_add_sum_filter_not D_core (fun d => d ∈ D_good_all)
        (fun d => harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac)).symm
      rwa [hf] at hsp
    have h3 : ∑ d ∈ D_good_all, harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac =
        (∑ d ∈ D_good_all, ∑ m ∈ M_nsq d, idealDiffWeight N Y (d * m)) +
        (∑ t ∈ Finset.range T, ∑ j ∈ Finset.range J_A, ∑ d ∈ D_good t j, ∑ m ∈ M_mcoll j d, idealDiffWeight N Y (d * m)) +
        (∑ t ∈ Finset.range T, ∑ j ∈ Finset.range J_A, ∑ k ∈ Finset.Icc 1 K_max,
          ∑ d ∈ D_good t j, ∑ m ∈ M_good j k d, idealDiffWeight N Y (d * m)) := by
      conv_lhs => dsimp only [D_good_all]
      rw [Finset.sum_biUnion hDgood_disj_t]
      have hper : ∀ t ∈ Finset.range T,
          ∑ d ∈ (Finset.range J_A).biUnion (D_good t), harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac =
          (∑ j ∈ Finset.range J_A, ∑ d ∈ D_good t j, ∑ m ∈ M_nsq d, idealDiffWeight N Y (d * m)) +
          (∑ j ∈ Finset.range J_A, ∑ d ∈ D_good t j, ∑ m ∈ M_mcoll j d, idealDiffWeight N Y (d * m)) +
          (∑ j ∈ Finset.range J_A, ∑ k ∈ Finset.Icc 1 K_max, ∑ d ∈ D_good t j, ∑ m ∈ M_good j k d, idealDiffWeight N Y (d * m)) := by
        intro t ht; rw [Finset.sum_biUnion (hDgood_disj_j t)]
        have hper_j : ∀ j ∈ Finset.range J_A, ∑ d ∈ D_good t j, harmanSiftSumTop X V_lo (idealDiffWeight N Y) d d.minFac =
            (∑ d ∈ D_good t j, ∑ m ∈ M_nsq d, idealDiffWeight N Y (d * m)) +
            (∑ d ∈ D_good t j, ∑ m ∈ M_mcoll j d, idealDiffWeight N Y (d * m)) +
            (∑ k ∈ Finset.Icc 1 K_max, ∑ d ∈ D_good t j, ∑ m ∈ M_good j k d, idealDiffWeight N Y (d * m)) := by
          intro j hj
          rw [Finset.sum_congr rfl (fun d hd => hsplit_good_d t (Finset.mem_range.mp ht) j (Finset.mem_range.mp hj) d hd),
            Finset.sum_add_distrib, Finset.sum_add_distrib]; congr 1; rw [Finset.sum_comm]
        rw [Finset.sum_congr rfl hper_j, Finset.sum_add_distrib, Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl hper, Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 2; dsimp only [D_good_all]; rw [Finset.sum_biUnion hDgood_disj_t]
      exact Finset.sum_congr rfl fun t _ => (Finset.sum_biUnion (hDgood_disj_j t)).symm
    dsimp only [D_core, D_edge] at h2 ⊢; linarith
  have hδ_u : C_ucoll * δ ≤ ε / 12 := by
    have h1 : δ ≤ (ε / 12) / C_ucoll := le_trans (min_le_right _ _) (min_le_left _ _)
    have hm := mul_le_mul_of_nonneg_left h1 hCu_pos.le
    rwa [mul_div_cancel₀ _ hCu_pos.ne'] at hm
  have hδ_m : C_mcoll * δ ≤ ε / 12 := by
    have h1 : δ ≤ (ε / 12) / C_mcoll := le_trans (min_le_right _ _) (min_le_right _ _)
    have hm := mul_le_mul_of_nonneg_left h1 hCm_pos.le
    rwa [mul_div_cancel₀ _ hCm_pos.ne'] at hm
  have hN_log2 := hNlog2 N (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN_R))
  have hN_rem := hNrem N (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN_R))
  have hN_nsq1 := hNnsq1 N (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN_R)))
  have hN_nsq2 := hNnsq2 N (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN_R)))
  have hmb_comb : (2 * C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) *
        ((∑ d ∈ D_edge, buchstabW6 d) + (∑ d ∈ D_bad_core, buchstabW6 d)) +
      (M_mult : ℝ) * ((2 * C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) *
        (C_P * (48 * (γ + 1 / (2 * α * Real.log (N : ℝ)))))) ≤
      (C_ucoll * δ + C_mcoll * δ) * (((N : ℝ) ^ 2) / Real.log (N : ℝ)) +
      (C_edge + C_cut + C_u_sub + C_m_sub) * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ (2 : ℝ)) := by
    have hsumW : (∑ d ∈ D_edge, buchstabW6 d) + (∑ d ∈ D_bad_core, buchstabW6 d) ≤
        2 * (C_W * (24 * (Real.log 2 + 1) / (α * Real.log (N : ℝ)))) +
        2 * (J_A : ℝ) * (C_W * (24 * (Real.log 2 + 1) / (α * Real.log (N : ℝ)))) +
        C_W * (C_P * (48 * (γ + 1 / (2 * α * Real.log (N : ℝ))))) := by linarith
    have hm1 := mul_le_mul_of_nonneg_left hsumW (show 0 ≤ (2 * C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) by positivity)
    have hrew : (2 * C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) *
          (2 * (C_W * (24 * (Real.log 2 + 1) / (α * Real.log (N : ℝ)))) +
           2 * (J_A : ℝ) * (C_W * (24 * (Real.log 2 + 1) / (α * Real.log (N : ℝ)))) +
           C_W * (C_P * (48 * (γ + 1 / (2 * α * Real.log (N : ℝ)))))) +
        (M_mult : ℝ) * ((2 * C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) *
          (C_P * (48 * (γ + 1 / (2 * α * Real.log (N : ℝ)))))) =
        (C_ucoll * δ + C_mcoll * δ) * (((N : ℝ) ^ 2) / Real.log (N : ℝ)) +
        (C_edge + C_cut + C_u_sub + C_m_sub) * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ (2 : ℝ)) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      dsimp only [C_ucoll, C_mcoll, C_edge, C_cut, C_u_sub, C_m_sub, γ]
      field_simp [hα0.ne', hL_pos.ne']; push_cast; ring
    linarith
  have hrem_comb : 2 * C_rem * (N : ℝ) ^ (2 - θ) + (M_mult : ℝ) * (C_rem * (N : ℝ) ^ (2 - θ)) ≤
      ((3 + (M_mult : ℝ)) * C_rem) * (N : ℝ) ^ (2 - θ) := by linarith [show 0 ≤ C_rem * (N : ℝ) ^ (2 - θ) by positivity]
  have habs5 : ∀ a b c d e : ℝ, |a + b + c + d + e| ≤ (|a| + |b|) + |c| + |d| + |e| := fun a b c d e => by
    linarith [abs_add_le (a + b + c + d) e, abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]
  have htri5 := le_trans (hfull_eq ▸ habs5 _ _ _ _ _)
    (add_le_add (add_le_add (add_le_add hbad_edge_bd hnsq_core_bd) hmcoll_bd) hdec_bd)
  have hδ_tot : (C_ucoll * δ + C_mcoll * δ) * (((N : ℝ) ^ 2) / Real.log (N : ℝ)) ≤
      (ε / 6) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
    rw [show (ε / 6) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) = (ε / 12 + ε / 12) * (((N : ℝ) ^ 2) / Real.log (N : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hnsq_comb : ((M_mult : ℝ) * (2 * (12 + idealMainTermConst Y * C_sq))) * (N : ℝ) ^ (2 - 2 * α) +
      ((J_A : ℝ) * (K_max : ℝ)) * ((M_mult : ℝ) * (2 * (12 + idealMainTermConst Y * C_sq))) * (N : ℝ) ^ (2 - 2 * α) =
      C_nsq1 * (N : ℝ) ^ (2 - 2 * α) := by dsimp only [C_nsq1]; ring
  have hnsq2_comb : ((M_mult : ℝ) * 150) * (N : ℝ) ^ (2 - (1 : ℝ) / 2) +
      ((J_A : ℝ) * (K_max : ℝ)) * ((M_mult : ℝ) * 150) * (N : ℝ) ^ (2 - (1 : ℝ) / 2) =
      C_nsq2 * (N : ℝ) ^ (2 - (1 : ℝ) / 2) := by dsimp only [C_nsq2]; ring
  have hfinal_sum : (ε / 6) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) + (ε / 4) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) +
      (ε / 6) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) + (ε / 12) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) +
      (ε / 12) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) + (ε / 4) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) =
      ε * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by ring
  linarith only [htri5, hmb_comb, hrem_comb, hδ_tot, hN_log2, hN_rem, hN_nsq1, hN_nsq2, hnsq_comb, hnsq2_comb, hfinal_sum]

end

end HeathBrown2001
