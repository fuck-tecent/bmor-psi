import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.FiniteSingularProductLower
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.KcDeviationAdditiveStructure.P0
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B1
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B2
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B4
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B3d
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B5
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B6
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B7

namespace KCDevAdd

open Complex Real Finset MeasureTheory Set Filter
open scoped BigOperators Topology Interval Classical

private lemma int_even_toNat {z : ℤ} (hz : 0 ≤ z) (he : Even z) : Even z.toNat := by
  rcases he with ⟨k, hk⟩
  have hk0 : 0 ≤ k := by omega
  refine ⟨k.toNat, ?_⟩
  omega

private lemma signed_additive_bound_all_N :
    ∃ C_base : ℝ, 4 ≤ C_base ∧ ∀ (N ϑ sgn : ℝ) (a0 k m j : ℕ) (S0 : Finset ℕ),
      3 ≤ N → 0 < ϑ → ϑ ≤ 1 → (sgn = 1 ∨ sgn = -1) → 1 ≤ k → 2 ≤ m → 2 ≤ j →
      let P := (Finset.range m).image (fun i => a0 + i * k)
      (∀ n ∈ P, N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) →
      S0 ⊆ P →
      let B := signedDevSet N ϑ sgn S0
      (B.card : ℝ) ≤
        C_base * (1 / ϑ) *
          (∑ f ∈ Fintype.piFinset (fun _ : Fin j => B),
            ∑ g ∈ Fintype.piFinset (fun _ : Fin j => B),
              if (∑ u : Fin j, f u) = (∑ u : Fin j, g u) then (1 : ℝ) else 0) ^ (1 / (2 * (j : ℝ))) *
          (m : ℝ) ^ (1 / (4 * (j : ℝ))) *
          (Real.log (3 * N)) ^ (1 + 1 / (2 * (j : ℝ))) := by
  obtain ⟨C6_raw, hC6_raw, hSigned9⟩ := lemma17_signed_additive_bound
  let C_base : ℝ := max C6_raw 4
  refine ⟨C_base, le_max_right _ _, ?_⟩
  intro N ϑ sgn a0 k m j S0 hN hϑ0 hϑ1 hsgn hk hm hj P hP_in hS0_sub B
  by_cases hN9 : 9 ≤ N
  · have h9 := hSigned9 N ϑ sgn a0 k m j S0 hN9 hϑ0 hϑ1 hsgn hk hm hj hP_in hS0_sub
    have hL_eq : LVal N = Real.log (3 * N) := rfl
    rw [hL_eq] at h9
    have hCle : C6_raw ≤ C_base := le_max_left _ _
    have hEj_nn : 0 ≤ ∑ f ∈ Fintype.piFinset (fun _ : Fin j => B),
        ∑ g ∈ Fintype.piFinset (fun _ : Fin j => B),
          if (∑ u : Fin j, f u) = (∑ u : Fin j, g u) then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hL_pos : 0 < Real.log (3 * N) := Real.log_pos (by linarith)
    exact h9.trans (by gcongr)
  · push Not at hN9
    let b : ℕ := B.card
    let Ej : ℝ :=
      ∑ f ∈ Fintype.piFinset (fun _ : Fin j => B),
        ∑ g ∈ Fintype.piFinset (fun _ : Fin j => B),
          if (∑ u : Fin j, f u) = (∑ u : Fin j, g u) then (1 : ℝ) else 0
    have hEj_nn : 0 ≤ Ej :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hL_ge1 : (1 : ℝ) ≤ Real.log (3 * N) := by
      have h1 : Real.exp 1 < 9 := by linarith [Real.exp_one_lt_d9]
      rw [← Real.log_exp 1]
      exact (Real.log_lt_log (Real.exp_pos 1) (by linarith)).le
    have hLpow_ge1 : (1 : ℝ) ≤ (Real.log (3 * N)) ^ (1 + 1 / (2 * (j : ℝ))) :=
      Real.one_le_rpow hL_ge1 (by positivity)
    by_cases hb0 : b = 0
    · change (b : ℝ) ≤ C_base * (1 / ϑ) * Ej ^ (1 / (2 * (j : ℝ))) * (m : ℝ) ^ (1 / (4 * (j : ℝ))) *
        (Real.log (3 * N)) ^ (1 + 1 / (2 * (j : ℝ)))
      rw [show (b : ℝ) = 0 by exact_mod_cast hb0]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
        (Real.rpow_nonneg hEj_nn _)) (Real.rpow_nonneg (Nat.cast_nonneg m) _)) (by linarith)
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hb0
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    let idxSet : Finset ℕ := (Finset.range m).filter (fun i => a0 + i * k ∈ B)
    have hphi_inj : Function.Injective (fun i : ℕ => a0 + i * k) := fun i1 i2 hij =>
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) (Nat.add_left_cancel hij)
    have hbij_B : idxSet.image (fun i => a0 + i * k) = B := by
      ext n
      simp only [Finset.mem_image, Finset.mem_filter, idxSet]
      constructor
      · rintro ⟨i, ⟨_, hiB⟩, rfl⟩; exact hiB
      · intro hnB
        have hnP : n ∈ P := hS0_sub ((Finset.filter_subset _ _) hnB)
        rcases Finset.mem_image.mp hnP with ⟨i, hi, rfl⟩
        exact ⟨i, ⟨hi, hnB⟩, rfl⟩
    have hidx_card : idxSet.card = b := by
      change idxSet.card = B.card
      rw [← hbij_B, Finset.card_image_of_injective _ hphi_inj]
    let Rmax : ℕ := j * (m - 1) + 1
    let FIdx : Finset (Fin j → ℕ) := Fintype.piFinset (fun _ : Fin j => idxSet)
    let cSum (r : ℕ) : ℕ := (FIdx.filter (fun f => ∑ u : Fin j, f u = r)).card
    have hmaps_Rmax : ∀ f ∈ FIdx, (∑ u : Fin j, f u) ∈ Finset.range Rmax := by
      intro f hf
      rw [Finset.mem_range]
      have hle : (∑ u : Fin j, f u) ≤ ∑ _u : Fin j, (m - 1) := by
        apply Finset.sum_le_sum
        intro u _
        have hu : f u ∈ idxSet := (Fintype.mem_piFinset.mp hf) u
        have hu_lt : f u < m := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
        omega
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
      dsimp [Rmax]; omega
    have hsum_c : (∑ r ∈ Finset.range Rmax, (cSum r : ℝ)) = (b : ℝ) ^ j := by
      have hnat : (∑ r ∈ Finset.range Rmax, cSum r) = FIdx.card := by
        dsimp [cSum]
        have h1 := Finset.sum_fiberwise_of_maps_to hmaps_Rmax (fun _ => (1 : ℕ))
        simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
        exact h1
      have hFcard : FIdx.card = b ^ j := by
        dsimp [FIdx]
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hidx_card]
      rw [← Nat.cast_sum, hnat, hFcard, Nat.cast_pow]
    have hEj_eq_idx : Ej =
        ∑ f ∈ FIdx, ∑ g ∈ FIdx, if (∑ u : Fin j, f u) = (∑ u : Fin j, g u) then (1 : ℝ) else 0 := by
      let Φ : (Fin j → ℕ) → (Fin j → ℕ) := fun f u => a0 + f u * k
      have hΦ_inj : Function.Injective Φ := fun f1 f2 h12 =>
        funext fun u => hphi_inj (congrFun h12 u)
      have hΦ_img : FIdx.image Φ = Fintype.piFinset (fun _ : Fin j => B) := by
        ext f
        simp only [Finset.mem_image, Fintype.mem_piFinset, FIdx, Φ]
        constructor
        · rintro ⟨g, hg, rfl⟩ u
          exact hbij_B ▸ Finset.mem_image.mpr ⟨g u, hg u, rfl⟩
        · intro hf
          have hchoose : ∀ u : Fin j, ∃ i ∈ idxSet, a0 + i * k = f u := fun u =>
            Finset.mem_image.mp (hbij_B.symm ▸ hf u)
          choose g hg_mem hg_eq using hchoose
          exact ⟨g, hg_mem, funext hg_eq⟩
      have hsum_iff : ∀ f g : Fin j → ℕ,
          ((∑ u : Fin j, Φ f u) = (∑ u : Fin j, Φ g u)) ↔ ((∑ u : Fin j, f u) = (∑ u : Fin j, g u)) := by
        intro f g
        have hexp : ∀ h : Fin j → ℕ, (∑ u : Fin j, Φ h u) = j * a0 + (∑ u : Fin j, h u) * k := by
          intro h
          dsimp [Φ]
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
            ← Finset.sum_mul]
        rw [hexp f, hexp g]
        constructor
        · intro h1; exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) (Nat.add_left_cancel h1)
        · intro h1; rw [h1]
      dsimp [Ej]
      rw [← hΦ_img, Finset.sum_image (fun f1 _ f2 _ h => hΦ_inj h)]
      apply Finset.sum_congr rfl
      intro f _
      rw [Finset.sum_image (fun g1 _ g2 _ h => hΦ_inj h)]
      apply Finset.sum_congr rfl
      intro g _
      simp only [hsum_iff f g]
    have hEj_eq_cSq : Ej = ∑ r ∈ Finset.range Rmax, ((cSum r : ℝ) ^ 2) := by
      rw [hEj_eq_idx, ← Finset.sum_fiberwise_of_maps_to hmaps_Rmax]
      apply Finset.sum_congr rfl
      intro r _
      have hinner : ∀ f ∈ FIdx.filter (fun f => ∑ u : Fin j, f u = r),
          (∑ g ∈ FIdx, if (∑ u : Fin j, f u) = (∑ u : Fin j, g u) then (1 : ℝ) else 0) = (cSum r : ℝ) := by
        intro f hf
        have hfr : (∑ u : Fin j, f u) = r := (Finset.mem_filter.mp hf).2
        simp_rw [hfr, eq_comm (a := r)]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, sq]
    have hcs : (∑ r ∈ Finset.range Rmax, (cSum r : ℝ)) ^ 2 ≤
        ((Finset.range Rmax).card : ℝ) * ∑ r ∈ Finset.range Rmax, (cSum r : ℝ) ^ 2 := by
      have h0 : 0 ≤ ∑ i ∈ Finset.range Rmax, ∑ r ∈ Finset.range Rmax, ((cSum i : ℝ) - (cSum r : ℝ)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hmid : (∑ i ∈ Finset.range Rmax, ∑ r ∈ Finset.range Rmax, 2 * (cSum i : ℝ) * (cSum r : ℝ)) =
          2 * (∑ i ∈ Finset.range Rmax, (cSum i : ℝ)) ^ 2 := by
        calc (∑ i ∈ Finset.range Rmax, ∑ r ∈ Finset.range Rmax, 2 * (cSum i : ℝ) * (cSum r : ℝ))
            = ∑ i ∈ Finset.range Rmax, (2 * (cSum i : ℝ)) * ∑ r ∈ Finset.range Rmax, (cSum r : ℝ) :=
              Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
          _ = (∑ i ∈ Finset.range Rmax, 2 * (cSum i : ℝ)) * ∑ r ∈ Finset.range Rmax, (cSum r : ℝ) :=
              (Finset.sum_mul _ _ _).symm
          _ = (2 * ∑ i ∈ Finset.range Rmax, (cSum i : ℝ)) * ∑ r ∈ Finset.range Rmax, (cSum r : ℝ) := by
              rw [← Finset.mul_sum]
          _ = 2 * (∑ i ∈ Finset.range Rmax, (cSum i : ℝ)) ^ 2 := by ring
      have hexp : (∑ i ∈ Finset.range Rmax, ∑ r ∈ Finset.range Rmax, ((cSum i : ℝ) - (cSum r : ℝ)) ^ 2) =
          2 * (((Finset.range Rmax).card : ℝ) * ∑ i ∈ Finset.range Rmax, (cSum i : ℝ) ^ 2 -
            (∑ i ∈ Finset.range Rmax, (cSum i : ℝ)) ^ 2) := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        rw [hmid, ← Finset.mul_sum]
        ring
      linarith
    rw [hsum_c, ← hEj_eq_cSq, Finset.card_range] at hcs
    have hRmax_le : (Rmax : ℝ) ≤ (j : ℝ) * (m : ℝ) := by
      have hnat : Rmax ≤ j * m := by
        dsimp [Rmax]
        have h1 : j * (m - 1) + j = j * m := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ m)]
        omega
      exact_mod_cast hnat
    have hj_le_pow : (j : ℝ) ≤ (2 : ℝ) ^ (2 * j) := by
      have h1 : 1 + (j : ℝ) * 1 ≤ (1 + 1 : ℝ) ^ j := one_add_mul_le_pow (by norm_num) j
      have h2 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (2 * j) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show (1 + 1 : ℝ) ^ j = (2 : ℝ) ^ j by norm_num]
    have hb2j_le : (b : ℝ) ^ (2 * j) ≤ (2 : ℝ) ^ (2 * j) * ((m : ℝ) * Ej) := by
      have h1 : ((b : ℝ) ^ j) ^ 2 = (b : ℝ) ^ (2 * j) := by rw [← pow_mul, mul_comm]
      rw [← h1]
      calc
        ((b : ℝ) ^ j) ^ 2 ≤ (Rmax : ℝ) * Ej := hcs
        _ ≤ ((j : ℝ) * (m : ℝ)) * Ej := mul_le_mul_of_nonneg_right hRmax_le hEj_nn
        _ ≤ ((2 : ℝ) ^ (2 * j) * (m : ℝ)) * Ej :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj_le_pow hm_pos.le) hEj_nn
        _ = (2 : ℝ) ^ (2 * j) * ((m : ℝ) * Ej) := by ring
    have hb_le_rpow : (b : ℝ) ≤ 2 * (m : ℝ) ^ (1 / (2 * (j : ℝ))) * Ej ^ (1 / (2 * (j : ℝ))) := by
      have hrp := Real.rpow_le_rpow (by positivity) hb2j_le (show (0 : ℝ) ≤ 1 / (2 * (j : ℝ)) by positivity)
      have hl : ((b : ℝ) ^ (2 * j)) ^ (1 / (2 * (j : ℝ))) = (b : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hb_pos.le]
        have heq : ((2 * j : ℕ) : ℝ) * (1 / (2 * (j : ℝ))) = 1 := by push_cast; field_simp [hj_pos.ne']
        rw [heq, Real.rpow_one]
      have hr : ((2 : ℝ) ^ (2 * j) * ((m : ℝ) * Ej)) ^ (1 / (2 * (j : ℝ))) =
          2 * (m : ℝ) ^ (1 / (2 * (j : ℝ))) * Ej ^ (1 / (2 * (j : ℝ))) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow hm_pos.le hEj_nn, ← Real.rpow_natCast (2 : ℝ) (2 * j),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have heq : ((2 * j : ℕ) : ℝ) * (1 / (2 * (j : ℝ))) = 1 := by push_cast; field_simp [hj_pos.ne']
        rw [heq, Real.rpow_one]; ring
      rw [hl, hr] at hrp; exact hrp
    have hm_le_16 : (m : ℝ) ≤ 16 := by
      have ha0_mem : a0 ∈ P := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
      have hlast_mem : a0 + (m - 1) * k ∈ P := Finset.mem_image.mpr ⟨m - 1, Finset.mem_range.mpr (by omega), rfl⟩
      have h1 := (hP_in a0 ha0_mem).1
      have h2 := (hP_in (a0 + (m - 1) * k) hlast_mem).2
      have hkm : (m - 1 : ℕ) ≤ (m - 1) * k := Nat.le_mul_of_pos_right _ (by omega)
      have hkmR : ((m - 1 : ℕ) : ℝ) ≤ (((m - 1) * k : ℕ) : ℝ) := by exact_mod_cast hkm
      push_cast at h2 hkmR
      have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      linarith
    have hm14j_le2 : (m : ℝ) ^ (1 / (4 * (j : ℝ))) ≤ 2 := by
      have h1 : (m : ℝ) ^ (1 / (4 * (j : ℝ))) ≤ (16 : ℝ) ^ (1 / (4 * (j : ℝ))) :=
        Real.rpow_le_rpow hm_pos.le hm_le_16 (by positivity)
      have h2 : (16 : ℝ) ^ (1 / (4 * (j : ℝ))) ≤ (16 : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
      have h3 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      linarith
    have hm_split : (m : ℝ) ^ (1 / (2 * (j : ℝ))) =
        (m : ℝ) ^ (1 / (4 * (j : ℝ))) * (m : ℝ) ^ (1 / (4 * (j : ℝ))) := by
      rw [← Real.rpow_add hm_pos]
      congr 1; field_simp [hj_pos.ne']; ring
    have hinv_ge1 : (1 : ℝ) ≤ 1 / ϑ := (one_le_div hϑ0).mpr hϑ1
    have h4_le : (4 : ℝ) ≤ C_base * (1 / ϑ) := by
      have hC4 : (4 : ℝ) ≤ C_base := le_max_right _ _
      nlinarith
    change (b : ℝ) ≤ C_base * (1 / ϑ) * Ej ^ (1 / (2 * (j : ℝ))) * (m : ℝ) ^ (1 / (4 * (j : ℝ))) *
      (Real.log (3 * N)) ^ (1 + 1 / (2 * (j : ℝ)))
    calc
      (b : ℝ) ≤ 2 * (m : ℝ) ^ (1 / (2 * (j : ℝ))) * Ej ^ (1 / (2 * (j : ℝ))) := hb_le_rpow
      _ = 2 * (m : ℝ) ^ (1 / (4 * (j : ℝ))) * Ej ^ (1 / (2 * (j : ℝ))) * (m : ℝ) ^ (1 / (4 * (j : ℝ))) := by
            rw [hm_split]; ring
      _ ≤ 2 * 2 * Ej ^ (1 / (2 * (j : ℝ))) * (m : ℝ) ^ (1 / (4 * (j : ℝ))) := by gcongr
      _ = 4 * Ej ^ (1 / (2 * (j : ℝ))) * (m : ℝ) ^ (1 / (4 * (j : ℝ))) := by ring
      _ ≤ (C_base * (1 / ϑ)) * Ej ^ (1 / (2 * (j : ℝ))) * (m : ℝ) ^ (1 / (4 * (j : ℝ))) := by gcongr
      _ ≤ C_base * (1 / ϑ) * Ej ^ (1 / (2 * (j : ℝ))) * (m : ℝ) ^ (1 / (4 * (j : ℝ))) *
            (Real.log (3 * N)) ^ (1 + 1 / (2 * (j : ℝ))) :=
            le_mul_of_one_le_right (by positivity) hLpow_ge1

theorem main_theorem : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0;
    let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1;
    let C2 := ∏' p : ℕ, twin p;
    let R := fun n : ℤ => ∑ p ∈ Finset.range (n.toNat+1), w p * w (n.toNat-p);
    let S := fun n : ℤ => 2 * C2 * ∏ p ∈ (n.toNat).primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2);
    ∃ C6 : ℝ, 1 ≤ C6 ∧ ∀ (N ϑ : ℝ), 3 ≤ N → 0 < ϑ → ϑ ≤ 1 →
      ∀ (a d : ℤ) (m : ℕ), d ≠ 0 → 2 ≤ m →
        (∀ k : ℕ, k ∈ Finset.range m → N ≤ ((a + d * (k : ℤ) : ℤ) : ℝ) ∧ ((a + d * (k : ℤ) : ℤ) : ℝ) ≤ 2 * N) →
      ∀ S0 : Finset ℤ, S0.Nonempty →
        (∀ n ∈ S0, ∃ k : ℕ, k ∈ Finset.range m ∧ n = a + d * (k : ℤ)) →
      let cnt := (S0.filter (fun n : ℤ => Even n ∧ |R n - (n : ℝ) * S n| > ϑ * (n : ℝ))).card;
      (∀ T : ℝ, 0 ≤ T → (∀ u : ℤ, (((S0 ×ˢ S0).filter (fun p : ℤ × ℤ => p.1 + p.2 = u)).card : ℝ) ≤ T) →
        (cnt : ℝ) ≤ 2 * C6 * (1 / ϑ ^ 2) * Real.sqrt T * (m : ℝ) ^ (1/4 : ℝ) * (Real.log (3 * N)) ^ (5/2 : ℝ)) ∧
      (∀ j : ℕ, 2 ≤ j →
        (cnt : ℝ) ≤ 2 * C6 * (1 / ϑ) *
          (∑ f ∈ Fintype.piFinset (fun _ : Fin j => S0), ∑ g ∈ Fintype.piFinset (fun _ : Fin j => S0),
            if (∑ i : Fin j, f i) = (∑ i : Fin j, g i) then (1 : ℝ) else 0) ^ (1 / (2 * (j : ℝ))) *
          (m : ℝ) ^ (1 / (4 * (j : ℝ))) * (Real.log (3 * N)) ^ (1 + 1 / (2 * (j : ℝ))))) := by
  classical
  dsimp only
  obtain ⟨C_base, hC_base4, hSigned⟩ := signed_additive_bound_all_N
  let C6 : ℝ := C_base ^ 2
  have hC6_ge1 : 1 ≤ C6 := by dsimp [C6]; nlinarith
  have hCbase_le_C6 : C_base ≤ C6 := by dsimp [C6]; nlinarith
  refine ⟨C6, hC6_ge1, ?_⟩
  intro N ϑ hN hϑ0 hϑ1 a d m hd0 hm hAP S0 _hS0_ne hS0_in
  let R : ℤ → ℝ := fun n => ∑ p ∈ Finset.range (n.toNat + 1), wPrime p * wPrime (n.toNat - p)
  let S : ℤ → ℝ := fun n => 2 * C2Const *
    ∏ p ∈ (n.toNat).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
  have hR_eq : ∀ n : ℤ, R n = RPrime n.toNat := fun _ => rfl
  have hS_eq : ∀ n : ℤ, S n = SSing n.toNat := fun _ => rfl
  let Bad : Finset ℤ := S0.filter (fun n : ℤ => Even n ∧ |R n - (n : ℝ) * S n| > ϑ * (n : ℝ))
  have hS0_bounds : ∀ n ∈ S0, N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N := by
    intro n hn
    rcases hS0_in n hn with ⟨k, hk, rfl⟩
    exact hAP k hk
  have hS0_nonneg : ∀ n ∈ S0, (0 : ℤ) ≤ n := by
    intro n hn
    have hlo : N ≤ (n : ℝ) := (hS0_bounds n hn).1
    have hpos : (0 : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast hpos
  have htoNat_eq : ∀ n ∈ S0, ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
    intro n hn
    have hZ : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg (hS0_nonneg n hn)
    exact_mod_cast hZ
  -- Orient progression to a0 + i * step in Nat
  let step : ℕ := d.natAbs
  have hstep_pos : 1 ≤ step := by
    have : 0 < d.natAbs := Int.natAbs_pos.mpr hd0
    omega
  have hP_orient : ∃ a0 : ℕ,
      (∀ n ∈ (Finset.range m).image (fun i => a0 + i * step), N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) ∧
      (∀ n ∈ S0, n.toNat ∈ (Finset.range m).image (fun i => a0 + i * step)) := by
    rcases lt_or_gt_of_ne hd0 with hd_neg | hd_pos
    · have hm1_mem : m - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
      have hlast_nn : (0 : ℤ) ≤ a + d * ((m - 1 : ℕ) : ℤ) := by
        have hlo := (hAP (m - 1) hm1_mem).1
        have hpos : (0 : ℝ) ≤ ((a + d * ((m - 1 : ℕ) : ℤ) : ℤ) : ℝ) := by linarith
        exact_mod_cast hpos
      let a0 : ℕ := (a + d * ((m - 1 : ℕ) : ℤ)).toNat
      have ha0Z : (a0 : ℤ) = a + d * ((m - 1 : ℕ) : ℤ) := Int.toNat_of_nonneg hlast_nn
      have hstepZ : (step : ℤ) = -d := Int.ofNat_natAbs_of_nonpos hd_neg.le
      refine ⟨a0, ?_, ?_⟩
      · intro n hn
        rcases Finset.mem_image.mp hn with ⟨i, hi, rfl⟩
        have hi_lt : i < m := Finset.mem_range.mp hi
        have hk_mem : m - 1 - i ∈ Finset.range m := Finset.mem_range.mpr (by omega)
        have heqZ : ((a0 + i * step : ℕ) : ℤ) = a + d * ((m - 1 - i : ℕ) : ℤ) := by
          push_cast
          rw [ha0Z, hstepZ, Nat.cast_sub (by omega : i ≤ m - 1)]
          ring
        have heqR : ((a0 + i * step : ℕ) : ℝ) = ((a + d * ((m - 1 - i : ℕ) : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast heqZ
        rw [heqR]
        exact hAP (m - 1 - i) hk_mem
      · intro n hn
        rcases hS0_in n hn with ⟨k, hk, rfl⟩
        have hk_lt : k < m := Finset.mem_range.mp hk
        refine Finset.mem_image.mpr ⟨m - 1 - k, Finset.mem_range.mpr (by omega), ?_⟩
        apply Int.ofNat_inj.mp
        rw [Int.toNat_of_nonneg (hS0_nonneg _ hn)]
        push_cast
        rw [ha0Z, hstepZ, Nat.cast_sub (by omega : k ≤ m - 1)]
        ring
    · have h0_mem : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
      have ha_nn : (0 : ℤ) ≤ a := by
        have hlo := (hAP 0 h0_mem).1
        simp only [Nat.cast_zero, mul_zero, add_zero] at hlo
        have hpos : (0 : ℝ) ≤ (a : ℝ) := by linarith
        exact_mod_cast hpos
      let a0 : ℕ := a.toNat
      have ha0Z : (a0 : ℤ) = a := Int.toNat_of_nonneg ha_nn
      have hstepZ : (step : ℤ) = d := Int.natAbs_of_nonneg hd_pos.le
      refine ⟨a0, ?_, ?_⟩
      · intro n hn
        rcases Finset.mem_image.mp hn with ⟨i, hi, rfl⟩
        have heqZ : ((a0 + i * step : ℕ) : ℤ) = a + d * (i : ℤ) := by
          push_cast; rw [ha0Z, hstepZ]; ring
        have heqR : ((a0 + i * step : ℕ) : ℝ) = ((a + d * (i : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast heqZ
        rw [heqR]
        exact hAP i hi
      · intro n hn
        rcases hS0_in n hn with ⟨k, hk, rfl⟩
        refine Finset.mem_image.mpr ⟨k, hk, ?_⟩
        apply Int.ofNat_inj.mp
        rw [Int.toNat_of_nonneg (hS0_nonneg _ hn)]
        push_cast; rw [ha0Z, hstepZ]; ring
  obtain ⟨a0, hP_in, hS0_toNat_in⟩ := hP_orient
  let P : Finset ℕ := (Finset.range m).image (fun i => a0 + i * step)
  let S0_nat : Finset ℕ := S0.image Int.toNat
  have hS0_nat_sub : S0_nat ⊆ P := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
    exact hS0_toNat_in n hn
  have hcast_in_S0 : ∀ x ∈ S0_nat, (x : ℤ) ∈ S0 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
    rwa [Int.toNat_of_nonneg (hS0_nonneg n hn)]
  let B_pos : Finset ℕ := signedDevSet N ϑ 1 S0_nat
  let B_neg : Finset ℕ := signedDevSet N ϑ (-1) S0_nat
  have hBad_inj : Set.InjOn Int.toNat (Bad : Set ℤ) := by
    intro x hx y hy hxy
    have hx0 := hS0_nonneg x (Finset.mem_filter.mp hx).1
    have hy0 := hS0_nonneg y (Finset.mem_filter.mp hy).1
    rw [← Int.toNat_of_nonneg hx0, ← Int.toNat_of_nonneg hy0, hxy]
  have hBad_img_sub : Bad.image Int.toNat ⊆ B_pos ∪ B_neg := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
    obtain ⟨hnS0, hevenZ, hdev⟩ := Finset.mem_filter.mp hn
    have hxn : n.toNat ∈ S0_nat := Finset.mem_image_of_mem Int.toNat hnS0
    have hbounds := hS0_bounds n hnS0
    have hcast := htoNat_eq n hnS0
    have hevenN : Even n.toNat := int_even_toNat (hS0_nonneg n hnS0) hevenZ
    rw [hR_eq, hS_eq, ← hcast] at hdev
    rw [← hcast] at hbounds
    rw [Finset.mem_union]
    rcases lt_abs.mp hdev with hpos | hneg
    · right
      exact Finset.mem_filter.mpr ⟨hxn, hbounds.1, hbounds.2, hevenN, by linarith⟩
    · left
      exact Finset.mem_filter.mpr ⟨hxn, hbounds.1, hbounds.2, hevenN, by linarith⟩
  have hBad_card_le : (Bad.card : ℝ) ≤ (B_pos.card : ℝ) + (B_neg.card : ℝ) := by
    have h1 : Bad.card = (Bad.image Int.toNat).card := (Finset.card_image_of_injOn hBad_inj).symm
    have h2 : (Bad.image Int.toNat).card ≤ B_pos.card + B_neg.card :=
      (Finset.card_le_card hBad_img_sub).trans (Finset.card_union_le _ _)
    have h3 : Bad.card ≤ B_pos.card + B_neg.card := h1 ▸ h2
    exact_mod_cast h3
  have hL_pos : 0 < Real.log (3 * N) := Real.log_pos (by linarith)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  constructor
  · -- Part 1: additive representation cap T (via j = 2 on B_pos and B_neg)
    intro T hT hCap
    have hpart1_sgn : ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
        ((signedDevSet N ϑ sgn S0_nat).card : ℝ) ≤
          C6 * (1 / ϑ ^ 2) * Real.sqrt T * (m : ℝ) ^ (1 / 4 : ℝ) * (Real.log (3 * N)) ^ (5 / 2 : ℝ) := by
      intro sgn hsgn
      let B := signedDevSet N ϑ sgn S0_nat
      let b : ℕ := B.card
      by_cases hb0 : b = 0
      · change (b : ℝ) ≤ _
        rw [show (b : ℝ) = 0 by exact_mod_cast hb0]; positivity
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hb0
      have h2 := hSigned N ϑ sgn a0 step m 2 S0_nat hN hϑ0 hϑ1 hsgn hstep_pos hm (le_refl 2) hP_in hS0_nat_sub
      let F2 : Finset (Fin 2 → ℕ) := Fintype.piFinset (fun _ : Fin 2 => B)
      let E2 : ℝ :=
        ∑ f ∈ F2, ∑ g ∈ F2, if (∑ u : Fin 2, f u) = (∑ u : Fin 2, g u) then (1 : ℝ) else 0
      have hE2_le : E2 ≤ (b : ℝ) ^ 2 * T := by
        have hinner : ∀ f ∈ F2,
            (∑ g ∈ F2, if (∑ u : Fin 2, f u) = (∑ u : Fin 2, g u) then (1 : ℝ) else 0) ≤ T := by
          intro f _
          let u : ℤ := (f 0 : ℤ) + (f 1 : ℤ)
          let Gf : Finset (Fin 2 → ℕ) := F2.filter (fun g => ∑ i : Fin 2, f i = ∑ i : Fin 2, g i)
          have hsum_card : (∑ g ∈ F2, if (∑ i : Fin 2, f i) = (∑ i : Fin 2, g i) then (1 : ℝ) else 0) =
              (Gf.card : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hsum_card]
          let ψ : (Fin 2 → ℕ) → ℤ × ℤ := fun g => ((g 0 : ℤ), (g 1 : ℤ))
          have hψ_inj : Function.Injective ψ := by
            intro g1 g2 h12
            funext i
            fin_cases i
            · exact Int.ofNat_inj.mp (congrArg Prod.fst h12)
            · exact Int.ofNat_inj.mp (congrArg Prod.snd h12)
          have hψ_sub : Gf.image ψ ⊆ (S0 ×ˢ S0).filter (fun p : ℤ × ℤ => p.1 + p.2 = u) := by
            intro p hp
            rcases Finset.mem_image.mp hp with ⟨g, hg, rfl⟩
            obtain ⟨hgF2, hsum_eq⟩ := Finset.mem_filter.mp hg
            have hg0 : g 0 ∈ B := (Fintype.mem_piFinset.mp hgF2) 0
            have hg1 : g 1 ∈ B := (Fintype.mem_piFinset.mp hgF2) 1
            have hp0 : (g 0 : ℤ) ∈ S0 := hcast_in_S0 (g 0) ((Finset.filter_subset _ _) hg0)
            have hp1 : (g 1 : ℤ) ∈ S0 := hcast_in_S0 (g 1) ((Finset.filter_subset _ _) hg1)
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp0, hp1⟩, ?_⟩
            rw [Fin.sum_univ_two, Fin.sum_univ_two] at hsum_eq
            dsimp [ψ, u]; exact_mod_cast hsum_eq.symm
          have hcard_le : (Gf.card : ℝ) ≤ (((S0 ×ˢ S0).filter (fun p : ℤ × ℤ => p.1 + p.2 = u)).card : ℝ) := by
            have h1 : Gf.card = (Gf.image ψ).card := (Finset.card_image_of_injective Gf hψ_inj).symm
            exact_mod_cast (h1 ▸ Finset.card_le_card hψ_sub)
          exact hcard_le.trans (hCap u)
        have hF2_card : (F2.card : ℝ) = (b : ℝ) ^ 2 := by
          dsimp [F2]
          rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          push_cast; rfl
        calc
          E2 ≤ ∑ _f ∈ F2, T := Finset.sum_le_sum hinner
          _ = (F2.card : ℝ) * T := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = (b : ℝ) ^ 2 * T := by rw [hF2_card]
      have hE2_nn : 0 ≤ E2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have h2_clean : (b : ℝ) ≤
          C_base * (1 / ϑ) * E2 ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 8 : ℝ) * (Real.log (3 * N)) ^ (5 / 4 : ℝ) := by
        change (b : ℝ) ≤ C_base * (1 / ϑ) * E2 ^ (1 / (2 * ((2 : ℕ) : ℝ))) *
          (m : ℝ) ^ (1 / (4 * ((2 : ℕ) : ℝ))) * (Real.log (3 * N)) ^ (1 + 1 / (2 * ((2 : ℕ) : ℝ))) at h2
        rw [show (1 : ℝ) / (2 * ((2 : ℕ) : ℝ)) = 1 / 4 by norm_num,
          show (1 : ℝ) / (4 * ((2 : ℕ) : ℝ)) = 1 / 8 by norm_num,
          show (1 : ℝ) + 1 / 4 = 5 / 4 by norm_num] at h2
        exact h2
      have hE2_rpow : E2 ^ (1 / 4 : ℝ) ≤ ((b : ℝ) ^ 2 * T) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow hE2_nn hE2_le (by norm_num)
      have hb_step : (b : ℝ) ≤
          C_base * (1 / ϑ) * ((b : ℝ) ^ 2 * T) ^ (1 / 4 : ℝ) *
            (m : ℝ) ^ (1 / 8 : ℝ) * (Real.log (3 * N)) ^ (5 / 4 : ℝ) :=
        h2_clean.trans (by gcongr)
      have hb_sq := pow_le_pow_left₀ hb_pos.le hb_step 2
      have hbt_sq : (((b : ℝ) ^ 2 * T) ^ (1 / 4 : ℝ)) ^ 2 = (b : ℝ) * Real.sqrt T := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show (1 / 4 : ℝ) * (2 : ℕ) = (1 / 2 : ℝ) by norm_num,
          Real.mul_rpow (sq_nonneg _) hT, ← Real.sqrt_eq_rpow T,
          ← Real.rpow_natCast (b : ℝ) 2, ← Real.rpow_mul hb_pos.le]
        norm_num
      have hm_sq : ((m : ℝ) ^ (1 / 8 : ℝ)) ^ 2 = (m : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
      have hL_sq : ((Real.log (3 * N)) ^ (5 / 4 : ℝ)) ^ 2 = (Real.log (3 * N)) ^ (5 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
      have hrhs_sq : (C_base * (1 / ϑ) * ((b : ℝ) ^ 2 * T) ^ (1 / 4 : ℝ) *
          (m : ℝ) ^ (1 / 8 : ℝ) * (Real.log (3 * N)) ^ (5 / 4 : ℝ)) ^ 2 =
          (C6 * (1 / ϑ ^ 2) * Real.sqrt T * (m : ℝ) ^ (1 / 4 : ℝ) * (Real.log (3 * N)) ^ (5 / 2 : ℝ)) * (b : ℝ) := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, hbt_sq, hm_sq, hL_sq]
        dsimp [C6]; field_simp [hϑ0.ne']
      rw [hrhs_sq, sq] at hb_sq
      exact le_of_mul_le_mul_right hb_sq hb_pos
    have hpos := hpart1_sgn 1 (Or.inl rfl)
    have hneg := hpart1_sgn (-1) (Or.inr rfl)
    change (Bad.card : ℝ) ≤ _
    linarith [hBad_card_le, hpos, hneg]
  · -- Part 2: general j >= 2 additive energy bound
    intro j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    let E_S0 : ℝ :=
      ∑ f ∈ Fintype.piFinset (fun _ : Fin j => S0), ∑ g ∈ Fintype.piFinset (fun _ : Fin j => S0),
        if (∑ i : Fin j, f i) = (∑ i : Fin j, g i) then (1 : ℝ) else 0
    have hEj_mono : ∀ sgn : ℝ,
        (∑ f ∈ Fintype.piFinset (fun _ : Fin j => signedDevSet N ϑ sgn S0_nat),
          ∑ g ∈ Fintype.piFinset (fun _ : Fin j => signedDevSet N ϑ sgn S0_nat),
            if (∑ i : Fin j, f i) = (∑ i : Fin j, g i) then (1 : ℝ) else 0) ≤ E_S0 := by
      intro sgn
      let B := signedDevSet N ϑ sgn S0_nat
      let FB : Finset (Fin j → ℕ) := Fintype.piFinset (fun _ : Fin j => B)
      let FSet : Finset (Fin j → ℤ) := Fintype.piFinset (fun _ : Fin j => S0)
      let ι : (Fin j → ℕ) → (Fin j → ℤ) := fun f u => (f u : ℤ)
      have hι_inj : Function.Injective ι := fun f1 f2 h12 =>
        funext fun u => Int.ofNat_inj.mp (congrFun h12 u)
      have hι_sub : FB.image ι ⊆ FSet := by
        intro f hf
        rcases Finset.mem_image.mp hf with ⟨g, hg, rfl⟩
        rw [Fintype.mem_piFinset]
        intro u
        exact hcast_in_S0 (g u) ((Finset.filter_subset _ _) ((Fintype.mem_piFinset.mp hg) u))
      have hsum_eq_iff : ∀ f g : Fin j → ℕ,
          ((∑ i : Fin j, f i) = (∑ i : Fin j, g i)) ↔ ((∑ i : Fin j, ι f i) = (∑ i : Fin j, ι g i)) := by
        intro f g
        dsimp [ι]
        rw [← Nat.cast_sum, ← Nat.cast_sum, Int.ofNat_inj]
      have heq_img :
          (∑ f ∈ FB, ∑ g ∈ FB, if (∑ i : Fin j, f i) = (∑ i : Fin j, g i) then (1 : ℝ) else 0) =
          (∑ f ∈ FB.image ι, ∑ g ∈ FB.image ι,
            if (∑ i : Fin j, f i) = (∑ i : Fin j, g i) then (1 : ℝ) else 0) := by
        rw [Finset.sum_image (fun f1 _ f2 _ h => hι_inj h)]
        apply Finset.sum_congr rfl
        intro f _
        rw [Finset.sum_image (fun g1 _ g2 _ h => hι_inj h)]
        apply Finset.sum_congr rfl
        intro g _
        simp only [hsum_eq_iff f g]
      rw [heq_img]
      have hstep1 :
          (∑ f ∈ FB.image ι, ∑ g ∈ FB.image ι,
            if (∑ i : Fin j, f i) = (∑ i : Fin j, g i) then (1 : ℝ) else 0) ≤
          (∑ f ∈ FB.image ι, ∑ g ∈ FSet,
            if (∑ i : Fin j, f i) = (∑ i : Fin j, g i) then (1 : ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro f _
        exact Finset.sum_le_sum_of_subset_of_nonneg hι_sub fun _ _ _ => by split_ifs <;> norm_num
      refine hstep1.trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg hι_sub fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hEj_nn_sgn : ∀ sgn : ℝ,
        0 ≤ ∑ f ∈ Fintype.piFinset (fun _ : Fin j => signedDevSet N ϑ sgn S0_nat),
          ∑ g ∈ Fintype.piFinset (fun _ : Fin j => signedDevSet N ϑ sgn S0_nat),
            if (∑ i : Fin j, f i) = (∑ i : Fin j, g i) then (1 : ℝ) else 0 := fun _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hpos := hSigned N ϑ 1 a0 step m j S0_nat hN hϑ0 hϑ1 (Or.inl rfl) hstep_pos hm hj hP_in hS0_nat_sub
    have hneg := hSigned N ϑ (-1) a0 step m j S0_nat hN hϑ0 hϑ1 (Or.inr rfl) hstep_pos hm hj hP_in hS0_nat_sub
    have hpos' : (B_pos.card : ℝ) ≤ C6 * (1 / ϑ) * E_S0 ^ (1 / (2 * (j : ℝ))) *
        (m : ℝ) ^ (1 / (4 * (j : ℝ))) * (Real.log (3 * N)) ^ (1 + 1 / (2 * (j : ℝ))) := by
      have hrp := Real.rpow_le_rpow (hEj_nn_sgn 1) (hEj_mono 1) (by positivity : (0 : ℝ) ≤ 1 / (2 * (j : ℝ)))
      exact hpos.trans (by gcongr)
    have hneg' : (B_neg.card : ℝ) ≤ C6 * (1 / ϑ) * E_S0 ^ (1 / (2 * (j : ℝ))) *
        (m : ℝ) ^ (1 / (4 * (j : ℝ))) * (Real.log (3 * N)) ^ (1 + 1 / (2 * (j : ℝ))) := by
      have hrp := Real.rpow_le_rpow (hEj_nn_sgn (-1)) (hEj_mono (-1)) (by positivity : (0 : ℝ) ≤ 1 / (2 * (j : ℝ)))
      exact hneg.trans (by gcongr)
    change (Bad.card : ℝ) ≤ 2 * C6 * (1 / ϑ) * E_S0 ^ (1 / (2 * (j : ℝ))) *
        (m : ℝ) ^ (1 / (4 * (j : ℝ))) * (Real.log (3 * N)) ^ (1 + 1 / (2 * (j : ℝ)))
    linarith [hBad_card_le, hpos', hneg']

end KCDevAdd

theorem Conjectures.Goldbach.KcDeviationAdditiveStructure : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let R := fun n : ℤ => ∑ p ∈ Finset.range (n.toNat+1), w p * w (n.toNat-p); let S := fun n : ℤ => 2 * C2 * ∏ p ∈ (n.toNat).primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∃ C6 : ℝ, 1 ≤ C6 ∧ ∀ (N ϑ : ℝ), 3 ≤ N → 0 < ϑ → ϑ ≤ 1 → ∀ (a d : ℤ) (m : ℕ), d ≠ 0 → 2 ≤ m → (∀ k : ℕ, k ∈ Finset.range m → N ≤ ((a + d * (k : ℤ) : ℤ) : ℝ) ∧ ((a + d * (k : ℤ) : ℤ) : ℝ) ≤ 2 * N) → ∀ S0 : Finset ℤ, S0.Nonempty → (∀ n ∈ S0, ∃ k : ℕ, k ∈ Finset.range m ∧ n = a + d * (k : ℤ)) → let cnt := (S0.filter (fun n : ℤ => Even n ∧ |R n - (n : ℝ) * S n| > ϑ * (n : ℝ))).card; (∀ T : ℝ, 0 ≤ T → (∀ u : ℤ, (((S0 ×ˢ S0).filter (fun p : ℤ × ℤ => p.1 + p.2 = u)).card : ℝ) ≤ T) → (cnt : ℝ) ≤ 2 * C6 * (1 / ϑ ^ 2) * Real.sqrt T * (m : ℝ) ^ (1/4 : ℝ) * (Real.log (3 * N)) ^ (5/2 : ℝ)) ∧ (∀ j : ℕ, 2 ≤ j → (cnt : ℝ) ≤ 2 * C6 * (1 / ϑ) * (∑ f ∈ Fintype.piFinset (fun _ : Fin j => S0), ∑ g ∈ Fintype.piFinset (fun _ : Fin j => S0), if (∑ i : Fin j, f i) = (∑ i : Fin j, g i) then (1 : ℝ) else 0) ^ (1 / (2 * (j : ℝ))) * (m : ℝ) ^ (1 / (4 * (j : ℝ))) * (Real.log (3 * N)) ^ (1 + 1 / (2 * (j : ℝ))))) := by
  exact KCDevAdd.main_theorem
