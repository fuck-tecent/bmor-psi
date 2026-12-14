import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicIdealComparisonBridgeMultiBrunPart

/-!
# Multi-Interval Brun-Hooley Master Theorem

Proves `multi_brun_sifted_master` for `aIdealWeight N Y` and `bIdealWeight N Y` on the
closed-form dyadic log-interval partition `multiBrunCut Y z₁ z₀`.
-/

namespace HeathBrown2001

open scoped BigOperators
open Filter Topology

noncomputable section

/-! ## Section 2: Unified Multi-Interval Brun Master Theorem -/

set_option maxHeartbeats 600000 in
private lemma multi_brun_level_bound
    {Y N z₀ r_top J_min : ℕ}
    {z_exp D_exp η : ℝ}
    (_hz_exp : 0 < z_exp) (hlevel : D_exp + (6 * (r_top : ℝ) + 19) * z_exp + 1 / 4 ≤ 2 - η)
    (hNpos : (0 : ℝ) < (N : ℝ)) (hNge1 : (1 : ℝ) ≤ (N : ℝ))
    (hlogN_pos : 0 < Real.log (N : ℝ)) (hllN_ge20 : 20 ≤ Real.log (Real.log (N : ℝ)))
    (hllN_pos : 0 < Real.log (Real.log (N : ℝ)))
    (hz₀_hi : (z₀ : ℝ) ≤ (N : ℝ) ^ z_exp)
    (hprim_le : (primorial Y : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 25))
    {Dset : Finset ℕ}
    (hDset : ∀ d ∈ Dset, 1 ≤ d ∧ (d : ℝ) ≤ (N : ℝ) ^ D_exp ∧ Squarefree d ∧
      Nat.Coprime d (primorial Y) ∧
      ∀ p ∈ (Finset.Ico (Y + 1) z₀).filter Nat.Prime, ¬ p ∣ d)
    (hYz₁ : Y + 1 ≤ ⌊Real.exp (Real.log (N : ℝ) / (2000 * Real.log (Real.log (N : ℝ))))⌋₊)
    (hz₁_ge2 : 2 ≤ ⌊Real.exp (Real.log (N : ℝ) / (2000 * Real.log (Real.log (N : ℝ))))⌋₊)
    (_hz₁_lt_z₀ : ⌊Real.exp (Real.log (N : ℝ) / (2000 * Real.log (Real.log (N : ℝ))))⌋₊ < z₀)
    (hJmin_pos : 1 ≤ J_min)
    (hJmin_prev : ⌊Real.exp (Real.log (N : ℝ) / (2000 * Real.log (Real.log (N : ℝ))))⌋₊ ^ (2 ^ (J_min - 1)) < z₀) :
    let L1 : ℝ := Real.log (N : ℝ) / (2000 * Real.log (Real.log (N : ℝ)))
    let z₁ : ℕ := ⌊Real.exp L1⌋₊
    let r₀ : ℕ := ⌈200 * Real.log (Real.log (N : ℝ))⌉₊
    let J : ℕ := J_min + 1
    let S : Fin J → Finset ℕ := fun j => multiBrunSet Y z₁ z₀ j.1
    let r : Fin J → ℕ := fun j => if j.1 = 0 then r₀ else r_top + 2 * (J - 1 - j.1)
    let U_all := (Fintype.piFinset (fun j : Fin J =>
      (S j).powerset.filter (fun T => T.card ≤ 2 * r j + 1))).image
      (fun Ttuple => Finset.univ.biUnion Ttuple)
    ∀ d ∈ Dset, ∀ U ∈ U_all,
      ((d * (∏ p ∈ U, p) * primorial Y : ℕ) : ℝ) ≤ (N : ℝ) ^ (2 - η) := by
  intro L1 z₁ r₀ J S r U_all
  have hJ_pos : 0 < J := by omega
  have hJ_ge2 : 2 ≤ J := by omega
  have hdisj : Pairwise fun i j => Disjoint (S i) (S j) :=
    multiBrunSet_pairwise_disjoint hYz₁ (by omega) (by omega) J
  have hS_pr : ∀ j, ∀ p ∈ S j, p.Prime := fun j p hp => (Finset.mem_filter.mp hp).2
  intro d hd U hU
  obtain ⟨Ttuple, hT, rfl⟩ := Finset.mem_image.mp hU
  rw [Fintype.mem_piFinset] at hT
  have hpw : Pairwise fun (i j : Fin J) => Disjoint (Ttuple i) (Ttuple j) := by
    intro i j hij
    exact (hdisj hij).mono
      (Finset.mem_powerset.mp (Finset.mem_filter.mp (hT i)).1)
      (Finset.mem_powerset.mp (Finset.mem_filter.mp (hT j)).1)
  have hprod_U : (∏ p ∈ Finset.univ.biUnion Ttuple, p) = ∏ j : Fin J, ∏ p ∈ Ttuple j, p :=
    Finset.prod_biUnion (fun i _ j _ hij => hpw hij)
  have hprod_U_le : (∏ p ∈ Finset.univ.biUnion Ttuple, p) ≤
      ∏ j : Fin J, (multiBrunCut Y z₁ z₀ (j.1 + 1)) ^ (2 * r j + 1) := by
    rw [hprod_U]
    gcongr with j _
    have hTj := Finset.mem_filter.mp (hT j)
    have hcut_pos : 1 ≤ multiBrunCut Y z₁ z₀ (j.1 + 1) := by
      have h0 := multiBrunCut_mono hYz₁ (show Y + 1 ≤ z₀ by omega) (by omega) (Nat.zero_le (j.1 + 1))
      exact le_trans (show 1 ≤ multiBrunCut Y z₁ z₀ 0 by simp [multiBrunCut]) h0
    calc ∏ p ∈ Ttuple j, p
        ≤ ∏ _p ∈ Ttuple j, multiBrunCut Y z₁ z₀ (j.1 + 1) := by
          gcongr with p hp
          have hpS := Finset.mem_powerset.mp hTj.1 hp
          exact (Finset.mem_Ico.mp (Finset.mem_filter.mp hpS).1).2.le
      _ = (multiBrunCut Y z₁ z₀ (j.1 + 1)) ^ (Ttuple j).card := by simp
      _ ≤ (multiBrunCut Y z₁ z₀ (j.1 + 1)) ^ (2 * r j + 1) :=
          Nat.pow_le_pow_right hcut_pos hTj.2
  -- Bound the log of each factor `j : Fin J`.
  have hlog_U : Real.log (((∏ p ∈ Finset.univ.biUnion Ttuple, p : ℕ) : ℝ)) ≤
      ((6 * (r_top : ℝ) + 19) * z_exp + 21 / 100) * Real.log (N : ℝ) := by
    have hU_pos : 0 < ∏ p ∈ Finset.univ.biUnion Ttuple, p :=
      Finset.prod_pos fun p hp => by
        obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
        exact (hS_pr j p (Finset.mem_powerset.mp (Finset.mem_filter.mp (hT j)).1 hpj)).pos
    have hcut_ge1 : ∀ j : Fin J, 1 ≤ multiBrunCut Y z₁ z₀ (j.1 + 1) := fun j =>
      le_trans (show 1 ≤ multiBrunCut Y z₁ z₀ 0 by simp [multiBrunCut])
        (multiBrunCut_mono hYz₁ (show Y + 1 ≤ z₀ by omega) (by omega) (Nat.zero_le (j.1 + 1)))
    have hcut_posR : ∀ j : Fin J, (0 : ℝ) < (multiBrunCut Y z₁ z₀ (j.1 + 1) : ℝ) := fun j => by
      exact_mod_cast (show 0 < multiBrunCut Y z₁ z₀ (j.1 + 1) from Nat.lt_of_lt_of_le Nat.zero_lt_one (hcut_ge1 j))
    calc Real.log (((∏ p ∈ Finset.univ.biUnion Ttuple, p : ℕ) : ℝ))
        ≤ Real.log ((∏ j : Fin J, (multiBrunCut Y z₁ z₀ (j.1 + 1)) ^ (2 * r j + 1) : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast hU_pos) (by exact_mod_cast hprod_U_le)
      _ = ∑ j : Fin J, ((2 * r j + 1 : ℕ) : ℝ) * Real.log (multiBrunCut Y z₁ z₀ (j.1 + 1) : ℝ) := by
          rw [Nat.cast_prod]
          rw [Real.log_prod (fun j _ => by
            rw [Nat.cast_pow]
            exact pow_ne_zero _ (hcut_posR j).ne')]
          refine Finset.sum_congr rfl fun j _ => by
            rw [Nat.cast_pow, Real.log_pow]
      _ ≤ ((6 * (r_top : ℝ) + 19) * z_exp + 21 / 100) * Real.log (N : ℝ) := by
          -- Split `j = 0`, `j = J - 1`, and `1 <= j <= J - 2`.
          have hsplit0 :
              (∑ j : Fin J, ((2 * r j + 1 : ℕ) : ℝ) * Real.log (multiBrunCut Y z₁ z₀ (j.1 + 1) : ℝ)) =
              ((2 * r ⟨0, hJ_pos⟩ + 1 : ℕ) : ℝ) * Real.log (multiBrunCut Y z₁ z₀ 1 : ℝ) +
              ((2 * r ⟨J - 1, by omega⟩ + 1 : ℕ) : ℝ) * Real.log (multiBrunCut Y z₁ z₀ J : ℝ) +
              ∑ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1 ∧ j.1 < J - 1),
                ((2 * r j + 1 : ℕ) : ℝ) * Real.log (multiBrunCut Y z₁ z₀ (j.1 + 1) : ℝ) := by
            have hne0 : (⟨0, hJ_pos⟩ : Fin J) ≠ ⟨J - 1, by omega⟩ := by
              intro h; have := congr_arg Fin.val h; dsimp only at this; omega
            have huniv : (Finset.univ : Finset (Fin J)) =
                insert ⟨0, hJ_pos⟩ (insert ⟨J - 1, by omega⟩
                  (Finset.univ.filter (fun j : Fin J => 0 < j.1 ∧ j.1 < J - 1))) := by
              ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
                Fin.ext_iff, true_iff]
              omega
            have hnot1 : (⟨0, hJ_pos⟩ : Fin J) ∉ insert ⟨J - 1, by omega⟩
                (Finset.univ.filter (fun j : Fin J => 0 < j.1 ∧ j.1 < J - 1)) := by
              simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
                Fin.ext_iff, not_or]; omega
            have hnot2 : (⟨J - 1, by omega⟩ : Fin J) ∉
                Finset.univ.filter (fun j : Fin J => 0 < j.1 ∧ j.1 < J - 1) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
            conv_lhs => rw [huniv]
            rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2]
            have hJeq : (J - 1) + 1 = J := by omega
            rw [hJeq]; ring
          rw [hsplit0]
          -- Term `j = 0`: `<= (21 / 100) * log N`.
          have hterm0 : ((2 * r ⟨0, hJ_pos⟩ + 1 : ℕ) : ℝ) * Real.log (multiBrunCut Y z₁ z₀ 1 : ℝ) ≤
              (21 / 100) * Real.log (N : ℝ) := by
            have hr0_eq : r ⟨0, hJ_pos⟩ = r₀ := by simp [r]
            rw [hr0_eq]
            have hr0_le : (r₀ : ℝ) ≤ 200 * Real.log (Real.log (N : ℝ)) + 1 :=
              (Nat.ceil_lt_add_one (by positivity)).le
            have hcut1_le : Real.log (multiBrunCut Y z₁ z₀ 1 : ℝ) ≤ L1 := by
              have hle : (multiBrunCut Y z₁ z₀ 1 : ℝ) ≤ (z₁ : ℝ) := by
                have h1 : multiBrunCut Y z₁ z₀ 1 ≤ z₁ := by
                  dsimp only [multiBrunCut]
                  simp
                exact_mod_cast h1
              calc Real.log (multiBrunCut Y z₁ z₀ 1 : ℝ)
                  ≤ Real.log (z₁ : ℝ) := Real.log_le_log (hcut_posR ⟨0, hJ_pos⟩) hle
                _ ≤ Real.log (Real.exp L1) :=
                    Real.log_le_log (by exact_mod_cast (show 0 < z₁ by exact lt_of_lt_of_le (by norm_num) hz₁_ge2)) (Nat.floor_le (Real.exp_pos _).le)
                _ = L1 := Real.log_exp L1
            have h2r0_le : ((2 * r₀ + 1 : ℕ) : ℝ) ≤ 405 * Real.log (Real.log (N : ℝ)) := by
              push_cast; linarith
            calc ((2 * r₀ + 1 : ℕ) : ℝ) * Real.log (multiBrunCut Y z₁ z₀ 1 : ℝ)
                ≤ (405 * Real.log (Real.log (N : ℝ))) * L1 :=
                  mul_le_mul h2r0_le hcut1_le (Real.log_nonneg (by
                    exact_mod_cast hcut_ge1 ⟨0, hJ_pos⟩))
                    (by positivity)
              _ = (405 / 2000) * Real.log (N : ℝ) := by dsimp only [L1]; field_simp [hllN_pos.ne']
              _ ≤ (21 / 100) * Real.log (N : ℝ) := by nlinarith
          -- Term `j = J - 1`: `<= (2 * r_top + 1) * z_exp * log N`.
          have hterm_top : ((2 * r ⟨J - 1, by omega⟩ + 1 : ℕ) : ℝ) * Real.log (multiBrunCut Y z₁ z₀ J : ℝ) ≤
              (2 * (r_top : ℝ) + 1) * z_exp * Real.log (N : ℝ) := by
            have hr_top_eq : r ⟨J - 1, by omega⟩ = r_top := by
              dsimp only [r]; simp [show J - 1 ≠ 0 by omega]
            rw [hr_top_eq]
            have hcutJ_le : Real.log (multiBrunCut Y z₁ z₀ J : ℝ) ≤ z_exp * Real.log (N : ℝ) := by
              have hle : (multiBrunCut Y z₁ z₀ J : ℝ) ≤ (z₀ : ℝ) := by
                have hJ1 : J = J_min + 1 := rfl
                rw [hJ1, multiBrunCut]
                exact_mod_cast min_le_left z₀ (z₁ ^ (2 ^ J_min))
              calc Real.log (multiBrunCut Y z₁ z₀ J : ℝ)
                  ≤ Real.log (z₀ : ℝ) := Real.log_le_log (hcut_posR ⟨J - 1, by omega⟩) hle
                _ ≤ Real.log ((N : ℝ) ^ z_exp) := Real.log_le_log (by exact_mod_cast (show 0 < z₀ by omega)) hz₀_hi
                _ = z_exp * Real.log (N : ℝ) := Real.log_rpow hNpos z_exp
            push_cast
            have hnn : (0 : ℝ) ≤ 2 * (r_top : ℝ) + 1 := by positivity
            have := mul_le_mul_of_nonneg_left hcutJ_le hnn
            linarith
          -- Middle terms `1 <= j < J - 1`: `<= (4 * r_top + 18) * z_exp * log N`.
          have hterm_mid :
              ∑ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1 ∧ j.1 < J - 1),
                ((2 * r j + 1 : ℕ) : ℝ) * Real.log (multiBrunCut Y z₁ z₀ (j.1 + 1) : ℝ) ≤
              (4 * (r_top : ℝ) + 18) * z_exp * Real.log (N : ℝ) := by
            have hpt_mid : ∀ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1 ∧ j.1 < J - 1),
                ((2 * r j + 1 : ℕ) : ℝ) * Real.log (multiBrunCut Y z₁ z₀ (j.1 + 1) : ℝ) ≤
                (2 * (r_top : ℝ) + 5 + 4 * ((J - 2 - j.1 : ℕ) : ℝ)) *
                  ((1 : ℝ) / 2) ^ (J - 2 - j.1) * (z_exp * Real.log (N : ℝ)) := by
              intro j hj
              have ⟨hj0, hjhi⟩ := (Finset.mem_filter.mp hj).2
              have hrj : r j = r_top + 2 * (J - 1 - j.1) := by
                dsimp only [r]; simp [show j.1 ≠ 0 by omega]
              have h2rj : ((2 * r j + 1 : ℕ) : ℝ) = 2 * (r_top : ℝ) + 5 + 4 * ((J - 2 - j.1 : ℕ) : ℝ) := by
                rw [hrj, show J - 1 - j.1 = (J - 2 - j.1) + 1 by omega]
                push_cast; ring
              have hlog_cut : Real.log (multiBrunCut Y z₁ z₀ (j.1 + 1) : ℝ) ≤
                  ((1 : ℝ) / 2) ^ (J - 2 - j.1) * (z_exp * Real.log (N : ℝ)) := by
                have hle1 : multiBrunCut Y z₁ z₀ (j.1 + 1) ≤ z₁ ^ (2 ^ j.1) := min_le_right _ _
                have hpow_eq : (z₁ ^ (2 ^ j.1)) ^ (2 ^ (J - 2 - j.1)) = z₁ ^ (2 ^ (J_min - 1)) := by
                  rw [← pow_mul, ← pow_add]
                  congr 2; omega
                have hle_z0 : ((z₁ ^ (2 ^ j.1) : ℕ) : ℝ) ^ (2 ^ (J - 2 - j.1)) ≤ (N : ℝ) ^ z_exp := by
                  have h1 : (z₁ ^ (2 ^ j.1)) ^ (2 ^ (J - 2 - j.1)) ≤ z₀ := by
                    rw [hpow_eq]; exact hJmin_prev.le
                  exact le_trans (by exact_mod_cast h1) hz₀_hi
                have hlog_pow : ((2 ^ (J - 2 - j.1) : ℕ) : ℝ) * Real.log ((z₁ ^ (2 ^ j.1) : ℕ) : ℝ) ≤
                    z_exp * Real.log (N : ℝ) := by
                  have hz1_posR : (0 : ℝ) < (z₁ : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hz₁_ge2)
                  have h1 := Real.log_le_log (by positivity) hle_z0
                  rwa [Real.log_pow, Real.log_rpow hNpos] at h1
                have hlog_le : Real.log (multiBrunCut Y z₁ z₀ (j.1 + 1) : ℝ) ≤
                    Real.log ((z₁ ^ (2 ^ j.1) : ℕ) : ℝ) :=
                  Real.log_le_log (hcut_posR j) (by exact_mod_cast hle1)
                have h2pos : (0 : ℝ) < ((2 ^ (J - 2 - j.1) : ℕ) : ℝ) := by positivity
                have hdiv : Real.log ((z₁ ^ (2 ^ j.1) : ℕ) : ℝ) ≤
                    (z_exp * Real.log (N : ℝ)) / ((2 ^ (J - 2 - j.1) : ℕ) : ℝ) :=
                  (le_div_iff₀' h2pos).mpr hlog_pow
                have hdiv_eq : (z_exp * Real.log (N : ℝ)) / ((2 ^ (J - 2 - j.1) : ℕ) : ℝ) =
                    ((1 : ℝ) / 2) ^ (J - 2 - j.1) * (z_exp * Real.log (N : ℝ)) := by
                  push_cast; rw [one_div, inv_pow, div_eq_inv_mul]
                linarith
              rw [h2rj]
              have := mul_le_mul_of_nonneg_left hlog_cut (show (0 : ℝ) ≤ 2 * (r_top : ℝ) + 5 + 4 * ((J - 2 - j.1 : ℕ) : ℝ) by positivity)
              linarith
            calc ∑ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1 ∧ j.1 < J - 1),
                    ((2 * r j + 1 : ℕ) : ℝ) * Real.log (multiBrunCut Y z₁ z₀ (j.1 + 1) : ℝ)
                ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1 ∧ j.1 < J - 1),
                    (2 * (r_top : ℝ) + 5 + 4 * ((J - 2 - j.1 : ℕ) : ℝ)) *
                      ((1 : ℝ) / 2) ^ (J - 2 - j.1) * (z_exp * Real.log (N : ℝ)) :=
                  Finset.sum_le_sum hpt_mid
              _ = (∑ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1 ∧ j.1 < J - 1),
                    ((2 * (r_top : ℝ) + 5) * ((1 : ℝ) / 2) ^ (J - 2 - j.1) +
                      4 * (((J - 2 - j.1 : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ (J - 2 - j.1)))) *
                    (z_exp * Real.log (N : ℝ)) := by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
              _ ≤ ((2 * (r_top : ℝ) + 5) * 2 + 4 * 2) * (z_exp * Real.log (N : ℝ)) := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  -- Reindex `j ↦ m = J - 2 - j.1` into `Finset.range (J - 1)`.
                  set φ : Fin J → ℕ := fun j => J - 2 - j.1
                  have hinj : Set.InjOn φ ((Finset.univ.filter (fun j : Fin J => 0 < j.1 ∧ j.1 < J - 1) : Finset _) : Set _) := by
                    intro x hx y hy hxy
                    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
                    dsimp only [φ] at hxy
                    exact Fin.ext (by omega)
                  have himg : (Finset.univ.filter (fun j : Fin J => 0 < j.1 ∧ j.1 < J - 1)).image φ ⊆
                      Finset.range (J - 1) := by
                    intro m hm
                    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                    rw [Finset.mem_range]; dsimp only [φ]; omega
                  have hsum_img :
                      ∑ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1 ∧ j.1 < J - 1),
                        ((2 * (r_top : ℝ) + 5) * ((1 : ℝ) / 2) ^ (φ j) + 4 * (((φ j : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ (φ j))) =
                      ∑ m ∈ (Finset.univ.filter (fun j : Fin J => 0 < j.1 ∧ j.1 < J - 1)).image φ,
                        ((2 * (r_top : ℝ) + 5) * ((1 : ℝ) / 2) ^ m + 4 * ((m : ℝ) * ((1 : ℝ) / 2) ^ m)) :=
                    (Finset.sum_image (f := fun (m : ℕ) => (2 * (r_top : ℝ) + 5) * ((1 : ℝ) / 2) ^ m +
                      4 * ((m : ℝ) * ((1 : ℝ) / 2) ^ m)) (g := φ) (fun x hx y hy h => hinj hx hy h)).symm
                  change ∑ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1 ∧ j.1 < J - 1),
                      ((2 * (r_top : ℝ) + 5) * ((1 : ℝ) / 2) ^ (φ j) + 4 * (((φ j : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ (φ j))) ≤ _
                  rw [hsum_img]
                  have hle_rng :
                      ∑ m ∈ (Finset.univ.filter (fun j : Fin J => 0 < j.1 ∧ j.1 < J - 1)).image φ,
                        ((2 * (r_top : ℝ) + 5) * ((1 : ℝ) / 2) ^ m + 4 * ((m : ℝ) * ((1 : ℝ) / 2) ^ m)) ≤
                      ∑ m ∈ Finset.range (J - 1),
                        ((2 * (r_top : ℝ) + 5) * ((1 : ℝ) / 2) ^ m + 4 * ((m : ℝ) * ((1 : ℝ) / 2) ^ m)) :=
                    Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
                  have h1 := sum_inv_two_pow_le_two (J - 1)
                  have h2 := sum_nat_mul_inv_two_pow_le_two (J - 1)
                  have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * (r_top : ℝ) + 5 by positivity)
                  have h4 : 4 * ∑ m ∈ Finset.range (J - 1), (m : ℝ) * ((1 : ℝ) / 2) ^ m ≤ 4 * 2 :=
                    mul_le_mul_of_nonneg_left h2 (by norm_num)
                  calc ∑ m ∈ (Finset.univ.filter (fun j : Fin J => 0 < j.1 ∧ j.1 < J - 1)).image φ,
                          ((2 * (r_top : ℝ) + 5) * ((1 : ℝ) / 2) ^ m + 4 * ((m : ℝ) * ((1 : ℝ) / 2) ^ m))
                      ≤ ∑ m ∈ Finset.range (J - 1),
                          ((2 * (r_top : ℝ) + 5) * ((1 : ℝ) / 2) ^ m + 4 * ((m : ℝ) * ((1 : ℝ) / 2) ^ m)) := hle_rng
                    _ = (2 * (r_top : ℝ) + 5) * (∑ m ∈ Finset.range (J - 1), ((1 : ℝ) / 2) ^ m) +
                        4 * (∑ m ∈ Finset.range (J - 1), (m : ℝ) * ((1 : ℝ) / 2) ^ m) := by
                          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
                    _ ≤ (2 * (r_top : ℝ) + 5) * 2 + 4 * 2 := add_le_add h3 h4
              _ = (4 * (r_top : ℝ) + 18) * z_exp * Real.log (N : ℝ) := by ring
          linarith
  -- Combine `d <= N ^ D_exp`, `∏ U`, and `hprim_le`.
  have hU_rpow : ((∏ p ∈ Finset.univ.biUnion Ttuple, p : ℕ) : ℝ) ≤
      (N : ℝ) ^ ((6 * (r_top : ℝ) + 19) * z_exp + 21 / 100) := by
    have hU_pos : (0 : ℝ) < ((∏ p ∈ Finset.univ.biUnion Ttuple, p : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos fun p hp => by
        obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
        exact (hS_pr j p (Finset.mem_powerset.mp (Finset.mem_filter.mp (hT j)).1 hpj)).pos
    rw [← Real.exp_log hU_pos, Real.rpow_def_of_pos hNpos]
    exact Real.exp_le_exp.mpr (by linarith)
  have hd_le : (d : ℝ) ≤ (N : ℝ) ^ D_exp := (hDset d hd).2.1
  rw [Nat.cast_mul, Nat.cast_mul]
  calc (d : ℝ) * ((∏ p ∈ Finset.univ.biUnion Ttuple, p : ℕ) : ℝ) * (primorial Y : ℝ)
      ≤ (N : ℝ) ^ D_exp * (N : ℝ) ^ ((6 * (r_top : ℝ) + 19) * z_exp + 21 / 100) *
          (N : ℝ) ^ ((1 : ℝ) / 25) := by
        gcongr
    _ = (N : ℝ) ^ (D_exp + ((6 * (r_top : ℝ) + 19) * z_exp + 21 / 100) + 1 / 25) := by
        rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    _ ≤ (N : ℝ) ^ (2 - η) :=
        Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)

set_option maxHeartbeats 800000 in
private lemma multi_brun_tail_bound
    {C_eu z_exp : ℝ} (hCeu_pos : 0 < C_eu) (hz_exp : 0 < z_exp) (hz_exp_le2 : z_exp ≤ 2)
    {Y N z₀ r_top J_min : ℕ} (hY : 24 ≤ Y) (hr_top : 120 ≤ r_top)
    (hNpos : (0 : ℝ) < (N : ℝ))
    (hN_exp20 : Real.exp (Real.exp 20) ≤ (N : ℝ))
    (hlogN_ge_exp20 : Real.exp 20 ≤ Real.log (N : ℝ))
    (hlogN_pos : 0 < Real.log (N : ℝ))
    (hllN_ge20 : 20 ≤ Real.log (Real.log (N : ℝ)))
    (_hllN_pos : 0 < Real.log (Real.log (N : ℝ)))
    (hYz₀ : Y + 2 ≤ z₀)
    (hz₀_hi : (z₀ : ℝ) ≤ (N : ℝ) ^ z_exp)
    (hL1_ge : 20 * max (Real.log ((Y + 2 : ℕ) : ℝ)) 4 ≤ Real.log (N : ℝ) / (2000 * Real.log (Real.log (N : ℝ))))
    (hYz₁ : Y + 1 ≤ ⌊Real.exp (Real.log (N : ℝ) / (2000 * Real.log (Real.log (N : ℝ))))⌋₊)
    (hz₁_ge2 : 2 ≤ ⌊Real.exp (Real.log (N : ℝ) / (2000 * Real.log (Real.log (N : ℝ))))⌋₊)
    (hz₁_lt_z₀ : ⌊Real.exp (Real.log (N : ℝ) / (2000 * Real.log (Real.log (N : ℝ))))⌋₊ < z₀)
    (hz₁_ge_exp4 : Real.exp 4 ≤ (⌊Real.exp (Real.log (N : ℝ) / (2000 * Real.log (Real.log (N : ℝ))))⌋₊ : ℝ))
    (hz₁_leN : (⌊Real.exp (Real.log (N : ℝ) / (2000 * Real.log (Real.log (N : ℝ))))⌋₊ : ℝ) ≤ (N : ℝ))
    (hJmin_pos : 1 ≤ J_min)
    (hJmin_cov : z₀ ≤ ⌊Real.exp (Real.log (N : ℝ) / (2000 * Real.log (Real.log (N : ℝ))))⌋₊ ^ (2 ^ J_min))
    (hJmin_prev : ⌊Real.exp (Real.log (N : ℝ) / (2000 * Real.log (Real.log (N : ℝ))))⌋₊ ^ (2 ^ (J_min - 1)) < z₀)
    (h2pow_J_le : ((2 ^ J_min : ℕ) : ℝ) ≤ Real.log (N : ℝ))
    (hlogN_tail : (1 / (((120 : ℝ) / (2 * (r_top : ℝ))) ^ (2 * r_top) * min C_eu 1)) ^ ((1 : ℝ) / 100) ≤ Real.log (N : ℝ)) :
    let L1 : ℝ := Real.log (N : ℝ) / (2000 * Real.log (Real.log (N : ℝ)))
    let z₁ : ℕ := ⌊Real.exp L1⌋₊
    let r₀ : ℕ := ⌈200 * Real.log (Real.log (N : ℝ))⌉₊
    let J : ℕ := J_min + 1
    let S : Fin J → Finset ℕ := fun j => multiBrunSet Y z₁ z₀ j.1
    let r : Fin J → ℕ := fun j => if j.1 = 0 then r₀ else r_top + 2 * (J - 1 - j.1)
    let tail_val : ℝ := 100 * Real.exp 120 * ((120 : ℝ) / (2 * (r_top : ℝ))) ^ (2 * r_top)
    ∀ (g : ℕ → ℝ),
      (∀ p, p.Prime → Y < p → 0 ≤ g p) →
      (∀ p, p.Prime → Y < p → g p ≤ 4 / (p : ℝ)) →
      (∀ {z' : ℕ}, Y + 2 ≤ z' →
        (∏ p ∈ primeSet Y, (1 - typeIDensity p)) *
          (∏ p ∈ (Finset.Ico (Y + 1) z').filter Nat.Prime, (1 - g p)) ≤
          C_eu / Real.log ((z' - 1 : ℕ) : ℝ)) →
      let a : Fin J → ℝ := fun j => ∏ p ∈ S j, (1 - g p)
      let eps : Fin J → ℝ := fun j =>
        (∑ p ∈ S j, g p) ^ (2 * r j + 1) / (((2 * r j + 1).factorial : ℕ) : ℝ) *
          Real.exp (∑ p ∈ S j, g p)
      (∑ j : Fin J, eps j / a j) ≤ 1 / 2 ∧
      (∏ p ∈ primeSet Y, (1 - typeIDensity p)) *
        max (2 * (∏ j : Fin J, a j) * (∑ j : Fin J, eps j / a j))
          (eps ⟨0, Nat.succ_pos J_min⟩ + ∑ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1),
            (∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), a i) *
              (2 * (∑ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), eps i / a i) + 2 * eps j)) ≤
        (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) * tail_val := by
  intro L1 z₁ r₀ J S r tail_val
  set tail0 : ℝ := ((120 : ℝ) / (2 * (r_top : ℝ))) ^ (2 * r_top)
  have htail0_pos : 0 < tail0 := by
    have : (0 : ℝ) < (r_top : ℝ) := by exact_mod_cast (show 0 < r_top by omega)
    positivity
  have hJ_pos : 0 < J := Nat.succ_pos J_min
  have hJ_ge2 : 2 ≤ J := by omega
  have hdisj : Pairwise fun i j => Disjoint (S i) (S j) :=
    multiBrunSet_pairwise_disjoint hYz₁ (by omega) (by omega) J
  set P := (Finset.Ico (Y + 1) z₀).filter Nat.Prime
  have hz₁_ge2' : 2 ≤ z₁ := hz₁_ge2
  have hS_biUnion : Finset.univ.biUnion S = P :=
    multiBrunSet_biUnion_eq (by omega) hYz₁ (by omega) (by omega) (by simpa [J] using hJmin_cov)
  intro g hg0 hg4 hg_eu a eps
  have hS_gtY : ∀ j : Fin J, ∀ p ∈ S j, Y < p := fun j p hp => by
    have hIco := (Finset.mem_filter.mp hp).1
    have h0 : Y + 1 ≤ multiBrunCut Y z₁ z₀ j.1 :=
      multiBrunCut_mono hYz₁ (show Y + 1 ≤ z₀ by omega) (by omega) (Nat.zero_le j.1)
    have h1 : multiBrunCut Y z₁ z₀ j.1 ≤ p := (Finset.mem_Ico.mp hIco).1
    omega
  have hg1 : ∀ j, ∀ p ∈ S j, g p ≤ 1 / 2 := fun j p hp => by
    have hpr := (Finset.mem_filter.mp hp).2
    have hp_gt : Y < p := hS_gtY j p hp
    have hp25 : (25 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 25 ≤ p by omega)
    calc g p ≤ 4 / (p : ℝ) := hg4 p hpr hp_gt
      _ ≤ 4 / 25 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp25
      _ ≤ 1 / 2 := by norm_num
  have ha_pos : ∀ j : Fin J, 0 < a j := fun j =>
    Finset.prod_pos fun p hp => by linarith [hg1 j p hp]
  have heps_nn : ∀ j : Fin J, 0 ≤ eps j := fun j => by
    dsimp only [eps]
    have : 0 ≤ ∑ p ∈ S j, g p := Finset.sum_nonneg fun p hp =>
      hg0 p (Finset.mem_filter.mp hp).2 (hS_gtY j p hp)
    positivity
  -- Bound `eps 0` and `eps 0 / a 0` via `(log N) ^ (-200)`.
  have hG0_le : ∑ p ∈ S ⟨0, hJ_pos⟩, g p ≤ 32 * Real.log (Real.log (N : ℝ)) :=
    sum_density_multiBrunSet_zero_le hY hz₁_leN
      (le_trans (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by norm_num))) hN_exp20) hg4
  have hG0_nn : 0 ≤ ∑ p ∈ S ⟨0, hJ_pos⟩, g p := Finset.sum_nonneg fun p hp => by
    have ⟨hIco, hpr⟩ := Finset.mem_filter.mp hp
    exact hg0 p hpr (by have := (Finset.mem_Ico.mp hIco).1; dsimp only [multiBrunCut] at this; omega)
  -- `hlogN_tail` is passed as a hypothesis.
  have hlogN_inv100 : (Real.log (N : ℝ)) ^ (-(100 : ℝ)) ≤ tail0 * min C_eu 1 := by
    have hpos_rhs : 0 < tail0 * min C_eu 1 := mul_pos htail0_pos (lt_min hCeu_pos (by norm_num))
    have h1 : (1 / (tail0 * min C_eu 1)) ≤ (Real.log (N : ℝ)) ^ (100 : ℝ) := by
      calc 1 / (tail0 * min C_eu 1)
          = ((1 / (tail0 * min C_eu 1)) ^ ((1 : ℝ) / 100)) ^ (100 : ℝ) := by
            rw [← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (Real.log (N : ℝ)) ^ (100 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hlogN_tail (by norm_num)
    rw [one_div] at h1
    rw [Real.rpow_neg hlogN_pos.le]
    rw [inv_le_comm₀ (by positivity) hpos_rhs]
    exact h1
  have heps0_le : eps ⟨0, hJ_pos⟩ ≤ (Real.log (N : ℝ)) ^ (-(200 : ℝ)) := by
    dsimp only [eps]
    have hr0_eq : r ⟨0, hJ_pos⟩ = r₀ := by simp [r]
    rw [hr0_eq]
    have hm_ge : 400 * Real.log (Real.log (N : ℝ)) ≤ ((2 * r₀ + 1 : ℕ) : ℝ) := by
      have h1 : 200 * Real.log (Real.log (N : ℝ)) ≤ (r₀ : ℝ) := Nat.le_ceil _
      push_cast; linarith
    have hbase : 3 * (∑ p ∈ S ⟨0, hJ_pos⟩, g p) / ((2 * r₀ + 1 : ℕ) : ℝ) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hpow_le : (∑ p ∈ S ⟨0, hJ_pos⟩, g p) ^ (2 * r₀ + 1) / (((2 * r₀ + 1).factorial : ℕ) : ℝ) ≤
        ((1 : ℝ) / 4) ^ (2 * r₀ + 1) := by
      refine le_trans (mb_pow_div_factorial_le hG0_nn (by omega)) ?_
      exact pow_le_pow_left₀ (by positivity) hbase _
    have h4_le : ((1 : ℝ) / 4) ^ (2 * r₀ + 1) ≤ Real.exp (-(400 * Real.log (Real.log (N : ℝ)))) := by
      have h14 : (1 : ℝ) / 4 ≤ Real.exp (-1) := by
        rw [Real.exp_neg, inv_eq_one_div]
        refine one_div_le_one_div_of_le (Real.exp_pos 1) ?_
        linarith [Real.exp_one_lt_d9]
      calc ((1 : ℝ) / 4) ^ (2 * r₀ + 1)
          ≤ (Real.exp (-1)) ^ (2 * r₀ + 1) := pow_le_pow_left₀ (by positivity) h14 _
        _ = Real.exp (-((2 * r₀ + 1 : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-(400 * Real.log (Real.log (N : ℝ)))) := Real.exp_le_exp.mpr (by linarith)
    calc (∑ p ∈ S ⟨0, hJ_pos⟩, g p) ^ (2 * r₀ + 1) / (((2 * r₀ + 1).factorial : ℕ) : ℝ) *
            Real.exp (∑ p ∈ S ⟨0, hJ_pos⟩, g p)
        ≤ Real.exp (-(400 * Real.log (Real.log (N : ℝ)))) *
            Real.exp (32 * Real.log (Real.log (N : ℝ))) :=
          mul_le_mul (le_trans hpow_le h4_le) (Real.exp_le_exp.mpr hG0_le)
            (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (-(368 * Real.log (Real.log (N : ℝ)))) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(200 * Real.log (Real.log (N : ℝ)))) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.log (N : ℝ)) ^ (-(200 : ℝ)) := by
          rw [Real.rpow_def_of_pos hlogN_pos]; congr 1; ring
  have ha0_ge : (Real.log (N : ℝ)) ^ (-(64 : ℝ)) ≤ a ⟨0, hJ_pos⟩ := by
    have h1 := mb_prod_one_sub_ge_exp_neg_two_sum
      (fun p hp => by
        have ⟨hIco, hpr⟩ := Finset.mem_filter.mp hp
        exact hg0 p hpr (by have := (Finset.mem_Ico.mp hIco).1; dsimp only [multiBrunCut] at this; omega))
      (hg1 ⟨0, hJ_pos⟩)
    calc (Real.log (N : ℝ)) ^ (-(64 : ℝ))
        = Real.exp (-64 * Real.log (Real.log (N : ℝ))) := by
          rw [Real.rpow_def_of_pos hlogN_pos]; congr 1; ring
      _ ≤ Real.exp (-2 * ∑ p ∈ S ⟨0, hJ_pos⟩, g p) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ a ⟨0, hJ_pos⟩ := h1
  have heps0_div_le : eps ⟨0, hJ_pos⟩ / a ⟨0, hJ_pos⟩ ≤ (Real.log (N : ℝ)) ^ (-(136 : ℝ)) := by
    calc eps ⟨0, hJ_pos⟩ / a ⟨0, hJ_pos⟩
        ≤ (Real.log (N : ℝ)) ^ (-(200 : ℝ)) / (Real.log (N : ℝ)) ^ (-(64 : ℝ)) :=
          div_le_div₀ (by positivity) heps0_le (by positivity) ha0_ge
      _ = (Real.log (N : ℝ)) ^ (-(136 : ℝ)) := by
          rw [← Real.rpow_sub hlogN_pos]; norm_num
  -- Bound `eps j` and `eps j / a j` for `j >= 1`.
  have heps_j_le : ∀ j : Fin J, 0 < j.1 →
      eps j ≤ tail0 * Real.exp 40 * ((1 : ℝ) / 16) ^ (J - 1 - j.1) ∧
      eps j / a j ≤ tail0 * Real.exp 120 * ((1 : ℝ) / 16) ^ (J - 1 - j.1) := by
    intro j hj
    have hGj_le : ∑ p ∈ S j, g p ≤ 40 := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show j.1 ≠ 0 by omega)
      change ∑ p ∈ multiBrunSet Y z₁ z₀ j.1, g p ≤ 40
      rw [hm]
      exact sum_density_multiBrunSet_succ_le hz₁_ge_exp4 hg0 hg4 hYz₁
    have hGj_nn : 0 ≤ ∑ p ∈ S j, g p := Finset.sum_nonneg fun p hp =>
      hg0 p (Finset.mem_filter.mp hp).2 (hS_gtY j p hp)
    have hrj : r j = r_top + 2 * (J - 1 - j.1) := by
      dsimp only [r]; simp [show j.1 ≠ 0 by omega]
    set k : ℕ := J - 1 - j.1
    have hm_eq : 2 * r j + 1 = 2 * r_top + 4 * k + 1 := by rw [hrj]; omega
    have hbase_le : 3 * (∑ p ∈ S j, g p) / ((2 * r j + 1 : ℕ) : ℝ) ≤ (120 : ℝ) / (2 * (r_top : ℝ)) := by
      have hm_ge : 2 * (r_top : ℝ) ≤ ((2 * r j + 1 : ℕ) : ℝ) := by
        rw [hm_eq]; push_cast; linarith
      have hr_pos : (0 : ℝ) < (r_top : ℝ) := by exact_mod_cast (show 0 < r_top by omega)
      calc 3 * (∑ p ∈ S j, g p) / ((2 * r j + 1 : ℕ) : ℝ)
          ≤ 120 / ((2 * r j + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ ≤ 120 / (2 * (r_top : ℝ)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hm_ge
    have hbase_half : (120 : ℝ) / (2 * (r_top : ℝ)) ≤ 1 / 2 := by
      have hr : (120 : ℝ) ≤ (r_top : ℝ) := by exact_mod_cast hr_top
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hpow_split : ((120 : ℝ) / (2 * (r_top : ℝ))) ^ (2 * r j + 1) ≤ tail0 * ((1 : ℝ) / 16) ^ k := by
      rw [hm_eq, pow_add, pow_add, pow_one]
      have h1 : ((120 : ℝ) / (2 * (r_top : ℝ))) ^ (4 * k) ≤ ((1 : ℝ) / 16) ^ k := by
        calc ((120 : ℝ) / (2 * (r_top : ℝ))) ^ (4 * k)
            ≤ ((1 : ℝ) / 2) ^ (4 * k) := pow_le_pow_left₀ (by positivity) hbase_half _
          _ = (((1 : ℝ) / 2) ^ 4) ^ k := by rw [pow_mul]
          _ = ((1 : ℝ) / 16) ^ k := by norm_num
      have h2 : ((120 : ℝ) / (2 * (r_top : ℝ))) ≤ 1 := by linarith
      have hnn : 0 ≤ tail0 * ((1 : ℝ) / 16) ^ k := by positivity
      calc tail0 * ((120 : ℝ) / (2 * (r_top : ℝ))) ^ (4 * k) * ((120 : ℝ) / (2 * (r_top : ℝ)))
          ≤ tail0 * ((1 : ℝ) / 16) ^ k * 1 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left h1 htail0_pos.le) h2 (by positivity) hnn
        _ = tail0 * ((1 : ℝ) / 16) ^ k := by ring
    have heps_bd : eps j ≤ tail0 * Real.exp 40 * ((1 : ℝ) / 16) ^ k := by
      dsimp only [eps]
      have h1 := mb_pow_div_factorial_le hGj_nn (show 1 ≤ 2 * r j + 1 by omega)
      have h2 := pow_le_pow_left₀ (by positivity) hbase_le (2 * r j + 1)
      have h3 := Real.exp_le_exp.mpr hGj_le
      calc (∑ p ∈ S j, g p) ^ (2 * r j + 1) / (((2 * r j + 1).factorial : ℕ) : ℝ) *
              Real.exp (∑ p ∈ S j, g p)
          ≤ (tail0 * ((1 : ℝ) / 16) ^ k) * Real.exp 40 :=
            mul_le_mul (le_trans h1 (le_trans h2 hpow_split)) h3 (Real.exp_pos _).le (by positivity)
        _ = tail0 * Real.exp 40 * ((1 : ℝ) / 16) ^ k := by ring
    have haj_ge : Real.exp (-80) ≤ a j := by
      have h1 : Real.exp (-2 * ∑ p ∈ S j, g p) ≤ a j := mb_prod_one_sub_ge_exp_neg_two_sum
        (fun p hp => hg0 p (Finset.mem_filter.mp hp).2 (hS_gtY j p hp))
        (hg1 j)
      exact le_trans (Real.exp_le_exp.mpr (by linarith [hGj_le])) h1
    refine ⟨heps_bd, ?_⟩
    calc eps j / a j
        ≤ (tail0 * Real.exp 40 * ((1 : ℝ) / 16) ^ k) / Real.exp (-80) :=
          div_le_div₀ (by positivity) heps_bd (Real.exp_pos _) haj_ge
      _ = tail0 * Real.exp 120 * ((1 : ℝ) / 16) ^ k := by
          rw [Real.exp_neg, div_inv_eq_mul,
            show tail0 * Real.exp 40 * ((1 : ℝ) / 16) ^ k * Real.exp 80 =
              tail0 * (Real.exp 40 * Real.exp 80) * ((1 : ℝ) / 16) ^ k by ring,
            ← Real.exp_add]
          norm_num
  -- Sum of `eps j / a j` over all `j : Fin J`.
  have hsum_gt0 :
      ∑ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1), eps j / a j ≤
      2 * tail0 * Real.exp 120 := by
    have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1), eps j / a j ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1),
          tail0 * Real.exp 120 * ((1 : ℝ) / 16) ^ (J - 1 - j.1) :=
      Finset.sum_le_sum fun j hj => (heps_j_le j (Finset.mem_filter.mp hj).2).2
    set φ : Fin J → ℕ := fun j => J - 1 - j.1
    have hinj : Set.InjOn φ ((Finset.univ.filter (fun j : Fin J => 0 < j.1) : Finset _) : Set _) := by
      intro x hx y hy hxy
      dsimp only [φ] at hxy
      exact Fin.ext (by omega)
    have himg : (Finset.univ.filter (fun j : Fin J => 0 < j.1)).image φ ⊆ Finset.range J := by
      intro k hk; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
      rw [Finset.mem_range]; dsimp only [φ]; omega
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1), eps j / a j
        ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1),
            tail0 * Real.exp 120 * ((1 : ℝ) / 16) ^ (φ j) := h1
      _ = ∑ k ∈ (Finset.univ.filter (fun j : Fin J => 0 < j.1)).image φ,
            tail0 * Real.exp 120 * ((1 : ℝ) / 16) ^ k :=
          (Finset.sum_image (f := fun k => tail0 * Real.exp 120 * ((1 : ℝ) / 16) ^ k)
            (g := φ) (fun x hx y hy h => hinj hx hy h)).symm
      _ ≤ ∑ k ∈ Finset.range J, tail0 * Real.exp 120 * ((1 : ℝ) / 16) ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
      _ = tail0 * Real.exp 120 * ∑ k ∈ Finset.range J, ((1 : ℝ) / 16) ^ k := by rw [← Finset.mul_sum]
      _ ≤ tail0 * Real.exp 120 * ∑ k ∈ Finset.range J, ((1 : ℝ) / 2) ^ k := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
          exact pow_le_pow_left₀ (by positivity) (by norm_num) k
      _ ≤ tail0 * Real.exp 120 * 2 := mul_le_mul_of_nonneg_left (sum_inv_two_pow_le_two J) (by positivity)
      _ = 2 * tail0 * Real.exp 120 := by ring
  have hsum_all_le : ∑ j : Fin J, eps j / a j ≤ 3 * tail0 * Real.exp 120 := by
    have hsplit : (∑ j : Fin J, eps j / a j) =
        eps ⟨0, hJ_pos⟩ / a ⟨0, hJ_pos⟩ +
        ∑ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1), eps j / a j := by
      have huniv : (Finset.univ : Finset (Fin J)) =
          insert ⟨0, hJ_pos⟩ (Finset.univ.filter (fun j : Fin J => 0 < j.1)) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
          Fin.ext_iff, true_iff]; omega
      have hnot : (⟨0, hJ_pos⟩ : Fin J) ∉ Finset.univ.filter (fun j : Fin J => 0 < j.1) := by simp
      conv_lhs => rw [huniv]
      rw [Finset.sum_insert hnot]
    rw [hsplit]
    have h0_le : eps ⟨0, hJ_pos⟩ / a ⟨0, hJ_pos⟩ ≤ tail0 := by
      have hlogN_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) :=
        le_trans (Real.one_le_exp (by norm_num)) hlogN_ge_exp20
      have h1 : (Real.log (N : ℝ)) ^ (-(136 : ℝ)) ≤ (Real.log (N : ℝ)) ^ (-(100 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hlogN_ge1 (by norm_num)
      have h2 : tail0 * min C_eu 1 ≤ tail0 := by
        have : min C_eu 1 ≤ 1 := min_le_right _ _
        nlinarith
      linarith
    have hexp1 : (1 : ℝ) ≤ Real.exp 120 := Real.one_le_exp (by norm_num)
    nlinarith
  have htail0_exp120 : tail0 * Real.exp 120 ≤ 1 / 10 := by
    have hr : (120 : ℝ) ≤ (r_top : ℝ) := by exact_mod_cast hr_top
    have hbase_half : (120 : ℝ) / (2 * (r_top : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have ht_le : tail0 ≤ ((1 : ℝ) / 2) ^ 240 := by
      calc tail0 ≤ ((1 : ℝ) / 2) ^ (2 * r_top) := pow_le_pow_left₀ (by positivity) hbase_half _
        _ ≤ ((1 : ℝ) / 2) ^ 240 := pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    -- `(1 / 2) ^ 240 * exp 120 = (exp 1 / 4) ^ 120 <= (3 / 4) ^ 120 <= 1 / 10`!
    have hhalf240 : ((1 : ℝ) / 2) ^ 240 * Real.exp 120 ≤ 1 / 10 := by
      have he3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      have h34 : (Real.exp 1 / 4) ^ 120 ≤ (3 / 4 : ℝ) ^ 120 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 120
      have h34_small : (3 / 4 : ℝ) ^ 120 ≤ 1 / 10 := by
        calc (3 / 4 : ℝ) ^ 120 ≤ (3 / 4 : ℝ) ^ 9 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
          _ ≤ 1 / 10 := by norm_num
      have heq : ((1 : ℝ) / 2) ^ 240 * Real.exp 120 = (Real.exp 1 / 4) ^ 120 := by
        rw [show (120 : ℝ) = ((120 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul,
            show (240 : ℕ) = 2 * 120 by norm_num, pow_mul, ← mul_pow]
        congr 1; ring
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right ht_le (Real.exp_pos 120).le) hhalf240
  refine ⟨by linarith, ?_⟩
  -- Now bound the `max` term times `∏_{p <= Y} (1 - typeIDensity p)`.
  have hYprod_nn : 0 ≤ ∏ p ∈ primeSet Y, (1 - typeIDensity p) :=
    Finset.prod_nonneg fun p hp => (one_sub_typeIDensity_pos (Finset.mem_filter.mp hp).2).le
  have hYprod_le1 : ∏ p ∈ primeSet Y, (1 - typeIDensity p) ≤ 1 := by
    calc ∏ p ∈ primeSet Y, (1 - typeIDensity p)
        ≤ ∏ _p ∈ primeSet Y, (1 : ℝ) := by
          gcongr with p hp
          · exact fun p hp => (one_sub_typeIDensity_pos (Finset.mem_filter.mp hp).2).le
          · linarith [typeIDensity_nonneg p]
      _ = 1 := by simp
  have hlogz0_pos : 0 < Real.log ((z₀ - 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < z₀ - 1 by omega))
  have hprod_all_eq : ∏ j : Fin J, a j = ∏ p ∈ P, (1 - g p) := by
    dsimp only [a]
    rw [← Finset.prod_biUnion (fun i _ j _ hij => hdisj hij), hS_biUnion]
  -- Branch 1 of `max`: `2 * (∏ a) * (∑ eps/a)`.
  have hbr1 : (∏ p ∈ primeSet Y, (1 - typeIDensity p)) *
      (2 * (∏ j : Fin J, a j) * (∑ j : Fin J, eps j / a j)) ≤
      (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) * tail_val := by
    rw [hprod_all_eq]
    have h1 := hg_eu hYz₀
    have h2 : (∏ p ∈ primeSet Y, (1 - typeIDensity p)) * (∏ p ∈ P, (1 - g p)) *
          (2 * ∑ j : Fin J, eps j / a j) ≤
        (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) * (6 * tail0 * Real.exp 120) :=
      mul_le_mul h1 (by linarith)
        (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => div_nonneg (heps_nn j) (ha_pos j).le))
        (div_nonneg hCeu_pos.le hlogz0_pos.le)
    have h3 : 6 * tail0 * Real.exp 120 ≤ tail_val := by
      dsimp only [tail_val]
      have hpos_te : 0 ≤ tail0 * Real.exp 120 := mul_nonneg htail0_pos.le (Real.exp_pos 120).le
      linarith [show 6 * tail0 * Real.exp 120 = 6 * (tail0 * Real.exp 120) by ring,
        show 100 * Real.exp 120 * tail0 = 100 * (tail0 * Real.exp 120) by ring]
    calc (∏ p ∈ primeSet Y, (1 - typeIDensity p)) *
            (2 * (∏ p ∈ P, (1 - g p)) * (∑ j : Fin J, eps j / a j))
        = (∏ p ∈ primeSet Y, (1 - typeIDensity p)) * (∏ p ∈ P, (1 - g p)) *
            (2 * ∑ j : Fin J, eps j / a j) := by ring
      _ ≤ (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) * (6 * tail0 * Real.exp 120) := h2
      _ ≤ (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) * tail_val :=
          mul_le_mul_of_nonneg_left h3 (div_nonneg hCeu_pos.le hlogz0_pos.le)
  -- Branch 2 of `max`: lower-bound telescoping sum.
  have hbr2 : (∏ p ∈ primeSet Y, (1 - typeIDensity p)) *
      (eps ⟨0, hJ_pos⟩ + ∑ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1),
        (∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), a i) *
          (2 * (∑ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), eps i / a i) + 2 * eps j)) ≤
      (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) * tail_val := by
    rw [mul_add, Finset.mul_sum]
    -- Bound `j = 0` term `<= (C_eu / log (z₀ - 1)) * tail0`.
    have hbr2_0 : (∏ p ∈ primeSet Y, (1 - typeIDensity p)) * eps ⟨0, hJ_pos⟩ ≤
        (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) * tail0 := by
      have hlogz0_le : Real.log ((z₀ - 1 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
        -- `hz_exp_le2 : z_exp ≤ 2` is already in context.
        calc Real.log ((z₀ - 1 : ℕ) : ℝ) ≤ Real.log (z₀ : ℝ) :=
              Real.log_le_log (by exact_mod_cast (show 0 < z₀ - 1 by omega)) (by exact_mod_cast Nat.sub_le z₀ 1)
          _ ≤ Real.log ((N : ℝ) ^ z_exp) := Real.log_le_log (by exact_mod_cast (show 0 < z₀ by omega)) hz₀_hi
          _ = z_exp * Real.log (N : ℝ) := Real.log_rpow hNpos z_exp
          _ ≤ 2 * Real.log (N : ℝ) := mul_le_mul_of_nonneg_right hz_exp_le2 hlogN_pos.le
      have heps0_small : eps ⟨0, hJ_pos⟩ ≤ (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) * tail0 := by
        have h1 : (Real.log (N : ℝ)) ^ (-(200 : ℝ)) ≤ (Real.log (N : ℝ)) ^ (-(100 : ℝ)) / (2 * Real.log (N : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          have h2le : 2 ≤ (Real.log (N : ℝ)) ^ (99 : ℝ) := by
            have h10 : (2 : ℝ) ≤ Real.log (N : ℝ) := by linarith [Real.add_one_le_exp (20 : ℝ)]
            calc (2 : ℝ) = 2 ^ (1 : ℝ) := by norm_num
              _ ≤ (Real.log (N : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) h10 (by norm_num)
              _ ≤ (Real.log (N : ℝ)) ^ (99 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          calc (Real.log (N : ℝ)) ^ (-(200 : ℝ)) * (2 * Real.log (N : ℝ))
              = 2 * ((Real.log (N : ℝ)) ^ (-(200 : ℝ)) * (Real.log (N : ℝ)) ^ (1 : ℝ)) := by
                  rw [Real.rpow_one]; ring
            _ = 2 * (Real.log (N : ℝ)) ^ (-(199 : ℝ)) := by
                  rw [← Real.rpow_add hlogN_pos]; norm_num
            _ ≤ (Real.log (N : ℝ)) ^ (99 : ℝ) * (Real.log (N : ℝ)) ^ (-(199 : ℝ)) :=
                  mul_le_mul_of_nonneg_right h2le (by positivity)
            _ = (Real.log (N : ℝ)) ^ (-(100 : ℝ)) := by
                  rw [← Real.rpow_add hlogN_pos]; norm_num
        have h2 : (Real.log (N : ℝ)) ^ (-(100 : ℝ)) / (2 * Real.log (N : ℝ)) ≤
            (C_eu * tail0) / Real.log ((z₀ - 1 : ℕ) : ℝ) := by
          have hmin : tail0 * min C_eu 1 ≤ C_eu * tail0 := by
            have hle := mul_le_mul_of_nonneg_left (min_le_left C_eu 1) htail0_pos.le
            linarith
          calc (Real.log (N : ℝ)) ^ (-(100 : ℝ)) / (2 * Real.log (N : ℝ))
              ≤ (C_eu * tail0) / (2 * Real.log (N : ℝ)) :=
                div_le_div_of_nonneg_right (le_trans hlogN_inv100 hmin) (by positivity)
            _ ≤ (C_eu * tail0) / Real.log ((z₀ - 1 : ℕ) : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) hlogz0_pos hlogz0_le
        linarith [show (C_eu * tail0) / Real.log ((z₀ - 1 : ℕ) : ℝ) =
          (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) * tail0 by ring]
      calc (∏ p ∈ primeSet Y, (1 - typeIDensity p)) * eps ⟨0, hJ_pos⟩
          ≤ 1 * eps ⟨0, hJ_pos⟩ := mul_le_mul_of_nonneg_right hYprod_le1 (heps_nn _)
        _ = eps ⟨0, hJ_pos⟩ := one_mul _
        _ ≤ (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) * tail0 := heps0_small
    -- Bound each `j > 0` term in Branch 2.
    have hbr2_j : ∀ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1),
        (∏ p ∈ primeSet Y, (1 - typeIDensity p)) *
          ((∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), a i) *
            (2 * (∑ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), eps i / a i) + 2 * eps j)) ≤
        (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) * (40 * tail0 * Real.exp 120) * ((1 : ℝ) / 8) ^ (J - 1 - j.1) := by
      intro j hj
      have hj0 : 0 < j.1 := (Finset.mem_filter.mp hj).2
      set k : ℕ := J - 1 - j.1
      set zj : ℕ := multiBrunCut Y z₁ z₀ j.1
      have hzj_eq : zj = z₁ ^ (2 ^ (j.1 - 1)) := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show j.1 ≠ 0 by omega)
        dsimp only [zj]; rw [hm]
        simp only [multiBrunCut]
        have hlt : z₁ ^ (2 ^ m) < z₀ := by
          have hm_le : m ≤ J_min - 1 := by omega
          calc z₁ ^ (2 ^ m) ≤ z₁ ^ (2 ^ (J_min - 1)) :=
                Nat.pow_le_pow_right (by omega : 1 ≤ z₁) (Nat.pow_le_pow_right (by norm_num) hm_le)
            _ < z₀ := hJmin_prev
        exact min_eq_right hlt.le
      have hYzj : Y + 2 ≤ zj := by
        have hz1_ge : z₁ ≤ zj := by
          rw [hzj_eq]; exact Nat.le_self_pow (pow_ne_zero _ (by norm_num)) z₁
        have h1 : Real.log ((Y + 2 : ℕ) : ℝ) + 2 ≤ L1 := by
          have := le_max_left (Real.log ((Y + 2 : ℕ) : ℝ)) 4
          have := le_max_right (Real.log ((Y + 2 : ℕ) : ℝ)) 4
          linarith
        have h2 : ((Y + 2 : ℕ) : ℝ) + 1 ≤ Real.exp L1 := by
          have he2 : (2 : ℝ) ≤ Real.exp 2 := by
            linarith [Real.add_one_le_exp (2 : ℝ)]
          have hYp : (1 : ℝ) ≤ ((Y + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ Y + 2 by omega)
          calc ((Y + 2 : ℕ) : ℝ) + 1 ≤ ((Y + 2 : ℕ) : ℝ) * 2 := by linarith
            _ ≤ ((Y + 2 : ℕ) : ℝ) * Real.exp 2 := mul_le_mul_of_nonneg_left he2 (by positivity)
            _ = Real.exp (Real.log ((Y + 2 : ℕ) : ℝ) + 2) := by
                rw [Real.exp_add, Real.exp_log (by positivity)]
            _ ≤ Real.exp L1 := Real.exp_le_exp.mpr h1
        have hfl : Real.exp L1 - 1 ≤ (z₁ : ℝ) := by linarith [Nat.lt_floor_add_one (Real.exp L1)]
        have h3 : ((Y + 2 : ℕ) : ℝ) ≤ (z₁ : ℝ) := by linarith
        have h4 : Y + 2 ≤ z₁ := by exact_mod_cast h3
        omega
      -- Prefix product `∏_{i < j} a i = ∏_{p in (Y, zj)} (1 - g p)`.
      have hpref_biUnion :
          (Finset.univ.filter (fun i : Fin J => i.1 < j.1)).biUnion S =
            (Finset.Ico (Y + 1) zj).filter Nat.Prime := by
        have hmono := multiBrunCut_mono hYz₁ (show Y + 1 ≤ z₀ by omega) (by omega)
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, S,
          multiBrunSet, Finset.mem_Ico]
        constructor
        · rintro ⟨i, hij, ⟨hlo, hhi⟩, hpr⟩
          have h0 : Y + 1 ≤ multiBrunCut Y z₁ z₀ i.1 := hmono (Nat.zero_le i.1)
          have h1 : multiBrunCut Y z₁ z₀ (i.1 + 1) ≤ zj := hmono (show i.1 + 1 ≤ j.1 by omega)
          exact ⟨⟨le_trans h0 hlo, lt_of_lt_of_le hhi h1⟩, hpr⟩
        · rintro ⟨⟨hlo, hhi⟩, hpr⟩
          have hex : ∃ t : ℕ, p < multiBrunCut Y z₁ z₀ t := ⟨j.1, hhi⟩
          set t := Nat.find hex
          have ht_lt : p < multiBrunCut Y z₁ z₀ t := Nat.find_spec hex
          have ht_pos : 0 < t := by
            by_contra h0; have ht0 : t = 0 := by omega
            rw [ht0, multiBrunCut] at ht_lt; omega
          have ht_le : t ≤ j.1 := Nat.find_min' hex hhi
          have hprev : ¬ p < multiBrunCut Y z₁ z₀ (t - 1) := Nat.find_min hex (by omega)
          refine ⟨⟨t - 1, by omega⟩, by dsimp only; omega, ⟨⟨le_of_not_gt hprev, ?_⟩, hpr⟩⟩
          simpa [show t - 1 + 1 = t by omega] using ht_lt
      have hpref_le : (∏ p ∈ primeSet Y, (1 - typeIDensity p)) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), a i) ≤
          4 * ((2 : ℝ) ^ k) * (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) := by
        have hprod_eq : (∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), a i) =
            ∏ p ∈ (Finset.Ico (Y + 1) zj).filter Nat.Prime, (1 - g p) := by
          dsimp only [a]
          rw [← Finset.prod_biUnion (fun i _ i' _ hne => hdisj hne), hpref_biUnion]
        rw [hprod_eq]
        have heu := hg_eu hYzj
        -- Compare `log (zj - 1)` with `log (z₀ - 1)`: `zj ^ (2 ^ (k + 1)) >= z₀`.
        have hpow_ge : z₀ ≤ zj ^ (2 ^ (k + 1)) := by
          rw [hzj_eq, ← pow_mul, ← pow_add]
          have hexp_eq : (j.1 - 1) + (k + 1) = J_min := by omega
          rw [hexp_eq]; exact hJmin_cov
        have hlog_zj_ge : Real.log ((z₀ - 1 : ℕ) : ℝ) ≤ (4 * (2 : ℝ) ^ k) * Real.log ((zj - 1 : ℕ) : ℝ) := by
          have hzj_ge4 : 4 ≤ zj := by omega
          have hzj_sub : Real.log (zj : ℝ) ≤ 2 * Real.log ((zj - 1 : ℕ) : ℝ) := by
            have hsq : (zj : ℝ) ≤ ((zj - 1 : ℕ) : ℝ) ^ 2 := by
              have hnat : zj ≤ (zj - 1) ^ 2 := by
                have h1 : 3 ≤ zj - 1 := by omega
                have h2 : 3 * (zj - 1) ≤ (zj - 1) * (zj - 1) := Nat.mul_le_mul_right _ h1
                rw [sq]; omega
              exact_mod_cast hnat
            calc Real.log (zj : ℝ) ≤ Real.log (((zj - 1 : ℕ) : ℝ) ^ 2) :=
                  Real.log_le_log (by exact_mod_cast (show 0 < zj by omega)) hsq
              _ = 2 * Real.log ((zj - 1 : ℕ) : ℝ) := by rw [Real.log_pow]; ring
          have hlog_pow : Real.log (z₀ : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) * Real.log (zj : ℝ) := by
            have h1 := Real.log_le_log (by exact_mod_cast (show 0 < z₀ by omega))
              (show (z₀ : ℝ) ≤ ((zj ^ (2 ^ (k + 1)) : ℕ) : ℝ) by exact_mod_cast hpow_ge)
            rwa [Nat.cast_pow, Real.log_pow] at h1
          have hlog_sub : Real.log ((z₀ - 1 : ℕ) : ℝ) ≤ Real.log (z₀ : ℝ) :=
            Real.log_le_log (by exact_mod_cast (show 0 < z₀ - 1 by omega))
              (by exact_mod_cast Nat.sub_le z₀ 1)
          have h2k : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ k := by
            rw [pow_succ]; push_cast; ring
          rw [h2k] at hlog_pow
          calc Real.log ((z₀ - 1 : ℕ) : ℝ)
              ≤ (2 * (2 : ℝ) ^ k) * Real.log (zj : ℝ) := le_trans hlog_sub hlog_pow
            _ ≤ (2 * (2 : ℝ) ^ k) * (2 * Real.log ((zj - 1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hzj_sub (by positivity)
            _ = (4 * (2 : ℝ) ^ k) * Real.log ((zj - 1 : ℕ) : ℝ) := by ring
        have hlog_zj_pos : 0 < Real.log ((zj - 1 : ℕ) : ℝ) :=
          Real.log_pos (by exact_mod_cast (show 1 < zj - 1 by omega))
        have hdiv_le : C_eu / Real.log ((zj - 1 : ℕ) : ℝ) ≤
            4 * ((2 : ℝ) ^ k) * (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) := by
          rw [mul_div_assoc', div_le_div_iff₀ hlog_zj_pos hlogz0_pos]
          have := mul_le_mul_of_nonneg_left hlog_zj_ge hCeu_pos.le
          linarith
        exact le_trans heu hdiv_le
      -- Bound `2 * (∑_{i < j} eps i / a i) + 2 * eps j <= 10 * tail0 * exp 120 * (1 / 16) ^ k`.
      have htail_lt :
          2 * (∑ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), eps i / a i) + 2 * eps j ≤
          10 * tail0 * Real.exp 120 * ((1 : ℝ) / 16) ^ k := by
        have hsplit_lt :
            (∑ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), eps i / a i) =
            eps ⟨0, hJ_pos⟩ / a ⟨0, hJ_pos⟩ +
            ∑ i ∈ Finset.univ.filter (fun i : Fin J => 0 < i.1 ∧ i.1 < j.1), eps i / a i := by
          have hset : Finset.univ.filter (fun i : Fin J => i.1 < j.1) =
              insert ⟨0, hJ_pos⟩ (Finset.univ.filter (fun i : Fin J => 0 < i.1 ∧ i.1 < j.1)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]; omega
          have hnot : (⟨0, hJ_pos⟩ : Fin J) ∉ Finset.univ.filter (fun i : Fin J => 0 < i.1 ∧ i.1 < j.1) := by
            simp
          rw [hset, Finset.sum_insert hnot]
        have hmid_sum :
            ∑ i ∈ Finset.univ.filter (fun i : Fin J => 0 < i.1 ∧ i.1 < j.1), eps i / a i ≤
            2 * tail0 * Real.exp 120 * ((1 : ℝ) / 16) ^ k := by
          have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin J => 0 < i.1 ∧ i.1 < j.1), eps i / a i ≤
              ∑ i ∈ Finset.univ.filter (fun i : Fin J => 0 < i.1 ∧ i.1 < j.1),
                tail0 * Real.exp 120 * ((1 : ℝ) / 16) ^ k * ((1 : ℝ) / 2) ^ (j.1 - i.1) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have ⟨hi0, hij⟩ := (Finset.mem_filter.mp hi).2
            have hle := (heps_j_le i hi0).2
            have hexp_eq : J - 1 - i.1 = k + (j.1 - i.1) := by omega
            rw [hexp_eq, pow_add] at hle
            have h16_2 : ((1 : ℝ) / 16) ^ (j.1 - i.1) ≤ ((1 : ℝ) / 2) ^ (j.1 - i.1) :=
              pow_le_pow_left₀ (by positivity) (by norm_num) _
            calc eps i / a i
                ≤ tail0 * Real.exp 120 * (((1 : ℝ) / 16) ^ k * ((1 : ℝ) / 16) ^ (j.1 - i.1)) := hle
              _ = tail0 * Real.exp 120 * ((1 : ℝ) / 16) ^ k * ((1 : ℝ) / 16) ^ (j.1 - i.1) := by ring
              _ ≤ tail0 * Real.exp 120 * ((1 : ℝ) / 16) ^ k * ((1 : ℝ) / 2) ^ (j.1 - i.1) :=
                  mul_le_mul_of_nonneg_left h16_2 (by positivity)
          set ψ : Fin J → ℕ := fun i => j.1 - i.1
          have hinj : Set.InjOn ψ ((Finset.univ.filter (fun i : Fin J => 0 < i.1 ∧ i.1 < j.1) : Finset _) : Set _) := by
            intro x hx y hy hxy
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
            dsimp only [ψ] at hxy
            exact Fin.ext (by omega)
          have himg : (Finset.univ.filter (fun i : Fin J => 0 < i.1 ∧ i.1 < j.1)).image ψ ⊆ Finset.range J := by
            intro m hm; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
            rw [Finset.mem_range]; dsimp only [ψ]; omega
          calc ∑ i ∈ Finset.univ.filter (fun i : Fin J => 0 < i.1 ∧ i.1 < j.1), eps i / a i
              ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin J => 0 < i.1 ∧ i.1 < j.1),
                  tail0 * Real.exp 120 * ((1 : ℝ) / 16) ^ k * ((1 : ℝ) / 2) ^ (ψ i) := h1
            _ = ∑ m ∈ (Finset.univ.filter (fun i : Fin J => 0 < i.1 ∧ i.1 < j.1)).image ψ,
                  tail0 * Real.exp 120 * ((1 : ℝ) / 16) ^ k * ((1 : ℝ) / 2) ^ m :=
                (Finset.sum_image (f := fun (m : ℕ) =>
                  tail0 * Real.exp 120 * ((1 : ℝ) / 16) ^ k * ((1 : ℝ) / 2) ^ m)
                  (g := ψ) (fun x hx y hy h => hinj hx hy h)).symm
            _ ≤ ∑ m ∈ Finset.range J, tail0 * Real.exp 120 * ((1 : ℝ) / 16) ^ k * ((1 : ℝ) / 2) ^ m :=
                Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
            _ = tail0 * Real.exp 120 * ((1 : ℝ) / 16) ^ k * ∑ m ∈ Finset.range J, ((1 : ℝ) / 2) ^ m := by
                rw [← Finset.mul_sum]
            _ ≤ tail0 * Real.exp 120 * ((1 : ℝ) / 16) ^ k * 2 :=
                mul_le_mul_of_nonneg_left (sum_inv_two_pow_le_two J) (by positivity)
            _ = 2 * tail0 * Real.exp 120 * ((1 : ℝ) / 16) ^ k := by ring
        -- Also `eps 0 / a 0 <= tail0 * (1 / 16) ^ k` since `16 ^ k <= (2 ^ (J - 1)) ^ 4 <= (log N) ^ 4`!
        have heps0_k : eps ⟨0, hJ_pos⟩ / a ⟨0, hJ_pos⟩ ≤ tail0 * ((1 : ℝ) / 16) ^ k := by
          have h16k_le : ((16 : ℝ) ^ k) ≤ (Real.log (N : ℝ)) ^ (4 : ℝ) := by
            have hk_le : k ≤ J - 1 := by omega
            calc (16 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 4 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
              _ ≤ (((2 ^ (J - 1) : ℕ) : ℝ)) ^ 4 := by
                  gcongr
                  exact_mod_cast Nat.pow_le_pow_right (by norm_num) hk_le
              _ ≤ (Real.log (N : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) h2pow_J_le 4
              _ = (Real.log (N : ℝ)) ^ (4 : ℝ) := by norm_cast
          have hlogN_ge1' : (1 : ℝ) ≤ Real.log (N : ℝ) :=
            le_trans (Real.one_le_exp (by norm_num)) hlogN_ge_exp20
          have h1 : (Real.log (N : ℝ)) ^ (-(136 : ℝ)) * (16 : ℝ) ^ k ≤ (Real.log (N : ℝ)) ^ (-(100 : ℝ)) := by
            calc (Real.log (N : ℝ)) ^ (-(136 : ℝ)) * (16 : ℝ) ^ k
                ≤ (Real.log (N : ℝ)) ^ (-(136 : ℝ)) * (Real.log (N : ℝ)) ^ (4 : ℝ) :=
                  mul_le_mul_of_nonneg_left h16k_le (by positivity)
              _ = (Real.log (N : ℝ)) ^ (-(132 : ℝ)) := by rw [← Real.rpow_add hlogN_pos]; norm_num
              _ ≤ (Real.log (N : ℝ)) ^ (-(100 : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le hlogN_ge1' (by norm_num)
          have h2 : (Real.log (N : ℝ)) ^ (-(100 : ℝ)) ≤ tail0 := by
            have hle1 : tail0 * min C_eu 1 ≤ tail0 * 1 :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) htail0_pos.le
            linarith
          have h3 : (Real.log (N : ℝ)) ^ (-(136 : ℝ)) ≤ tail0 * ((1 : ℝ) / 16) ^ k := by
            rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
            linarith
          exact le_trans heps0_div_le h3
        have hepsj_bd := (heps_j_le j hj0).1
        have hexp40_120 : Real.exp 40 ≤ Real.exp 120 := Real.exp_le_exp.mpr (by norm_num)
        have hexp1_120 : (1 : ℝ) ≤ Real.exp 120 := Real.one_le_exp (by norm_num)
        rw [hsplit_lt]
        have hterm_epsj : eps j ≤ tail0 * Real.exp 120 * ((1 : ℝ) / 16) ^ k :=
          le_trans hepsj_bd (by
            have := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp40_120 htail0_pos.le)
              (show (0 : ℝ) ≤ ((1 : ℝ) / 16) ^ k by positivity)
            exact this)
        have hterm_0 : eps ⟨0, hJ_pos⟩ / a ⟨0, hJ_pos⟩ ≤ tail0 * Real.exp 120 * ((1 : ℝ) / 16) ^ k :=
          le_trans heps0_k (by
            have := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp1_120 htail0_pos.le)
              (show (0 : ℝ) ≤ ((1 : ℝ) / 16) ^ k by positivity)
            linarith)
        have hsum_pos' : ∑ i ∈ Finset.univ.filter (fun i : Fin J => 0 < i.1 ∧ i.1 < j.1), eps i / a i ≤
            2 * (tail0 * Real.exp 120 * ((1 : ℝ) / 16) ^ k) := by
          have : 2 * tail0 * Real.exp 120 * ((1 : ℝ) / 16) ^ k =
              2 * (tail0 * Real.exp 120 * ((1 : ℝ) / 16) ^ k) := by ring
          linarith
        calc 2 * (eps ⟨0, hJ_pos⟩ / a ⟨0, hJ_pos⟩ +
                ∑ i ∈ Finset.univ.filter (fun i : Fin J => 0 < i.1 ∧ i.1 < j.1), eps i / a i) + 2 * eps j
            ≤ 2 * (tail0 * Real.exp 120 * ((1 : ℝ) / 16) ^ k +
                2 * (tail0 * Real.exp 120 * ((1 : ℝ) / 16) ^ k)) +
              2 * (tail0 * Real.exp 120 * ((1 : ℝ) / 16) ^ k) := by
                gcongr
          _ = 8 * (tail0 * Real.exp 120 * ((1 : ℝ) / 16) ^ k) := by ring
          _ ≤ 10 * tail0 * Real.exp 120 * ((1 : ℝ) / 16) ^ k := by
                have hfac : 0 ≤ tail0 * Real.exp 120 * ((1 : ℝ) / 16) ^ k := by positivity
                have : 10 * tail0 * Real.exp 120 * ((1 : ℝ) / 16) ^ k =
                    10 * (tail0 * Real.exp 120 * ((1 : ℝ) / 16) ^ k) := by ring
                linarith
      have hpref_nn : 0 ≤ (∏ p ∈ primeSet Y, (1 - typeIDensity p)) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), a i) :=
        mul_nonneg hYprod_nn (Finset.prod_nonneg fun i _ => (ha_pos i).le)
      have htail_nn : 0 ≤ 2 * (∑ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), eps i / a i) + 2 * eps j := by
        have h1 : 0 ≤ 2 * (∑ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), eps i / a i) :=
          mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => div_nonneg (heps_nn i) (ha_pos i).le)
        have h2 : 0 ≤ 2 * eps j := mul_nonneg (by norm_num) (heps_nn j)
        linarith
      calc (∏ p ∈ primeSet Y, (1 - typeIDensity p)) *
              ((∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), a i) *
                (2 * (∑ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), eps i / a i) + 2 * eps j))
          = ((∏ p ∈ primeSet Y, (1 - typeIDensity p)) *
              (∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), a i)) *
              (2 * (∑ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), eps i / a i) + 2 * eps j) := by ring
        _ ≤ (4 * ((2 : ℝ) ^ k) * (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ))) *
              (10 * tail0 * Real.exp 120 * ((1 : ℝ) / 16) ^ k) :=
            mul_le_mul hpref_le htail_lt htail_nn (by positivity)
        _ = (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) * (40 * tail0 * Real.exp 120) *
              ((2 : ℝ) ^ k * ((1 : ℝ) / 16) ^ k) := by ring
        _ = (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) * (40 * tail0 * Real.exp 120) * ((1 : ℝ) / 8) ^ k := by
            rw [← mul_pow]; congr 1; norm_num
    -- Sum `hbr2_j` over `j > 0` via `sum_inv_eight_pow_le_two`.
    set φ : Fin J → ℕ := fun j => J - 1 - j.1
    have hinj : Set.InjOn φ ((Finset.univ.filter (fun j : Fin J => 0 < j.1) : Finset _) : Set _) := by
      intro x _ y _ hxy; dsimp only [φ] at hxy; exact Fin.ext (by omega)
    have himg : (Finset.univ.filter (fun j : Fin J => 0 < j.1)).image φ ⊆ Finset.range J := by
      intro k hk; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
      rw [Finset.mem_range]; dsimp only [φ]; omega
    have hsum_br2 :
        ∑ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1),
          (∏ p ∈ primeSet Y, (1 - typeIDensity p)) *
            ((∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), a i) *
              (2 * (∑ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), eps i / a i) + 2 * eps j)) ≤
        (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) * (80 * tail0 * Real.exp 120) := by
      calc ∑ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1),
              (∏ p ∈ primeSet Y, (1 - typeIDensity p)) *
                ((∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), a i) *
                  (2 * (∑ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), eps i / a i) + 2 * eps j))
          ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1),
              (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) * (40 * tail0 * Real.exp 120) * ((1 : ℝ) / 8) ^ (φ j) :=
            Finset.sum_le_sum hbr2_j
        _ = ∑ k ∈ (Finset.univ.filter (fun j : Fin J => 0 < j.1)).image φ,
              (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) * (40 * tail0 * Real.exp 120) * ((1 : ℝ) / 8) ^ k :=
            (Finset.sum_image (f := fun (k : ℕ) =>
              (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) * (40 * tail0 * Real.exp 120) * ((1 : ℝ) / 8) ^ k)
              (g := φ) (fun x hx y hy h => hinj hx hy h)).symm
        _ ≤ ∑ k ∈ Finset.range J,
              (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) * (40 * tail0 * Real.exp 120) * ((1 : ℝ) / 8) ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
        _ = (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) * (40 * tail0 * Real.exp 120) *
              ∑ k ∈ Finset.range J, ((1 : ℝ) / 8) ^ k := by rw [← Finset.mul_sum]
        _ ≤ (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) * (40 * tail0 * Real.exp 120) * 2 :=
            mul_le_mul_of_nonneg_left (sum_inv_eight_pow_le_two J) (by positivity)
        _ = (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) * (80 * tail0 * Real.exp 120) := by ring
    have hexp1 : (1 : ℝ) ≤ Real.exp 120 := Real.one_le_exp (by norm_num)
    have htot : (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) * tail0 +
        (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) * (80 * tail0 * Real.exp 120) ≤
        (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) * tail_val := by
      have hfac : 0 ≤ (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) * tail0 := by positivity
      have h1 : (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) * tail0 * (1 + 80 * Real.exp 120) ≤
          (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) * tail0 * (100 * Real.exp 120) :=
        mul_le_mul_of_nonneg_left (by linarith) hfac
      dsimp only [tail_val]
      linarith
    linarith
  rw [mul_max_of_nonneg _ _ hYprod_nn]
  exact max_le hbr1 hbr2

set_option maxHeartbeats 1600000 in
/-- Unified multi-interval Brun-Hooley bound for `aIdealWeight N Y` and `bIdealWeight N Y`
    with sifting parameter `z₀ <= N ^ z_exp`, top truncation `r_top >= 120`, and divisor
    range `d <= N ^ D_exp` satisfying `D_exp + (6 * r_top + 19) * z_exp + 1 / 4 <= 2 - η`. -/
theorem multi_brun_sifted_master
    {C_eu : ℝ} (hCeu_pos : 0 < C_eu)
    (hCeu : ∀ {Y' z' : ℕ}, 24 ≤ Y' → Y' + 2 ≤ z' →
      (∏ p ∈ primeSet Y', (1 - typeIDensity p)) *
        (∏ p ∈ (Finset.Ico (Y' + 1) z').filter Nat.Prime, (1 - typeIDensity p)) ≤
        C_eu / Real.log ((z' - 1 : ℕ) : ℝ) ∧
      (∏ p ∈ primeSet Y', (1 - typeIDensity p)) *
        (∏ p ∈ (Finset.Ico (Y' + 1) z').filter Nat.Prime, (1 - idealTypeIDensity p)) ≤
        C_eu / Real.log ((z' - 1 : ℕ) : ℝ))
    {Y : ℕ} (hY : 24 ≤ Y)
    {z_exp D_exp η : ℝ} (hz_exp : 0 < z_exp) (hD_exp : 0 < D_exp)
    (hη0 : 0 < η) (hη1 : η < 1)
    {r_top : ℕ} (hr_top : 120 ≤ r_top)
    (hlevel : D_exp + (6 * (r_top : ℝ) + 19) * z_exp + 1 / 4 ≤ 2 - η) :
    ∃ (C_rem θ : ℝ) (N₀ : ℕ), 0 < C_rem ∧ 0 < θ ∧ 16 ≤ N₀ ∧
      ∀ (N z₀ : ℕ), N₀ ≤ N →
        (N : ℝ) ^ (z_exp / 2) ≤ (z₀ : ℝ) → (z₀ : ℝ) ≤ (N : ℝ) ^ z_exp →
        ∀ (Dset : Finset ℕ),
          (∀ d ∈ Dset, 1 ≤ d ∧ (d : ℝ) ≤ (N : ℝ) ^ D_exp ∧ Squarefree d ∧
            Nat.Coprime d (primorial Y) ∧
            ∀ p ∈ (Finset.Ico (Y + 1) z₀).filter Nat.Prime, ¬ p ∣ d) →
          let P := (Finset.Ico (Y + 1) z₀).filter Nat.Prime
          let M0 := coprimeLatticeDensity 1 * (N : ℝ) ^ 2 *
            (∏ p ∈ primeSet Y, (1 - typeIDensity p))
          let tail_val : ℝ :=
            100 * Real.exp 120 * ((120 : ℝ) / (2 * (r_top : ℝ))) ^ (2 * r_top)
          (∑ d ∈ Dset,
            |harmanSiftSum (3 * N ^ 3 / d) (fun m => aIdealWeight N Y (d * m)) z₀ -
              M0 * typeIDensity d * (∏ p ∈ P, (1 - typeIDensity p))|) ≤
            coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) *
              tail_val * (∑ d ∈ Dset, typeIDensity d) +
            C_rem * (N : ℝ) ^ (2 - θ) ∧
          (∑ d ∈ Dset,
            |harmanSiftSum (3 * N ^ 3 / d) (fun m => bIdealWeight N Y (d * m)) z₀ -
              M0 * idealTypeIDensityMul d * (∏ p ∈ P, (1 - idealTypeIDensity p))|) ≤
            coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) *
              tail_val * (∑ d ∈ Dset, idealTypeIDensityMul d) +
            C_rem * (N : ℝ) ^ (2 - θ) := by
  obtain ⟨Ca, θa, hCa_pos, hθa_pos, hCa⟩ := sum_abs_typeI_aIdealWeight_power_saving Y hη0 hη1
  obtain ⟨Cb, hCb_pos, hCb⟩ := sum_abs_typeI_bIdealWeight_le Y
  set θ₀ : ℝ := min θa (η / 2)
  have hθ₀_pos : 0 < θ₀ := lt_min hθa_pos (by positivity)
  set θ : ℝ := θ₀ / 2
  have hθ_pos : 0 < θ := by positivity
  -- Choose `N₀` large enough for all asymptotic inequalities.
  have hlim_log : Tendsto (fun N : ℕ => (Real.log (N : ℝ) + 1) / (N : ℝ) ^ θ) atTop (nhds 0) := by
    simpa using tendsto_log_add_one_pow_div_rpow_zero hθ_pos 1
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlim_log) 1 (by norm_num)
  have hlim_z1 : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact h1.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hlim_z1) (1 / (40000 * (max (Real.log ((Y + 2 : ℕ) : ℝ)) 4))) (by
    have : 0 < max (Real.log ((Y + 2 : ℕ) : ℝ)) 4 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    positivity)
  have hprim_pos : 1 ≤ primorial Y :=
    prod_primes_pos (fun p hp => (Finset.mem_filter.mp hp).2)
  set tail0 : ℝ := ((120 : ℝ) / (2 * (r_top : ℝ))) ^ (2 * r_top)
  have htail0_pos : 0 < tail0 := by
    have : (0 : ℝ) < (r_top : ℝ) := by exact_mod_cast (show 0 < r_top by omega)
    positivity
  set N₃ : ℕ := max (⌈((primorial Y : ℝ) * 16) ^ (25 : ℝ)⌉₊)
    (max (⌈Real.exp (Real.exp (max 20 (10 / z_exp)))⌉₊)
      (max (⌈Real.exp (max (100 / z_exp) (2 * Real.log ((Y + 2 : ℕ) : ℝ) / z_exp))⌉₊)
        (max (⌈Real.exp ((1 / (tail0 * min C_eu 1)) ^ ((1 : ℝ) / 100))⌉₊)
          (max (Y + 100) 16))))
  set N₀ : ℕ := max (max N₁ N₂) N₃
  refine ⟨4 * (Ca + Cb), θ, N₀, by positivity, hθ_pos, ?_, ?_⟩
  · exact le_trans (le_max_right _ 16) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
  intro N z₀ hN hz₀_lo hz₀_hi Dset hDset P M0 tail_val
  have hN16 : 16 ≤ N := le_trans (le_max_right _ 16) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) hN)))))
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hN_exp_max : Real.exp (Real.exp (max 20 (10 / z_exp))) ≤ (N : ℝ) := by
    have h1 := Nat.le_ceil (Real.exp (Real.exp (max 20 (10 / z_exp))))
    have h2 : ⌈Real.exp (Real.exp (max 20 (10 / z_exp)))⌉₊ ≤ N :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
    exact le_trans h1 (by exact_mod_cast h2)
  have hN_exp20 : Real.exp (Real.exp 20) ≤ (N : ℝ) :=
    le_trans (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (le_max_left _ _))) hN_exp_max
  have hlogN_ge_exp_max : Real.exp (max 20 (10 / z_exp)) ≤ Real.log (N : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hN_exp_max; rwa [Real.log_exp] at this
  have hlogN_ge_exp20 : Real.exp 20 ≤ Real.log (N : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hN_exp20; rwa [Real.log_exp] at this
  have hllN_ge_max : max 20 (10 / z_exp) ≤ Real.log (Real.log (N : ℝ)) := by
    have := Real.log_le_log (Real.exp_pos _) hlogN_ge_exp_max; rwa [Real.log_exp] at this
  have hllN_ge20 : 20 ≤ Real.log (Real.log (N : ℝ)) := le_trans (le_max_left _ _) hllN_ge_max
  have hllN_ge_zexp : 10 / z_exp ≤ Real.log (Real.log (N : ℝ)) := le_trans (le_max_right _ _) hllN_ge_max
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (Real.exp_pos 20) hlogN_ge_exp20
  have hllN_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  -- Define `z₁ = floor(exp(log N / (2000 * log log N)))` and `r₀ = ceil(200 * log log N)`.
  set L1 : ℝ := Real.log (N : ℝ) / (2000 * Real.log (Real.log (N : ℝ)))
  set z₁ : ℕ := ⌊Real.exp L1⌋₊
  set r₀ : ℕ := ⌈200 * Real.log (Real.log (N : ℝ))⌉₊
  have hL1_ge : 20 * max (Real.log ((Y + 2 : ℕ) : ℝ)) 4 ≤ L1 := by
    have h2 := hN₂ N (le_trans (le_max_right N₁ N₂) (le_trans (le_max_left _ _) hN))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hllN_pos.le hlogN_pos.le)] at h2
    have hM_pos : 0 < max (Real.log ((Y + 2 : ℕ) : ℝ)) 4 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    rw [div_lt_div_iff₀ hlogN_pos (by positivity)] at h2
    dsimp only [L1]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hL1_ge80 : 80 ≤ L1 := by
    have : 4 ≤ max (Real.log ((Y + 2 : ℕ) : ℝ)) 4 := le_max_right _ _
    linarith
  have hz₁_ge_exp4 : Real.exp 4 ≤ (z₁ : ℝ) := by
    have h1 : Real.exp 80 ≤ Real.exp L1 := Real.exp_le_exp.mpr hL1_ge80
    have hfl : Real.exp L1 - 1 ≤ (z₁ : ℝ) := by linarith [Nat.lt_floor_add_one (Real.exp L1)]
    have hdiff : Real.exp 4 + 1 ≤ Real.exp 80 := by
      have he4 : Real.exp 4 ≤ Real.exp 79 := Real.exp_le_exp.mpr (by norm_num)
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hmul : Real.exp 80 = Real.exp 79 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h79 : (2 : ℝ) ≤ Real.exp 79 := le_trans he1 (Real.exp_le_exp.mpr (by norm_num))
      nlinarith
    linarith
  have hYz₁ : Y + 1 ≤ z₁ := by
    have h1 : Real.log ((Y + 2 : ℕ) : ℝ) ≤ max (Real.log ((Y + 2 : ℕ) : ℝ)) 4 := le_max_left _ _
    have h2 : Real.log ((Y + 2 : ℕ) : ℝ) + 1 ≤ L1 := by linarith
    have h3 : ((Y + 2 : ℕ) : ℝ) ≤ Real.exp L1 := by
      calc ((Y + 2 : ℕ) : ℝ) = Real.exp (Real.log ((Y + 2 : ℕ) : ℝ)) :=
            (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp L1 := Real.exp_le_exp.mpr (by linarith)
    have hfl : Real.exp L1 - 1 ≤ (z₁ : ℝ) := by linarith [Nat.lt_floor_add_one (Real.exp L1)]
    have h4 : ((Y + 1 : ℕ) : ℝ) ≤ (z₁ : ℝ) := by push_cast at h3 ⊢; linarith
    exact_mod_cast h4
  have hz₁_leN : (z₁ : ℝ) ≤ (N : ℝ) := by
    calc (z₁ : ℝ) ≤ Real.exp L1 := Nat.floor_le (Real.exp_pos _).le
      _ ≤ Real.exp (Real.log (N : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          dsimp only [L1]
          rw [div_le_iff₀ (by positivity)]
          nlinarith
      _ = (N : ℝ) := Real.exp_log hNpos
  have hN_zexp_log : max (100 / z_exp) (2 * Real.log ((Y + 2 : ℕ) : ℝ) / z_exp) ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp (max (100 / z_exp) (2 * Real.log ((Y + 2 : ℕ) : ℝ) / z_exp)) ≤ (N : ℝ) := by
      have hceil := Nat.le_ceil (Real.exp (max (100 / z_exp) (2 * Real.log ((Y + 2 : ℕ) : ℝ) / z_exp)))
      have h2 : ⌈Real.exp (max (100 / z_exp) (2 * Real.log ((Y + 2 : ℕ) : ℝ) / z_exp))⌉₊ ≤ N :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)))
      exact le_trans hceil (by exact_mod_cast h2)
    have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
  have hz₀_ge_exp50 : Real.exp 50 ≤ (z₀ : ℝ) := by
    have hlog_ge : 100 / z_exp ≤ Real.log (N : ℝ) := le_trans (le_max_left _ _) hN_zexp_log
    calc Real.exp 50 = Real.exp ((100 / z_exp) * (z_exp / 2)) := by
            congr 1; field_simp [hz_exp.ne']; ring
      _ ≤ Real.exp (Real.log (N : ℝ) * (z_exp / 2)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlog_ge (by positivity))
      _ = (N : ℝ) ^ (z_exp / 2) := (Real.rpow_def_of_pos hNpos _).symm
      _ ≤ (z₀ : ℝ) := hz₀_lo
  have hYz₀ : Y + 2 ≤ z₀ := by
    have hlog_ge : 2 * Real.log ((Y + 2 : ℕ) : ℝ) / z_exp ≤ Real.log (N : ℝ) :=
      le_trans (le_max_right _ _) hN_zexp_log
    have h1 : ((Y + 2 : ℕ) : ℝ) ≤ (z₀ : ℝ) := by
      calc ((Y + 2 : ℕ) : ℝ) = Real.exp (Real.log ((Y + 2 : ℕ) : ℝ)) :=
            (Real.exp_log (by positivity)).symm
        _ = Real.exp ((2 * Real.log ((Y + 2 : ℕ) : ℝ) / z_exp) * (z_exp / 2)) := by
            congr 1; field_simp [hz_exp.ne']
        _ ≤ Real.exp (Real.log (N : ℝ) * (z_exp / 2)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlog_ge (by positivity))
        _ = (N : ℝ) ^ (z_exp / 2) := (Real.rpow_def_of_pos hNpos _).symm
        _ ≤ (z₀ : ℝ) := hz₀_lo
    exact_mod_cast h1
  have hz₁_lt_z₀ : z₁ < z₀ := by
    have hL1_lt : L1 < Real.log (N : ℝ) * (z_exp / 2) := by
      dsimp only [L1]
      rw [div_lt_iff₀ (by positivity)]
      have hmul : 10 ≤ z_exp * Real.log (Real.log (N : ℝ)) := by
        have := (div_le_iff₀ hz_exp).mp hllN_ge_zexp; linarith
      nlinarith
    have h1 : (z₁ : ℝ) < (z₀ : ℝ) := by
      calc (z₁ : ℝ) ≤ Real.exp L1 := Nat.floor_le (Real.exp_pos _).le
        _ < Real.exp (Real.log (N : ℝ) * (z_exp / 2)) := Real.exp_lt_exp.mpr hL1_lt
        _ = (N : ℝ) ^ (z_exp / 2) := (Real.rpow_def_of_pos hNpos _).symm
        _ ≤ (z₀ : ℝ) := hz₀_lo
    exact_mod_cast h1
  have hz₁_ge2 : 2 ≤ z₁ := by omega
  -- Choose minimal `J_min >= 1` with `z₀ <= z₁ ^ (2 ^ J_min)`, and set `J = J_min + 1 >= 2`.
  have hex_J : ∃ m : ℕ, z₀ ≤ z₁ ^ (2 ^ m) := by
    refine ⟨z₀, ?_⟩
    calc z₀ ≤ 2 ^ z₀ := Nat.lt_two_pow_self.le
      _ ≤ 2 ^ (2 ^ z₀) := Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le
      _ ≤ z₁ ^ (2 ^ z₀) := Nat.pow_le_pow_left hz₁_ge2 _
  classical
  set J_min : ℕ := Nat.find hex_J
  have hJmin_cov : z₀ ≤ z₁ ^ (2 ^ J_min) := Nat.find_spec hex_J
  have hJmin_pos : 1 ≤ J_min := by
    by_contra h0
    have h0' : J_min = 0 := by omega
    rw [h0', pow_zero, pow_one] at hJmin_cov
    omega
  have hJmin_prev : z₁ ^ (2 ^ (J_min - 1)) < z₀ := by
    have := Nat.find_min hex_J (show J_min - 1 < J_min by omega)
    omega
  set J : ℕ := J_min + 1
  have hJ_pos : 0 < J := by omega
  have hJ_ge2 : 2 ≤ J := by omega
  -- Bound `2 ^ (J - 1) <= Real.log N` and `2 * J <= 2 * (Real.log N + 1)`.
  have h2pow_J_le : ((2 ^ (J - 1) : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by
    have hlog_z₁_ge4 : 4 ≤ Real.log (z₁ : ℝ) := by
      have := Real.log_le_log (Real.exp_pos 4) hz₁_ge_exp4; rwa [Real.log_exp] at this
    have h1 : ((z₁ ^ (2 ^ (J_min - 1)) : ℕ) : ℝ) < (z₀ : ℝ) := by exact_mod_cast hJmin_prev
    have h2 : (z₀ : ℝ) ≤ (N : ℝ) ^ z_exp := hz₀_hi
    have h3 : (2 ^ (J_min - 1) : ℝ) * Real.log (z₁ : ℝ) < z_exp * Real.log (N : ℝ) := by
      have hpos1 : (0 : ℝ) < ((z₁ ^ (2 ^ (J_min - 1)) : ℕ) : ℝ) := by positivity
      have hlog1 := Real.log_lt_log hpos1 (lt_of_lt_of_le h1 h2)
      rw [Nat.cast_pow, Real.log_pow, Real.log_rpow hNpos] at hlog1
      push_cast at hlog1 ⊢
      linarith
    have hz_exp_le2 : z_exp ≤ 2 := by
      have : (6 * (r_top : ℝ) + 19) * z_exp ≤ 2 := by linarith
      have hr : (120 : ℝ) ≤ (r_top : ℝ) := by exact_mod_cast hr_top
      nlinarith
    have h2pow_eq : ((2 ^ (J - 1) : ℕ) : ℝ) = 2 * ((2 ^ (J_min - 1) : ℕ) : ℝ) := by
      have : J - 1 = (J_min - 1) + 1 := by omega
      rw [this, pow_succ]; push_cast; ring
    rw [h2pow_eq]
    push_cast at h3 ⊢
    nlinarith
  have hJ_le_log : (J : ℝ) ≤ Real.log (N : ℝ) + 1 := by
    have h1 : J - 1 ≤ 2 ^ (J - 1) := Nat.lt_two_pow_self.le
    have h1R : ((J - 1 : ℕ) : ℝ) ≤ ((2 ^ (J - 1) : ℕ) : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h1R
    linarith
  -- Define `S : Fin J -> Finset ℕ` and `r : Fin J -> ℕ`.
  set S : Fin J → Finset ℕ := fun j => multiBrunSet Y z₁ z₀ j.1
  set r : Fin J → ℕ := fun j => if j.1 = 0 then r₀ else r_top + 2 * (J - 1 - j.1)
  have hdisj : Pairwise fun i j => Disjoint (S i) (S j) :=
    multiBrunSet_pairwise_disjoint hYz₁ (by omega) (by omega) J
  have hS_pr : ∀ j, ∀ p ∈ S j, p.Prime := fun j p hp => (Finset.mem_filter.mp hp).2
  have hS_biUnion : Finset.univ.biUnion S = P :=
    multiBrunSet_biUnion_eq (by omega) hYz₁ (by omega) (by omega) (by simpa [J] using hJmin_cov)
  set U_all := (Fintype.piFinset (fun j : Fin J =>
    (S j).powerset.filter (fun T => T.card ≤ 2 * r j + 1))).image
    (fun Ttuple => Finset.univ.biUnion Ttuple)
  -- Level bound: for every `d ∈ Dset` and `U ∈ U_all`, `(d * ∏ p ∈ U, p) * primorial Y <= N ^ (2 - η)`.
  have hprim_le_N : (primorial Y : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 25) := by
    have h1 : ((primorial Y : ℝ) * 16) ^ (25 : ℝ) ≤ (N : ℝ) := by
      have hceil := Nat.le_ceil (((primorial Y : ℝ) * 16) ^ (25 : ℝ))
      have h2 : ⌈((primorial Y : ℝ) * 16) ^ (25 : ℝ)⌉₊ ≤ N :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
      exact le_trans hceil (by exact_mod_cast h2)
    have h2 : (primorial Y : ℝ) ≤ ((primorial Y : ℝ) * 16) := by
      have : (0 : ℝ) < (primorial Y : ℝ) := by exact_mod_cast hprim_pos
      linarith
    calc (primorial Y : ℝ) ≤ (primorial Y : ℝ) * 16 := h2
      _ = (((primorial Y : ℝ) * 16) ^ (25 : ℝ)) ^ ((1 : ℝ) / 25) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 25) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have hU_level : ∀ d ∈ Dset, ∀ U ∈ U_all,
      ((d * (∏ p ∈ U, p) * primorial Y : ℕ) : ℝ) ≤ (N : ℝ) ^ (2 - η) :=
    multi_brun_level_bound hz_exp hlevel hNpos hNge1 hlogN_pos hllN_ge20 hllN_pos
      hz₀_hi hprim_le_N hDset hYz₁ hz₁_ge2 hz₁_lt_z₀ hJmin_pos hJmin_prev
  have hz_exp_le2 : z_exp ≤ 2 := by
    have : (6 * (r_top : ℝ) + 19) * z_exp ≤ 2 := by linarith
    have hr : (120 : ℝ) ≤ (r_top : ℝ) := by exact_mod_cast hr_top
    nlinarith
  have hlogN_tail : (1 / (tail0 * min C_eu 1)) ^ ((1 : ℝ) / 100) ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp ((1 / (tail0 * min C_eu 1)) ^ ((1 : ℝ) / 100)) ≤ (N : ℝ) := by
      have hceil := Nat.le_ceil (Real.exp ((1 / (tail0 * min C_eu 1)) ^ ((1 : ℝ) / 100)))
      have h2 : ⌈Real.exp ((1 / (tail0 * min C_eu 1)) ^ ((1 : ℝ) / 100))⌉₊ ≤ N :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) hN))))
      exact le_trans hceil (by exact_mod_cast h2)
    have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
  have htail_density := multi_brun_tail_bound hCeu_pos hz_exp hz_exp_le2 hY hr_top
    hNpos hN_exp20 hlogN_ge_exp20 hlogN_pos hllN_ge20 hllN_pos hYz₀ hz₀_hi
    hL1_ge hYz₁ hz₁_ge2 hz₁_lt_z₀ hz₁_ge_exp4 hz₁_leN hJmin_pos hJmin_cov hJmin_prev
    (by simpa [J] using h2pow_J_le) hlogN_tail
  -- Now apply `multi_brun_weight_abs_sub_le` + `hCa` / `hCb` for `aIdealWeight` and `bIdealWeight`.
  have hM0_nn : 0 ≤ M0 := by
    have h1 : 0 ≤ coprimeLatticeDensity 1 := coprimeLatticeDensity_one_pos.le
    have h2 : 0 ≤ ∏ p ∈ primeSet Y, (1 - typeIDensity p) :=
      Finset.prod_nonneg fun p hp => (one_sub_typeIDensity_pos (Finset.mem_filter.mp hp).2).le
    positivity
  -- Injectivity of `(d, U) ↦ d * ∏ p ∈ U, p` on `Dset ×ˢ U_all`.
  set φ_prod : ℕ × Finset ℕ → ℕ := fun x => x.1 * ∏ p ∈ x.2, p
  have hinj_prod : Set.InjOn φ_prod ((Dset ×ˢ U_all : Finset _) : Set _) := by
    intro ⟨d₁, U₁⟩ h1 ⟨d₂, U₂⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_product] at h1 h2
    dsimp only [φ_prod] at heq
    have hU_sub : ∀ U ∈ U_all, U ⊆ P := by
      intro U hU
      obtain ⟨Ttuple, hT, rfl⟩ := Finset.mem_image.mp hU
      rw [Fintype.mem_piFinset] at hT
      intro p hp
      obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
      rw [← hS_biUnion]
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_powerset.mp (Finset.mem_filter.mp (hT j)).1 hpj⟩
    have hU1_sub := hU_sub U₁ h1.2
    have hU2_sub := hU_sub U₂ h2.2
    have hU1_pr : ∀ p ∈ U₁, p.Prime := fun p hp => (Finset.mem_filter.mp (hU1_sub hp)).2
    have hU2_pr : ∀ p ∈ U₂, p.Prime := fun p hp => (Finset.mem_filter.mp (hU2_sub hp)).2
    have hU1_eq : U₁ = U₂ := by
      ext p; constructor
      · intro hp
        have hp_pr := hU1_pr p hp
        have hp_dvd : p ∣ d₂ * ∏ q ∈ U₂, q := by
          rw [← heq]; exact dvd_trans (Finset.dvd_prod_of_mem _ hp) (dvd_mul_left _ _)
        rcases hp_pr.dvd_mul.mp hp_dvd with hpd2 | hpU2
        · exact absurd hpd2 ((hDset d₂ h2.1).2.2.2.2 p (hU1_sub hp))
        · obtain ⟨q, hqU2, hpq⟩ := prime_dvd_finset_prod hp_pr hpU2
          have := (Nat.prime_dvd_prime_iff_eq hp_pr (hU2_pr q hqU2)).mp hpq
          rwa [this]
      · intro hp
        have hp_pr := hU2_pr p hp
        have hp_dvd : p ∣ d₁ * ∏ q ∈ U₁, q := by
          rw [heq]; exact dvd_trans (Finset.dvd_prod_of_mem _ hp) (dvd_mul_left _ _)
        rcases hp_pr.dvd_mul.mp hp_dvd with hpd1 | hpU1
        · exact absurd hpd1 ((hDset d₁ h1.1).2.2.2.2 p (hU2_sub hp))
        · obtain ⟨q, hqU1, hpq⟩ := prime_dvd_finset_prod hp_pr hpU1
          have := (Nat.prime_dvd_prime_iff_eq hp_pr (hU1_pr q hqU1)).mp hpq
          rwa [this]
    subst hU1_eq
    have hpos : 0 < ∏ p ∈ U₁, p := Finset.prod_pos fun p hp => (hU1_pr p hp).pos
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right hpos heq) rfl
  set Mset := (Dset ×ˢ U_all).image φ_prod
  have hMset_spec : ∀ m ∈ Mset,
      1 ≤ m ∧ ((m * primorial Y : ℕ) : ℝ) ≤ (N : ℝ) ^ (2 - η) ∧ Squarefree m ∧ Nat.Coprime m (primorial Y) := by
    intro m hm
    obtain ⟨⟨d, U⟩, hmem, rfl⟩ := Finset.mem_image.mp hm
    rw [Finset.mem_product] at hmem
    have ⟨hd1, _, hd_sqf, hd_cop, hd_z0⟩ := hDset d hmem.1
    have hU_sub : U ⊆ P := by
      obtain ⟨Ttuple, hT, rfl⟩ := Finset.mem_image.mp hmem.2
      rw [Fintype.mem_piFinset] at hT
      intro p hp; obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
      rw [← hS_biUnion]
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_powerset.mp (Finset.mem_filter.mp (hT j)).1 hpj⟩
    have hU_pr : ∀ p ∈ U, p.Prime := fun p hp => (Finset.mem_filter.mp (hU_sub hp)).2
    have hU_pos : 1 ≤ ∏ p ∈ U, p := prod_primes_pos hU_pr
    have hU_sqf : Squarefree (∏ p ∈ U, p) := squarefree_prod_of_primes hU_pr
    have hcop_dU : Nat.Coprime d (∏ p ∈ U, p) :=
      Nat.Coprime.prod_right fun p hp => ((hU_pr p hp).coprime_iff_not_dvd.mpr (hd_z0 p (hU_sub hp))).symm
    have hU_cop : Nat.Coprime (∏ p ∈ U, p) (primorial Y) := by
      refine Nat.Coprime.prod_left fun p hp => ?_
      have hp_pr := hU_pr p hp
      have hp_gt : Y < p := by have := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hU_sub hp)).1).1; omega
      unfold primorial
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hp_pr (Finset.mem_filter.mp hq).2).mpr
        (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2; omega)
    refine ⟨Nat.mul_pos hd1 hU_pos, hU_level d hmem.1 U hmem.2,
      (Nat.squarefree_mul hcop_dU).mpr ⟨hd_sqf, hU_sqf⟩, hd_cop.mul_left hU_cop⟩
  -- Bound `(2 * J) * (Ca + Cb) * N ^ (2 - θ₀) <= 4 * (Ca + Cb) * N ^ (2 - θ)`.
  have h2J_pow : (2 * (J : ℝ)) * (N : ℝ) ^ (2 - θ₀) ≤ 4 * (N : ℝ) ^ (2 - θ) := by
    have h1 := hN₁ N (le_trans (le_max_left N₁ N₂) (le_trans (le_max_left _ _) hN))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    have hlog_le : Real.log (N : ℝ) + 1 ≤ (N : ℝ) ^ θ := by
      rw [div_lt_one (by positivity)] at h1; linarith
    have h2J_le : 2 * (J : ℝ) ≤ 2 * (N : ℝ) ^ θ := by linarith
    calc (2 * (J : ℝ)) * (N : ℝ) ^ (2 - θ₀)
        ≤ (2 * (N : ℝ) ^ θ) * (N : ℝ) ^ (2 - θ₀) :=
          mul_le_mul_of_nonneg_right h2J_le (by positivity)
      _ = 2 * (N : ℝ) ^ (θ + (2 - θ₀)) := by rw [mul_assoc, ← Real.rpow_add hNpos]
      _ = 2 * (N : ℝ) ^ (2 - θ) := by congr 2; dsimp only [θ]; ring
      _ ≤ 4 * (N : ℝ) ^ (2 - θ) :=
          mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_pos_of_pos hNpos (2 - θ)).le
  -- Bound `Mset` remainder for `aIdealWeight` via `hCa`.
  have hM_max : ∃ M : ℕ, 1 ≤ M ∧ ((M * primorial Y : ℕ) : ℝ) ≤ (N : ℝ) ^ (2 - η) ∧
      ∀ m ∈ Mset, m ≤ M := by
    set M := max 1 (Mset.sup id)
    refine ⟨M, le_max_left _ _, ?_, fun m hm => le_trans (Finset.le_sup (f := id) hm) (le_max_right _ _)⟩
    by_cases hne : Mset.Nonempty
    · have hmem : Mset.sup id ∈ Mset := by
        obtain ⟨m₀, hm₀, hmax⟩ := Finset.exists_max_image Mset id hne
        have heq : Mset.sup id = m₀ := le_antisymm (Finset.sup_le fun m hm => hmax m hm)
          (Finset.le_sup (f := id) hm₀)
        rwa [heq]
      have h1 := (hMset_spec _ hmem).1
      have hMeq : M = Mset.sup id := max_eq_right h1
      rw [hMeq]; exact (hMset_spec _ hmem).2.1
    · dsimp only [M]; rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp only [Finset.sup_empty, bot_eq_zero, max_eq_left (Nat.zero_le 1), one_mul]
      exact le_trans hprim_le_N (Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith))
  obtain ⟨M, hM1, hM_le, hMset_le⟩ := hM_max
  have hM_le_rpow : (M : ℝ) ≤ (N : ℝ) ^ (2 - η) := by
    have h1 : (M : ℝ) ≤ ((M * primorial Y : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_right M hprim_pos
    exact le_trans h1 hM_le
  -- Now prove both conjuncts (`aIdealWeight` and `bIdealWeight`)!
  constructor
  · -- Conjunct 1: `aIdealWeight`.
    obtain ⟨hsum_eps_a, hmax_a⟩ := htail_density typeIDensity
      (fun p _ _ => typeIDensity_nonneg p)
      (fun p hp _ => le_trans (typeIDensity_le_three_div hp)
        (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
      (fun {z'} hz' => (hCeu hY hz').1)
    have hpt_a : ∀ d ∈ Dset,
        |harmanSiftSum (3 * N ^ 3 / d) (fun m => aIdealWeight N Y (d * m)) z₀ -
          M0 * typeIDensity d * (∏ p ∈ P, (1 - typeIDensity p))| ≤
        coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) *
          tail_val * typeIDensity d +
        (2 * (J : ℝ)) * ∑ U ∈ U_all,
          |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => (d * ∏ p ∈ U, p) ∣ n),
              aIdealWeight N Y n) - M0 * typeIDensity (d * ∏ p ∈ U, p)| := by
      intro d hd
      have ⟨hd1, _, hd_sqf, hd_cop, hd_z0⟩ := hDset d hd
      have hhs := harmanSiftSum_mul_eq_filter_Icc (N := N) (by omega) hd1 hd_cop hd_z0
        (aIdealWeight N Y) (fun n hn => aIdealWeight_eq_zero_of_not_coprime hn)
      have hhs_ind : harmanSiftSum (3 * N ^ 3 / d) (fun m => aIdealWeight N Y (d * m)) z₀ =
          ∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n),
            aIdealWeight N Y n * indNoDiv (Finset.univ.biUnion S) n := by
        rw [hhs, hS_biUnion, Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => by unfold indNoDiv; split_ifs <;> ring
      rw [hhs_ind]
      have hprod_eq : ∏ p ∈ P, (1 - typeIDensity p) = ∏ j : Fin J, ∏ p ∈ S j, (1 - typeIDensity p) := by
        rw [← hS_biUnion, Finset.prod_biUnion (fun i _ j _ hij => hdisj hij)]
      rw [hprod_eq]
      have hmb := multi_brun_weight_abs_sub_le (N := N) hJ_pos hdisj hS_pr r
        (aIdealWeight N Y) (fun n => aIdealWeight_nonneg N Y n) M0 hM0_nn
        typeIDensity (fun _ p _ => typeIDensity_nonneg p)
        (fun j p hp => by
          have ⟨hIco, hpr⟩ := Finset.mem_filter.mp hp
          have h0 : Y + 1 ≤ multiBrunCut Y z₁ z₀ j.1 :=
            multiBrunCut_mono hYz₁ (show Y + 1 ≤ z₀ by omega) (by omega) (Nat.zero_le j.1)
          have hp25 : (25 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 25 ≤ p by have := (Finset.mem_Ico.mp hIco).1; omega)
          exact le_trans (typeIDensity_le_three_div hpr)
            (le_trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp25) (by norm_num)))
        (typeIDensity d) (typeIDensity_nonneg d) d
        (fun j p hp => hd_z0 p (by change p ∈ P; rw [← hS_biUnion]; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hp⟩))
        hsum_eps_a
      dsimp only at hmb
      have hrem_eq : ∀ U ∈ U_all,
          typeIDensity d * (∏ p ∈ U, typeIDensity p) = typeIDensity (d * ∏ p ∈ U, p) := by
        intro U hU
        have hU_sub : U ⊆ P := by
          obtain ⟨Ttuple, hT, rfl⟩ := Finset.mem_image.mp hU
          rw [Fintype.mem_piFinset] at hT
          intro p hp; obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
          rw [← hS_biUnion]
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_powerset.mp (Finset.mem_filter.mp (hT j)).1 hpj⟩
        have hU_pr : ∀ p ∈ U, p.Prime := fun p hp => (Finset.mem_filter.mp (hU_sub hp)).2
        have hcop_dU : Nat.Coprime d (∏ p ∈ U, p) :=
          Nat.Coprime.prod_right fun p hp => ((hU_pr p hp).coprime_iff_not_dvd.mpr (hd_z0 p (hU_sub hp))).symm
        rw [typeIDensity_mul_of_coprime (by omega) (Finset.prod_pos fun p hp => (hU_pr p hp).pos).ne' hcop_dU, typeIDensity_prod_of_primes hU_pr]
      have hrem_sum_eq :
          (∑ U ∈ U_all, |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => (d * ∏ p ∈ U, p) ∣ n),
              aIdealWeight N Y n) - M0 * typeIDensity d * ∏ p ∈ U, typeIDensity p|) =
          ∑ U ∈ U_all, |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => (d * ∏ p ∈ U, p) ∣ n),
              aIdealWeight N Y n) - M0 * typeIDensity (d * ∏ p ∈ U, p)| := by
        refine Finset.sum_congr rfl fun U hU => by rw [mul_assoc, hrem_eq U hU]
      rw [hrem_sum_eq] at hmb
      have hfac : coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * typeIDensity d ≥ 0 :=
        mul_nonneg (mul_nonneg coprimeLatticeDensity_one_pos.le (by positivity)) (typeIDensity_nonneg d)
      have h1 := mul_le_mul_of_nonneg_left hmax_a hfac
      have hassoc : (coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * typeIDensity d) *
          (∏ p ∈ primeSet Y, (1 - typeIDensity p)) = M0 * typeIDensity d := by
        dsimp only [M0]; ring
      rw [← mul_assoc (a := coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * typeIDensity d)
        (b := ∏ p ∈ primeSet Y, (1 - typeIDensity p)), hassoc] at h1
      dsimp only at h1
      have hrhs : coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * typeIDensity d *
          (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ) * tail_val) =
          coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) *
            tail_val * typeIDensity d := by ring
      exact le_trans hmb (add_le_add (le_trans h1 hrhs.le) le_rfl)
    have hsum_a := Finset.sum_le_sum hpt_a
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_a
    have hRa_eq :
        (∑ d ∈ Dset, ∑ U ∈ U_all,
          |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => (d * ∏ p ∈ U, p) ∣ n),
              aIdealWeight N Y n) - M0 * typeIDensity (d * ∏ p ∈ U, p)|) =
        ∑ m ∈ Mset,
          |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => m ∣ n),
              aIdealWeight N Y n) - M0 * typeIDensity m| := by
      rw [← Finset.sum_product']
      exact (Finset.sum_image (f := fun m =>
        |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => m ∣ n), aIdealWeight N Y n) -
          M0 * typeIDensity m|) (g := φ_prod) (fun x hx y hy h => hinj_prod hx hy h)).symm
    have hRa_le :
        (∑ m ∈ Mset,
          |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => m ∣ n),
              aIdealWeight N Y n) - M0 * typeIDensity m|) ≤
        Ca * (N : ℝ) ^ (2 - θ₀) := by
      have hsub : Mset ⊆ (Finset.Icc 1 M).filter (fun m => Squarefree m ∧ Nat.Coprime m (primorial Y)) := by
        intro m hm
        have ⟨hm1, _, hm_sqf, hm_cop⟩ := hMset_spec m hm
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hMset_le m hm⟩, hm_sqf, hm_cop⟩
      calc ∑ m ∈ Mset,
              |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => m ∣ n),
                  aIdealWeight N Y n) - M0 * typeIDensity m|
          ≤ ∑ m ∈ (Finset.Icc 1 M).filter (fun m => Squarefree m ∧ Nat.Coprime m (primorial Y)),
              |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => m ∣ n),
                  aIdealWeight N Y n) - M0 * typeIDensity m| :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
        _ ≤ Ca * (N : ℝ) ^ (2 - θa) := hCa N M (by omega) hM1 hM_le
        _ ≤ Ca * (N : ℝ) ^ (2 - θ₀) := by
            refine mul_le_mul_of_nonneg_left ?_ hCa_pos.le
            exact Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith [min_le_left θa (η / 2)])
    have hrem_final :
        (2 * (J : ℝ)) * (∑ m ∈ Mset,
          |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => m ∣ n),
              aIdealWeight N Y n) - M0 * typeIDensity m|) ≤
        4 * (Ca + Cb) * (N : ℝ) ^ (2 - θ) := by
      calc (2 * (J : ℝ)) * _
          ≤ (2 * (J : ℝ)) * (Ca * (N : ℝ) ^ (2 - θ₀)) :=
            mul_le_mul_of_nonneg_left hRa_le (by positivity)
        _ = Ca * ((2 * (J : ℝ)) * (N : ℝ) ^ (2 - θ₀)) := by ring
        _ ≤ Ca * (4 * (N : ℝ) ^ (2 - θ)) := mul_le_mul_of_nonneg_left h2J_pow hCa_pos.le
        _ ≤ 4 * (Ca + Cb) * (N : ℝ) ^ (2 - θ) := by
            have := mul_le_mul_of_nonneg_right (show 4 * Ca ≤ 4 * (Ca + Cb) by linarith)
              (Real.rpow_pos_of_pos hNpos (2 - θ)).le
            linarith
    rw [hRa_eq] at hsum_a
    linarith
  · -- Conjunct 2: `bIdealWeight`.
    obtain ⟨hsum_eps_b, hmax_b⟩ := htail_density idealTypeIDensity
      (fun p hp _ => idealTypeIDensity_nonneg hp)
      (fun p hp hpY => idealTypeIDensity_le_four_div_prime hp (by omega))
      (fun {z'} hz' => (hCeu hY hz').2)
    have hpt_b : ∀ d ∈ Dset,
        |harmanSiftSum (3 * N ^ 3 / d) (fun m => bIdealWeight N Y (d * m)) z₀ -
          M0 * idealTypeIDensityMul d * (∏ p ∈ P, (1 - idealTypeIDensity p))| ≤
        coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) *
          tail_val * idealTypeIDensityMul d +
        (2 * (J : ℝ)) * ∑ U ∈ U_all,
          |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => (d * ∏ p ∈ U, p) ∣ n),
              bIdealWeight N Y n) - M0 * idealTypeIDensityMul (d * ∏ p ∈ U, p)| := by
      intro d hd
      have ⟨hd1, _, hd_sqf, hd_cop, hd_z0⟩ := hDset d hd
      have hhs := harmanSiftSum_mul_eq_filter_Icc (N := N) (by omega) hd1 hd_cop hd_z0
        (bIdealWeight N Y) (fun n hn => bIdealWeight_eq_zero_of_not_coprime hn)
      have hhs_ind : harmanSiftSum (3 * N ^ 3 / d) (fun m => bIdealWeight N Y (d * m)) z₀ =
          ∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n),
            bIdealWeight N Y n * indNoDiv (Finset.univ.biUnion S) n := by
        rw [hhs, hS_biUnion, Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => by unfold indNoDiv; split_ifs <;> ring
      rw [hhs_ind]
      have hprod_eq : ∏ p ∈ P, (1 - idealTypeIDensity p) =
          ∏ j : Fin J, ∏ p ∈ S j, (1 - idealTypeIDensity p) := by
        rw [← hS_biUnion, Finset.prod_biUnion (fun i _ j _ hij => hdisj hij)]
      rw [hprod_eq]
      have hid_nn : 0 ≤ idealTypeIDensityMul d :=
        Finset.prod_nonneg fun p hp => idealTypeIDensity_nonneg (Nat.prime_of_mem_primeFactors hp)
      have hmb := multi_brun_weight_abs_sub_le (N := N) hJ_pos hdisj hS_pr r
        (bIdealWeight N Y) (fun n => bIdealWeight_nonneg N Y n) M0 hM0_nn
        idealTypeIDensity (fun j p hp => idealTypeIDensity_nonneg (hS_pr j p hp))
        (fun j p hp => by
          have ⟨hIco, hpr⟩ := Finset.mem_filter.mp hp
          have h0 : Y + 1 ≤ multiBrunCut Y z₁ z₀ j.1 :=
            multiBrunCut_mono hYz₁ (show Y + 1 ≤ z₀ by omega) (by omega) (Nat.zero_le j.1)
          have hp25 : (25 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 25 ≤ p by have := (Finset.mem_Ico.mp hIco).1; omega)
          exact le_trans (idealTypeIDensity_le_four_div_prime hpr (by have := (Finset.mem_Ico.mp hIco).1; omega))
            (le_trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp25) (by norm_num)))
        (idealTypeIDensityMul d) hid_nn d
        (fun j p hp => hd_z0 p (by change p ∈ P; rw [← hS_biUnion]; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hp⟩))
        hsum_eps_b
      dsimp only at hmb
      have hrem_eq : ∀ U ∈ U_all,
          idealTypeIDensityMul d * (∏ p ∈ U, idealTypeIDensity p) =
            idealTypeIDensityMul (d * ∏ p ∈ U, p) := by
        intro U hU
        have hU_sub : U ⊆ P := by
          obtain ⟨Ttuple, hT, rfl⟩ := Finset.mem_image.mp hU
          rw [Fintype.mem_piFinset] at hT
          intro p hp; obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
          rw [← hS_biUnion]
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_powerset.mp (Finset.mem_filter.mp (hT j)).1 hpj⟩
        have hU_pr : ∀ p ∈ U, p.Prime := fun p hp => (Finset.mem_filter.mp (hU_sub hp)).2
        have hcop_dU : Nat.Coprime d (∏ p ∈ U, p) :=
          Nat.Coprime.prod_right fun p hp => ((hU_pr p hp).coprime_iff_not_dvd.mpr (hd_z0 p (hU_sub hp))).symm
        have hU_pos : 0 < ∏ p ∈ U, p := Finset.prod_pos fun p hp => (hU_pr p hp).pos
        have hpf_U : (∏ p ∈ U, p).primeFactors = U := by
          ext q; rw [Nat.mem_primeFactors]; constructor
          · rintro ⟨hq_pr, hq_dvd, _⟩
            obtain ⟨p, hpU, hqp⟩ := prime_dvd_finset_prod hq_pr hq_dvd
            rwa [(Nat.prime_dvd_prime_iff_eq hq_pr (hU_pr p hpU)).mp hqp]
          · intro hqU
            exact ⟨hU_pr q hqU, Finset.dvd_prod_of_mem _ hqU, hU_pos.ne'⟩
        unfold idealTypeIDensityMul
        rw [Nat.Coprime.primeFactors_mul hcop_dU,
            Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop_dU), hpf_U]
      have hrem_sum_eq :
          (∑ U ∈ U_all, |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => (d * ∏ p ∈ U, p) ∣ n),
              bIdealWeight N Y n) - M0 * idealTypeIDensityMul d * ∏ p ∈ U, idealTypeIDensity p|) =
          ∑ U ∈ U_all, |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => (d * ∏ p ∈ U, p) ∣ n),
              bIdealWeight N Y n) - M0 * idealTypeIDensityMul (d * ∏ p ∈ U, p)| := by
        refine Finset.sum_congr rfl fun U hU => by rw [mul_assoc, hrem_eq U hU]
      rw [hrem_sum_eq] at hmb
      have hfac : coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * idealTypeIDensityMul d ≥ 0 :=
        mul_nonneg (mul_nonneg coprimeLatticeDensity_one_pos.le (by positivity)) hid_nn
      have h1 := mul_le_mul_of_nonneg_left hmax_b hfac
      have hassoc : (coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * idealTypeIDensityMul d) *
          (∏ p ∈ primeSet Y, (1 - typeIDensity p)) = M0 * idealTypeIDensityMul d := by
        dsimp only [M0]; ring
      rw [← mul_assoc (a := coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * idealTypeIDensityMul d)
        (b := ∏ p ∈ primeSet Y, (1 - typeIDensity p)), hassoc] at h1
      dsimp only at h1
      have hrhs : coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * idealTypeIDensityMul d *
          (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ) * tail_val) =
          coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * (C_eu / Real.log ((z₀ - 1 : ℕ) : ℝ)) *
            tail_val * idealTypeIDensityMul d := by ring
      exact le_trans hmb (add_le_add (le_trans h1 hrhs.le) le_rfl)
    have hsum_b := Finset.sum_le_sum hpt_b
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_b
    have hRb_eq :
        (∑ d ∈ Dset, ∑ U ∈ U_all,
          |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => (d * ∏ p ∈ U, p) ∣ n),
              bIdealWeight N Y n) - M0 * idealTypeIDensityMul (d * ∏ p ∈ U, p)|) =
        ∑ m ∈ Mset,
          |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => m ∣ n),
              bIdealWeight N Y n) - M0 * idealTypeIDensityMul m| := by
      rw [← Finset.sum_product']
      exact (Finset.sum_image (f := fun m =>
        |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => m ∣ n), bIdealWeight N Y n) -
          M0 * idealTypeIDensityMul m|) (g := φ_prod) (fun x hx y hy h => hinj_prod hx hy h)).symm
    have hRb_le :
        (∑ m ∈ Mset,
          |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => m ∣ n),
              bIdealWeight N Y n) - M0 * idealTypeIDensityMul m|) ≤
        Cb * (N : ℝ) ^ (2 - θ₀) := by
      have hMset_hyp : ∀ m ∈ Mset, 1 ≤ m ∧ m ≤ M ∧ Squarefree m ∧ Nat.Coprime m (primorial Y) := by
        intro m hm
        have ⟨hm1, _, hm_sqf, hm_cop⟩ := hMset_spec m hm
        exact ⟨hm1, hMset_le m hm, hm_sqf, hm_cop⟩
      calc ∑ m ∈ Mset,
              |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => m ∣ n),
                  bIdealWeight N Y n) - M0 * idealTypeIDensityMul m|
          ≤ Cb * (N : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 2) := hCb N M (by omega) Mset hMset_hyp
        _ ≤ Cb * (N : ℝ) * ((N : ℝ) ^ (2 - η)) ^ ((1 : ℝ) / 2) := by
            gcongr
        _ = Cb * (N : ℝ) ^ (2 - η / 2) := by
            rw [← Real.rpow_mul hNpos.le, mul_assoc]
            have hN1 : (N : ℝ) * (N : ℝ) ^ ((2 - η) * (1 / 2)) = (N : ℝ) ^ (1 + (2 - η) * (1 / 2)) := by
              rw [Real.rpow_add hNpos, Real.rpow_one]
            rw [hN1]; congr 2; ring
        _ ≤ Cb * (N : ℝ) ^ (2 - θ₀) := by
            refine mul_le_mul_of_nonneg_left ?_ hCb_pos.le
            exact Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith [min_le_right θa (η / 2)])
    have hrem_final :
        (2 * (J : ℝ)) * (∑ m ∈ Mset,
          |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => m ∣ n),
              bIdealWeight N Y n) - M0 * idealTypeIDensityMul m|) ≤
        4 * (Ca + Cb) * (N : ℝ) ^ (2 - θ) := by
      calc (2 * (J : ℝ)) * _
          ≤ (2 * (J : ℝ)) * (Cb * (N : ℝ) ^ (2 - θ₀)) :=
            mul_le_mul_of_nonneg_left hRb_le (by positivity)
        _ = Cb * ((2 * (J : ℝ)) * (N : ℝ) ^ (2 - θ₀)) := by ring
        _ ≤ Cb * (4 * (N : ℝ) ^ (2 - θ)) := mul_le_mul_of_nonneg_left h2J_pow hCb_pos.le
        _ ≤ 4 * (Ca + Cb) * (N : ℝ) ^ (2 - θ) := by
            have := mul_le_mul_of_nonneg_right (show 4 * Cb ≤ 4 * (Ca + Cb) by linarith)
              (Real.rpow_pos_of_pos hNpos (2 - θ)).le
            linarith
    rw [hRb_eq] at hsum_b
    linarith


end

end HeathBrown2001
