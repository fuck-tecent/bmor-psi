import Mathlib
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.Prop1And2Aux

/-!
# Fine-Grid Partition and Error Bounds for Wu (2004) §3

Shared fine-grid machinery (`gridAlpha`, `gridTopIdx`, `GridReady`, `exists_gridReady`,
`s_gap_le_delta`, thin-strip and `p ∣ d` error bounds) used by `Prop2Var` and `Prop1And2`.
-/

open scoped BigOperators Classical
open Finset Filter Topology

namespace Chen1978

/-! ### 1. Shared Fine-Grid Partition, Unfolding, and Error Bounds -/

noncomputable def gridAlpha (N : ℕ) (Vbar s' : ℝ) (j : ℕ) : ℝ :=
  Vbar ^ (1 / s') * (Δgrid N) ^ j

noncomputable def gridTopIdx (N : ℕ) (Vbar s s' : ℝ) : ℕ :=
  ⌊(1 / s - 1 / s') * Real.log Vbar / Real.log (Δgrid N)⌋₊

lemma gridAlpha_zero (N : ℕ) (Vbar s' : ℝ) :
    gridAlpha N Vbar s' 0 = Vbar ^ (1 / s') := by
  simp [gridAlpha]

lemma gridAlpha_succ (N : ℕ) (Vbar s' : ℝ) (j : ℕ) :
    gridAlpha N Vbar s' (j + 1) = gridAlpha N Vbar s' j * Δgrid N := by
  unfold gridAlpha; rw [pow_succ]; ring

lemma gridAlpha_div_Δ (N : ℕ) (hN : 2 ≤ N) (Vbar s' : ℝ) (j : ℕ) :
    gridAlpha N Vbar s' (j + 1) / Δgrid N = gridAlpha N Vbar s' j := by
  rw [gridAlpha_succ, mul_div_cancel_right₀ _ (Δgrid_pos hN).ne']

lemma gridAlpha_strictMono {N : ℕ} (hN : 2 ≤ N) {Vbar s' : ℝ} (hV : 0 < Vbar) :
    StrictMono (gridAlpha N Vbar s') := fun a b hab => by
  unfold gridAlpha
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (Δgrid_gt_one hN) hab)
    (Real.rpow_pos_of_pos hV _)

lemma gridAlpha_le_of_le_top {N : ℕ} (hN : 2 ≤ N) {Vbar s s' : ℝ}
    (hV1 : 1 < Vbar) (hs : 0 < s) (hss' : s < s') {j : ℕ}
    (hj : j ≤ gridTopIdx N Vbar s s') :
    gridAlpha N Vbar s' j ≤ Vbar ^ (1 / s) := by
  have hlogV : 0 < Real.log Vbar := Real.log_pos hV1
  have hlogΔ : 0 < Real.log (Δgrid N) := Real.log_pos (Δgrid_gt_one hN)
  have hdiff_pos : 0 < 1 / s - 1 / s' := sub_pos.mpr (one_div_lt_one_div_of_lt hs hss')
  have hj_le : (j : ℝ) ≤ (1 / s - 1 / s') * Real.log Vbar / Real.log (Δgrid N) :=
    (by exact_mod_cast hj : (j : ℝ) ≤ (gridTopIdx N Vbar s s' : ℝ)).trans
      (Nat.floor_le (by positivity))
  have hj_mul : (j : ℝ) * Real.log (Δgrid N) ≤ (1 / s - 1 / s') * Real.log Vbar :=
    (le_div_iff₀ hlogΔ).mp hj_le
  have hα_pos : 0 < gridAlpha N Vbar s' j :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) _) (pow_pos (Δgrid_pos hN) j)
  rw [← Real.log_le_log_iff hα_pos (Real.rpow_pos_of_pos (by linarith) _)]
  unfold gridAlpha
  rw [Real.log_mul (Real.rpow_pos_of_pos (by linarith) _).ne' (pow_pos (Δgrid_pos hN) j).ne',
    Real.log_rpow (by linarith), Real.log_pow, Real.log_rpow (by linarith)]
  linarith

lemma gridAlpha_top_mul_Δ_gt {N : ℕ} (hN : 2 ≤ N) {Vbar s s' : ℝ}
    (hV1 : 1 < Vbar) (_hs : 0 < s) (_hss' : s < s') :
    Vbar ^ (1 / s) < gridAlpha N Vbar s' (gridTopIdx N Vbar s s') * Δgrid N := by
  have hlogΔ : 0 < Real.log (Δgrid N) := Real.log_pos (Δgrid_gt_one hN)
  have hlt : (1 / s - 1 / s') * Real.log Vbar / Real.log (Δgrid N) <
      (gridTopIdx N Vbar s s' : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmul : (1 / s - 1 / s') * Real.log Vbar <
      ((gridTopIdx N Vbar s s' : ℝ) + 1) * Real.log (Δgrid N) := (div_lt_iff₀ hlogΔ).mp hlt
  have hrhs_pos : 0 < gridAlpha N Vbar s' (gridTopIdx N Vbar s s') * Δgrid N :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos (by linarith) _) (pow_pos (Δgrid_pos hN) _)) (Δgrid_pos hN)
  rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos (by linarith) _) hrhs_pos, ← gridAlpha_succ]
  unfold gridAlpha
  rw [Real.log_mul (Real.rpow_pos_of_pos (by linarith) _).ne' (pow_pos (Δgrid_pos hN) _).ne',
    Real.log_rpow (by linarith), Real.log_pow, Real.log_rpow (by linarith)]
  push_cast; linarith

lemma gridAlpha_ge_W_succ {k N : ℕ} (hN : 2 ≤ N) (spec : FactorSpec k N)
    {s' : ℝ} (hs'0 : 0 < s') (hs'10 : s' ≤ 10) (j : ℕ) :
    Wlevel (k + 1) N ≤ gridAlpha N (Qlevel N / spec.Vs.prod) s' j := by
  have hN1 : 1 ≤ N := by omega
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hV_ge_W : Wlevel k N ≤ Qlevel N / spec.Vs.prod := spec.Vbar_ge_W hN1
  have hW1 : 1 ≤ Wlevel k N := Wlevel_ge_one k hN1
  have hV1 : 1 ≤ Qlevel N / spec.Vs.prod := hW1.trans hV_ge_W
  have hΔpow : 1 ≤ (Δgrid N) ^ j := one_le_pow₀ (Δgrid_gt_one hN).le
  have h1 : Wlevel (k + 1) N ≤ (Wlevel k N) ^ (1 / 10 : ℝ) := by
    unfold Wlevel
    rw [← Real.rpow_mul hNpos.le]
    refine Real.rpow_le_rpow_of_exponent_le hN1R ?_
    rw [show 1 + (k + 1) = (1 + k) + 1 by omega, pow_succ]
    have hδ0 : 0 ≤ δ₀ ^ (1 + k) := pow_nonneg δ₀_pos.le _
    have hδ10 : δ₀ ≤ 1 / 10 := δ₀_lt_tenth.le
    nlinarith
  have h2 : (Wlevel k N) ^ (1 / 10 : ℝ) ≤ (Qlevel N / spec.Vs.prod) ^ (1 / 10 : ℝ) :=
    Real.rpow_le_rpow (by linarith) hV_ge_W (by norm_num)
  have h3 : (Qlevel N / spec.Vs.prod) ^ (1 / 10 : ℝ) ≤ (Qlevel N / spec.Vs.prod) ^ (1 / s') :=
    Real.rpow_le_rpow_of_exponent_le hV1 (one_div_le_one_div_of_le hs'0 hs'10)
  have h4 : (Qlevel N / spec.Vs.prod) ^ (1 / s') ≤ gridAlpha N (Qlevel N / spec.Vs.prod) s' j := by
    unfold gridAlpha
    exact le_mul_of_one_le_right (Real.rpow_nonneg (by linarith) _) hΔpow
  exact ((h1.trans h2).trans h3).trans h4

lemma gridAlpha_prod_sq_le_Q {k N : ℕ} (hN : 2 ≤ N) (spec : FactorSpec k N)
    {s s' : ℝ} (hs : 2 ≤ s) (hss' : s < s') {j : ℕ}
    (hj : j ≤ gridTopIdx N (Qlevel N / spec.Vs.prod) s s') :
    spec.Vs.prod * (gridAlpha N (Qlevel N / spec.Vs.prod) s' j) ^ 2 ≤ Qlevel N := by
  have hN1 : 1 ≤ N := by omega
  have hVpos : ∀ V ∈ spec.Vs, 0 < V := fun V hV => (Wlevel_pos k hN1).trans_le (spec.ge_W V hV)
  have hprod_pos : 0 < spec.Vs.prod := List.prod_pos hVpos
  set Vbar := Qlevel N / spec.Vs.prod
  have hV1 : 1 < Vbar := lt_of_lt_of_le
    (by unfold Wlevel; exact Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < N)) (pow_pos δ₀_pos _))
    (spec.Vbar_ge_W hN1)
  have hα_le : gridAlpha N Vbar s' j ≤ Vbar ^ (1 / s) :=
    gridAlpha_le_of_le_top hN hV1 (by linarith) hss' hj
  have hα_nn : 0 ≤ gridAlpha N Vbar s' j :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (pow_nonneg (Δgrid_pos hN).le _)
  have hsq : (gridAlpha N Vbar s' j) ^ 2 ≤ Vbar := by
    calc (gridAlpha N Vbar s' j) ^ 2
        ≤ (Vbar ^ (1 / s)) ^ 2 := pow_le_pow_left₀ hα_nn hα_le 2
      _ = Vbar ^ (2 / s) := by
          rw [← Real.rpow_natCast (Vbar ^ (1 / s)) 2, ← Real.rpow_mul (by linarith)]
          congr 1; push_cast; ring
      _ ≤ Vbar ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hV1.le ((div_le_one (by linarith)).mpr hs)
      _ = Vbar := Real.rpow_one _
  calc spec.Vs.prod * (gridAlpha N Vbar s' j) ^ 2
      ≤ spec.Vs.prod * Vbar := mul_le_mul_of_nonneg_left hsq hprod_pos.le
    _ = Qlevel N := mul_div_cancel₀ _ hprod_pos.ne'

lemma Phi_cons_unfold {k N : ℕ} (spec : FactorSpec k N) (α s_val : ℝ)
    (hN : 2 ≤ N) (hα_W : Wlevel (k + 1) N ≤ α) (hα_sq : spec.Vs.prod * α ^ 2 ≤ Qlevel N) :
    Phi N (α :: spec.Vs) s_val =
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        ∑ p ∈ primeBand N (α / Δgrid N) α,
          siftCount N (d * p) ((dBar N (d * p)) ^ (1 / s_val)) := by
  have h := Phi_insertAlpha_unfold spec α s_val hN hα_W hα_sq
  have hperm : Phi N (spec.insertAlpha α hN hα_W hα_sq).Vs s_val = Phi N (α :: spec.Vs) s_val := by
    unfold Phi
    exact Finset.sum_congr rfl fun d _ => by rw [spec.insertAlpha_sigmaWeight α hN hα_W hα_sq d]
  exact hperm.symm.trans h

lemma Theta_cons_unfold {k N : ℕ} (spec : FactorSpec k N) (α : ℝ)
    (hN : 2 ≤ N) (hα_W : Wlevel (k + 1) N ≤ α) (hα_sq : spec.Vs.prod * α ^ 2 ≤ Qlevel N) :
    Theta N (α :: spec.Vs) =
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        ∑ p ∈ primeBand N (α / Δgrid N) α, ThetaTerm N (d * p) := by
  have h := Theta_insertAlpha_unfold spec α hN hα_W hα_sq
  have hperm : Theta N (spec.insertAlpha α hN hα_W hα_sq).Vs = Theta N (α :: spec.Vs) := by
    rw [Theta_eq_sum_ThetaTerm, Theta_eq_sum_ThetaTerm]
    exact Finset.sum_congr rfl fun d _ => by rw [spec.insertAlpha_sigmaWeight α hN hα_W hα_sq d]
  exact hperm.symm.trans h

lemma Phi_cons_le_of_H_kN {k N₀ N : ℕ} {s_val α : ℝ}
    (hs1 : 1 ≤ s_val) (hs10 : s_val ≤ 10) (hN2 : 2 ≤ N) (hN : N₀ ≤ N) (hEven : Even N)
    (spec : FactorSpec k N) (hα_W : Wlevel (k + 1) N ≤ α)
    (hα_sq : spec.Vs.prod * α ^ 2 ≤ Qlevel N) (hΘ : 0 < Theta N (α :: spec.Vs)) :
    Phi N (α :: spec.Vs) s_val ≤ (A_sieve s_val - H_kN (k + 1) N₀ s_val) * Theta N (α :: spec.Vs) := by
  let spec' := spec.insertAlpha α hN2 hα_W hα_sq
  have hPhi : Phi N spec'.Vs s_val = Phi N (α :: spec.Vs) s_val := by
    unfold Phi; exact Finset.sum_congr rfl fun d _ => by rw [spec.insertAlpha_sigmaWeight α hN2 hα_W hα_sq d]
  have hTh : Theta N spec'.Vs = Theta N (α :: spec.Vs) := by
    rw [Theta_eq_sum_ThetaTerm, Theta_eq_sum_ThetaTerm]
    exact Finset.sum_congr rfl fun d _ => by rw [spec.insertAlpha_sigmaWeight α hN2 hα_W hα_sq d]
  rw [← hPhi, ← hTh]
  exact Phi_le_of_H_kN hs1 hs10 hN hEven spec' (hTh.symm ▸ hΘ)

lemma Phi_cons_ge_of_h_kN {k N₀ N : ℕ} {s_val α : ℝ}
    (hN2 : 2 ≤ N) (hN : N₀ ≤ N) (hEven : Even N)
    (spec : FactorSpec k N) (hα_W : Wlevel (k + 1) N ≤ α)
    (hα_sq : spec.Vs.prod * α ^ 2 ≤ Qlevel N) (hΘ : 0 < Theta N (α :: spec.Vs)) :
    (a_sieve s_val + h_kN (k + 1) N₀ s_val) * Theta N (α :: spec.Vs) ≤ Phi N (α :: spec.Vs) s_val := by
  let spec' := spec.insertAlpha α hN2 hα_W hα_sq
  have hPhi : Phi N spec'.Vs s_val = Phi N (α :: spec.Vs) s_val := by
    unfold Phi; exact Finset.sum_congr rfl fun d _ => by rw [spec.insertAlpha_sigmaWeight α hN2 hα_W hα_sq d]
  have hTh : Theta N spec'.Vs = Theta N (α :: spec.Vs) := by
    rw [Theta_eq_sum_ThetaTerm, Theta_eq_sum_ThetaTerm]
    exact Finset.sum_congr rfl fun d _ => by rw [spec.insertAlpha_sigmaWeight α hN2 hα_W hα_sq d]
  rw [← hPhi, ← hTh]
  exact Phi_ge_of_h_kN hN hEven spec' (hTh.symm ▸ hΘ)

lemma Theta_cons_pos_of_insert {k N : ℕ} (hN2 : 2 ≤ N) (spec : FactorSpec k N) (α : ℝ)
    (hα_W : Wlevel (k + 1) N ≤ α) (hα_sq : spec.Vs.prod * α ^ 2 ≤ Qlevel N)
    (hpos : ∀ spec' : FactorSpec (k + 1) N, 0 < Theta N spec'.Vs) :
    0 < Theta N (α :: spec.Vs) := by
  let spec' := spec.insertAlpha α hN2 hα_W hα_sq
  have hTh : Theta N spec'.Vs = Theta N (α :: spec.Vs) := by
    rw [Theta_eq_sum_ThetaTerm, Theta_eq_sum_ThetaTerm]
    exact Finset.sum_congr rfl fun d _ => by rw [spec.insertAlpha_sigmaWeight α hN2 hα_W hα_sq d]
  rw [← hTh]
  exact hpos spec'

lemma primeBand_grid_biUnion {N : ℕ} (hN : 2 ≤ N) {Vbar s' : ℝ} (hV : 0 < Vbar)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (Finset.Icc a b).biUnion (fun j =>
        primeBand N (gridAlpha N Vbar s' j / Δgrid N) (gridAlpha N Vbar s' j)) =
      primeBand N (gridAlpha N Vbar s' (a - 1)) (gridAlpha N Vbar s' b) := by
  have hsm := gridAlpha_strictMono hN hV (s' := s')
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_Icc, primeBand, Finset.mem_filter]
  constructor
  · rintro ⟨j, ⟨haj, hjb⟩, hI, hpP, hp2, hpnd, hlo, hhi⟩
    have hj1 : j = (j - 1) + 1 := by omega
    rw [hj1, gridAlpha_div_Δ N hN] at hlo
    refine ⟨hI, hpP, hp2, hpnd, ?_, ?_⟩
    · exact (hsm.monotone (by omega : a - 1 ≤ j - 1)).trans hlo
    · exact lt_of_lt_of_le hhi (hsm.monotone hjb)
  · rintro ⟨hI, hpP, hp2, hpnd, hlo, hhi⟩
    have hex : ∃ j ∈ Finset.Icc a b,
        gridAlpha N Vbar s' (j - 1) ≤ (p : ℝ) ∧ (p : ℝ) < gridAlpha N Vbar s' j := by
      clear hI hpP hp2 hpnd
      induction b, hab using Nat.le_induction with
      | base => exact ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, hlo, hhi⟩
      | succ m hm ih =>
        by_cases hlt : (p : ℝ) < gridAlpha N Vbar s' m
        · obtain ⟨j, hjI, hjlo, hjhi⟩ := ih hlt
          exact ⟨j, Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp hjI).1, (Finset.mem_Icc.mp hjI).2.trans (Nat.le_succ m)⟩,
            hjlo, hjhi⟩
        · push Not at hlt
          exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by simpa using hlt, hhi⟩
    obtain ⟨j, hjI, hjlo, hjhi⟩ := hex
    rcases Finset.mem_Icc.mp hjI with ⟨haj, hjb⟩
    have hj1 : j = (j - 1) + 1 := by omega
    refine ⟨j, ⟨haj, hjb⟩, hI, hpP, hp2, hpnd, ?_, hjhi⟩
    rw [hj1, gridAlpha_div_Δ N hN]
    exact hjlo

lemma primeBand_grid_pairwiseDisjoint {N : ℕ} (hN : 2 ≤ N) {Vbar s' : ℝ} (hV : 0 < Vbar)
    (a b : ℕ) (ha : 1 ≤ a) :
    ((Finset.Icc a b : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun j => primeBand N (gridAlpha N Vbar s' j / Δgrid N) (gridAlpha N Vbar s' j)) := by
  have hsm := gridAlpha_strictMono hN hV (s' := s')
  intro j₁ hj₁ j₂ hj₂ hne
  rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
  refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
  have h1 := (Finset.mem_filter.mp hp₁).2.2.2.2
  have h2 := (Finset.mem_filter.mp hp₂).2.2.2.2
  have h1a : gridAlpha N Vbar s' (j₁ - 1) ≤ (p : ℝ) := by
    have := h1.1; rw [show j₁ = (j₁ - 1) + 1 by omega, gridAlpha_div_Δ N hN] at this; exact this
  have h2a : gridAlpha N Vbar s' (j₂ - 1) ≤ (p : ℝ) := by
    have := h2.1; rw [show j₂ = (j₂ - 1) + 1 by omega, gridAlpha_div_Δ N hN] at this; exact this
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : gridAlpha N Vbar s' j₁ ≤ gridAlpha N Vbar s' (j₂ - 1) := hsm.monotone (by omega)
    linarith [h1.2, h2a]
  · have : gridAlpha N Vbar s' j₂ ≤ gridAlpha N Vbar s' (j₁ - 1) := hsm.monotone (by omega)
    linarith [h2.2, h1a]

lemma sum_grid_primeBand_eq {N : ℕ} (hN : 2 ≤ N) {Vbar s' : ℝ} (hV : 0 < Vbar)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc a b,
      ∑ p ∈ primeBand N (gridAlpha N Vbar s' j / Δgrid N) (gridAlpha N Vbar s' j), g p =
    ∑ p ∈ primeBand N (gridAlpha N Vbar s' (a - 1)) (gridAlpha N Vbar s' b), g p := by
  rw [← Finset.sum_biUnion (primeBand_grid_pairwiseDisjoint hN hV a b ha),
    primeBand_grid_biUnion hN hV ha hab]

lemma siftBand_eq_primeBand_filter {N d : ℕ} {lo hi : ℝ} (hhi : hi ≤ (N : ℝ)) :
    siftBand N d lo hi = (primeBand N lo hi).filter (fun p => ¬ p ∣ d) := by
  ext p
  simp only [mem_siftBand, primeBand, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hpP, hp2, hpnd, hlo, hhi'⟩
    have hndN : ¬ p ∣ N := fun h => hpnd (dvd_mul_of_dvd_left h d)
    have hndd : ¬ p ∣ d := fun h => hpnd (dvd_mul_of_dvd_right h N)
    have hpN : p ≤ N := by exact_mod_cast (lt_of_lt_of_le hhi' hhi).le
    exact ⟨⟨⟨hpP.one_le, hpN⟩, hpP, hp2, hndN, hlo, hhi'⟩, hndd⟩
  · rintro ⟨⟨_, hpP, hp2, hndN, hlo, hhi'⟩, hndd⟩
    refine ⟨hpP, hp2, ?_, hlo, hhi'⟩
    rw [hpP.dvd_mul]; rintro (h | h) <;> [exact hndN h; exact hndd h]

lemma primeBand_split_dvd {N d : ℕ} {lo hi : ℝ} (hhi : hi ≤ (N : ℝ)) (g : ℕ → ℝ) :
    ∑ p ∈ primeBand N lo hi, g p =
      (∑ p ∈ siftBand N d lo hi, g p) +
      ∑ p ∈ (primeBand N lo hi).filter (fun p => p ∣ d), g p := by
  rw [siftBand_eq_primeBand_filter hhi, add_comm]
  exact (Finset.sum_filter_add_sum_filter_not (primeBand N lo hi) (fun p => p ∣ d) g).symm

/-- Thin-strip prime reciprocal sum bound for `[Y, Y * (Δgrid N)^m)` with a `(log N)^{-2}` saving. -/
lemma thin_strip_prime_recip_le {α ε : ℝ} (hα : 0 < α) (m : ℕ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ Y : ℝ,
      (N : ℝ) ^ α ≤ Y → Y * (Δgrid N) ^ m ≤ (N : ℝ) →
      ∑ p ∈ (Finset.Ico (Nat.ceil Y) (Nat.ceil (Y * (Δgrid N) ^ m))).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ) ≤ ε / (Real.log (N : ℝ)) ^ 2 := by
  obtain ⟨C, hC, N₁, hN₁4, hstrip⟩ := prime_recip_thin_strip_le hα
  set L₀ : ℝ := max (max 2 (2 * (m : ℝ) + 1)) (C * (2 * (m : ℝ) + 2) / ε + 1)
  set N₂ : ℕ := max 4 (Nat.ceil (Real.exp L₀))
  refine ⟨max N₁ N₂, le_trans hN₁4 (le_max_left _ _), fun N hN Y hYlo hYhi => ?_⟩
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN₂ : N₂ ≤ N := (le_max_right _ _).trans hN
  have hN4 : 4 ≤ N := hN₁4.trans hN₁
  have hN2 : 2 ≤ N := by omega
  have hlogN_ge_L0 : L₀ ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp L₀ ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN₂)
    calc L₀ = Real.log (Real.exp L₀) := (Real.log_exp _).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) h1
  have hlogN_ge2 : 2 ≤ Real.log (N : ℝ) :=
    ((le_max_left 2 _).trans (le_max_left _ _)).trans hlogN_ge_L0
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have h2m_le : 2 * (m : ℝ) ≤ (Real.log (N : ℝ)) ^ 4 := by
    have h1 : 2 * (m : ℝ) ≤ Real.log (N : ℝ) := by
      have := ((le_max_right 2 _).trans (le_max_left _ _)).trans hlogN_ge_L0
      linarith
    exact h1.trans (le_self_pow₀ (by linarith) (by omega : 4 ≠ 0))
  set η : ℝ := (Δgrid N) ^ m - 1
  have hη_nn : 0 ≤ η := sub_nonneg.mpr (one_le_pow₀ (Δgrid_gt_one hN2).le)
  have hη_le : η ≤ 2 * (m : ℝ) / (Real.log (N : ℝ)) ^ 4 := Δgrid_pow_sub_one_le hN2 h2m_le
  have hη_le1 : η ≤ 1 := hη_le.trans ((div_le_one (by positivity)).mpr h2m_le)
  have hYhi' : Y * (1 + η) ≤ (N : ℝ) := by simpa [η] using hYhi
  have hst := hstrip N hN₁ Y η hYlo hη_nn hYhi'
  have heq_set : Y * (1 + η) = Y * (Δgrid N) ^ m := by dsimp [η]; ring
  rw [heq_set] at hst
  have hrpow20 : (Real.log (N : ℝ)) ^ (-(20 : ℝ)) ≤ 1 / (Real.log (N : ℝ)) ^ 5 := by
    rw [Real.rpow_neg hlogN_pos.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, ← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by linarith) (by omega : 5 ≤ 20))
  have hterm1 : η / Real.log (N : ℝ) ≤ 2 * (m : ℝ) / (Real.log (N : ℝ)) ^ 5 := by
    calc η / Real.log (N : ℝ)
        ≤ (2 * (m : ℝ) / (Real.log (N : ℝ)) ^ 4) / Real.log (N : ℝ) :=
          div_le_div_of_nonneg_right hη_le hlogN_pos.le
      _ = 2 * (m : ℝ) / (Real.log (N : ℝ)) ^ 5 := by ring
  have hterm2 : (1 + η) * (Real.log (N : ℝ)) ^ (-(20 : ℝ)) ≤ 2 / (Real.log (N : ℝ)) ^ 5 := by
    calc (1 + η) * (Real.log (N : ℝ)) ^ (-(20 : ℝ))
        ≤ 2 * (1 / (Real.log (N : ℝ)) ^ 5) :=
          mul_le_mul (by linarith) hrpow20 (Real.rpow_nonneg hlogN_pos.le _) (by norm_num)
      _ = 2 / (Real.log (N : ℝ)) ^ 5 := by ring
  have hlog3 : C * (2 * (m : ℝ) + 2) / ε ≤ (Real.log (N : ℝ)) ^ 3 := by
    have h1 : C * (2 * (m : ℝ) + 2) / ε ≤ Real.log (N : ℝ) := by
      have := (le_max_right _ _).trans hlogN_ge_L0
      linarith
    exact h1.trans (le_self_pow₀ (by linarith) (by omega : 3 ≠ 0))
  have hC_le : C * (2 * (m : ℝ) + 2) ≤ ε * (Real.log (N : ℝ)) ^ 3 := by
    linarith [(div_le_iff₀ hε).mp hlog3]
  calc ∑ p ∈ (Finset.Ico (Nat.ceil Y) (Nat.ceil (Y * (Δgrid N) ^ m))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
      ≤ C * (η / Real.log (N : ℝ) + (1 + η) * (Real.log (N : ℝ)) ^ (-(20 : ℝ))) := hst
    _ ≤ C * (2 * (m : ℝ) / (Real.log (N : ℝ)) ^ 5 + 2 / (Real.log (N : ℝ)) ^ 5) :=
        mul_le_mul_of_nonneg_left (by linarith) hC.le
    _ = C * (2 * (m : ℝ) + 2) / (Real.log (N : ℝ)) ^ 5 := by ring
    _ ≤ (ε * (Real.log (N : ℝ)) ^ 3) / (Real.log (N : ℝ)) ^ 5 :=
        div_le_div_of_nonneg_right hC_le (by positivity)
    _ = ε / (Real.log (N : ℝ)) ^ 2 := by field_simp [hlogN_pos.ne']

lemma siftBand_subset_Ico_primes {N d : ℕ} {lo hi hi' : ℝ} (hhi : hi ≤ hi') :
    siftBand N d lo hi ⊆ (Finset.Ico (Nat.ceil lo) (Nat.ceil hi')).filter Nat.Prime := by
  intro p hp
  rcases mem_siftBand.mp hp with ⟨hpP, _, _, hlo, hlt⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
    ⟨Nat.ceil_le.mpr hlo, Nat.lt_ceil.mpr (lt_of_lt_of_le hlt hhi)⟩, hpP⟩

lemma sum_dvd_siftCount_le_ThetaTerm {k N d : ℕ} {α lo hi : ℝ}
    (hN : 4 ≤ N) (spec : FactorSpec k N) (hd : d ∈ Finset.Icc 1 N)
    (hw : sigmaWeight N spec.Vs d ≠ 0) (hlo : (N : ℝ) ^ α ≤ lo) (z : ℕ → ℝ) :
    ∑ p ∈ (primeBand N lo hi).filter (fun p => p ∣ d), siftCount N (d * p) (z p) ≤
      ((k : ℝ) * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ α) * ThetaTerm N d := by
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hVpos : ∀ V ∈ spec.Vs, 0 < V := fun V hV => (Wlevel_pos k hN1).trans_le (spec.ge_W V hV)
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hNα_pos : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hNpos α
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hT_ge := ThetaTerm_ge_N_div hN spec hd hw
  have hsub : (primeBand N lo hi).filter (fun p => p ∣ d) ⊆ d.primeFactors := fun p hp => by
    rcases Finset.mem_filter.mp hp with ⟨hpB, hpd⟩
    exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hpB).2.1, hpd, by omega⟩
  have hcard : ((primeBand N lo hi).filter (fun p => p ∣ d)).card ≤ k :=
    (Finset.card_le_card hsub).trans ((sigmaWeight_primeFactors_card_le hN2 spec.Vs hVpos hw).trans spec.len_le)
  calc ∑ p ∈ (primeBand N lo hi).filter (fun p => p ∣ d), siftCount N (d * p) (z p)
      ≤ ∑ _p ∈ (primeBand N lo hi).filter (fun p => p ∣ d),
          ((Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ α) * ThetaTerm N d := by
        refine Finset.sum_le_sum fun p hp => ?_
        rcases Finset.mem_filter.mp hp with ⟨hpB, _⟩
        have hpP : p.Prime := (Finset.mem_filter.mp hpB).2.1
        have hp_ge : (N : ℝ) ^ α ≤ (p : ℝ) := hlo.trans (Finset.mem_filter.mp hpB).2.2.2.2.1
        calc siftCount N (d * p) (z p)
            ≤ (N : ℝ) / ((d * p : ℕ) : ℝ) := siftCount_le_N_div hN (Nat.mul_pos hd1 hpP.pos) _
          _ = ((N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 2)) * ((Real.log (N : ℝ)) ^ 2 / (p : ℝ)) := by
              rw [Nat.cast_mul]; field_simp [hd_pos.ne', hlogN.ne', (show (p : ℝ) ≠ 0 by exact_mod_cast hpP.ne_zero)]
          _ ≤ ThetaTerm N d * ((Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ α) :=
              mul_le_mul hT_ge (div_le_div_of_nonneg_left (sq_nonneg _) hNα_pos hp_ge)
                (by positivity) (ThetaTerm_nonneg hN2 spec hw)
          _ = ((Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ α) * ThetaTerm N d := mul_comm _ _
    _ = ((((primeBand N lo hi).filter (fun p => p ∣ d)).card : ℕ) : ℝ) *
          (((Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ α) * ThetaTerm N d) := by simp [nsmul_eq_mul]
    _ ≤ (k : ℝ) * (((Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ α) * ThetaTerm N d) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
          (mul_nonneg (by positivity) (ThetaTerm_nonneg hN2 spec hw))
    _ = ((k : ℝ) * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ α) * ThetaTerm N d := by ring

lemma sum_dvd_ThetaTerm_le {k N d : ℕ} {α lo hi : ℝ}
    (hN : 2 ≤ N) (spec : FactorSpec k N) (hd : d ∈ Finset.Icc 1 N)
    (hw : sigmaWeight N spec.Vs d ≠ 0) (hlo4 : 4 ≤ lo) (hloα : (N : ℝ) ^ α ≤ lo)
    (hhi_sq : hi ^ 2 ≤ dBar N d) :
    ∑ p ∈ (primeBand N lo hi).filter (fun p => p ∣ d), ThetaTerm N (d * p) ≤
      (4 * (k : ℝ) / (N : ℝ) ^ α) * ThetaTerm N d := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hVpos : ∀ V ∈ spec.Vs, 0 < V := fun V hV => (Wlevel_pos k hN1).trans_le (spec.ge_W V hV)
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hNα_pos : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hNpos α
  have hdBar_gt1 : 1 < dBar N d := lt_of_lt_of_le
    (by unfold Wlevel; exact Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < N)) (pow_pos δ₀_pos _))
    (dBar_ge_W hN spec hw)
  have hsub : (primeBand N lo hi).filter (fun p => p ∣ d) ⊆ d.primeFactors := fun p hp => by
    rcases Finset.mem_filter.mp hp with ⟨hpB, hpd⟩
    exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hpB).2.1, hpd, by omega⟩
  have hcard : ((primeBand N lo hi).filter (fun p => p ∣ d)).card ≤ k :=
    (Finset.card_le_card hsub).trans ((sigmaWeight_primeFactors_card_le hN spec.Vs hVpos hw).trans spec.len_le)
  calc ∑ p ∈ (primeBand N lo hi).filter (fun p => p ∣ d), ThetaTerm N (d * p)
      ≤ ∑ _p ∈ (primeBand N lo hi).filter (fun p => p ∣ d),
          (4 / (N : ℝ) ^ α) * ThetaTerm N d := by
        refine Finset.sum_le_sum fun p hp => ?_
        rcases Finset.mem_filter.mp hp with ⟨hpB, hpd⟩
        rcases Finset.mem_filter.mp hpB with ⟨_, hpP, hp2, _, hplo, hphi⟩
        have hpsq : (p : ℝ) ^ 2 ≤ dBar N d :=
          (pow_le_pow_left₀ (Nat.cast_nonneg p) hphi.le 2).trans hhi_sq
        have hp4 : (4 : ℝ) ≤ (p : ℝ) := hlo4.trans hplo
        have hinv : 2 / ((p : ℝ) - 1) ≤ 4 / (N : ℝ) ^ α := by
          have h1 : 2 / ((p : ℝ) - 1) ≤ 4 / (p : ℝ) := by
            rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
          exact h1.trans (div_le_div_of_nonneg_left (by norm_num) hNα_pos (hloα.trans hplo))
        exact (ThetaTerm_mul_prime_dvd_le hN hd1 hpP hp2 hpd hdBar_gt1 hpsq).trans
          (mul_le_mul_of_nonneg_right hinv (ThetaTerm_nonneg hN spec hw))
    _ = ((((primeBand N lo hi).filter (fun p => p ∣ d)).card : ℕ) : ℝ) *
          ((4 / (N : ℝ) ^ α) * ThetaTerm N d) := by simp [nsmul_eq_mul]
    _ ≤ (k : ℝ) * ((4 / (N : ℝ) ^ α) * ThetaTerm N d) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
          (mul_nonneg (by positivity) (ThetaTerm_nonneg hN spec hw))
    _ = (4 * (k : ℝ) / (N : ℝ) ^ α) * ThetaTerm N d := by ring

/-- Shared grid-threshold lemma giving all uniform asymptotic bounds on `Vbar`, `α_j`, and `r`. -/
structure GridReady (k N : ℕ) (spec : FactorSpec k N) (s s' δ : ℝ) : Prop where
  hlogN_ge4 : 4 ≤ Real.log (N : ℝ)
  hV_gt1 : 1 < Qlevel N / spec.Vs.prod
  hV_le_N : Qlevel N / spec.Vs.prod ≤ (N : ℝ)
  hlog_ratio : 10 * ((k : ℝ) + 12) * Real.log (Δgrid N) / Real.log (Qlevel N / spec.Vs.prod) ≤ δ
  hr_ge : k + 2 ≤ gridTopIdx N (Qlevel N / spec.Vs.prod) s s'
  hα0_ge_N : (N : ℝ) ^ (δ₀ ^ (1 + k) / 10) ≤ gridAlpha N (Qlevel N / spec.Vs.prod) s' 0
  hα0_ge4 : 4 ≤ gridAlpha N (Qlevel N / spec.Vs.prod) s' 0
  hαr_le_V : gridAlpha N (Qlevel N / spec.Vs.prod) s' (gridTopIdx N (Qlevel N / spec.Vs.prod) s s') ≤
      (Qlevel N / spec.Vs.prod) ^ (1 / s)
  hαr_le_N : gridAlpha N (Qlevel N / spec.Vs.prod) s' (gridTopIdx N (Qlevel N / spec.Vs.prod) s s') ≤ (N : ℝ)
  hαr_sq_le_V : (gridAlpha N (Qlevel N / spec.Vs.prod) s'
      (gridTopIdx N (Qlevel N / spec.Vs.prod) s s')) ^ 2 ≤ Qlevel N / spec.Vs.prod
  hαr_mul_le_N : gridAlpha N (Qlevel N / spec.Vs.prod) s'
      (gridTopIdx N (Qlevel N / spec.Vs.prod) s s') * (Δgrid N) ^ (k + 1) ≤ (N : ℝ)
  hα0_mul_le_N : gridAlpha N (Qlevel N / spec.Vs.prod) s' 0 * (Δgrid N) ^ k ≤ (N : ℝ)

lemma exists_gridReady (k : ℕ) {s s' δ : ℝ}
    (hs : 2 ≤ s) (hss' : s < s') (hs' : s' ≤ 10) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ∃ N_grid : ℕ, 4 ≤ N_grid ∧ ∀ N : ℕ, N_grid ≤ N → ∀ spec : FactorSpec k N,
      GridReady k N spec s s' δ := by
  set α_w : ℝ := δ₀ ^ (1 + k)
  have hαw_pos : 0 < α_w := pow_pos δ₀_pos _
  set α_p : ℝ := α_w / 10
  have hαp_pos : 0 < α_p := by dsimp [α_p]; positivity
  have hdiff_pos : 0 < 1 / s - 1 / s' := sub_pos.mpr (one_div_lt_one_div_of_lt (by linarith) hss')
  set L_grid : ℝ := max (max 4 ((10 * ((k : ℝ) + 12) / (α_w * δ)) + 1))
    (max ((((k : ℝ) + 3) / ((1 / s - 1 / s') * α_w)) + 1) (Real.log 4 / α_p + 1))
  set N_grid : ℕ := max 4 (Nat.ceil (Real.exp L_grid))
  refine ⟨N_grid, le_max_left _ _, fun N hN spec => ?_⟩
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogN_ge_L : L_grid ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp L_grid ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
    calc L_grid = Real.log (Real.exp L_grid) := (Real.log_exp _).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) h1
  have hlogN_ge4 : 4 ≤ Real.log (N : ℝ) :=
    ((le_max_left 4 _).trans (le_max_left _ _)).trans hlogN_ge_L
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := by linarith
  set Vbar : ℝ := Qlevel N / spec.Vs.prod
  have hV_ge_W : (N : ℝ) ^ α_w ≤ Vbar := spec.Vbar_ge_W hN1
  have hV_le_N : Vbar ≤ (N : ℝ) := by
    have hV1 : 1 ≤ spec.Vs.prod := by
      have h1 : ∀ l : List ℝ, (∀ x ∈ l, 1 ≤ x) → 1 ≤ l.prod := fun l => by
        induction l with
        | nil => intro _; simp
        | cons a t ih =>
          intro h; simp only [List.prod_cons]
          have := h a List.mem_cons_self
          have := ih fun x hx => h x (List.mem_cons_of_mem a hx); nlinarith
      exact h1 spec.Vs fun V hV => (Wlevel_ge_one k hN1).trans (spec.ge_W V hV)
    exact (div_le_self (Qlevel_pos hN1).le hV1).trans (Qlevel_le_self hN1)
  have hV_gt1 : 1 < Vbar := lt_of_lt_of_le (Real.one_lt_rpow hNgt1 hαw_pos) hV_ge_W
  have hlogV_ge : α_w * Real.log (N : ℝ) ≤ Real.log Vbar := by
    calc α_w * Real.log (N : ℝ) = Real.log ((N : ℝ) ^ α_w) := (Real.log_rpow hNpos α_w).symm
      _ ≤ Real.log Vbar := Real.log_le_log (Real.rpow_pos_of_pos hNpos _) hV_ge_W
  have hlogV_pos : 0 < Real.log Vbar := Real.log_pos hV_gt1
  have hlogΔ_pos : 0 < Real.log (Δgrid N) := Real.log_pos (Δgrid_gt_one hN2)
  have hlogΔ_le : Real.log (Δgrid N) ≤ 1 / (Real.log (N : ℝ)) ^ 4 := log_Δgrid_le hN2
  have hlog_ratio : 10 * ((k : ℝ) + 12) * Real.log (Δgrid N) / Real.log Vbar ≤ δ := by
    have h1 : 10 * ((k : ℝ) + 12) / (α_w * δ) ≤ Real.log (N : ℝ) := by
      have := ((le_max_right 4 _).trans (le_max_left _ _)).trans hlogN_ge_L; linarith
    have h2 : 10 * ((k : ℝ) + 12) / (α_w * δ) ≤ (Real.log (N : ℝ)) ^ 5 :=
      h1.trans (le_self_pow₀ hlogN_ge1 (by omega : 5 ≠ 0))
    have h3 : 10 * ((k : ℝ) + 12) ≤ δ * (α_w * (Real.log (N : ℝ)) ^ 5) := by
      have := (div_le_iff₀ (mul_pos hαw_pos hδ0)).mp h2; linarith
    rw [div_le_iff₀ hlogV_pos]
    calc 10 * ((k : ℝ) + 12) * Real.log (Δgrid N)
        ≤ 10 * ((k : ℝ) + 12) * (1 / (Real.log (N : ℝ)) ^ 4) :=
          mul_le_mul_of_nonneg_left hlogΔ_le (by positivity)
      _ = 10 * ((k : ℝ) + 12) / (Real.log (N : ℝ)) ^ 4 := by ring
      _ ≤ (δ * (α_w * (Real.log (N : ℝ)) ^ 5)) / (Real.log (N : ℝ)) ^ 4 :=
          div_le_div_of_nonneg_right h3 (by positivity)
      _ = δ * (α_w * Real.log (N : ℝ)) := by field_simp [hlogN_pos.ne']
      _ ≤ δ * Real.log Vbar := mul_le_mul_of_nonneg_left hlogV_ge hδ0.le
  have hr_ge : k + 2 ≤ gridTopIdx N Vbar s s' := by
    have h1 : ((k : ℝ) + 3) / ((1 / s - 1 / s') * α_w) ≤ Real.log (N : ℝ) := by
      have := ((le_max_left _ _).trans (le_max_right _ _)).trans hlogN_ge_L; linarith
    have h2 : ((k : ℝ) + 3) / ((1 / s - 1 / s') * α_w) ≤ (Real.log (N : ℝ)) ^ 5 :=
      h1.trans (le_self_pow₀ hlogN_ge1 (by omega : 5 ≠ 0))
    have h3 : (k : ℝ) + 2 ≤ (1 / s - 1 / s') * Real.log Vbar / Real.log (Δgrid N) := by
      have hmul : (k : ℝ) + 3 ≤ (1 / s - 1 / s') * (α_w * (Real.log (N : ℝ)) ^ 5) := by
        have := (div_le_iff₀ (mul_pos hdiff_pos hαw_pos)).mp h2; linarith
      rw [le_div_iff₀ hlogΔ_pos]
      calc ((k : ℝ) + 2) * Real.log (Δgrid N)
          ≤ ((k : ℝ) + 3) * (1 / (Real.log (N : ℝ)) ^ 4) :=
            mul_le_mul (by linarith) hlogΔ_le hlogΔ_pos.le (by positivity)
        _ ≤ (1 / s - 1 / s') * (α_w * (Real.log (N : ℝ)) ^ 5) * (1 / (Real.log (N : ℝ)) ^ 4) :=
            mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = (1 / s - 1 / s') * (α_w * Real.log (N : ℝ)) := by field_simp [hlogN_pos.ne']
        _ ≤ (1 / s - 1 / s') * Real.log Vbar := mul_le_mul_of_nonneg_left hlogV_ge hdiff_pos.le
    exact Nat.le_floor (by push_cast; exact h3)
  have hα0_ge_N : (N : ℝ) ^ α_p ≤ gridAlpha N Vbar s' 0 := by
    rw [gridAlpha_zero]
    calc (N : ℝ) ^ α_p = ((N : ℝ) ^ α_w) ^ (1 / 10 : ℝ) := by
          dsimp [α_p]; rw [← Real.rpow_mul hNpos.le]; congr 1; ring
      _ ≤ Vbar ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) hV_ge_W (by norm_num)
      _ ≤ Vbar ^ (1 / s') :=
          Real.rpow_le_rpow_of_exponent_le hV_gt1.le (one_div_le_one_div_of_le (by linarith) hs')
  have hα0_ge4 : 4 ≤ gridAlpha N Vbar s' 0 := by
    have h1 : Real.log 4 / α_p ≤ Real.log (N : ℝ) := by
      have := ((le_max_right _ _).trans (le_max_right _ _)).trans hlogN_ge_L; linarith
    have h2 : Real.log 4 ≤ Real.log ((N : ℝ) ^ α_p) := by
      rw [Real.log_rpow hNpos]; linarith [(div_le_iff₀ hαp_pos).mp h1]
    exact ((Real.log_le_log_iff (by norm_num) (by positivity)).mp h2).trans hα0_ge_N
  set r := gridTopIdx N Vbar s s'
  have hαr_le_V : gridAlpha N Vbar s' r ≤ Vbar ^ (1 / s) :=
    gridAlpha_le_of_le_top hN2 hV_gt1 (by linarith) hss' le_rfl
  have hαr_le_N : gridAlpha N Vbar s' r ≤ (N : ℝ) :=
    hαr_le_V.trans ((Real.rpow_le_self_of_one_le hV_gt1.le
      (by rw [div_le_one (by linarith)]; linarith)).trans hV_le_N)
  have hαr_nn : 0 ≤ gridAlpha N Vbar s' r :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (pow_nonneg (Δgrid_pos hN2).le _)
  have hαr_sq_le_V : (gridAlpha N Vbar s' r) ^ 2 ≤ Vbar := by
    calc (gridAlpha N Vbar s' r) ^ 2 ≤ (Vbar ^ (1 / s)) ^ 2 := pow_le_pow_left₀ hαr_nn hαr_le_V 2
      _ = Vbar ^ (2 / s) := by
          rw [← Real.rpow_natCast (Vbar ^ (1 / s)) 2, ← Real.rpow_mul (by linarith)]; congr 1; push_cast; ring
      _ ≤ Vbar ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hV_gt1.le ((div_le_one (by linarith)).mpr hs)
      _ = Vbar := Real.rpow_one _
  have hαr_mul_le_N : gridAlpha N Vbar s' r * (Δgrid N) ^ (k + 1) ≤ (N : ℝ) := by
    have hΔ1 : (Δgrid N) ^ (k + 1) ≤ Real.exp 1 := by
      have h1' : 10 * ((k : ℝ) + 12) / (α_w * δ) ≤ Real.log (N : ℝ) := by
        have := ((le_max_right 4 _).trans (le_max_left _ _)).trans hlogN_ge_L; linarith
      have hαw_le1 : α_w ≤ 1 := pow_le_one₀ δ₀_pos.le (by unfold δ₀; norm_num)
      have h2' : 10 * ((k : ℝ) + 12) ≤ Real.log (N : ℝ) := by
        have hαδ_le1 : α_w * δ ≤ 1 := by nlinarith only [hαw_le1, hδ1, hδ0, hαw_pos]
        have h3' := (div_le_iff₀ (mul_pos hαw_pos hδ0)).mp h1'
        nlinarith only [h3', hαδ_le1, hlogN_pos]
      have h4 : 10 * ((k : ℝ) + 12) ≤ (Real.log (N : ℝ)) ^ 4 :=
        h2'.trans (le_self_pow₀ hlogN_ge1 (by omega : 4 ≠ 0))
      have hkk : ((k + 1 : ℕ) : ℝ) ≤ 10 * ((k : ℝ) + 12) := by push_cast; linarith
      have hlog_le1 : ((k + 1 : ℕ) : ℝ) * Real.log (Δgrid N) ≤ 1 := by
        calc ((k + 1 : ℕ) : ℝ) * Real.log (Δgrid N)
            ≤ 10 * ((k : ℝ) + 12) * (1 / (Real.log (N : ℝ)) ^ 4) :=
              mul_le_mul hkk hlogΔ_le hlogΔ_pos.le (by positivity)
          _ = 10 * ((k : ℝ) + 12) / (Real.log (N : ℝ)) ^ 4 := by ring
          _ ≤ 1 := (div_le_one (by positivity)).mpr h4
      rw [← Real.log_le_log_iff (pow_pos (Δgrid_pos hN2) _) (Real.exp_pos 1), Real.log_pow, Real.log_exp]
      exact hlog_le1
    have hVsqrt : Vbar ^ (1 / s) * Real.exp 1 ≤ (N : ℝ) := by
      have h1 : Vbar ^ (1 / s) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
        calc Vbar ^ (1 / s) ≤ (N : ℝ) ^ (1 / s) := Real.rpow_le_rpow (by linarith) hV_le_N (by positivity)
          _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hNgt1.le (one_div_le_one_div_of_le (by norm_num) hs)
      have h2 : Real.exp 1 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
        have hN16 : (16 : ℝ) ≤ (N : ℝ) := by
          have h1' : Real.exp 4 ≤ (N : ℝ) :=
            (Real.exp_le_exp.mpr hlogN_ge4).trans (by rw [Real.exp_log hNpos])
          have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have he4 : (16 : ℝ) ≤ Real.exp 4 := by
            calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
              _ ≤ (Real.exp 1) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) he 4
              _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
          linarith
        have h4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
        calc Real.exp 1 ≤ 4 := h4
          _ = (16 : ℝ) ^ (1 / 2 : ℝ) := by
              rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hN16 (by norm_num)
      calc Vbar ^ (1 / s) * Real.exp 1
          ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul h1 h2 (Real.exp_pos 1).le (by positivity)
        _ = (N : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
    exact (mul_le_mul hαr_le_V hΔ1 (pow_nonneg (Δgrid_pos hN2).le _) (by positivity)).trans hVsqrt
  have hα0_mul_le_N : gridAlpha N Vbar s' 0 * (Δgrid N) ^ k ≤ (N : ℝ) := by
    have h1 : gridAlpha N Vbar s' 0 ≤ gridAlpha N Vbar s' r :=
      (gridAlpha_strictMono hN2 (by linarith)).monotone (Nat.zero_le r)
    have h2 : (Δgrid N) ^ k ≤ (Δgrid N) ^ (k + 1) :=
      pow_le_pow_right₀ (Δgrid_gt_one hN2).le (Nat.le_succ k)
    exact (mul_le_mul h1 h2 (pow_nonneg (Δgrid_pos hN2).le _) hαr_nn).trans hαr_mul_le_N
  exact ⟨hlogN_ge4, hV_gt1, hV_le_N, hlog_ratio, hr_ge, hα0_ge_N, hα0_ge4,
    hαr_le_V, hαr_le_N, hαr_sq_le_V, hαr_mul_le_N, hα0_mul_le_N⟩

/-! ### 2. Variable-Level 1-Prime Bounds (`S_buchstab` Upper and Lower) -/

lemma s_gap_le_delta {Vbar L D δ s' : ℝ} {k : ℕ}
    (hlogV : 0 < Real.log Vbar) (hL_ge : Real.log Vbar / s' ≤ L)
    (hD_nn : 0 ≤ D) (hs'0 : 0 < s') (hs'10 : s' ≤ 10)
    (hrat : 10 * ((k : ℝ) + 12) * D / Real.log Vbar ≤ δ) :
    (Real.log Vbar + (k : ℝ) * D) / L - Real.log Vbar / (L + D) ≤ δ := by
  have hL_pos : 0 < L := lt_of_lt_of_le (div_pos hlogV hs'0) hL_ge
  have hV_div_L : Real.log Vbar / L ≤ 10 := by
    calc Real.log Vbar / L ≤ Real.log Vbar / (Real.log Vbar / s') :=
          div_le_div_of_nonneg_left hlogV.le (div_pos hlogV hs'0) hL_ge
      _ = s' := by field_simp [hlogV.ne', hs'0.ne']
      _ ≤ 10 := hs'10
  have h1_div_L : 1 / L ≤ 10 / Real.log Vbar := by
    rw [div_le_div_iff₀ hL_pos hlogV]
    have := (div_le_iff₀ hL_pos).mp hV_div_L
    linarith
  have hrew : (Real.log Vbar + (k : ℝ) * D) / L - Real.log Vbar / (L + D) =
      ((k : ℝ) * D) * (1 / L) + (Real.log Vbar / L) * (D / (L + D)) := by
    field_simp [hL_pos.ne', (show L + D ≠ 0 by linarith)]; ring
  rw [hrew]
  have ht1 : ((k : ℝ) * D) * (1 / L) ≤ 10 * (k : ℝ) * D / Real.log Vbar := by
    calc ((k : ℝ) * D) * (1 / L) ≤ ((k : ℝ) * D) * (10 / Real.log Vbar) :=
          mul_le_mul_of_nonneg_left h1_div_L (by positivity)
      _ = 10 * (k : ℝ) * D / Real.log Vbar := by ring
  have ht2 : (Real.log Vbar / L) * (D / (L + D)) ≤ 100 * D / Real.log Vbar := by
    have hDL : D / (L + D) ≤ 10 * D / Real.log Vbar := by
      calc D / (L + D) ≤ D / L := div_le_div_of_nonneg_left hD_nn hL_pos (by linarith)
        _ = D * (1 / L) := by ring
        _ ≤ D * (10 / Real.log Vbar) := mul_le_mul_of_nonneg_left h1_div_L hD_nn
        _ = 10 * D / Real.log Vbar := by ring
    calc (Real.log Vbar / L) * (D / (L + D))
        ≤ 10 * (10 * D / Real.log Vbar) := mul_le_mul hV_div_L hDL (by positivity) (by norm_num)
      _ = 100 * D / Real.log Vbar := by ring
  have hsum_le : 10 * (k : ℝ) * D / Real.log Vbar + 100 * D / Real.log Vbar ≤
      10 * ((k : ℝ) + 12) * D / Real.log Vbar := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith) hlogV.le
  linarith


end Chen1978
