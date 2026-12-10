import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Weighted.TransferW.Defs

/-!
Block B-Min-7: the walk expansion of T_RW, the lattice basis of a fiber and avgMW as a sum of
volumes.  Copied (with the parameter changes of Transfer/Defs) from the verified module
Conjectures.Goldbach.ChowlaHadicMomentTransfer (origin/main 94ecfa98c), sections G1 to G9.
-/

namespace KcSec10.W.TR

open scoped BigOperators
open Classical
open KcThm26 (markSet Vmass AY majorArcs Family IsBump IsCutoff FiberEquiStmt)
open ChowlaMT (distInt r_rel Pset Sg repIdx apOf bpOf boxSet toNat2 bigBox cellBox mixedCells 
  mixed1D testAgree depPts natRec_path G1_merge G4_real distInt_add_int G4_distInt_shift 
  G6_prime_dvd_finset_prod G6_squarefree_prod_distinct_primes G6_mem_Pset G6_repIdx_spec 
  G6_not_dvd_both dvd_iff_line Sg_props ap_bp_not_both kappa_bounds G7_toNat2_natCast G9b_le 
  G9b_lt G9b_distInt_measurable G9b_r_rel_measurable G9b_boxSet_measurable G9b_sumfilter 
  G9b_bigBox_eq G9b_iter iter_integral_indicator G10_idx_bounds cellBox_subset G10_exists_idx 
  exists_cell G10_vol_box volume_cellBox G10_cellBox_finite G10_bigBox_finite G10_bigBox_vol 
  grid_transfer G11_coord_iff G12_cellBox_subset mixed_eq_of_inter_eq mixed_inter_le 
  mixed_iInter_le mixed_rOnly mixed1D_le_breakpoints G13_count1D G13_card_image_filter 
  G13_card_biUnion G13_card_filter_sq G13_U1 G13_U2 G13_U1_card G13_U2_card G13_cell_bounds 
  G13_F1_close G13_F2_close G13_l0_ge G13_mem mixed_boxSet_le G14_continuous_distInt 
  G14_r_rel_sub G14_r_rel_bound G14_injOn G14_level_finset G14_ell_iff G14_ell_between 
  G14_testAgree breakpoints_goodSet G15_sum_filter_congr G17_one_lt_log_of_four_le 
  G17_rpow_le_const_mul_exp G17_prod_le_prod_nonneg G17_sum_inv_primes_dyadic_le 
  G17_sum_biUnion_le_nonneg G17_sum_inv_primes_exp_interval_le G17_sum_inv_primes_quad_ge 
  G17_sum_inv_primes_exp_interval_ge G17_primeFactors_card_le_two_log G17_prod_le G18a_c G18a_add 
  G18a_mul G18a_pow G18a_powR G18a_final G18a_alg_NminB G18a_alg_base G18a_alg_SB G18a_alg_XB 
  G18b_H_of_L G18b_wt_core G18b_final_core combine_bound)

variable (P : PrmW)

theorem G1_S_fiber_snd {α : ℕ} {p : (ℕ × ℕ) × ℕ} (hp : p ∈ S_fiber P α) {v : ℕ × ℕ}
    (hv : p.1 = v) :
    p.2 ∈ v.1.divisors.filter (fun c => c ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) c) := by
  unfold S_fiber at hp
  obtain ⟨v', -, hp'⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp'
  subst hv
  exact hc

theorem G1_S_fiber_mem {α : ℕ} {v : ℕ × ℕ} (hv : v ∈ (B_D P).filter (inFiber P α)) {c : ℕ}
    (hc : c ∈ v.1.divisors.filter (fun c => c ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) c)) :
    (v, c) ∈ S_fiber P α := by
  unfold S_fiber
  exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image.mpr ⟨c, hc, rfl⟩⟩

theorem G1_inner {α : ℕ} {v : ℕ × ℕ} (hv : v ∈ (B_D P).filter (inFiber P α)) :
    ∑ c ∈ v.1.divisors.filter (fun c => c ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) c),
      ∑ c' ∈ v.1.divisors.filter (fun c => c ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) c),
        A_powW P α (2 * RR P) (v, c) (v, c') = ∑ γ' ∈ FW P (α, v), walkWtW P (α, v) γ' := by
  calc _ = ∑ c ∈ v.1.divisors.filter (fun c => c ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) c),
      ∑ c' ∈ v.1.divisors.filter (fun c => c ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) c),
        ∑ γ ∈ (Fintype.piFinset (fun _ : Fin (2 * RR P + 1) => S_fiber P α)).filter
          (fun γ => γ 0 = (v, c) ∧ γ (Fin.last (2 * RR P)) = (v, c')),
          ∏ j : Fin (2 * RR P), K_Aw P α (γ j.castSucc) (γ j.succ) := by
        refine Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun c' hc' => ?_
        unfold A_powW
        exact natRec_path (S_fiber P α) (K_Aw P α) (2 * RR P)
          (G1_S_fiber_mem P hv hc) (G1_S_fiber_mem P hv hc')
    _ = _ := by
        rw [G1_merge (Fintype.piFinset (fun _ : Fin (2 * RR P + 1) => S_fiber P α))
          (fun γ => γ 0) (fun γ => γ (Fin.last (2 * RR P))) v _
          (fun γ hγ => ⟨fun h => G1_S_fiber_snd P (Fintype.mem_piFinset.mp hγ _) h,
            fun h => G1_S_fiber_snd P (Fintype.mem_piFinset.mp hγ _) h⟩)]
        rfl

theorem TR_walks : T_RW P = ∑ t ∈ Base P, (κ_J P : ℂ) * ∑ γ' ∈ FW P t, walkWtW P t γ' := by
  calc T_RW P = ∑ α ∈ Finset.range P.H, ∑ v ∈ (B_D P).filter (inFiber P α),
        (κ_J P : ℂ) * ∑ γ' ∈ FW P (α, v), walkWtW P (α, v) γ' := by
        unfold T_RW
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun v hv => ?_
        rw [G1_inner P hv]
    _ = _ := by
        rw [Base, Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_filter]

/-! ## G2. The lattice basis of a fiber -/

theorem G2_x_pos (hP : HypW P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) : 1 ≤ t.2.1 := by
  obtain ⟨hmem, -⟩ := Finset.mem_filter.mp ht
  obtain ⟨-, hB⟩ := Finset.mem_product.mp hmem
  obtain ⟨hx, -⟩ := Finset.mem_product.mp hB
  have hx1 := (Finset.mem_Icc.mp hx).1
  have hH : (4 : ℝ) ≤ (P.H : ℝ) := by exact_mod_cast hP.hH
  have h1 : (0 : ℝ) < (P.H : ℝ) ^ P.δ := Real.rpow_pos_of_pos (by linarith) _
  have hM : (0 : ℝ) < (P.M : ℝ) := h1.trans_le hP.hM
  have hM' : 1 ≤ P.M := by exact_mod_cast hM
  have hD := hP.hD1
  have hY := hP.hY1
  have : 1 ≤ P.D * P.Y * P.M := Nat.one_le_iff_ne_zero.mpr (by positivity)
  omega

theorem zOf_spec (_hP : HypW P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) :
    (t.2.2 : ℤ) = (t.1 : ℤ) * (t.2.1 : ℤ) + (P.H : ℤ) * zOf P t ∧
      Int.gcd (t.2.1 : ℤ) (zOf P t) = 1 := by
  obtain ⟨-, hfib⟩ := Finset.mem_filter.mp ht
  refine ⟨?_, hfib.2⟩
  have h := Int.mul_ediv_cancel' hfib.1
  unfold zOf
  linarith

theorem x0Of_spec (hP : HypW P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) :
    x0Of P t < t.2.1 ∧ (t.2.1 : ℤ) ∣ zOf P t * (x0Of P t : ℤ) - 1 := by
  have hx := G2_x_pos P hP ht
  obtain ⟨-, hg⟩ := zOf_spec P hP ht
  set x := t.2.1 with hxdef
  have : NeZero x := ⟨by omega⟩
  have hab := Int.gcd_eq_gcd_ab (x : ℤ) (zOf P t)
  rw [hg] at hab
  have hunit : (zOf P t : ZMod x) * ((Int.gcdB (x : ℤ) (zOf P t) : ℤ) : ZMod x) = 1 := by
    have := congrArg (fun n : ℤ => (n : ZMod x)) hab
    simp only [Nat.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, zero_add, Int.cast_one] at this
    exact this.symm
  have hU : IsUnit (zOf P t : ZMod x) := IsUnit.of_mul_eq_one _ hunit
  have hinv := ZMod.mul_inv_of_unit _ hU
  refine ⟨ZMod.val_lt _, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold x0Of
  rw [← hxdef]
  push_cast
  rw [ZMod.natCast_zmod_val, hinv, sub_self]

theorem kOf_spec (hP : HypW P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) :
    zOf P t * (x0Of P t : ℤ) - kOf P t * (t.2.1 : ℤ) = 1 := by
  have h := Int.mul_ediv_cancel' (x0Of_spec P hP ht).2
  unfold kOf
  linarith

theorem vtx_one_zero (t : ℕ × ℕ × ℕ) : vtx P t (1, 0) = ((t.2.1 : ℤ), (t.2.2 : ℤ)) := by
  simp [vtx]

theorem vtx_fiber_z (hP : HypW P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w : ℤ × ℤ) :
    (vtx P t w).2 - (t.1 : ℤ) * (vtx P t w).1 = (P.H : ℤ) * (w.1 * zOf P t + w.2 * kOf P t) := by
  obtain ⟨hy, -⟩ := zOf_spec P hP ht
  simp only [vtx]
  rw [hy]
  ring

theorem G2_inv1 (hP : HypW P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w : ℤ × ℤ) :
    w.1 = -kOf P t * (vtx P t w).1 + (x0Of P t : ℤ) * (w.1 * zOf P t + w.2 * kOf P t) := by
  have hk := kOf_spec P hP ht
  simp only [vtx]
  linear_combination (-w.1) * hk

theorem G2_inv2 (hP : HypW P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w : ℤ × ℤ) :
    w.2 = zOf P t * (vtx P t w).1 - (t.2.1 : ℤ) * (w.1 * zOf P t + w.2 * kOf P t) := by
  have hk := kOf_spec P hP ht
  simp only [vtx]
  linear_combination (-w.2) * hk

theorem vtx_gcd (hP : HypW P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w : ℤ × ℤ) :
    Int.gcd (vtx P t w).1 (w.1 * zOf P t + w.2 * kOf P t) = Int.gcd w.1 w.2 := by
  apply Nat.dvd_antisymm
  · apply Int.dvd_gcd
    · have hd := dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left (vtx P t w).1
        (w.1 * zOf P t + w.2 * kOf P t)) (-kOf P t))
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right (vtx P t w).1
        (w.1 * zOf P t + w.2 * kOf P t)) (x0Of P t : ℤ))
      rwa [← G2_inv1 P hP ht w] at hd
    · have hd := dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_left (vtx P t w).1
        (w.1 * zOf P t + w.2 * kOf P t)) (zOf P t))
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right (vtx P t w).1
        (w.1 * zOf P t + w.2 * kOf P t)) (t.2.1 : ℤ))
      rwa [← G2_inv2 P hP ht w] at hd
  · apply Int.dvd_gcd
    · simp only [vtx]
      exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _)
    · exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _)

theorem vtx_det (hP : HypW P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w w' : ℤ × ℤ) :
    (vtx P t w).1 * (vtx P t w').2 - (vtx P t w).2 * (vtx P t w').1 =
      -(P.H : ℤ) * (w.1 * w'.2 - w.2 * w'.1) := by
  obtain ⟨hy, -⟩ := zOf_spec P hP ht
  have hk := kOf_spec P hP ht
  simp only [vtx]
  rw [hy]
  linear_combination (-(P.H : ℤ) * (w.1 * w'.2 - w.2 * w'.1)) * hk

theorem vtx_inFiber (hP : HypW P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) {w : ℤ × ℤ}
    (hw : Int.gcd w.1 w.2 = 1) (h1 : 0 ≤ (vtx P t w).1) (h2 : 0 ≤ (vtx P t w).2) :
    inFiber P t.1 (toNat2 (vtx P t w)) := by
  have hH0 : (P.H : ℤ) ≠ 0 := by have := hP.hH; omega
  have hz := vtx_fiber_z P hP ht w
  have e1 : (((vtx P t w).1.toNat : ℕ) : ℤ) = (vtx P t w).1 := Int.toNat_of_nonneg h1
  have e2 : (((vtx P t w).2.toNat : ℕ) : ℤ) = (vtx P t w).2 := Int.toNat_of_nonneg h2
  simp only [inFiber, toNat2]
  rw [e1, e2, hz, Int.mul_ediv_cancel_left _ hH0, vtx_gcd P hP ht w]
  exact ⟨dvd_mul_right _ _, hw⟩

theorem vtx_injective (hP : HypW P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) :
    Function.Injective (vtx P t) := by
  intro w w' h
  have hH0 : (P.H : ℤ) ≠ 0 := by have := hP.hH; omega
  have hz := vtx_fiber_z P hP ht w
  have hz' := vtx_fiber_z P hP ht w'
  rw [h] at hz
  have hZ : w.1 * zOf P t + w.2 * kOf P t = w'.1 * zOf P t + w'.2 * kOf P t :=
    mul_left_cancel₀ hH0 (hz.symm.trans hz')
  have a1 := G2_inv1 P hP ht w
  have a1' := G2_inv1 P hP ht w'
  have a2 := G2_inv2 P hP ht w
  have a2' := G2_inv2 P hP ht w'
  rw [h, hZ] at a1 a2
  exact Prod.ext (a1.trans a1'.symm) (a2.trans a2'.symm)

theorem vtx_surj (hP : HypW P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) {v : ℕ × ℕ}
    (hv : inFiber P t.1 v) :
    ∃ w : ℤ × ℤ, Int.gcd w.1 w.2 = 1 ∧ vtx P t w = ((v.1 : ℤ), (v.2 : ℤ)) := by
  obtain ⟨hdv, hg⟩ := hv
  obtain ⟨hy, -⟩ := zOf_spec P hP ht
  have hk := kOf_spec P hP ht
  set zv : ℤ := ((v.2 : ℤ) - (t.1 : ℤ) * (v.1 : ℤ)) / (P.H : ℤ) with hzv
  have hzv' : (v.2 : ℤ) = (t.1 : ℤ) * (v.1 : ℤ) + (P.H : ℤ) * zv := by
    have := Int.mul_ediv_cancel' hdv
    rw [← hzv] at this
    linarith
  set w : ℤ × ℤ := (-kOf P t * (v.1 : ℤ) + (x0Of P t : ℤ) * zv,
    zOf P t * (v.1 : ℤ) - (t.2.1 : ℤ) * zv) with hw
  have hv1 : (vtx P t w).1 = (v.1 : ℤ) := by
    simp only [vtx, hw]
    linear_combination (v.1 : ℤ) * hk
  have hZ : w.1 * zOf P t + w.2 * kOf P t = zv := by
    simp only [hw]
    linear_combination zv * hk
  have hv2 : (vtx P t w).2 = (v.2 : ℤ) := by
    have := vtx_fiber_z P hP ht w
    rw [hZ, hv1] at this
    linarith
  refine ⟨w, ?_, Prod.ext hv1 hv2⟩
  rw [← vtx_gcd P hP ht w, hv1, hZ]
  exact hg

/-! ## G3. Box translation and size of relative vectors -/

theorem r_fib_eq (t : ℕ × ℕ × ℕ) : r_fib P t.1 t.2 = (x0Of P t : ℝ) / (t.2.1 : ℝ) := by
  rfl

theorem Areal_N₀_pos (hP : HypW P) : 0 < Areal P * (P.N₀ : ℝ) := by
  have hH : (4 : ℝ) ≤ (P.H : ℝ) := by exact_mod_cast hP.hH
  have h1 : (0 : ℝ) < (P.H : ℝ) ^ P.δ := Real.rpow_pos_of_pos (by linarith) _
  have hM : (0 : ℝ) < (P.M : ℝ) := h1.trans_le hP.hM
  have hN : (0 : ℝ) < (P.N₀ : ℝ) := h1.trans_le hP.hN
  have hD : (0 : ℝ) < (P.D : ℝ) := by exact_mod_cast hP.hD1
  have hY : (0 : ℝ) < (P.Y : ℝ) := by exact_mod_cast hP.hY1
  unfold Areal
  positivity

theorem G3_pos (hP : HypW P) : 0 < P.M ∧ 0 < P.N₀ ∧ 0 < P.D ∧ 0 < P.Y := by
  have hH : (4 : ℝ) ≤ (P.H : ℝ) := by exact_mod_cast hP.hH
  have h1 : (0 : ℝ) < (P.H : ℝ) ^ P.δ := Real.rpow_pos_of_pos (by linarith) _
  have hM : (0 : ℝ) < (P.M : ℝ) := h1.trans_le hP.hM
  have hN : (0 : ℝ) < (P.N₀ : ℝ) := h1.trans_le hP.hN
  exact ⟨by exact_mod_cast hM, by exact_mod_cast hN, hP.hD1, hP.hY1⟩

theorem G3_base_mem {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) :
    t.1 < P.H ∧ (P.D * P.Y * P.M ≤ t.2.1 ∧ t.2.1 ≤ 16 * P.D * P.Y * P.M) ∧
      (P.N₀ ≤ t.2.2 ∧ t.2.2 ≤ 2 * P.N₀) := by
  obtain ⟨h1, -⟩ := Finset.mem_filter.mp ht
  simp only [Finset.mem_product, Finset.mem_range, B_D, Finset.mem_Icc] at h1
  exact h1

theorem G3_box_iff_real (hP : HypW P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w : ℤ × ℤ) :
    phi P t ∈ boxSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w ↔
      (Areal P ≤ ((vtx P t w).1 : ℝ) ∧ ((vtx P t w).1 : ℝ) ≤ 16 * Areal P ∧
        (P.N₀ : ℝ) ≤ ((vtx P t w).2 : ℝ) ∧ ((vtx P t w).2 : ℝ) ≤ 2 * (P.N₀ : ℝ)) := by
  obtain ⟨hMp, hNp, hDp, hYp⟩ := G3_pos P hP
  obtain ⟨-, ⟨hx1, -⟩, -⟩ := G3_base_mem P ht
  have hAeq : ((P.D * P.Y * P.M : ℕ) : ℝ) = Areal P := by unfold Areal; push_cast; ring
  have hA : 0 < Areal P := by
    rw [← hAeq]; exact_mod_cast Nat.mul_pos (Nat.mul_pos hDp hYp) hMp
  have hN : (0 : ℝ) < (P.N₀ : ℝ) := by exact_mod_cast hNp
  have hx : (0 : ℝ) < (t.2.1 : ℝ) := by
    have : ((P.D * P.Y * P.M : ℕ) : ℝ) ≤ (t.2.1 : ℝ) := by exact_mod_cast hx1
    linarith
  have hdet := vtx_det P hP ht w (1, 0)
  rw [vtx_one_zero] at hdet
  have hdetZ : (vtx P t w).1 * (t.2.2 : ℤ) - (vtx P t w).2 * (t.2.1 : ℤ) = (P.H : ℤ) * w.2 := by
    linear_combination hdet
  have hR : ((vtx P t w).1 : ℝ) * (t.2.2 : ℝ) - ((vtx P t w).2 : ℝ) * (t.2.1 : ℝ) =
      (P.H : ℝ) * (w.2 : ℝ) := by
    exact_mod_cast hdetZ
  have hx'R : ((vtx P t w).1 : ℝ) = (w.1 : ℝ) * (t.2.1 : ℝ) + (w.2 : ℝ) * (x0Of P t : ℝ) := by
    simp only [vtx]; push_cast; ring
  have hphi : phi P t = ((t.2.1 : ℝ) / Areal P, (t.2.2 : ℝ) / (P.N₀ : ℝ),
      (x0Of P t : ℝ) / (t.2.1 : ℝ)) := by
    simp only [phi, r_fib_eq]
  have e1 : (w.1 : ℝ) + (x0Of P t : ℝ) / (t.2.1 : ℝ) * (w.2 : ℝ) =
      ((vtx P t w).1 : ℝ) / (t.2.1 : ℝ) := by
    rw [hx'R]; field_simp
  have key1 : (t.2.1 : ℝ) / Areal P * ((w.1 : ℝ) + (x0Of P t : ℝ) / (t.2.1 : ℝ) * (w.2 : ℝ)) =
      ((vtx P t w).1 : ℝ) / Areal P := by
    rw [e1]; field_simp
  have key2 : (t.2.2 : ℝ) / (P.N₀ : ℝ) * ((w.1 : ℝ) + (x0Of P t : ℝ) / (t.2.1 : ℝ) * (w.2 : ℝ)) -
      (P.H : ℝ) / (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ) * ((t.2.1 : ℝ) / Areal P)) *
        (w.2 : ℝ) = ((vtx P t w).2 : ℝ) / (P.N₀ : ℝ) := by
    rw [hAeq, e1]
    have e2 : Areal P * (P.N₀ : ℝ) * ((t.2.1 : ℝ) / Areal P) = (P.N₀ : ℝ) * (t.2.1 : ℝ) := by
      field_simp
    rw [e2]
    have e3 : (t.2.2 : ℝ) / (P.N₀ : ℝ) * (((vtx P t w).1 : ℝ) / (t.2.1 : ℝ)) -
        (P.H : ℝ) / ((P.N₀ : ℝ) * (t.2.1 : ℝ)) * (w.2 : ℝ) =
        (((vtx P t w).1 : ℝ) * (t.2.2 : ℝ) - (P.H : ℝ) * (w.2 : ℝ)) /
          ((P.N₀ : ℝ) * (t.2.1 : ℝ)) := by
      ring
    rw [e3]
    have e4 : ((vtx P t w).1 : ℝ) * (t.2.2 : ℝ) - (P.H : ℝ) * (w.2 : ℝ) =
        ((vtx P t w).2 : ℝ) * (t.2.1 : ℝ) := by linarith
    rw [e4, mul_div_mul_right _ _ hx.ne']
  rw [hphi]
  simp only [boxSet, Set.mem_ofPred_eq]
  rw [key1, key2, le_div_iff₀ hA, div_le_iff₀ hA, le_div_iff₀ hN, div_le_iff₀ hN, one_mul,
    one_mul]

theorem G3_box_iff_int (hP : HypW P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w : ℤ × ℤ) :
    phi P t ∈ boxSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w ↔
      (((P.D * P.Y * P.M : ℕ) : ℤ) ≤ (vtx P t w).1 ∧
        (vtx P t w).1 ≤ ((16 * P.D * P.Y * P.M : ℕ) : ℤ) ∧
        ((P.N₀ : ℕ) : ℤ) ≤ (vtx P t w).2 ∧ (vtx P t w).2 ≤ ((2 * P.N₀ : ℕ) : ℤ)) := by
  rw [G3_box_iff_real P hP ht w]
  have hAeq : Areal P = (((P.D * P.Y * P.M : ℕ) : ℤ) : ℝ) := by unfold Areal; push_cast; ring
  have h16 : 16 * Areal P = (((16 * P.D * P.Y * P.M : ℕ) : ℤ) : ℝ) := by
    unfold Areal; push_cast; ring
  have h2 : 2 * (P.N₀ : ℝ) = (((2 * P.N₀ : ℕ) : ℤ) : ℝ) := by push_cast; ring
  have hN : (P.N₀ : ℝ) = (((P.N₀ : ℕ) : ℤ) : ℝ) := by push_cast; rfl
  rw [h16, hAeq, h2, hN]
  simp only [Int.cast_le]

theorem phi_mem_bigBox (hP : HypW P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) : phi P t ∈ bigBox := by
  obtain ⟨hMp, hNp, hDp, hYp⟩ := G3_pos P hP
  obtain ⟨-, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ := G3_base_mem P ht
  have hAeq : ((P.D * P.Y * P.M : ℕ) : ℝ) = Areal P := by unfold Areal; push_cast; ring
  have h16 : ((16 * P.D * P.Y * P.M : ℕ) : ℝ) = 16 * Areal P := by unfold Areal; push_cast; ring
  have hA : 0 < Areal P := by
    rw [← hAeq]; exact_mod_cast Nat.mul_pos (Nat.mul_pos hDp hYp) hMp
  have hN : (0 : ℝ) < (P.N₀ : ℝ) := by exact_mod_cast hNp
  have hx1R : Areal P ≤ (t.2.1 : ℝ) := by rw [← hAeq]; exact_mod_cast hx1
  have hx2R : (t.2.1 : ℝ) ≤ 16 * Areal P := by rw [← h16]; exact_mod_cast hx2
  have hy1R : (P.N₀ : ℝ) ≤ (t.2.2 : ℝ) := by exact_mod_cast hy1
  have hy2R : (t.2.2 : ℝ) ≤ 2 * (P.N₀ : ℝ) := by exact_mod_cast hy2
  have hx : (0 : ℝ) < (t.2.1 : ℝ) := hA.trans_le hx1R
  have hx0 : (x0Of P t : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast (x0Of_spec P hP ht).1
  simp only [bigBox, phi, r_fib_eq, Set.mem_prod, Set.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [le_div_iff₀ hA]; linarith
  · rw [div_le_iff₀ hA]; linarith
  · rw [le_div_iff₀ hN]; linarith
  · rw [div_le_iff₀ hN]; linarith
  · positivity
  · rw [div_le_iff₀ hx]; linarith

theorem vtx_mem_BD_iff (hP : HypW P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w : ℤ × ℤ) :
    (0 ≤ (vtx P t w).1 ∧ 0 ≤ (vtx P t w).2 ∧ toNat2 (vtx P t w) ∈ B_D P) ↔
      phi P t ∈ boxSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w := by
  rw [G3_box_iff_int P hP ht w]
  have e16 : 16 * P.D * P.Y * P.M = 16 * (P.D * P.Y * P.M) := by ring
  simp only [toNat2, B_D, Finset.mem_product, Finset.mem_Icc, e16]
  generalize P.D * P.Y * P.M = a
  generalize (vtx P t w).1 = X
  generalize (vtx P t w).2 = Yv
  omega

theorem vtx_pos_of_boxSet (hP : HypW P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) {w : ℤ × ℤ}
    (hw : phi P t ∈ boxSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w) :
    0 < (vtx P t w).1 ∧ 0 < (vtx P t w).2 := by
  rw [G3_box_iff_int P hP ht w] at hw
  obtain ⟨hMp, hNp, hDp, hYp⟩ := G3_pos P hP
  have ha : 0 < P.D * P.Y * P.M := Nat.mul_pos (Nat.mul_pos hDp hYp) hMp
  obtain ⟨h1, -, h3, -⟩ := hw
  generalize P.D * P.Y * P.M = a at ha h1
  constructor <;> omega

theorem vtx_bound (hP : HypW P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) {w : ℤ × ℤ}
    (hw : phi P t ∈ boxSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w) :
    |w.1| ≤ W_bound P ∧ |w.2| ≤ W_bound P := by
  rw [G3_box_iff_int P hP ht w] at hw
  obtain ⟨hMp, hNp, hDp, hYp⟩ := G3_pos P hP
  obtain ⟨-, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ := G3_base_mem P ht
  obtain ⟨hX1, hX2, hY1, hY2⟩ := hw
  have hdet := vtx_det P hP ht w (1, 0)
  rw [vtx_one_zero] at hdet
  have hdetZ : (vtx P t w).1 * (t.2.2 : ℤ) - (vtx P t w).2 * (t.2.1 : ℤ) = (P.H : ℤ) * w.2 := by
    linear_combination hdet
  have hx'Z : (vtx P t w).1 = w.1 * (t.2.1 : ℤ) + w.2 * (x0Of P t : ℤ) := by simp only [vtx]
  have hx0 : (x0Of P t : ℤ) < (t.2.1 : ℤ) := by exact_mod_cast (x0Of_spec P hP ht).1
  have hMN : (P.M : ℤ) * (P.N₀ : ℤ) ≤ (P.H : ℤ) := by
    have h : P.M * P.N₀ ≤ P.H := hP.hMN
    exact_mod_cast h
  -- integer versions
  set a : ℤ := ((P.D * P.Y * P.M : ℕ) : ℤ) with ha_def
  have ha16 : ((16 * P.D * P.Y * P.M : ℕ) : ℤ) = 16 * a := by rw [ha_def]; push_cast; ring
  have haN : a * (P.N₀ : ℤ) = ((P.D : ℤ) * (P.Y : ℤ)) * ((P.M : ℤ) * (P.N₀ : ℤ)) := by
    rw [ha_def]; push_cast; ring
  rw [ha16] at hX2
  have hx1Z : a ≤ (t.2.1 : ℤ) := by rw [ha_def]; exact_mod_cast hx1
  have hx2Z : (t.2.1 : ℤ) ≤ 16 * a := by rw [← ha16]; exact_mod_cast hx2
  have hy1Z : (P.N₀ : ℤ) ≤ (t.2.2 : ℤ) := by exact_mod_cast hy1
  have hy2Z : (t.2.2 : ℤ) ≤ 2 * (P.N₀ : ℤ) := by exact_mod_cast hy2
  have hY2' : (vtx P t w).2 ≤ 2 * (P.N₀ : ℤ) := by
    have : ((2 * P.N₀ : ℕ) : ℤ) = 2 * (P.N₀ : ℤ) := by push_cast; ring
    rw [← this]; exact hY2
  have hN0 : (0 : ℤ) ≤ (P.N₀ : ℤ) := by positivity
  have ha0 : (0 : ℤ) ≤ a := by rw [ha_def]; positivity
  have hDY : (1 : ℤ) ≤ (P.D : ℤ) * (P.Y : ℤ) := by
    have : 1 ≤ P.D * P.Y := Nat.mul_pos hDp hYp
    exact_mod_cast this
  have hH0 : (0 : ℤ) < (P.H : ℤ) := by
    have : 0 < P.H := by have := hP.hH; omega
    exact_mod_cast this
  -- products
  have p1 : (vtx P t w).1 * (t.2.2 : ℤ) ≤ (16 * a) * (2 * (P.N₀ : ℤ)) :=
    mul_le_mul hX2 hy2Z (by linarith) (by linarith)
  have p2 : a * (P.N₀ : ℤ) ≤ (vtx P t w).1 * (t.2.2 : ℤ) :=
    mul_le_mul hX1 hy1Z hN0 (by linarith)
  have p3 : (vtx P t w).2 * (t.2.1 : ℤ) ≤ (2 * (P.N₀ : ℤ)) * (16 * a) :=
    mul_le_mul hY2' hx2Z (by linarith) (by linarith)
  have p4 : (P.N₀ : ℤ) * a ≤ (vtx P t w).2 * (t.2.1 : ℤ) :=
    mul_le_mul hY1 hx1Z ha0 (by linarith)
  have hw2a : |w.2| * (P.H : ℤ) ≤ 31 * (a * (P.N₀ : ℤ)) := by
    rw [mul_comm, ← abs_of_pos hH0, ← abs_mul, ← hdetZ]
    rw [abs_le]; constructor <;> linarith
  have hw2b : 31 * (a * (P.N₀ : ℤ)) ≤ 31 * ((P.D : ℤ) * (P.Y : ℤ)) * (P.H : ℤ) := by
    rw [haN]
    have := mul_le_mul_of_nonneg_left hMN (by linarith : (0 : ℤ) ≤ (P.D : ℤ) * (P.Y : ℤ))
    linarith
  have hw2 : |w.2| ≤ 31 * ((P.D : ℤ) * (P.Y : ℤ)) := by
    have := le_trans hw2a hw2b
    exact le_of_mul_le_mul_right this hH0
  -- first coordinate
  have hx : (0 : ℤ) < (t.2.1 : ℤ) := by linarith
  have hx0' : (0 : ℤ) ≤ (x0Of P t : ℤ) := by positivity
  have hw1x : |w.1| * (t.2.1 : ℤ) ≤ (16 + |w.2|) * (t.2.1 : ℤ) := by
    have e : w.1 * (t.2.1 : ℤ) = (vtx P t w).1 - w.2 * (x0Of P t : ℤ) := by rw [hx'Z]; ring
    have h1 : |w.1| * (t.2.1 : ℤ) = |(vtx P t w).1 - w.2 * (x0Of P t : ℤ)| := by
      rw [← e, abs_mul, abs_of_pos hx]
    rw [h1]
    have h2 := abs_sub ((vtx P t w).1) (w.2 * (x0Of P t : ℤ))
    rw [abs_mul, abs_of_nonneg hx0', abs_of_nonneg (by linarith : (0 : ℤ) ≤ (vtx P t w).1)] at h2
    have h3 : |w.2| * (x0Of P t : ℤ) ≤ |w.2| * (t.2.1 : ℤ) :=
      mul_le_mul_of_nonneg_left hx0.le (abs_nonneg _)
    linarith
  have hw1 : |w.1| ≤ 16 + |w.2| := le_of_mul_le_mul_right hw1x hx
  unfold W_bound
  constructor <;> linarith [abs_nonneg w.2]

/-! ## G4. Integer shifts: r_fib versus r_rel, invariance of goodState -/

theorem G4_x_pos (hP : HypW P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) : 0 < t.2.1 :=
  lt_of_le_of_lt (Nat.zero_le _) (x0Of_spec P hP ht).1

theorem r_fib_vtx (hP : HypW P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) {w : ℤ × ℤ}
    (hw : Int.gcd w.1 w.2 = 1) (h1 : 0 < (vtx P t w).1) (h2 : 0 ≤ (vtx P t w).2) :
    ∃ m : ℤ, r_fib P t.1 (toNat2 (vtx P t w)) = r_rel w (r_fib P t.1 t.2) + m := by
  have hx : 0 < t.2.1 := G4_x_pos P hP ht
  have hk := kOf_spec P hP ht
  have hz := vtx_fiber_z P hP ht w
  have hg : (1 : ℤ) = w.1 * Int.gcdA w.1 w.2 + w.2 * Int.gcdB w.1 w.2 := by
    have := Int.gcd_eq_gcd_ab w.1 w.2
    rw [hw] at this
    exact_mod_cast this
  have hX : ((vtx P t w).1.toNat : ℤ) = (vtx P t w).1 := Int.toNat_of_nonneg h1.le
  have hXpos : 0 < (vtx P t w).1.toNat := by omega
  have : NeZero (vtx P t w).1.toNat := ⟨hXpos.ne'⟩
  have hvx : (vtx P t w).1 = w.1 * (t.2.1 : ℤ) + w.2 * (x0Of P t : ℤ) := rfl
  have hiden : (Int.gcdA w.1 w.2 * (x0Of P t : ℤ) - Int.gcdB w.1 w.2 * (t.2.1 : ℤ)) *
      (w.1 * zOf P t + w.2 * kOf P t) - 1 =
      (Int.gcdA w.1 w.2 * kOf P t - Int.gcdB w.1 w.2 * zOf P t) * ((vtx P t w).1.toNat : ℤ) := by
    rw [hX, hvx]
    linear_combination (w.1 * Int.gcdA w.1 w.2 + w.2 * Int.gcdB w.1 w.2) * hk - hg
  have hHne : (P.H : ℤ) ≠ 0 := by have := hP.hH; omega
  have hinv : (((w.1 * zOf P t + w.2 * kOf P t : ℤ) : ZMod (vtx P t w).1.toNat))⁻¹ =
      ((Int.gcdA w.1 w.2 * (x0Of P t : ℤ) - Int.gcdB w.1 w.2 * (t.2.1 : ℤ) : ℤ) :
        ZMod (vtx P t w).1.toNat) := by
    apply ZMod.inv_eq_of_mul_eq_one
    have h3 : (((Int.gcdA w.1 w.2 * (x0Of P t : ℤ) - Int.gcdB w.1 w.2 * (t.2.1 : ℤ)) *
        (w.1 * zOf P t + w.2 * kOf P t) : ℤ) : ZMod (vtx P t w).1.toNat) =
        ((1 : ℤ) : ZMod (vtx P t w).1.toNat) := by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
      exact ⟨-(Int.gcdA w.1 w.2 * kOf P t - Int.gcdB w.1 w.2 * zOf P t), by linear_combination -hiden⟩
    rw [Int.cast_mul, Int.cast_one] at h3
    rw [mul_comm]
    exact h3
  have hv := ZMod.val_intCast (n := (vtx P t w).1.toNat)
    (Int.gcdA w.1 w.2 * (x0Of P t : ℤ) - Int.gcdB w.1 w.2 * (t.2.1 : ℤ))
  have hL : r_fib P t.1 (toNat2 (vtx P t w)) =
      ((((w.1 * zOf P t + w.2 * kOf P t : ℤ) : ZMod (vtx P t w).1.toNat)⁻¹).val : ℝ) /
        ((vtx P t w).1.toNat : ℝ) := by
    show ((((((vtx P t w).2.toNat : ℤ) - (t.1 : ℤ) * ((vtx P t w).1.toNat : ℤ)) / (P.H : ℤ) :
        ZMod (vtx P t w).1.toNat)⁻¹).val : ℝ) / ((vtx P t w).1.toNat : ℝ) = _
    rw [Int.toNat_of_nonneg h2, hX, hz, Int.mul_ediv_cancel_left _ hHne]
  refine ⟨-((Int.gcdA w.1 w.2 * (x0Of P t : ℤ) - Int.gcdB w.1 w.2 * (t.2.1 : ℤ)) /
    ((vtx P t w).1.toNat : ℤ)), ?_⟩
  rw [hL, hinv, ← Int.cast_natCast, hv, Int.emod_def, r_fib_eq]
  have hXr : (((vtx P t w).1.toNat : ℕ) : ℝ) = (w.1 : ℝ) * (t.2.1 : ℝ) + (w.2 : ℝ) * (x0Of P t : ℝ) := by
    rw [← Int.cast_natCast, hX, hvx]; push_cast; ring
  unfold r_rel
  push_cast
  exact G4_real _ _ _ _ _ _ _ _ (by exact_mod_cast hx.ne') (by exact_mod_cast hXpos.ne') hXr

theorem goodState_add_int (c : ℕ) (r : ℝ) (m : ℤ) :
    goodState P c (r + m) ↔ goodState P c r := by
  have h1 : ∀ l b : ℕ, distInt ((l : ℝ) * (b : ℝ) * (r + m)) = distInt ((l : ℝ) * (b : ℝ) * r) :=
    fun l b => G4_distInt_shift _ ((l : ℤ) * (b : ℤ)) (by push_cast; ring) r m
  have h3 : ∀ (a a' : ℤ) (b : ℕ),
      distInt (((a : ℝ) - (a' : ℝ)) * (b : ℝ) * (r + m)) =
        distInt (((a : ℝ) - (a' : ℝ)) * (b : ℝ) * r) :=
    fun a a' b => G4_distInt_shift _ ((a - a') * (b : ℤ)) (by push_cast; ring) r m
  simp only [goodState, h1, h3]

/-! ## G5. Edge weights in relative coordinates -/

theorem G4_H_min_mul (hH : (P.H : ℤ) ≠ 0) (u : ℤ) (a b : ℕ) :
    H_min P ((P.H : ℤ) * u) a b = H_min_rel P u a b := by
  have hHr : (P.H : ℝ) ≠ 0 := by exact_mod_cast hH
  have harg : ((((P.H : ℤ) * u : ℤ) : ℝ) / ((P.H : ℝ) * (P.Y : ℝ))) = (u : ℝ) / (P.Y : ℝ) := by
    rw [Int.cast_mul, Int.cast_natCast, mul_div_mul_left _ _ hHr]
  unfold H_min H_min_rel
  rw [ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ hH, harg]

/-- The unweighted kernel (the `K_T` of `KcThm26.MT`). -/
noncomputable def K_T0 (u u' : (ℕ × ℕ) × ℕ) : ℂ :=
  let d := Nat.gcd u.2 u'.2
  let b := u.2 / d
  let a := u'.2 / d
  let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
  if b ∈ A_Y P ∧ a ∈ A_Y P ∧ P.D ≤ d ∧ d < 2 * P.D ∧ (d : ℤ) ∣ detv then
    (((1 : ℝ) / (((JJ P + 1 : ℝ) ^ P.k) * Vp P) * ((P.D : ℝ) / (d : ℝ)) *
      P.η ((a : ℝ) / (P.Y : ℝ)) * P.η ((b : ℝ) / (P.Y : ℝ))) : ℂ) *
      H_min P (detv / (d : ℤ)) a b
  else 0

/-- The unweighted relative edge factor (the `relEdge` of `KcThm26.MT`). -/
noncomputable def relEdge0 (u u' : (ℤ × ℤ) × ℕ) : ℂ :=
  let d := Nat.gcd u.2 u'.2
  let b := u.2 / d
  let a := u'.2 / d
  let detw : ℤ := u.1.1 * u'.1.2 - u.1.2 * u'.1.1
  (((1 : ℝ) / (((JJ P + 1 : ℝ) ^ P.k) * Vp P) * ((P.D : ℝ) / (d : ℝ)) *
    P.η ((a : ℝ) / (P.Y : ℝ)) * P.η ((b : ℝ) / (P.Y : ℝ))) : ℂ) *
    H_min_rel P ((-detw) / (d : ℤ)) a b

theorem K_Tw_eq (u u' : (ℕ × ℕ) × ℕ) :
    K_Tw P u u' = (((cellTW P.U P.T).w (u'.2 / Nat.gcd u.2 u'.2) (u.2 / Nat.gcd u.2 u'.2)
      ((u.1.1 / u.2) * u'.1.2) ((u'.1.1 / u'.2) * u.1.2) : ℝ) : ℂ) * K_T0 P u u' := by
  unfold K_Tw K_T0
  dsimp only
  split_ifs
  · ring
  · rw [mul_zero]

theorem relEdgeW_eq (u u' : (ℤ × ℤ) × ℕ) :
    relEdgeW P u u' = (((setInd P.U (u'.2 / Nat.gcd u.2 u'.2) *
      setInd P.U (u.2 / Nat.gcd u.2 u'.2) : ℝ)) : ℂ) * relEdge0 P u u' := by
  unfold relEdgeW relEdge0
  dsimp only
  ring

theorem K_T0_vtx (hP : HypW P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w w' : ℤ × ℤ) (c c' : ℕ)
    (h1 : 0 ≤ (vtx P t w).1) (h2 : 0 ≤ (vtx P t w).2)
    (h1' : 0 ≤ (vtx P t w').1) (h2' : 0 ≤ (vtx P t w').2) (hc : Nat.Coprime c P.H) :
    K_T0 P (toNat2 (vtx P t w), c) (toNat2 (vtx P t w'), c') =
      if stepCond P (w, c) (w', c') then relEdge0 P (w, c) (w', c') else 0 := by
  have hdet := vtx_det P hP ht w w'
  have hd : Nat.Coprime (Nat.gcd c c') P.H :=
    Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left c c') hc
  have hdz : IsCoprime ((Nat.gcd c c' : ℕ) : ℤ) (P.H : ℤ) := Nat.isCoprime_iff_coprime.mpr hd
  have hiff : ((Nat.gcd c c' : ℕ) : ℤ) ∣ -(P.H : ℤ) * (w.1 * w'.2 - w.2 * w'.1) ↔
      ((Nat.gcd c c' : ℕ) : ℤ) ∣ (w.1 * w'.2 - w.2 * w'.1) := by
    constructor
    · intro h
      rw [neg_mul, dvd_neg] at h
      exact hdz.dvd_of_dvd_mul_left h
    · intro h
      exact Dvd.dvd.mul_left h _
  have hHne : (P.H : ℤ) ≠ 0 := by have := hP.hH; omega
  unfold K_T0
  simp only [toNat2, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2, Int.toNat_of_nonneg h1',
    Int.toNat_of_nonneg h2', hdet]
  split_ifs with hA hB hB
  · obtain ⟨q, hq⟩ := hiff.mp hA.2.2.2.2
    have hdpos : 0 < Nat.gcd c c' := lt_of_lt_of_le hP.hD1 hA.2.2.1
    have hd0 : ((Nat.gcd c c' : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hdpos.ne'
    have e1 : -(P.H : ℤ) * (w.1 * w'.2 - w.2 * w'.1) / ((Nat.gcd c c' : ℕ) : ℤ) =
        (P.H : ℤ) * (-q) := by
      rw [hq, show -(P.H : ℤ) * (((Nat.gcd c c' : ℕ) : ℤ) * q) =
        ((P.H : ℤ) * (-q)) * ((Nat.gcd c c' : ℕ) : ℤ) by ring, Int.mul_ediv_cancel _ hd0]
    have e2 : (-(w.1 * w'.2 - w.2 * w'.1)) / ((Nat.gcd c c' : ℕ) : ℤ) = -q := by
      rw [hq, show -(((Nat.gcd c c' : ℕ) : ℤ) * q) = (-q) * ((Nat.gcd c c' : ℕ) : ℤ) by ring,
        Int.mul_ediv_cancel _ hd0]
    dsimp only [relEdge0]
    rw [e1, e2, G4_H_min_mul P hHne]
  · exact absurd ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hiff.mp hA.2.2.2.2⟩ hB
  · exact absurd ⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hiff.mpr hB.2.2.2.2⟩ hA
  · rfl

theorem Areal_eq_cast : Areal P = (((P.D * P.Y * P.M : ℕ) : ℝ)) := by
  unfold Areal; push_cast; ring

theorem vtx_snd_real (hP : HypW P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w : ℤ × ℤ) :
    ((vtx P t w).2 : ℝ) * (t.2.1 : ℝ) =
      ((vtx P t w).1 : ℝ) * (t.2.2 : ℝ) - (P.H : ℝ) * (w.2 : ℝ) := by
  have hdet := vtx_det P hP ht w (1, 0)
  rw [vtx_one_zero] at hdet
  have hdetZ : (vtx P t w).1 * (t.2.2 : ℤ) - (vtx P t w).2 * (t.2.1 : ℤ) = (P.H : ℤ) * w.2 := by
    linear_combination hdet
  have := congrArg (fun z : ℤ => (z : ℝ)) hdetZ
  push_cast at this
  linarith

theorem vtx_fst_real (t : ℕ × ℕ × ℕ) (w : ℤ × ℤ) :
    ((vtx P t w).1 : ℝ) = (w.1 : ℝ) * (t.2.1 : ℝ) + (w.2 : ℝ) * (x0Of P t : ℝ) := by
  simp only [vtx]; push_cast; ring

theorem phi_x (hP : HypW P) (t : ℕ × ℕ × ℕ) :
    ((P.D * P.Y * P.M : ℕ) : ℝ) * (phi P t).1 = (t.2.1 : ℝ) := by
  obtain ⟨hMp, hNp, hDp, hYp⟩ := G3_pos P hP
  have hA : (((P.D * P.Y * P.M : ℕ) : ℝ)) ≠ 0 := by
    have : 0 < P.D * P.Y * P.M := Nat.mul_pos (Nat.mul_pos hDp hYp) hMp
    exact_mod_cast this.ne'
  simp only [phi]
  rw [Areal_eq_cast]
  field_simp

theorem phi_y (hP : HypW P) (t : ℕ × ℕ × ℕ) :
    (P.N₀ : ℝ) * (phi P t).2.1 = (t.2.2 : ℝ) := by
  obtain ⟨hMp, hNp, hDp, hYp⟩ := G3_pos P hP
  have hN : (P.N₀ : ℝ) ≠ 0 := by exact_mod_cast hNp.ne'
  simp only [phi]
  field_simp

theorem cellPt_vtx (hP : HypW P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w w' : ℤ × ℤ) (c c' : ℕ)
    (hc0 : 0 < c) (h1 : 0 ≤ (vtx P t w).1) (h2' : 0 ≤ (vtx P t w').2)
    (hd : (c : ℤ) ∣ (vtx P t w).1) :
    ((((toNat2 (vtx P t w)).1 / c * (toNat2 (vtx P t w')).2 : ℕ)) : ℝ) =
      cellPtW (((P.D * P.Y * P.M : ℕ) : ℝ) * (phi P t).1) ((P.N₀ : ℝ) * (phi P t).2.1)
        (P.H : ℝ) (phi P t).2.2 (w, c) (w', c') := by
  have hx : 0 < t.2.1 := G4_x_pos P hP ht
  have hxR : (t.2.1 : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc0.ne'
  have e1 : (((vtx P t w).1.toNat : ℕ) : ℝ) = ((vtx P t w).1 : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h1]
  have e2 : (((vtx P t w').2.toNat : ℕ) : ℝ) = ((vtx P t w').2 : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h2']
  have hdN : c ∣ (vtx P t w).1.toNat := by
    have h3 : (((vtx P t w).1.toNat : ℕ) : ℤ) = (vtx P t w).1 := Int.toNat_of_nonneg h1
    rw [← h3] at hd
    exact Int.natCast_dvd_natCast.mp hd
  have hv2' : ((vtx P t w').2 : ℝ) =
      (((vtx P t w').1 : ℝ) * (t.2.2 : ℝ) - (P.H : ℝ) * (w'.2 : ℝ)) / (t.2.1 : ℝ) := by
    rw [eq_div_iff hxR]; exact vtx_snd_real P hP ht w'
  simp only [toNat2]
  rw [Nat.cast_mul, Nat.cast_div hdN hcR, e1, e2, hv2', vtx_fst_real, vtx_fst_real]
  simp only [cellPtW]
  rw [phi_x P hP, phi_y P hP]
  simp only [phi, r_fib_eq]
  field_simp

theorem rho2_phi (hP : HypW P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w : ℤ × ℤ) :
    rho2 (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w (phi P t) =
      -r_rel w (r_fib P t.1 t.2) +
        (P.H : ℝ) / (((vtx P t w).1 : ℝ) * ((vtx P t w).2 : ℝ)) := by
  have hx : 0 < t.2.1 := G4_x_pos P hP ht
  have hxR : (t.2.1 : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  obtain ⟨hMp, hNp, hDp, hYp⟩ := G3_pos P hP
  have hN : (P.N₀ : ℝ) ≠ 0 := by exact_mod_cast hNp.ne'
  have hA : (((P.D * P.Y * P.M : ℕ) : ℝ)) ≠ 0 := by
    have : 0 < P.D * P.Y * P.M := Nat.mul_pos (Nat.mul_pos hDp hYp) hMp
    exact_mod_cast this.ne'
  have hF1 : F1 w (phi P t) = ((vtx P t w).1 : ℝ) / (((P.D * P.Y * P.M : ℕ) : ℝ)) := by
    simp only [F1, phi, r_fib_eq]
    rw [vtx_fst_real, Areal_eq_cast]
    field_simp
  have hF2 : F2 (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w (phi P t) =
      ((vtx P t w).2 : ℝ) / (P.N₀ : ℝ) := by
    have hv2 : ((vtx P t w).2 : ℝ) =
        (((vtx P t w).1 : ℝ) * (t.2.2 : ℝ) - (P.H : ℝ) * (w.2 : ℝ)) / (t.2.1 : ℝ) := by
      rw [eq_div_iff hxR]; exact vtx_snd_real P hP ht w
    simp only [F2, phi, r_fib_eq]
    rw [hv2, vtx_fst_real, Areal_eq_cast]
    field_simp
  unfold rho2
  rw [hF1, hF2]
  simp only [phi]
  congr 1
  rw [div_mul_div_comm, div_div_div_cancel_right₀ (mul_ne_zero hA hN)]

theorem r2_fib_vtx (hP : HypW P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) {w : ℤ × ℤ}
    (hw : Int.gcd w.1 w.2 = 1) (h1 : 0 < (vtx P t w).1) (h2 : 0 ≤ (vtx P t w).2) :
    ∃ m : ℤ, r2_fib P t.1 (toNat2 (vtx P t w)) =
      rho2 (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w (phi P t) + m := by
  obtain ⟨m, hm⟩ := r_fib_vtx P hP ht hw h1 h2
  have e1 : (((toNat2 (vtx P t w)).1 : ℕ) : ℝ) = ((vtx P t w).1 : ℝ) := by
    simp only [toNat2]; rw [← Int.cast_natCast, Int.toNat_of_nonneg h1.le]
  have e2 : (((toNat2 (vtx P t w)).2 : ℕ) : ℝ) = ((vtx P t w).2 : ℝ) := by
    simp only [toNat2]; rw [← Int.cast_natCast, Int.toNat_of_nonneg h2]
  have hX : -(r_fib P t.1 (toNat2 (vtx P t w))) + (P.H : ℝ) /
      ((((toNat2 (vtx P t w)).1 : ℕ) : ℝ) * (((toNat2 (vtx P t w)).2 : ℕ) : ℝ)) =
      rho2 (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w (phi P t) + ((-m : ℤ) : ℝ) := by
    rw [hm, rho2_phi P hP ht w, e1, e2]
    push_cast
    ring
  refine ⟨-⌊rho2 (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w (phi P t)⌋, ?_⟩
  unfold r2_fib
  rw [hX, Int.fract_add_intCast, Int.fract]
  push_cast
  ring

theorem cell_vtx (hP : HypW P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w w' : ℤ × ℤ) (c c' : ℕ)
    (hc0 : 0 < c) (hc0' : 0 < c')
    (h1 : 0 ≤ (vtx P t w).1) (h2 : 0 ≤ (vtx P t w).2)
    (h1' : 0 ≤ (vtx P t w').1) (h2' : 0 ≤ (vtx P t w').2)
    (hd : (c : ℤ) ∣ (vtx P t w).1) (hd' : (c' : ℤ) ∣ (vtx P t w').1) :
    cellInd P.T (c' / Nat.gcd c c') ((toNat2 (vtx P t w)).1 / c * (toNat2 (vtx P t w')).2) *
      cellInd P.T (c / Nat.gcd c c') ((toNat2 (vtx P t w')).1 / c' * (toNat2 (vtx P t w)).2) =
      if edgeCellOK P (phi P t) (w, c) (w', c') then 1 else 0 := by
  have hp1 := cellPt_vtx P hP ht w w' c c' hc0 h1 h2' hd
  have hp2 := cellPt_vtx P hP ht w' w c' c hc0' h1' h2 hd'
  unfold cellInd
  rw [hp1, hp2, ite_zero_mul_ite_zero, mul_one]

theorem K_Tw_vtx (hP : HypW P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w w' : ℤ × ℤ) (c c' : ℕ)
    (h1 : 0 ≤ (vtx P t w).1) (h2 : 0 ≤ (vtx P t w).2)
    (h1' : 0 ≤ (vtx P t w').1) (h2' : 0 ≤ (vtx P t w').2) (hc : Nat.Coprime c P.H)
    (hc0 : 0 < c) (hc0' : 0 < c')
    (hd : (c : ℤ) ∣ (vtx P t w).1) (hd' : (c' : ℤ) ∣ (vtx P t w').1) :
    K_Tw P (toNat2 (vtx P t w), c) (toNat2 (vtx P t w'), c') =
      if stepCond P (w, c) (w', c') then
        (if edgeCellOK P (phi P t) (w, c) (w', c') then 1 else 0) * relEdgeW P (w, c) (w', c')
      else 0 := by
  rw [K_Tw_eq, K_T0_vtx P hP ht w w' c c' h1 h2 h1' h2' hc]
  by_cases hs : stepCond P (w, c) (w', c')
  · rw [if_pos hs, if_pos hs, relEdgeW_eq]
    have hcell := cell_vtx P hP ht w w' c c' hc0 hc0' h1 h2 h1' h2' hd hd'
    have e : (cellTW P.U P.T).w (c' / Nat.gcd c c') (c / Nat.gcd c c')
        ((toNat2 (vtx P t w)).1 / c * (toNat2 (vtx P t w')).2)
        ((toNat2 (vtx P t w')).1 / c' * (toNat2 (vtx P t w)).2) =
        setInd P.U (c' / Nat.gcd c c') * setInd P.U (c / Nat.gcd c c') *
          (if edgeCellOK P (phi P t) (w, c) (w', c') then 1 else 0) := by
      rw [← hcell]
      show setInd P.U _ * setInd P.U _ * cellInd P.T _ _ * cellInd P.T _ _ = _
      ring
    dsimp only
    rw [e]
    split_ifs <;> push_cast <;> ring
  · rw [if_neg hs, if_neg hs, mul_zero]

theorem K_Aw_vtx (hP : HypW P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w w' : ℤ × ℤ) (c c' : ℕ)
    (hw : Int.gcd w.1 w.2 = 1) (hw' : Int.gcd w'.1 w'.2 = 1)
    (h1 : 0 < (vtx P t w).1) (h2 : 0 ≤ (vtx P t w).2)
    (h1' : 0 < (vtx P t w').1) (h2' : 0 ≤ (vtx P t w').2) :
    K_Aw P t.1 (toNat2 (vtx P t w), c) (toNat2 (vtx P t w'), c') =
      if (goodState P c (r_rel w (r_fib P t.1 t.2)) ∧
          P.ext c (rho2 (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w (phi P t))) ∧
        (goodState P c' (r_rel w' (r_fib P t.1 t.2)) ∧
          P.ext c' (rho2 (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w' (phi P t)))
      then K_Tw P (toNat2 (vtx P t w), c) (toNat2 (vtx P t w'), c') else 0 := by
  obtain ⟨m, hm⟩ := r_fib_vtx P hP ht hw h1 h2
  obtain ⟨m', hm'⟩ := r_fib_vtx P hP ht hw' h1' h2'
  obtain ⟨n, hn⟩ := r2_fib_vtx P hP ht hw h1 h2
  obtain ⟨n', hn'⟩ := r2_fib_vtx P hP ht hw' h1' h2'
  have e : ((goodState P c (r_fib P t.1 (toNat2 (vtx P t w))) ∧
        P.ext c (r2_fib P t.1 (toNat2 (vtx P t w)))) ∧
      (goodState P c' (r_fib P t.1 (toNat2 (vtx P t w'))) ∧
        P.ext c' (r2_fib P t.1 (toNat2 (vtx P t w'))))) ↔
      ((goodState P c (r_rel w (r_fib P t.1 t.2)) ∧
          P.ext c (rho2 (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w (phi P t))) ∧
        (goodState P c' (r_rel w' (r_fib P t.1 t.2)) ∧
          P.ext c' (rho2 (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w' (phi P t)))) := by
    rw [hm, hm', hn, hn', goodState_add_int, goodState_add_int, hP.hext_per, hP.hext_per]
  unfold K_Aw
  exact if_congr e rfl rfl

/-! ## G6 helpers -/

theorem lam_nonneg (hP : HypW P) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ P.k) : 0 ≤ P.lam i := by
  have hH : (4 : ℝ) ≤ (P.H : ℝ) := by exact_mod_cast hP.hH
  have hL : 1 ≤ Real.log (P.H : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have h0 : 0 ≤ P.lam 1 := le_trans (by linarith [Real.log_nonneg hL]) hP.hlam1
  induction i, hi1 using Nat.le_induction with
  | base => exact h0
  | succ n hn ih =>
    have := hP.hlam7 n hn (by omega)
    have := ih (by omega)
    linarith

theorem lam_double (hP : HypW P) {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ P.k) :
    2 * P.lam a ≤ P.lam b := by
  induction b, hab using Nat.le_induction with
  | base =>
    have h1 := hP.hlam7 a ha (by omega)
    have h2 := lam_nonneg P hP ha (by omega)
    linarith
  | succ n hn ih =>
    have h1 := hP.hlam7 n (by omega) (by omega)
    have h2 := lam_nonneg P hP (by omega : 1 ≤ n) (by omega)
    have := ih (by omega)
    linarith

theorem lam_mono (hP : HypW P) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ P.k) :
    P.lam a ≤ P.lam b := by
  rcases Nat.eq_or_lt_of_le hab with h | h
  · rw [h]
  · have := lam_double P hP ha h hb
    have := lam_nonneg P hP ha (by omega)
    linarith

theorem mem_P_i {i : Fin P.k} {p : ℕ} :
    p ∈ P_i P i ↔ (1 ≤ p ∧ p ≤ P.H) ∧ p.Prime ∧ ¬ p ∣ P.H ∧
      Real.exp (P.lam ((i : ℕ) + 1)) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (2 * P.lam ((i : ℕ) + 1)) := by
  unfold P_i markSet
  rw [Finset.mem_filter, Finset.mem_Icc]

theorem G6_mark_lt (hP : HypW P) {i₁ i₂ : Fin P.k} (hlt : i₁ < i₂) {p : ℕ}
    (h1 : p ∈ P_i P i₁) (h2 : p ∈ P_i P i₂) : False := by
  have hlt' : (i₁ : ℕ) < (i₂ : ℕ) := hlt
  have hd := lam_double P hP (a := (i₁ : ℕ) + 1) (b := (i₂ : ℕ) + 1) (by omega) (by omega)
    (by omega)
  have e1 := ((mem_P_i P).mp h1).2.2.2.2
  have e2 := ((mem_P_i P).mp h2).2.2.2.1
  have : Real.exp (2 * P.lam ((i₁ : ℕ) + 1)) ≤ Real.exp (P.lam ((i₂ : ℕ) + 1)) :=
    Real.exp_le_exp.mpr hd
  linarith

theorem G6_mark_disjoint (hP : HypW P) {i₁ i₂ : Fin P.k} (hne : i₁ ≠ i₂) {p : ℕ}
    (h1 : p ∈ P_i P i₁) (h2 : p ∈ P_i P i₂) : False := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact G6_mark_lt P hP hlt h1 h2
  · exact G6_mark_lt P hP hgt h2 h1

/-! ## G6. Line congruences and the modulus of a loop -/

theorem C_set_props (hP : HypW P) {c : ℕ} (hc : c ∈ C_set P) :
    1 ≤ c ∧ c ≤ 8 * P.D * P.Y ∧ Squarefree c ∧ Nat.Coprime c P.H := by
  obtain ⟨hIcc, S, hS, hc_eq⟩ := Finset.mem_filter.mp hc
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hIcc
  refine ⟨h1, h2, ?_⟩
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin P.k)) : Set (Fin P.k)) S := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hp1' := (Finset.mem_powersetCard.mp (hS j₁)).1 hp1
    have hp2' := (Finset.mem_powersetCard.mp (hS j₂)).1 hp2
    exact G6_mark_disjoint P hP hne hp1' hp2'
  have hc_U : c = ∏ p ∈ Finset.univ.biUnion S, p := by
    rw [hc_eq, Finset.prod_biUnion hdisj]
  have hU : ∀ p ∈ Finset.univ.biUnion S, p.Prime ∧ ¬ p ∣ P.H := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨j, -, hpS⟩
    have := (mem_P_i P).mp ((Finset.mem_powersetCard.mp (hS j)).1 hpS)
    exact ⟨this.2.1, this.2.2.1⟩
  obtain ⟨hsq, -⟩ := G6_squarefree_prod_distinct_primes (Finset.univ.biUnion S) id
    (fun p hp => (hU p hp).1) (fun _ _ _ _ h => h)
  refine ⟨?_, ?_⟩
  · rw [hc_U]; simpa using hsq
  · rw [hc_U]
    refine Nat.Coprime.prod_left fun p hp => ?_
    exact (hU p hp).1.coprime_iff_not_dvd.mpr (hU p hp).2

/-! ## G7. The walk bijection at a fixed base triple -/

theorem G7_mem_S_fiber_iff {α : ℕ} {x : (ℕ × ℕ) × ℕ} :
    x ∈ S_fiber P α ↔ (x.1 ∈ B_D P ∧ inFiber P α x.1) ∧ x.2 ∈ x.1.1.divisors ∧
      x.2 ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) x.2 := by
  obtain ⟨v, c⟩ := x
  simp only [S_fiber, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨v', ⟨hv', hf⟩, c', ⟨hc', hle, hpc⟩, rfl, rfl⟩
    exact ⟨⟨hv', hf⟩, hc', hle, hpc⟩
  · rintro ⟨⟨hv, hf⟩, hc, hle, hpc⟩
    exact ⟨v, ⟨hv, hf⟩, c, ⟨hc, hle, hpc⟩, rfl, rfl⟩

theorem G7_mem_Gam_iff {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} :
    γ ∈ Gam P ↔ (∀ j, γ j ∈ WC P) ∧ validLoop P γ := by
  unfold Gam
  rw [Finset.mem_filter, Fintype.mem_piFinset]

theorem G7_mem_WC_iff {u : (ℤ × ℤ) × ℕ} :
    u ∈ WC P ↔ ((-(W_bound P) ≤ u.1.1 ∧ u.1.1 ≤ W_bound P) ∧
      (-(W_bound P) ≤ u.1.2 ∧ u.1.2 ≤ W_bound P) ∧ Int.gcd u.1.1 u.1.2 = 1) ∧
      ((1 ≤ u.2 ∧ u.2 ≤ 8 * P.D * P.Y) ∧ isProdCard P (JJ P + 1) u.2) := by
  unfold WC primW C_set
  simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_Icc]
  tauto

theorem G7_zero_eq : (0 : Fin (2 * RR P + 1)) = ⟨0, Nat.succ_pos _⟩ := Fin.ext (by simp)

theorem G7_RR_pos : 0 < RR P := by
  unfold RR
  exact Nat.two_pow_pos _

theorem liftWalk_mem_FW (hP : HypW P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P)
    {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P) (hc : condTW P t γ) :
    liftWalk P t γ ∈ FW P t := by
  obtain ⟨hpi, hvl⟩ := (G7_mem_Gam_iff P).mp hγ
  obtain ⟨hreg, hdvd⟩ := hc
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, ?_, ?_⟩
  · have hbox := (hreg.1 j).1
    obtain ⟨⟨-, -, hgcd⟩, ⟨⟨-, hle⟩, hpc⟩⟩ := (G7_mem_WC_iff P).mp (hpi j)
    obtain ⟨h1, h2, hB⟩ := (vtx_mem_BD_iff P hP ht (γ j).1).mpr hbox
    have hpos := vtx_pos_of_boxSet P hP ht hbox
    have hfib := vtx_inFiber P hP ht hgcd h1 h2
    refine (G7_mem_S_fiber_iff P).mpr ⟨⟨hB, hfib⟩, ?_, hle, hpc⟩
    show (γ j).2 ∈ (vtx P t (γ j).1).1.toNat.divisors
    refine Nat.mem_divisors.mpr ⟨?_, by omega⟩
    have h3 : (((vtx P t (γ j).1).1.toNat : ℕ) : ℤ) = (vtx P t (γ j).1).1 := Int.toNat_of_nonneg h1
    have h4 := hdvd j
    rw [← h3] at h4
    exact Int.natCast_dvd_natCast.mp h4
  · show toNat2 (vtx P t (γ 0).1) = t.2
    rw [G7_zero_eq P, hvl.1, vtx_one_zero, G7_toNat2_natCast]
  · show toNat2 (vtx P t (γ (Fin.last (2 * RR P))).1) = t.2
    have h := hvl.2.1
    rw [show (Fin.last (2 * RR P)) = ⟨2 * RR P, Nat.lt_succ_self _⟩ from rfl, h, vtx_one_zero,
      G7_toNat2_natCast]

theorem walkWt_liftWalk (hP : HypW P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P)
    {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P) (hc : condTW P t γ) :
    walkWtW P t (liftWalk P t γ) = ∏ j : Fin (2 * RR P), relEdgeW P (γ j.castSucc) (γ j.succ) := by
  obtain ⟨hpi, hvl⟩ := (G7_mem_Gam_iff P).mp hγ
  obtain ⟨⟨hreg, hcell⟩, hdvd⟩ := hc
  have key : ∀ i, Int.gcd (γ i).1.1 (γ i).1.2 = 1 ∧ 0 < (vtx P t (γ i).1).1 ∧
      0 < (vtx P t (γ i).1).2 ∧ (goodState P (γ i).2 (r_rel (γ i).1 (r_fib P t.1 t.2)) ∧
        P.ext (γ i).2 (rho2 (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) (γ i).1
          (phi P t))) ∧
      Nat.Coprime (γ i).2 P.H ∧ 0 < (γ i).2 := by
    intro i
    obtain ⟨⟨-, -, hgcd⟩, hC⟩ := (G7_mem_WC_iff P).mp (hpi i)
    have hCs : (γ i).2 ∈ C_set P := by
      unfold C_set
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hC.1, hC.2⟩
    have hpos := vtx_pos_of_boxSet P hP ht (hreg i).1
    exact ⟨hgcd, hpos.1, hpos.2, ⟨(hreg i).2.1, (hreg i).2.2⟩, (C_set_props P hP hCs).2.2.2,
      (C_set_props P hP hCs).1⟩
  unfold walkWtW
  refine Finset.prod_congr rfl fun j _ => ?_
  obtain ⟨hw, h1, h2, hg, hcop, hc0⟩ := key j.castSucc
  obtain ⟨hw', h1', h2', hg', -, hc0'⟩ := key j.succ
  have hstep : stepCond P ((γ j.castSucc).1, (γ j.castSucc).2) ((γ j.succ).1, (γ j.succ).2) :=
    hvl.2.2.1 j
  have hce : edgeCellOK P (phi P t) ((γ j.castSucc).1, (γ j.castSucc).2)
      ((γ j.succ).1, (γ j.succ).2) := hcell j
  show K_Aw P t.1 (toNat2 (vtx P t (γ j.castSucc).1), (γ j.castSucc).2)
      (toNat2 (vtx P t (γ j.succ).1), (γ j.succ).2) = _
  rw [K_Aw_vtx P hP ht _ _ _ _ hw hw' h1 h2.le h1' h2'.le, if_pos ⟨hg, hg'⟩,
    K_Tw_vtx P hP ht _ _ _ _ h1.le h2.le h1'.le h2'.le hcop hc0 hc0' (hdvd _) (hdvd _),
    if_pos hstep, if_pos hce, one_mul]

theorem liftWalk_injOn (hP : HypW P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) :
    Set.InjOn (liftWalk P t) {γ | condTW P t γ} := by
  intro γ₁ h₁ γ₂ h₂ heq
  funext j
  have hj := congrFun heq j
  simp only [liftWalk, toNat2, Prod.mk.injEq] at hj
  obtain ⟨⟨hx, hy⟩, hc⟩ := hj
  have p1 := vtx_pos_of_boxSet P hP ht (h₁.1.1 j).1
  have p2 := vtx_pos_of_boxSet P hP ht (h₂.1.1 j).1
  have hvv : vtx P t (γ₁ j).1 = vtx P t (γ₂ j).1 := by
    have e1 := Int.toNat_of_nonneg p1.1.le
    have e2 := Int.toNat_of_nonneg p1.2.le
    have e3 := Int.toNat_of_nonneg p2.1.le
    have e4 := Int.toNat_of_nonneg p2.2.le
    refine Prod.ext ?_ ?_
    · rw [← e1, ← e3, hx]
    · rw [← e2, ← e4, hy]
  exact Prod.ext (vtx_injective P hP ht hvv) hc

theorem exists_of_walkWt_ne_zero (hP : HypW P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P)
    {γ' : Fin (2 * RR P + 1) → (ℕ × ℕ) × ℕ} (hγ' : γ' ∈ FW P t) (hne : walkWtW P t γ' ≠ 0) :
    ∃ γ ∈ Gam P, condTW P t γ ∧ liftWalk P t γ = γ' := by
  obtain ⟨hpi, h0, hlast⟩ := Finset.mem_filter.mp hγ'
  rw [Fintype.mem_piFinset] at hpi
  have hS := fun j => (G7_mem_S_fiber_iff P).mp (hpi j)
  have hex : ∀ j, ∃ w : ℤ × ℤ, Int.gcd w.1 w.2 = 1 ∧
      vtx P t w = (((γ' j).1.1 : ℤ), ((γ' j).1.2 : ℤ)) :=
    fun j => vtx_surj P hP ht (hS j).1.2
  choose w hw using hex
  have hne0 : ∀ j, (γ' j).1.1 ≠ 0 := fun j => (Nat.mem_divisors.mp (hS j).2.1).2
  have hcdvd : ∀ j, (γ' j).2 ∣ (γ' j).1.1 := fun j => (Nat.mem_divisors.mp (hS j).2.1).1
  have hv1 : ∀ j, (vtx P t (w j)).1 = ((γ' j).1.1 : ℤ) := fun j => by rw [(hw j).2]
  have hv2 : ∀ j, (vtx P t (w j)).2 = ((γ' j).1.2 : ℤ) := fun j => by rw [(hw j).2]
  have hvtx1 : ∀ j, 0 < (vtx P t (w j)).1 := fun j => by
    rw [hv1 j]; exact_mod_cast Nat.pos_of_ne_zero (hne0 j)
  have hvtx2 : ∀ j, 0 ≤ (vtx P t (w j)).2 := fun j => by
    rw [hv2 j]; exact Int.natCast_nonneg _
  have htoNat : ∀ j, toNat2 (vtx P t (w j)) = (γ' j).1 := fun j => by
    rw [(hw j).2, G7_toNat2_natCast]
  have hbox : ∀ j, phi P t ∈ boxSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) (w j) :=
    fun j => (vtx_mem_BD_iff P hP ht (w j)).mp
      ⟨(hvtx1 j).le, hvtx2 j, by rw [htoNat j]; exact (hS j).1.1⟩
  have hC : ∀ j, (γ' j).2 ∈ C_set P := fun j => by
    unfold C_set
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, (hS j).2.2.1⟩, (hS j).2.2.2⟩
    exact Nat.pos_of_mem_divisors (hS j).2.1
  have hcop : ∀ j, Nat.Coprime (γ' j).2 P.H := fun j => (C_set_props P hP (hC j)).2.2.2
  have hc0 : ∀ j, 0 < (γ' j).2 := fun j => (C_set_props P hP (hC j)).1
  have hdz : ∀ j, (((γ' j).2 : ℕ) : ℤ) ∣ (vtx P t (w j)).1 := fun j => by
    rw [hv1 j]; exact Int.natCast_dvd_natCast.mpr (hcdvd j)
  have hγ'eq : ∀ j, γ' j = (toNat2 (vtx P t (w j)), (γ' j).2) := fun j => by
    rw [htoNat j]
  have hedge : ∀ j : Fin (2 * RR P),
      (goodState P (γ' j.castSucc).2 (r_rel (w j.castSucc) (r_fib P t.1 t.2)) ∧
        P.ext (γ' j.castSucc).2 (rho2 (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ))
          (w j.castSucc) (phi P t))) ∧
      (goodState P (γ' j.succ).2 (r_rel (w j.succ) (r_fib P t.1 t.2)) ∧
        P.ext (γ' j.succ).2 (rho2 (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ))
          (w j.succ) (phi P t))) ∧
      stepCond P (w j.castSucc, (γ' j.castSucc).2) (w j.succ, (γ' j.succ).2) ∧
      edgeCellOK P (phi P t) (w j.castSucc, (γ' j.castSucc).2) (w j.succ, (γ' j.succ).2) := by
    intro j
    have h : K_Aw P t.1 (γ' j.castSucc) (γ' j.succ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hne j (Finset.mem_univ _)
    rw [hγ'eq j.castSucc, hγ'eq j.succ,
      K_Aw_vtx P hP ht _ _ _ _ (hw _).1 (hw _).1 (hvtx1 _) (hvtx2 _) (hvtx1 _) (hvtx2 _)] at h
    by_cases hg : (goodState P (γ' j.castSucc).2 (r_rel (w j.castSucc) (r_fib P t.1 t.2)) ∧
        P.ext (γ' j.castSucc).2 (rho2 (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ))
          (w j.castSucc) (phi P t))) ∧
      (goodState P (γ' j.succ).2 (r_rel (w j.succ) (r_fib P t.1 t.2)) ∧
        P.ext (γ' j.succ).2 (rho2 (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ))
          (w j.succ) (phi P t)))
    · rw [if_pos hg, K_Tw_vtx P hP ht _ _ _ _ (hvtx1 _).le (hvtx2 _) (hvtx1 _).le (hvtx2 _)
        (hcop _) (hc0 _) (hc0 _) (hdz _) (hdz _)] at h
      by_cases hs : stepCond P (w j.castSucc, (γ' j.castSucc).2) (w j.succ, (γ' j.succ).2)
      · rw [if_pos hs] at h
        by_cases hce : edgeCellOK P (phi P t) (w j.castSucc, (γ' j.castSucc).2)
            (w j.succ, (γ' j.succ).2)
        · exact ⟨hg.1, hg.2, hs, hce⟩
        · rw [if_neg hce, zero_mul] at h
          exact absurd rfl h
      · rw [if_neg hs] at h
        exact absurd rfl h
    · rw [if_neg hg] at h
      exact absurd rfl h
  have hgood : ∀ i, goodState P (γ' i).2 (r_rel (w i) (r_fib P t.1 t.2)) ∧
      P.ext (γ' i).2 (rho2 (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) (w i)
        (phi P t)) := by
    intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact (hedge j).1
    · have hR := G7_RR_pos P
      have hj : (⟨2 * RR P - 1, by omega⟩ : Fin (2 * RR P)).succ = Fin.last (2 * RR P) :=
        Fin.ext (by simp; omega)
      have := (hedge ⟨2 * RR P - 1, by omega⟩).2.1
      rwa [hj] at this
  have hw0 : ∀ i, (γ' i).1 = t.2 → w i = (1, 0) := by
    intro i hi
    apply vtx_injective P hP ht
    rw [vtx_one_zero, (hw i).2, hi]
  refine ⟨fun j => (w j, (γ' j).2), ?_,
    ⟨⟨fun j => ⟨hbox j, (hgood j).1, (hgood j).2⟩, fun j => (hedge j).2.2.2⟩, fun j => ?_⟩, ?_⟩
  · refine (G7_mem_Gam_iff P).mpr ⟨fun j => ?_, ?_, ?_, fun j => (hedge j).2.2.1, ?_⟩
    · obtain ⟨hb1, hb2⟩ := vtx_bound P hP ht (hbox j)
      obtain ⟨hC1, hC2⟩ := Finset.mem_filter.mp (hC j)
      refine (G7_mem_WC_iff P).mpr ⟨⟨abs_le.mp hb1, abs_le.mp hb2, (hw j).1⟩,
        Finset.mem_Icc.mp hC1, hC2⟩
    · show w ⟨0, Nat.succ_pos _⟩ = (1, 0)
      apply hw0
      rw [← G7_zero_eq P]
      exact h0
    · show w ⟨2 * RR P, Nat.lt_succ_self _⟩ = (1, 0)
      exact hw0 _ hlast
    · intro p hp j₁ j₂ hd1 hd2
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hi
      have hx1 : (p : ℤ) ∣ (vtx P t (w j₁)).1 := by
        rw [hv1 j₁]; exact Int.natCast_dvd_natCast.mpr (dvd_trans hd1 (hcdvd j₁))
      have hx2 : (p : ℤ) ∣ (vtx P t (w j₂)).1 := by
        rw [hv1 j₂]; exact Int.natCast_dvd_natCast.mpr (dvd_trans hd2 (hcdvd j₂))
      have hdet := vtx_det P hP ht (w j₁) (w j₂)
      have hmul : (p : ℤ) ∣ -(P.H : ℤ) * ((w j₁).1 * (w j₂).2 - (w j₁).2 * (w j₂).1) := by
        rw [← hdet]
        exact dvd_sub (dvd_mul_of_dvd_left hx1 _) (dvd_mul_of_dvd_right hx2 _)
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
      rcases hpZ.dvd_or_dvd hmul with h | h
      · exfalso
        rw [dvd_neg] at h
        have hpH : p ∣ P.H := Int.natCast_dvd_natCast.mp h
        have hcp : Nat.Coprime p P.H := Nat.Coprime.coprime_dvd_left hd1 (hcop j₁)
        exact hpp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcp hpH)
      · exact h
  · show ((γ' j).2 : ℤ) ∣ (vtx P t (w j)).1
    exact hdz j
  · funext j
    show (toNat2 (vtx P t (w j)), (γ' j).2) = γ' j
    rw [htoNat j]

/-! ## G8. T_RW as a sum over relative loops -/

theorem walk_sum_eq (hP : HypW P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) :
    ∑ γ' ∈ FW P t, walkWtW P t γ' =
      ∑ γ ∈ Gam P, if condTW P t γ then
        ∏ j : Fin (2 * RR P), relEdgeW P (γ j.castSucc) (γ j.succ) else 0 := by
  have hcond : ∀ γ ∈ Gam P,
      (if condTW P t γ then ∏ j : Fin (2 * RR P), relEdgeW P (γ j.castSucc) (γ j.succ) else 0) ≠ 0 →
        condTW P t γ := by
    intro γ _ hne
    by_contra hc
    exact hne (ite_eq_right hc)
  symm
  refine Finset.sum_bij_ne_zero (fun γ _ _ => liftWalk P t γ) ?_ ?_ ?_ ?_
  · intro γ hγ hne
    exact liftWalk_mem_FW P hP ht hγ (hcond γ hγ hne)
  · intro γ₁ h₁ h₁' γ₂ h₂ h₂' heq
    exact liftWalk_injOn P hP ht (hcond γ₁ h₁ h₁') (hcond γ₂ h₂ h₂') heq
  · intro γ' hγ' hne
    obtain ⟨γ, hγ, hc, rfl⟩ := exists_of_walkWt_ne_zero P hP ht hγ' hne
    refine ⟨γ, hγ, ?_, rfl⟩
    rw [ite_eq_left hc, ← walkWt_liftWalk P hP ht hγ hc]
    exact hne
  · intro γ hγ hne
    have hc := hcond γ hγ hne
    rw [ite_eq_left hc, walkWt_liftWalk P hP ht hγ hc]

theorem condT_iff (hP : HypW P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P)
    {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P) :
    condTW P t γ ↔ (t ∈ Xg P γ ∧ phi P t ∈ RegionW P γ) := by
  obtain ⟨hpi, hv⟩ := Finset.mem_filter.mp hγ
  have hWC : ∀ j, γ j ∈ WC P := fun j => Fintype.mem_piFinset.mp hpi j
  have hprim : ∀ j, Int.gcd (γ j).1.1 (γ j).1.2 = 1 := fun j =>
    (Finset.mem_filter.mp (Finset.mem_product.mp (hWC j)).1).2
  have hsq : ∀ j, Squarefree (γ j).2 := fun j =>
    (C_set_props P hP (Finset.mem_product.mp (hWC j)).2).2.2.1
  have hline := dvd_iff_line γ hprim hsq hv.2.2.2 (t.2.1 : ℤ) (x0Of P t : ℤ)
  have hXg : t ∈ Xg P γ ↔ ∀ p ∈ Pset γ,
      (p : ℤ) ∣ apOf γ p * (t.2.1 : ℤ) + bpOf γ p * (x0Of P t : ℤ) := by
    unfold Xg
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨ht, h⟩⟩
  have hvtx : ∀ j, (vtx P t (γ j).1).1 = (γ j).1.1 * (t.2.1 : ℤ) + (γ j).1.2 * (x0Of P t : ℤ) :=
    fun j => rfl
  constructor
  · rintro ⟨hR, hd⟩
    refine ⟨hXg.mpr (hline.mp fun j => ?_), hR⟩
    rw [← hvtx j]
    exact hd j
  · rintro ⟨hX, hR⟩
    refine ⟨hR, fun j => ?_⟩
    rw [hvtx j]
    exact hline.mpr (hXg.mp hX) j

theorem TR_eq (hP : HypW P) : T_RW P = ∑ γ ∈ Gam P, wtW P γ * ((cntW P γ : ℕ) : ℂ) := by
  rw [TR_walks P]
  have step1 : ∀ t ∈ Base P, (κ_J P : ℂ) * ∑ γ' ∈ FW P t, walkWtW P t γ' =
      ∑ γ ∈ Gam P, if t ∈ (Xg P γ).filter (fun t => phi P t ∈ RegionW P γ) then wtW P γ else 0 := by
    intro t ht
    rw [walk_sum_eq P hP ht, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun γ hγ => ?_)
    have hiff : condTW P t γ ↔ t ∈ (Xg P γ).filter (fun t => phi P t ∈ RegionW P γ) := by
      rw [condT_iff P hP ht hγ, Finset.mem_filter]
    by_cases h : condTW P t γ
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      rfl
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h')), mul_zero]
  rw [Finset.sum_congr rfl step1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun γ _ => ?_)
  have hsub : (Xg P γ).filter (fun t => phi P t ∈ RegionW P γ) ⊆ Base P := fun t ht =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub, Finset.sum_const, nsmul_eq_mul,
    mul_comm]
  rfl

theorem cnt_eq_inter (hP : HypW P) (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) :
    cntW P γ = ((Xg P γ).filter (fun t => phi P t ∈ RegionW P γ ∩ bigBox)).card := by
  unfold cntW
  congr 1
  refine Finset.filter_congr (fun t ht => ?_)
  have hB : t ∈ Base P := (Finset.mem_filter.mp ht).1
  exact ⟨fun h => ⟨h, phi_mem_bigBox P hP hB⟩, fun h => h.1⟩


/-! ## G9. avgMW as a sum of volumes -/

set_option maxHeartbeats 1000000 in
theorem M_edge (s t₀ r_tilde : ℝ) (u u' : (ℤ × ℤ) × ℕ) :
    (let d := Nat.gcd u.2 u'.2
     let b := u.2 / d
     let a := u'.2 / d
     let detw : ℤ := u.1.1 * u'.1.2 - u.1.2 * u'.1.1
     let x := ((P.D * P.Y * P.M : ℕ) : ℝ) * s
     let y := (P.N₀ : ℝ) * t₀
     let p1 := cellPtW x y (P.H : ℝ) r_tilde u u'
     let p2 := cellPtW x y (P.H : ℝ) r_tilde u' u
     (((setInd P.U a * setInd P.U b *
       (if (P.T a).1 ≤ p1 ∧ p1 ≤ (P.T a).2 then (1 : ℝ) else 0) *
       (if (P.T b).1 ≤ p2 ∧ p2 ≤ (P.T b).2 then (1 : ℝ) else 0)) : ℝ) : ℂ) *
     (((1 : ℝ) / (((JJ P + 1 : ℝ) ^ P.k) * Vp P) * ((P.D : ℝ) / (d : ℝ)) *
       P.η ((a : ℝ) / (P.Y : ℝ)) * P.η ((b : ℝ) / (P.Y : ℝ))) : ℂ) *
       H_min_rel P ((-detw) / (d : ℤ)) a b) =
    (if edgeCellOK P (s, t₀, r_tilde) u u' then (1 : ℂ) else 0) * relEdgeW P u u' := by
  dsimp only
  simp only [relEdgeW, edgeCellOK]
  split_ifs <;> first | (exfalso; tauto) | (push_cast; ring)

set_option maxHeartbeats 1000000 in
theorem M_RW_eq (s t r : ℝ) :
    M_RW P s t r = ∑ γ ∈ Gam P,
      if (s, t, r) ∈ RegionW P γ then (ChowlaMT.rho γ : ℂ) * wtW P γ else 0 := by
  have hsplit : ∀ γ ∈ Gam P,
      (if (s, t, r) ∈ RegionW P γ then (ChowlaMT.rho γ : ℂ) * wtW P γ else 0) =
      if (∀ j, (s, t, r) ∈ boxSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) (γ j).1 ∧
          goodState P (γ j).2 (r_rel (γ j).1 r) ∧
          P.ext (γ j).2 (rho2 (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) (γ j).1
            (s, t, r))) then
        (if ∀ j : Fin (2 * RR P), edgeCellOK P (s, t, r) (γ j.castSucc) (γ j.succ) then
          (ChowlaMT.rho γ : ℂ) * wtW P γ else 0)
      else 0 := by
    intro γ _
    by_cases hA : ∀ j, (s, t, r) ∈ boxSet (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ))
          (γ j).1 ∧ goodState P (γ j).2 (r_rel (γ j).1 r) ∧
          P.ext (γ j).2 (rho2 (P.H : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) (γ j).1
            (s, t, r))
    · rw [if_pos hA]
      by_cases hB : ∀ j : Fin (2 * RR P), edgeCellOK P (s, t, r) (γ j.castSucc) (γ j.succ)
      · rw [if_pos hB, if_pos (show (s, t, r) ∈ RegionW P γ from ⟨hA, hB⟩)]
      · rw [if_neg hB, if_neg (show (s, t, r) ∉ RegionW P γ from fun h => hB h.2)]
    · rw [if_neg hA, if_neg (show (s, t, r) ∉ RegionW P γ from fun h => hA h.1)]
  rw [Finset.sum_congr rfl hsplit, ← Finset.sum_filter]
  unfold M_RW
  dsimp only
  apply Finset.sum_congr
  · ext γ
    rw [Finset.mem_filter, Finset.mem_filter, Gam, Finset.mem_filter]
    simp only [Fintype.mem_piFinset, WC, primW, Finset.mem_product, Finset.mem_filter,
      Set.mem_ofPred_eq, boxSet]
    constructor
    · rintro ⟨h, hv⟩
      exact ⟨⟨fun j => ⟨⟨(h j).1.1.1, (h j).1.1.2.1⟩, (h j).1.2⟩, hv⟩,
        fun j => ⟨(h j).1.1.2.2, (h j).2.1, (h j).2.2⟩⟩
    · rintro ⟨⟨h, hv⟩, h'⟩
      exact ⟨fun j => ⟨⟨⟨(h j).1.1, (h j).1.2, (h' j).1⟩, (h j).2⟩, (h' j).2.1, (h' j).2.2⟩, hv⟩
  · intro γ _
    calc _ = (κ_J P : ℂ) *
          (∏ p ∈ Finset.univ.biUnion (fun j : Fin (2 * RR P + 1) => (γ j).2.primeFactors),
            (((1 : ℝ) / ((p : ℝ) + 1)) : ℂ)) *
          ∏ j : Fin (2 * RR P), ((if edgeCellOK P (s, t, r) (γ j.castSucc) (γ j.succ)
            then (1 : ℂ) else 0) * relEdgeW P (γ j.castSucc) (γ j.succ)) := by
          congr 1
          exact Finset.prod_congr rfl fun j _ => M_edge P s t r _ _
      _ = _ := by
          rw [Finset.prod_mul_distrib, Finset.prod_boole]
          by_cases hc : ∀ j ∈ (Finset.univ : Finset (Fin (2 * RR P))),
              edgeCellOK P (s, t, r) (γ j.castSucc) (γ j.succ)
          · rw [if_pos hc, if_pos (fun j => hc j (Finset.mem_univ _))]
            simp only [ChowlaMT.rho, wtW, Pset]
            push_cast
            ring
          · rw [if_neg hc, if_neg (fun h => hc (fun j _ => h j))]
            ring

theorem G9b_goodState_measurable (c : ℕ) : Measurable (fun r : ℝ => goodState P c r) := by
  have hd := G9b_distInt_measurable
  unfold goodState
  refine Measurable.and ?_ ?_
  · refine Measurable.forall fun b => Measurable.imp measurable_const ?_
    refine Measurable.forall fun l => Measurable.imp measurable_const ?_
    exact G9b_lt measurable_const (hd.comp (measurable_const.mul measurable_id'))
  · refine Measurable.forall fun I => ?_
    refine Measurable.forall fun hI => ?_
    dsimp only
    refine G9b_le ?_ measurable_const
    refine G9b_sumfilter _ _ _ (fun Tf => ?_)
    refine Measurable.exists fun d₁ => Measurable.and measurable_const ?_
    refine Measurable.exists fun d₂ => Measurable.and measurable_const ?_
    refine Measurable.exists fun Z₁ => Measurable.and measurable_const ?_
    refine Measurable.exists fun Z₂ => Measurable.and measurable_const ?_
    refine Measurable.and measurable_const ?_
    exact G9b_lt (hd.comp (measurable_const.mul measurable_id')) measurable_const

theorem edgeCellOK_measurable (u u' : (ℤ × ℤ) × ℕ) :
    Measurable (fun q : ℝ × ℝ × ℝ => edgeCellOK P q u u') := by
  simp only [edgeCellOK, cellPtW]
  refine Measurable.and (Measurable.and ?_ ?_) (Measurable.and ?_ ?_) <;>
    exact measurableSet_setOfPred.mp (measurableSet_le (by fun_prop) (by fun_prop))

theorem RegionW_measurable (hP : HypW P) {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ}
    (hγ : γ ∈ Gam P) : MeasurableSet (RegionW P γ) := by
  unfold RegionW
  refine measurableSet_setOfPred.mpr (Measurable.and (Measurable.forall fun j =>
    Measurable.and ?_ (Measurable.and ?_ ?_)) (Measurable.forall fun j =>
      edgeCellOK_measurable P _ _))
  · exact measurable_mem.mpr (G9b_boxSet_measurable _ _ _)
  · exact (G9b_goodState_measurable P _).comp
      ((G9b_r_rel_measurable _).comp (measurable_snd.snd))
  · obtain ⟨Z, -, hZ⟩ := hP.hext_sw (γ j).2
      (Finset.mem_product.mp (((G7_mem_Gam_iff P).mp hγ).1 j)).2
    exact (measurable_of_switch (P.ext (γ j).2) Z hZ).comp (measurable_rho2 _ _ _)

theorem avgMW_eq (hP : HypW P) :
    avgMW P = ∑ γ ∈ Gam P, wtW P γ *
      (((6 / Real.pi ^ 2 * ChowlaMT.rho γ *
        (MeasureTheory.volume (RegionW P γ ∩ bigBox)).toReal : ℝ)) : ℂ) := by
  have h := iter_integral_indicator (Gam P) (RegionW P) (fun γ hγ => RegionW_measurable P hP hγ)
    (fun γ => (ChowlaMT.rho γ : ℂ) * wtW P γ)
  unfold avgMW
  simp only [M_RW_eq P]
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun γ _ => ?_)
  push_cast
  ring

theorem error_decomp (hP : HypW P) :
    ‖T_RW P / (((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) : ℂ) - avgMW P‖ ≤
      ∑ γ ∈ Gam P, ‖wtW P γ‖ * |((cntW P γ : ℕ) : ℝ) / (Areal P * (P.N₀ : ℝ)) -
        6 / Real.pi ^ 2 * ChowlaMT.rho γ * (MeasureTheory.volume (RegionW P γ ∩ bigBox)).toReal| := by
  have hZ : (((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) : ℂ) =
      ((Areal P * (P.N₀ : ℝ) : ℝ) : ℂ) := by
    unfold Areal
    push_cast
    ring
  rw [TR_eq P hP, avgMW_eq P hP, hZ, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
  have e : wtW P γ * ((cntW P γ : ℕ) : ℂ) / ((Areal P * (P.N₀ : ℝ) : ℝ) : ℂ) -
      wtW P γ * (((6 / Real.pi ^ 2 * ChowlaMT.rho γ *
        (MeasureTheory.volume (RegionW P γ ∩ bigBox)).toReal : ℝ)) : ℂ) =
      wtW P γ * ((((cntW P γ : ℕ) : ℝ) / (Areal P * (P.N₀ : ℝ)) -
        6 / Real.pi ^ 2 * ChowlaMT.rho γ * (MeasureTheory.volume (RegionW P γ ∩ bigBox)).toReal : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]

end KcSec10.W.TR
