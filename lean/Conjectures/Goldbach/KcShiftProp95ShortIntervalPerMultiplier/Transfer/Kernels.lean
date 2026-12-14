import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Transfer.Geometry
namespace KcShift95.Transfer

open scoped BigOperators
open Classical
open KcSec10.W
open KcSec10.W.TR (F1 F2 rho2 cellSet extSet)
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
  have hHne : P.N ≠ 0 := hP.hNne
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
    show ((((((vtx P t w).2.toNat : ℤ) - (t.1 : ℤ) * ((vtx P t w).1.toNat : ℤ)) / P.N :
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

theorem G4_H_min_mul (hH : P.N ≠ 0) (u : ℤ) (a b : ℕ) :
    H_min P (P.N * u) a b = H_min_rel P u a b := by
  have hHr : (P.N : ℝ) ≠ 0 := by exact_mod_cast hH
  have harg : (((P.N * u : ℤ) : ℝ) / ((P.N : ℝ) * (P.Y : ℝ))) = (u : ℝ) / (P.Y : ℝ) := by
    rw [Int.cast_mul, mul_div_mul_left _ _ hHr]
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
    (h1' : 0 ≤ (vtx P t w').1) (h2' : 0 ≤ (vtx P t w').2) (hc : Nat.Coprime c P.N.natAbs) :
    K_T0 P (toNat2 (vtx P t w), c) (toNat2 (vtx P t w'), c') =
      if stepCond P (w, c) (w', c') then relEdge0 P (w, c) (w', c') else 0 := by
  have hdet := vtx_det P hP ht w w'
  have hd : Nat.Coprime (Nat.gcd c c') P.N.natAbs :=
    Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left c c') hc
  have hdz : IsCoprime ((Nat.gcd c c' : ℕ) : ℤ) P.N := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
    exact hd
  have hiff : ((Nat.gcd c c' : ℕ) : ℤ) ∣ -P.N * (w.1 * w'.2 - w.2 * w'.1) ↔
      ((Nat.gcd c c' : ℕ) : ℤ) ∣ (w.1 * w'.2 - w.2 * w'.1) := by
    constructor
    · intro h
      rw [neg_mul, dvd_neg] at h
      exact hdz.dvd_of_dvd_mul_left h
    · intro h
      exact Dvd.dvd.mul_left h _
  have hHne : P.N ≠ 0 := hP.hNne
  unfold K_T0
  simp only [toNat2, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2, Int.toNat_of_nonneg h1',
    Int.toNat_of_nonneg h2', hdet]
  split_ifs with hA hB hB
  · obtain ⟨q, hq⟩ := hiff.mp hA.2.2.2.2
    have hdpos : 0 < Nat.gcd c c' := lt_of_lt_of_le hP.hD1 hA.2.2.1
    have hd0 : ((Nat.gcd c c' : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hdpos.ne'
    have e1 : -P.N * (w.1 * w'.2 - w.2 * w'.1) / ((Nat.gcd c c' : ℕ) : ℤ) =
        P.N * (-q) := by
      rw [hq, show -P.N * (((Nat.gcd c c' : ℕ) : ℤ) * q) =
        (P.N * (-q)) * ((Nat.gcd c c' : ℕ) : ℤ) by ring, Int.mul_ediv_cancel _ hd0]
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
      ((vtx P t w).1 : ℝ) * (t.2.2 : ℝ) - (P.N : ℝ) * (w.2 : ℝ) := by
  have hdet := vtx_det P hP ht w (1, 0)
  rw [vtx_one_zero] at hdet
  have hdetZ : (vtx P t w).1 * (t.2.2 : ℤ) - (vtx P t w).2 * (t.2.1 : ℤ) = P.N * w.2 := by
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
        (P.N : ℝ) (phi P t).2.2 (w, c) (w', c') := by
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
      (((vtx P t w').1 : ℝ) * (t.2.2 : ℝ) - (P.N : ℝ) * (w'.2 : ℝ)) / (t.2.1 : ℝ) := by
    rw [eq_div_iff hxR]; exact vtx_snd_real P hP ht w'
  simp only [toNat2]
  rw [Nat.cast_mul, Nat.cast_div hdN hcR, e1, e2, hv2', vtx_fst_real, vtx_fst_real]
  simp only [cellPtW]
  rw [phi_x P hP, phi_y P hP]
  simp only [phi, r_fib_eq]
  field_simp

theorem rho2_phi (hP : HypW P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w : ℤ × ℤ) :
    rho2 (P.N : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w (phi P t) =
      -r_rel w (r_fib P t.1 t.2) +
        (P.N : ℝ) / (((vtx P t w).1 : ℝ) * ((vtx P t w).2 : ℝ)) := by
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
  have hF2 : F2 (P.N : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w (phi P t) =
      ((vtx P t w).2 : ℝ) / (P.N₀ : ℝ) := by
    have hv2 : ((vtx P t w).2 : ℝ) =
        (((vtx P t w).1 : ℝ) * (t.2.2 : ℝ) - (P.N : ℝ) * (w.2 : ℝ)) / (t.2.1 : ℝ) := by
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
      rho2 (P.N : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w (phi P t) + m := by
  obtain ⟨m, hm⟩ := r_fib_vtx P hP ht hw h1 h2
  have e1 : (((toNat2 (vtx P t w)).1 : ℕ) : ℝ) = ((vtx P t w).1 : ℝ) := by
    simp only [toNat2]; rw [← Int.cast_natCast, Int.toNat_of_nonneg h1.le]
  have e2 : (((toNat2 (vtx P t w)).2 : ℕ) : ℝ) = ((vtx P t w).2 : ℝ) := by
    simp only [toNat2]; rw [← Int.cast_natCast, Int.toNat_of_nonneg h2]
  have hX : -(r_fib P t.1 (toNat2 (vtx P t w))) + (P.N : ℝ) /
      ((((toNat2 (vtx P t w)).1 : ℕ) : ℝ) * (((toNat2 (vtx P t w)).2 : ℕ) : ℝ)) =
      rho2 (P.N : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w (phi P t) + ((-m : ℤ) : ℝ) := by
    rw [hm, rho2_phi P hP ht w, e1, e2]
    push_cast
    ring
  refine ⟨-⌊rho2 (P.N : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w (phi P t)⌋, ?_⟩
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
    (h1' : 0 ≤ (vtx P t w').1) (h2' : 0 ≤ (vtx P t w').2) (hc : Nat.Coprime c P.N.natAbs)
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
          P.ext c (rho2 (P.N : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w (phi P t))) ∧
        (goodState P c' (r_rel w' (r_fib P t.1 t.2)) ∧
          P.ext c' (rho2 (P.N : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w' (phi P t)))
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
          P.ext c (rho2 (P.N : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w (phi P t))) ∧
        (goodState P c' (r_rel w' (r_fib P t.1 t.2)) ∧
          P.ext c' (rho2 (P.N : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) w' (phi P t)))) := by
    rw [hm, hm', hn, hn', goodState_add_int, goodState_add_int, hP.hext_per, hP.hext_per]
  unfold K_Aw
  exact if_congr e rfl rfl

/-! ## G6 helpers -/


end KcShift95.Transfer
