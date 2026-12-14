import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Transfer.Walk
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


set_option maxHeartbeats 4000000 in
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

set_option maxHeartbeats 4000000 in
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

set_option maxHeartbeats 4000000 in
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

set_option maxHeartbeats 4000000 in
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
     let p1 := cellPtW x y (P.N : ℝ) r_tilde u u'
     let p2 := cellPtW x y (P.N : ℝ) r_tilde u' u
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
      if (∀ j, (s, t, r) ∈ boxSet (P.N : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) (γ j).1 ∧
          goodState P (γ j).2 (r_rel (γ j).1 r) ∧
          P.ext (γ j).2 (rho2 (P.N : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) (γ j).1
            (s, t, r))) then
        (if ∀ j : Fin (2 * RR P), edgeCellOK P (s, t, r) (γ j.castSucc) (γ j.succ) then
          (ChowlaMT.rho γ : ℂ) * wtW P γ else 0)
      else 0 := by
    intro γ _
    by_cases hA : ∀ j, (s, t, r) ∈ boxSet (P.N : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ))
          (γ j).1 ∧ goodState P (γ j).2 (r_rel (γ j).1 r) ∧
          P.ext (γ j).2 (rho2 (P.N : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) (γ j).1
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

set_option maxHeartbeats 4000000 in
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

set_option maxHeartbeats 4000000 in
theorem edgeCellOK_measurable (u u' : (ℤ × ℤ) × ℕ) :
    Measurable (fun q : ℝ × ℝ × ℝ => edgeCellOK P q u u') := by
  simp only [edgeCellOK, cellPtW]
  refine Measurable.and (Measurable.and ?_ ?_) (Measurable.and ?_ ?_) <;>
    exact measurableSet_setOfPred.mp (measurableSet_le (by fun_prop) (by fun_prop))

set_option maxHeartbeats 4000000 in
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
    exact (KcSec10.W.TR.measurable_of_switch (P.ext (γ j).2) Z hZ).comp (KcSec10.W.TR.measurable_rho2 _ _ _)

set_option maxHeartbeats 4000000 in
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

set_option maxHeartbeats 4000000 in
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


end KcShift95.Transfer
