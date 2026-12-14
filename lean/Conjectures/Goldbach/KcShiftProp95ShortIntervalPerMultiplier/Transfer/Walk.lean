import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Lem51
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Transfer.Kernels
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

set_option maxHeartbeats 8000000 in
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

set_option maxHeartbeats 8000000 in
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

set_option maxHeartbeats 8000000 in
theorem lam_mono (hP : HypW P) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ P.k) :
    P.lam a ≤ P.lam b := by
  rcases Nat.eq_or_lt_of_le hab with h | h
  · rw [h]
  · have := lam_double P hP ha h hb
    have := lam_nonneg P hP ha (by omega)
    linarith

set_option maxHeartbeats 8000000 in
theorem mem_P_i {i : Fin P.k} {p : ℕ} :
    p ∈ P_i P i ↔ (1 ≤ p ∧ p ≤ P.H) ∧ p.Prime ∧ ¬ p ∣ P.H ∧
      Real.exp (P.lam ((i : ℕ) + 1)) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (2 * P.lam ((i : ℕ) + 1)) := by
  unfold P_i markSet
  rw [Finset.mem_filter, Finset.mem_Icc]

set_option maxHeartbeats 8000000 in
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

set_option maxHeartbeats 8000000 in
theorem G6_mark_disjoint (hP : HypW P) {i₁ i₂ : Fin P.k} (hne : i₁ ≠ i₂) {p : ℕ}
    (h1 : p ∈ P_i P i₁) (h2 : p ∈ P_i P i₂) : False := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact G6_mark_lt P hP hlt h1 h2
  · exact G6_mark_lt P hP hgt h2 h1

/-! ## G6. Line congruences and the modulus of a loop -/

set_option maxHeartbeats 8000000 in
theorem C_set_props (hP : HypW P) {c : ℕ} (hc : c ∈ C_set P) :
    1 ≤ c ∧ c ≤ 8 * P.D * P.Y ∧ Squarefree c ∧ Nat.Coprime c P.N.natAbs := by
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
  have hU : ∀ p ∈ Finset.univ.biUnion S, p.Prime ∧ ¬ p ∣ P.N.natAbs := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨j, -, hpS⟩
    have := (mem_P_i P).mp ((Finset.mem_powersetCard.mp (hS j)).1 hpS)
    refine ⟨this.2.1, fun hd => ?_⟩
    have hh : (p:ℤ) ∣ (P.N.natAbs:ℤ) := Int.natCast_dvd_natCast.mpr hd
    exact hP.hmarkCop j p ((Finset.mem_powersetCard.mp (hS j)).1 hpS) (by simpa using hh)
  obtain ⟨hsq, -⟩ := G6_squarefree_prod_distinct_primes (Finset.univ.biUnion S) id
    (fun p hp => (hU p hp).1) (fun _ _ _ _ h => h)
  refine ⟨?_, ?_⟩
  · rw [hc_U]; simpa using hsq
  · rw [hc_U]
    refine Nat.Coprime.prod_left fun p hp => ?_
    exact (hU p hp).1.coprime_iff_not_dvd.mpr (hU p hp).2

/-! ## G7. The walk bijection at a fixed base triple -/

set_option maxHeartbeats 8000000 in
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

set_option maxHeartbeats 8000000 in
theorem G7_mem_Gam_iff {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} :
    γ ∈ Gam P ↔ (∀ j, γ j ∈ WC P) ∧ validLoop P γ := by
  unfold Gam
  rw [Finset.mem_filter, Fintype.mem_piFinset]

set_option maxHeartbeats 8000000 in
theorem G7_mem_WC_iff {u : (ℤ × ℤ) × ℕ} :
    u ∈ WC P ↔ ((-(W_bound P) ≤ u.1.1 ∧ u.1.1 ≤ W_bound P) ∧
      (-(W_bound P) ≤ u.1.2 ∧ u.1.2 ≤ W_bound P) ∧ Int.gcd u.1.1 u.1.2 = 1) ∧
      ((1 ≤ u.2 ∧ u.2 ≤ 8 * P.D * P.Y) ∧ isProdCard P (JJ P + 1) u.2) := by
  unfold WC primW C_set
  simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_Icc]
  tauto

set_option maxHeartbeats 8000000 in
theorem G7_zero_eq : (0 : Fin (2 * RR P + 1)) = ⟨0, Nat.succ_pos _⟩ := Fin.ext (by simp)

set_option maxHeartbeats 8000000 in
theorem G7_RR_pos : 0 < RR P := by
  unfold RR
  exact Nat.two_pow_pos _

set_option maxHeartbeats 8000000 in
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

set_option maxHeartbeats 8000000 in
theorem walkWt_liftWalk (hP : HypW P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P)
    {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P) (hc : condTW P t γ) :
    walkWtW P t (liftWalk P t γ) = ∏ j : Fin (2 * RR P), relEdgeW P (γ j.castSucc) (γ j.succ) := by
  obtain ⟨hpi, hvl⟩ := (G7_mem_Gam_iff P).mp hγ
  obtain ⟨⟨hreg, hcell⟩, hdvd⟩ := hc
  have key : ∀ i, Int.gcd (γ i).1.1 (γ i).1.2 = 1 ∧ 0 < (vtx P t (γ i).1).1 ∧
      0 < (vtx P t (γ i).1).2 ∧ (goodState P (γ i).2 (r_rel (γ i).1 (r_fib P t.1 t.2)) ∧
        P.ext (γ i).2 (rho2 (P.N : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) (γ i).1
          (phi P t))) ∧
      Nat.Coprime (γ i).2 P.N.natAbs ∧ 0 < (γ i).2 := by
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

set_option maxHeartbeats 8000000 in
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

set_option maxHeartbeats 8000000 in
noncomputable def tStep (u u' : (ℤ × ℤ) × ℕ) : ℤ :=
  (u.1.1*u'.1.2-u.1.2*u'.1.1) / (Nat.gcd u.2 u'.2 : ℤ)

set_option maxHeartbeats 8000000 in
theorem relEdge_ne_zero_t (hP : HypW P) {u u' : (ℤ × ℤ) × ℕ} (hst : stepCond P u u')
    (h : relEdge0 P u u' ≠ 0) :
    -(5 * (P.Y : ℤ)) ≤ tStep u u' ∧ tStep u u' ≤ 5 * (P.Y : ℤ) := by
  unfold relEdge0 at h
  have h1 := right_ne_zero_of_mul h
  unfold H_min_rel at h1
  have h2 := left_ne_zero_of_mul h1
  have hψ : P.ψ ((((-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (Nat.gcd u.2 u'.2 : ℤ) : ℤ) : ℝ) /
      (P.Y : ℝ)) ≠ 0 := by
    intro h0
    apply h2
    simp only [h0, Complex.ofReal_zero]
  have hneg : (-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (Nat.gcd u.2 u'.2 : ℤ) = -tStep u u' :=
    Int.neg_ediv_of_dvd hst.2.2.2.2
  rw [hneg] at hψ
  have hY : (0 : ℝ) < (P.Y : ℝ) := by exact_mod_cast hP.hY1
  have hlt : |(((-tStep u u' : ℤ)) : ℝ) / (P.Y : ℝ)| < 5 := by
    by_contra hc
    exact hψ (hP.hψ5 _ (not_lt.mp hc))
  rw [abs_div, abs_of_pos hY, div_lt_iff₀ hY, abs_lt] at hlt
  push_cast at hlt
  obtain ⟨hl1, hl2⟩ := hlt
  constructor
  · have : (-(5 * (P.Y : ℝ))) ≤ (tStep u u' : ℝ) := by linarith
    exact_mod_cast this
  · have : (tStep u u' : ℝ) ≤ 5 * (P.Y : ℝ) := by linarith
    exact_mod_cast this

set_option maxHeartbeats 8000000 in
/-- Lemma 5.1 applied to the two halves of a closed walk of length `2R`. -/
theorem loop_bound (H R : ℕ) (r : ℝ) (hH : 1 ≤ H) (hR : 1 ≤ R) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (w : Fin (2 * R + 1) → ℤ × ℤ) (h0 : w ⟨0, by omega⟩ = (1, 0))
    (hL : w ⟨2 * R, by omega⟩ = (1, 0))
    (hτ : ∀ i, 1 / 16 ≤ ((w i).1 : ℝ) + r * ((w i).2 : ℝ) ∧
      ((w i).1 : ℝ) + r * ((w i).2 : ℝ) ≤ 16)
    (hdet : ∀ j : Fin (2 * R), |(w j.castSucc).1 * (w j.succ).2 -
      (w j.castSucc).2 * (w j.succ).1| < 10 * (H : ℤ)) :
    ∀ i, |(w i).1| ≤ 2 ^ 18 * (R : ℤ) * (H : ℤ) ∧ |(w i).2| ≤ 2 ^ 18 * (R : ℤ) * (H : ℤ) := by
  have L := KcShiftTII.lem51.1 H r hH hr0 hr1
  set f : ℕ → ℤ × ℤ := fun i => if h : i < 2 * R + 1 then w ⟨i, h⟩ else (1, 0) with hf
  have hfi : ∀ i (h : i < 2 * R + 1), f i = w ⟨i, h⟩ := fun i h => by simp only [hf, dif_pos h]
  have hfτ : ∀ i, i ≤ 2 * R → 1 / 16 ≤ ((f i).1 : ℝ) + r * ((f i).2 : ℝ) ∧
      ((f i).1 : ℝ) + r * ((f i).2 : ℝ) ≤ 16 := fun i hi => by
    rw [hfi i (by omega)]; exact hτ _
  have hfdet : ∀ i, i < 2 * R → |(f i).1 * (f (i + 1)).2 - (f i).2 * (f (i + 1)).1| <
      10 * (H : ℤ) := fun i hi => by
    rw [hfi i (by omega), hfi (i + 1) (by omega)]
    exact hdet ⟨i, hi⟩
  have hRH : (1 : ℤ) ≤ (R : ℤ) * (H : ℤ) := by
    have : 1 ≤ R * H := Nat.mul_pos hR hH
    exact_mod_cast this
  have fin : ∀ v : ℤ × ℤ, ∀ m : ℕ, m ≤ R → |v.2| ≤ 2 ^ 16 * (m : ℤ) * (H : ℤ) →
      |v.1| ≤ 16 + |v.2| →
      |v.1| ≤ 2 ^ 18 * (R : ℤ) * (H : ℤ) ∧ |v.2| ≤ 2 ^ 18 * (R : ℤ) * (H : ℤ) := by
    intro v m hm h2 h1
    have hmR : (m : ℤ) * (H : ℤ) ≤ (R : ℤ) * (H : ℤ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
    have : |v.2| ≤ 2 ^ 16 * ((R : ℤ) * (H : ℤ)) := by nlinarith
    constructor <;> nlinarith
  intro ⟨i, hi⟩
  by_cases hiR : i ≤ R
  · have hb := L R f (by rw [hfi 0 (by omega)]; exact h0)
      (fun i' hi' => hfτ i' (by omega)) (fun i' hi' => hfdet i' (by omega)) i hiR
    rw [hfi i hi] at hb
    exact fin _ i hiR hb.1 hb.2
  · set g : ℕ → ℤ × ℤ := fun m => f (2 * R - m) with hg
    have hb := L R g (by simp only [hg, Nat.sub_zero]; rw [hfi _ (by omega)]; exact hL)
      (fun i' hi' => hfτ _ (by omega))
      (fun i' hi' => by
        have h := hfdet (2 * R - i' - 1) (by omega)
        have e1 : 2 * R - i' - 1 + 1 = 2 * R - i' := by omega
        have e2 : 2 * R - (i' + 1) = 2 * R - i' - 1 := by omega
        simp only [hg, e2]
        rw [e1] at h
        rw [show (f (2 * R - i')).1 * (f (2 * R - i' - 1)).2 -
            (f (2 * R - i')).2 * (f (2 * R - i' - 1)).1 =
            -((f (2 * R - i' - 1)).1 * (f (2 * R - i')).2 -
              (f (2 * R - i' - 1)).2 * (f (2 * R - i')).1) by ring, abs_neg]
        exact h)
      (2 * R - i) (by omega)
    have e : 2 * R - (2 * R - i) = i := by omega
    simp only [hg, e] at hb
    rw [hfi i hi] at hb
    exact fin _ (2 * R - i) (by omega) hb.1 hb.2


set_option maxHeartbeats 8000000 in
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
  have hbox : ∀ j, phi P t ∈ boxSet (P.N : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) (w j) :=
    fun j => (vtx_mem_BD_iff P hP ht (w j)).mp
      ⟨(hvtx1 j).le, hvtx2 j, by rw [htoNat j]; exact (hS j).1.1⟩
  have hC : ∀ j, (γ' j).2 ∈ C_set P := fun j => by
    unfold C_set
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, (hS j).2.2.1⟩, (hS j).2.2.2⟩
    exact Nat.pos_of_mem_divisors (hS j).2.1
  have hcop : ∀ j, Nat.Coprime (γ' j).2 P.N.natAbs := fun j => (C_set_props P hP (hC j)).2.2.2
  have hc0 : ∀ j, 0 < (γ' j).2 := fun j => (C_set_props P hP (hC j)).1
  have hdz : ∀ j, (((γ' j).2 : ℕ) : ℤ) ∣ (vtx P t (w j)).1 := fun j => by
    rw [hv1 j]; exact Int.natCast_dvd_natCast.mpr (hcdvd j)
  have hγ'eq : ∀ j, γ' j = (toNat2 (vtx P t (w j)), (γ' j).2) := fun j => by
    rw [htoNat j]
  have hedge : ∀ j : Fin (2 * RR P),
      (goodState P (γ' j.castSucc).2 (r_rel (w j.castSucc) (r_fib P t.1 t.2)) ∧
        P.ext (γ' j.castSucc).2 (rho2 (P.N : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ))
          (w j.castSucc) (phi P t))) ∧
      (goodState P (γ' j.succ).2 (r_rel (w j.succ) (r_fib P t.1 t.2)) ∧
        P.ext (γ' j.succ).2 (rho2 (P.N : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ))
          (w j.succ) (phi P t))) ∧
      stepCond P (w j.castSucc, (γ' j.castSucc).2) (w j.succ, (γ' j.succ).2) ∧
      edgeCellOK P (phi P t) (w j.castSucc, (γ' j.castSucc).2) (w j.succ, (γ' j.succ).2) ∧
      relEdge0 P (w j.castSucc, (γ' j.castSucc).2) (w j.succ, (γ' j.succ).2) ≠ 0 := by
    intro j
    have h : K_Aw P t.1 (γ' j.castSucc) (γ' j.succ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hne j (Finset.mem_univ _)
    rw [hγ'eq j.castSucc, hγ'eq j.succ,
      K_Aw_vtx P hP ht _ _ _ _ (hw _).1 (hw _).1 (hvtx1 _) (hvtx2 _) (hvtx1 _) (hvtx2 _)] at h
    by_cases hg : (goodState P (γ' j.castSucc).2 (r_rel (w j.castSucc) (r_fib P t.1 t.2)) ∧
        P.ext (γ' j.castSucc).2 (rho2 (P.N : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ))
          (w j.castSucc) (phi P t))) ∧
      (goodState P (γ' j.succ).2 (r_rel (w j.succ) (r_fib P t.1 t.2)) ∧
        P.ext (γ' j.succ).2 (rho2 (P.N : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ))
          (w j.succ) (phi P t)))
    · rw [if_pos hg, K_Tw_vtx P hP ht _ _ _ _ (hvtx1 _).le (hvtx2 _) (hvtx1 _).le (hvtx2 _)
        (hcop _) (hc0 _) (hc0 _) (hdz _) (hdz _)] at h
      by_cases hs : stepCond P (w j.castSucc, (γ' j.castSucc).2) (w j.succ, (γ' j.succ).2)
      · rw [if_pos hs] at h
        by_cases hce : edgeCellOK P (phi P t) (w j.castSucc, (γ' j.castSucc).2)
            (w j.succ, (γ' j.succ).2)
        · rw [if_pos hce, one_mul] at h
          rw [relEdgeW_eq] at h
          exact ⟨hg.1, hg.2, hs, hce, right_ne_zero_of_mul h⟩
        · rw [if_neg hce, zero_mul] at h
          exact absurd rfl h
      · rw [if_neg hs] at h
        exact absurd rfl h
    · rw [if_neg hg] at h
      exact absurd rfl h
  have hgood : ∀ i, goodState P (γ' i).2 (r_rel (w i) (r_fib P t.1 t.2)) ∧
      P.ext (γ' i).2 (rho2 (P.N : ℝ) (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) (w i)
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
  have hwb : ∀ j, |(w j).1| ≤ W_bound P ∧ |(w j).2| ≤ W_bound P := by
    have hx := G4_x_pos P hP ht
    have hxR : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast hx
    obtain ⟨-, ⟨hx1, hx2⟩, -⟩ := G3_base_mem P ht
    have hr0 : 0 ≤ (x0Of P t : ℝ) / (t.2.1 : ℝ) := by positivity
    have hr1 : (x0Of P t : ℝ) / (t.2.1 : ℝ) < 1 := by
      rw [div_lt_one hxR]; exact_mod_cast (x0Of_spec P hP ht).1
    have hτ : ∀ i, 1 / 16 ≤ ((w i).1 : ℝ) + (x0Of P t : ℝ) / (t.2.1 : ℝ) * ((w i).2 : ℝ) ∧
        ((w i).1 : ℝ) + (x0Of P t : ℝ) / (t.2.1 : ℝ) * ((w i).2 : ℝ) ≤ 16 := by
      intro i
      have hX := (hS i).1.1
      simp only [B_D, Finset.mem_product, Finset.mem_Icc] at hX
      obtain ⟨⟨hX1, hX2⟩, -⟩ := hX
      have hXR : ((w i).1 : ℝ) * (t.2.1 : ℝ) + ((w i).2 : ℝ) * (x0Of P t : ℝ) =
          ((γ' i).1.1 : ℝ) := by
        have := hv1 i
        simp only [vtx] at this
        exact_mod_cast this
      have e : ((w i).1 : ℝ) + (x0Of P t : ℝ) / (t.2.1 : ℝ) * ((w i).2 : ℝ) =
          ((γ' i).1.1 : ℝ) / (t.2.1 : ℝ) := by
        rw [← hXR]; field_simp
      have a1 : ((P.D * P.Y * P.M : ℕ) : ℝ) ≤ ((γ' i).1.1 : ℝ) := by exact_mod_cast hX1
      have a2 : ((γ' i).1.1 : ℝ) ≤ ((16 * P.D * P.Y * P.M : ℕ) : ℝ) := by exact_mod_cast hX2
      have b1 : ((P.D * P.Y * P.M : ℕ) : ℝ) ≤ (t.2.1 : ℝ) := by exact_mod_cast hx1
      have b2 : (t.2.1 : ℝ) ≤ ((16 * P.D * P.Y * P.M : ℕ) : ℝ) := by exact_mod_cast hx2
      have e16 : ((16 * P.D * P.Y * P.M : ℕ) : ℝ) = 16 * ((P.D * P.Y * P.M : ℕ) : ℝ) := by
        push_cast; ring
      rw [e16] at a2 b2
      rw [e]
      constructor
      · rw [le_div_iff₀ hxR]; linarith
      · rw [div_le_iff₀ hxR]; linarith
    have hdet : ∀ j : Fin (2 * RR P), |(w j.castSucc).1 * (w j.succ).2 -
        (w j.castSucc).2 * (w j.succ).1| < 10 * ((P.D * P.Y : ℕ) : ℤ) := by
      intro j
      obtain ⟨-, -, hs, -, hre⟩ := hedge j
      obtain ⟨ht1, ht2⟩ := relEdge_ne_zero_t P hP hs hre
      have hd2 := hs.2.2.2.1
      have hdet' := Int.mul_ediv_cancel' hs.2.2.2.2
      set d := Nat.gcd (γ' j.castSucc).2 (γ' j.succ).2
      set tt := tStep (w j.castSucc, (γ' j.castSucc).2) (w j.succ, (γ' j.succ).2)
      have htt : |tt| ≤ 5 * (P.Y : ℤ) := abs_le.mpr ⟨ht1, ht2⟩
      have hdl : (d : ℤ) + 1 ≤ 2 * (P.D : ℤ) := by exact_mod_cast hd2
      have hY1 : (1 : ℤ) ≤ (P.Y : ℤ) := by exact_mod_cast hP.hY1
      have e : (w j.castSucc).1 * (w j.succ).2 - (w j.castSucc).2 * (w j.succ).1 = (d : ℤ) * tt :=
        hdet'.symm
      rw [e, abs_mul, Nat.abs_cast]
      push_cast
      have hd0 : (0 : ℤ) ≤ (d : ℤ) := Nat.cast_nonneg _
      nlinarith [abs_nonneg tt]
    have hDY : 1 ≤ P.D * P.Y := Nat.mul_pos hP.hD1 hP.hY1
    have h0' : w ⟨0, by omega⟩ = (1, 0) := hw0 _ (by rw [← G7_zero_eq P]; exact h0)
    have hL' : w ⟨2 * RR P, by omega⟩ = (1, 0) := hw0 _ hlast
    intro j
    have hb := loop_bound (P.D * P.Y) (RR P) _ hDY (G7_RR_pos P) hr0 hr1 w h0' hL' hτ hdet j
    have eW : W_bound P = 2 ^ 18 * (RR P : ℤ) * ((P.D * P.Y : ℕ) : ℤ) := by
      unfold W_bound; push_cast; ring
    rw [eW]
    exact hb
  refine ⟨fun j => (w j, (γ' j).2), ?_,
    ⟨⟨fun j => ⟨hbox j, (hgood j).1, (hgood j).2⟩, fun j => (hedge j).2.2.2.1⟩, fun j => ?_⟩, ?_⟩
  · refine (G7_mem_Gam_iff P).mpr ⟨fun j => ?_, ?_, ?_, fun j => (hedge j).2.2.1, ?_⟩
    · obtain ⟨hb1, hb2⟩ := hwb j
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
      have hmul : (p : ℤ) ∣ -P.N * ((w j₁).1 * (w j₂).2 - (w j₁).2 * (w j₂).1) := by
        rw [← hdet]
        exact dvd_sub (dvd_mul_of_dvd_left hx1 _) (dvd_mul_of_dvd_right hx2 _)
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
      rcases hpZ.dvd_or_dvd hmul with h | h
      · exfalso
        rw [dvd_neg] at h
        have hpH : p ∣ P.N.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr h
        have hcp : Nat.Coprime p P.N.natAbs := Nat.Coprime.coprime_dvd_left hd1 (hcop j₁)
        exact hpp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcp hpH)
      · exact h
  · show ((γ' j).2 : ℤ) ∣ (vtx P t (w j)).1
    exact hdz j
  · funext j
    show (toNat2 (vtx P t (w j)), (γ' j).2) = γ' j
    rw [htoNat j]

/-! ## G8. T_RW as a sum over relative loops -/


end KcShift95.Transfer
