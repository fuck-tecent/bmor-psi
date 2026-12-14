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

open ChowlaFiber
open KcShiftTII (fiberRegion)
open KcShiftTII.C1 (mem_fiber)
variable (P : PrmW)

theorem G11_pos (hP : HypW P) :
    0 < Areal P ∧ 0 < (P.N₀ : ℝ) ∧ (P.H : ℝ) ^ P.δ ≤ Areal P ∧
      (P.N.natAbs : ℝ) ≤ Areal P * (P.N₀ : ℝ) ∧ 1 < Areal P := by
  have hx : (3 : ℝ) ≤ (P.H : ℝ) := (show (3:ℝ) ≤ (P.H:ℝ) by exact_mod_cast (by have := hP.hH; omega : 3 ≤ P.H))
  have h1 : (1 : ℝ) < (P.H : ℝ) ^ P.δ := Real.one_lt_rpow (by linarith) hP.hδ0
  have hM : (1 : ℝ) < (P.M : ℝ) := h1.trans_le hP.hM
  have hN : (0 : ℝ) < (P.N₀ : ℝ) := by linarith [h1.trans_le hP.hN]
  have hD : (1 : ℝ) ≤ (P.D : ℝ) := by exact_mod_cast hP.hD1
  have hY : (1 : ℝ) ≤ (P.Y : ℝ) := by exact_mod_cast hP.hY1
  have hDY : 1 ≤ (P.D : ℝ) * (P.Y : ℝ) := by nlinarith
  have hMA : (P.M : ℝ) ≤ Areal P := by
    unfold Areal
    calc (P.M : ℝ) = 1 * P.M := by ring
      _ ≤ (P.D : ℝ) * P.Y * P.M := mul_le_mul_of_nonneg_right hDY (by linarith)
  refine ⟨by linarith, hN, hP.hM.trans hMA, ?_, by linarith⟩
  have hn : (P.N.natAbs : ℝ) = |(P.N:ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hn]
  calc |(P.N:ℝ)| ≤ (P.Y:ℝ)*P.M*P.N₀ := hP.hHYMN
    _ ≤ Areal P * P.N₀ := by
      have hh := mul_le_mul_of_nonneg_right hD (show (0:ℝ) ≤ (P.Y:ℝ)*P.M*P.N₀ by positivity)
      unfold Areal
      nlinarith only [hh]


theorem G11_mem {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P) (j : Fin (2 * RR P + 1)) :
    γ j ∈ WC P :=
  (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hγ).1) j

theorem G11_cop (hP : HypW P) {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P) :
    ∀ j, Nat.Coprime (γ j).2 P.N.natAbs := fun j =>
  (C_set_props P hP (Finset.mem_product.mp (G11_mem P hγ j)).2).2.2.2

theorem G11_prim {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P) :
    ∀ j, Int.gcd (γ j).1.1 (γ j).1.2 = 1 := fun j =>
  (Finset.mem_filter.mp (Finset.mem_product.mp (G11_mem P hγ j)).1).2

/-- the matrix of a base triple: first row `(x, x₀)`, second row `(y, α x₀ + N k)` -/
noncomputable def mat (t : ℕ × ℕ × ℕ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  (((t.2.1 : ℤ), (x0Of P t : ℤ)), ((t.2.2 : ℤ), (t.1 : ℤ) * (x0Of P t : ℤ) + P.N * kOf P t))

theorem mat_det (hP : HypW P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) :
    (t.2.1 : ℤ) * ((t.1 : ℤ) * (x0Of P t : ℤ) + P.N * kOf P t) - (x0Of P t : ℤ) * (t.2.2 : ℤ) =
      -P.N := by
  obtain ⟨hy, -⟩ := zOf_spec P hP ht
  have hk := kOf_spec P hP ht
  rw [hy]
  linear_combination (-P.N) * hk

set_option maxHeartbeats 1000000 in
theorem Xg_cell_eq (hP : HypW P) {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P)
    (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) (ha₁ : 1 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂ : a₂ ≤ 16)
    (hb₁ : 1 ≤ b₁) (hb₁₂ : b₁ ≤ b₂) (hb₂ : b₂ ≤ 2) (hc₁ : 0 ≤ c₁) (hc₁₂ : c₁ ≤ c₂) (hc₂ : c₂ ≤ 1)
    (Wd : ℤ) (hWd : 16 * Areal P + 2 * (P.N₀ : ℝ) + (P.N.natAbs : ℝ) ≤ (Wd : ℝ)) :
    ((Xg P γ).filter (fun t => phi P t ∈ Set.Icc a₁ a₂ ×ˢ (Set.Icc b₁ b₂ ×ˢ Set.Icc c₁ c₂))).card =
      (fiberRegion (-P.N) (Areal P) (P.N₀ : ℝ) a₁ a₂ b₁ b₂ c₁ c₂ (Sg γ) (apOf γ) (bpOf γ)
        Wd).card := by
  obtain ⟨hA, hN, -, -, hA1⟩ := G11_pos P hP
  have hH0 : P.N ≠ 0 := hP.hNne
  have hAeq : ((P.D * P.Y * P.M : ℕ) : ℝ) = Areal P := by unfold Areal; push_cast; ring
  have hNabs : ((P.N.natAbs : ℕ) : ℝ) = |(P.N : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  refine Finset.card_bij (fun t _ => mat P t) ?_ ?_ ?_
  · -- the image lies in the region
    intro t ht
    obtain ⟨htX, hphi⟩ := Finset.mem_filter.mp ht
    obtain ⟨htB, hline⟩ := Finset.mem_filter.mp htX
    simp only [phi, r_fib_eq, Set.mem_prod, Set.mem_Icc] at hphi
    obtain ⟨⟨hxa1, hxa2⟩, ⟨hyb1, hyb2⟩, ⟨hc1, hc2⟩⟩ := hphi
    have hx0lt := (x0Of_spec P hP htB).1
    have hxpos : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast G4_x_pos P hP htB
    have hdet := mat_det P hP htB
    have hk := kOf_spec P hP htB
    rw [mem_fiber]
    simp only [mat]
    have hxa1' : Areal P * a₁ ≤ (t.2.1 : ℝ) := by rwa [le_div_iff₀ hA, mul_comm] at hxa1
    have hxa2' : (t.2.1 : ℝ) ≤ Areal P * a₂ := by rwa [div_le_iff₀ hA, mul_comm] at hxa2
    have hyb1' : (P.N₀ : ℝ) * b₁ ≤ (t.2.2 : ℝ) := by rwa [le_div_iff₀ hN, mul_comm] at hyb1
    have hyb2' : (t.2.2 : ℝ) ≤ (P.N₀ : ℝ) * b₂ := by rwa [div_le_iff₀ hN, mul_comm] at hyb2
    have hc1' : c₁ * (t.2.1 : ℝ) ≤ (x0Of P t : ℝ) := by rwa [le_div_iff₀ hxpos] at hc1
    have hc2' : (x0Of P t : ℝ) ≤ c₂ * (t.2.1 : ℝ) := by rwa [div_le_iff₀ hxpos] at hc2
    have hx16 : (t.2.1 : ℝ) ≤ 16 * Areal P := by
      have := mul_le_mul_of_nonneg_left ha₂ hA.le
      linarith
    have hy2 : (t.2.2 : ℝ) ≤ 2 * (P.N₀ : ℝ) := by
      have := mul_le_mul_of_nonneg_left hb₂ hN.le
      linarith
    have hx0R : (x0Of P t : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast hx0lt
    -- the bound for the last entry
    set d : ℤ := (t.1 : ℤ) * (x0Of P t : ℤ) + P.N * kOf P t with hd
    have hdetR : (t.2.1 : ℝ) * (d : ℝ) = (x0Of P t : ℝ) * (t.2.2 : ℝ) - (P.N : ℝ) := by
      have : (t.2.1 : ℤ) * d = (x0Of P t : ℤ) * (t.2.2 : ℤ) - P.N := by linarith
      exact_mod_cast this
    have hNle : |(P.N : ℝ)| ≤ (t.2.1 : ℝ) * |(P.N : ℝ)| := by
      have h1 : (1 : ℝ) ≤ (t.2.1 : ℝ) := by exact_mod_cast G4_x_pos P hP htB
      exact le_mul_of_one_le_left (abs_nonneg _) h1
    have hy0 : (0 : ℝ) ≤ (t.2.2 : ℝ) := Nat.cast_nonneg _
    have hx00 : (0 : ℝ) ≤ (x0Of P t : ℝ) := Nat.cast_nonneg _
    have hdabs : |(d : ℝ)| ≤ (t.2.2 : ℝ) + |(P.N : ℝ)| := by
      have h1 : (t.2.1 : ℝ) * |(d : ℝ)| ≤ (t.2.1 : ℝ) * ((t.2.2 : ℝ) + |(P.N : ℝ)|) := by
        rw [← abs_of_pos hxpos, ← abs_mul, hdetR, abs_of_pos hxpos]
        calc |(x0Of P t : ℝ) * (t.2.2 : ℝ) - (P.N : ℝ)| ≤
            |(x0Of P t : ℝ) * (t.2.2 : ℝ)| + |(P.N : ℝ)| := abs_sub _ _
          _ ≤ (t.2.1 : ℝ) * (t.2.2 : ℝ) + (t.2.1 : ℝ) * |(P.N : ℝ)| := by
            rw [abs_of_nonneg (mul_nonneg hx00 hy0)]
            have := mul_le_mul_of_nonneg_right hx0R.le hy0
            linarith
          _ = _ := by ring
      exact le_of_mul_le_mul_left h1 hxpos
    rw [← hNabs] at hdabs
    have hdl := (abs_le.mp hdabs)
    refine ⟨⟨by push_cast; linarith, by push_cast; linarith, ?_, ?_, by push_cast; linarith,
      by push_cast; linarith, ?_, ?_⟩, ?_, by push_cast; linarith, by push_cast; linarith,
      by linarith [hdet], ?_, ?_⟩
    · have : (-(Wd : ℝ)) ≤ ((x0Of P t : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have : ((x0Of P t : ℤ) : ℝ) ≤ (Wd : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have : (-(Wd : ℝ)) ≤ (d : ℝ) := by linarith
      exact_mod_cast this
    · have : (d : ℝ) ≤ (Wd : ℝ) := by linarith
      exact_mod_cast this
    · have := G4_x_pos P hP htB
      omega
    · exact ⟨-kOf P t, zOf P t, by linear_combination hk⟩
    · intro p hp
      rw [(Sg_props γ P.N.natAbs (G11_cop P hP hγ)).2.2.1] at hp
      exact hline p hp
  · -- injectivity
    intro t ht t' ht' heq
    have htB := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
    have htB' := (Finset.mem_filter.mp (Finset.mem_filter.mp ht').1).1
    simp only [mat, Prod.mk.injEq] at heq
    obtain ⟨⟨hx, hx0⟩, hy, hdd⟩ := heq
    have hx' : t.2.1 = t'.2.1 := by exact_mod_cast hx
    have hy' : t.2.2 = t'.2.2 := by exact_mod_cast hy
    obtain ⟨hz, -⟩ := zOf_spec P hP htB
    obtain ⟨hz', -⟩ := zOf_spec P hP htB'
    have hk := kOf_spec P hP htB
    have hα1 : P.N ∣ ((t'.1 : ℤ) - (t.1 : ℤ)) * (t.2.1 : ℤ) :=
      ⟨zOf P t - zOf P t', by rw [hx] at hz ⊢; rw [hy] at hz; linear_combination hz - hz'⟩
    have hα2 : P.N ∣ ((t'.1 : ℤ) - (t.1 : ℤ)) * (x0Of P t : ℤ) :=
      ⟨kOf P t - kOf P t', by rw [hx0] at hdd ⊢; linear_combination -hdd⟩
    have hα : P.N ∣ (t'.1 : ℤ) - (t.1 : ℤ) := by
      have e : (t'.1 : ℤ) - (t.1 : ℤ) = zOf P t * (((t'.1 : ℤ) - (t.1 : ℤ)) * (x0Of P t : ℤ)) -
          kOf P t * (((t'.1 : ℤ) - (t.1 : ℤ)) * (t.2.1 : ℤ)) := by
        linear_combination (-((t'.1 : ℤ) - (t.1 : ℤ))) * hk
      rw [e]
      exact dvd_sub (dvd_mul_of_dvd_right hα2 _) (dvd_mul_of_dvd_right hα1 _)
    have hlt1 : t.1 < P.N.natAbs := (G3_base_mem P htB).1
    have hlt2 : t'.1 < P.N.natAbs := (G3_base_mem P htB').1
    have habs : |(t'.1 : ℤ) - (t.1 : ℤ)| < (P.N.natAbs : ℤ) := by
      rw [abs_lt]
      constructor <;> omega
    have h0 := Int.eq_zero_of_abs_lt_dvd (Int.natAbs_dvd.mpr hα) habs
    have hα' : t.1 = t'.1 := by omega
    exact Prod.ext hα' (Prod.ext hx' hy')
  · -- surjectivity
    intro M hM
    obtain ⟨⟨x, c⟩, ⟨y, d⟩⟩ := M
    rw [mem_fiber] at hM
    obtain ⟨⟨hx1, hx2, -, -, hy1, hy2, -, -⟩, hx0, hc1, hc2, hdet, hcop, hline⟩ := hM
    have hAa1 : Areal P ≤ Areal P * a₁ := le_mul_of_one_le_right hA.le ha₁
    have hAa2 : Areal P * a₂ ≤ Areal P * 16 := mul_le_mul_of_nonneg_left ha₂ hA.le
    have hBb1 : (P.N₀ : ℝ) ≤ (P.N₀ : ℝ) * b₁ := le_mul_of_one_le_right hN.le hb₁
    have hBb2 : (P.N₀ : ℝ) * b₂ ≤ (P.N₀ : ℝ) * 2 := mul_le_mul_of_nonneg_left hb₂ hN.le
    have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
    have hxZ : 0 < x := by exact_mod_cast hxpos
    have hyZ : 0 ≤ y := by
      have : (0 : ℝ) ≤ (y : ℝ) := by linarith
      exact_mod_cast this
    have hcZ : 0 ≤ c := by
      have : (0 : ℝ) ≤ (c : ℝ) := by
        have := mul_nonneg hc₁ hxpos.le
        linarith
      exact_mod_cast this
    have hx2' : (2 : ℝ) ≤ (x : ℝ) := by
      have h1 : (1 : ℝ) < (x : ℝ) := by linarith
      have h2 : (1 : ℤ) < x := by exact_mod_cast h1
      have h3 : (2 : ℤ) ≤ x := h2
      exact_mod_cast h3
    have hcx : c < x := by
      have hle : c ≤ x := by
        have : (c : ℝ) ≤ (x : ℝ) := by
          have := mul_le_of_le_one_left hxpos.le hc₂
          linarith
        exact_mod_cast this
      rcases lt_or_eq_of_le hle with h | h
      · exact h
      · exfalso
        rw [h] at hcop
        have hu := Int.isCoprime_iff_gcd_eq_one.mp hcop
        rw [Int.gcd_self] at hu
        have : x.natAbs = 1 := hu
        have : x = 1 := by omega
        rw [this] at hx2'
        norm_num at hx2'
    obtain ⟨u, v, huv⟩ := hcop
    set g : ℤ := (u * y + v * d) % P.N with hg
    have hg0 : 0 ≤ g := Int.emod_nonneg _ hH0
    have hglt : g < (P.N.natAbs : ℤ) := Int.emod_lt _ hH0
    set m : ℤ := -((u * y + v * d) / P.N) with hmdef
    have hg' : g = u * y + v * d + P.N * m := by
      have := Int.emod_add_ediv_mul (u * y + v * d) P.N
      rw [hmdef]; linarith
    set z : ℤ := v - m * x with hzdef
    set kk : ℤ := -u - m * c with hkkdef
    have hz : y - g * x = P.N * z := by
      rw [hg', hzdef]
      linear_combination (-y) * huv - v * hdet
    have hk : d - g * c = P.N * kk := by
      rw [hg', hkkdef]
      linear_combination (-d) * huv + u * hdet
    have hzc : z * c - kk * x = 1 := by
      have h1 : x * (g * c + P.N * kk) - c * (g * x + P.N * z) = -P.N := by
        have e1 : d = g * c + P.N * kk := by linarith
        have e2 : y = g * x + P.N * z := by linarith
        rw [← e1, ← e2]; exact hdet
      have h2 : P.N * (x * kk - c * z) = P.N * (-1) := by linear_combination h1
      have h3 := mul_left_cancel₀ hH0 h2
      linarith
    have egN : ((g.toNat : ℕ) : ℤ) = g := Int.toNat_of_nonneg hg0
    have exN : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg hxZ.le
    have eyN : ((y.toNat : ℕ) : ℤ) = y := Int.toNat_of_nonneg hyZ
    have hxR : ((x.toNat : ℕ) : ℝ) = (x : ℝ) := by exact_mod_cast exN
    have hyR : ((y.toNat : ℕ) : ℝ) = (y : ℝ) := by exact_mod_cast eyN
    have hfib : inFiber P g.toNat (x.toNat, y.toNat) := by
      refine ⟨⟨z, ?_⟩, ?_⟩
      · show ((y.toNat : ℕ) : ℤ) - ((g.toNat : ℕ) : ℤ) * ((x.toNat : ℕ) : ℤ) = P.N * z
        rw [egN, exN, eyN]; linarith
      · show Int.gcd ((x.toNat : ℕ) : ℤ) ((((y.toNat : ℕ) : ℤ) - ((g.toNat : ℕ) : ℤ) *
          ((x.toNat : ℕ) : ℤ)) / P.N) = 1
        rw [egN, exN, eyN, hz, Int.mul_ediv_cancel_left _ hH0]
        exact Int.isCoprime_iff_gcd_eq_one.mp ⟨-kk, c, by linear_combination hzc⟩
    have hxB : P.D * P.Y * P.M ≤ x.toNat ∧ x.toNat ≤ 16 * P.D * P.Y * P.M := by
      have h1 : ((P.D * P.Y * P.M : ℕ) : ℝ) ≤ ((x.toNat : ℕ) : ℝ) := by
        rw [hAeq, hxR]; linarith
      have h2 : ((x.toNat : ℕ) : ℝ) ≤ ((16 * P.D * P.Y * P.M : ℕ) : ℝ) := by
        have e : ((16 * P.D * P.Y * P.M : ℕ) : ℝ) = 16 * Areal P := by
          unfold Areal; push_cast; ring
        rw [hxR, e]; linarith
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    have hyB : P.N₀ ≤ y.toNat ∧ y.toNat ≤ 2 * P.N₀ := by
      have h1 : ((P.N₀ : ℕ) : ℝ) ≤ ((y.toNat : ℕ) : ℝ) := by rw [hyR]; linarith
      have h2 : ((y.toNat : ℕ) : ℝ) ≤ ((2 * P.N₀ : ℕ) : ℝ) := by
        rw [hyR]; push_cast; linarith
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    have htB : (g.toNat, x.toNat, y.toNat) ∈ Base P := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hxB, Finset.mem_Icc.mpr hyB⟩⟩, hfib⟩
      have : g < (P.N.natAbs : ℤ) := hglt
      omega
    have hzOf : zOf P (g.toNat, x.toNat, y.toNat) = z := by
      show (((y.toNat : ℕ) : ℤ) - ((g.toNat : ℕ) : ℤ) * ((x.toNat : ℕ) : ℤ)) / P.N = z
      rw [egN, exN, eyN, hz, Int.mul_ediv_cancel_left _ hH0]
    obtain ⟨hlt, hdvd'⟩ := x0Of_spec P hP htB
    have hx0eq : (x0Of P (g.toNat, x.toNat, y.toNat) : ℤ) = c := by
      rw [hzOf] at hdvd'
      simp only at hlt hdvd'
      rw [exN] at hdvd'
      have hgz : IsCoprime x z := ⟨-kk, c, by linear_combination hzc⟩
      have h1 : x ∣ z * ((x0Of P (g.toNat, x.toNat, y.toNat) : ℤ) - c) := by
        have h2 : z * ((x0Of P (g.toNat, x.toNat, y.toNat) : ℤ) - c) =
            (z * (x0Of P (g.toNat, x.toNat, y.toNat) : ℤ) - 1) - (z * c - 1) := by ring
        rw [h2]
        exact dvd_sub hdvd' ⟨kk, by linarith⟩
      have h2 : x ∣ (x0Of P (g.toNat, x.toNat, y.toNat) : ℤ) - c :=
        hgz.dvd_of_dvd_mul_left h1
      have hlt' : (x0Of P (g.toNat, x.toNat, y.toNat) : ℤ) < x := by
        rw [← exN]; exact_mod_cast hlt
      have h3 : |(x0Of P (g.toNat, x.toNat, y.toNat) : ℤ) - c| < x := by
        rw [abs_lt]
        constructor <;> omega
      have h4 := Int.eq_zero_of_abs_lt_dvd h2 h3
      omega
    have hkOf : kOf P (g.toNat, x.toNat, y.toNat) = kk := by
      show (zOf P (g.toNat, x.toNat, y.toNat) * (x0Of P (g.toNat, x.toNat, y.toNat) : ℤ) - 1) /
        ((x.toNat : ℕ) : ℤ) = kk
      rw [hzOf, hx0eq, exN, show z * c - 1 = kk * x by linarith,
        Int.mul_ediv_cancel _ hxZ.ne']
    refine ⟨(g.toNat, x.toNat, y.toNat), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨htB, ?_⟩, ?_⟩
      · intro p hp
        have hp' : p ∈ (Sg γ).primeFactors := by
          rw [(Sg_props γ P.N.natAbs (G11_cop P hP hγ)).2.2.1]; exact hp
        have := hline p hp'
        simp only
        rw [exN, hx0eq]
        exact this
      · simp only [phi, Set.mem_prod, Set.mem_Icc]
        have hx0R : ((x0Of P (g.toNat, x.toNat, y.toNat) : ℕ) : ℝ) = (c : ℝ) := by
          exact_mod_cast hx0eq
        rw [show r_fib P g.toNat (x.toNat, y.toNat) = (x0Of P (g.toNat, x.toNat, y.toNat) : ℝ) /
          ((x.toNat : ℕ) : ℝ) from rfl]
        rw [hxR, hyR, hx0R]
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · rw [le_div_iff₀ hA]; linarith
        · rw [div_le_iff₀ hA]; linarith
        · rw [le_div_iff₀ hN]; linarith
        · rw [div_le_iff₀ hN]; linarith
        · rw [le_div_iff₀ hxpos]; linarith
        · rw [div_le_iff₀ hxpos]; linarith
    · simp only [mat]
      rw [hx0eq, hkOf, egN, exN, eyN]
      have e1 : d = g * c + P.N * kk := by linarith
      rw [e1]

theorem cell_count_bound :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ P : PrmW, HypW P → ∀ γ ∈ Gam P,
      (Sg γ : ℝ) ≤ min (Areal P) (P.N₀ : ℝ) ^ (1 / 64 : ℝ) →
      ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ, 1 ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ 16 → 1 ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ 2 →
        0 ≤ c₁ → c₁ ≤ c₂ → c₂ ≤ 1 →
        |(((Xg P γ).filter
            (fun t => phi P t ∈ Set.Icc a₁ a₂ ×ˢ (Set.Icc b₁ b₂ ×ˢ Set.Icc c₁ c₂))).card : ℝ) /
            (Areal P * (P.N₀ : ℝ)) -
          (6 / Real.pi ^ 2 * ChowlaMT.rho γ) * ((a₂ - a₁) * (b₂ - b₁) * (c₂ - c₁))| ≤
          C₀ * (Sg γ : ℝ) ^ 4 * (P.N.natAbs.divisors.card : ℝ) ^ 3 *
            min (Areal P) (P.N₀ : ℝ) ^ (-1 / 8 : ℝ) := by
  obtain ⟨C, hC, h⟩ := KcShiftTII.C1.fiberEquiShift
  refine ⟨C, hC, ?_⟩
  intro P hP γ hγ hS a₁ a₂ b₁ b₂ c₁ c₂ ha₁ ha₁₂ ha₂ hb₁ hb₁₂ hb₂ hc₁ hc₁₂ hc₂
  obtain ⟨hA, hN, -, hNAB, -⟩ := G11_pos P hP
  obtain ⟨hS1, hSsq, hpf, hScop⟩ := Sg_props γ P.N.natAbs (G11_cop P hP hγ)
  have hnb : ∀ p ∈ (Sg γ).primeFactors, ¬ ((p : ℤ) ∣ apOf γ p ∧ (p : ℤ) ∣ bpOf γ p) := by
    rw [hpf]; exact ap_bp_not_both γ (G11_prim P hγ)
  set Wd : ℤ := ⌈32 * (Areal P + 1) * ((P.N₀ : ℝ) + 1)⌉ with hWd
  have hWd1 : 32 * (Areal P + 1) * ((P.N₀ : ℝ) + 1) ≤ (Wd : ℝ) := Int.le_ceil _
  have hWd2 : 16 * Areal P + 2 * (P.N₀ : ℝ) + (P.N.natAbs : ℝ) ≤ (Wd : ℝ) := by nlinarith
  have hna : (-P.N).natAbs = P.N.natAbs := Int.natAbs_neg _
  have key := h (-P.N) (Sg γ) (Areal P) (P.N₀ : ℝ) a₁ a₂ b₁ b₂ c₁ c₂ (apOf γ) (bpOf γ) Wd
    (neg_ne_zero.mpr hP.hNne) hS1 hA hN (by rw [hna]; exact hNAB) hSsq (by rw [hna]; exact hScop)
    hS hnb ha₁ ha₁₂ ha₂ hb₁ hb₁₂ (by linarith) hc₁ hc₁₂ hc₂ hWd1
  rw [hna, hpf] at key
  rw [Xg_cell_eq P hP hγ a₁ a₂ b₁ b₂ c₁ c₂ ha₁ ha₁₂ ha₂ hb₁ hb₁₂ hb₂ hc₁ hc₁₂ hc₂ Wd hWd2]
  have hAB : 0 < Areal P * (P.N₀ : ℝ) := mul_pos hA hN
  set X := ((fiberRegion (-P.N) (Areal P) (P.N₀ : ℝ) a₁ a₂ b₁ b₂ c₁ c₂ (Sg γ) (apOf γ) (bpOf γ)
    Wd).card : ℝ)
  have e : X / (Areal P * (P.N₀ : ℝ)) - 6 / Real.pi ^ 2 * ChowlaMT.rho γ *
      ((a₂ - a₁) * (b₂ - b₁) * (c₂ - c₁)) =
      (X - Areal P * (P.N₀ : ℝ) * ((6 / Real.pi ^ 2) * (a₂ - a₁) * (b₂ - b₁) * (c₂ - c₁) *
        (∏ p ∈ Pset γ, (1 : ℝ) / ((p : ℝ) + 1)))) / (Areal P * (P.N₀ : ℝ)) := by
    unfold ChowlaMT.rho
    field_simp
  rw [e, abs_div, abs_of_pos hAB, div_le_iff₀ hAB]
  calc _ ≤ _ := key
    _ = _ := by ring


end KcShift95.Transfer
