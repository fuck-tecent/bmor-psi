import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C1.FiberEquiShift
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.A.Basic
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.Transfer.CellsS
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.Transfer.MainS
import Conjectures.Goldbach.KcShiftCor132SumOverMultipliersRegular.TransferAuxR

/-!
# Regular-shift base-point transfer (`KcShiftReg.minTransferR`)

Second half of the regular-shift (`0 < |N| ≤ x^θ`, `θ < 1/2`, exclusion-modulus mark sets
`markSetR`) base-point transfer engine, proving `KcShiftReg.minTransferR : KcShiftReg.MinTransferRStmt`:
- cell counts from `FiberEquiShiftStmt`, finite `distInt` tests for `goodStateR`, and mixed-cell
  bounds (`G11`, `G15`, `G12`);
- size bounds (`S1` to `S3`) using `KcShiftReg.VmassR_lower` (`VmassR ≥ 30^(-k)`) and
  `KcShiftTII.HA.AY_le_exp`;
- main assembly `main_defR` absorbing `τ(|N|)^3` uniformly via `KcShiftReg.divisor_bound_rpow`
  with `ε = c₀ / 3` (`c₀ = deltaR θ / 64`) into `min(Areal, M₂)^(-1/8) ≤ x^(-2 c₀)`, followed by
  `norm_avgM_le` and `KcShiftReg.minTransferR`.
-/

namespace KcShiftReg.TransferR

open scoped BigOperators
open Classical
open KcShiftTII (fiberRegion)
open KcShiftTII.C1 (mem_fiber)
open ChowlaMT (distInt r_rel Pset Sg repIdx apOf bpOf boxSet toNat2 bigBox cellBox
  mixedCells mixed1D testAgree depPts Sg_props ap_bp_not_both kappa_bounds
  grid_transfer mixed_eq_of_inter_eq mixed_inter_le mixed_iInter_le mixed_rOnly
  mixed1D_le_breakpoints breakpoints_goodSet G15_sum_filter_congr
  G17_prod_le G18a_c G18a_add G18a_mul G18a_pow combine_bound)
open KcShiftSharp.MTS (mixed_boxSet_le' ev_rpow final_core rpow_mono_aux integral_Icc_le)

variable (P : PrmR)

/-! ## G11. Cell counts from `FiberEquiShiftStmt` -/

theorem G11_pos (hP : HypR P) :
    0 < Areal P ∧ 0 < (P.N₀ : ℝ) ∧ P.x ^ P.δ ≤ Areal P ∧
      (P.N.natAbs : ℝ) ≤ Areal P * (P.N₀ : ℝ) ∧ 1 < Areal P := by
  have hx : (3 : ℝ) ≤ P.x := hP.hx
  have h1 : (1 : ℝ) < P.x ^ P.δ := Real.one_lt_rpow (by linarith) hP.hδ0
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
  calc (P.N.natAbs : ℝ) ≤ (P.M : ℝ) * (P.N₀ : ℝ) := hP.hNMN
    _ ≤ Areal P * (P.N₀ : ℝ) := mul_le_mul_of_nonneg_right hMA hN.le

theorem G11_mem {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P)
    (j : Fin (2 * RR P + 1)) : γ j ∈ WC P :=
  (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hγ).1) j

theorem G11_cop (hP : HypR P) {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P) :
    ∀ j, Nat.Coprime (γ j).2 P.N.natAbs := fun j =>
  (C_set_props P hP (Finset.mem_product.mp (G11_mem P hγ j)).2).2.2.2

theorem G11_prim {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P) :
    ∀ j, Int.gcd (γ j).1.1 (γ j).1.2 = 1 := fun j =>
  (Finset.mem_filter.mp (Finset.mem_product.mp (G11_mem P hγ j)).1).2

noncomputable def mat (t : ℕ × ℕ × ℕ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  (((t.2.1 : ℤ), (x0Of P t : ℤ)), ((t.2.2 : ℤ), (t.1 : ℤ) * (x0Of P t : ℤ) + P.N * kOf P t))

theorem mat_det (hP : HypR P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) :
    (t.2.1 : ℤ) * ((t.1 : ℤ) * (x0Of P t : ℤ) + P.N * kOf P t) - (x0Of P t : ℤ) * (t.2.2 : ℤ) =
      -P.N := by
  obtain ⟨hy, -⟩ := zOf_spec P hP ht
  have hk := kOf_spec P hP ht
  rw [hy]
  linear_combination (-P.N) * hk

set_option maxHeartbeats 1000000 in
theorem Xg_cell_eq (hP : HypR P) {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P)
    (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) (ha₁ : 1 ≤ a₁) (_ha₁₂ : a₁ ≤ a₂) (ha₂ : a₂ ≤ 16)
    (hb₁ : 1 ≤ b₁) (_hb₁₂ : b₁ ≤ b₂) (hb₂ : b₂ ≤ 2) (hc₁ : 0 ≤ c₁) (_hc₁₂ : c₁ ≤ c₂) (hc₂ : c₂ ≤ 1)
    (Wd : ℤ) (hWd : 16 * Areal P + 2 * (P.N₀ : ℝ) + (P.N.natAbs : ℝ) ≤ (Wd : ℝ)) :
    ((Xg P γ).filter (fun t => phi P t ∈ Set.Icc a₁ a₂ ×ˢ (Set.Icc b₁ b₂ ×ˢ Set.Icc c₁ c₂))).card =
      (fiberRegion (-P.N) (Areal P) (P.N₀ : ℝ) a₁ a₂ b₁ b₂ c₁ c₂ (Sg γ) (apOf γ) (bpOf γ)
        Wd).card := by
  obtain ⟨hA, hN, -, -, hA1⟩ := G11_pos P hP
  have hH0 : P.N ≠ 0 := hP.hN0
  have hAeq : ((P.D * P.Y * P.M : ℕ) : ℝ) = Areal P := by unfold Areal; push_cast; ring
  have hNabs : ((P.N.natAbs : ℕ) : ℝ) = |(P.N : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  refine Finset.card_bij (fun t _ => mat P t) ?_ ?_ ?_
  · intro t ht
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
    have hdl := abs_le.mp hdabs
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
  · intro t ht t' ht' heq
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
  · intro M hM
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
      unfold Base B_D KcShiftTII.boxD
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
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ P : PrmR, HypR P → ∀ γ ∈ Gam P,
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
    (neg_ne_zero.mpr hP.hN0) hS1 hA hN (by rw [hna]; exact hNAB) hSsq (by rw [hna]; exact hScop)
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

/-! ## G12 & G15. Finite `distInt` tests for `goodStateR` and mixed cells of `Region` -/

theorem Region_inter_bigBox (a : ℝ) (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) :
    Region P a γ ∩ bigBox =
      {q | ∀ j ∈ (Finset.univ : Finset (Fin (2 * RR P + 1))),
        q ∈ boxSet a (bden P) (γ j).1 ∩
          {q' : ℝ × ℝ × ℝ | q'.2.2 ∈ goodSet P (γ j).1 (γ j).2}} ∩ bigBox := by
  ext q
  constructor
  · rintro ⟨hR, hb⟩
    exact ⟨fun j _ => ⟨(hR j).1, fun _ => (hR j).2⟩, hb⟩
  · rintro ⟨hR, hb⟩
    refine ⟨fun j => ⟨(hR j (Finset.mem_univ _)).1, (hR j (Finset.mem_univ _)).2 ?_⟩, hb⟩
    have hbox := (hR j (Finset.mem_univ _)).1
    obtain ⟨h1, -, -, -⟩ := hbox
    obtain ⟨⟨hq1, hq16⟩, -⟩ := hb
    by_contra hlt
    push Not at hlt
    nlinarith

theorem G15_Ymax_nonneg : 0 ≤ Ymax P := (Real.exp_pos _).le

theorem isProdOn_le (hP : HypR P) {U : Finset (Fin P.k)} {n : ℕ} (hn : isProdOn P U n) :
    (n : ℝ) ≤ Ymax P := by
  obtain ⟨f, hf, rfl⟩ := hn
  have hL : 1 < Lg P := Lg_pos P hP
  have hLθ : 0 ≤ Lg P ^ P.θ₂ := Real.rpow_nonneg (by linarith) _
  have hb : ∀ i ∈ U, (f i : ℝ) ≤ Real.exp (2 * Lg P ^ P.θ₂) := by
    intro i hi
    have hi' := i.isLt
    have h1 := ((mem_P_i P).mp (hf i hi)).2.2.2.1
    have h2 : P.lam ((i : ℕ) + 1) ≤ P.lam P.k :=
      KcShiftTII.HA.lam_mono (hyp_family P hP) (by norm_num) hL ((i : ℕ) + 1) P.k
        (by omega) (by omega) le_rfl
    have h3 : P.lam P.k ≤ Lg P ^ P.θ₂ := hP.hlamk
    exact h1.trans (Real.exp_le_exp.mpr (by linarith))
  have hcard : U.card ≤ P.k := (Finset.card_le_univ U).trans_eq (Fintype.card_fin _)
  rw [Nat.cast_prod]
  calc ∏ i ∈ U, (f i : ℝ) ≤ ∏ _i ∈ U, Real.exp (2 * Lg P ^ P.θ₂) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) hb
    _ = Real.exp (2 * Lg P ^ P.θ₂) ^ U.card := Finset.prod_const _
    _ ≤ Real.exp (2 * Lg P ^ P.θ₂) ^ P.k :=
        pow_le_pow_right₀ (Real.one_le_exp (by positivity)) hcard
    _ = Ymax P := by
        unfold Ymax
        rw [← Real.exp_nat_mul]
        congr 1
        ring

noncomputable section

def G15_Bset (c : ℕ) : Finset ℕ :=
  c.divisors.filter (fun b => b ∈ A_Y P ∧ P.D ≤ c / b ∧ c / b < 2 * P.D)

def G15_TS1 (c : ℕ) : Finset (ℤ × ℝ) :=
  (G15_Bset P c ×ˢ Finset.Icc 1 ⌊(P.Y : ℝ) ^ ((49 : ℝ) / 100)⌋₊).image
    (fun bl => (((bl.2 * (c / bl.1) : ℕ) : ℤ), (P.Y : ℝ) ^ (-(51 : ℝ) / 100)))

def G15_lam (I : Finset (Fin P.k)) : ℝ :=
  if hI : I.Nonempty then P.lam (((I.max' hI : Fin P.k) : ℕ) + 1) else 0

def G15_Zs (I : Finset (Fin P.k)) : Finset ℕ :=
  if hI : I.Nonempty then
    (Finset.Icc 1 (Nat.floor (5 * P.x) + P.N.natAbs)).filter (isProdOn P (I.erase (I.max' hI)))
  else ∅

def G15_Ts (I : Finset (Fin P.k)) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor (5 * P.x) + P.N.natAbs)).filter (isProdOn P (Finset.univ \ I))

def G15_Dsub (c : ℕ) : Finset ℕ := (G15_Bset P c).image (fun b => c / b)

def G15_TS2I (c : ℕ) (I : Finset (Fin P.k)) : Finset (ℤ × ℝ) :=
  ((((G15_Dsub P c ×ˢ G15_Dsub P c) ×ˢ (G15_Zs P I ×ˢ G15_Zs P I)) ×ˢ G15_Ts P I).filter
      (fun q => q.1.1.1 * q.1.2.1 ≠ q.1.1.2 * q.1.2.2)).image
    (fun q => ((((q.1.1.1 * q.1.2.1 : ℕ) : ℤ) - ((q.1.1.2 * q.1.2.2 : ℕ) : ℤ)) * (q.2 : ℤ),
      100 * Real.exp (-(G15_lam P I))))

def G15_TS2 (c : ℕ) : Finset (ℤ × ℝ) :=
  (Finset.univ : Finset (Finset (Fin P.k))).biUnion (G15_TS2I P c)

end

theorem G15_floorY_le (hP : HypR P) : ⌊(P.Y : ℝ) ^ ((49 : ℝ) / 100)⌋₊ ≤ P.Y := by
  apply Nat.floor_le_of_le
  have hY : (1 : ℝ) ≤ (P.Y : ℝ) := by exact_mod_cast hP.hY1
  calc (P.Y : ℝ) ^ ((49 : ℝ) / 100) ≤ (P.Y : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
    _ = P.Y := Real.rpow_one _

theorem G15_Bset_card (c : ℕ) : (G15_Bset P c).card ≤ c :=
  (Finset.card_filter_le _ _).trans (Nat.card_divisors_le_self c)

theorem G15_Dsub_card_le (c : ℕ) : (G15_Dsub P c).card ≤ c :=
  Finset.card_image_le.trans (G15_Bset_card P c)

theorem G15_filter_card (hP : HypR P) (U : Finset (Fin P.k)) :
    (((Finset.Icc 1 (Nat.floor (5 * P.x) + P.N.natAbs)).filter (isProdOn P U)).card : ℝ) ≤
      Ymax P := by
  have hsub : (Finset.Icc 1 (Nat.floor (5 * P.x) + P.N.natAbs)).filter (isProdOn P U) ⊆
      Finset.Icc 1 ⌊Ymax P⌋₊ := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_Icc]
    exact ⟨hn.1.1, Nat.le_floor (isProdOn_le P hP hn.2)⟩
  have h1 := Finset.card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
  have h2 : ((⌊Ymax P⌋₊ : ℕ) : ℝ) ≤ Ymax P := Nat.floor_le (G15_Ymax_nonneg P)
  have h3 : (((Finset.Icc 1 (Nat.floor (5 * P.x) + P.N.natAbs)).filter (isProdOn P U)).card : ℝ) ≤
      ((⌊Ymax P⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1
  linarith

theorem G15_Zs_card (hP : HypR P) (I : Finset (Fin P.k)) :
    ((G15_Zs P I).card : ℝ) ≤ Ymax P := by
  unfold G15_Zs
  split_ifs with hne
  · exact G15_filter_card P hP _
  · simp only [Finset.card_empty, Nat.cast_zero]
    exact G15_Ymax_nonneg P

theorem G15_Ts_card (hP : HypR P) (I : Finset (Fin P.k)) : ((G15_Ts P I).card : ℝ) ≤ Ymax P :=
  G15_filter_card P hP _

theorem G15_TS1_card (hP : HypR P) {c : ℕ} (hc8 : c ≤ 8 * P.D * P.Y) :
    ((G15_TS1 P c).card : ℝ) ≤ 8 * (P.D : ℝ) * (P.Y : ℝ) * (P.Y : ℝ) := by
  have h : (G15_TS1 P c).card ≤ (8 * P.D * P.Y) * P.Y := by
    unfold G15_TS1
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.mul_le_mul ((G15_Bset_card P c).trans hc8) (G15_floorY_le P hP)
  exact_mod_cast h

theorem G15_TS2I_card (hP : HypR P) {c : ℕ} (hc8 : c ≤ 8 * P.D * P.Y) (I : Finset (Fin P.k)) :
    ((G15_TS2I P c I).card : ℝ) ≤ (8 * (P.D : ℝ) * (P.Y : ℝ)) ^ 2 * (Ymax P + 1) ^ 3 := by
  have h : (G15_TS2I P c I).card ≤ (G15_Dsub P c).card * (G15_Dsub P c).card *
      ((G15_Zs P I).card * (G15_Zs P I).card) * (G15_Ts P I).card := by
    unfold G15_TS2I
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    simp only [Finset.card_product, le_refl]
  have hD : ((G15_Dsub P c).card : ℝ) ≤ 8 * (P.D : ℝ) * (P.Y : ℝ) := by
    exact_mod_cast (G15_Dsub_card_le P c).trans hc8
  have hZ := G15_Zs_card P hP I
  have hT := G15_Ts_card P hP I
  have hY0 := G15_Ymax_nonneg P
  have hZ' : ((G15_Zs P I).card : ℝ) ≤ Ymax P + 1 := by linarith
  have hT' : ((G15_Ts P I).card : ℝ) ≤ Ymax P + 1 := by linarith
  calc ((G15_TS2I P c I).card : ℝ)
      ≤ ((G15_Dsub P c).card : ℝ) * (G15_Dsub P c).card *
          (((G15_Zs P I).card : ℝ) * (G15_Zs P I).card) * (G15_Ts P I).card := by
        exact_mod_cast h
    _ ≤ (8 * (P.D : ℝ) * (P.Y : ℝ)) * (8 * (P.D : ℝ) * (P.Y : ℝ)) *
          ((Ymax P + 1) * (Ymax P + 1)) * (Ymax P + 1) := by gcongr
    _ = (8 * (P.D : ℝ) * (P.Y : ℝ)) ^ 2 * (Ymax P + 1) ^ 3 := by ring

theorem G15_TS2_card (hP : HypR P) {c : ℕ} (hc8 : c ≤ 8 * P.D * P.Y) :
    ((G15_TS2 P c).card : ℝ) ≤ 2 ^ P.k * (8 * (P.D : ℝ) * (P.Y : ℝ)) ^ 2 * (Ymax P + 1) ^ 3 := by
  have h1 : (G15_TS2 P c).card ≤
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin P.k))), (G15_TS2I P c I).card :=
    Finset.card_biUnion_le
  have h2 : ((G15_TS2 P c).card : ℝ) ≤
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin P.k))), ((G15_TS2I P c I).card : ℝ) := by
    exact_mod_cast h1
  have h3 : ∑ I ∈ (Finset.univ : Finset (Finset (Fin P.k))), ((G15_TS2I P c I).card : ℝ) ≤
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin P.k))),
        (8 * (P.D : ℝ) * (P.Y : ℝ)) ^ 2 * (Ymax P + 1) ^ 3 :=
    Finset.sum_le_sum fun I _ => G15_TS2I_card P hP hc8 I
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
    nsmul_eq_mul] at h3
  push_cast at h3
  linarith

theorem G15_TS1_bound (hP : HypR P) {c : ℕ} (hc8 : c ≤ 8 * P.D * P.Y) {x : ℤ × ℝ}
    (hx : x ∈ G15_TS1 P c) : x.1 ≠ 0 ∧ |(x.1 : ℝ)| ≤ TB2 P := by
  unfold G15_TS1 at hx
  obtain ⟨⟨b, l⟩, hbl, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hb, hl⟩ := Finset.mem_product.mp hbl
  unfold G15_Bset at hb
  dsimp only at hb hl ⊢
  obtain ⟨-, -, hDb, -⟩ := Finset.mem_filter.mp hb
  obtain ⟨hl1, hl2⟩ := Finset.mem_Icc.mp hl
  have hD1 := hP.hD1
  refine ⟨?_, ?_⟩
  · have hpos : 0 < l * (c / b) := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast hpos.ne'
  · have hle : l * (c / b) ≤ P.Y * (8 * P.D * P.Y) :=
      Nat.mul_le_mul (hl2.trans (G15_floorY_le P hP)) ((Nat.div_le_self c b).trans hc8)
    have hle' : ((l * (c / b) : ℕ) : ℝ) ≤ (P.Y : ℝ) * (8 * (P.D : ℝ) * (P.Y : ℝ)) := by
      exact_mod_cast hle
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    unfold TB2
    have : 0 ≤ 8 * (P.D : ℝ) * (P.Y : ℝ) * (Ymax P + 1) ^ 2 := by positivity
    linarith

theorem G15_TS2_bound (hP : HypR P) {c : ℕ} (hc8 : c ≤ 8 * P.D * P.Y) {x : ℤ × ℝ}
    (hx : x ∈ G15_TS2 P c) : x.1 ≠ 0 ∧ |(x.1 : ℝ)| ≤ TB2 P := by
  unfold G15_TS2 at hx
  obtain ⟨I, -, hxI⟩ := Finset.mem_biUnion.mp hx
  unfold G15_TS2I at hxI
  obtain ⟨⟨⟨⟨d₁, d₂⟩, ⟨Z₁, Z₂⟩⟩, Tf⟩, hq, rfl⟩ := Finset.mem_image.mp hxI
  obtain ⟨hq, hne⟩ := Finset.mem_filter.mp hq
  simp only [Finset.mem_product] at hq
  obtain ⟨⟨⟨hd₁, hd₂⟩, ⟨hZ₁, hZ₂⟩⟩, hTf⟩ := hq
  dsimp only at hne ⊢
  have hdle : ∀ d ∈ G15_Dsub P c, d ≤ 8 * P.D * P.Y := by
    intro d hd
    unfold G15_Dsub at hd
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hd
    exact (Nat.div_le_self c b).trans hc8
  have hZle : ∀ Z ∈ G15_Zs P I, (Z : ℝ) ≤ Ymax P := by
    intro Z hZ
    unfold G15_Zs at hZ
    split_ifs at hZ with hIne
    · exact isProdOn_le P hP (Finset.mem_filter.mp hZ).2
    · simp at hZ
  unfold G15_Ts at hTf
  obtain ⟨hTf1, hTf2⟩ := Finset.mem_filter.mp hTf
  have hTpos : 1 ≤ Tf := (Finset.mem_Icc.mp hTf1).1
  refine ⟨?_, ?_⟩
  · refine mul_ne_zero ?_ ?_
    · refine sub_ne_zero.mpr ?_
      intro h
      exact hne (by exact_mod_cast h)
    · have : (0 : ℤ) < (Tf : ℤ) := by exact_mod_cast hTpos
      exact this.ne'
  · have hD8 : (0 : ℝ) ≤ 8 * (P.D : ℝ) * (P.Y : ℝ) := by positivity
    have hY0 := G15_Ymax_nonneg P
    have ha : (d₁ : ℝ) * (Z₁ : ℝ) ≤ 8 * (P.D : ℝ) * (P.Y : ℝ) * Ymax P :=
      mul_le_mul (by exact_mod_cast hdle d₁ hd₁) (hZle Z₁ hZ₁) (Nat.cast_nonneg _) hD8
    have hb : (d₂ : ℝ) * (Z₂ : ℝ) ≤ 8 * (P.D : ℝ) * (P.Y : ℝ) * Ymax P :=
      mul_le_mul (by exact_mod_cast hdle d₂ hd₂) (hZle Z₂ hZ₂) (Nat.cast_nonneg _) hD8
    have ha0 : 0 ≤ (d₁ : ℝ) * (Z₁ : ℝ) := by positivity
    have hb0 : 0 ≤ (d₂ : ℝ) * (Z₂ : ℝ) := by positivity
    have hT : (Tf : ℝ) ≤ Ymax P := isProdOn_le P hP hTf2
    have hT0 : (0 : ℝ) ≤ (Tf : ℝ) := Nat.cast_nonneg _
    have habs : |(d₁ : ℝ) * (Z₁ : ℝ) - (d₂ : ℝ) * (Z₂ : ℝ)| ≤
        8 * (P.D : ℝ) * (P.Y : ℝ) * Ymax P := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    push_cast
    rw [abs_mul, abs_of_nonneg hT0]
    have hM0 : 0 ≤ 8 * (P.D : ℝ) * (P.Y : ℝ) * Ymax P := by positivity
    have e1 : |(d₁ : ℝ) * (Z₁ : ℝ) - (d₂ : ℝ) * (Z₂ : ℝ)| * (Tf : ℝ) ≤
        8 * (P.D : ℝ) * (P.Y : ℝ) * Ymax P * Ymax P := mul_le_mul habs hT hT0 hM0
    have e2 : 8 * (P.D : ℝ) * (P.Y : ℝ) * (Ymax P * Ymax P) ≤
        8 * (P.D : ℝ) * (P.Y : ℝ) * (Ymax P + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) hD8
    have e3 : 0 ≤ 8 * (P.D : ℝ) * (P.Y : ℝ) * (P.Y : ℝ) := by positivity
    unfold TB2
    linarith

theorem goodState_tests (hP : HypR P) {c : ℕ} (hc : c ∈ C_set P) :
    ∃ TS : Finset (ℤ × ℝ), (TS.card : ℝ) ≤ TB1 P ∧
      (∀ x ∈ TS, x.1 ≠ 0 ∧ |(x.1 : ℝ)| ≤ TB2 P) ∧
      ∀ r r' : ℝ, (∀ x ∈ TS, testAgree x r r') → (goodState P c r ↔ goodState P c r') := by
  have hc8 : c ≤ 8 * P.D * P.Y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).2
  refine ⟨G15_TS1 P c ∪ G15_TS2 P c, ?_, ?_, ?_⟩
  · have h1 := G15_TS1_card P hP hc8
    have h2 := G15_TS2_card P hP hc8
    have h3 : ((G15_TS1 P c ∪ G15_TS2 P c).card : ℝ) ≤
        ((G15_TS1 P c).card : ℝ) + ((G15_TS2 P c).card : ℝ) := by
      exact_mod_cast Finset.card_union_le (G15_TS1 P c) (G15_TS2 P c)
    unfold TB1
    linarith
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact G15_TS1_bound P hP hc8 hx
    · exact G15_TS2_bound P hP hc8 hx
  · intro r r' hT
    unfold goodState KcShiftReg.goodStateR
    refine and_congr ?_ ?_
    · refine forall₂_congr (fun b hb => forall₂_congr (fun l hl => ?_))
      have hmem : (((l * (c / b) : ℕ) : ℤ), (P.Y : ℝ) ^ (-(51 : ℝ) / 100)) ∈
          G15_TS1 P c ∪ G15_TS2 P c := by
        refine Finset.mem_union_left _ ?_
        unfold G15_TS1
        exact Finset.mem_image.mpr ⟨(b, l), Finset.mem_product.mpr ⟨hb, hl⟩, rfl⟩
      have hx := (hT _ hmem).2
      dsimp only at hx
      rw [Int.cast_natCast, Nat.cast_mul] at hx
      simpa only [distInt_eq] using hx
    · refine forall_congr' (fun I => forall_congr' (fun hne => ?_))
      dsimp only
      apply G15_sum_filter_congr
      intro Tf hTf
      refine exists_congr (fun d₁ => and_congr_right (fun hd₁ => ?_))
      refine exists_congr (fun d₂ => and_congr_right (fun hd₂ => ?_))
      refine exists_congr (fun Z₁ => and_congr_right (fun hZ₁ => ?_))
      refine exists_congr (fun Z₂ => and_congr_right (fun hZ₂ => ?_))
      refine and_congr_right (fun hne' => ?_)
      have hmem : ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℤ),
          100 * Real.exp (-(G15_lam P I))) ∈ G15_TS1 P c ∪ G15_TS2 P c := by
        refine Finset.mem_union_right _ ?_
        unfold G15_TS2
        refine Finset.mem_biUnion.mpr ⟨I, Finset.mem_univ _, ?_⟩
        unfold G15_TS2I
        refine Finset.mem_image.mpr ⟨(((d₁, d₂), (Z₁, Z₂)), Tf), ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨?_, hne'⟩
        simp only [Finset.mem_product]
        refine ⟨⟨⟨hd₁, hd₂⟩, ⟨?_, ?_⟩⟩, hTf⟩
        · simp only [G15_Zs, hne, ↓reduceDIte]; exact hZ₁
        · simp only [G15_Zs, hne, ↓reduceDIte]; exact hZ₂
      have hx := (hT _ hmem).1
      have hlam : G15_lam P I = P.lam (((I.max' hne : Fin P.k) : ℕ) + 1) := by
        simp only [G15_lam, hne, ↓reduceDIte]
      dsimp only at hx
      rw [hlam, Int.cast_mul, Int.cast_natCast, Int.cast_sub] at hx
      simpa only [distInt_eq] using hx

theorem G12_mixed_j (hP : HypR P) (a : ℝ) (ha : |a| ≤ bden P) {w : ℤ × ℤ} {c : ℕ}
    (hw : w ∈ primW P) (hc : c ∈ C_set P) (N : ℕ) (hN : NminB P ≤ (N : ℝ)) :
    ((mixedCells N (boxSet a (bden P) w ∩
        {q' : ℝ × ℝ × ℝ | q'.2.2 ∈ goodSet P w c})).card : ℝ) ≤
      (N : ℝ) ^ 2 *
        (10000 * ((W_bound P : ℝ) + 1) + 2 * (1 + TB1 P * (2 * (512 * TB2 P + 4)))) := by
  obtain ⟨hwbox, hgcd⟩ := Finset.mem_filter.mp hw
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hwbox
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hwbox
  have hw1 : |(w.1 : ℝ)| ≤ (W_bound P : ℝ) := by
    have h' : |w.1| ≤ W_bound P := abs_le.mpr ⟨a1, a2⟩
    exact_mod_cast h'
  have hw2 : |(w.2 : ℝ)| ≤ (W_bound P : ℝ) := by
    have h' : |w.2| ≤ W_bound P := abs_le.mpr ⟨b1, b2⟩
    exact_mod_cast h'
  have hb : (0 : ℝ) < bden P := by
    have h1 := G11_pos P hP
    have e : bden P = Areal P * (P.N₀ : ℝ) := by unfold bden Areal; push_cast; ring
    rw [e]; exact mul_pos h1.1 h1.2.1
  have hNW : 32 * (W_bound P : ℝ) + 32 ≤ (N : ℝ) := by
    unfold NminB at hN
    exact hN
  have hbox := mixed_boxSet_le' a _ hb ha w (W_bound P : ℝ) hw1 hw2 N hNW
  obtain ⟨TS, hTScard, hTS, hQ⟩ := goodState_tests P hP hc
  obtain ⟨Bk, hBkcard, hBk⟩ := breakpoints_goodSet w hgcd (goodState P c) TS (TB2 P) hTS hQ
  have h3 := mixed1D_le_breakpoints N (goodSet P w c) Bk hBk
  have h1 := mixed_inter_le N (boxSet a (bden P) w)
    {q' : ℝ × ℝ × ℝ | q'.2.2 ∈ goodSet P w c}
  rw [mixed_rOnly N (goodSet P w c)] at h1
  have h1' : ((mixedCells N (boxSet a (bden P) w ∩
        {q' : ℝ × ℝ × ℝ | q'.2.2 ∈ goodSet P w c})).card : ℝ) ≤
      ((mixedCells N (boxSet a (bden P) w)).card : ℝ) +
        (N : ℝ) ^ 2 * ((mixed1D N (goodSet P w c)).card : ℝ) := by
    exact_mod_cast h1
  have h3' : ((mixed1D N (goodSet P w c)).card : ℝ) ≤ 2 * (Bk.card : ℝ) := by exact_mod_cast h3
  have hTB2 : 0 ≤ TB2 P := by unfold TB2; positivity
  have hfac : 0 ≤ 2 * (512 * TB2 P + 4) := by positivity
  have h5 : (TS.card : ℝ) * (2 * (512 * TB2 P + 4)) ≤ TB1 P * (2 * (512 * TB2 P + 4)) :=
    mul_le_mul_of_nonneg_right hTScard hfac
  have hm1 : ((mixed1D N (goodSet P w c)).card : ℝ) ≤
      2 * (1 + TB1 P * (2 * (512 * TB2 P + 4))) := by linarith
  have hN2 : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
  have hm1' := mul_le_mul_of_nonneg_left hm1 hN2
  calc _ ≤ _ := h1'
    _ ≤ (N : ℝ) ^ 2 * (10000 * ((W_bound P : ℝ) + 1)) +
        (N : ℝ) ^ 2 * (2 * (1 + TB1 P * (2 * (512 * TB2 P + 4)))) := add_le_add hbox hm1'
    _ = _ := by ring

theorem mixed_Region_le (hP : HypR P) (a : ℝ) (ha : |a| ≤ bden P)
    {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P)
    (N : ℕ) (hN : NminB P ≤ (N : ℝ)) :
    ((mixedCells N (Region P a γ)).card : ℝ) ≤ (N : ℝ) ^ 2 * XB P := by
  rw [mixed_eq_of_inter_eq N (Region_inter_bigBox P a γ)]
  have hmem : ∀ j, γ j ∈ WC P := by
    have h' := (Finset.mem_filter.mp hγ).1
    rw [Fintype.mem_piFinset] at h'
    exact h'
  have h1 := mixed_iInter_le N (Finset.univ : Finset (Fin (2 * RR P + 1)))
    (fun j => boxSet a (bden P) (γ j).1 ∩
          {q' : ℝ × ℝ × ℝ | q'.2.2 ∈ goodSet P (γ j).1 (γ j).2})
  have h1' : ((mixedCells N {q | ∀ j ∈ (Finset.univ : Finset (Fin (2 * RR P + 1))),
        q ∈ boxSet a (bden P) (γ j).1 ∩
          {q' : ℝ × ℝ × ℝ | q'.2.2 ∈ goodSet P (γ j).1 (γ j).2}}).card : ℝ) ≤
      ∑ j : Fin (2 * RR P + 1),
        ((mixedCells N (boxSet a (bden P) (γ j).1 ∩
          {q' : ℝ × ℝ × ℝ | q'.2.2 ∈ goodSet P (γ j).1 (γ j).2})).card : ℝ) := by
    exact_mod_cast h1
  refine h1'.trans ?_
  calc ∑ j : Fin (2 * RR P + 1),
        ((mixedCells N (boxSet a (bden P) (γ j).1 ∩
          {q' : ℝ × ℝ × ℝ | q'.2.2 ∈ goodSet P (γ j).1 (γ j).2})).card : ℝ)
      ≤ ∑ _j : Fin (2 * RR P + 1), (N : ℝ) ^ 2 *
        (10000 * ((W_bound P : ℝ) + 1) + 2 * (1 + TB1 P * (2 * (512 * TB2 P + 4)))) :=
        Finset.sum_le_sum (fun j _ => G12_mixed_j P hP a ha (Finset.mem_product.mp (hmem j)).1
          (Finset.mem_product.mp (hmem j)).2 N hN)
    _ = (N : ℝ) ^ 2 * XB P := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold XB
      push_cast
      ring

/-! ## S1-S3. Norms and size bounds -/

theorem G17_norm_H_min_rel_le (hP : HypR P) (u : ℤ) (a b : ℕ) : ‖H_min_rel P u a b‖ ≤ 1 := by
  unfold H_min_rel KcShiftTII.HminRel
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hP.hψ _).1]
  have hvol : MeasureTheory.volume (KcShiftTII.minorArcs (Real.log P.x) P.A₀ P.Y) ≤ 1 := by
    calc MeasureTheory.volume (KcShiftTII.minorArcs (Real.log P.x) P.A₀ P.Y) ≤
          MeasureTheory.volume (Set.Icc (0 : ℝ) 1) :=
          MeasureTheory.measure_mono Set.sdiff_subset
      _ = 1 := by rw [Real.volume_Icc]; norm_num
  have hfin : MeasureTheory.IsFiniteMeasure
      (MeasureTheory.volume.restrict (KcShiftTII.minorArcs (Real.log P.x) P.A₀ P.Y)) := by
    constructor
    rw [MeasureTheory.Measure.restrict_apply_univ]
    exact lt_of_le_of_lt hvol ENNReal.one_lt_top
  have hbd : ∀ θ : ℝ, ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
      (((u - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ))‖ ≤ 1 := by
    intro θ
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (((u - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ) =
        ((2 * Real.pi * θ * ((u - (b : ℤ) + (a : ℤ) : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have h1 := MeasureTheory.norm_integral_le_of_norm_le_const
    (μ := MeasureTheory.volume.restrict (KcShiftTII.minorArcs (Real.log P.x) P.A₀ P.Y)) (C := (1 : ℝ))
    (MeasureTheory.ae_of_all _ hbd)
  rw [one_mul, MeasureTheory.Measure.real_def, MeasureTheory.Measure.restrict_apply_univ] at h1
  have h2 : (MeasureTheory.volume (KcShiftTII.minorArcs (Real.log P.x) P.A₀ P.Y)).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hvol
    simpa using this
  calc P.ψ ((u : ℝ) / (P.Y : ℝ)) * ‖MeasureTheory.integral _ _‖ ≤ 1 * 1 :=
        mul_le_mul (hP.hψ _).2 (h1.trans h2) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem G17_one_le_30pow_mul (hV : ((1 : ℝ) / 30) ^ P.k ≤ Vp P) : 1 ≤ (30 : ℝ) ^ P.k * Vp P := by
  have h := mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ 30 ^ P.k)
  rwa [← mul_pow, show (30 : ℝ) * (1 / 30) = 1 by norm_num, one_pow] at h

theorem G17_norm_relEdge_le (hP : HypR P) (hV : ((1 : ℝ) / 30) ^ P.k ≤ Vp P)
    (u u' : (ℤ × ℤ) × ℕ) (hd : P.D ≤ Nat.gcd u.2 u'.2) :
    ‖relEdge P u u'‖ ≤ (30 : ℝ) ^ P.k := by
  have hVpos : 0 < Vp P := lt_of_lt_of_le (by positivity) hV
  have hJ : (1 : ℝ) ≤ ((JJ P : ℝ) + 1) ^ P.k :=
    one_le_pow₀ (by linarith [(Nat.cast_nonneg (JJ P) : (0 : ℝ) ≤ JJ P)])
  have h30 := G17_one_le_30pow_mul P hV
  have hA : 1 / ((((JJ P : ℝ) + 1) ^ P.k) * Vp P) ≤ 30 ^ P.k := by
    rw [div_le_iff₀ (by positivity)]
    have h3 : (0 : ℝ) ≤ 30 ^ P.k * Vp P := by positivity
    nlinarith
  have hA0 : 0 ≤ 1 / ((((JJ P : ℝ) + 1) ^ P.k) * Vp P) := by positivity
  have hDd : (P.D : ℝ) / (Nat.gcd u.2 u'.2 : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hd) (Nat.cast_nonneg _)
  have hDd0 : 0 ≤ (P.D : ℝ) / (Nat.gcd u.2 u'.2 : ℝ) := by positivity
  have heq : relEdge P u u' =
      (((1 / ((((JJ P : ℝ) + 1) ^ P.k) * Vp P) * ((P.D : ℝ) / (Nat.gcd u.2 u'.2 : ℝ)) *
        P.η (((u'.2 / Nat.gcd u.2 u'.2 : ℕ) : ℝ) / (P.Y : ℝ)) *
        P.η (((u.2 / Nat.gcd u.2 u'.2 : ℕ) : ℝ) / (P.Y : ℝ)) : ℝ) : ℂ) *
      H_min_rel P ((-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (Nat.gcd u.2 u'.2 : ℤ))
        (u'.2 / Nat.gcd u.2 u'.2) (u.2 / Nat.gcd u.2 u'.2)) *
      (P.h (u'.2 / Nat.gcd u.2 u'.2) * star (P.h (u.2 / Nat.gcd u.2 u'.2))) := by
    unfold relEdge
    push_cast
    ring
  have hhh : ‖P.h (u'.2 / Nat.gcd u.2 u'.2) * star (P.h (u.2 / Nat.gcd u.2 u'.2))‖ ≤ 1 := by
    rw [norm_mul, norm_star]
    have h1 := hP.hh (u'.2 / Nat.gcd u.2 u'.2)
    have h2 := hP.hh (u.2 / Nat.gcd u.2 u'.2)
    nlinarith [norm_nonneg (P.h (u'.2 / Nat.gcd u.2 u'.2))]
  rw [heq, norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) hhh).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact G17_prod_le _ _ _ _ _ _ hA0 hA hDd0 hDd (hP.hη _).1 (hP.hη _).2 (hP.hη _).1 (hP.hη _).2
    (norm_nonneg _) (G17_norm_H_min_rel_le P hP _ _ _)

theorem norm_wt_le (hP : HypR P) (hV : ((1 : ℝ) / 30) ^ P.k ≤ Vp P)
    {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P) : ‖wt P γ‖ ≤ WtB P := by
  have hVpos : 0 < Vp P := lt_of_lt_of_le (by positivity) hV
  have hloop := (Finset.mem_filter.mp hγ).2.2.2.1
  have hκ : ‖(κ_J P : ℂ)‖ ≤
      ((Nat.factorial (JJ P + 1) : ℕ) : ℝ) ^ P.k * (30 : ℝ) ^ (P.k * (JJ P + 1)) := by
    have hVpos' : 0 < KcShiftReg.VmassR P.x P.N P.k P.lam := hVpos
    have hκ0 : 0 ≤ κ_J P := by unfold κ_J KcShiftReg.kappaJR; positivity
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ0]
    unfold κ_J KcShiftReg.kappaJR
    rw [div_le_iff₀ (by positivity)]
    have h30 : 1 ≤ (30 : ℝ) ^ (P.k * (JJ P + 1)) * (KcShiftReg.VmassR P.x P.N P.k P.lam) ^ (JJ P + 1) := by
      rw [pow_mul, ← mul_pow]
      exact one_le_pow₀ (G17_one_le_30pow_mul P hV)
    have hf : 0 ≤ ((Nat.factorial (JJ P + 1) : ℕ) : ℝ) ^ P.k := by positivity
    nlinarith
  have hprod : ‖∏ j : Fin (2 * RR P), relEdge P (γ j.castSucc) (γ j.succ)‖ ≤
      ((30 : ℝ) ^ P.k) ^ (2 * RR P) := by
    rw [norm_prod]
    calc ∏ j : Fin (2 * RR P), ‖relEdge P (γ j.castSucc) (γ j.succ)‖
        ≤ ∏ _j : Fin (2 * RR P), (30 : ℝ) ^ P.k :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            (fun j _ => G17_norm_relEdge_le P hP hV _ _ (hloop j).2.2.1)
      _ = ((30 : ℝ) ^ P.k) ^ (2 * RR P) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold wt WtB
  rw [norm_mul]
  exact mul_le_mul hκ hprod (norm_nonneg _) (by positivity)

theorem Vp_lower (hP : HypR P) (h40 : 40 ≤ P.lam 1) (h30 : 30 ≤ Lg P)
    (hk5 : Real.exp (2 * P.lam P.k) ≤ 5 * P.x) : ((1 : ℝ) / 30) ^ P.k ≤ Vp P := by
  have hL : 1 < Real.log P.x := Lg_pos P hP
  have hF : KcShiftTII.Family P.x P.k P.lam 4 P.θ₂ := hyp_family P hP
  have hVold : ∀ i : Fin P.k,
      (1 : ℝ) / 24 ≤ ∑ ℓ ∈ KcShiftTII.markSet P.x P.N P.k P.lam i, (1 : ℝ) / (ℓ : ℝ) := by
    intro i
    set T : ℝ := P.lam ((i : ℕ) + 1)
    have hT1 : P.lam 1 ≤ T :=
      KcShiftTII.HA.lam_one_le hF (by norm_num) hL _ (by omega) (by omega)
    have hTk : T ≤ P.lam P.k :=
      KcShiftTII.HA.lam_mono hF (by norm_num) hL _ _ (by omega) (by omega) le_rfl
    have hge := KcThm26.MinRed.sum_inv_primes_exp_interval_ge (le_trans h40 hT1)
    refine le_trans hge (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hI, hpr, hgt⟩
    have hp_le_exp : (p : ℝ) ≤ Real.exp (2 * T) :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hI).2) (Nat.floor_le (by positivity))
    have hp5 : (p : ℝ) ≤ 5 * P.x :=
      le_trans hp_le_exp (le_trans (Real.exp_le_exp.mpr (by linarith)) hk5)
    refine KcShiftTII.HA.mem_markSet.mpr ⟨⟨(Finset.mem_Icc.mp hI).1, ?_⟩, hpr, hgt, hp_le_exp⟩
    have : p ≤ Nat.floor (5 * P.x) := Nat.le_floor hp5
    omega
  exact KcShiftReg.VmassR_lower hP.hx hP.hN0 hP.hNx hF le_rfl h30 hVold

theorem Y_le_Ymax (hP : HypR P) : (P.Y : ℝ) ≤ Ymax P := by
  obtain ⟨a, ha⟩ := hP.hAY
  have hab := mem_A_Y_bounds P ha
  have hInAR : KcShiftReg.InAR P.x P.N P.k P.lam a := (Finset.mem_filter.mp ha).2
  have hL : 1 < Real.log P.x := Lg_pos P hP
  have hF : KcShiftTII.Family P.x P.k P.lam 4 P.θ₂ := hyp_family P hP
  have hdisj : ∀ i j : Fin P.k, i ≠ j →
      Disjoint (KcShiftTII.markSet P.x P.N P.k P.lam i)
        (KcShiftTII.markSet P.x P.N P.k P.lam j) :=
    fun i j hij => KcShiftTII.HA.markSet_disjoint hF (by norm_num) hL hij
  have ha1 : 1 ≤ a := le_trans hP.hY1 hab.1
  have hInA : KcShiftTII.InA P.x P.N P.k P.lam a :=
    ((KcShiftReg.inAR_iff_inA_coprime hdisj ha1).mp hInAR).1
  have haAY : a ∈ KcShiftTII.AY P.x P.N P.k P.lam P.Y :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hab, hInA⟩
  have hle := KcShiftTII.HA.AY_le_exp hF (by norm_num) hL haAY
  have hY : (P.Y : ℝ) ≤ (a : ℝ) := by exact_mod_cast hab.1
  exact hY.trans hle

theorem JJ_le (hP : HypR P) : (JJ P : ℝ) ≤ (Lg P) ^ P.ι := by
  unfold JJ KcShiftTII.Jpar
  have h1 := Lg_pos P hP
  unfold Lg at h1
  exact Nat.floor_le (Real.rpow_nonneg (by linarith) _)

theorem RR_le (hP : HypR P) : (RR P : ℝ) ≤ (Lg P) ^ P.ϱ := by
  have hL := Lg_pos P hP
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hϱ : 0 < P.ϱ := by linarith [hP.hθ0, hP.hι, hP.hϱι]
  have hx : 0 ≤ P.ϱ * Real.log (Lg P) / Real.log 2 :=
    div_nonneg (mul_nonneg hϱ.le (Real.log_nonneg hL.le)) hlog2.le
  have hn := Nat.floor_le hx
  unfold RR KcShiftTII.Rpar
  push_cast
  calc (2 : ℝ) ^ ⌊P.ϱ * Real.log (Lg P) / Real.log 2⌋₊
      = Real.exp ((⌊P.ϱ * Real.log (Lg P) / Real.log 2⌋₊ : ℝ) * Real.log 2) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    _ ≤ Real.exp (P.ϱ * Real.log (Lg P)) := by
        apply Real.exp_le_exp.mpr
        rwa [le_div_iff₀ hlog2] at hn
    _ = (Lg P) ^ P.ϱ := by
        rw [Real.rpow_def_of_pos (by linarith), mul_comm]

noncomputable section

def Tsz : ℝ := 2 * (P.k : ℝ) * (Lg P) ^ P.θ₂
def Abig : ℝ := 2 ^ P.k + 300000 * (P.k : ℝ)

end

abbrev Sz (T a x : ℝ) : Prop := 0 ≤ a ∧ 0 ≤ x ∧ a ≤ Real.exp (x * T)

theorem sz_final {T a x X : ℝ} (h : Sz T a x) (hx : x ≤ X) (hT : 0 ≤ T) :
    a ≤ Real.exp (X * T) :=
  h.2.2.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx hT))

theorem Tsz_ge (hP : HypR P) : 2 ≤ Tsz P := by
  have hL := Lg_pos P hP
  have h1 : 1 ≤ (Lg P) ^ P.θ₂ := Real.one_le_rpow hL.le hP.hθ0.le
  have hk : (1 : ℝ) ≤ P.k := by exact_mod_cast hP.hk
  unfold Tsz
  nlinarith

theorem Ymax_eq : Ymax P = Real.exp (1 * Tsz P) := by
  unfold Ymax Tsz
  rw [one_mul]

theorem sz_Ymax : Sz (Tsz P) (Ymax P) 1 :=
  ⟨(Real.exp_pos _).le, zero_le_one, (Ymax_eq P).le⟩

theorem sz_Y (hP : HypR P) : Sz (Tsz P) (P.Y : ℝ) 1 :=
  ⟨Nat.cast_nonneg _, zero_le_one, (Y_le_Ymax P hP).trans (Ymax_eq P).le⟩

theorem sz_D (hP : HypR P) : Sz (Tsz P) (P.D : ℝ) (((2 * JJ P : ℕ) : ℝ) * (4 + 1)) := by
  have hT1 : 1 ≤ Tsz P := by linarith [Tsz_ge P hP]
  have h4Y := G18a_mul (G18a_c 4 _ (by norm_num) hT1) (sz_Y P hP)
  have hp := G18a_pow h4Y (2 * JJ P)
  have hD : (P.D : ℝ) ≤ (4 * (P.Y : ℝ)) ^ (2 * JJ P) := by exact_mod_cast hP.hDhi
  exact ⟨Nat.cast_nonneg _, hp.2.1, hD.trans hp.2.2⟩

theorem W_real : ((W_bound P : ℤ) : ℝ) = 2 ^ 18 * (RR P : ℝ) * (P.D : ℝ) * (P.Y : ℝ) := by
  unfold W_bound KcShiftTII.Wpar
  push_cast
  ring

theorem sz_R (hP : HypR P) : Sz (Tsz P) (RR P : ℝ) (RR P : ℝ) := by
  have hT1 : 1 ≤ Tsz P := by linarith [Tsz_ge P hP]
  have hR0 : (0 : ℝ) ≤ RR P := Nat.cast_nonneg _
  refine ⟨hR0, hR0, ?_⟩
  have h1 := Real.add_one_le_exp ((RR P : ℝ) * Tsz P)
  nlinarith

theorem exp_le_Lam (hP : HypR P)
    (hbig : 6 * (P.k : ℝ) * Abig P * (Lg P) ^ (P.ϱ + P.θ₂) ≤ (Lg P) ^ (sig P)) :
    Real.exp (Abig P * ((JJ P : ℝ) + (RR P : ℝ) + 1) * Tsz P) ≤ Lam P := by
  have hL := Lg_pos P hP
  have hL0 : 0 < Lg P := by linarith
  have hJ := JJ_le P hP
  have hR := RR_le P hP
  have hιϱ : P.ι ≤ P.ϱ := by linarith [hP.hθ0, hP.hϱι]
  have hϱ0 : 0 ≤ P.ϱ := by linarith [hP.hθ0, hP.hι, hP.hϱι]
  have h1 : (Lg P) ^ P.ι ≤ (Lg P) ^ P.ϱ := Real.rpow_le_rpow_of_exponent_le hL.le hιϱ
  have h2 : 1 ≤ (Lg P) ^ P.ϱ := Real.one_le_rpow hL.le hϱ0
  have hsum : (JJ P : ℝ) + (RR P : ℝ) + 1 ≤ 3 * (Lg P) ^ P.ϱ := by linarith
  have hA : 0 ≤ Abig P := by unfold Abig; positivity
  have hT0 : 0 ≤ Tsz P := by linarith [Tsz_ge P hP]
  unfold Lam
  apply Real.exp_le_exp.mpr
  have hmul : (Lg P) ^ (P.ϱ + P.θ₂) = (Lg P) ^ P.ϱ * (Lg P) ^ P.θ₂ := Real.rpow_add hL0 _ _
  have e : Tsz P = 2 * (P.k : ℝ) * (Lg P) ^ P.θ₂ := rfl
  calc Abig P * ((JJ P : ℝ) + (RR P : ℝ) + 1) * Tsz P ≤ Abig P * (3 * (Lg P) ^ P.ϱ) * Tsz P := by
        gcongr
    _ = 6 * (P.k : ℝ) * Abig P * (Lg P) ^ (P.ϱ + P.θ₂) := by rw [hmul, e]; ring
    _ ≤ _ := hbig

theorem size_Sg (hP : HypR P) :
    ((8 * P.D * P.Y * (4 * P.Y) ^ (2 * RR P) : ℕ) : ℝ) ≤
      Real.exp (Abig P * ((JJ P : ℝ) + (RR P : ℝ) + 1) * Tsz P) := by
  have hT1 : 1 ≤ Tsz P := by linarith [Tsz_ge P hP]
  have h8 := G18a_mul (G18a_mul (G18a_c 8 _ (by norm_num) hT1) (sz_D P hP)) (sz_Y P hP)
  have h4 := G18a_pow (G18a_mul (G18a_c 4 _ (by norm_num) hT1) (sz_Y P hP)) (2 * RR P)
  have h := G18a_mul h8 h4
  have e : ((8 * P.D * P.Y * (4 * P.Y) ^ (2 * RR P) : ℕ) : ℝ) =
      8 * (P.D : ℝ) * (P.Y : ℝ) * (4 * (P.Y : ℝ)) ^ (2 * RR P) := by push_cast; ring
  rw [e]
  refine sz_final h ?_ (by linarith)
  have hk : (1 : ℝ) ≤ P.k := by exact_mod_cast hP.hk
  have hJ0 : (0 : ℝ) ≤ JJ P := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ RR P := Nat.cast_nonneg _
  have h2k : (0 : ℝ) ≤ 2 ^ P.k := by positivity
  unfold Abig
  push_cast
  nlinarith [mul_nonneg h2k (add_nonneg hJ0 hR0)]

theorem size_Nmin (hP : HypR P) :
    NminB P ≤ Real.exp (Abig P * ((JJ P : ℝ) + (RR P : ℝ) + 1) * Tsz P) := by
  have hT1 : 1 ≤ Tsz P := by linarith [Tsz_ge P hP]
  have hW := G18a_mul (G18a_mul (G18a_mul (G18a_c (2 ^ 18) _ (by norm_num) hT1) (sz_R P hP))
    (sz_D P hP)) (sz_Y P hP)
  have h := G18a_add hT1 (G18a_mul (G18a_c 32 _ (by norm_num) hT1) hW)
    (G18a_c 32 _ (by norm_num) hT1)
  have e : NminB P = 32 * (2 ^ 18 * (RR P : ℝ) * (P.D : ℝ) * (P.Y : ℝ)) + 32 := by
    unfold NminB; rw [W_real]
  rw [e]
  refine sz_final h ?_ (by linarith)
  have hk : (1 : ℝ) ≤ P.k := by exact_mod_cast hP.hk
  have hJ0 : (0 : ℝ) ≤ JJ P := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ RR P := Nat.cast_nonneg _
  have h2k : (0 : ℝ) ≤ 2 ^ P.k := by positivity
  unfold Abig
  push_cast
  nlinarith [mul_nonneg h2k (add_nonneg hJ0 hR0)]

theorem size_Gam (hP : HypR P) :
    (((Gn P + 1) * (8 * P.D * P.Y * Kst P ^ (2 * RR P)) : ℕ) : ℝ) ≤
      Real.exp (Abig P * ((JJ P : ℝ) + (RR P : ℝ) + 1) * Tsz P) := by
  have hT1 : 1 ≤ Tsz P := by linarith [Tsz_ge P hP]
  have hY := sz_Y P hP
  have hW := G18a_mul (G18a_mul (G18a_mul (G18a_c (2 ^ 18) _ (by norm_num) hT1) (sz_R P hP))
    (sz_D P hP)) hY
  have hG := G18a_add hT1 (G18a_mul (G18a_c 64 _ (by norm_num) hT1) hW)
    (G18a_c 1 _ (by norm_num) hT1)
  have h8 := G18a_mul (G18a_mul (G18a_c 8 _ (by norm_num) hT1) (sz_D P hP)) hY
  have h3 := G18a_add hT1 (G18a_mul (G18a_c 3 _ (by norm_num) hT1) hY)
    (G18a_c 1 _ (by norm_num) hT1)
  have h10 := G18a_add hT1 (G18a_mul (G18a_c 10 _ (by norm_num) hT1) hY)
    (G18a_c 1 _ (by norm_num) hT1)
  have hK := G18a_mul (G18a_mul (G18a_mul h3 h3) h10) (G18a_c 544 _ (by norm_num) hT1)
  have h := G18a_mul hG (G18a_mul h8 (G18a_pow hK (2 * RR P)))
  have e : (((Gn P + 1) * (8 * P.D * P.Y * Kst P ^ (2 * RR P)) : ℕ) : ℝ) =
      (64 * (2 ^ 18 * (RR P : ℝ) * (P.D : ℝ) * (P.Y : ℝ)) + 1) * (8 * (P.D : ℝ) * (P.Y : ℝ) *
        ((3 * (P.Y : ℝ) + 1) * (3 * (P.Y : ℝ) + 1) * (10 * (P.Y : ℝ) + 1) * 544) ^
          (2 * RR P)) := by
    have hg := Gn_cast P hP
    rw [W_real] at hg
    unfold Kst
    push_cast
    rw [hg]
  rw [e]
  refine sz_final h ?_ (by linarith)
  have hk : (1 : ℝ) ≤ P.k := by exact_mod_cast hP.hk
  have hJ0 : (0 : ℝ) ≤ JJ P := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ RR P := Nat.cast_nonneg _
  have h2k : (0 : ℝ) ≤ 2 ^ P.k := by positivity
  unfold Abig
  push_cast
  nlinarith [mul_nonneg h2k (add_nonneg hJ0 hR0), mul_nonneg (by linarith : (0 : ℝ) ≤ P.k - 1)
    (add_nonneg hJ0 hR0)]

theorem size_Wt (hP : HypR P) (hJT : (JJ P : ℝ) + 1 ≤ Real.exp (1 * Tsz P)) :
    WtB P ≤ Real.exp (Abig P * ((JJ P : ℝ) + (RR P : ℝ) + 1) * Tsz P) := by
  have hT1 : 1 ≤ Tsz P := by linarith [Tsz_ge P hP]
  have sJ : Sz (Tsz P) ((JJ P : ℝ) + 1) 1 := ⟨by positivity, zero_le_one, hJT⟩
  have hp1 := G18a_pow sJ (JJ P + 1)
  have hfac : ((Nat.factorial (JJ P + 1) : ℕ) : ℝ) ≤ ((JJ P : ℝ) + 1) ^ (JJ P + 1) := by
    have := Nat.factorial_le_pow (JJ P + 1)
    exact_mod_cast this
  have hf : Sz (Tsz P) ((Nat.factorial (JJ P + 1) : ℕ) : ℝ) (((JJ P + 1 : ℕ) : ℝ) * 1) :=
    ⟨Nat.cast_nonneg _, hp1.2.1, hfac.trans hp1.2.2⟩
  have h := G18a_mul (G18a_mul (G18a_pow hf P.k)
    (G18a_pow (G18a_c 30 _ (by norm_num) hT1) (P.k * (JJ P + 1))))
    (G18a_pow (G18a_pow (G18a_c 30 _ (by norm_num) hT1) P.k) (2 * RR P))
  unfold WtB
  refine sz_final h ?_ (by linarith)
  have hk : (1 : ℝ) ≤ P.k := by exact_mod_cast hP.hk
  have hJ0 : (0 : ℝ) ≤ JJ P := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ RR P := Nat.cast_nonneg _
  have h2k : (0 : ℝ) ≤ 2 ^ P.k := by positivity
  have hk0 : (0 : ℝ) ≤ P.k := by linarith
  unfold Abig
  push_cast
  nlinarith [mul_nonneg h2k (add_nonneg hJ0 hR0), mul_nonneg hk0 hJ0, mul_nonneg hk0 hR0]

theorem size_XB (hP : HypR P) :
    XB P ≤ Real.exp (Abig P * ((JJ P : ℝ) + (RR P : ℝ) + 1) * Tsz P) := by
  have hT1 : 1 ≤ Tsz P := by linarith [Tsz_ge P hP]
  have hY := sz_Y P hP
  have hW := G18a_mul (G18a_mul (G18a_mul (G18a_c (2 ^ 18) _ (by norm_num) hT1) (sz_R P hP))
    (sz_D P hP)) hY
  have h8 := G18a_mul (G18a_mul (G18a_c 8 _ (by norm_num) hT1) (sz_D P hP)) hY
  have hYm1 := G18a_add hT1 (sz_Ymax P) (G18a_c 1 _ (by norm_num) hT1)
  have hTB1 := G18a_add hT1 (G18a_mul h8 hY)
    (G18a_mul (G18a_mul (G18a_c (2 ^ P.k) _ (by positivity) hT1) (G18a_pow h8 2))
      (G18a_pow hYm1 3))
  have hTB2 := G18a_add hT1 (G18a_mul h8 hY) (G18a_mul h8 (G18a_pow hYm1 2))
  have hin := G18a_mul (G18a_c 2 _ (by norm_num) hT1)
    (G18a_add hT1 (G18a_c 1 _ (by norm_num) hT1) (G18a_mul hTB1
      (G18a_mul (G18a_c 2 _ (by norm_num) hT1)
        (G18a_add hT1 (G18a_mul (G18a_c 512 _ (by norm_num) hT1) hTB2)
          (G18a_c 4 _ (by norm_num) hT1)))))
  have hW1 := G18a_mul (G18a_c 10000 _ (by norm_num) hT1)
    (G18a_add hT1 hW (G18a_c 1 _ (by norm_num) hT1))
  have hRR : 0 ≤ 2 * (RR P : ℝ) + 1 := by positivity
  have h := G18a_mul (G18a_c (2 * (RR P : ℝ) + 1) _ hRR hT1) (G18a_add hT1 hW1 hin)
  have e : XB P = (2 * (RR P : ℝ) + 1) *
      (10000 * ((2 ^ 18 * (RR P : ℝ) * (P.D : ℝ) * (P.Y : ℝ)) + 1) + 2 * (1 + TB1 P *
        (2 * (512 * TB2 P + 4)))) := by
    unfold XB; rw [W_real]
  rw [e]
  unfold TB1 TB2
  refine sz_final h ?_ (by linarith)
  have hk : (1 : ℝ) ≤ P.k := by exact_mod_cast hP.hk
  have hJ0 : (0 : ℝ) ≤ JJ P := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ RR P := Nat.cast_nonneg _
  have h2k : (0 : ℝ) ≤ 2 ^ P.k := by positivity
  unfold Abig
  push_cast
  nlinarith [mul_nonneg h2k (add_nonneg hJ0 hR0), mul_nonneg (by linarith : (0 : ℝ) ≤ P.k - 1)
    (add_nonneg hJ0 hR0)]

/-! ## M2-M3. Main assembly with uniform `τ(|N|)^3` absorption -/

set_option maxHeartbeats 4000000 in
theorem main_defR (θ₂ ι ϱ δ : ℝ) (k : ℕ) (E : ℝ)
    (hθ0 : 0 < θ₂) (_hθ1 : θ₂ < 1 / 2) (hι : 0 < ι) (hϱι : θ₂ + ι < ϱ) (hϱ1 : ϱ < 1 - θ₂)
    (hδ0 : 0 < δ) (_hk : 1 ≤ k) (hE : 0 < E) :
    ∃ C : ℝ, 0 < C ∧ ∃ L₁ : ℝ, ∀ P : PrmR, P.θ₂ = θ₂ → P.ι = ι → P.ϱ = ϱ → P.δ = δ →
      P.k = k → HypR P → L₁ ≤ Lg P →
      ‖T_R P / (((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) : ℂ) - avgM P‖ ≤
        C * (Lg P) ^ (-(2 * (RR P : ℝ)) * E) := by
  obtain ⟨C₀, hC₀, hcell⟩ := cell_count_bound
  set c₀ : ℝ := δ / 64 with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  obtain ⟨Cd, hCd, hdiv⟩ := KcShiftReg.divisor_bound_rpow (ε := c₀ / 3) (by positivity)
  set C₁ : ℝ := C₀ * Cd ^ 3 with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  set σ : ℝ := (1 + ϱ + θ₂) / 2 with hσ
  set A : ℝ := 2 ^ k + 300000 * (k : ℝ) with hA
  have hϱ1' : ϱ < 1 := by linarith
  have hev : ∀ᶠ u : ℝ in Filter.atTop, Real.exp 20 ≤ u ∧ 30 ≤ u ∧
      (4 / θ₂) * u ^ (θ₂ / 2) ≤ u ^ θ₂ ∧
      (6 * (k : ℝ) * A) * u ^ (ϱ + θ₂) ≤ u ^ σ ∧
      (64 / c₀) * u ^ σ ≤ u ^ (1 : ℝ) ∧
      (32 / c₀ * (2 * E * (2 / (1 - ϱ)))) * u ^ (ϱ + (1 - ϱ) / 2) ≤ u ^ (1 : ℝ) ∧
      32 / c₀ * Real.log (15 + 9 * C₁) ≤ u ∧
      2 * u ^ θ₂ ≤ u ^ (1 : ℝ) :=
    (Filter.eventually_ge_atTop _).and ((Filter.eventually_ge_atTop _).and
      ((ev_rpow _ _ _ (by linarith)).and ((ev_rpow _ _ _ (by linarith)).and
        ((ev_rpow _ _ _ (by linarith)).and ((ev_rpow _ _ _ (by linarith)).and
          ((Filter.eventually_ge_atTop _).and (ev_rpow _ _ _ (by linarith))))))))
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨1, one_pos, L₀, ?_⟩
  intro P hθ hιP hϱ hPδ hPk hP hLP
  obtain ⟨g1, g30, g2, g3, g4, g5, g6, g7⟩ := hL₀ (Lg P) hLP
  set u := Lg P with hu
  rw [Real.rpow_one] at g4 g5 g7
  have hu1 : 1 < u := Lg_pos P hP
  have hu0 : 0 < u := by linarith
  have hxpos : (0 : ℝ) < P.x := by linarith [hP.hx]
  have hx1 : (1 : ℝ) ≤ P.x := by linarith [hP.hx]
  have hxu : Real.exp u = P.x := by rw [hu]; exact Real.exp_log hxpos
  have h40 : 40 ≤ P.lam 1 := by
    have hl : 20 ≤ Real.log u := by
      rw [Real.le_log_iff_exp_le hu0]; exact g1
    have := hP.hlam1
    change 4 * Real.log u ≤ P.lam 1 at this
    linarith
  have hk5 : Real.exp (2 * P.lam P.k) ≤ 5 * P.x := by
    have h1 : 2 * P.lam P.k ≤ 2 * u ^ P.θ₂ := by
      have := hP.hlamk; change P.lam P.k ≤ u ^ P.θ₂ at this; linarith
    rw [hθ] at h1
    calc Real.exp (2 * P.lam P.k) ≤ Real.exp u := Real.exp_le_exp.mpr (h1.trans g7)
      _ = P.x := hxu
      _ ≤ 5 * P.x := by linarith
  have hV := Vp_lower P hP h40 g30 hk5
  have hsig : sig P = σ := by unfold sig; rw [hϱ, hθ]
  have hAb : Abig P = A := by unfold Abig; rw [hPk]
  have hbig : 6 * (P.k : ℝ) * Abig P * u ^ (P.ϱ + P.θ₂) ≤ u ^ (sig P) := by
    rw [hsig, hAb, hPk, hϱ, hθ]; exact g3
  have hLam := exp_le_Lam P hP hbig
  have hJT : (JJ P : ℝ) + 1 ≤ Real.exp (1 * Tsz P) := by
    have hJ := JJ_le P hP
    have hι1 : P.ι ≤ 1 := by linarith [hP.hθ0, hP.hϱι, hP.hϱ1]
    have hJu : (JJ P : ℝ) ≤ u := hJ.trans (by
      have := Real.rpow_le_rpow_of_exponent_le hu1.le hι1
      rwa [Real.rpow_one] at this)
    have hJ1 : 0 < (JJ P : ℝ) + 1 := by positivity
    have hlog := Real.log_le_rpow_div hJ1.le (by linarith : (0 : ℝ) < θ₂ / 2)
    have h2u : (JJ P : ℝ) + 1 ≤ 2 * u := by linarith
    have hp : ((JJ P : ℝ) + 1) ^ (θ₂ / 2) ≤ (2 * u) ^ (θ₂ / 2) :=
      Real.rpow_le_rpow hJ1.le h2u (by linarith)
    have h2 : (2 * u) ^ (θ₂ / 2) ≤ 2 * u ^ (θ₂ / 2) := by
      rw [Real.mul_rpow (by norm_num) hu0.le]
      have : (2 : ℝ) ^ (θ₂ / 2) ≤ 2 ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hP.hθ1, hθ])
      rw [Real.rpow_one] at this
      exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hu0.le _)
    have hT : u ^ θ₂ ≤ 1 * Tsz P := by
      have hk1 : (1 : ℝ) ≤ P.k := by exact_mod_cast hP.hk
      have h0 : 0 ≤ u ^ θ₂ := Real.rpow_nonneg hu0.le _
      unfold Tsz
      rw [hθ, ← hu]
      nlinarith
    have hlogJ : Real.log ((JJ P : ℝ) + 1) ≤ 1 * Tsz P := by
      have e : ((JJ P : ℝ) + 1) ^ (θ₂ / 2) / (θ₂ / 2) ≤ (4 / θ₂) * u ^ (θ₂ / 2) := by
        rw [div_le_iff₀ (by linarith)]
        have : (4 / θ₂) * u ^ (θ₂ / 2) * (θ₂ / 2) = 2 * u ^ (θ₂ / 2) := by
          field_simp; ring
        rw [this]
        linarith
      linarith
    calc (JJ P : ℝ) + 1 = Real.exp (Real.log ((JJ P : ℝ) + 1)) := (Real.exp_log hJ1).symm
      _ ≤ Real.exp (1 * Tsz P) := Real.exp_le_exp.mpr hlogJ
  have hW : WtB P ≤ Lam P := (size_Wt P hP hJT).trans hLam
  have hX : XB P ≤ Lam P := (size_XB P hP).trans hLam
  have hNm : NminB P ≤ Lam P := (size_Nmin P hP).trans hLam
  have hG : ((GamNZ P).card : ℝ) ≤ Lam P := by
    have h1 : ((GamNZ P).card : ℝ) ≤
        (((Gn P + 1) * (8 * P.D * P.Y * Kst P ^ (2 * RR P)) : ℕ) : ℝ) := by
      exact_mod_cast card_GamNZ_le P hP
    exact h1.trans ((size_Gam P hP).trans hLam)
  have hSB : ((8 * P.D * P.Y * (4 * P.Y) ^ (2 * RR P) : ℕ) : ℝ) ≤ Lam P :=
    (size_Sg P hP).trans hLam
  have hϱ0 : 0 ≤ ϱ := by linarith
  have hfin := final_core c₀ C₁ E ϱ σ P.x u (RR P : ℝ) hc₀0 hC₁0 hE hϱ0 hϱ1' hxpos
    (by rw [hu]; rfl) hu1.le (by
      have := mul_le_mul_of_nonneg_left g4 hc₀0.le
      have e : c₀ * (64 / c₀ * u ^ σ) = 64 * u ^ σ := by field_simp
      rw [e] at this
      linarith)
    (by
      have := mul_le_mul_of_nonneg_left g5 (by positivity : (0 : ℝ) ≤ c₀ / 32)
      have e : c₀ / 32 * (32 / c₀ * (2 * E * (2 / (1 - ϱ))) * u ^ (ϱ + (1 - ϱ) / 2)) =
          2 * E * (2 / (1 - ϱ)) * u ^ (ϱ + (1 - ϱ) / 2) := by field_simp
      rw [e] at this
      linarith)
    (by
      have := mul_le_mul_of_nonneg_left g6 (by positivity : (0 : ℝ) ≤ c₀ / 32)
      have e : c₀ / 32 * (32 / c₀ * Real.log (15 + 9 * C₁)) = Real.log (15 + 9 * C₁) := by
        field_simp
      rw [e] at this
      linarith)
    (Nat.cast_nonneg _) (by rw [← hϱ]; exact RR_le P hP)
  have hΛe : Lam P = Real.exp (u ^ σ) := by unfold Lam; rw [hsig]
  rw [← hΛe] at hfin
  obtain ⟨hΛN, hΛS, hfin⟩ := hfin
  have hΛ0 : 0 ≤ Lam P := (Real.exp_pos _).le
  have hΛ1 : 1 ≤ Lam P := by rw [hΛe]; exact Real.one_le_exp (Real.rpow_nonneg hu0.le _)
  have hN1 : 1 ≤ ⌈P.x ^ (c₀ / 4)⌉₊ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr
      (Real.rpow_pos_of_pos hxpos _)))
  have hxc : 0 ≤ P.x ^ (-c₀) := Real.rpow_nonneg hxpos.le _
  have hErr0 : 0 ≤ 15 * Lam P / (⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) +
      ((⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₁ * Lam P ^ 5 * P.x ^ (-c₀)) := by
    positivity
  obtain ⟨hApos, hNpos, hAx, hNAB, -⟩ := G11_pos P hP
  set m : ℝ := min (Areal P) (P.N₀ : ℝ) with hm
  have hm0 : 0 < m := lt_min hApos hNpos
  have hmx : P.x ^ δ ≤ m := by rw [← hPδ]; exact le_min hAx hP.hN
  have hS64 : Lam P ≤ m ^ (1 / 64 : ℝ) := by
    have h := rpow_mono_aux hx1 hm0 hmx (1 / 64) (by norm_num)
    have e : δ * (1 / 64) = c₀ := by rw [hc₀]; ring
    rw [e] at h
    exact hΛS.trans h
  have hm8 : m ^ (-1 / 8 : ℝ) ≤ P.x ^ (-2 * c₀) := by
    have h1 : m ^ (-1 / 8 : ℝ) ≤ (P.x ^ δ) ^ (-1 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hxpos _) hmx (by norm_num)
    rw [← Real.rpow_mul hxpos.le] at h1
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le hx1 ?_)
    rw [hc₀]; linarith
  have hτ3_le : ((P.N.natAbs.divisors.card : ℕ) : ℝ) ^ 3 ≤ Cd ^ 3 * P.x ^ c₀ := by
    have hNpos : 1 ≤ P.N.natAbs := Int.natAbs_pos.mpr hP.hN0
    have h1 : (P.N.natAbs.divisors.card : ℝ) ≤ Cd * (P.N.natAbs : ℝ) ^ (c₀ / 3) :=
      hdiv P.N.natAbs hNpos
    have h2 : (P.N.natAbs : ℝ) ^ (c₀ / 3) ≤ P.x ^ (c₀ / 3) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hP.hNx (by positivity)
    have h3 : (P.N.natAbs.divisors.card : ℝ) ≤ Cd * P.x ^ (c₀ / 3) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 hCd.le)
    have hcub := pow_le_pow_left₀ (Nat.cast_nonneg _) h3 3
    rw [mul_pow, ← Real.rpow_natCast (P.x ^ (c₀ / 3)) 3, ← Real.rpow_mul hxpos.le] at hcub
    have hexp : c₀ / 3 * ((3 : ℕ) : ℝ) = c₀ := by push_cast; ring
    rwa [hexp] at hcub
  have hτm : ((P.N.natAbs.divisors.card : ℕ) : ℝ) ^ 3 * m ^ (-1 / 8 : ℝ) ≤
      Cd ^ 3 * P.x ^ (-c₀) := by
    calc ((P.N.natAbs.divisors.card : ℕ) : ℝ) ^ 3 * m ^ (-1 / 8 : ℝ)
        ≤ (Cd ^ 3 * P.x ^ c₀) * P.x ^ (-2 * c₀) :=
          mul_le_mul hτ3_le hm8 (Real.rpow_nonneg hm0.le _) (by positivity)
      _ = Cd ^ 3 * (P.x ^ c₀ * P.x ^ (-2 * c₀)) := by ring
      _ = Cd ^ 3 * P.x ^ (c₀ + (-2 * c₀)) := by rw [← Real.rpow_add hxpos]
      _ = Cd ^ 3 * P.x ^ (-c₀) := by congr 2; ring
  have hNb : |(P.N : ℝ)| ≤ bden P := by
    have e : bden P = Areal P * (P.N₀ : ℝ) := by unfold bden Areal; push_cast; ring
    have hc : ((P.N.natAbs : ℕ) : ℝ) = |(P.N : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [e, ← hc]
    exact hNAB
  have hterm : ∀ γ ∈ GamNZ P, ‖wt P γ‖ *
      |((cnt P (P.N : ℝ) γ : ℕ) : ℝ) / (Areal P * (P.N₀ : ℝ)) -
        6 / Real.pi ^ 2 * ChowlaMT.rho γ *
          (MeasureTheory.volume (Region P (P.N : ℝ) γ ∩ bigBox)).toReal| ≤
      Lam P * (15 * Lam P / (⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) +
        ((⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₁ * Lam P ^ 5 * P.x ^ (-c₀))) := by
    intro γ hγNZ
    have hγ : γ ∈ Gam P := by unfold GamNZ at hγNZ; exact (Finset.mem_filter.mp hγNZ).1
    have hwt : ‖wt P γ‖ ≤ Lam P := (norm_wt_le P hP hV hγ).trans hW
    have hSg : (Sg γ : ℝ) ≤ Lam P := by
      have := Sg_le_walk P hγ
      exact (by exact_mod_cast this : (Sg γ : ℝ) ≤ _).trans hSB
    have hκ := kappa_bounds γ
    have hEE : C₀ * (Sg γ : ℝ) ^ 4 * ((P.N.natAbs.divisors.card : ℕ) : ℝ) ^ 3 *
        m ^ (-1 / 8 : ℝ) ≤ C₁ * Lam P ^ 5 * P.x ^ (-c₀) := by
      have h4 : (Sg γ : ℝ) ^ 4 ≤ Lam P ^ 5 :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hSg 4).trans (pow_le_pow_right₀ hΛ1 (by norm_num))
      calc C₀ * (Sg γ : ℝ) ^ 4 * ((P.N.natAbs.divisors.card : ℕ) : ℝ) ^ 3 * m ^ (-1 / 8 : ℝ)
          = (C₀ * (Sg γ : ℝ) ^ 4) *
              (((P.N.natAbs.divisors.card : ℕ) : ℝ) ^ 3 * m ^ (-1 / 8 : ℝ)) := by ring
        _ ≤ (C₀ * Lam P ^ 5) * (Cd ^ 3 * P.x ^ (-c₀)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h4 hC₀.le) hτm (by positivity) (by positivity)
        _ = C₁ * Lam P ^ 5 * P.x ^ (-c₀) := by rw [hC₁]; ring
    have hgrid := grid_transfer (Xg P γ) (phi P) (Areal P * (P.N₀ : ℝ))
      (6 / Real.pi ^ 2 * ChowlaMT.rho γ)
      (C₀ * (Sg γ : ℝ) ^ 4 * ((P.N.natAbs.divisors.card : ℕ) : ℝ) ^ 3 * m ^ (-1 / 8 : ℝ))
      (mul_pos hApos hNpos) hκ.1 (by positivity)
      (hcell P hP γ hγ (hSg.trans hS64)) (Region P (P.N : ℝ) γ) (Region_measurable P _ γ)
      ⌈P.x ^ (c₀ / 4)⌉₊ hN1
    have hmix := mixed_Region_le P hP (P.N : ℝ) hNb hγ ⌈P.x ^ (c₀ / 4)⌉₊ (hNm.trans hΛN)
    have hcomb := combine_bound (6 / Real.pi ^ 2 * ChowlaMT.rho γ)
      ((mixedCells ⌈P.x ^ (c₀ / 4)⌉₊ (Region P (P.N : ℝ) γ)).card : ℝ) (XB P)
      (C₀ * (Sg γ : ℝ) ^ 4 * ((P.N.natAbs.divisors.card : ℕ) : ℝ) ^ 3 * m ^ (-1 / 8 : ℝ))
      (C₁ * Lam P ^ 5 * P.x ^ (-c₀)) (Lam P)
      ⌈P.x ^ (c₀ / 4)⌉₊ hN1 hκ.1 hκ.2 (Nat.cast_nonneg _) hmix hX (by positivity) hEE
    rw [cnt_eq_inter P hP γ]
    exact mul_le_mul hwt (hgrid.trans hcomb) (abs_nonneg _) hΛ0
  have hzero : ∑ γ ∈ GamNZ P, ‖wt P γ‖ *
      |((cnt P (P.N : ℝ) γ : ℕ) : ℝ) / (Areal P * (P.N₀ : ℝ)) -
        6 / Real.pi ^ 2 * ChowlaMT.rho γ *
          (MeasureTheory.volume (Region P (P.N : ℝ) γ ∩ bigBox)).toReal| =
      ∑ γ ∈ Gam P, ‖wt P γ‖ * |((cnt P (P.N : ℝ) γ : ℕ) : ℝ) / (Areal P * (P.N₀ : ℝ)) -
        6 / Real.pi ^ 2 * ChowlaMT.rho γ *
          (MeasureTheory.volume (Region P (P.N : ℝ) γ ∩ bigBox)).toReal| := by
    unfold GamNZ
    refine Finset.sum_filter_of_ne fun γ _ hne => ⟨?_, ?_⟩
    · intro h0
      apply hne
      rw [h0, norm_zero, zero_mul]
    · by_contra hemp
      apply hne
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hc : cnt P (P.N : ℝ) γ = 0 := by
        rw [cnt_eq_inter P hP γ]
        simp [hemp]
      rw [hc, hemp]
      simp
  refine (error_decomp P hP).trans ?_
  rw [← hzero]
  calc
    _ ≤ ∑ γ ∈ GamNZ P, Lam P * (15 * Lam P / (⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) +
          ((⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₁ * Lam P ^ 5 * P.x ^ (-c₀))) :=
        Finset.sum_le_sum hterm
    _ = ((GamNZ P).card : ℝ) * (Lam P * (15 * Lam P / (⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) +
          ((⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₁ * Lam P ^ 5 * P.x ^ (-c₀)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Lam P * (Lam P * (15 * Lam P / (⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) +
          ((⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₁ * Lam P ^ 5 * P.x ^ (-c₀)))) :=
        mul_le_mul_of_nonneg_right hG (mul_nonneg hΛ0 hErr0)
    _ = Lam P * Lam P * (15 * Lam P / (⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) +
          ((⌈P.x ^ (c₀ / 4)⌉₊ : ℝ) ^ 3 + 1) * (C₁ * Lam P ^ 5 * P.x ^ (-c₀))) := by
        ring
    _ ≤ u ^ (-(2 * (RR P : ℝ)) * E) := hfin
    _ = 1 * u ^ (-(2 * (RR P : ℝ)) * E) := (one_mul _).symm

theorem norm_avgM_le (Ms : ℝ) (_hMs : 0 ≤ Ms)
    (hb : ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ‖M_R P s t₀ r‖ ≤ Ms) :
    ‖avgM P‖ ≤ 15 * Ms := by
  unfold avgM
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hπ : 6 / Real.pi ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [Real.pi_gt_three]
  have h3 := integral_Icc_le (by norm_num : (1 : ℝ) ≤ 16) (K := Ms * 1 * 1) fun s hs => by
    have h2 := integral_Icc_le (by norm_num : (1 : ℝ) ≤ 2) (K := Ms * 1) fun t₀ ht => by
      have h1 := integral_Icc_le (by norm_num : (0 : ℝ) ≤ 1) (K := Ms) fun r hr =>
        hb s hs t₀ ht r hr
      linarith
    linarith
  rw [abs_of_nonneg (by positivity)]
  have h0 : 0 ≤ ‖MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 16))
      (fun s : ℝ => MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 2))
        (fun t₀ : ℝ => MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
          (fun r : ℝ => M_R P s t₀ r)))‖ := norm_nonneg _
  calc 6 / Real.pi ^ 2 * _ ≤ 1 * (Ms * 1 * 1 * (16 - 1)) :=
        mul_le_mul hπ h3 h0 zero_le_one
    _ = 15 * Ms := by ring

end KcShiftReg.TransferR

/-! ## M4. Regular-shift transfer theorem `KcShiftReg.minTransferR` -/

open KcShiftTII KcShiftReg in
theorem KcShiftReg.minTransferR : KcShiftReg.MinTransferRStmt := by
  intro θ θ₂ ζ ι ϱ C E t k hPar η ψ hη hψ
  have hPF := paramHypR_facts hPar
  obtain ⟨hθ0, hθh, hθ₂0, hθ₂h, -, -, -, hι, hϱι, hϱ1, -, -, hF, hk, -, -, -⟩ := hPar
  have hδ0 : 0 < deltaR θ := hPF.2.2.1
  have hδ1 : deltaR θ ≤ 1 / 2 := by linarith [hPF.2.2.2.1]
  have hA0 : 0 < A0R t := by linarith [hPF.2.2.2.2.2.2.2.2.2.2.2.1]
  have hB36 : 36 ≤ B0R θ ι C E t k := hPF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨Cm, hCm, L₁, hmain⟩ := KcShiftReg.TransferR.main_defR θ₂ ι ϱ (deltaR θ) k
    (FparR C E ζ) hθ₂0 hθ₂h hι hϱι hϱ1 hδ0 hk hF
  refine ⟨15 + Cm, by positivity, max 3 (Real.exp L₁), le_max_left _ _, ?_⟩
  intro x hx N hN0 hNθ lam hfam M₁ M₂ Y D hMR h hh Msup hMs0 hbound
  have hx3 : (3 : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hxpos : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hL1 : L₁ ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]
    exact (le_max_right _ _).trans hx
  have hlog1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]
    linarith [Real.exp_one_lt_d9]
  have hll : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hlog1
  have hlam1 : 4 * Real.log (Real.log x) ≤ lam 1 := by
    have := hfam.1
    nlinarith
  obtain ⟨hM1, hM2, hX34, -, hY1, hAY, hD1, -, hDhi⟩ := hMR
  have hNx : (N.natAbs : ℝ) ≤ x := by
    calc (N.natAbs : ℝ) ≤ x ^ θ := hNθ
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x := Real.rpow_one x
  have hNMN : (N.natAbs : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) := by
    calc (N.natAbs : ℝ) ≤ x ^ θ := hNθ
      _ ≤ x ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ ≤ (M₁ : ℝ) * (M₂ : ℝ) := hX34
  set P : KcShiftReg.TransferR.PrmR :=
    ⟨θ₂, ι, ϱ, deltaR θ, A0R t, k, η, ψ, x, N, lam, M₁, M₂, Y, D, h⟩ with hPdef
  have hP : KcShiftReg.TransferR.HypR P :=
    ⟨hθ₂0, hθ₂h, hι, hϱι, hϱ1, hδ0, hδ1, hA0, hk, hη.2.2, hψ.2.2.2.2, hψ.2.2.1, hh, hx3, hN0,
      hNx, hlam1, hfam.2.1, hfam.2.2, hM1, hM2, hNMN, hY1, hAY, hD1, hDhi⟩
  have hT := hmain P rfl rfl rfl rfl rfl hP hL1
  have hMb : ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ‖KcShiftReg.TransferR.M_R P s t₀ r‖ ≤ Msup := hbound
  have hA := KcShiftReg.TransferR.norm_avgM_le P Msup hMs0 hMb
  have hL0 : 0 ≤ Real.log x ^ (-(2 * (Rpar x ϱ : ℝ)) * FparR C E ζ) :=
    Real.rpow_nonneg (by linarith) _
  have key : ‖KcShiftReg.TransferR.T_R P /
        (((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) : ℂ)‖ ≤
      (15 + Cm) * (Msup + Real.log x ^ (-(2 * (Rpar x ϱ : ℝ)) * FparR C E ζ)) := by
    have h1 := norm_sub_norm_le
      (KcShiftReg.TransferR.T_R P / (((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) : ℂ))
      (KcShiftReg.TransferR.avgM P)
    have hT' : ‖KcShiftReg.TransferR.T_R P /
          (((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) : ℂ) -
        KcShiftReg.TransferR.avgM P‖ ≤
        Cm * Real.log x ^ (-(2 * (Rpar x ϱ : ℝ)) * FparR C E ζ) := hT
    nlinarith
  exact key
