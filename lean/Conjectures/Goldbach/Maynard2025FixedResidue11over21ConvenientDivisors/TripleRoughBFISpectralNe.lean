import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleRoughBFISpectralNePart1
namespace Conjectures.Goldbach.Maynard11over21.TripleRoughBFISpectralNe
open Finset Filter Complex MeasureTheory
open Conjectures.Goldbach.Maynard11over21
open Conjectures.Goldbach.Maynard11over21.PolarDoubleH
open Conjectures.Goldbach.Maynard11over21.PointwiseRationalMass
open Conjectures.Goldbach.Maynard11over21.SingleLevelKloosterman
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFICompletion
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFIReduction
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFIExp
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFISlice
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFISpectral
open DistributionSwitch DistributionSwitch.Additive DistributionSwitch.Double
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound Erdos287.ClassicalDI.IntervalMean
open Erdos287.DIBilinear Erdos287.DIAverage Erdos287.DIMellin Erdos287.PairPrimeMoment Erdos287.DoubleHeight
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section
private lemma stageB_ne_item_props {a a' : ℤ} {ε c₁ c₂ x Q K L M E T : ℝ}
    {R_cur H_cur k_e0 k_n0 k_S : ℕ} (ρ_pos g_hi : Bool) {ω : ℝ}
    (C : LargeCtx a a' ε c₁ c₂ x Q K L M E T R_cur H_cur ω)
    {r e0 n0 s : ℝ}
    (hR_lo_x : x ^ r ≤ (R_cur : ℝ)) (hR_hi_x : (R_cur : ℝ) ≤ 16 * (a.natAbs : ℝ) * x ^ r)
    (hE0_lo_x : x ^ e0 ≤ ((2 ^ k_e0 : ℕ) : ℝ)) (hE0_hi_x : ((2 ^ k_e0 : ℕ) : ℝ) ≤ 4 * x ^ e0)
    (hN0_lo_x : x ^ n0 ≤ ((2 ^ k_n0 : ℕ) : ℝ)) (hN0_hi_x : ((2 ^ k_n0 : ℕ) : ℝ) ≤ 2 * x ^ n0)
    (hS0_lo_x : x ^ s ≤ ((2 ^ k_S : ℕ) : ℝ))
    (item : OffLabel × ℕ) (hitem : item ∈ idxNePart E L R_cur k_e0 k_n0 k_S g_hi) :
    let e := Real.log E / Real.log x
    let l := Real.log L / Real.log x
    let b := r + 2 * e - e0
    let r2 := 2 * l - n0 + 2 * (e - e0)
    let G_pol : ℝ := (if g_hi then (2 : ℝ) else 1) * ((2 ^ k_S : ℕ) : ℝ) * ((2 ^ k_n0 : ℕ) : ℝ)
    let L_uv : ℝ := max 1 ((E / ((2 ^ k_e0 : ℕ) : ℝ)) * (L / ((2 ^ k_n0 : ℕ) : ℝ)))
    0 < item.2 ∧ 0 < B_crt item.1.1 item.1.2.1 item.1.2.2.1 ∧
    1 < r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 ∧
    (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2).Coprime item.2 ∧
    (1 / 8 : ℝ) * x ^ b ≤ (B_crt item.1.1 item.1.2.1 item.1.2.2.1 : ℝ) ∧
    (B_crt item.1.1 item.1.2.1 item.1.2.2.1 : ℝ) ≤ 128 * (a.natAbs : ℝ) * x ^ b ∧
    (1 / 256 : ℝ) * x ^ r2 ≤ (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) ∧
    (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) ≤ 16 * x ^ r2 ∧
    x ^ s ≤ (item.2 : ℝ) ∧
    TripleBox G_pol L_uv (tripleOfNe a' ρ_pos item.2 item.1) ∧
    (tripleOfNe a' ρ_pos item.2 item.1).2.1.Coprime (tripleOfNe a' ρ_pos item.2 item.1).2.2 ∧
    r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 * item.2 =
      level (tripleOfNe a' ρ_pos item.2 item.1) := by
  intro e l b r2 G_pol L_uv
  have hx1 := C.x_gt_one
  have hxpos : 0 < x := zero_lt_one.trans hx1
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one C.L1
  have hEpos : 0 < E := lt_of_lt_of_le zero_lt_one C.E1
  set E₀ : ℕ := 2 ^ k_e0
  set N₀ : ℕ := 2 ^ k_n0
  set S₀ : ℕ := 2 ^ k_S
  obtain ⟨hprod, hSdvd, hcop_rS, hghi_eq⟩ := Finset.mem_filter.mp hitem
  obtain ⟨hne_m, hS_m⟩ := Finset.mem_product.mp hprod
  obtain ⟨hval, hne_l, he0_m, hn0_m, _, _⟩ := Finset.mem_filter.mp hne_m
  obtain ⟨hr, he1, he2, hl1_ge2, hl2_ge2, _, _, _⟩ := mem_validLabels_pos C.E1 C.L1 C.hR1 hval
  obtain ⟨hmb, _⟩ := Finset.mem_filter.mp hval
  obtain ⟨hr_m, h2⟩ := Finset.mem_product.mp hmb
  obtain ⟨he1_m, h3⟩ := Finset.mem_product.mp h2
  obtain ⟨he2_m, h4⟩ := Finset.mem_product.mp h3
  obtain ⟨hl1_m, hl2_m⟩ := Finset.mem_product.mp h4
  have hS_pos : 0 < item.2 := Nat.lt_of_lt_of_le (Nat.one_le_pow k_S 2 (by norm_num)) (Finset.mem_Ico.mp hS_m).1
  have hS_lo : x ^ s ≤ (item.2 : ℝ) := hS0_lo_x.trans (by exact_mod_cast (Finset.mem_Ico.mp hS_m).1)
  have hr_lo : (R_cur : ℝ) ≤ (item.1.1 : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hr_m).1.le
  have hr_hi : (item.1.1 : ℝ) ≤ 2 * (R_cur : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hr_m).2
  have he1_lo : E ≤ (item.1.2.1 : ℝ) := (Nat.lt_floor_add_one E).le.trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp he1_m).1).1)
  have he2_lo : E ≤ (item.1.2.2.1 : ℝ) := (Nat.lt_floor_add_one E).le.trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp he2_m).1).1)
  have he1_hi : (item.1.2.1 : ℝ) ≤ 2 * E := (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp he1_m).1).2).trans (Nat.floor_le (by positivity))
  have he2_hi : (item.1.2.2.1 : ℝ) ≤ 2 * E := (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp he2_m).1).2).trans (Nat.floor_le (by positivity))
  have hl1_lo : L ≤ (item.1.2.2.2.1 : ℝ) := (Nat.lt_floor_add_one L).le.trans (by exact_mod_cast (Finset.mem_Ioc.mp hl1_m).1)
  have hl2_lo : L ≤ (item.1.2.2.2.2 : ℝ) := (Nat.lt_floor_add_one L).le.trans (by exact_mod_cast (Finset.mem_Ioc.mp hl2_m).1)
  have hl1_hi : (item.1.2.2.2.1 : ℝ) ≤ 2 * L := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hl1_m).2).trans (Nat.floor_le (by positivity))
  have hl2_hi : (item.1.2.2.2.2 : ℝ) ≤ 2 * L := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hl2_m).2).trans (Nat.floor_le (by positivity))
  have he0_lo' : (E₀ : ℝ) ≤ (e0_crt item.1.2.1 item.1.2.2.1 : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp he0_m).1
  have he0_hi' : (e0_crt item.1.2.1 item.1.2.2.1 : ℝ) ≤ 2 * (E₀ : ℝ) := by
    have := (Finset.mem_Ico.mp he0_m).2; rw [pow_succ'] at this; exact_mod_cast (show e0_crt item.1.2.1 item.1.2.2.1 ≤ 2 * E₀ by omega)
  have hn0_lo' : (N₀ : ℝ) ≤ (n0_crt item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn0_m).1
  have hn0_hi' : (n0_crt item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) ≤ 2 * (N₀ : ℝ) := by
    have := (Finset.mem_Ico.mp hn0_m).2; rw [pow_succ'] at this; exact_mod_cast (show n0_crt item.1.2.2.2.1 item.1.2.2.2.2 ≤ 2 * N₀ by omega)
  have hB_mul : (e0_crt item.1.2.1 item.1.2.2.1 : ℝ) * (B_crt item.1.1 item.1.2.1 item.1.2.2.1 : ℝ) =
      (item.1.1 : ℝ) * (item.1.2.1 : ℝ) * (item.1.2.2.1 : ℝ) := by
    have hnat : e0_crt item.1.2.1 item.1.2.2.1 * B_crt item.1.1 item.1.2.1 item.1.2.2.1 =
        item.1.1 * item.1.2.1 * item.1.2.2.1 := by
      unfold B_crt
      calc _ = item.1.1 * (e0_crt item.1.2.1 item.1.2.2.1 * e1p_crt item.1.2.1 item.1.2.2.1) *
              (e0_crt item.1.2.1 item.1.2.2.1 * e2p_crt item.1.2.1 item.1.2.2.1) := by ring
        _ = _ := by rw [e0_mul_e1p, e0_mul_e2p]
    exact_mod_cast hnat
  have hxb : x ^ b = x ^ r * E ^ 2 / x ^ e0 := by
    dsimp only [b]; rw [Real.rpow_sub hxpos, Real.rpow_add hxpos,
      show x ^ (2 * e) = (x ^ e) ^ 2 by rw [← Real.rpow_natCast (x ^ e) 2, ← Real.rpow_mul hxpos.le]; push_cast; ring,
      rpow_log_div hx1 hEpos]
  have hB_lo : (1 / 8 : ℝ) * x ^ b ≤ (B_crt item.1.1 item.1.2.1 item.1.2.2.1 : ℝ) := by
    rw [hxb]
    have he0_ub : (e0_crt item.1.2.1 item.1.2.2.1 : ℝ) ≤ 8 * x ^ e0 := by linarith only [he0_hi', hE0_hi_x]
    have h1 : x ^ r * E ^ 2 ≤ (B_crt item.1.1 item.1.2.1 item.1.2.2.1 : ℝ) * (8 * x ^ e0) := by
      calc x ^ r * E ^ 2 = x ^ r * E * E := by ring
        _ ≤ (R_cur : ℝ) * E * E := by gcongr
        _ ≤ (item.1.1 : ℝ) * (item.1.2.1 : ℝ) * (item.1.2.2.1 : ℝ) := by gcongr
        _ = (e0_crt item.1.2.1 item.1.2.2.1 : ℝ) * (B_crt item.1.1 item.1.2.1 item.1.2.2.1 : ℝ) := hB_mul.symm
        _ ≤ (8 * x ^ e0) * (B_crt item.1.1 item.1.2.1 item.1.2.2.1 : ℝ) := by gcongr
        _ = (B_crt item.1.1 item.1.2.1 item.1.2.2.1 : ℝ) * (8 * x ^ e0) := by ring
    exact ((div_le_iff₀ (show (0 : ℝ) < 8 * x ^ e0 by positivity)).mpr h1).trans_eq' (by ring)
  have hB_hi : (B_crt item.1.1 item.1.2.1 item.1.2.2.1 : ℝ) ≤ 128 * (a.natAbs : ℝ) * x ^ b := by
    rw [hxb]
    have h1 : (B_crt item.1.1 item.1.2.1 item.1.2.2.1 : ℝ) * x ^ e0 ≤ 128 * (a.natAbs : ℝ) * (x ^ r * E ^ 2) := by
      calc (B_crt item.1.1 item.1.2.1 item.1.2.2.1 : ℝ) * x ^ e0
          ≤ (B_crt item.1.1 item.1.2.1 item.1.2.2.1 : ℝ) * (e0_crt item.1.2.1 item.1.2.2.1 : ℝ) :=
            mul_le_mul_of_nonneg_left (hE0_lo_x.trans he0_lo') (Nat.cast_nonneg _)
        _ = (item.1.1 : ℝ) * (item.1.2.1 : ℝ) * (item.1.2.2.1 : ℝ) := by rw [mul_comm, hB_mul]
        _ ≤ (2 * (R_cur : ℝ)) * (2 * E) * (2 * E) := by gcongr
        _ ≤ (2 * (16 * (a.natAbs : ℝ) * x ^ r)) * (2 * E) * (2 * E) := by gcongr
        _ = 128 * (a.natAbs : ℝ) * (x ^ r * E ^ 2) := by ring
    exact ((le_div_iff₀ (Real.rpow_pos_of_pos hxpos e0)).mpr h1).trans_eq (by ring)
  have hr2_mul : (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) *
      ((n0_crt item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) * (e0_crt item.1.2.1 item.1.2.2.1 : ℝ) ^ 2) =
      (item.1.2.2.2.1 : ℝ) * (item.1.2.2.2.2 : ℝ) * (item.1.2.1 : ℝ) * (item.1.2.2.1 : ℝ) := by
    have hnat : r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 *
        (n0_crt item.1.2.2.2.1 item.1.2.2.2.2 * (e0_crt item.1.2.1 item.1.2.2.1) ^ 2) =
        item.1.2.2.2.1 * item.1.2.2.2.2 * item.1.2.1 * item.1.2.2.1 := by
      unfold r2_crt
      calc _ = (n0_crt item.1.2.2.2.1 item.1.2.2.2.2 * l1p_crt item.1.2.2.2.1 item.1.2.2.2.2) *
              (n0_crt item.1.2.2.2.1 item.1.2.2.2.2 * l2p_crt item.1.2.2.2.1 item.1.2.2.2.2) *
              (e0_crt item.1.2.1 item.1.2.2.1 * e1p_crt item.1.2.1 item.1.2.2.1) *
              (e0_crt item.1.2.1 item.1.2.2.1 * e2p_crt item.1.2.1 item.1.2.2.1) := by ring
        _ = _ := by rw [n0_mul_l1p, n0_mul_l2p, e0_mul_e1p, e0_mul_e2p]
    exact_mod_cast hnat
  have hxr2 : x ^ r2 = (L ^ 2 / x ^ n0) * (E / x ^ e0) ^ 2 := by
    dsimp only [r2]; rw [Real.rpow_add hxpos, Real.rpow_sub hxpos,
      show x ^ (2 * l) = (x ^ l) ^ 2 by rw [← Real.rpow_natCast (x ^ l) 2, ← Real.rpow_mul hxpos.le]; push_cast; ring,
      show x ^ (2 * (e - e0)) = (x ^ (e - e0)) ^ 2 by rw [← Real.rpow_natCast (x ^ (e - e0)) 2, ← Real.rpow_mul hxpos.le]; push_cast; ring,
      Real.rpow_sub hxpos, rpow_log_div hx1 hLpos, rpow_log_div hx1 hEpos]
  have hr2_lo : (1 / 256 : ℝ) * x ^ r2 ≤ (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) := by
    rw [hxr2]
    have hn0_ub : (n0_crt item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) ≤ 4 * x ^ n0 := by linarith only [hn0_hi', hN0_hi_x]
    have he0_ub : (e0_crt item.1.2.1 item.1.2.2.1 : ℝ) ≤ 8 * x ^ e0 := by linarith only [he0_hi', hE0_hi_x]
    have h1 : L ^ 2 * E ^ 2 ≤ (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) *
        ((4 * x ^ n0) * (8 * x ^ e0) ^ 2) := by
      calc L ^ 2 * E ^ 2 = L * L * E * E := by ring
        _ ≤ (item.1.2.2.2.1 : ℝ) * (item.1.2.2.2.2 : ℝ) * (item.1.2.1 : ℝ) * (item.1.2.2.1 : ℝ) := by gcongr
        _ = (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) *
              ((n0_crt item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) * (e0_crt item.1.2.1 item.1.2.2.1 : ℝ) ^ 2) := hr2_mul.symm
        _ ≤ (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) *
              ((4 * x ^ n0) * (8 * x ^ e0) ^ 2) := by gcongr
    have h2' := (div_le_iff₀ (show (0 : ℝ) < (4 * x ^ n0) * (8 * x ^ e0) ^ 2 by positivity)).mpr h1
    refine le_trans ?_ h2'
    rw [div_pow]; exact le_of_eq (by field_simp [(Real.rpow_pos_of_pos hxpos n0).ne', (Real.rpow_pos_of_pos hxpos e0).ne']; ring)
  have hr2_hi : (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) ≤ 16 * x ^ r2 := by
    rw [hxr2]
    have h1 : (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) * (x ^ n0 * (x ^ e0) ^ 2) ≤ 16 * L ^ 2 * E ^ 2 := by
      calc _ ≤ (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) *
              ((n0_crt item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) * (e0_crt item.1.2.1 item.1.2.2.1 : ℝ) ^ 2) := by
            gcongr; exact hN0_lo_x.trans hn0_lo'; exact hE0_lo_x.trans he0_lo'
        _ = (item.1.2.2.2.1 : ℝ) * (item.1.2.2.2.2 : ℝ) * (item.1.2.1 : ℝ) * (item.1.2.2.1 : ℝ) := hr2_mul
        _ ≤ (2 * L) * (2 * L) * (2 * E) * (2 * E) := by gcongr
        _ = 16 * L ^ 2 * E ^ 2 := by ring
    have h2' := (le_div_iff₀ (show (0 : ℝ) < x ^ n0 * (x ^ e0) ^ 2 by positivity)).mpr h1
    refine h2'.trans ?_
    rw [div_pow]; exact le_of_eq (by field_simp [(Real.rpow_pos_of_pos hxpos n0).ne', (Real.rpow_pos_of_pos hxpos e0).ne'])

  have hmem_S : item.1 ∈ idxNe E L R_cur k_e0 k_n0 item.2 :=
    Finset.mem_filter.mpr ⟨hval, hne_l, he0_m, hn0_m, hSdvd, hcop_rS⟩
  obtain ⟨htb0, hcop_t, hlev_t⟩ := tripleOfNe_props (a := a') ρ_pos C.E1 C.L1 C.hR1 hS_pos hmem_S
  have htb : TripleBox G_pol L_uv (tripleOfNe a' ρ_pos item.2 item.1) := by
    have hS_loN : S₀ ≤ item.2 := (Finset.mem_Ico.mp hS_m).1
    have hS_hiN : item.2 < 2 * S₀ := by have := (Finset.mem_Ico.mp hS_m).2; rw [pow_succ'] at this; exact this
    have hn0_loN : N₀ ≤ n0_crt item.1.2.2.2.1 item.1.2.2.2.2 := (Finset.mem_Ico.mp hn0_m).1
    have hn0_hiN : n0_crt item.1.2.2.2.1 item.1.2.2.2.2 < 2 * N₀ := by have := (Finset.mem_Ico.mp hn0_m).2; rw [pow_succ'] at this; exact this
    have hgp1 : G_pol ≤ ((tripleOfNe a' ρ_pos item.2 item.1).1 : ℝ) := by
      dsimp only [G_pol, tripleOfNe]; cases g_hi
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Nat.cast_mul]
        exact mul_le_mul (by exact_mod_cast hS_loN) (by exact_mod_cast hn0_loN) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      · simp only [↓reduceIte, Nat.cast_mul]
        have hge : 2 * S₀ * N₀ ≤ item.2 * n0_crt item.1.2.2.2.1 item.1.2.2.2.2 := of_decide_eq_true hghi_eq
        exact_mod_cast hge
    have hgp2 : ((tripleOfNe a' ρ_pos item.2 item.1).1 : ℝ) ≤ 2 * G_pol := by
      dsimp only [G_pol, tripleOfNe]; cases g_hi
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Nat.cast_mul]
        have hlt : item.2 * n0_crt item.1.2.2.2.1 item.1.2.2.2.2 < 2 * S₀ * N₀ :=
          lt_of_not_ge (of_decide_eq_false hghi_eq)
        have hle : item.2 * n0_crt item.1.2.2.2.1 item.1.2.2.2.2 ≤ 2 * S₀ * N₀ := hlt.le
        have hcast : (item.2 : ℝ) * (n0_crt item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) ≤ 2 * (S₀ : ℝ) * (N₀ : ℝ) := by
          exact_mod_cast hle
        linarith only [hcast]
      · simp only [↓reduceIte, Nat.cast_mul]
        have hle : item.2 * n0_crt item.1.2.2.2.1 item.1.2.2.2.2 ≤ 4 * S₀ * N₀ := by
          calc item.2 * n0_crt item.1.2.2.2.1 item.1.2.2.2.2 ≤ (2 * S₀) * (2 * N₀) := Nat.mul_le_mul hS_hiN.le hn0_hiN.le
            _ = 4 * S₀ * N₀ := by ring
        have hcast : (item.2 : ℝ) * (n0_crt item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) ≤ 4 * (S₀ : ℝ) * (N₀ : ℝ) := by
          exact_mod_cast hle
        linarith only [hcast]
    exact ⟨hgp1, hgp2, htb0.u₁, htb0.u₂, htb0.v₁, htb0.v₂⟩
  exact ⟨hS_pos, B_crt_pos hr he1 he2, one_lt_r2_crt he1 he2 hl1_ge2 (by omega), hcop_rS,
    hB_lo, hB_hi, hr2_lo, hr2_hi, hS_lo, htb, hcop_t, hlev_t⟩




private lemma stageB_ne_common_setup {a a' : ℤ} {ε c₁ c₂ x Q K L M E T : ℝ}
    {R_cur H_cur k_e0 k_n0 k_S k_l j_m : ℕ} (σ_pos ρ_pos g_hi : Bool) {ω : ℝ}
    (C : LargeCtx a a' ε c₁ c₂ x Q K L M E T R_cur H_cur ω)
    (hkl : k_l ≤ Nat.log 2 ⌊40 * (R_cur : ℝ) * E ^ 2 / ((2 ^ k_e0 : ℕ) : ℝ) * L * x ^ (ε / 2000)⌋₊ + 1)
    {r e0 n0 s pm p : ℝ}
    (hr_hi : r ≤ Real.log K / Real.log x + Real.log L / Real.log x - Real.log Q / Real.log x - Real.log E / Real.log x)
    (hR_lo_x : x ^ r ≤ (R_cur : ℝ)) (hR_hi_x : (R_cur : ℝ) ≤ 16 * (a.natAbs : ℝ) * x ^ r)
    (he0_nn : 0 ≤ e0) (he0_hi : e0 ≤ Real.log E / Real.log x)
    (hE0_lo_x : x ^ e0 ≤ ((2 ^ k_e0 : ℕ) : ℝ)) (hE0_hi_x : ((2 ^ k_e0 : ℕ) : ℝ) ≤ 4 * x ^ e0)
    (hn0_nn : 0 ≤ n0) (hre0n0 : r + e0 + n0 ≤ Real.log L / Real.log x)
    (hN0_lo_x : x ^ n0 ≤ ((2 ^ k_n0 : ℕ) : ℝ)) (hN0_hi_x : ((2 ^ k_n0 : ℕ) : ℝ) ≤ 2 * x ^ n0)
    (hs_nn : 0 ≤ s) (hS0_lo_x : x ^ s ≤ ((2 ^ k_S : ℕ) : ℝ))
    (hpm_nn : 0 ≤ pm) (hpm_hi : pm ≤ Real.log (64 * (a.natAbs : ℝ) * (H_cur : ℝ)) / Real.log x + (Real.log E / Real.log x - e0) + (Real.log L / Real.log x - n0))
    (hPm_lo_x : (3 / 4 : ℝ) * x ^ pm ≤ mScale j_m) (hPm_hi_x : mScale j_m ≤ x ^ pm)
    (hp_nn : 0 ≤ p) (hp_hi : p ≤ (r + 2 * (Real.log E / Real.log x) - e0) + Real.log L / Real.log x + ε / 1000)
    (hPl_eq : x ^ p = lScale k_l) :
    let Idx := idxNePart E L R_cur k_e0 k_n0 k_S g_hi
    let k := Real.log K / Real.log x
    let l := Real.log L / Real.log x
    let e := Real.log E / Real.log x
    let b := r + 2 * e - e0
    let r2 := 2 * l - n0 + 2 * (e - e0)
    let mlev := r2 + s
    let Y_exp := (k + l) + r2 / 2 - (p + pm) / 2
    let C_scale := 4 * (K * L) * x ^ (r2 / 2)
    let M_lev := (1 / 256 : ℝ) * x ^ mlev
    let E_A := 128 * T ^ 3 * x ^ (r2 + p)
    (∀ item ∈ Idx, 100 * Real.exp 6 ≤ spectralHeight (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2)
      item.2 ((K * L) / (item.2 : ℝ)) (lScale k_l) ((a'.natAbs : ℝ) * mScale j_m)) ∧
    (∀ item ∈ Idx, spectralHeight (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2)
      item.2 ((K * L) / (item.2 : ℝ)) (lScale k_l) ((a'.natAbs : ℝ) * mScale j_m) ≤ x ^ Y_exp) ∧
    Y_exp ≤ 10 ∧
    (∀ item ∈ Idx, M_lev ≤ ((r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 * item.2 : ℕ) : ℝ)) ∧
    (∀ item ∈ Idx, Real.sqrt (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) *
      (item.2 : ℝ) * ((K * L) / (item.2 : ℝ)) ≤ C_scale) ∧
    (∀ item ∈ Idx, (1 / (32768 * (a.natAbs : ℝ))) * x ^ (mlev - b) ≤
      ((r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 * item.2 : ℕ) : ℝ) /
        (B_crt item.1.1 item.1.2.1 item.1.2.2.1 : ℝ)) ∧
    (∀ y ∈ Set.Icc ((1 : ℝ) / 10) 10,
      (∑ item ∈ Idx, ∑ m ∈ DIMellin.frequencyWindow (lScale k_l),
        ‖Additive.phase ((if σ_pos then (m : ℝ) else -(m : ℝ)) *
          (((mu_crt item.1.1 item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) /
              (B_crt item.1.1 item.1.2.1 item.1.2.2.1 : ℝ)) -
            K * y / ((B_crt item.1.1 item.1.2.1 item.1.2.2.1 : ℝ) * (K * L))))‖ ^ 2) ≤ E_A) ∧
    (∀ y ∈ Set.Icc ((1 : ℝ) / 10) 10, ∀ τ : ℝ,
      (∑ item ∈ Idx.attach,
        IntervalMean.surfaceMass
          (Nat.mul_pos (zero_lt_one.trans (stageB_ne_item_props ρ_pos g_hi C hR_lo_x hR_hi_x hE0_lo_x hE0_hi_x hN0_lo_x hN0_hi_x hS0_lo_x item.val item.property).2.2.1)
            (stageB_ne_item_props ρ_pos g_hi C hR_lo_x hR_hi_x hE0_lo_x hE0_hi_x hN0_lo_x hN0_hi_x hS0_lo_x item.val item.property).1)
          (((r2_crt item.val.1.2.1 item.val.1.2.2.1 item.val.1.2.2.2.1 item.val.1.2.2.2.2 * item.val.2 : ℕ) : ℝ) /
            (B_crt item.val.1.1 item.val.1.2.1 item.val.1.2.2.1 : ℝ))
          (natCarrier (DIMellin.frequencyWindow (lScale k_l)))
          (fun n => if (σ_pos == ρ_pos)
            then natCoefficient (fun m =>
              Additive.phase ((if σ_pos then (m : ℝ) else -(m : ℝ)) *
                (((mu_crt item.val.1.1 item.val.1.2.1 item.val.1.2.2.1 item.val.1.2.2.2.1 item.val.1.2.2.2.2 : ℝ) /
                    (B_crt item.val.1.1 item.val.1.2.1 item.val.1.2.2.1 : ℝ)) -
                  K * y / ((B_crt item.val.1.1 item.val.1.2.1 item.val.1.2.2.1 : ℝ) * (K * L)))) *
              geometricMellinPhase (τ / 2) ((m : ℝ) / lScale k_l)) n
            else star (natCoefficient (fun m =>
              Additive.phase ((if σ_pos then (m : ℝ) else -(m : ℝ)) *
                (((mu_crt item.val.1.1 item.val.1.2.1 item.val.1.2.2.1 item.val.1.2.2.2.1 item.val.1.2.2.2.2 : ℝ) /
                    (B_crt item.val.1.1 item.val.1.2.1 item.val.1.2.2.1 : ℝ)) -
                  K * y / ((B_crt item.val.1.1 item.val.1.2.1 item.val.1.2.2.1 : ℝ) * (K * L)))) *
              geometricMellinPhase (τ / 2) ((m : ℝ) / lScale k_l)) n))
          (natCarrier_nonzero _ (fun _ hm => frequencyWindow_pos hm))) ≤
        (1 + |τ|) ^ 2 * (64 * neLConst * T ^ 5 * (1 + Real.log x) ^ 2 * x ^ (r2 + p + 2 * ε / 1000))) := by
  intro Idx k l e b r2 mlev Y_exp C_scale M_lev E_A
  have hx1 := C.x_gt_one
  have hxpos : 0 < x := zero_lt_one.trans hx1
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one C.K1
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one C.L1
  have hEpos : 0 < E := lt_of_lt_of_le zero_lt_one C.E1
  have ha_pos : 0 < a.natAbs := Int.natAbs_pos.mpr C.ha
  have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast ha_pos
  have ha'1 : (1 : ℝ) ≤ (a'.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr C.ha'
  have ha'_le : (a'.natAbs : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast C.ha'_le
  set P_l : ℝ := lScale k_l
  set P_m : ℝ := mScale j_m
  have hPl1 : 1 ≤ P_l := one_le_lScale k_l
  have hPl_pos : 0 < P_l := lt_of_lt_of_le zero_lt_one hPl1
  have hPm_pos : 0 < P_m := mScale_pos j_m
  have R := C.toLogRegime
  have hY_lo_exp := logRegime_Y_lo_ne R hr_hi he0_hi hpm_hi hp_hi
  have hstruct := logRegime_B_ne_struct R he0_nn he0_hi hn0_nn hre0n0 hs_nn hpm_hi hp_hi
  have hitem_props := fun item hitem =>
    stageB_ne_item_props ρ_pos g_hi C hR_lo_x hR_hi_x hE0_lo_x hE0_hi_x hN0_lo_x hN0_hi_x hS0_lo_x item hitem
  have hKL_eq : K * L = x ^ (k + l) := by
    rw [Real.rpow_add hxpos, rpow_log_div hx1 hKpos, rpow_log_div hx1 hLpos]
  have hY_lo_all : ∀ item ∈ Idx, 100 * Real.exp 6 ≤
      spectralHeight (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2) item.2 ((K * L) / (item.2 : ℝ)) P_l ((a'.natAbs : ℝ) * P_m) := by
    intro item hitem
    obtain ⟨hS_p, _, _, _, _, _, hr2_lo, _, _, _, _, _⟩ := hitem_props item hitem
    have hSR : (0 : ℝ) < (item.2 : ℝ) := by exact_mod_cast hS_p
    unfold spectralHeight; rw [mul_assoc, mul_div_cancel₀ _ hSR.ne']
    have hsq_r2 : (1 / 16 : ℝ) * x ^ (r2 / 2) ≤ Real.sqrt (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) := by
      have h1 := Real.sqrt_le_sqrt hr2_lo
      rw [Real.sqrt_mul (by norm_num),
        show Real.sqrt (1 / 256 : ℝ) = 1 / 16 by rw [show (1 / 256 : ℝ) = (1 / 16) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        Real.sqrt_eq_rpow (x ^ r2), ← Real.rpow_mul hxpos.le, show r2 * (1 / 2 : ℝ) = r2 / 2 by ring] at h1
      exact h1
    have hsq_pq : Real.sqrt (P_l * ((a'.natAbs : ℝ) * P_m)) ≤ Real.sqrt (a.natAbs : ℝ) * x ^ ((p + pm) / 2) := by
      calc Real.sqrt (P_l * ((a'.natAbs : ℝ) * P_m))
          ≤ Real.sqrt (x ^ p * ((a.natAbs : ℝ) * x ^ pm)) := by gcongr; rw [hPl_eq]
        _ = Real.sqrt ((a.natAbs : ℝ) * x ^ (p + pm)) := by rw [Real.rpow_add hxpos]; congr 1; ring
        _ = Real.sqrt (a.natAbs : ℝ) * x ^ ((p + pm) / 2) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_eq_rpow (x ^ (p + pm)), ← Real.rpow_mul hxpos.le,
              show (p + pm) * (1 / 2 : ℝ) = (p + pm) / 2 by ring]
    have hY_ge : x ^ Y_exp / (64 * Real.pi * Real.sqrt (a.natAbs : ℝ)) ≤
        Real.sqrt (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) * (K * L) /
          (4 * Real.pi * Real.sqrt (P_l * ((a'.natAbs : ℝ) * P_m))) := by
      calc x ^ Y_exp / (64 * Real.pi * Real.sqrt (a.natAbs : ℝ))
          = ((1 / 16 : ℝ) * x ^ (r2 / 2) * x ^ (k + l)) / (4 * Real.pi * (Real.sqrt (a.natAbs : ℝ) * x ^ ((p + pm) / 2))) := by
            dsimp only [Y_exp]; rw [Real.rpow_sub hxpos, Real.rpow_add hxpos (k + l) (r2 / 2)]
            field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr (show (0 : ℝ) < (a.natAbs : ℝ) by positivity)).ne',
              (Real.rpow_pos_of_pos hxpos ((p + pm) / 2)).ne']
            ring
        _ ≤ _ := by
            rw [hKL_eq]; exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hsq_r2 (by positivity))
              (by positivity) (mul_le_mul_of_nonneg_left hsq_pq (by positivity))
    refine le_trans ?_ hY_ge
    rw [le_div_iff₀ (by positivity)]
    calc (100 * Real.exp 6) * (64 * Real.pi * Real.sqrt (a.natAbs : ℝ))
        = 64 * Real.pi * Real.sqrt (a.natAbs : ℝ) * (100 * Real.exp 6) := by ring
      _ ≤ x ^ ((2 : ℝ) / 5) := C.hx_Y
      _ ≤ x ^ Y_exp := Real.rpow_le_rpow_of_exponent_le hx1.le hY_lo_exp
  have hY_le_xY : ∀ item ∈ Idx, spectralHeight (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2)
      item.2 ((K * L) / (item.2 : ℝ)) P_l ((a'.natAbs : ℝ) * P_m) ≤ x ^ Y_exp := by
    intro item hitem
    obtain ⟨hS_p, _, _, _, _, _, _, hr2_hi, _, _, _, _⟩ := hitem_props item hitem
    have hSR : (0 : ℝ) < (item.2 : ℝ) := by exact_mod_cast hS_p
    unfold spectralHeight; rw [mul_assoc, mul_div_cancel₀ _ hSR.ne']
    have hsq_r2 : Real.sqrt (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) ≤ 4 * x ^ (r2 / 2) := by
      have h1 := Real.sqrt_le_sqrt hr2_hi
      rw [Real.sqrt_mul (by norm_num),
        show Real.sqrt (16 : ℝ) = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        Real.sqrt_eq_rpow (x ^ r2), ← Real.rpow_mul hxpos.le, show r2 * (1 / 2 : ℝ) = r2 / 2 by ring] at h1
      exact h1
    have hsq_pq : (1 / 2 : ℝ) * x ^ ((p + pm) / 2) ≤ Real.sqrt (P_l * ((a'.natAbs : ℝ) * P_m)) := by
      have h1 : (1 / 4 : ℝ) * x ^ (p + pm) ≤ P_l * ((a'.natAbs : ℝ) * P_m) := by
        rw [Real.rpow_add hxpos, hPl_eq]
        have hpm1 : (1 / 4 : ℝ) * x ^ pm ≤ (a'.natAbs : ℝ) * P_m := by
          have hpm_a : (3 / 4 : ℝ) * x ^ pm ≤ 1 * P_m := by linarith only [hPm_lo_x]
          have hpm_b : 1 * P_m ≤ (a'.natAbs : ℝ) * P_m := mul_le_mul_of_nonneg_right ha'1 hPm_pos.le
          linarith only [hpm_a, hpm_b, Real.rpow_pos_of_pos hxpos pm]
        calc (1 / 4 : ℝ) * (P_l * x ^ pm) = P_l * ((1 / 4 : ℝ) * x ^ pm) := by ring
          _ ≤ P_l * ((a'.natAbs : ℝ) * P_m) := mul_le_mul_of_nonneg_left hpm1 hPl_pos.le
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_mul (by norm_num),
        show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        Real.sqrt_eq_rpow (x ^ (p + pm)), ← Real.rpow_mul hxpos.le, show (p + pm) * (1 / 2 : ℝ) = (p + pm) / 2 by ring] at h2
      exact h2
    have hpi : (2 : ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_three]
    calc Real.sqrt (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) * (K * L) /
            (4 * Real.pi * Real.sqrt (P_l * ((a'.natAbs : ℝ) * P_m)))
        ≤ (4 * x ^ (r2 / 2) * x ^ (k + l)) / (4 * Real.pi * ((1 / 2 : ℝ) * x ^ ((p + pm) / 2))) := by
          rw [hKL_eq]; exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hsq_r2 (by positivity))
            (by positivity) (mul_le_mul_of_nonneg_left hsq_pq (by positivity))
      _ = (2 / Real.pi) * x ^ Y_exp := by
          dsimp only [Y_exp]; rw [Real.rpow_sub hxpos, Real.rpow_add hxpos (k + l) (r2 / 2)]
          field_simp [Real.pi_pos.ne', (Real.rpow_pos_of_pos hxpos ((p + pm) / 2)).ne']
      _ ≤ 1 * x ^ Y_exp := mul_le_mul_of_nonneg_right ((div_le_one Real.pi_pos).mpr hpi) (by positivity)
      _ = x ^ Y_exp := one_mul _
  have hY_le_10 : Y_exp ≤ 10 := by
    have hkl_le : k + l ≤ 1 := by
      have h1 := Real.log_le_log (mul_pos hKpos hLpos) C.KL_le_x
      rw [Real.log_mul hKpos.ne' hLpos.ne'] at h1
      dsimp only [k, l]; rw [← add_div]; exact (div_le_one hlx).mpr h1
    have he_le : e ≤ 1 := by dsimp only [e]; exact (div_le_one hlx).mpr (Real.log_le_log hEpos C.E_le_x)
    dsimp only [Y_exp, r2]; linarith only [hkl_le, he_le, R.hl_lo, R.hl_le_k, R.hε_pos, he0_nn, hn0_nn, hp_nn, hpm_nn]
  have hmod_lo : ∀ item ∈ Idx, M_lev ≤ ((r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 * item.2 : ℕ) : ℝ) := by
    intro item hitem
    obtain ⟨_, _, _, _, _, _, hr2_lo, _, hS_lo, _, _, _⟩ := hitem_props item hitem
    rw [Nat.cast_mul]; dsimp only [M_lev, mlev]; rw [Real.rpow_add hxpos]
    calc (1 / 256 : ℝ) * (x ^ r2 * x ^ s) = ((1 / 256 : ℝ) * x ^ r2) * x ^ s := by ring
      _ ≤ _ := mul_le_mul hr2_lo hS_lo (by positivity) (by positivity)
  have hC_hi : ∀ item ∈ Idx, Real.sqrt (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) *
      (item.2 : ℝ) * ((K * L) / (item.2 : ℝ)) ≤ C_scale := by
    intro item hitem
    obtain ⟨hS_p, _, _, _, _, _, _, hr2_hi, _, _, _, _⟩ := hitem_props item hitem
    have hSR : (0 : ℝ) < (item.2 : ℝ) := by exact_mod_cast hS_p
    rw [mul_assoc, mul_div_cancel₀ _ hSR.ne']
    have hsq_r2 : Real.sqrt (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) ≤ 4 * x ^ (r2 / 2) := by
      have h1 := Real.sqrt_le_sqrt hr2_hi
      rw [Real.sqrt_mul (by norm_num),
        show Real.sqrt (16 : ℝ) = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        Real.sqrt_eq_rpow (x ^ r2), ← Real.rpow_mul hxpos.le, show r2 * (1 / 2 : ℝ) = r2 / 2 by ring] at h1
      exact h1
    dsimp only [C_scale]
    exact (mul_le_mul_of_nonneg_right hsq_r2 (by positivity)).trans_eq (by ring)
  have hZ1_lo : ∀ item ∈ Idx, (1 / (32768 * (a.natAbs : ℝ))) * x ^ (mlev - b) ≤
      ((r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 * item.2 : ℕ) : ℝ) /
        (B_crt item.1.1 item.1.2.1 item.1.2.2.1 : ℝ) := by
    intro item hitem
    obtain ⟨_, hB_pos, _, _, _, hB_hi, _, _, _, _, _, _⟩ := hitem_props item hitem
    have hBR : (0 : ℝ) < (B_crt item.1.1 item.1.2.1 item.1.2.2.1 : ℝ) := by exact_mod_cast hB_pos
    rw [Real.rpow_sub hxpos]
    calc (1 / (32768 * (a.natAbs : ℝ))) * (x ^ mlev / x ^ b)
        = M_lev / (128 * (a.natAbs : ℝ) * x ^ b) := by dsimp only [M_lev]; ring
      _ ≤ ((r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 * item.2 : ℕ) : ℝ) /
            (B_crt item.1.1 item.1.2.1 item.1.2.2.1 : ℝ) :=
          div_le_div₀ (by positivity) (hmod_lo item hitem) hBR hB_hi
  have hEA : ∀ y ∈ Set.Icc ((1 : ℝ) / 10) 10,
      (∑ item ∈ Idx, ∑ m ∈ DIMellin.frequencyWindow P_l,
        ‖Additive.phase ((if σ_pos then (m : ℝ) else -(m : ℝ)) *
          (((mu_crt item.1.1 item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2 : ℝ) /
              (B_crt item.1.1 item.1.2.1 item.1.2.2.1 : ℝ)) -
            K * y / ((B_crt item.1.1 item.1.2.1 item.1.2.2.1 : ℝ) * (K * L))))‖ ^ 2) ≤ E_A := by
    intro y _
    have hcard_Idx : (Idx.card : ℝ) ≤ 64 * T ^ 3 * x ^ r2 := by
      have hS_dyad := dyad_S_sum_le (k_S := k_S) C (idxNe E L R_cur k_e0 k_n0 1)
        (fun lbl hlbl => (Finset.mem_filter.mp hlbl).1)
        (fun q => (r2_crt q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2).Coprime q.2 ∧
          decide (2 * 2 ^ k_S * 2 ^ k_n0 ≤ q.2 * n0_crt q.1.2.2.2.1 q.1.2.2.2.2) = g_hi)
        (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hS_dyad
      have htau_L : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 2 * L → (n.divisors.card : ℝ) ≤ T := fun n _ hn => C.htau n (hn.trans (by
        have hLx : L ≤ x := (le_mul_of_one_le_left hLpos.le C.K1).trans C.KL_le_x
        calc 2 * L ≤ 2 * x := by linarith only [hLx]
          _ ≤ x * x := by nlinarith only [C.hx]
          _ = x ^ (2 : ℝ) := by rw [Real.rpow_two, sq]
          _ ≤ x ^ (40 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)))
      have hne_card := card_idxNe_le (k_e0 := k_e0) (k_n0 := k_n0) C.E1 C.L1 C.hR1 (by norm_num : 0 < 1) C.hT1 htau_L
      have hrat : (L ^ 2 / ((2 ^ k_n0 : ℕ) : ℝ)) * (E / ((2 ^ k_e0 : ℕ) : ℝ)) ^ 2 ≤ x ^ r2 := by
        have h1 : L ^ 2 / ((2 ^ k_n0 : ℕ) : ℝ) ≤ x ^ (2 * l - n0) := by
          have hL2 : L ^ 2 = x ^ (2 * l) := by
            rw [show 2 * l = l * (2 : ℕ) by push_cast; ring, Real.rpow_mul hxpos.le, rpow_log_div hx1 hLpos, Real.rpow_natCast]
          rw [hL2, Real.rpow_sub hxpos]
          exact div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hxpos _).le (Real.rpow_pos_of_pos hxpos n0) hN0_lo_x
        have h2 : (E / ((2 ^ k_e0 : ℕ) : ℝ)) ^ 2 ≤ x ^ (2 * (e - e0)) := by
          have hE1 : E / ((2 ^ k_e0 : ℕ) : ℝ) ≤ x ^ (e - e0) := by
            rw [Real.rpow_sub hxpos, rpow_log_div hx1 hEpos]
            exact div_le_div_of_nonneg_left hEpos.le (Real.rpow_pos_of_pos hxpos e0) hE0_lo_x
          calc (E / ((2 ^ k_e0 : ℕ) : ℝ)) ^ 2 ≤ (x ^ (e - e0)) ^ 2 := by gcongr
            _ = x ^ (2 * (e - e0)) := by rw [← Real.rpow_natCast (x ^ (e - e0)) 2, ← Real.rpow_mul hxpos.le]; congr 1; push_cast; ring
        exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (Real.rpow_add hxpos _ _).symm
      have hIdx_eq : Idx = ((idxNe E L R_cur k_e0 k_n0 1) ×ˢ dyadicIco k_S).filter (fun q =>
          q.2 ∣ q.1.1 * e0_crt q.1.2.1 q.1.2.2.1 ∧
          (r2_crt q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2).Coprime q.2 ∧
          decide (2 * 2 ^ k_S * 2 ^ k_n0 ≤ q.2 * n0_crt q.1.2.2.2.1 q.1.2.2.2.2) = g_hi) := rfl
      rw [hIdx_eq]
      calc _ ≤ T * ((idxNe E L R_cur k_e0 k_n0 1).card : ℝ) := hS_dyad
        _ ≤ T * (64 * T ^ 2 * (L ^ 2 / ((2 ^ k_n0 : ℕ) : ℝ)) * (E / ((2 ^ k_e0 : ℕ) : ℝ)) ^ 2 / (1 : ℕ)) :=
            mul_le_mul_of_nonneg_left hne_card (by linarith only [C.hT1])
        _ = 64 * T ^ 3 * ((L ^ 2 / ((2 ^ k_n0 : ℕ) : ℝ)) * (E / ((2 ^ k_e0 : ℕ) : ℝ)) ^ 2) := by norm_num; ring
        _ ≤ 64 * T ^ 3 * x ^ r2 := mul_le_mul_of_nonneg_left hrat (by have := C.hT1; positivity)
    have hfw : ((DIMellin.frequencyWindow P_l).card : ℝ) ≤ 2 * P_l := by
      have hsub : DIMellin.frequencyWindow P_l ⊆ Finset.Icc 1 ⌊2 * P_l⌋₊ := Finset.filter_subset _ _
      exact (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans (by simp))).trans (Nat.floor_le (by positivity))
    simp_rw [Additive.norm_phase, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
    dsimp only [E_A]; rw [Real.rpow_add hxpos, hPl_eq]
    calc (Idx.card : ℝ) * ((DIMellin.frequencyWindow P_l).card : ℝ)
        ≤ (64 * T ^ 3 * x ^ r2) * (2 * P_l) := mul_le_mul hcard_Idx hfw (Nat.cast_nonneg _) (by have := C.hT1; positivity)
      _ = 128 * T ^ 3 * (x ^ r2 * P_l) := by ring
  refine ⟨hY_lo_all, hY_le_xY, hY_le_10, hmod_lo, hC_hi, hZ1_lo, hEA, ?_⟩
  have hIdx_spec : ∀ item ∈ Idx, item.1 ∈ idxNe E L R_cur k_e0 k_n0 1 ∧ item.2 ∈ dyadicIco k_S ∧
      item.2 ∣ item.1.1 * e0_crt item.1.2.1 item.1.2.2.1 ∧
      (r2_crt item.1.2.1 item.1.2.2.1 item.1.2.2.2.1 item.1.2.2.2.2).Coprime item.2 := fun item hitem => by
    obtain ⟨hpr, h1, h2, _⟩ := Finset.mem_filter.mp hitem
    obtain ⟨h3, h4⟩ := Finset.mem_product.mp hpr
    exact ⟨h3, h4, h1, h2⟩
  have hpeq : Real.log (lScale k_l) / Real.log x = p := by
    have := congrArg (fun t => Real.log t / Real.log x) hPl_eq.symm
    rw [Real.log_rpow hxpos, mul_div_cancel_right₀ _ hlx.ne'] at this; exact this
  have hr_p : Real.log (lScale k_l) / Real.log x ≤ mlev + ε / 1000 := by
    rw [hpeq]; exact hstruct.2.1
  have hM1_raw := ne_l_side_mass_bound σ_pos ρ_pos C Idx hIdx_spec hkl hE0_hi_x hN0_hi_x hE0_lo_x hN0_lo_x hS0_lo_x hr_p
  intro y hy τ
  have hm1 := hM1_raw y hy τ
  rw [hpeq] at hm1
  exact hm1


private lemma stageB_ne_modeA_spectral_step {a a' : ℤ} {ε c₁ c₂ x Q K L M E T M_w : ℝ}
    {R_cur H_cur k_e0 k_n0 k_S k_l j_m : ℕ} (σ_pos ρ_pos g_hi : Bool) {ω : ℝ}
    {w_rel : ℕ → ℕ → ℕ → ℂ}
    (C : LargeCtx a a' ε c₁ c₂ x Q K L M E T R_cur H_cur ω)
    (hMw : 0 ≤ M_w) (hw : ∀ r e ℓ, ‖w_rel r e ℓ‖ ≤ M_w)
    (hkl : k_l ≤ Nat.log 2 ⌊40 * (R_cur : ℝ) * E ^ 2 / ((2 ^ k_e0 : ℕ) : ℝ) * L * x ^ (ε / 2000)⌋₊ + 1)
    (hPm_act : mScale j_m ≤ 16 * (H_cur : ℝ) *
      max 1 ((E / ((2 ^ k_e0 : ℕ) : ℝ)) * (L / ((2 ^ k_n0 : ℕ) : ℝ))))
    {r e0 n0 s pm p : ℝ}
    (_hr_nn : 0 ≤ r) (hr_hi : r ≤ Real.log K / Real.log x + Real.log L / Real.log x - Real.log Q / Real.log x - Real.log E / Real.log x)
    (hR_lo_x : x ^ r ≤ (R_cur : ℝ)) (hR_hi_x : (R_cur : ℝ) ≤ 16 * (a.natAbs : ℝ) * x ^ r)
    (he0_nn : 0 ≤ e0) (he0_hi : e0 ≤ Real.log E / Real.log x)
    (hE0_lo_x : x ^ e0 ≤ ((2 ^ k_e0 : ℕ) : ℝ)) (hE0_hi_x : ((2 ^ k_e0 : ℕ) : ℝ) ≤ 4 * x ^ e0)
    (hn0_nn : 0 ≤ n0) (hre0n0 : r + e0 + n0 ≤ Real.log L / Real.log x)
    (hN0_lo_x : x ^ n0 ≤ ((2 ^ k_n0 : ℕ) : ℝ)) (hN0_hi_x : ((2 ^ k_n0 : ℕ) : ℝ) ≤ 2 * x ^ n0)
    (hs_nn : 0 ≤ s) (hs_hi : s ≤ r + e0)
    (hS0_lo_x : x ^ s ≤ ((2 ^ k_S : ℕ) : ℝ)) (hS0_hi_x : ((2 ^ k_S : ℕ) : ℝ) ≤ 256 * (a.natAbs : ℝ) * x ^ s)
    (hLuv_lo_x : (1 / 8 : ℝ) * x ^ ((Real.log E / Real.log x - e0) + (Real.log L / Real.log x - n0)) ≤
      max 1 ((E / ((2 ^ k_e0 : ℕ) : ℝ)) * (L / ((2 ^ k_n0 : ℕ) : ℝ))))
    (hLuv_hi_x : max 1 ((E / ((2 ^ k_e0 : ℕ) : ℝ)) * (L / ((2 ^ k_n0 : ℕ) : ℝ))) ≤
      x ^ ((Real.log E / Real.log x - e0) + (Real.log L / Real.log x - n0)))
    (hpm_nn : 0 ≤ pm) (hpm_hi : pm ≤ Real.log (64 * (a.natAbs : ℝ) * (H_cur : ℝ)) / Real.log x +
      (Real.log E / Real.log x - e0) + (Real.log L / Real.log x - n0))
    (hPm_lo_x : (3 / 4 : ℝ) * x ^ pm ≤ mScale j_m) (hPm_hi_x : mScale j_m ≤ x ^ pm)
    (hp_nn : 0 ≤ p) (hp_hi : p ≤ (r + 2 * (Real.log E / Real.log x) - e0) + Real.log L / Real.log x + ε / 1000)
    (hPl_eq : x ^ p = lScale k_l)
    (hh_luv : Real.log (64 * (a.natAbs : ℝ) * (H_cur : ℝ)) / Real.log x ≤
      (Real.log E / Real.log x - e0) + (Real.log L / Real.log x - n0))
    (hpm_lo : (Real.log E / Real.log x - e0) + (Real.log L / Real.log x - n0) ≤ pm) :
    let Idx := idxNePart E L R_cur k_e0 k_n0 k_S g_hi
    let k := Real.log K / Real.log x
    let l := Real.log L / Real.log x
    let e := Real.log E / Real.log x
    let h := Real.log (64 * (a.natAbs : ℝ) * (H_cur : ℝ)) / Real.log x
    let b := r + 2 * e - e0
    let r2 := 2 * l - n0 + 2 * (e - e0)
    let mlev := r2 + s
    let l_uv := (e - e0) + (l - n0)
    let L_uv : ℝ := max 1 ((E / ((2 ^ k_e0 : ℕ) : ℝ)) * (L / ((2 ^ k_n0 : ℕ) : ℝ)))
    let G_pol : ℝ := (if g_hi then (2 : ℝ) else 1) * ((2 ^ k_S : ℕ) : ℝ) * ((2 ^ k_n0 : ℕ) : ℝ)
    let D_p : ℝ := max 1 (10 ^ 8 * ((a'.natAbs : ℝ) + (H_cur : ℝ)) * mScale j_m / L_uv)
    let Y_pol : ℝ := G_pol * L_uv * (H_cur : ℝ) / (a'.natAbs : ℝ)
    let A_p : ℝ := max 1 (5 * (M / Q) * (H_cur : ℝ))
    let Y_exp := (k + l) + r2 / 2 - (p + pm) / 2
    let z1 := mlev - b
    let z2 := (s + n0) + l_uv + h
    let g_exp := max 0 ((2 * Y_exp - z1 - z2) / 4)
    let s1 := r2 + p
    let s2 := (s + n0) + pm + h + l_uv
    let B_min := (1 / 8 : ℝ) * x ^ b
    let C_scale := 4 * (K * L) * x ^ (r2 / 2)
    let M_lev := (1 / 256 : ℝ) * x ^ mlev
    let Y_max := x ^ (10 : ℝ)
    let G_val := 64 * (a.natAbs : ℝ) * x ^ g_exp
    let E_A := 128 * T ^ 3 * x ^ s1
    let E_B := 12800 * positiveBudget ^ 4 * T ^ 5 * x ^ s2
    let E_M1 := 64 * neLConst * T ^ 5 * (1 + Real.log x) ^ 2 * x ^ (s1 + 2 * ε / 1000)
    let E_M2 := T ^ 5 * columnBudget G_pol L_uv (H_cur : ℝ) (mScale j_m) D_p A_p positiveBudget T Y_pol
    ‖∑ q ∈ Idx,
      ((ArithmeticFunction.moebius q.2 : ℂ) *
        (w_rel q.1.1 q.1.2.1 q.1.2.2.2.1 * star (w_rel q.1.1 q.1.2.2.1 q.1.2.2.2.2))) *
      stageBSlicedSum σ_pos ρ_pos q.2 (K * L) K (lScale k_l) ((a'.natAbs : ℝ) * mScale j_m)
        (B_crt q.1.1 q.1.2.1 q.1.2.2.1)
        (mu_crt q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2)
        (r2_crt q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2)
        (offDiagGm a' ρ_pos H_cur ω (mScale j_m)
          (e1p_crt q.1.2.1 q.1.2.2.1 * l2p_crt q.1.2.2.2.1 q.1.2.2.2.2)
          (e2p_crt q.1.2.1 q.1.2.2.1 * l1p_crt q.1.2.2.2.1 q.1.2.2.2.2))‖ ≤
      (40 * M_w ^ 2 * K / (B_min * (K * L))) *
        ((10 ^ 20 * fixedSourceConstant ^ 8 * Real.exp 200) * C_scale * (1 + Real.log (2 * Y_max)) *
          (Real.sqrt ((1 + lScale k_l / M_lev) * E_A) * Real.sqrt ((1 + ((a'.natAbs : ℝ) * mScale j_m) / M_lev) * E_B) +
           G_val * Real.sqrt (Real.exp 301000 * (1 + lScale k_l / M_lev) * E_A + E_M1) *
               Real.sqrt (Real.exp 301000 * (1 + ((a'.natAbs : ℝ) * mScale j_m) / M_lev) * E_B + E_M2))) ∧
    1 ≤ D_p ∧ 1 ≤ Y_pol ∧ D_p ≤ x ^ (6 : ℝ) ∧ G_pol ≤ x ^ (4 : ℝ) ∧ L_uv ≤ x ^ (2 : ℝ) ∧
    (H_cur : ℝ) ≤ L_uv ∧ G_pol ≤ 1024 * (a.natAbs : ℝ) * x ^ (s + n0) := by
  intro Idx k l e h b r2 mlev l_uv L_uv G_pol D_p Y_pol A_p Y_exp z1 z2 g_exp s1 s2
    B_min C_scale M_lev Y_max G_val E_A E_B E_M1 E_M2
  have hx1 := C.x_gt_one
  have hxpos : 0 < x := zero_lt_one.trans hx1
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hlogx_nn : 0 ≤ Real.log x := hlx.le
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one C.K1
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one C.L1
  have hEpos : 0 < E := lt_of_lt_of_le zero_lt_one C.E1
  have ha_pos : 0 < a.natAbs := Int.natAbs_pos.mpr C.ha
  have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast ha_pos
  have ha'_pos : 0 < a'.natAbs := Int.natAbs_pos.mpr C.ha'
  have ha'1 : (1 : ℝ) ≤ (a'.natAbs : ℝ) := by exact_mod_cast ha'_pos
  have ha'_le : (a'.natAbs : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast C.ha'_le
  have hH1R : (1 : ℝ) ≤ (H_cur : ℝ) := by exact_mod_cast C.hH1
  have hT1 := C.hT1
  set E₀ : ℕ := 2 ^ k_e0
  set N₀ : ℕ := 2 ^ k_n0
  set S₀ : ℕ := 2 ^ k_S
  set P_l : ℝ := lScale k_l
  set P_m : ℝ := mScale j_m
  have hPl1 : 1 ≤ P_l := one_le_lScale k_l
  have hPl_pos : 0 < P_l := lt_of_lt_of_le zero_lt_one hPl1
  have hPm_pos : 0 < P_m := mScale_pos j_m
  have hLuv1 : 1 ≤ L_uv := le_max_left _ _
  have hLuv_pos : 0 < L_uv := zero_lt_one.trans_le hLuv1
  have hGpol_ge_xs : x ^ (s + n0) ≤ G_pol := by
    rw [Real.rpow_add hxpos]
    have hif1 : (1 : ℝ) ≤ (if g_hi then (2 : ℝ) else 1) := by cases g_hi <;> norm_num
    calc x ^ s * x ^ n0 = 1 * x ^ s * x ^ n0 := by ring
      _ ≤ (if g_hi then (2 : ℝ) else 1) * (S₀ : ℝ) * (N₀ : ℝ) := by gcongr
  have hGpol_le_xs : G_pol ≤ 1024 * (a.natAbs : ℝ) * x ^ (s + n0) := by
    rw [Real.rpow_add hxpos]
    have hif2 : (if g_hi then (2 : ℝ) else 1) ≤ (2 : ℝ) := by cases g_hi <;> norm_num
    calc G_pol ≤ 2 * (256 * (a.natAbs : ℝ) * x ^ s) * (2 * x ^ n0) := by dsimp only [G_pol]; gcongr
      _ = 1024 * (a.natAbs : ℝ) * (x ^ s * x ^ n0) := by ring
  have hGpol1 : 1 ≤ G_pol := (Real.one_le_rpow hx1.le (by linarith only [hs_nn, hn0_nn])).trans hGpol_ge_xs
  have hGpol_pos : 0 < G_pol := zero_lt_one.trans_le hGpol1
  have hxh_eq : x ^ h = 64 * (a.natAbs : ℝ) * (H_cur : ℝ) := rpow_log_div hx1 (by positivity)
  have h8aH_le_Luv : 8 * (a.natAbs : ℝ) * (H_cur : ℝ) ≤ L_uv := by
    calc 8 * (a.natAbs : ℝ) * (H_cur : ℝ) = (1 / 8 : ℝ) * x ^ h := by rw [hxh_eq]; ring
      _ ≤ (1 / 8 : ℝ) * x ^ l_uv := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1.le hh_luv) (by norm_num)
      _ ≤ L_uv := hLuv_lo_x
  have hH_le_Luv : (H_cur : ℝ) ≤ L_uv := (by nlinarith only [ha1, hH1R] : (H_cur : ℝ) ≤ 8 * (a.natAbs : ℝ) * (H_cur : ℝ)).trans h8aH_le_Luv
  have hLuv_le_Pm : L_uv ≤ 10 ^ 8 * P_m := by
    have h1 : x ^ l_uv ≤ x ^ pm := Real.rpow_le_rpow_of_exponent_le hx1.le hpm_lo
    linarith only [hLuv_hi_x, h1, hPm_lo_x, hPm_pos]
  set V : Finset Triple := Idx.image (fun q => tripleOfNe a' ρ_pos q.2 q.1)
  have hD_ge1 : 1 ≤ D_p := le_max_left _ _
  have hA_ge1 : 1 ≤ A_p := le_max_left _ _
  have hY_pol_ge1 : 1 ≤ Y_pol := by
    dsimp only [Y_pol]; rw [one_le_div (by positivity)]
    have h1 : (a'.natAbs : ℝ) ≤ L_uv := (by nlinarith only [ha'_le, ha1, hH1R] : (a'.natAbs : ℝ) ≤ 8 * (a.natAbs : ℝ) * (H_cur : ℝ)).trans h8aH_le_Luv
    calc (a'.natAbs : ℝ) ≤ 1 * L_uv * 1 := by linarith only [h1]
      _ ≤ G_pol * L_uv * (H_cur : ℝ) := by gcongr
  have hY_pol_lo : (1 / (512 * (a.natAbs : ℝ) ^ 2)) * x ^ z2 ≤ Y_pol := by
    have hH_eq : (H_cur : ℝ) = x ^ h / (64 * (a.natAbs : ℝ)) := by
      rw [hxh_eq]; field_simp [(Nat.cast_pos.mpr ha_pos).ne']
    dsimp only [Y_pol, z2]
    rw [Real.rpow_add hxpos, Real.rpow_add hxpos, hH_eq]
    calc (1 / (512 * (a.natAbs : ℝ) ^ 2)) * (x ^ (s + n0) * x ^ l_uv * x ^ h)
        = (x ^ (s + n0) * ((1 / 8 : ℝ) * x ^ l_uv) * (x ^ h / (64 * (a.natAbs : ℝ)))) / (a.natAbs : ℝ) := by
          field_simp [(Nat.cast_pos.mpr ha_pos).ne']; ring
      _ ≤ G_pol * L_uv * (x ^ h / (64 * (a.natAbs : ℝ))) / (a'.natAbs : ℝ) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_right (mul_le_mul hGpol_ge_xs hLuv_lo_x (by positivity) (by positivity)) (by positivity))
            (by positivity) ha'_le
  have hD_le_x6 : D_p ≤ x ^ (6 : ℝ) := by
    have hPmL : P_m / L_uv ≤ 16 * (H_cur : ℝ) := (div_le_iff₀ hLuv_pos).mpr (by linarith only [hPm_act])
    have hHx := C.H_le_x
    have haH : (a'.natAbs : ℝ) + (H_cur : ℝ) ≤ ((a.natAbs : ℝ) + 1) * x := by
      have : (a'.natAbs : ℝ) ≤ (a.natAbs : ℝ) * x := le_mul_of_one_le_right (Nat.cast_nonneg _) hx1.le |>.trans' ha'_le
      nlinarith only [this, hHx, hx1]
    have h1025 : (10 ^ 8 : ℝ) * 16 * ((a.natAbs : ℝ) + 1) ≤ x ^ (4 : ℝ) := by
      have ha_nn : (0 : ℝ) ≤ (a.natAbs : ℝ) := Nat.cast_nonneg _
      have ha1' : (1 : ℝ) ≤ (a.natAbs : ℝ) + 1 := by linarith only [ha_nn]
      have hpow : (a.natAbs : ℝ) + 1 ≤ ((a.natAbs : ℝ) + 1) ^ 4 :=
        (pow_one _).symm.trans_le (pow_le_pow_right₀ ha1' (by decide))
      have h1 : (10 ^ 8 : ℝ) * 16 * ((a.natAbs : ℝ) + 1) ≤ (10 ^ 25 : ℝ) * ((a.natAbs : ℝ) + 1) ^ 4 := by
        nlinarith only [hpow, ha1']
      exact h1.trans C.hx_box
    refine max_le (Real.one_le_rpow hx1.le (by norm_num)) ?_
    calc 10 ^ 8 * ((a'.natAbs : ℝ) + (H_cur : ℝ)) * P_m / L_uv
        = 10 ^ 8 * ((a'.natAbs : ℝ) + (H_cur : ℝ)) * (P_m / L_uv) := by ring
      _ ≤ 10 ^ 8 * (((a.natAbs : ℝ) + 1) * x) * (16 * x) := by
          have : 16 * (H_cur : ℝ) ≤ 16 * x := by linarith only [hHx]
          gcongr; exact hPmL.trans this
      _ = ((10 ^ 8 : ℝ) * 16 * ((a.natAbs : ℝ) + 1)) * (x * x) := by ring
      _ ≤ x ^ (4 : ℝ) * x ^ (2 : ℝ) := by rw [Real.rpow_two, sq]; gcongr
      _ = x ^ (6 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
  have hGpol_le_x4 : G_pol ≤ x ^ (4 : ℝ) := by
    have h1 : x ^ (s + n0) ≤ x ^ (2 : ℝ) := by
      have hLx : L ≤ x := (le_mul_of_one_le_left hLpos.le C.K1).trans C.KL_le_x
      have hl_le1 : l ≤ 1 := by dsimp only [l]; exact (div_le_one hlx).mpr (Real.log_le_log hLpos hLx)
      exact Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [hs_hi, hre0n0, hl_le1])
    have h1024 : 1024 * (a.natAbs : ℝ) ≤ x ^ (2 : ℝ) := by
      have h2 : 1024 * (a.natAbs : ℝ) ≤ 10000 * (a.natAbs : ℝ) * max 1 (1 / c₁) := by
        have hm1 : (1 : ℝ) ≤ max 1 (1 / c₁) := le_max_left _ _
        nlinarith only [hm1, ha1]
      exact (h2.trans C.hx_a).trans (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [C.hε_le]))
    calc G_pol ≤ 1024 * (a.natAbs : ℝ) * x ^ (s + n0) := hGpol_le_xs
      _ ≤ x ^ (2 : ℝ) * x ^ (2 : ℝ) := by gcongr
      _ = x ^ (4 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
  have hLuv_le_x2 : L_uv ≤ x ^ (2 : ℝ) := by
    have hEx := C.E_le_x
    have hLx : L ≤ x := (le_mul_of_one_le_left hLpos.le C.K1).trans C.KL_le_x
    have he1 : e ≤ 1 := by dsimp only [e]; exact (div_le_one hlx).mpr (Real.log_le_log hEpos hEx)
    have hl1 : l ≤ 1 := by dsimp only [l]; exact (div_le_one hlx).mpr (Real.log_le_log hLpos hLx)
    exact hLuv_hi_x.trans (Real.rpow_le_rpow_of_exponent_le hx1.le (by dsimp only [e, l] at he1 hl1; linarith only [he1, hl1, he0_nn, hn0_nn]))
  have hparams : Params a'.natAbs G_pol L_uv (H_cur : ℝ) P_m D_p T V := by
    refine ⟨ha'_pos, hGpol_pos, hLuv1, hH1R, hPm_pos, hD_ge1, hT1, ?_, ?_, hPm_act, ?_, ?_, ?_, ?_⟩
    · calc 8 * (a'.natAbs : ℝ) ≤ 8 * (a.natAbs : ℝ) * (H_cur : ℝ) := by nlinarith only [ha'_le, ha1, hH1R]
        _ ≤ 1 * L_uv := by rw [one_mul]; exact h8aH_le_Luv
        _ ≤ G_pol * L_uv := mul_le_mul_of_nonneg_right hGpol1 hLuv_pos.le
    · calc (a'.natAbs : ℝ) * (H_cur : ℝ) ≤ 8 * (a.natAbs : ℝ) * (H_cur : ℝ) := by nlinarith only [ha'_le, ha1, hH1R]
        _ ≤ 1 * L_uv := by rw [one_mul]; exact h8aH_le_Luv
        _ ≤ G_pol * L_uv := mul_le_mul_of_nonneg_right hGpol1 hLuv_pos.le
    · refine le_trans ?_ (le_max_right 1 _)
      have hH_nn : (0 : ℝ) ≤ (H_cur : ℝ) := Nat.cast_nonneg _
      have hle : (a'.natAbs : ℝ) ≤ (a'.natAbs : ℝ) + (H_cur : ℝ) := by linarith only [hH_nn]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) hPm_pos.le) hLuv_pos.le
    · intro n hn; refine C.htau n (hn.trans ?_)
      have hHx := C.H_le_x
      have h2048 : (2048 : ℝ) ≤ x ^ (4 : ℝ) := by
        have h1 : (2048 : ℝ) ≤ 16 ^ 4 := by norm_num
        exact h1.trans (by rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; exact pow_le_pow_left₀ (by norm_num) C.hx 4)
      have h16 : (16 : ℝ) ≤ x := C.hx
      have hterm1 : 2048 * G_pol ^ 2 * D_p ^ 2 * L_uv ^ 4 ≤ x ^ (32 : ℝ) := by
        calc 2048 * G_pol ^ 2 * D_p ^ 2 * L_uv ^ 4
            ≤ x ^ (4 : ℝ) * (x ^ (4 : ℝ)) ^ 2 * (x ^ (6 : ℝ)) ^ 2 * (x ^ (2 : ℝ)) ^ 4 := by gcongr
          _ = x ^ (4 : ℝ) * x ^ (8 : ℝ) * x ^ (12 : ℝ) * x ^ (8 : ℝ) := by
              rw [← Real.rpow_natCast (x ^ (4 : ℝ)) 2, ← Real.rpow_mul hxpos.le,
                ← Real.rpow_natCast (x ^ (6 : ℝ)) 2, ← Real.rpow_mul hxpos.le,
                ← Real.rpow_natCast (x ^ (2 : ℝ)) 4, ← Real.rpow_mul hxpos.le]; norm_num
          _ = x ^ (32 : ℝ) := by rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; norm_num
      have hterm2 : 16 * L_uv * (H_cur : ℝ) ≤ x ^ (4 : ℝ) := by
        calc 16 * L_uv * (H_cur : ℝ) ≤ x * x ^ (2 : ℝ) * x := by gcongr
          _ = x ^ (4 : ℝ) := by rw [Real.rpow_two, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; ring
      have hx32 : x ^ (32 : ℝ) + x ^ (4 : ℝ) ≤ x ^ (40 : ℝ) := by
        have h1 : x ^ (4 : ℝ) ≤ x ^ (32 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
        have h2x8 : (2 : ℝ) ≤ x ^ (8 : ℝ) :=
          ((show (2 : ℝ) ≤ 16 by norm_num).trans C.hx).trans
            (by calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
              _ ≤ x ^ (8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num))
        have h2 : (2 : ℝ) * x ^ (32 : ℝ) ≤ x ^ (8 : ℝ) * x ^ (32 : ℝ) :=
          mul_le_mul_of_nonneg_right h2x8 (by positivity)
        have h3 : x ^ (8 : ℝ) * x ^ (32 : ℝ) = x ^ (40 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
        calc x ^ (32 : ℝ) + x ^ (4 : ℝ) ≤ x ^ (32 : ℝ) + x ^ (32 : ℝ) := add_le_add le_rfl h1
          _ = 2 * x ^ (32 : ℝ) := by ring
          _ ≤ x ^ (8 : ℝ) * x ^ (32 : ℝ) := h2
          _ = x ^ (40 : ℝ) := h3
      linarith only [hterm1, hterm2, hx32]
    · intro t ht; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
      exact (stageB_ne_item_props ρ_pos g_hi C hR_lo_x hR_hi_x hE0_lo_x hE0_hi_x hN0_lo_x hN0_hi_x hS0_lo_x q hq).2.2.2.2.2.2.2.2.2.1
    · intro t ht; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
      exact (stageB_ne_item_props ρ_pos g_hi C hR_lo_x hR_hi_x hE0_lo_x hE0_hi_x hN0_lo_x hN0_hi_x hS0_lo_x q hq).2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hY_lo_all, hY_le_xY, hY_le_10, hmod_lo, hC_hi, hZ1_lo, hEA, hM1⟩ :=
    stageB_ne_common_setup σ_pos ρ_pos g_hi C hkl hr_hi hR_lo_x hR_hi_x he0_nn he0_hi
      hE0_lo_x hE0_hi_x hn0_nn hre0n0 hN0_lo_x hN0_hi_x hs_nn hS0_lo_x hpm_nn hpm_hi hPm_lo_x hPm_hi_x hp_nn hp_hi hPl_eq
  have hEB : (∑ item ∈ Idx, ∑ n ∈ DIMellin.frequencyWindow ((a'.natAbs : ℝ) * P_m),
      ‖offDiagGm a' ρ_pos H_cur ω P_m
        (e1p_crt item.1.2.1 item.1.2.2.1 * l2p_crt item.1.2.2.2.1 item.1.2.2.2.2)
        (e2p_crt item.1.2.1 item.1.2.2.1 * l1p_crt item.1.2.2.2.1 item.1.2.2.2.2) n‖ ^ 2) ≤ E_B := by
    have h1 := dyad_S_sum_le (k_S := k_S) C (idxNe E L R_cur k_e0 k_n0 1)
      (fun _ h => (Finset.mem_filter.mp h).1)
      (fun q => (r2_crt q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2).Coprime q.2 ∧
        decide (2 * 2 ^ k_S * 2 ^ k_n0 ≤ q.2 * n0_crt q.1.2.2.2.1 q.1.2.2.2.2) = g_hi)
      (fun lbl => ∑ n ∈ DIMellin.frequencyWindow ((a'.natAbs : ℝ) * P_m),
        ‖offDiagGm a' ρ_pos H_cur ω P_m
          (e1p_crt lbl.2.1 lbl.2.2.1 * l2p_crt lbl.2.2.2.1 lbl.2.2.2.2)
          (e2p_crt lbl.2.1 lbl.2.2.1 * l1p_crt lbl.2.2.2.1 lbl.2.2.2.2) n‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have htau_eb : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 16 * (H_cur : ℝ) * E * L + 2 * P_m → (n.divisors.card : ℝ) ≤ T := by
      intro n _ hn; refine C.htau n (hn.trans ?_)
      have hEx := C.E_le_x; have hHx := C.H_le_x
      have hLx : L ≤ x := (le_mul_of_one_le_left hLpos.le C.K1).trans C.KL_le_x
      have hPm_le : P_m ≤ 16 * x ^ (3 : ℝ) := by
        calc P_m ≤ 16 * (H_cur : ℝ) * L_uv := hPm_act
          _ ≤ 16 * x * x ^ (2 : ℝ) := by gcongr
          _ = 16 * x ^ (3 : ℝ) := by rw [Real.rpow_two, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; ring
      have h16 : (16 : ℝ) ≤ x := C.hx
      have ht1 : 16 * (H_cur : ℝ) * E * L ≤ x ^ (4 : ℝ) := by
        calc 16 * (H_cur : ℝ) * E * L ≤ x * x * x * x := by gcongr
          _ = x ^ (4 : ℝ) := by rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; ring
      have ht2 : 2 * P_m ≤ 2 * x ^ (4 : ℝ) := by
        calc 2 * P_m ≤ 2 * (16 * x ^ (3 : ℝ)) := by linarith only [hPm_le]
          _ ≤ 2 * (x * x ^ (3 : ℝ)) := by gcongr
          _ = 2 * x ^ (4 : ℝ) := by rw [show (3 : ℝ) = (3 : ℕ) by norm_num, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]; ring
      have h3 : 3 * x ^ (4 : ℝ) ≤ x ^ (40 : ℝ) := by
        have h3x : (3 : ℝ) ≤ x := by linarith only [C.hx]
        calc 3 * x ^ (4 : ℝ) ≤ x * x ^ (4 : ℝ) := by gcongr
          _ = x ^ (5 : ℝ) := by rw [show (4 : ℝ) = (4 : ℕ) by norm_num, show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]; ring
          _ ≤ x ^ (40 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
      linarith only [ht1, ht2, h3]
    have heb := eb_ne_bound C.ha' ρ_pos C.E1 C.L1 C.hR1 C.hH1 one_pos hT1 hPm_pos ω htau_eb (k_e0 := k_e0) (k_n0 := k_n0)
    have hH_le_xh : (H_cur : ℝ) ≤ x ^ h := by rw [hxh_eq]; nlinarith only [ha1, hH1R]
    have hHL_le2 : 1 + (H_cur : ℝ) / L_uv ≤ 2 := by
      have : (H_cur : ℝ) / L_uv ≤ 1 := (div_le_one hLuv_pos).mpr hH_le_Luv
      linarith only [this]
    have hE_div : E / (E₀ : ℝ) ≤ x ^ (e - e0) := by
      rw [Real.rpow_sub hxpos, rpow_log_div hx1 hEpos]
      exact div_le_div_of_nonneg_left hEpos.le (Real.rpow_pos_of_pos hxpos e0) hE0_lo_x
    have hpb := positiveBudget_nonneg
    have hxs : L * (E / (E₀ : ℝ)) * (H_cur : ℝ) * P_m ≤ x ^ s2 := by
      have hs2_eq : l + (e - e0) + h + pm ≤ s2 := by dsimp only [s2, l_uv]; linarith only [hs_nn]
      calc L * (E / (E₀ : ℝ)) * (H_cur : ℝ) * P_m
          ≤ x ^ l * x ^ (e - e0) * x ^ h * x ^ pm := by rw [rpow_log_div hx1 hLpos]; gcongr
        _ = x ^ (l + (e - e0) + h + pm) := by rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
        _ ≤ x ^ s2 := Real.rpow_le_rpow_of_exponent_le hx1.le hs2_eq
    refine h1.trans ((mul_le_mul_of_nonneg_left heb (by linarith only [hT1])).trans ?_)
    dsimp only [E_B]
    calc T * (6400 * positiveBudget ^ 4 * T ^ 4 * (1 + (H_cur : ℝ) / L_uv) * L * (E / (E₀ : ℝ)) * (H_cur : ℝ) * P_m)
        = 6400 * positiveBudget ^ 4 * T ^ 5 * (1 + (H_cur : ℝ) / L_uv) * (L * (E / (E₀ : ℝ)) * (H_cur : ℝ) * P_m) := by ring
      _ ≤ 6400 * positiveBudget ^ 4 * T ^ 5 * 2 * x ^ s2 := by gcongr
      _ = 12800 * positiveBudget ^ 4 * T ^ 5 * x ^ s2 := by ring
  have hM2 : ∀ τ : ℝ,
      (∑ item ∈ Idx.attach,
        IntervalMean.surfaceMass
          (Nat.mul_pos (zero_lt_one.trans (stageB_ne_item_props ρ_pos g_hi C hR_lo_x hR_hi_x hE0_lo_x hE0_hi_x hN0_lo_x hN0_hi_x hS0_lo_x item.val item.property).2.2.1)
            (stageB_ne_item_props ρ_pos g_hi C hR_lo_x hR_hi_x hE0_lo_x hE0_hi_x hN0_lo_x hN0_hi_x hS0_lo_x item.val item.property).1)
          Y_pol
          (natCarrier (DIMellin.frequencyWindow ((a'.natAbs : ℝ) * P_m)))
          (fun n => conj (natCoefficient (fun m =>
            offDiagGm a' ρ_pos H_cur ω P_m
              (e1p_crt item.val.1.2.1 item.val.1.2.2.1 * l2p_crt item.val.1.2.2.2.1 item.val.1.2.2.2.2)
              (e2p_crt item.val.1.2.1 item.val.1.2.2.1 * l1p_crt item.val.1.2.2.2.1 item.val.1.2.2.2.2) m *
            geometricMellinPhase (τ / 2) ((m : ℝ) / ((a'.natAbs : ℝ) * P_m))) n))
          (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn))) ≤
        (1 + |τ|) ^ 6 * E_M2 := by
    intro τ
    have hwA : |ω| * (H_cur : ℝ) ≤ A_p := by
      refine le_trans ?_ (le_max_right 1 _)
      have h1 : |ω| * (H_cur : ℝ) ≤ (5 * M / Q) * (H_cur : ℝ) := mul_le_mul_of_nonneg_right C.hω (Nat.cast_nonneg _)
      exact h1.trans_eq (by ring)
    obtain ⟨hsh_pos, hsh_neg⟩ := positiveBand_shorts C.hH1 hwA
    set α_p : ℝ := if (0 < a') == ρ_pos then ω else -ω
    set β_p : ℝ := if (0 < a') == ρ_pos then -ω else ω
    have hsh_α : ShortWeight (positiveFreq H_cur) (H_cur : ℝ) α_p A_p positiveBudget positiveBand := by
      dsimp only [α_p]; split_ifs <;> assumption
    have hsh_β : ShortWeight (positiveFreq H_cur) (H_cur : ℝ) β_p A_p positiveBudget positiveBand := by
      dsimp only [β_p]; split_ifs <;> assumption
    have hDH : 10 ^ 8 * P_m * (H_cur : ℝ) / L_uv ≤ D_p := by
      refine le_trans ?_ (le_max_right 1 _)
      have hle : (H_cur : ℝ) ≤ (a'.natAbs : ℝ) + (H_cur : ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg _)
      calc 10 ^ 8 * P_m * (H_cur : ℝ) / L_uv = 10 ^ 8 * (H_cur : ℝ) * P_m / L_uv := by ring
        _ ≤ 10 ^ 8 * ((a'.natAbs : ℝ) + (H_cur : ℝ)) * P_m / L_uv := by gcongr
    have hpol := polar_double_H_m_twist_varS Idx
      (fun q => r2_crt q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2) Prod.snd
      (fun q hq => zero_lt_one.trans (stageB_ne_item_props ρ_pos g_hi C hR_lo_x hR_hi_x hE0_lo_x hE0_hi_x hN0_lo_x hN0_hi_x hS0_lo_x q hq).2.2.1)
      (fun q hq => (stageB_ne_item_props ρ_pos g_hi C hR_lo_x hR_hi_x hE0_lo_x hE0_hi_x hN0_lo_x hN0_hi_x hS0_lo_x q hq).1)
      hparams hY_pol_ge1 (by dsimp only [Y_pol]; rw [mul_div_cancel₀ _ (by positivity)]) hDH
      (hH_le_Luv.trans (by linarith only [hLuv_pos])) hLuv_le_Pm hA_ge1 hsh_α hsh_β
      (fun h _ => positiveBand_size _) (fun k _ => positiveBand_size _) positiveBand_zero
      (fun q => tripleOfNe a' ρ_pos q.2 q.1) (fun q hq => Finset.mem_image_of_mem _ hq)
      (fun q hq => (stageB_ne_item_props ρ_pos g_hi C hR_lo_x hR_hi_x hE0_lo_x hE0_hi_x hN0_lo_x hN0_hi_x hS0_lo_x q hq).2.2.2.2.2.2.2.2.2.2.2)
      (by positivity : (0 : ℝ) ≤ T ^ 5) (fun p _ => ne_fiber_card_varS_le ρ_pos g_hi C p) τ
    have hmatch : ∀ q : Idx, ∀ m : ℕ,
        offDiagGm a' ρ_pos H_cur ω P_m
          (e1p_crt q.val.1.2.1 q.val.1.2.2.1 * l2p_crt q.val.1.2.2.2.1 q.val.1.2.2.2.2)
          (e2p_crt q.val.1.2.1 q.val.1.2.2.1 * l1p_crt q.val.1.2.2.2.1 q.val.1.2.2.2.2) m =
        polarColumn a'.natAbs (positiveFreq H_cur) (positiveFreq H_cur)
          (tripleOfNe a' ρ_pos q.val.2 q.val.1).2.1 (tripleOfNe a' ρ_pos q.val.2 q.val.1).2.2
          (H_cur : ℝ) ((a'.natAbs : ℝ) * P_m) α_p β_p positiveBand positiveBand m := by
      intro q m; unfold offDiagGm tripleOfNe; dsimp only [α_p, β_p]; split_ifs <;> rfl
    simpa only [hmatch] using hpol
  let Z₁_fn : OffLabel × ℕ → ℝ := fun q =>
    ((r2_crt q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2 * q.2 : ℕ) : ℝ) / (B_crt q.1.1 q.1.2.1 q.1.2.2.1 : ℝ)
  have hscale : ∀ q ∈ Idx,
      spectralHeight (r2_crt q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2) q.2
        ((K * L) / (q.2 : ℝ)) P_l ((a'.natAbs : ℝ) * P_m) ^ 2 ≤ G_val ^ 4 * (Z₁_fn q * Y_pol) := by
    intro q hq
    have hY_sq : spectralHeight (r2_crt q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2) q.2
        ((K * L) / (q.2 : ℝ)) P_l ((a'.natAbs : ℝ) * P_m) ^ 2 ≤ x ^ (2 * Y_exp) := by
      calc _ ≤ (x ^ Y_exp) ^ 2 := pow_le_pow_left₀ (by unfold spectralHeight; positivity) (hY_le_xY q hq) 2
        _ = x ^ (2 * Y_exp) := by rw [← Real.rpow_natCast (x ^ Y_exp) 2, ← Real.rpow_mul hxpos.le]; push_cast; ring
    have hG4 : 16777216 * (a.natAbs : ℝ) ^ 3 * x ^ (2 * Y_exp - z1 - z2) ≤ G_val ^ 4 := by
      have ha4 : (a.natAbs : ℝ) ^ 3 ≤ (a.natAbs : ℝ) ^ 4 := pow_le_pow_right₀ ha1 (by decide)
      have hx4 : x ^ (2 * Y_exp - z1 - z2) ≤ (x ^ g_exp) ^ 4 := by
        rw [← Real.rpow_natCast (x ^ g_exp) 4, ← Real.rpow_mul hxpos.le]
        exact Real.rpow_le_rpow_of_exponent_le hx1.le (by dsimp only [g_exp]; push_cast; linarith only [le_max_right (0 : ℝ) ((2 * Y_exp - z1 - z2) / 4)])
      dsimp only [G_val]; rw [mul_pow, show (64 * (a.natAbs : ℝ)) ^ 4 = 16777216 * (a.natAbs : ℝ) ^ 4 by ring]
      exact mul_le_mul (mul_le_mul_of_nonneg_left ha4 (by norm_num)) hx4 (by positivity) (by positivity)
    calc _ ≤ x ^ (2 * Y_exp) := hY_sq
      _ = (16777216 * (a.natAbs : ℝ) ^ 3 * x ^ (2 * Y_exp - z1 - z2)) *
            (((1 / (32768 * (a.natAbs : ℝ))) * x ^ z1) * ((1 / (512 * (a.natAbs : ℝ) ^ 2)) * x ^ z2)) := by
          rw [show (2 * Y_exp - z1 - z2) = 2 * Y_exp - (z1 + z2) by ring, Real.rpow_sub hxpos, Real.rpow_add hxpos]
          field_simp [(Nat.cast_pos.mpr ha_pos).ne', (Real.rpow_pos_of_pos hxpos z1).ne', (Real.rpow_pos_of_pos hxpos z2).ne']; ring
      _ ≤ G_val ^ 4 * (Z₁_fn q * Y_pol) :=
          mul_le_mul hG4 (mul_le_mul (hZ1_lo q hq) hY_pol_lo (by positivity) (by positivity)) (by positivity) (by positivity)
  have hEM2_nn : 0 ≤ E_M2 := by
    have hc1 := zero_le_one.trans (columnCost_one positiveBudget)
    have hlgY : 0 ≤ Real.log (2 * Y_pol) := Real.log_nonneg (by linarith only [hY_pol_ge1])
    have hlgD : 0 ≤ Real.log D_p := Real.log_nonneg hD_ge1
    dsimp only [E_M2]; unfold columnBudget; positivity
  have hspec := stageB_family_spectral_bound_varS (B_min := B_min) (C_scale := C_scale)
    (Y_max := Y_max) (G := G_val) (M_lev := M_lev) (E_A := E_A) (E_B := E_B) (E_M1 := E_M1) (E_M2 := E_M2)
    Idx σ_pos ρ_pos
    Prod.snd (fun q => B_crt q.1.1 q.1.2.1 q.1.2.2.1)
    (fun q => mu_crt q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2)
    (fun q => r2_crt q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2)
    (fun q hq => (stageB_ne_item_props ρ_pos g_hi C hR_lo_x hR_hi_x hE0_lo_x hE0_hi_x hN0_lo_x hN0_hi_x hS0_lo_x q hq).1)
    (fun q hq => (stageB_ne_item_props ρ_pos g_hi C hR_lo_x hR_hi_x hE0_lo_x hE0_hi_x hN0_lo_x hN0_hi_x hS0_lo_x q hq).2.1)
    (fun q hq => (stageB_ne_item_props ρ_pos g_hi C hR_lo_x hR_hi_x hE0_lo_x hE0_hi_x hN0_lo_x hN0_hi_x hS0_lo_x q hq).2.2.1)
    (fun q hq => (stageB_ne_item_props ρ_pos g_hi C hR_lo_x hR_hi_x hE0_lo_x hE0_hi_x hN0_lo_x hN0_hi_x hS0_lo_x q hq).2.2.2.1)
    (fun q => (ArithmeticFunction.moebius q.2 : ℂ) *
      (w_rel q.1.1 q.1.2.1 q.1.2.2.2.1 * star (w_rel q.1.1 q.1.2.2.1 q.1.2.2.2.2)))
    (fun q => offDiagGm a' ρ_pos H_cur ω P_m
      (e1p_crt q.1.2.1 q.1.2.2.1 * l2p_crt q.1.2.2.2.1 q.1.2.2.2.2)
      (e2p_crt q.1.2.1 q.1.2.2.1 * l1p_crt q.1.2.2.2.1 q.1.2.2.2.2))
    (mul_pos hKpos hLpos) hKpos hPl_pos (by positivity)
    (by dsimp only [B_min]; positivity) (sq_nonneg M_w)
    (by dsimp only [C_scale]; positivity) (Real.one_le_rpow hx1.le (by norm_num))
    (by dsimp only [G_val]; have hg1 : 1 ≤ x ^ g_exp := Real.one_le_rpow hx1.le (le_max_left _ _); nlinarith only [ha1, hg1])
    (by dsimp only [M_lev]; positivity) (by dsimp only [E_A]; positivity)
    (by have := positiveBudget_nonneg; dsimp only [E_B]; positivity)
    (by have := neLConst_pos; dsimp only [E_M1]; positivity) hEM2_nn
    (fun q hq => (stageB_ne_item_props ρ_pos g_hi C hR_lo_x hR_hi_x hE0_lo_x hE0_hi_x hN0_lo_x hN0_hi_x hS0_lo_x q hq).2.2.2.2.1)
    (fun q _ => by
      rw [norm_mul, norm_mul, norm_star]
      have hmu : ‖(ArithmeticFunction.moebius q.2 : ℂ)‖ ≤ 1 := by
        by_cases hsf : Squarefree q.2
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
        · simp [ArithmeticFunction.moebius, hsf]
      exact (mul_le_of_le_one_left (by positivity) hmu).trans
        (by rw [sq]; exact mul_le_mul (hw _ _ _) (hw _ _ _) (norm_nonneg _) hMw))
    Z₁_fn (fun _ => Y_pol)
    (fun q hq => by
      have hp := stageB_ne_item_props ρ_pos g_hi C hR_lo_x hR_hi_x hE0_lo_x hE0_hi_x hN0_lo_x hN0_hi_x hS0_lo_x q hq
      have h1 : 0 < r2_crt q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2 * q.2 := Nat.mul_pos (zero_lt_one.trans hp.2.2.1) hp.1
      have h2 := hp.2.1
      dsimp only [Z₁_fn]; positivity)
    (fun _ _ => zero_lt_one.trans_le hY_pol_ge1)
    hY_lo_all (fun q hq => (hY_le_xY q hq).trans (Real.rpow_le_rpow_of_exponent_le hx1.le hY_le_10))
    hmod_lo hC_hi hscale hEA hEB hM1 hM2
  exact ⟨hspec, hD_ge1, hY_pol_ge1, hD_le_x6, hGpol_le_x4, hLuv_le_x2, hH_le_Luv, hGpol_le_xs⟩



private lemma stageB_block_ne_modeA_bound {a a' : ℤ} {ε c₁ c₂ x Q K L M E T M_w : ℝ}
    {R_cur H_cur k_e0 k_n0 k_S k_l j_m : ℕ} (σ_pos ρ_pos g_hi : Bool) {ω : ℝ}
    {w_rel : ℕ → ℕ → ℕ → ℂ}
    (C : LargeCtx a a' ε c₁ c₂ x Q K L M E T R_cur H_cur ω)
    (hMw : 0 ≤ M_w) (hw : ∀ r e ℓ, ‖w_rel r e ℓ‖ ≤ M_w)
    (hkl : k_l ≤ Nat.log 2 ⌊40 * (R_cur : ℝ) * E ^ 2 / ((2 ^ k_e0 : ℕ) : ℝ) * L * x ^ (ε / 2000)⌋₊ + 1)
    (hPm_act : mScale j_m ≤ 16 * (H_cur : ℝ) *
      max 1 ((E / ((2 ^ k_e0 : ℕ) : ℝ)) * (L / ((2 ^ k_n0 : ℕ) : ℝ))))
    {r e0 n0 s pm p : ℝ}
    (hr_nn : 0 ≤ r) (hr_hi : r ≤ Real.log K / Real.log x + Real.log L / Real.log x - Real.log Q / Real.log x - Real.log E / Real.log x)
    (hR_lo_x : x ^ r ≤ (R_cur : ℝ)) (hR_hi_x : (R_cur : ℝ) ≤ 16 * (a.natAbs : ℝ) * x ^ r)
    (he0_nn : 0 ≤ e0) (he0_hi : e0 ≤ Real.log E / Real.log x)
    (hE0_lo_x : x ^ e0 ≤ ((2 ^ k_e0 : ℕ) : ℝ)) (hE0_hi_x : ((2 ^ k_e0 : ℕ) : ℝ) ≤ 4 * x ^ e0)
    (hn0_nn : 0 ≤ n0) (hre0n0 : r + e0 + n0 ≤ Real.log L / Real.log x)
    (hN0_lo_x : x ^ n0 ≤ ((2 ^ k_n0 : ℕ) : ℝ)) (hN0_hi_x : ((2 ^ k_n0 : ℕ) : ℝ) ≤ 2 * x ^ n0)
    (hs_nn : 0 ≤ s) (hs_hi : s ≤ r + e0)
    (hS0_lo_x : x ^ s ≤ ((2 ^ k_S : ℕ) : ℝ)) (hS0_hi_x : ((2 ^ k_S : ℕ) : ℝ) ≤ 256 * (a.natAbs : ℝ) * x ^ s)
    (hLuv_lo_x : (1 / 8 : ℝ) * x ^ ((Real.log E / Real.log x - e0) + (Real.log L / Real.log x - n0)) ≤
      max 1 ((E / ((2 ^ k_e0 : ℕ) : ℝ)) * (L / ((2 ^ k_n0 : ℕ) : ℝ))))
    (hLuv_hi_x : max 1 ((E / ((2 ^ k_e0 : ℕ) : ℝ)) * (L / ((2 ^ k_n0 : ℕ) : ℝ))) ≤
      x ^ ((Real.log E / Real.log x - e0) + (Real.log L / Real.log x - n0)))
    (hpm_nn : 0 ≤ pm) (hpm_hi : pm ≤ Real.log (64 * (a.natAbs : ℝ) * (H_cur : ℝ)) / Real.log x +
      (Real.log E / Real.log x - e0) + (Real.log L / Real.log x - n0))
    (hPm_lo_x : (3 / 4 : ℝ) * x ^ pm ≤ mScale j_m) (hPm_hi_x : mScale j_m ≤ x ^ pm)
    (hp_nn : 0 ≤ p) (hp_hi : p ≤ (r + 2 * (Real.log E / Real.log x) - e0) + Real.log L / Real.log x + ε / 1000)
    (hPl_eq : x ^ p = lScale k_l)
    (hh_luv : Real.log (64 * (a.natAbs : ℝ) * (H_cur : ℝ)) / Real.log x ≤
      (Real.log E / Real.log x - e0) + (Real.log L / Real.log x - n0))
    (hpm_lo : (Real.log E / Real.log x - e0) + (Real.log L / Real.log x - n0) ≤ pm) :
    (R_cur : ℝ) * ‖∑ q ∈ idxNePart E L R_cur k_e0 k_n0 k_S g_hi,
      ((ArithmeticFunction.moebius q.2 : ℂ) *
        (w_rel q.1.1 q.1.2.1 q.1.2.2.2.1 * star (w_rel q.1.1 q.1.2.2.1 q.1.2.2.2.2))) *
      stageBSlicedSum σ_pos ρ_pos q.2 (K * L) K (lScale k_l) ((a'.natAbs : ℝ) * mScale j_m)
        (B_crt q.1.1 q.1.2.1 q.1.2.2.1)
        (mu_crt q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2)
        (r2_crt q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2)
        (offDiagGm a' ρ_pos H_cur ω (mScale j_m)
          (e1p_crt q.1.2.1 q.1.2.2.1 * l2p_crt q.1.2.2.2.1 q.1.2.2.2.2)
          (e2p_crt q.1.2.1 q.1.2.2.1 * l1p_crt q.1.2.2.2.1 q.1.2.2.2.2))‖ ≤
      stageBNeConst * (a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T ^ 8 * (1 + Real.log x) ^ 3 *
        K ^ 2 * L ^ 3 * x ^ (-(75 : ℝ) * ε / 100) := by
  set Idx := idxNePart E L R_cur k_e0 k_n0 k_S g_hi
  have hx1 := C.x_gt_one
  have hxpos : 0 < x := zero_lt_one.trans hx1
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hlogx_nn : 0 ≤ Real.log x := hlx.le
  have hlog1 : 1 ≤ 1 + Real.log x := by linarith only [hlogx_nn]
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one C.K1
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one C.L1
  have ha_pos : 0 < a.natAbs := Int.natAbs_pos.mpr C.ha
  have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast ha_pos
  have ha'_pos : 0 < a'.natAbs := Int.natAbs_pos.mpr C.ha'
  have ha'1 : (1 : ℝ) ≤ (a'.natAbs : ℝ) := by exact_mod_cast ha'_pos
  have ha'_le : (a'.natAbs : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast C.ha'_le
  have hH1R : (1 : ℝ) ≤ (H_cur : ℝ) := by exact_mod_cast C.hH1
  have hT1 := C.hT1
  set E₀ : ℕ := 2 ^ k_e0
  set N₀ : ℕ := 2 ^ k_n0
  set S₀ : ℕ := 2 ^ k_S
  set P_l : ℝ := lScale k_l
  set P_m : ℝ := mScale j_m
  have hPm_pos : 0 < P_m := mScale_pos j_m
  set L_uv : ℝ := max 1 ((E / (E₀ : ℝ)) * (L / (N₀ : ℝ)))
  have hLuv_pos : 0 < L_uv := zero_lt_one.trans_le (le_max_left _ _)
  set G_pol : ℝ := (if g_hi then (2 : ℝ) else 1) * (S₀ : ℝ) * (N₀ : ℝ)
  set D_p : ℝ := max 1 (10 ^ 8 * ((a'.natAbs : ℝ) + (H_cur : ℝ)) * P_m / L_uv)
  set Y_pol : ℝ := G_pol * L_uv * (H_cur : ℝ) / (a'.natAbs : ℝ)
  set A_p : ℝ := max 1 (5 * (M / Q) * (H_cur : ℝ))
  have R := C.toLogRegime
  set k := Real.log K / Real.log x
  set l := Real.log L / Real.log x
  set e := Real.log E / Real.log x
  set h := Real.log (64 * (a.natAbs : ℝ) * (H_cur : ℝ)) / Real.log x
  set b := r + 2 * e - e0
  set r2 := 2 * l - n0 + 2 * (e - e0)
  set mlev := r2 + s
  set l_uv := (e - e0) + (l - n0)
  set Y_exp := (k + l) + r2 / 2 - (p + pm) / 2
  set z1 := mlev - b
  set z2 := (s + n0) + l_uv + h
  set g_exp := max 0 ((2 * Y_exp - z1 - z2) / 4)
  set s1 := r2 + p
  set s2 := (s + n0) + pm + h + l_uv
  have hxh_eq : x ^ h = 64 * (a.natAbs : ℝ) * (H_cur : ℝ) := rpow_log_div hx1 (by positivity)
  have hstruct := logRegime_B_ne_struct R he0_nn he0_hi hn0_nn hre0n0 hs_nn hpm_hi hp_hi
  have hmodeA_exp := logRegime_B_ne_modeA R hr_nn hr_hi he0_nn he0_hi hn0_nn hre0n0 hs_nn hs_hi hh_luv hpm_lo hpm_hi hp_nn hp_hi
  set B_min := (1 / 8 : ℝ) * x ^ b
  set C_scale := 4 * (K * L) * x ^ (r2 / 2)
  set M_lev := (1 / 256 : ℝ) * x ^ mlev
  set Y_max := x ^ (10 : ℝ)
  set G_val := 64 * (a.natAbs : ℝ) * x ^ g_exp
  set E_A := 128 * T ^ 3 * x ^ s1
  set E_B := 12800 * positiveBudget ^ 4 * T ^ 5 * x ^ s2
  set E_M1 := 64 * neLConst * T ^ 5 * (1 + Real.log x) ^ 2 * x ^ (s1 + 2 * ε / 1000)
  set E_M2 := T ^ 5 * columnBudget G_pol L_uv (H_cur : ℝ) P_m D_p A_p positiveBudget T Y_pol
  obtain ⟨hspec, hD_ge1, hY_pol_ge1, hD_le_x6, hGpol_le_x4, hLuv_le_x2, hH_le_Luv, hGpol_le_xs⟩ :=
    stageB_ne_modeA_spectral_step σ_pos ρ_pos g_hi C hMw hw hkl hPm_act
      hr_nn hr_hi hR_lo_x hR_hi_x he0_nn he0_hi hE0_lo_x hE0_hi_x hn0_nn hre0n0 hN0_lo_x hN0_hi_x
      hs_nn hs_hi hS0_lo_x hS0_hi_x hLuv_lo_x hLuv_hi_x hpm_nn hpm_hi hPm_lo_x hPm_hi_x hp_nn hp_hi hPl_eq hh_luv hpm_lo

  set U1 : ℝ := 64000 * T ^ 5 * (1 + Real.log x) ^ 2 * x ^ (s1 + 2 * ε / 1000)
  set U2 : ℝ := 10 ^ 12 * (positiveBudget ^ 4 + 1) * (a.natAbs : ℝ) * T ^ 10 * (1 + Real.log x) * x ^ (s2 + 6 * ε / 100)
  have h1P : 1 + P_l / M_lev ≤ 257 * x ^ (ε / 1000) := by
    have h1 : P_l / M_lev = 256 * x ^ (p - mlev) := by dsimp only [M_lev]; rw [Real.rpow_sub hxpos, hPl_eq]; ring
    have h2 : x ^ (p - mlev) ≤ x ^ (ε / 1000) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [hstruct.2.1])
    have h3 : 1 ≤ x ^ (ε / 1000) := Real.one_le_rpow hx1.le (by linarith only [C.hε])
    linarith only [h1, h2, h3]
  have h1Q : 1 + ((a'.natAbs : ℝ) * P_m) / M_lev ≤ 257 * (a.natAbs : ℝ) := by
    have hpm_mlev : pm ≤ mlev := hstruct.2.2 hh_luv
    have h1 : P_m / M_lev ≤ 256 := by
      dsimp only [M_lev]
      have h2 : x ^ pm ≤ x ^ mlev := Real.rpow_le_rpow_of_exponent_le hx1.le hpm_mlev
      calc P_m / ((1 / 256 : ℝ) * x ^ mlev) ≤ x ^ mlev / ((1 / 256 : ℝ) * x ^ mlev) :=
            div_le_div_of_nonneg_right (hPm_hi_x.trans h2) (by positivity)
        _ = 256 := by field_simp [(Real.rpow_pos_of_pos hxpos mlev).ne']
    calc 1 + ((a'.natAbs : ℝ) * P_m) / M_lev = 1 + (a'.natAbs : ℝ) * (P_m / M_lev) := by ring
      _ ≤ 1 + (a.natAbs : ℝ) * 256 := add_le_add le_rfl (mul_le_mul ha'_le h1 (by positivity) (Nat.cast_nonneg _))
      _ ≤ 257 * (a.natAbs : ℝ) := by linarith only [ha1]
  have hA1_le : (1 + P_l / M_lev) * E_A ≤ U1 := by
    have hT35 : T ^ 3 ≤ T ^ 5 := pow_le_pow_right₀ hT1 (by decide)
    have hlg2 : 1 ≤ (1 + Real.log x) ^ 2 := one_le_pow₀ hlog1
    have hxe : x ^ (ε / 1000) * x ^ s1 ≤ x ^ (s1 + 2 * ε / 1000) := by
      rw [← Real.rpow_add hxpos]; exact Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [C.hε])
    calc (1 + P_l / M_lev) * E_A ≤ (257 * x ^ (ε / 1000)) * (128 * T ^ 3 * x ^ s1) := by gcongr
      _ = 32896 * T ^ 3 * 1 * (x ^ (ε / 1000) * x ^ s1) := by ring
      _ ≤ 64000 * T ^ 5 * (1 + Real.log x) ^ 2 * x ^ (s1 + 2 * ε / 1000) := by
          have hnum : (32896 : ℝ) ≤ 64000 := by norm_num
          gcongr
  have hM1_le : E_M1 ≤ neLConst * U1 := by
    have hne := neLConst_pos
    dsimp only [E_M1, U1]
    have hnum : (64 : ℝ) ≤ 64000 := by norm_num
    calc 64 * neLConst * T ^ 5 * (1 + Real.log x) ^ 2 * x ^ (s1 + 2 * ε / 1000)
        = neLConst * (64 * T ^ 5 * (1 + Real.log x) ^ 2 * x ^ (s1 + 2 * ε / 1000)) := by ring
      _ ≤ neLConst * (64000 * T ^ 5 * (1 + Real.log x) ^ 2 * x ^ (s1 + 2 * ε / 1000)) := by gcongr
  have hB1_le : (1 + ((a'.natAbs : ℝ) * P_m) / M_lev) * E_B ≤ U2 := by
    have hpb := positiveBudget_nonneg
    have hpb4 : positiveBudget ^ 4 ≤ positiveBudget ^ 4 + 1 := by linarith only
    have hT510 : T ^ 5 ≤ T ^ 10 := pow_le_pow_right₀ hT1 (by decide)
    have hxe : x ^ s2 ≤ x ^ (s2 + 6 * ε / 100) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [C.hε])
    calc (1 + ((a'.natAbs : ℝ) * P_m) / M_lev) * E_B
        ≤ (257 * (a.natAbs : ℝ)) * (12800 * positiveBudget ^ 4 * T ^ 5 * x ^ s2) := by gcongr
      _ = 3289600 * positiveBudget ^ 4 * (a.natAbs : ℝ) * T ^ 5 * 1 * x ^ s2 := by ring
      _ ≤ 10 ^ 12 * (positiveBudget ^ 4 + 1) * (a.natAbs : ℝ) * T ^ 10 * (1 + Real.log x) * x ^ (s2 + 6 * ε / 100) := by
          have hnum : (3289600 : ℝ) ≤ 10 ^ 12 := by norm_num
          gcongr
  have hM2_le : E_M2 ≤ (10 ^ 8 + columnCost positiveBudget) * U2 := by
    have hAp_ub : A_p ≤ 10 * x ^ (ε / 100) := by
      refine max_le (by have hxe1 : 1 ≤ x ^ (ε / 100) := Real.one_le_rpow hx1.le (by linarith only [C.hε]); linarith only [hxe1]) ?_
      have hQpos := C.Q_pos; have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one C.M1
      calc 5 * (M / Q) * (H_cur : ℝ) ≤ 5 * (M / Q) * (2 * (Q / M) * x ^ (ε / 100)) :=
            mul_le_mul_of_nonneg_left C.hH_hi (by positivity)
        _ = 10 * x ^ (ε / 100) := by field_simp [hQpos.ne', hMpos.ne']; ring
    have hAp6 : (A_p + 5) ^ 6 ≤ 15 ^ 6 * x ^ (6 * ε / 100) := by
      have hxe1 : 1 ≤ x ^ (ε / 100) := Real.one_le_rpow hx1.le (by linarith only [C.hε])
      have h15 : A_p + 5 ≤ 15 * x ^ (ε / 100) := by linarith only [hAp_ub, hxe1]
      calc (A_p + 5) ^ 6 ≤ (15 * x ^ (ε / 100)) ^ 6 := by gcongr
        _ = 15 ^ 6 * (x ^ (ε / 100)) ^ 6 := by ring
        _ = 15 ^ 6 * x ^ (6 * ε / 100) := by
            rw [← Real.rpow_natCast (x ^ (ε / 100)) 6, ← Real.rpow_mul hxpos.le]; congr 2; push_cast; ring
    have hlog_YD : 1 + Real.log (2 * Y_pol) + Real.log D_p ≤ 20 * (1 + Real.log x) := by
      have h2Y : 2 * Y_pol ≤ x ^ (8 : ℝ) := by
        have hHx := C.H_le_x
        have h2x : (2 : ℝ) ≤ x := by linarith only [C.hx]
        have hY_le : Y_pol ≤ G_pol * L_uv * (H_cur : ℝ) := by dsimp only [Y_pol]; exact div_le_self (by positivity) ha'1
        calc 2 * Y_pol ≤ x * (x ^ (4 : ℝ) * x ^ (2 : ℝ) * x) := by gcongr; exact hY_le.trans (by gcongr)
          _ = x ^ (8 : ℝ) := by rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_two,
              show (8 : ℝ) = (8 : ℕ) by norm_num, Real.rpow_natCast]; ring
      have hlg1 : Real.log (2 * Y_pol) ≤ 8 * Real.log x :=
        (Real.log_le_log (by positivity) h2Y).trans_eq (Real.log_rpow hxpos 8)
      have hlg2 : Real.log D_p ≤ 6 * Real.log x :=
        (Real.log_le_log (zero_lt_one.trans_le hD_ge1) hD_le_x6).trans_eq (Real.log_rpow hxpos 6)
      linarith only [hlg1, hlg2, hlogx_nn]
    have hGPHL : G_pol * P_m * (H_cur : ℝ) * L_uv * (1 + (H_cur : ℝ) / L_uv) ≤ 2048 * (a.natAbs : ℝ) * x ^ s2 := by
      have hH_le_xh : (H_cur : ℝ) ≤ x ^ h := by rw [hxh_eq]; nlinarith only [ha1, hH1R]
      have hHL2 : 1 + (H_cur : ℝ) / L_uv ≤ 2 := by have := (div_le_one hLuv_pos).mpr hH_le_Luv; linarith only [this]
      calc G_pol * P_m * (H_cur : ℝ) * L_uv * (1 + (H_cur : ℝ) / L_uv)
          ≤ (1024 * (a.natAbs : ℝ) * x ^ (s + n0)) * x ^ pm * x ^ h * x ^ l_uv * 2 := by gcongr
        _ = 2048 * (a.natAbs : ℝ) * (x ^ (s + n0) * x ^ pm * x ^ h * x ^ l_uv) := by ring
        _ = 2048 * (a.natAbs : ℝ) * x ^ s2 := by rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
    have hcc := zero_le_one.trans (columnCost_one positiveBudget)
    have hcc_le : columnCost positiveBudget ≤ 10 ^ 8 + columnCost positiveBudget := by linarith only
    have hpb1 : (1 : ℝ) ≤ positiveBudget ^ 4 + 1 := by linarith only [pow_nonneg positiveBudget_nonneg 4]
    dsimp only [E_M2, U2]; unfold columnBudget
    calc T ^ 5 * (columnCost positiveBudget * T ^ 5 * (1 + Real.log (2 * Y_pol) + Real.log D_p) *
            (A_p + 5) ^ 6 * (G_pol * P_m * (H_cur : ℝ) * L_uv * (1 + (H_cur : ℝ) / L_uv)))
        ≤ T ^ 5 * (columnCost positiveBudget * T ^ 5 * (20 * (1 + Real.log x)) *
            (15 ^ 6 * x ^ (6 * ε / 100)) * (2048 * (a.natAbs : ℝ) * x ^ s2)) := by
          have hlgY0 : 0 ≤ Real.log (2 * Y_pol) := Real.log_nonneg (by linarith only [hY_pol_ge1])
          have hlgD0 : 0 ≤ Real.log D_p := Real.log_nonneg hD_ge1
          gcongr
      _ = columnCost positiveBudget * ((20 * 15 ^ 6 * 2048) * 1 * (a.natAbs : ℝ) * T ^ 10 *
            (1 + Real.log x) * (x ^ s2 * x ^ (6 * ε / 100))) := by ring
      _ ≤ (10 ^ 8 + columnCost positiveBudget) * (10 ^ 12 * (positiveBudget ^ 4 + 1) * (a.natAbs : ℝ) *
            T ^ 10 * (1 + Real.log x) * x ^ (s2 + 6 * ε / 100)) := by
          rw [← Real.rpow_add hxpos]
          have hnum : (20 * 15 ^ 6 * 2048 : ℝ) ≤ 10 ^ 12 := by norm_num
          gcongr
  have hbr := spectral_bracket_le (U1 := U1) (U2 := U2) (C1 := neLConst) (C2 := 10 ^ 8 + columnCost positiveBudget) (G := G_val)
    (by dsimp only [U1]; positivity) (by dsimp only [U2]; positivity) neLConst_pos.le
    (by linarith only [columnCost_one positiveBudget])
    (by dsimp only [G_val]; have hg1 : 1 ≤ x ^ g_exp := Real.one_le_rpow hx1.le (le_max_left _ _); nlinarith only [ha1, hg1])
    hA1_le hM1_le hB1_le hM2_le
  have hsq_U1U2 : Real.sqrt U1 * Real.sqrt U2 ≤
      10 ^ 9 * (positiveBudget ^ 2 + 1) * (a.natAbs : ℝ) * T ^ 8 * (1 + Real.log x) ^ 2 *
        x ^ (s1 / 2 + s2 / 2 + 31 * ε / 1000) := by
    have hpb := positiveBudget_nonneg
    have hpb_sq : positiveBudget ^ 4 + 1 ≤ (positiveBudget ^ 2 + 1) ^ 2 := by nlinarith only [sq_nonneg positiveBudget]
    have ha12 : (a.natAbs : ℝ) ≤ (a.natAbs : ℝ) ^ 2 := (pow_one _).symm.trans_le (pow_le_pow_right₀ ha1 (by decide))
    have hT15 : T ^ 15 ≤ T ^ 16 := pow_le_pow_right₀ hT1 (by decide)
    have hlg34 : (1 + Real.log x) ^ 3 ≤ (1 + Real.log x) ^ 4 := pow_le_pow_right₀ hlog1 (by decide)
    have hprod : U1 * U2 ≤ (10 ^ 9 * (positiveBudget ^ 2 + 1) * (a.natAbs : ℝ) * T ^ 8 * (1 + Real.log x) ^ 2 *
        x ^ (s1 / 2 + s2 / 2 + 31 * ε / 1000)) ^ 2 := by
      dsimp only [U1, U2]
      have hxsq : (x ^ (s1 / 2 + s2 / 2 + 31 * ε / 1000)) ^ 2 = x ^ (s1 + 2 * ε / 1000) * x ^ (s2 + 6 * ε / 100) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hxpos.le, ← Real.rpow_add hxpos]; congr 1; push_cast; ring
      rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, hxsq]
      calc (64000 * T ^ 5 * (1 + Real.log x) ^ 2 * x ^ (s1 + 2 * ε / 1000)) *
            (10 ^ 12 * (positiveBudget ^ 4 + 1) * (a.natAbs : ℝ) * T ^ 10 * (1 + Real.log x) * x ^ (s2 + 6 * ε / 100))
          = (64000 * 10 ^ 12) * (positiveBudget ^ 4 + 1) * (a.natAbs : ℝ) * T ^ 15 * (1 + Real.log x) ^ 3 *
              (x ^ (s1 + 2 * ε / 1000) * x ^ (s2 + 6 * ε / 100)) := by ring
        _ ≤ (10 ^ 9 : ℝ) ^ 2 * (positiveBudget ^ 2 + 1) ^ 2 * (a.natAbs : ℝ) ^ 2 * T ^ 16 * (1 + Real.log x) ^ 4 *
              (x ^ (s1 + 2 * ε / 1000) * x ^ (s2 + 6 * ε / 100)) := by
            have hnum : (64000 * 10 ^ 12 : ℝ) ≤ (10 ^ 9 : ℝ) ^ 2 := by norm_num
            gcongr
        _ = _ := by ring
    rw [← Real.sqrt_mul (by dsimp only [U1]; positivity)]
    exact (Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_sq (by positivity))
  have hlogY : 1 + Real.log (2 * Y_max) ≤ 11 * (1 + Real.log x) := by
    dsimp only [Y_max]
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hxpos 10).ne', Real.log_rpow hxpos]
    have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hlog2, hlogx_nn]
  have hfinal_x : x ^ r * (K / x ^ b) * x ^ (r2 / 2) * x ^ g_exp * x ^ (s1 / 2 + s2 / 2 + 31 * ε / 1000) ≤
      K ^ 2 * L ^ 3 * x ^ (-(75 : ℝ) * ε / 100) := by
    have h1 : x ^ r * (K / x ^ b) * x ^ (r2 / 2) * x ^ g_exp * x ^ (s1 / 2 + s2 / 2 + 31 * ε / 1000) =
        x ^ ((r + k - b + r2 / 2) + g_exp + s1 / 2 + s2 / 2 + 31 * ε / 1000) := by
      rw [← rpow_log_div hx1 hKpos, ← Real.rpow_sub hxpos k b,
        ← Real.rpow_add hxpos r (k - b), ← Real.rpow_add hxpos (r + (k - b)) (r2 / 2),
        ← Real.rpow_add hxpos _ g_exp, ← Real.rpow_add hxpos _ (s1 / 2 + s2 / 2 + 31 * ε / 1000)]
      congr 1; ring
    have h2 : K ^ 2 * L ^ 3 * x ^ (-(75 : ℝ) * ε / 100) = x ^ (2 * k + 3 * l - 75 * ε / 100) := by
      rw [show (2 * k + 3 * l - 75 * ε / 100 : ℝ) = (2 * k + 3 * l) + (-(75 : ℝ) * ε / 100) by ring,
        Real.rpow_add hxpos, Real.rpow_add hxpos,
        show x ^ (2 * k) = (x ^ k) ^ 2 by rw [← Real.rpow_natCast (x ^ k) 2, ← Real.rpow_mul hxpos.le]; push_cast; ring,
        show x ^ (3 * l) = (x ^ l) ^ 3 by rw [← Real.rpow_natCast (x ^ l) 3, ← Real.rpow_mul hxpos.le]; push_cast; ring,
        rpow_log_div hx1 hKpos, rpow_log_div hx1 hLpos]
    rw [h1, h2]
    exact Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [hmodeA_exp, C.hε])
  have hC0_nn : 0 ≤ fixedSourceConstant := zero_le_one.trans fixedSourceConstant_one_le
  have hpref_eq : 40 * M_w ^ 2 * K / (B_min * (K * L)) * C_scale = 1280 * M_w ^ 2 * (K / x ^ b) * x ^ (r2 / 2) := by
    dsimp only [B_min, C_scale]; field_simp [hKpos.ne', hLpos.ne', (Real.rpow_pos_of_pos hxpos b).ne']; ring
  have ha34 : (a.natAbs : ℝ) ^ 3 ≤ (a.natAbs : ℝ) ^ 4 := pow_le_pow_right₀ ha1 (by decide)
  calc (R_cur : ℝ) * ‖∑ q ∈ Idx, _‖
      ≤ (16 * (a.natAbs : ℝ) * x ^ r) *
          ((40 * M_w ^ 2 * K / (B_min * (K * L))) *
            ((10 ^ 20 * fixedSourceConstant ^ 8 * Real.exp 200) * C_scale * (1 + Real.log (2 * Y_max)) *
              (Real.sqrt ((1 + P_l / M_lev) * E_A) * Real.sqrt ((1 + ((a'.natAbs : ℝ) * P_m) / M_lev) * E_B) +
               G_val * Real.sqrt (Real.exp 301000 * (1 + P_l / M_lev) * E_A + E_M1) *
                   Real.sqrt (Real.exp 301000 * (1 + ((a'.natAbs : ℝ) * P_m) / M_lev) * E_B + E_M2)))) :=
        mul_le_mul hR_hi_x hspec (norm_nonneg _) (by positivity)
    _ = (16 * (a.natAbs : ℝ) * x ^ r) *
          ((40 * M_w ^ 2 * K / (B_min * (K * L)) * C_scale) *
            ((10 ^ 20 * fixedSourceConstant ^ 8 * Real.exp 200) * (1 + Real.log (2 * Y_max)) *
              (Real.sqrt ((1 + P_l / M_lev) * E_A) * Real.sqrt ((1 + ((a'.natAbs : ℝ) * P_m) / M_lev) * E_B) +
               G_val * Real.sqrt (Real.exp 301000 * (1 + P_l / M_lev) * E_A + E_M1) *
                   Real.sqrt (Real.exp 301000 * (1 + ((a'.natAbs : ℝ) * P_m) / M_lev) * E_B + E_M2)))) := by ring
    _ ≤ (16 * (a.natAbs : ℝ) * x ^ r) *
          ((1280 * M_w ^ 2 * (K / x ^ b) * x ^ (r2 / 2)) *
            ((10 ^ 20 * fixedSourceConstant ^ 8 * Real.exp 200) * (11 * (1 + Real.log x)) *
              ((1 + Real.sqrt (Real.exp 301000 + neLConst) * Real.sqrt (Real.exp 301000 + (10 ^ 8 + columnCost positiveBudget))) *
                (64 * (a.natAbs : ℝ) * x ^ g_exp) *
                (10 ^ 9 * (positiveBudget ^ 2 + 1) * (a.natAbs : ℝ) * T ^ 8 * (1 + Real.log x) ^ 2 *
                  x ^ (s1 / 2 + s2 / 2 + 31 * ε / 1000))))) := by
          rw [hpref_eq]
          have hbr2 : Real.sqrt ((1 + P_l / M_lev) * E_A) * Real.sqrt ((1 + ((a'.natAbs : ℝ) * P_m) / M_lev) * E_B) +
              G_val * Real.sqrt (Real.exp 301000 * (1 + P_l / M_lev) * E_A + E_M1) *
                Real.sqrt (Real.exp 301000 * (1 + ((a'.natAbs : ℝ) * P_m) / M_lev) * E_B + E_M2) ≤
              (1 + Real.sqrt (Real.exp 301000 + neLConst) * Real.sqrt (Real.exp 301000 + (10 ^ 8 + columnCost positiveBudget))) *
                (64 * (a.natAbs : ℝ) * x ^ g_exp) *
                (10 ^ 9 * (positiveBudget ^ 2 + 1) * (a.natAbs : ℝ) * T ^ 8 * (1 + Real.log x) ^ 2 *
                  x ^ (s1 / 2 + s2 / 2 + 31 * ε / 1000)) := by
            rw [mul_assoc (Real.exp 301000), mul_assoc (Real.exp 301000)]
            refine hbr.trans ?_
            have : G_val = 64 * (a.natAbs : ℝ) * x ^ g_exp := rfl
            rw [mul_assoc _ _ (Real.sqrt U2), this]; gcongr
          gcongr
    _ = ((16 * 1280 * 11 * 64 * 10 ^ 29 : ℝ) * fixedSourceConstant ^ 8 * Real.exp 200 *
          (1 + Real.sqrt (Real.exp 301000 + neLConst) * Real.sqrt (Real.exp 301000 + (10 ^ 8 + columnCost positiveBudget))) *
          (positiveBudget ^ 2 + 1)) * (a.natAbs : ℝ) ^ 3 * M_w ^ 2 * T ^ 8 * (1 + Real.log x) ^ 3 *
          (x ^ r * (K / x ^ b) * x ^ (r2 / 2) * x ^ g_exp * x ^ (s1 / 2 + s2 / 2 + 31 * ε / 1000)) := by ring
    _ ≤ stageBNeConst * (a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T ^ 8 * (1 + Real.log x) ^ 3 *
          (K ^ 2 * L ^ 3 * x ^ (-(75 : ℝ) * ε / 100)) := by
          have hnum : (16 * 1280 * 11 * 64 * 10 ^ 29 : ℝ) ≤ 10 ^ 37 := by norm_num
          have hC_le : (16 * 1280 * 11 * 64 * 10 ^ 29 : ℝ) * fixedSourceConstant ^ 8 * Real.exp 200 *
              (1 + Real.sqrt (Real.exp 301000 + neLConst) * Real.sqrt (Real.exp 301000 + (10 ^ 8 + columnCost positiveBudget))) *
              (positiveBudget ^ 2 + 1) ≤ stageBNeConst := by
            unfold stageBNeConst
            have hfac_nn : 0 ≤ fixedSourceConstant ^ 8 * Real.exp 200 *
                (1 + Real.sqrt (Real.exp 301000 + neLConst) * Real.sqrt (Real.exp 301000 + (10 ^ 8 + columnCost positiveBudget))) *
                (positiveBudget ^ 2 + 1) :=
              mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hC0_nn 8) (Real.exp_pos _).le)
                (add_nonneg zero_le_one (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))
                (add_nonneg (sq_nonneg _) zero_le_one)
            have h1 := mul_le_mul_of_nonneg_right hnum hfac_nn
            linarith only [h1]
          have hstep1 : ((16 * 1280 * 11 * 64 * 10 ^ 29 : ℝ) * fixedSourceConstant ^ 8 * Real.exp 200 *
              (1 + Real.sqrt (Real.exp 301000 + neLConst) * Real.sqrt (Real.exp 301000 + (10 ^ 8 + columnCost positiveBudget))) *
              (positiveBudget ^ 2 + 1)) * (a.natAbs : ℝ) ^ 3 ≤ stageBNeConst * (a.natAbs : ℝ) ^ 4 :=
            mul_le_mul hC_le ha34 (by positivity) stageBNeConst_nonneg
          have hstep2 : (((16 * 1280 * 11 * 64 * 10 ^ 29 : ℝ) * fixedSourceConstant ^ 8 * Real.exp 200 *
              (1 + Real.sqrt (Real.exp 301000 + neLConst) * Real.sqrt (Real.exp 301000 + (10 ^ 8 + columnCost positiveBudget))) *
              (positiveBudget ^ 2 + 1)) * (a.natAbs : ℝ) ^ 3) * (M_w ^ 2 * T ^ 8 * (1 + Real.log x) ^ 3) ≤
              (stageBNeConst * (a.natAbs : ℝ) ^ 4) * (M_w ^ 2 * T ^ 8 * (1 + Real.log x) ^ 3) :=
            mul_le_mul_of_nonneg_right hstep1 (by positivity)
          have hstep3 : ((16 * 1280 * 11 * 64 * 10 ^ 29 : ℝ) * fixedSourceConstant ^ 8 * Real.exp 200 *
              (1 + Real.sqrt (Real.exp 301000 + neLConst) * Real.sqrt (Real.exp 301000 + (10 ^ 8 + columnCost positiveBudget))) *
              (positiveBudget ^ 2 + 1)) * (a.natAbs : ℝ) ^ 3 * M_w ^ 2 * T ^ 8 * (1 + Real.log x) ^ 3 ≤
              stageBNeConst * (a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T ^ 8 * (1 + Real.log x) ^ 3 := by
            simpa only [mul_assoc] using hstep2
          exact mul_le_mul hstep3 hfinal_x (by positivity)
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg stageBNeConst_nonneg (by positivity)) (sq_nonneg _)) (by positivity)) (by positivity))
    _ = _ := by ring



private lemma stageB_block_ne_modeB_bound {a a' : ℤ} {ε c₁ c₂ x Q K L M E T M_w : ℝ}
    {R_cur H_cur k_e0 k_n0 k_S k_l j_m : ℕ} (σ_pos ρ_pos g_hi : Bool) {ω : ℝ}
    {w_rel : ℕ → ℕ → ℕ → ℂ}
    (C : LargeCtx a a' ε c₁ c₂ x Q K L M E T R_cur H_cur ω)
    (hMw : 0 ≤ M_w) (hw : ∀ r e ℓ, ‖w_rel r e ℓ‖ ≤ M_w)
    (hkl : k_l ≤ Nat.log 2 ⌊40 * (R_cur : ℝ) * E ^ 2 / ((2 ^ k_e0 : ℕ) : ℝ) * L * x ^ (ε / 2000)⌋₊ + 1)
    (hPm_act : mScale j_m ≤ 16 * (H_cur : ℝ) *
      max 1 ((E / ((2 ^ k_e0 : ℕ) : ℝ)) * (L / ((2 ^ k_n0 : ℕ) : ℝ))))
    {r e0 n0 s pm p : ℝ}
    (hr_nn : 0 ≤ r) (hr_hi : r ≤ Real.log K / Real.log x + Real.log L / Real.log x - Real.log Q / Real.log x - Real.log E / Real.log x)
    (hR_lo_x : x ^ r ≤ (R_cur : ℝ)) (hR_hi_x : (R_cur : ℝ) ≤ 16 * (a.natAbs : ℝ) * x ^ r)
    (he0_nn : 0 ≤ e0) (he0_hi : e0 ≤ Real.log E / Real.log x)
    (hE0_lo_x : x ^ e0 ≤ ((2 ^ k_e0 : ℕ) : ℝ)) (hE0_hi_x : ((2 ^ k_e0 : ℕ) : ℝ) ≤ 4 * x ^ e0)
    (hn0_nn : 0 ≤ n0) (hre0n0 : r + e0 + n0 ≤ Real.log L / Real.log x)
    (hN0_lo_x : x ^ n0 ≤ ((2 ^ k_n0 : ℕ) : ℝ)) (hN0_hi_x : ((2 ^ k_n0 : ℕ) : ℝ) ≤ 2 * x ^ n0)
    (hs_nn : 0 ≤ s) (hs_hi : s ≤ r + e0)
    (hS0_lo_x : x ^ s ≤ ((2 ^ k_S : ℕ) : ℝ))
    (hLuv_lo_x : (1 / 8 : ℝ) * x ^ ((Real.log E / Real.log x - e0) + (Real.log L / Real.log x - n0)) ≤
      max 1 ((E / ((2 ^ k_e0 : ℕ) : ℝ)) * (L / ((2 ^ k_n0 : ℕ) : ℝ))))
    (hLuv_hi_x : max 1 ((E / ((2 ^ k_e0 : ℕ) : ℝ)) * (L / ((2 ^ k_n0 : ℕ) : ℝ))) ≤
      x ^ ((Real.log E / Real.log x - e0) + (Real.log L / Real.log x - n0)))
    (hpm_nn : 0 ≤ pm) (hpm_hi : pm ≤ Real.log (64 * (a.natAbs : ℝ) * (H_cur : ℝ)) / Real.log x +
      (Real.log E / Real.log x - e0) + (Real.log L / Real.log x - n0))
    (hPm_lo_x : (3 / 4 : ℝ) * x ^ pm ≤ mScale j_m) (hPm_hi_x : mScale j_m ≤ x ^ pm)
    (hp_nn : 0 ≤ p) (hp_hi : p ≤ (r + 2 * (Real.log E / Real.log x) - e0) + Real.log L / Real.log x + ε / 1000)
    (hPl_eq : x ^ p = lScale k_l)
    (hmodeB : pm ≤ (Real.log E / Real.log x - e0) + (Real.log L / Real.log x - n0) ∨
      (Real.log E / Real.log x - e0) + (Real.log L / Real.log x - n0) ≤
        Real.log (64 * (a.natAbs : ℝ) * (H_cur : ℝ)) / Real.log x) :
    (R_cur : ℝ) * ‖∑ q ∈ idxNePart E L R_cur k_e0 k_n0 k_S g_hi,
      ((ArithmeticFunction.moebius q.2 : ℂ) *
        (w_rel q.1.1 q.1.2.1 q.1.2.2.2.1 * star (w_rel q.1.1 q.1.2.2.1 q.1.2.2.2.2))) *
      stageBSlicedSum σ_pos ρ_pos q.2 (K * L) K (lScale k_l) ((a'.natAbs : ℝ) * mScale j_m)
        (B_crt q.1.1 q.1.2.1 q.1.2.2.1)
        (mu_crt q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2)
        (r2_crt q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2)
        (offDiagGm a' ρ_pos H_cur ω (mScale j_m)
          (e1p_crt q.1.2.1 q.1.2.2.1 * l2p_crt q.1.2.2.2.1 q.1.2.2.2.2)
          (e2p_crt q.1.2.1 q.1.2.2.1 * l1p_crt q.1.2.2.2.1 q.1.2.2.2.2))‖ ≤
      stageBNeConst * (a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T ^ 8 * (1 + Real.log x) ^ 3 *
        K ^ 2 * L ^ 3 * x ^ (-(75 : ℝ) * ε / 100) := by
  set Idx := idxNePart E L R_cur k_e0 k_n0 k_S g_hi
  have hx1 := C.x_gt_one
  have hxpos : 0 < x := zero_lt_one.trans hx1
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hlogx_nn : 0 ≤ Real.log x := hlx.le
  have hlog1 : 1 ≤ 1 + Real.log x := by linarith only [hlogx_nn]
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one C.K1
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one C.L1
  have hEpos : 0 < E := lt_of_lt_of_le zero_lt_one C.E1
  have ha_pos : 0 < a.natAbs := Int.natAbs_pos.mpr C.ha
  have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast ha_pos
  have ha'_pos : 0 < a'.natAbs := Int.natAbs_pos.mpr C.ha'
  have ha'_le : (a'.natAbs : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast C.ha'_le
  have hH1R : (1 : ℝ) ≤ (H_cur : ℝ) := by exact_mod_cast C.hH1
  have hT1 := C.hT1
  set E₀ : ℕ := 2 ^ k_e0
  set N₀ : ℕ := 2 ^ k_n0
  set P_l : ℝ := lScale k_l
  set P_m : ℝ := mScale j_m
  have hPl1 : 1 ≤ P_l := one_le_lScale k_l
  have hPl_pos : 0 < P_l := lt_of_lt_of_le zero_lt_one hPl1
  have hPm_pos : 0 < P_m := mScale_pos j_m
  set L_uv : ℝ := max 1 ((E / (E₀ : ℝ)) * (L / (N₀ : ℝ)))
  have R := C.toLogRegime
  set k := Real.log K / Real.log x
  set l := Real.log L / Real.log x
  set e := Real.log E / Real.log x
  set h := Real.log (64 * (a.natAbs : ℝ) * (H_cur : ℝ)) / Real.log x
  set b := r + 2 * e - e0
  set r2 := 2 * l - n0 + 2 * (e - e0)
  set mlev := r2 + s
  set l_uv := (e - e0) + (l - n0)
  set Y_exp := (k + l) + r2 / 2 - (p + pm) / 2
  set z1 := mlev - b
  set z2 := max 0 (mlev - pm)
  set g_exp := max 0 ((2 * Y_exp - z1 - z2) / 4)
  set s1 := r2 + p
  set s2 := max 0 (pm - mlev) + (l + (e - e0) + h + pm + max 0 (h - l_uv))
  have hxh_eq : x ^ h = 64 * (a.natAbs : ℝ) * (H_cur : ℝ) := rpow_log_div hx1 (by positivity)
  have hstruct := logRegime_B_ne_struct R he0_nn he0_hi hn0_nn hre0n0 hs_nn hpm_hi hp_hi
  have hmodeB_exp := logRegime_B_ne_modeB R hr_nn hr_hi he0_nn he0_hi hn0_nn hre0n0 hs_nn hs_hi hpm_nn hpm_hi hp_nn hp_hi hmodeB
  obtain ⟨hY_lo_all, hY_le_xY, hY_le_10, hmod_lo, hC_hi, hZ1_lo, hEA, hM1⟩ :=
    stageB_ne_common_setup σ_pos ρ_pos g_hi C hkl hr_hi hR_lo_x hR_hi_x he0_nn he0_hi
      hE0_lo_x hE0_hi_x hn0_nn hre0n0 hN0_lo_x hN0_hi_x hs_nn hS0_lo_x hpm_nn hpm_hi hPm_lo_x hPm_hi_x hp_nn hp_hi hPl_eq
  set B_min := (1 / 8 : ℝ) * x ^ b
  set C_scale := 4 * (K * L) * x ^ (r2 / 2)
  set M_lev := (1 / 256 : ℝ) * x ^ mlev
  set Y_max := x ^ (10 : ℝ)
  set G_val := 64 * (a.natAbs : ℝ) * x ^ g_exp
  set E_A := 128 * T ^ 3 * x ^ (r2 + p)
  set E_B := 57600 * positiveBudget ^ 4 * T ^ 5 * x ^ (l + (e - e0) + h + pm + max 0 (h - l_uv))
  set E_M1 := 64 * neLConst * T ^ 5 * (1 + Real.log x) ^ 2 * x ^ (s1 + 2 * ε / 1000)
  set E_M2 := 100000000 * (1 + ((a'.natAbs : ℝ) * P_m) / M_lev) * E_B
  have hEB : (∑ item ∈ Idx, ∑ n ∈ DIMellin.frequencyWindow ((a'.natAbs : ℝ) * P_m),
      ‖offDiagGm a' ρ_pos H_cur ω P_m
        (e1p_crt item.1.2.1 item.1.2.2.1 * l2p_crt item.1.2.2.2.1 item.1.2.2.2.2)
        (e2p_crt item.1.2.1 item.1.2.2.1 * l1p_crt item.1.2.2.2.1 item.1.2.2.2.2) n‖ ^ 2) ≤ E_B := by
    have h1 := dyad_S_sum_le (k_S := k_S) C (idxNe E L R_cur k_e0 k_n0 1)
      (fun _ h => (Finset.mem_filter.mp h).1)
      (fun q => (r2_crt q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2).Coprime q.2 ∧
        decide (2 * 2 ^ k_S * 2 ^ k_n0 ≤ q.2 * n0_crt q.1.2.2.2.1 q.1.2.2.2.2) = g_hi)
      (fun lbl => ∑ n ∈ DIMellin.frequencyWindow ((a'.natAbs : ℝ) * P_m),
        ‖offDiagGm a' ρ_pos H_cur ω P_m
          (e1p_crt lbl.2.1 lbl.2.2.1 * l2p_crt lbl.2.2.2.1 lbl.2.2.2.2)
          (e2p_crt lbl.2.1 lbl.2.2.1 * l1p_crt lbl.2.2.2.1 lbl.2.2.2.2) n‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have htau_eb : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 16 * (H_cur : ℝ) * E * L + 2 * P_m → (n.divisors.card : ℝ) ≤ T := by
      intro n _ hn; refine C.htau n (hn.trans ?_)
      have hEx := C.E_le_x; have hHx := C.H_le_x
      have hLx : L ≤ x := (le_mul_of_one_le_left hLpos.le C.K1).trans C.KL_le_x
      have hLuv_x2 : L_uv ≤ x ^ (2 : ℝ) := by
        have he1 : e ≤ 1 := by dsimp only [e]; exact (div_le_one hlx).mpr (Real.log_le_log hEpos hEx)
        have hl1 : l ≤ 1 := by dsimp only [l]; exact (div_le_one hlx).mpr (Real.log_le_log hLpos hLx)
        exact hLuv_hi_x.trans (Real.rpow_le_rpow_of_exponent_le hx1.le (by dsimp only [e, l] at he1 hl1; linarith only [he1, hl1, he0_nn, hn0_nn]))
      have hPm_le : P_m ≤ 16 * x ^ (3 : ℝ) := by
        calc P_m ≤ 16 * (H_cur : ℝ) * L_uv := hPm_act
          _ ≤ 16 * x * x ^ (2 : ℝ) := by gcongr
          _ = 16 * x ^ (3 : ℝ) := by rw [Real.rpow_two, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; ring
      have h16 : (16 : ℝ) ≤ x := C.hx
      have ht1 : 16 * (H_cur : ℝ) * E * L ≤ x ^ (4 : ℝ) := by
        calc 16 * (H_cur : ℝ) * E * L ≤ x * x * x * x := by gcongr
          _ = x ^ (4 : ℝ) := by rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; ring
      have ht2 : 2 * P_m ≤ 2 * x ^ (4 : ℝ) := by
        calc 2 * P_m ≤ 2 * (16 * x ^ (3 : ℝ)) := by linarith only [hPm_le]
          _ ≤ 2 * (x * x ^ (3 : ℝ)) := by gcongr
          _ = 2 * x ^ (4 : ℝ) := by rw [show (3 : ℝ) = (3 : ℕ) by norm_num, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]; ring
      have h3 : 3 * x ^ (4 : ℝ) ≤ x ^ (40 : ℝ) := by
        have h3x : (3 : ℝ) ≤ x := by linarith only [C.hx]
        calc 3 * x ^ (4 : ℝ) ≤ x * x ^ (4 : ℝ) := by gcongr
          _ = x ^ (5 : ℝ) := by rw [show (4 : ℝ) = (4 : ℕ) by norm_num, show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]; ring
          _ ≤ x ^ (40 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
      linarith only [ht1, ht2, h3]
    have heb := eb_ne_bound C.ha' ρ_pos C.E1 C.L1 C.hR1 C.hH1 one_pos hT1 hPm_pos ω htau_eb (k_e0 := k_e0) (k_n0 := k_n0)
    have hH_le_xh : (H_cur : ℝ) ≤ x ^ h := by rw [hxh_eq]; nlinarith only [ha1, hH1R]
    have hHL_ratio : 1 + (H_cur : ℝ) / L_uv ≤ 9 * x ^ (max 0 (h - l_uv)) := by
      have h1' : (H_cur : ℝ) / L_uv ≤ 8 * x ^ (h - l_uv) := by
        rw [Real.rpow_sub hxpos]
        calc (H_cur : ℝ) / L_uv ≤ x ^ h / ((1 / 8 : ℝ) * x ^ l_uv) := div_le_div₀ (by positivity) hH_le_xh (by positivity) hLuv_lo_x
          _ = 8 * (x ^ h / x ^ l_uv) := by ring
      have h2' : 1 ≤ x ^ (max 0 (h - l_uv)) := Real.one_le_rpow hx1.le (le_max_left _ _)
      have h3' : x ^ (h - l_uv) ≤ x ^ (max 0 (h - l_uv)) := Real.rpow_le_rpow_of_exponent_le hx1.le (le_max_right _ _)
      linarith only [h1', h2', h3']
    have hE_div : E / (E₀ : ℝ) ≤ x ^ (e - e0) := by
      rw [Real.rpow_sub hxpos, rpow_log_div hx1 hEpos]
      exact div_le_div_of_nonneg_left hEpos.le (Real.rpow_pos_of_pos hxpos e0) hE0_lo_x
    have hpb := positiveBudget_nonneg
    refine h1.trans ((mul_le_mul_of_nonneg_left heb (by linarith only [hT1])).trans ?_)
    dsimp only [E_B]
    calc T * (6400 * positiveBudget ^ 4 * T ^ 4 * (1 + (H_cur : ℝ) / L_uv) * L * (E / (E₀ : ℝ)) * (H_cur : ℝ) * P_m)
        = 6400 * positiveBudget ^ 4 * T ^ 5 * (1 + (H_cur : ℝ) / L_uv) * (L * (E / (E₀ : ℝ)) * (H_cur : ℝ) * P_m) := by ring
      _ ≤ 6400 * positiveBudget ^ 4 * T ^ 5 * (9 * x ^ (max 0 (h - l_uv))) * (x ^ l * x ^ (e - e0) * x ^ h * x ^ pm) := by
          rw [rpow_log_div hx1 hLpos]; gcongr
      _ = 57600 * positiveBudget ^ 4 * T ^ 5 * (x ^ l * x ^ (e - e0) * x ^ h * x ^ pm * x ^ (max 0 (h - l_uv))) := by ring
      _ = 57600 * positiveBudget ^ 4 * T ^ 5 * x ^ (l + (e - e0) + h + pm + max 0 (h - l_uv)) := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
  let Z₁_fn : OffLabel × ℕ → ℝ := fun q =>
    ((r2_crt q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2 * q.2 : ℕ) : ℝ) / (B_crt q.1.1 q.1.2.1 q.1.2.2.1 : ℝ)
  let Z₂_fn : OffLabel × ℕ → ℝ := fun q =>
    max 1 (((r2_crt q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2 * q.2 : ℕ) : ℝ) / ((a'.natAbs : ℝ) * P_m))
  have hscale : ∀ q ∈ Idx,
      spectralHeight (r2_crt q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2) q.2
        ((K * L) / (q.2 : ℝ)) P_l ((a'.natAbs : ℝ) * P_m) ^ 2 ≤ G_val ^ 4 * (Z₁_fn q * Z₂_fn q) := by
    intro q hq
    have hZ2_lo : (1 / (256 * (a.natAbs : ℝ))) * x ^ z2 ≤ Z₂_fn q := by
      dsimp only [Z₂_fn, z2]
      rcases le_total 0 (mlev - pm) with hge | hlt
      · rw [max_eq_right hge]
        refine le_trans ?_ (le_max_right 1 _)
        rw [Real.rpow_sub hxpos]
        have hden : (a'.natAbs : ℝ) * P_m ≤ (a.natAbs : ℝ) * x ^ pm := mul_le_mul ha'_le hPm_hi_x hPm_pos.le (Nat.cast_nonneg _)
        calc (1 / (256 * (a.natAbs : ℝ))) * (x ^ mlev / x ^ pm)
            = M_lev / ((a.natAbs : ℝ) * x ^ pm) := by dsimp only [M_lev]; ring
          _ ≤ ((r2_crt q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2 * q.2 : ℕ) : ℝ) / ((a'.natAbs : ℝ) * P_m) :=
              div_le_div₀ (by positivity) (hmod_lo q hq) (by positivity) hden
      · rw [max_eq_left hlt, Real.rpow_zero, mul_one]
        exact ((div_le_one (by positivity)).mpr (by linarith only [ha1])).trans (le_max_left _ _)
    have hY_sq : spectralHeight (r2_crt q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2) q.2
        ((K * L) / (q.2 : ℝ)) P_l ((a'.natAbs : ℝ) * P_m) ^ 2 ≤ x ^ (2 * Y_exp) := by
      calc _ ≤ (x ^ Y_exp) ^ 2 := pow_le_pow_left₀ (by unfold spectralHeight; positivity) (hY_le_xY q hq) 2
        _ = x ^ (2 * Y_exp) := by rw [← Real.rpow_natCast (x ^ Y_exp) 2, ← Real.rpow_mul hxpos.le]; push_cast; ring
    have hG4 : 8388608 * (a.natAbs : ℝ) ^ 2 * x ^ (2 * Y_exp - z1 - z2) ≤ G_val ^ 4 := by
      have ha4 : (a.natAbs : ℝ) ^ 2 ≤ (a.natAbs : ℝ) ^ 4 := pow_le_pow_right₀ ha1 (by decide)
      have hx4 : x ^ (2 * Y_exp - z1 - z2) ≤ (x ^ g_exp) ^ 4 := by
        rw [← Real.rpow_natCast (x ^ g_exp) 4, ← Real.rpow_mul hxpos.le]
        exact Real.rpow_le_rpow_of_exponent_le hx1.le (by dsimp only [g_exp]; push_cast; linarith only [le_max_right (0 : ℝ) ((2 * Y_exp - z1 - z2) / 4)])
      dsimp only [G_val]; rw [mul_pow, show (64 * (a.natAbs : ℝ)) ^ 4 = 16777216 * (a.natAbs : ℝ) ^ 4 by ring]
      have hnum : (8388608 : ℝ) ≤ 16777216 := by norm_num
      exact mul_le_mul (mul_le_mul hnum ha4 (by positivity) (by norm_num)) hx4 (by positivity) (by positivity)
    calc _ ≤ x ^ (2 * Y_exp) := hY_sq
      _ = (8388608 * (a.natAbs : ℝ) ^ 2 * x ^ (2 * Y_exp - z1 - z2)) *
            (((1 / (32768 * (a.natAbs : ℝ))) * x ^ z1) * ((1 / (256 * (a.natAbs : ℝ))) * x ^ z2)) := by
          rw [show (2 * Y_exp - z1 - z2) = 2 * Y_exp - (z1 + z2) by ring, Real.rpow_sub hxpos, Real.rpow_add hxpos]
          field_simp [(Nat.cast_pos.mpr ha_pos).ne', (Real.rpow_pos_of_pos hxpos z1).ne', (Real.rpow_pos_of_pos hxpos z2).ne']; ring
      _ ≤ G_val ^ 4 * (Z₁_fn q * Z₂_fn q) :=
          mul_le_mul hG4 (mul_le_mul (hZ1_lo q hq) hZ2_lo (by positivity) (by positivity)) (by positivity) (by positivity)
  have hspec := stageB_family_spectral_bound_varS (B_min := B_min) (C_scale := C_scale)
    (Y_max := Y_max) (G := G_val) (M_lev := M_lev) (E_A := E_A) (E_B := E_B) (E_M1 := E_M1) (E_M2 := E_M2)
    Idx σ_pos ρ_pos
    Prod.snd (fun q => B_crt q.1.1 q.1.2.1 q.1.2.2.1)
    (fun q => mu_crt q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2)
    (fun q => r2_crt q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2)
    (fun q hq => (stageB_ne_item_props ρ_pos g_hi C hR_lo_x hR_hi_x hE0_lo_x hE0_hi_x hN0_lo_x hN0_hi_x hS0_lo_x q hq).1)
    (fun q hq => (stageB_ne_item_props ρ_pos g_hi C hR_lo_x hR_hi_x hE0_lo_x hE0_hi_x hN0_lo_x hN0_hi_x hS0_lo_x q hq).2.1)
    (fun q hq => (stageB_ne_item_props ρ_pos g_hi C hR_lo_x hR_hi_x hE0_lo_x hE0_hi_x hN0_lo_x hN0_hi_x hS0_lo_x q hq).2.2.1)
    (fun q hq => (stageB_ne_item_props ρ_pos g_hi C hR_lo_x hR_hi_x hE0_lo_x hE0_hi_x hN0_lo_x hN0_hi_x hS0_lo_x q hq).2.2.2.1)
    (fun q => (ArithmeticFunction.moebius q.2 : ℂ) *
      (w_rel q.1.1 q.1.2.1 q.1.2.2.2.1 * star (w_rel q.1.1 q.1.2.2.1 q.1.2.2.2.2)))
    (fun q => offDiagGm a' ρ_pos H_cur ω P_m
      (e1p_crt q.1.2.1 q.1.2.2.1 * l2p_crt q.1.2.2.2.1 q.1.2.2.2.2)
      (e2p_crt q.1.2.1 q.1.2.2.1 * l1p_crt q.1.2.2.2.1 q.1.2.2.2.2))
    (mul_pos hKpos hLpos) hKpos hPl_pos (by positivity)
    (by dsimp only [B_min]; positivity) (sq_nonneg M_w)
    (by dsimp only [C_scale]; positivity) (Real.one_le_rpow hx1.le (by norm_num))
    (by dsimp only [G_val]; have hg1 : 1 ≤ x ^ g_exp := Real.one_le_rpow hx1.le (le_max_left _ _); nlinarith only [ha1, hg1])
    (by dsimp only [M_lev]; positivity) (by dsimp only [E_A]; positivity)
    (by have := positiveBudget_nonneg; dsimp only [E_B]; positivity)
    (by have := neLConst_pos; dsimp only [E_M1]; positivity)
    (by have := positiveBudget_nonneg; dsimp only [E_M2, E_B, M_lev]; positivity)
    (fun q hq => (stageB_ne_item_props ρ_pos g_hi C hR_lo_x hR_hi_x hE0_lo_x hE0_hi_x hN0_lo_x hN0_hi_x hS0_lo_x q hq).2.2.2.2.1)
    (fun q _ => by
      rw [norm_mul, norm_mul, norm_star]
      have hmu : ‖(ArithmeticFunction.moebius q.2 : ℂ)‖ ≤ 1 := by
        by_cases hsf : Squarefree q.2
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
        · simp [ArithmeticFunction.moebius, hsf]
      exact (mul_le_of_le_one_left (by positivity) hmu).trans
        (by rw [sq]; exact mul_le_mul (hw _ _ _) (hw _ _ _) (norm_nonneg _) hMw))
    Z₁_fn Z₂_fn
    (fun q hq => by
      have hp := stageB_ne_item_props ρ_pos g_hi C hR_lo_x hR_hi_x hE0_lo_x hE0_hi_x hN0_lo_x hN0_hi_x hS0_lo_x q hq
      have h1 : 0 < r2_crt q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2 * q.2 := Nat.mul_pos (zero_lt_one.trans hp.2.2.1) hp.1
      have h2 := hp.2.1
      dsimp only [Z₁_fn]; positivity)
    (fun _ _ => lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    hY_lo_all (fun q hq => (hY_le_xY q hq).trans (Real.rpow_le_rpow_of_exponent_le hx1.le hY_le_10))
    hmod_lo hC_hi hscale hEA hEB hM1
    (fun τ => fixed_surface_mass_m_twist_varS Idx _ _
      (fun q hq => zero_lt_one.trans (stageB_ne_item_props ρ_pos g_hi C hR_lo_x hR_hi_x hE0_lo_x hE0_hi_x hN0_lo_x hN0_hi_x hS0_lo_x q hq).2.2.1)
      (fun q hq => (stageB_ne_item_props ρ_pos g_hi C hR_lo_x hR_hi_x hE0_lo_x hE0_hi_x hN0_lo_x hN0_hi_x hS0_lo_x q hq).1)
      _ (by positivity) (by dsimp only [M_lev]; positivity) hmod_lo hEB τ)

  set U1 : ℝ := 64000 * T ^ 5 * (1 + Real.log x) ^ 2 * x ^ (s1 + 2 * ε / 1000)
  set U2 : ℝ := 10 ^ 12 * (positiveBudget ^ 4 + 1) * (a.natAbs : ℝ) * T ^ 10 * (1 + Real.log x) * x ^ s2
  have h1P : 1 + P_l / M_lev ≤ 257 * x ^ (ε / 1000) := by
    have h1 : P_l / M_lev = 256 * x ^ (p - mlev) := by dsimp only [M_lev]; rw [Real.rpow_sub hxpos, hPl_eq]; ring
    have h2 : x ^ (p - mlev) ≤ x ^ (ε / 1000) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [hstruct.2.1])
    have h3 : 1 ≤ x ^ (ε / 1000) := Real.one_le_rpow hx1.le (by linarith only [C.hε])
    linarith only [h1, h2, h3]
  have h1Q : 1 + ((a'.natAbs : ℝ) * P_m) / M_lev ≤ 257 * (a.natAbs : ℝ) * x ^ (max 0 (pm - mlev)) := by
    have h1 : ((a'.natAbs : ℝ) * P_m) / M_lev ≤ 256 * (a.natAbs : ℝ) * x ^ (pm - mlev) := by
      dsimp only [M_lev]; rw [Real.rpow_sub hxpos]
      calc (a'.natAbs : ℝ) * P_m / ((1 / 256 : ℝ) * x ^ mlev) ≤ (a.natAbs : ℝ) * x ^ pm / ((1 / 256 : ℝ) * x ^ mlev) := by gcongr
        _ = 256 * (a.natAbs : ℝ) * (x ^ pm / x ^ mlev) := by ring
    have h2 : 1 ≤ (a.natAbs : ℝ) * x ^ (max 0 (pm - mlev)) :=
      one_le_mul_of_one_le_of_one_le ha1 (Real.one_le_rpow hx1.le (le_max_left _ _))
    have h3 : x ^ (pm - mlev) ≤ x ^ (max 0 (pm - mlev)) := Real.rpow_le_rpow_of_exponent_le hx1.le (le_max_right _ _)
    have h4 : 256 * (a.natAbs : ℝ) * x ^ (pm - mlev) ≤ 256 * (a.natAbs : ℝ) * x ^ (max 0 (pm - mlev)) := by gcongr
    linarith only [h1, h2, h4]
  have hA1_le : (1 + P_l / M_lev) * E_A ≤ U1 := by
    have hT35 : T ^ 3 ≤ T ^ 5 := pow_le_pow_right₀ hT1 (by decide)
    have hlg2 : 1 ≤ (1 + Real.log x) ^ 2 := one_le_pow₀ hlog1
    have hxe : x ^ (ε / 1000) * x ^ s1 ≤ x ^ (s1 + 2 * ε / 1000) := by
      rw [← Real.rpow_add hxpos]; exact Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [C.hε])
    calc (1 + P_l / M_lev) * E_A ≤ (257 * x ^ (ε / 1000)) * (128 * T ^ 3 * x ^ s1) := by gcongr
      _ = 32896 * T ^ 3 * 1 * (x ^ (ε / 1000) * x ^ s1) := by ring
      _ ≤ 64000 * T ^ 5 * (1 + Real.log x) ^ 2 * x ^ (s1 + 2 * ε / 1000) := by
          have hnum : (32896 : ℝ) ≤ 64000 := by norm_num
          gcongr
  have hM1_le : E_M1 ≤ neLConst * U1 := by
    have hne := neLConst_pos
    dsimp only [E_M1, U1]
    have hnum : (64 : ℝ) ≤ 64000 := by norm_num
    calc 64 * neLConst * T ^ 5 * (1 + Real.log x) ^ 2 * x ^ (s1 + 2 * ε / 1000)
        = neLConst * (64 * T ^ 5 * (1 + Real.log x) ^ 2 * x ^ (s1 + 2 * ε / 1000)) := by ring
      _ ≤ neLConst * (64000 * T ^ 5 * (1 + Real.log x) ^ 2 * x ^ (s1 + 2 * ε / 1000)) := by gcongr
  have hB1_le : (1 + ((a'.natAbs : ℝ) * P_m) / M_lev) * E_B ≤ U2 := by
    have hpb := positiveBudget_nonneg
    have hpb4 : positiveBudget ^ 4 ≤ positiveBudget ^ 4 + 1 := by linarith only
    have hT510 : T ^ 5 ≤ T ^ 10 := pow_le_pow_right₀ hT1 (by decide)
    dsimp only [U2, E_B, s2]; rw [Real.rpow_add hxpos (max 0 (pm - mlev))]
    calc _ ≤ (257 * (a.natAbs : ℝ) * x ^ (max 0 (pm - mlev))) *
            (57600 * positiveBudget ^ 4 * T ^ 5 * x ^ (l + (e - e0) + h + pm + max 0 (h - l_uv))) := by gcongr
      _ = (257 * 57600) * positiveBudget ^ 4 * (a.natAbs : ℝ) * T ^ 5 * 1 *
            (x ^ (max 0 (pm - mlev)) * x ^ (l + (e - e0) + h + pm + max 0 (h - l_uv))) := by ring
      _ ≤ 10 ^ 12 * (positiveBudget ^ 4 + 1) * (a.natAbs : ℝ) * T ^ 10 * (1 + Real.log x) *
            (x ^ (max 0 (pm - mlev)) * x ^ (l + (e - e0) + h + pm + max 0 (h - l_uv))) := by
          have hnum : (257 * 57600 : ℝ) ≤ 10 ^ 12 := by norm_num
          gcongr
  have hM2_le : E_M2 ≤ (10 ^ 8 + columnCost positiveBudget) * U2 := by
    have hcc := zero_le_one.trans (columnCost_one positiveBudget)
    have h108 : (100000000 : ℝ) ≤ 10 ^ 8 + columnCost positiveBudget := by linarith only [hcc]
    dsimp only [E_M2]; rw [mul_assoc]
    exact mul_le_mul h108 hB1_le (by have := positiveBudget_nonneg; dsimp only [E_B, M_lev]; positivity) (by linarith only [hcc])
  have hbr := spectral_bracket_le (U1 := U1) (U2 := U2) (C1 := neLConst) (C2 := 10 ^ 8 + columnCost positiveBudget) (G := G_val)
    (by dsimp only [U1]; positivity) (by dsimp only [U2]; positivity) neLConst_pos.le
    (by linarith only [columnCost_one positiveBudget])
    (by dsimp only [G_val]; have hg1 : 1 ≤ x ^ g_exp := Real.one_le_rpow hx1.le (le_max_left _ _); nlinarith only [ha1, hg1])
    hA1_le hM1_le hB1_le hM2_le
  have hsq_U1U2 : Real.sqrt U1 * Real.sqrt U2 ≤
      10 ^ 9 * (positiveBudget ^ 2 + 1) * (a.natAbs : ℝ) * T ^ 8 * (1 + Real.log x) ^ 2 *
        x ^ (s1 / 2 + s2 / 2 + ε / 1000) := by
    have hpb := positiveBudget_nonneg
    have hpb_sq : positiveBudget ^ 4 + 1 ≤ (positiveBudget ^ 2 + 1) ^ 2 := by nlinarith only [sq_nonneg positiveBudget]
    have ha12 : (a.natAbs : ℝ) ≤ (a.natAbs : ℝ) ^ 2 := (pow_one _).symm.trans_le (pow_le_pow_right₀ ha1 (by decide))
    have hT15 : T ^ 15 ≤ T ^ 16 := pow_le_pow_right₀ hT1 (by decide)
    have hlg34 : (1 + Real.log x) ^ 3 ≤ (1 + Real.log x) ^ 4 := pow_le_pow_right₀ hlog1 (by decide)
    have hprod : U1 * U2 ≤ (10 ^ 9 * (positiveBudget ^ 2 + 1) * (a.natAbs : ℝ) * T ^ 8 * (1 + Real.log x) ^ 2 *
        x ^ (s1 / 2 + s2 / 2 + ε / 1000)) ^ 2 := by
      dsimp only [U1, U2]
      have hxsq : (x ^ (s1 / 2 + s2 / 2 + ε / 1000)) ^ 2 = x ^ (s1 + 2 * ε / 1000) * x ^ s2 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hxpos.le, ← Real.rpow_add hxpos]; congr 1; push_cast; ring
      rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, hxsq]
      calc (64000 * T ^ 5 * (1 + Real.log x) ^ 2 * x ^ (s1 + 2 * ε / 1000)) *
            (10 ^ 12 * (positiveBudget ^ 4 + 1) * (a.natAbs : ℝ) * T ^ 10 * (1 + Real.log x) * x ^ s2)
          = (64000 * 10 ^ 12) * (positiveBudget ^ 4 + 1) * (a.natAbs : ℝ) * T ^ 15 * (1 + Real.log x) ^ 3 *
              (x ^ (s1 + 2 * ε / 1000) * x ^ s2) := by ring
        _ ≤ (10 ^ 9 : ℝ) ^ 2 * (positiveBudget ^ 2 + 1) ^ 2 * (a.natAbs : ℝ) ^ 2 * T ^ 16 * (1 + Real.log x) ^ 4 *
              (x ^ (s1 + 2 * ε / 1000) * x ^ s2) := by
            have hnum : (64000 * 10 ^ 12 : ℝ) ≤ (10 ^ 9 : ℝ) ^ 2 := by norm_num
            gcongr
        _ = _ := by ring
    rw [← Real.sqrt_mul (by dsimp only [U1]; positivity)]
    exact (Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_sq (by positivity))
  have hlogY : 1 + Real.log (2 * Y_max) ≤ 11 * (1 + Real.log x) := by
    dsimp only [Y_max]
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hxpos 10).ne', Real.log_rpow hxpos]
    have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hlog2, hlogx_nn]
  have hfinal_x : x ^ r * (K / x ^ b) * x ^ (r2 / 2) * x ^ g_exp * x ^ (s1 / 2 + s2 / 2 + ε / 1000) ≤
      K ^ 2 * L ^ 3 * x ^ (-(75 : ℝ) * ε / 100) := by
    have h1 : x ^ r * (K / x ^ b) * x ^ (r2 / 2) * x ^ g_exp * x ^ (s1 / 2 + s2 / 2 + ε / 1000) =
        x ^ ((r + k - b + r2 / 2) + g_exp + s1 / 2 + s2 / 2 + ε / 1000) := by
      rw [← rpow_log_div hx1 hKpos, ← Real.rpow_sub hxpos k b,
        ← Real.rpow_add hxpos r (k - b), ← Real.rpow_add hxpos (r + (k - b)) (r2 / 2),
        ← Real.rpow_add hxpos _ g_exp, ← Real.rpow_add hxpos _ (s1 / 2 + s2 / 2 + ε / 1000)]
      congr 1; ring
    have h2 : K ^ 2 * L ^ 3 * x ^ (-(75 : ℝ) * ε / 100) = x ^ (2 * k + 3 * l - 75 * ε / 100) := by
      rw [show (2 * k + 3 * l - 75 * ε / 100 : ℝ) = (2 * k + 3 * l) + (-(75 : ℝ) * ε / 100) by ring,
        Real.rpow_add hxpos, Real.rpow_add hxpos,
        show x ^ (2 * k) = (x ^ k) ^ 2 by rw [← Real.rpow_natCast (x ^ k) 2, ← Real.rpow_mul hxpos.le]; push_cast; ring,
        show x ^ (3 * l) = (x ^ l) ^ 3 by rw [← Real.rpow_natCast (x ^ l) 3, ← Real.rpow_mul hxpos.le]; push_cast; ring,
        rpow_log_div hx1 hKpos, rpow_log_div hx1 hLpos]
    rw [h1, h2]
    exact Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith only [hmodeB_exp, C.hε])
  have hC0_nn : 0 ≤ fixedSourceConstant := zero_le_one.trans fixedSourceConstant_one_le
  have hpref_eq : 40 * M_w ^ 2 * K / (B_min * (K * L)) * C_scale = 1280 * M_w ^ 2 * (K / x ^ b) * x ^ (r2 / 2) := by
    dsimp only [B_min, C_scale]; field_simp [hKpos.ne', hLpos.ne', (Real.rpow_pos_of_pos hxpos b).ne']; ring
  have ha34 : (a.natAbs : ℝ) ^ 3 ≤ (a.natAbs : ℝ) ^ 4 := pow_le_pow_right₀ ha1 (by decide)
  calc (R_cur : ℝ) * ‖∑ q ∈ Idx, _‖
      ≤ (16 * (a.natAbs : ℝ) * x ^ r) *
          ((40 * M_w ^ 2 * K / (B_min * (K * L))) *
            ((10 ^ 20 * fixedSourceConstant ^ 8 * Real.exp 200) * C_scale * (1 + Real.log (2 * Y_max)) *
              (Real.sqrt ((1 + P_l / M_lev) * E_A) * Real.sqrt ((1 + ((a'.natAbs : ℝ) * P_m) / M_lev) * E_B) +
               G_val * Real.sqrt (Real.exp 301000 * (1 + P_l / M_lev) * E_A + E_M1) *
                   Real.sqrt (Real.exp 301000 * (1 + ((a'.natAbs : ℝ) * P_m) / M_lev) * E_B + E_M2)))) :=
        mul_le_mul hR_hi_x hspec (norm_nonneg _) (by positivity)
    _ = (16 * (a.natAbs : ℝ) * x ^ r) *
          ((40 * M_w ^ 2 * K / (B_min * (K * L)) * C_scale) *
            ((10 ^ 20 * fixedSourceConstant ^ 8 * Real.exp 200) * (1 + Real.log (2 * Y_max)) *
              (Real.sqrt ((1 + P_l / M_lev) * E_A) * Real.sqrt ((1 + ((a'.natAbs : ℝ) * P_m) / M_lev) * E_B) +
               G_val * Real.sqrt (Real.exp 301000 * (1 + P_l / M_lev) * E_A + E_M1) *
                   Real.sqrt (Real.exp 301000 * (1 + ((a'.natAbs : ℝ) * P_m) / M_lev) * E_B + E_M2)))) := by ring
    _ ≤ (16 * (a.natAbs : ℝ) * x ^ r) *
          ((1280 * M_w ^ 2 * (K / x ^ b) * x ^ (r2 / 2)) *
            ((10 ^ 20 * fixedSourceConstant ^ 8 * Real.exp 200) * (11 * (1 + Real.log x)) *
              ((1 + Real.sqrt (Real.exp 301000 + neLConst) * Real.sqrt (Real.exp 301000 + (10 ^ 8 + columnCost positiveBudget))) *
                (64 * (a.natAbs : ℝ) * x ^ g_exp) *
                (10 ^ 9 * (positiveBudget ^ 2 + 1) * (a.natAbs : ℝ) * T ^ 8 * (1 + Real.log x) ^ 2 *
                  x ^ (s1 / 2 + s2 / 2 + ε / 1000))))) := by
          rw [hpref_eq]
          have hbr2 : Real.sqrt ((1 + P_l / M_lev) * E_A) * Real.sqrt ((1 + ((a'.natAbs : ℝ) * P_m) / M_lev) * E_B) +
              G_val * Real.sqrt (Real.exp 301000 * (1 + P_l / M_lev) * E_A + E_M1) *
                Real.sqrt (Real.exp 301000 * (1 + ((a'.natAbs : ℝ) * P_m) / M_lev) * E_B + E_M2) ≤
              (1 + Real.sqrt (Real.exp 301000 + neLConst) * Real.sqrt (Real.exp 301000 + (10 ^ 8 + columnCost positiveBudget))) *
                (64 * (a.natAbs : ℝ) * x ^ g_exp) *
                (10 ^ 9 * (positiveBudget ^ 2 + 1) * (a.natAbs : ℝ) * T ^ 8 * (1 + Real.log x) ^ 2 *
                  x ^ (s1 / 2 + s2 / 2 + ε / 1000)) := by
            rw [mul_assoc (Real.exp 301000), mul_assoc (Real.exp 301000)]
            refine hbr.trans ?_
            have : G_val = 64 * (a.natAbs : ℝ) * x ^ g_exp := rfl
            rw [mul_assoc _ _ (Real.sqrt U2), this]; gcongr
          gcongr
    _ = ((16 * 1280 * 11 * 64 * 10 ^ 29 : ℝ) * fixedSourceConstant ^ 8 * Real.exp 200 *
          (1 + Real.sqrt (Real.exp 301000 + neLConst) * Real.sqrt (Real.exp 301000 + (10 ^ 8 + columnCost positiveBudget))) *
          (positiveBudget ^ 2 + 1)) * (a.natAbs : ℝ) ^ 3 * M_w ^ 2 * T ^ 8 * (1 + Real.log x) ^ 3 *
          (x ^ r * (K / x ^ b) * x ^ (r2 / 2) * x ^ g_exp * x ^ (s1 / 2 + s2 / 2 + ε / 1000)) := by ring
    _ ≤ stageBNeConst * (a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T ^ 8 * (1 + Real.log x) ^ 3 *
          (K ^ 2 * L ^ 3 * x ^ (-(75 : ℝ) * ε / 100)) := by
          have hnum : (16 * 1280 * 11 * 64 * 10 ^ 29 : ℝ) ≤ 10 ^ 37 := by norm_num
          have hC_le : (16 * 1280 * 11 * 64 * 10 ^ 29 : ℝ) * fixedSourceConstant ^ 8 * Real.exp 200 *
              (1 + Real.sqrt (Real.exp 301000 + neLConst) * Real.sqrt (Real.exp 301000 + (10 ^ 8 + columnCost positiveBudget))) *
              (positiveBudget ^ 2 + 1) ≤ stageBNeConst := by
            unfold stageBNeConst
            have hfac_nn : 0 ≤ fixedSourceConstant ^ 8 * Real.exp 200 *
                (1 + Real.sqrt (Real.exp 301000 + neLConst) * Real.sqrt (Real.exp 301000 + (10 ^ 8 + columnCost positiveBudget))) *
                (positiveBudget ^ 2 + 1) :=
              mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hC0_nn 8) (Real.exp_pos _).le)
                (add_nonneg zero_le_one (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))
                (add_nonneg (sq_nonneg _) zero_le_one)
            have h1 := mul_le_mul_of_nonneg_right hnum hfac_nn
            linarith only [h1]
          have hstep1 : ((16 * 1280 * 11 * 64 * 10 ^ 29 : ℝ) * fixedSourceConstant ^ 8 * Real.exp 200 *
              (1 + Real.sqrt (Real.exp 301000 + neLConst) * Real.sqrt (Real.exp 301000 + (10 ^ 8 + columnCost positiveBudget))) *
              (positiveBudget ^ 2 + 1)) * (a.natAbs : ℝ) ^ 3 ≤ stageBNeConst * (a.natAbs : ℝ) ^ 4 :=
            mul_le_mul hC_le ha34 (by positivity) stageBNeConst_nonneg
          have hstep2 : (((16 * 1280 * 11 * 64 * 10 ^ 29 : ℝ) * fixedSourceConstant ^ 8 * Real.exp 200 *
              (1 + Real.sqrt (Real.exp 301000 + neLConst) * Real.sqrt (Real.exp 301000 + (10 ^ 8 + columnCost positiveBudget))) *
              (positiveBudget ^ 2 + 1)) * (a.natAbs : ℝ) ^ 3) * (M_w ^ 2 * T ^ 8 * (1 + Real.log x) ^ 3) ≤
              (stageBNeConst * (a.natAbs : ℝ) ^ 4) * (M_w ^ 2 * T ^ 8 * (1 + Real.log x) ^ 3) :=
            mul_le_mul_of_nonneg_right hstep1 (by positivity)
          have hstep3 : ((16 * 1280 * 11 * 64 * 10 ^ 29 : ℝ) * fixedSourceConstant ^ 8 * Real.exp 200 *
              (1 + Real.sqrt (Real.exp 301000 + neLConst) * Real.sqrt (Real.exp 301000 + (10 ^ 8 + columnCost positiveBudget))) *
              (positiveBudget ^ 2 + 1)) * (a.natAbs : ℝ) ^ 3 * M_w ^ 2 * T ^ 8 * (1 + Real.log x) ^ 3 ≤
              stageBNeConst * (a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T ^ 8 * (1 + Real.log x) ^ 3 := by
            simpa only [mul_assoc] using hstep2
          exact mul_le_mul hstep3 hfinal_x (by positivity)
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg stageBNeConst_nonneg (by positivity)) (sq_nonneg _)) (by positivity)) (by positivity))
    _ = _ := by ring






theorem stageB_block_ne_bound {a a' : ℤ} {ε c₁ c₂ x Q K L M E T M_w : ℝ}
    {R_cur H_cur k_e0 k_n0 k_S k_l j_m : ℕ} (σ_pos ρ_pos g_hi : Bool) {ω : ℝ}
    {w_rel : ℕ → ℕ → ℕ → ℂ}
    (C : LargeCtx a a' ε c₁ c₂ x Q K L M E T R_cur H_cur ω)
    (hMw : 0 ≤ M_w) (hw : ∀ r e ℓ, ‖w_rel r e ℓ‖ ≤ M_w)
    (hkl : k_l ≤ Nat.log 2 ⌊40 * (R_cur : ℝ) * E ^ 2 / ((2 ^ k_e0 : ℕ) : ℝ) * L * x ^ (ε / 2000)⌋₊ + 1) :
    (R_cur : ℝ) * ‖∑ q ∈ idxNePart E L R_cur k_e0 k_n0 k_S g_hi,
      ((ArithmeticFunction.moebius q.2 : ℂ) *
        (w_rel q.1.1 q.1.2.1 q.1.2.2.2.1 * star (w_rel q.1.1 q.1.2.2.1 q.1.2.2.2.2))) *
      stageBSlicedSum σ_pos ρ_pos q.2 (K * L) K (lScale k_l) ((a'.natAbs : ℝ) * mScale j_m)
        (B_crt q.1.1 q.1.2.1 q.1.2.2.1)
        (mu_crt q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2)
        (r2_crt q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2)
        (offDiagGm a' ρ_pos H_cur ω (mScale j_m)
          (e1p_crt q.1.2.1 q.1.2.2.1 * l2p_crt q.1.2.2.2.1 q.1.2.2.2.2)
          (e2p_crt q.1.2.1 q.1.2.2.1 * l1p_crt q.1.2.2.2.1 q.1.2.2.2.2))‖ ≤
      stageBNeConst * (a.natAbs : ℝ) ^ 4 * M_w ^ 2 * T ^ 8 * (1 + Real.log x) ^ 3 *
        K ^ 2 * L ^ 3 * x ^ (-(75 : ℝ) * ε / 100) := by
  set Idx := idxNePart E L R_cur k_e0 k_n0 k_S g_hi
  have hx1 := C.x_gt_one
  have hxpos : 0 < x := zero_lt_one.trans hx1
  have hlogx_nn : 0 ≤ Real.log x := (Real.log_pos hx1).le
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one C.K1
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one C.L1
  have hEpos : 0 < E := lt_of_lt_of_le zero_lt_one C.E1
  have hPm_pos : 0 < mScale j_m := mScale_pos j_m
  set E₀ : ℕ := 2 ^ k_e0
  set N₀ : ℕ := 2 ^ k_n0
  have hE0_pos : (0 : ℝ) < (E₀ : ℝ) := by exact_mod_cast Nat.one_le_pow k_e0 2 (by norm_num)
  have hN0_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast Nat.one_le_pow k_n0 2 (by norm_num)
  set L_uv : ℝ := max 1 ((E / (E₀ : ℝ)) * (L / (N₀ : ℝ)))
  by_cases hne : Idx.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero, mul_zero]
    have := stageBNeConst_nonneg; have := C.hT1; positivity
  by_cases hPm_act : mScale j_m ≤ 16 * (H_cur : ℝ) * L_uv
  swap
  · push Not at hPm_act
    have hzero : (∑ q ∈ Idx,
      ((ArithmeticFunction.moebius q.2 : ℂ) *
        (w_rel q.1.1 q.1.2.1 q.1.2.2.2.1 * star (w_rel q.1.1 q.1.2.2.1 q.1.2.2.2.2))) *
      stageBSlicedSum σ_pos ρ_pos q.2 (K * L) K (lScale k_l) ((a'.natAbs : ℝ) * mScale j_m)
        (B_crt q.1.1 q.1.2.1 q.1.2.2.1)
        (mu_crt q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2)
        (r2_crt q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2)
        (offDiagGm a' ρ_pos H_cur ω (mScale j_m)
          (e1p_crt q.1.2.1 q.1.2.2.1 * l2p_crt q.1.2.2.2.1 q.1.2.2.2.2)
          (e2p_crt q.1.2.1 q.1.2.2.1 * l1p_crt q.1.2.2.2.1 q.1.2.2.2.2))) = 0 := Finset.sum_eq_zero fun q hq => by
      obtain ⟨hpr, hSdvd, hcop, _⟩ := Finset.mem_filter.mp hq
      obtain ⟨hne_m, hS_m⟩ := Finset.mem_product.mp hpr
      obtain ⟨hval, hne_l, he0_m, hn0_m, _, _⟩ := Finset.mem_filter.mp hne_m
      have hS_pos : 0 < q.2 := Nat.lt_of_lt_of_le (Nat.one_le_pow k_S 2 (by norm_num)) (Finset.mem_Ico.mp hS_m).1
      have hmem_S : q.1 ∈ idxNe E L R_cur k_e0 k_n0 q.2 :=
        Finset.mem_filter.mpr ⟨hval, hne_l, he0_m, hn0_m, hSdvd, hcop⟩
      obtain ⟨htb, _, _⟩ := tripleOfNe_props (a := a') ρ_pos C.E1 C.L1 C.hR1 hS_pos hmem_S
      have huv_le : ((e1p_crt q.1.2.1 q.1.2.2.1 * l2p_crt q.1.2.2.2.1 q.1.2.2.2.2 : ℕ) : ℝ) ≤ 4 * L_uv ∧
          ((e2p_crt q.1.2.1 q.1.2.2.1 * l1p_crt q.1.2.2.2.1 q.1.2.2.2.2 : ℕ) : ℝ) ≤ 4 * L_uv := by
        have hu := htb.u₂; have hv := htb.v₂
        unfold tripleOfNe at hu hv; split_ifs at hu hv
        · exact ⟨hu, hv⟩
        · exact ⟨hv, hu⟩
      have hkill : 2 * (H_cur : ℝ) * max ((e1p_crt q.1.2.1 q.1.2.2.1 * l2p_crt q.1.2.2.2.1 q.1.2.2.2.2 : ℕ) : ℝ)
          ((e2p_crt q.1.2.1 q.1.2.2.1 * l1p_crt q.1.2.2.2.1 q.1.2.2.2.2 : ℕ) : ℝ) ≤ mScale j_m := by
        have hmax : max _ _ ≤ 4 * L_uv := max_le huv_le.1 huv_le.2
        have hH_nn : (0 : ℝ) ≤ (H_cur : ℝ) := Nat.cast_nonneg _
        have hLuv_nn : 0 ≤ L_uv := le_trans zero_le_one (le_max_left _ _)
        nlinarith only [hmax, hPm_act, hH_nn, hLuv_nn]
      rw [stageBSlicedSum_eq_zero_of_zero_gm _ _ _ _ _ _ _ _ _ _ _
        (offDiagGm_eq_zero_of_large_Pm C.ha' ρ_pos ω hPm_pos hkill), mul_zero]
    rw [hzero, norm_zero, mul_zero]; have := stageBNeConst_nonneg; have := C.hT1; positivity
  obtain ⟨p₀, hp0⟩ := hne
  obtain ⟨r, e0, n0, s, pm, p, hr_nn, hr_hi, hR_lo_x, hR_hi_x, he0_nn, he0_hi, hE0_lo_x, hE0_hi_x,
    hn0_nn, _hn0_hi, hN0_lo_x, hN0_hi_x, hre0n0, hs_nn, hs_hi, hS0_lo_x, hS0_hi_x,
    hLuv_lo_x, hLuv_hi_x, hpm_nn, hpm_hi, hPm_lo_x, hPm_hi_x, hp_nn, hp_hi, hPl_eq⟩ :=
    h5TripleRoughBFISpectralNe_stageB_ne_exponents g_hi C hkl p₀ hp0 hPm_act
  set h := Real.log (64 * (a.natAbs : ℝ) * (H_cur : ℝ)) / Real.log x
  set l_uv := (Real.log E / Real.log x - e0) + (Real.log L / Real.log x - n0)
  by_cases hA : h ≤ l_uv ∧ l_uv ≤ pm
  · exact stageB_block_ne_modeA_bound σ_pos ρ_pos g_hi C hMw hw hkl hPm_act
      hr_nn hr_hi hR_lo_x hR_hi_x he0_nn he0_hi hE0_lo_x hE0_hi_x
      hn0_nn hre0n0 hN0_lo_x hN0_hi_x hs_nn hs_hi hS0_lo_x hS0_hi_x
      hLuv_lo_x hLuv_hi_x hpm_nn hpm_hi hPm_lo_x hPm_hi_x hp_nn hp_hi hPl_eq hA.1 hA.2
  · have hB' : pm ≤ l_uv ∨ l_uv ≤ h := by
      by_cases h1 : h ≤ l_uv
      · left; exact le_of_not_ge fun h2 => hA ⟨h1, h2⟩
      · right; exact le_of_not_ge h1
    exact stageB_block_ne_modeB_bound σ_pos ρ_pos g_hi C hMw hw hkl hPm_act
      hr_nn hr_hi hR_lo_x hR_hi_x he0_nn he0_hi hE0_lo_x hE0_hi_x
      hn0_nn hre0n0 hN0_lo_x hN0_hi_x hs_nn hs_hi hS0_lo_x
      hLuv_lo_x hLuv_hi_x hpm_nn hpm_hi hPm_lo_x hPm_hi_x hp_nn hp_hi hPl_eq hB'

end
end Conjectures.Goldbach.Maynard11over21.TripleRoughBFISpectralNe
