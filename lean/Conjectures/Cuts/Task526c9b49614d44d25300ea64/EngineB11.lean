import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB10

section
namespace Ap2PowMomentEngine
open Finset Ap2PowWords Ap2PowMomentLaw Ap2PowDilate Ap2PowIntPoly Ap2PowGroupFFT
open Ap2PowSignedOps Ap2PowCoordTransform Ap2PowHistBank Ap2PowScalarChain Ap2PowCoordEngine
open Ap2PowLogShort Ap2PowAtomTuples Ap2PowBinTransfer Ap2PowCoarsePair Ap2PowEdges Ap2PowShortInt Ap2PowResolvedCoarse Ap2PowBoxes

private theorem scalarUpperR_grid_lt76 {k i : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k) (hi : i < NGrid k) :
    scalarUpperR (4194304 / 2 ^ k) 256 518 capB 4 4 (JStart k + ws k * i) < 2 ^ 76 := by
  have hdiv_lt : (JStart k + ws k * i) / 256 + 1 ≤ (8 * jBase k) / 256 + limStage k 8 := by
    have hwi : ws k * i ≤ ws k * (NGrid k - 1) := Nat.mul_le_mul_left _ (by omega)
    have hle_end : JStart k + ws k * i ≤ JEnd k := by dsimp [JEnd]; omega
    have hdiv1 : (JStart k + ws k * i) / 256 ≤ JEnd k / 256 := Nat.div_le_div_right hle_end
    have hdiv2 : JEnd k / 256 + 1 ≤ (8 * jBase k) / 256 + limStage k 8 := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
    omega
  have hterm_lt : ∀ b ∈ range ((JStart k + ws k * i) / 256 + 1),
      (256 * b + 518) * pairConvCount 1 capB (logBin (4194304 / 2 ^ k)) 256 4 4 0 b ≤
        2 ^ 28 * 2 ^ 28 := by
    intro b hb_mem
    have hb' := mem_range.mp hb_mem
    have hjB256 := (scalar_params_ok k hk).2.2.2.2.2.2.1
    by_cases hlo : b < (8 * jBase k) / 256
    · have h0 : pairConvCount 1 capB (logBin (4194304 / 2 ^ k)) 256 4 4 0 b = 0 := by
        rw [pairConvCount_one_conv 256 capB 4 4 b (by decide)]
        unfold fullConvN; apply Finset.sum_eq_zero; intro x _
        have hco0 : ∀ y < (4 * jBase k) / 256,
            coarsenCount 1 capB (logBin (4194304 / 2 ^ k)) 256 4 0 y = 0 := fun y hy => by
          unfold coarsenCount; apply Finset.sum_eq_zero; intro z hz
          have hzt := (mem_Ico.mp hz).2
          have hm4 : 256 * ((4 * jBase k) / 256) = 4 * jBase k :=
            Nat.mul_div_cancel' (dvd_mul_of_dvd_right hjB256 4)
          have : 256 * y + 256 ≤ 4 * jBase k := by
            calc 256 * y + 256 = 256 * (y + 1) := by ring
              _ ≤ 256 * ((4 * jBase k) / 256) := Nat.mul_le_mul_left _ hy
              _ = 4 * jBase k := hm4
          exact count_lo_zero (fun a => (hSupp a).1) (by omega)
        have hoff2 : (8 * jBase k) / 256 = (4 * jBase k) / 256 + (4 * jBase k) / 256 := by
          rw [show 8 * jBase k = 4 * jBase k + 4 * jBase k by ring,
            Nat.add_div_of_dvd_right (dvd_mul_of_dvd_right hjB256 4)]
        by_cases hx4 : x < (4 * jBase k) / 256
        · rw [hco0 x hx4, zero_mul]
        · rw [hco0 (b - x) (by omega), mul_zero]
      rw [h0, mul_zero]; positivity
    · have hm_lt : b - (8 * jBase k) / 256 < limStage k 8 := by omega
      have hs8_eq : pairConvCount 1 capB (logBin (4194304 / 2 ^ k)) 256 4 4 0 b =
          stageFn k 8 (b - (8 * jBase k) / 256) := by
        unfold stageFn
        rw [if_neg (by decide), show stageStride 8 = 256 from rfl,
          show (8 * jBase k) / 256 + (b - (8 * jBase k) / 256) = b by omega]
      have hs8_28 := hb.stage_lt 8 (by decide) (b - (8 * jBase k) / 256)
        (by simpa only [limS, show (8 : ℕ) ≠ 1 by decide, ↓reduceIte] using hm_lt)
      rw [hs8_eq]
      have hb_le : 256 * b + 518 ≤ 2 ^ 28 := by
        have hJmax : ∀ k' ≤ 4, JStart k' + ws k' * NGrid k' ≤ 2 ^ 27 := by decide
        have hws_i : ws k * i ≤ ws k * NGrid k := Nat.mul_le_mul_left _ hi.le
        have hJbnd : JStart k + ws k * i ≤ 2 ^ 27 := by
          have := hJmax k hk
          omega
        have hb_div : b ≤ (JStart k + ws k * i) / 256 := Nat.lt_succ_iff.mp hb'
        have h256b : 256 * b ≤ JStart k + ws k * i :=
          (Nat.mul_le_mul_left _ hb_div).trans (Nat.mul_div_le _ _)
        omega
      exact Nat.mul_le_mul hb_le hs8_28.le
  unfold scalarUpperR
  have hsum_le : ∑ b ∈ range ((JStart k + ws k * i) / 256 + 1),
      (256 * b + 518) * pairConvCount 1 capB (logBin (4194304 / 2 ^ k)) 256 4 4 0 b ≤
      ((8 * jBase k) / 256 + limStage k 8) * (2 ^ 28 * 2 ^ 28) := by
    refine (Finset.sum_le_sum hterm_lt).trans ?_
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hdiv_lt
  have hlim8_le : (8 * jBase k) / 256 + limStage k 8 < 2 ^ 20 := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
  exact hsum_le.trans_lt ((Nat.mul_lt_mul_of_pos_right hlim8_le (by positivity)).trans_eq (by norm_num : 2 ^ 20 * (2 ^ 28 * 2 ^ 28) = 2 ^ 76))

theorem reconstructFromPairs_eq {k : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k)
    {s8_0 : ℕ}
    (hs8_eq : s8_0 = packed 96 (nOutStage k 8 * KStage k 8) (fun i => truncFn (limStage k 8) (stageFn k 8) i))
    {p0 p1 : List (List (ℕ × ℕ))}
    (hp0 : ∀ t ≤ k, PairSoundAt k 0 t (p0.getD t []))
    (hp1 : ∀ t ≤ k, PairSoundAt k 1 t (p1.getD t [])) :
    (reconstructFromPairs k p0 p1 s8_0).length = 2 * 2 ^ k ∧
    ∀ u < 2 * 2 ^ k,
      (reconstructFromPairs k p0 p1 s8_0).getD u (0, 0) =
        (encZ 240 (NGrid k) (fun i => (2 ^ k : ℤ) *
          (shortCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * i)).lo),
         encZ 240 (NGrid k) (fun i => (2 ^ k : ℤ) *
          (shortCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * i)).hi)) := by
  have hN20 := (mom_params_ok k hk 1 (by decide)).2.2.1
  have hN28 : NGrid k < 2 ^ 28 := hN20.trans (by decide)
  have hlt28 : ∀ p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ m < limS k p, stageFn k p m < 2 ^ 28 :=
    fun p hp m hm => hb.stage_lt p (by clear hm; revert p hp; decide) m hm
  have hf_bnd := short1to7_bounds hk hSupp hlt28
  have hB110 : (2 ^ (k + 2) : ℤ) * (2 ^ 110 : ℤ) < (2 ^ (240 - 1) : ℤ) := by
    have : (2 ^ (k + 2) : ℤ) ≤ 2 ^ 6 := pow_le_pow_right₀ (by decide) (by omega)
    linarith [show (2 : ℤ) ^ 6 * 2 ^ 110 < 2 ^ (240 - 1) by norm_num]
  have hget_map : ∀ (lst : List (List (ℕ × ℕ))) (t : ℕ) (f : ℕ × ℕ → ℕ),
      (lst.map (List.map f)).getD t [] = (lst.getD t []).map f := fun lst t f => by
    by_cases ht_len : t < lst.length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem ht_len]
    · have ht_ge : lst.length ≤ t := Nat.le_of_not_lt ht_len
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none ht_ge]
  have hb0_lo : ∀ t ≤ k, EncList 240 (NGrid k) (coordDim t) ((p0.map (List.map Prod.fst)).getD t []) (fwdBlock k 0 t (short1to7Lo k)) :=
    fun t ht => by rw [hget_map]; exact (hp0 t ht).1
  have hb0_hi : ∀ t ≤ k, EncList 240 (NGrid k) (coordDim t) ((p0.map (List.map Prod.snd)).getD t []) (fwdBlock k 0 t (short1to7Hi k)) :=
    fun t ht => by rw [hget_map]; exact (hp0 t ht).2
  have hb1_lo : ∀ t ≤ k, EncList 240 (NGrid k) (coordDim t) ((p1.map (List.map Prod.fst)).getD t []) (fwdBlock k 1 t (short1to7Lo k)) :=
    fun t ht => by rw [hget_map]; exact (hp1 t ht).1
  have hb1_hi : ∀ t ≤ k, EncList 240 (NGrid k) (coordDim t) ((p1.map (List.map Prod.snd)).getD t []) (fwdBlock k 1 t (short1to7Hi k)) :=
    fun t ht => by rw [hget_map]; exact (hp1 t ht).2
  have hinvLo := invFwdW_eq (W := 240) (N := NGrid k) (by decide) hN28 k (fun v hv i => (hf_bnd v hv i).1) hB110
    hb0_lo hb1_lo
  have hinvHi := invFwdW_eq (W := 240) (N := NGrid k) (by decide) hN28 k (fun v hv i => (hf_bnd v hv i).2) hB110
    hb0_hi hb1_hi
  have hs8 := s8Mom_eq_of_eq hk hSupp hs8_eq (fun m hm => hb.stage_lt 8 (by decide) m
    (by simpa only [limS, show (8 : ℕ) ≠ 1 by decide, ↓reduceIte] using hm))
  have hs8_bnd : ∀ i < NGrid k, scalarUpperR (4194304 / 2 ^ k) 256 518 capB 4 4 (JStart k + ws k * i) < 2 ^ 76 :=
    fun i hi => scalarUpperR_grid_lt76 hk hSupp hb hi
  refine ⟨by simp [reconstructFromPairs], fun u hu => ?_⟩
  unfold reconstructFromPairs
  dsimp only
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hu, Option.map_some, Option.getD_some]
  have h2Lo : InBounds 240 (NGrid k) (fun i => 2 * (2 ^ k : ℤ) * short1to7Lo k u i) := fun i _ => by
    have : |2 * (2 ^ k : ℤ) * short1to7Lo k u i| ≤ (2 ^ 5 : ℤ) * 2 ^ 110 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul (by exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by decide) hk) (by norm_num))
        (hf_bnd u hu i).1 (abs_nonneg _) (by positivity)
    exact abs_lt.mp (this.trans_lt (by norm_num : (2 : ℤ) ^ 5 * 2 ^ 110 < 2 ^ (240 - 1))) |> fun ⟨l, r⟩ => ⟨l.le, r⟩
  have h2Hi : InBounds 240 (NGrid k) (fun i => 2 * (2 ^ k : ℤ) * short1to7Hi k u i) := fun i _ => by
    have : |2 * (2 ^ k : ℤ) * short1to7Hi k u i| ≤ (2 ^ 5 : ℤ) * 2 ^ 110 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul (by exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by decide) hk) (by norm_num))
        (hf_bnd u hu i).2 (abs_nonneg _) (by positivity)
    exact abs_lt.mp (this.trans_lt (by norm_num : (2 : ℤ) ^ 5 * 2 ^ 110 < 2 ^ (240 - 1))) |> fun ⟨l, r⟩ => ⟨l.le, r⟩
  have hdivLo := ediv2ZFast_eq (W := 240) (n := NGrid k) (by decide) hN28 h2Lo
    (fun i _ => ⟨(2 ^ k : ℤ) * short1to7Lo k u i, by ring⟩)
  have hdivHi := ediv2ZFast_eq (W := 240) (n := NGrid k) (by decide) hN28 h2Hi
    (fun i _ => ⟨(2 ^ k : ℤ) * short1to7Hi k u i, by ring⟩)
  rw [hinvLo u hu, hinvHi u hu, hdivLo, hdivHi, hs8, scale_pack]
  have hsub_le : ∀ i < NGrid k,
      105 * 2 ^ k * scalarUpperR (4194304 / 2 ^ k) 256 518 capB 4 4 (JStart k + ws k * i) ≤
        ((2 * (2 ^ k : ℤ) * short1to7Lo k u i / 2) + (2 ^ (240 - 1) : ℤ)).toNat := fun i hi => by
    have hs_lt := hs8_bnd i hi
    have h2k : 2 ^ k ≤ 16 := Nat.pow_le_pow_right (by decide) hk
    have hf_ge : -(2 ^ 110 : ℤ) ≤ short1to7Lo k u i := (abs_le.mp (hf_bnd u hu i).1).1
    have hdiv_eq : 2 * (2 ^ k : ℤ) * short1to7Lo k u i / 2 = (2 ^ k : ℤ) * short1to7Lo k u i := by
      rw [mul_assoc, Int.mul_ediv_cancel_left _ (by decide)]
    zify
    rw [Int.toNat_of_nonneg (by linarith [h2Lo i hi, hdiv_eq]), hdiv_eq]
    have h1 : (105 * 2 ^ k * scalarUpperR (4194304 / 2 ^ k) 256 518 capB 4 4 (JStart k + ws k * i) : ℤ) < 2 ^ 87 := by
      have hnat : 105 * 2 ^ k * scalarUpperR (4194304 / 2 ^ k) 256 518 capB 4 4 (JStart k + ws k * i) < 2 ^ 87 := by
        have hlt : 105 * 2 ^ k * scalarUpperR (4194304 / 2 ^ k) 256 518 capB 4 4 (JStart k + ws k * i) < 105 * 16 * 2 ^ 76 := by
          nlinarith [hs_lt, h2k]
        exact hlt.trans (by norm_num)
      exact_mod_cast hnat
    have h2 : -(2 ^ 115 : ℤ) ≤ (2 ^ k : ℤ) * short1to7Lo k u i := by
      have : (2 ^ k : ℤ) ≤ 2 ^ 4 := by exact_mod_cast h2k
      nlinarith
    linarith [show (2 : ℤ) ^ 87 + 2 ^ 115 < 2 ^ (240 - 1) by norm_num]
  refine Prod.ext ?_ ?_
  · rw [encZ, pack_sub 240 (NGrid k) _ _ hsub_le, encZ]
    refine pack_congr 240 (NGrid k) fun i hi => ?_
    have hdiv_eq : 2 * (2 ^ k : ℤ) * short1to7Lo k u i / 2 = (2 ^ k : ℤ) * short1to7Lo k u i := by
      rw [mul_assoc, Int.mul_ediv_cancel_left _ (by decide)]
    have hnn_res : 0 ≤ (2 ^ k : ℤ) *
        (shortCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * i)).lo +
        (2 ^ (240 - 1) : ℤ) := by
      have h1 : (105 * 2 ^ k * scalarUpperR (4194304 / 2 ^ k) 256 518 capB 4 4 (JStart k + ws k * i) : ℤ) ≤
          (2 * (2 ^ k : ℤ) * short1to7Lo k u i / 2 + 2 ^ (240 - 1)) := by
        have hnat : ((105 * 2 ^ k * scalarUpperR (4194304 / 2 ^ k) 256 518 capB 4 4 (JStart k + ws k * i) : ℕ) : ℤ) ≤
            ((2 * (2 ^ k : ℤ) * short1to7Lo k u i / 2 + 2 ^ (240 - 1)).toNat : ℤ) :=
          Int.ofNat_le.mpr (hsub_le i hi)
        rw [Int.toNat_of_nonneg (by linarith [h2Lo i hi, hdiv_eq])] at hnat
        exact_mod_cast hnat
      rw [hdiv_eq] at h1
      have hsub8 := (shortCoarseExact_eq_sub8 (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * i)).1
      have hf_eq : short1to7Lo k u i = (short1to7Box (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * i)).lo := by
        simp [short1to7Lo, hi]
      have hsc_eq : (scalarRowPair (4194304 / 2 ^ k) 256 capB 4 4 (JStart k + ws k * i)).hi =
          (scalarUpperR (4194304 / 2 ^ k) 256 518 capB 4 4 (JStart k + ws k * i) : ℤ) := by
        simp [scalarRowPair]
      simp only [List.getD_eq_getElem?_getD] at hsub8 hf_eq hsc_eq ⊢
      rw [hsub8, mul_sub, hsc_eq, ← hf_eq]
      linarith
    simp only [List.getD_eq_getElem?_getD] at hnn_res ⊢
    zify [hsub_le i hi]
    rw [Int.toNat_of_nonneg (by linarith [h2Lo i hi, hdiv_eq]), Int.toNat_of_nonneg hnn_res, hdiv_eq]
    have hsub8 := (shortCoarseExact_eq_sub8 (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * i)).1
    have hf_eq : short1to7Lo k u i = (short1to7Box (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * i)).lo := by
      simp [short1to7Lo, hi]
    have hsc_eq : (scalarRowPair (4194304 / 2 ^ k) 256 capB 4 4 (JStart k + ws k * i)).hi =
        (scalarUpperR (4194304 / 2 ^ k) 256 518 capB 4 4 (JStart k + ws k * i) : ℤ) := by
      simp [scalarRowPair]
    simp only [List.getD_eq_getElem?_getD] at hsub8 hf_eq hsc_eq ⊢
    rw [hsub8, mul_sub, hsc_eq, ← hf_eq]
    ring
  · rw [encZ, encZ]
    refine pack_congr 240 (NGrid k) fun i hi => ?_
    have hdiv_eq : 2 * (2 ^ k : ℤ) * short1to7Hi k u i / 2 = (2 ^ k : ℤ) * short1to7Hi k u i := by
      rw [mul_assoc, Int.mul_ediv_cancel_left _ (by decide)]
    have hsub8 := (shortCoarseExact_eq_sub8 (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * i)).2
    have hf_eq : short1to7Hi k u i = (short1to7Box (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * i)).hi := by
      simp [short1to7Hi, hi]
    simp only [List.getD_eq_getElem?_getD] at hsub8 hf_eq ⊢
    rw [hdiv_eq, hf_eq, ← hsub8]

theorem reconstructFromPairs_lane_eq {k : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k)
    {s8_0 : ℕ}
    (hs8_eq : s8_0 = packed 96 (nOutStage k 8 * KStage k 8) (fun i => truncFn (limStage k 8) (stageFn k 8) i))
    {p0 p1 : List (List (ℕ × ℕ))}
    (hp0 : ∀ t ≤ k, PairSoundAt k 0 t (p0.getD t []))
    (hp1 : ∀ t ≤ k, PairSoundAt k 1 t (p1.getD t []))
    {u m : ℕ} (hu : u < 2 * 2 ^ k) (hm : m < NGrid k) :
    ((lane 240 m ((reconstructFromPairs k p0 p1 s8_0).getD u (0, 0)).1 : ℤ) - 2 ^ 239 =
      (2 ^ k : ℤ) * (shortCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * m)).lo) ∧
    ((lane 240 m ((reconstructFromPairs k p0 p1 s8_0).getD u (0, 0)).2 : ℤ) - 2 ^ 239 =
      (2 ^ k : ℤ) * (shortCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * m)).hi) := by
  have hget := (reconstructFromPairs_eq hk hSupp hb hs8_eq hp0 hp1).2 u hu
  have hlt28 : ∀ p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ m < limS k p, stageFn k p m < 2 ^ 28 :=
    fun p hp m hm => hb.stage_lt p (by clear hm; revert p hp; decide) m hm
  have hf_bnd := short1to7_bounds hk hSupp hlt28
  have h2k : (2 ^ k : ℤ) ≤ 2 ^ 4 := by exact_mod_cast Nat.pow_le_pow_right (by decide) hk
  have h2k_nn : (0 : ℤ) ≤ 2 ^ k := by positivity
  have hLo_in : InBounds 240 (NGrid k) (fun i => (2 ^ k : ℤ) *
      (shortCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * i)).lo) :=
    fun i hi => by
      have hsub8 := (shortCoarseExact_eq_sub8 (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * i)).1
      have hf_eq : short1to7Lo k u i =
          (short1to7Box (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * i)).lo := by
        simp only [short1to7Lo, hi, ↓reduceIte]
      have hsc_eq : (scalarRowPair (4194304 / 2 ^ k) 256 capB 4 4 (JStart k + ws k * i)).hi =
          (scalarUpperR (4194304 / 2 ^ k) 256 518 capB 4 4 (JStart k + ws k * i) : ℤ) := by
        simp only [scalarRowPair]
      have hfb := abs_le.mp (hf_bnd u hu i).1
      have hs_lt := scalarUpperR_grid_lt76 hk hSupp hb hi
      have hs_nn : (0 : ℤ) ≤ scalarUpperR (4194304 / 2 ^ k) 256 518 capB 4 4 (JStart k + ws k * i) := Int.natCast_nonneg _
      have hs_Z : (scalarUpperR (4194304 / 2 ^ k) 256 518 capB 4 4 (JStart k + ws k * i) : ℤ) < 2 ^ 76 := by exact_mod_cast hs_lt
      have hce_abs : |(shortCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * i)).lo| ≤
          (2 ^ 110 : ℤ) + 105 * 2 ^ 76 := by
        rw [hsub8, hsc_eq, ← hf_eq, abs_le]
        constructor <;> linarith
      have habs : |(2 ^ k : ℤ) * (shortCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * i)).lo| <
          2 ^ (240 - 1) := by
        rw [abs_mul, abs_of_nonneg h2k_nn]
        have h1 : (2 ^ k : ℤ) * |(shortCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * i)).lo| ≤
            2 ^ 4 * ((2 ^ 110 : ℤ) + 105 * 2 ^ 76) :=
          mul_le_mul h2k hce_abs (abs_nonneg _) (by positivity)
        exact h1.trans_lt (by norm_num)
      exact abs_lt.mp habs |> fun ⟨l, r⟩ => ⟨l.le, r⟩
  have hHi_in : InBounds 240 (NGrid k) (fun i => (2 ^ k : ℤ) *
      (shortCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * i)).hi) :=
    fun i hi => by
      have hsub8 := (shortCoarseExact_eq_sub8 (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * i)).2
      have hf_eq : short1to7Hi k u i =
          (short1to7Box (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * i)).hi := by
        simp only [short1to7Hi, hi, ↓reduceIte]
      have habs : |(2 ^ k : ℤ) * (shortCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * i)).hi| <
          2 ^ (240 - 1) := by
        rw [hsub8, ← hf_eq, abs_mul, abs_of_nonneg h2k_nn]
        have h1 : (2 ^ k : ℤ) * |short1to7Hi k u i| ≤ 2 ^ 4 * (2 ^ 110 : ℤ) :=
          mul_le_mul h2k (hf_bnd u hu i).2 (abs_nonneg _) (by positivity)
        exact h1.trans_lt (by norm_num)
      exact abs_lt.mp habs |> fun ⟨l, r⟩ => ⟨l.le, r⟩
  rw [hget]
  dsimp only
  constructor
  · unfold encZ
    rw [lane_packed 240 (NGrid k) _ (encZ_fits (by decide) hLo_in) m, if_pos hm]
    have hnn : (0 : ℤ) ≤ (2 ^ k : ℤ) * (shortCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * m)).lo +
        2 ^ (240 - 1) := (hLo_in m hm).1 |> fun h => by linarith
    rw [Int.toNat_of_nonneg hnn]
    have h239 : (2 ^ (240 - 1) : ℤ) = 2 ^ 239 := by norm_num
    rw [h239]; ring
  · unfold encZ
    rw [lane_packed 240 (NGrid k) _ (encZ_fits (by decide) hHi_in) m, if_pos hm]
    have hnn : (0 : ℤ) ≤ (2 ^ k : ℤ) * (shortCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * m)).hi +
        2 ^ (240 - 1) := (hHi_in m hm).1 |> fun h => by linarith
    rw [Int.toNat_of_nonneg hnn]
    have h239 : (2 ^ (240 - 1) : ℤ) = 2 ^ 239 := by norm_num
    rw [h239]; ring

theorem reconstructWords_eq {k : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    {c1 : List (List ℕ)} (hc1_row : ∀ c < c1NumChunks k, (c1.getD c []).length = 2 * 2 ^ k)
    (hc1_fit : ∀ c < c1NumChunks k, ∀ u < 2 * 2 ^ k, Fits 8 (c1ChunkTiles k c * 2 ^ (19 - k))
      (fun i => count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 1
        ((oddResidues k).getD u 0) (jBase k + c * Kchunk k + i)))
    (hc1_get : ∀ c < c1NumChunks k, ∀ u < 2 * 2 ^ k, (c1.getD c []).getD u 0 =
      packed 8 (c1ChunkTiles k c * 2 ^ (19 - k))
        (fun i => count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 1
          ((oddResidues k).getD u 0) (jBase k + c * Kchunk k + i)))
    (hb : ScalarBounds k) {s8_0 : ℕ}
    (hs8_eq : s8_0 = packed 96 (nOutStage k 8 * KStage k 8) (fun i => truncFn (limStage k 8) (stageFn k 8) i)) :
    (reconstructWords k c1 s8_0).length = 2 * 2 ^ k ∧
    ∀ u < 2 * 2 ^ k,
      (reconstructWords k c1 s8_0).getD u (0, 0) =
        (encZ 240 (NGrid k) (fun i => (2 ^ k : ℤ) *
          (shortCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * i)).lo),
         encZ 240 (NGrid k) (fun i => (2 ^ k : ℤ) *
          (shortCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (JStart k + ws k * i)).hi)) := by
  have hlt28 : ∀ p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ m < limS k p, stageFn k p m < 2 ^ 28 :=
    fun p hp m hm => hb.stage_lt p (by clear hm; revert p hp; decide) m hm
  have hpair_list : ∀ σ t, t ≤ k →
      PairSoundAt k σ t ((channelPairsList k σ (mkBiasPack k) c1).getD t []) := by
    intro σ t ht
    by_cases ht0 : t = 0
    · subst ht0
      simp only [channelPairsList, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
      exact blockPair44_0_eq hk hSupp (runBlock0_sound hk hSupp hc1_row hc1_fit hc1_get hb (σ := σ)) hlt28
    · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      have ht' : t' < k := by omega
      simp only [channelPairsList, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map,
        List.getElem?_range ht', Option.map_some, Option.getD_some]
      exact blockPairs44_pos_eq hk (by omega) ht hSupp
        (runBlockPos_sound hk (by omega) ht hSupp hc1_row hc1_fit hc1_get hb (σ := σ)) hlt28
  exact reconstructFromPairs_eq hk hSupp hb hs8_eq (hpair_list 0) (hpair_list 1)

theorem biasFast_ne_zero {W n : ℕ} (hW : 1 ≤ W) (hn0 : 0 < n) (hn : n < 2 ^ 28) :
    biasFast W n ≠ 0 := by
  rw [biasFast_eq hW hn]
  unfold bias ones
  have h1 : 1 < (1 <<< W : ℕ) := by
    rw [Nat.one_shiftLeft]
    exact Nat.one_lt_two_pow (by omega)
  have hle : (1 <<< W : ℕ) ≤ 1 <<< (W * n) := by
    rw [Nat.one_shiftLeft, Nat.one_shiftLeft]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right W hn0)
  have hones : 0 < (1 <<< (W * n) - 1) / (1 <<< W - 1) :=
    Nat.div_pos (Nat.sub_le_sub_right hle 1) (Nat.sub_pos_of_lt h1)
  have hpow : 0 < (1 <<< (W - 1) : ℕ) := by simp [Nat.shiftLeft_eq]
  exact Nat.ne_of_gt (Nat.mul_pos hones hpow)

def bindF {α β : Type} (x : α) (f : α → β) : β := f x

theorem bindF_apply {α β : Type} (a : α) (f : α → β) (P : β → Prop)
    (h : ∀ x, x = a → P (f x)) : P (bindF a f) := h a rfl

private theorem sum_range_eq_list_sum (n : ℕ) (g : ℕ → ℕ) :
    ∑ i ∈ range n, g i = ((List.range n).map g).sum := by
  induction n with
  | zero => simp
  | succ n ih => simp [Finset.sum_range_succ, List.range_succ, ih]

def extractWinSeg44to30 (K start len c chunk : ℕ) : ℕ :=
  if len = 0 then 0
  else if c < start / K ∨ (start + len - 1) / K < c then 0
  else
    let delta := (1 <<< 43) - (1 <<< 29)
    let cStart := c * K
    let segLo := max start cStart
    let segHi := min (start + len) (cStart + K)
    let inOff := segLo - cStart
    let outOff := segLo - start
    let take := segHi - segLo
    let piece44 := (chunk >>> (44 * inOff)) % (1 <<< (44 * take))
    (compactFast44to30 take (piece44 - onesFast 44 take * delta)) <<< (30 * outOff)

theorem extractWin44to30_eq_sum_segs (dPiece K start len : ℕ) (chunks : List ℕ) :
    extractWin44to30 dPiece K start len chunks =
      if len = 0 then 0
      else
        let c0 := start / K
        let c1 := (start + len - 1) / K
        ((List.range (c1 + 1 - c0)).map fun i =>
          extractWinSeg44to30 K start len (c0 + i) (chunks.getD (c0 + i) 0)).sum := by
  by_cases hl0 : len = 0
  · simp [extractWin44to30, hl0]
  · unfold extractWin44to30
    rw [if_neg hl0, if_neg hl0]
    dsimp only
    have hIcc_eq : Finset.Icc (start / K) ((start + len - 1) / K) =
        Finset.Ico (start / K) ((start + len - 1) / K + 1) := by
      ext c; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc_eq, Finset.sum_Ico_eq_sum_range, sum_range_eq_list_sum]
    refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
    have hi' : i < (start + len - 1) / K + 1 - start / K := List.mem_range.mp hi
    have hge : ¬ (start / K + i < start / K ∨ (start + len - 1) / K < start / K + i) := by omega
    unfold extractWinSeg44to30
    rw [if_neg hl0, if_neg hge]

def lowSumsRem44 (K cut chunk : ℕ) : ℕ × ℕ :=
  if cut % K = 0 then (0, 0) else lowSumsFast44 ((cut % K + 2) / 3) (cut % K) chunk

def lowSumsRange44FromPre (K cut : ℕ) (partials : List (List ℕ)) (rem0 rem1 : ℕ) : ℕ × ℕ :=
  let nFull := cut / K
  let rem := cut % K
  let acc0 := (List.range nFull).foldl (fun (acc : ℕ × ℕ) (c : ℕ) =>
    let row := partials.getD c []
    let s0 := row.getD 0 0
    let s1 := row.getD 1 0
    (acc.1 + s0, acc.2 + (c * K) * s0 + s1)) (0, 0)
  if rem = 0 then acc0
  else (acc0.1 + rem0, acc0.2 + (nFull * K) * rem0 + rem1)

def lowSumsRange44to30FromPre (K cut : ℕ) (partials : List (List ℕ)) (rem0 rem1 : ℕ) : ℕ × ℕ :=
  let (s0, s1) := lowSumsRange44FromPre K cut partials rem0 rem1
  let delta := (1 <<< 43) - (1 <<< 29)
  (s0 - cut * delta, s1 - (cut * (cut - 1) / 2) * delta)

theorem lowSumsRange44to30FromPre_eq {K cut : ℕ} {chunks : List ℕ}
    {partials : List (List ℕ)} {rem0 rem1 : ℕ}
    (hpart : ∀ c < cut / K,
      (partials.getD c []).getD 0 0 = (lowSumsChunk44 K (chunks.getD c 0)).1 ∧
      (partials.getD c []).getD 1 0 = (lowSumsChunk44 K (chunks.getD c 0)).2)
    (hrem : cut % K ≠ 0 →
      rem0 = (lowSumsRem44 K cut (chunks.getD (cut / K) 0)).1 ∧
      rem1 = (lowSumsRem44 K cut (chunks.getD (cut / K) 0)).2) :
    lowSumsRange44to30FromPre K cut partials rem0 rem1 = lowSumsRange44to30 K cut chunks := by
  have hfold : ∀ q ≤ cut / K,
      (List.range q).foldl (fun (acc : ℕ × ℕ) (c : ℕ) =>
        let row := partials.getD c []
        let s0 := row.getD 0 0
        let s1 := row.getD 1 0
        (acc.1 + s0, acc.2 + (c * K) * s0 + s1)) (0, 0) =
      (List.range q).foldl (fun (acc : ℕ × ℕ) (c : ℕ) =>
        let (s0, s1) := lowSumsFast44 ((K + 2) / 3) K (chunks.getD c 0)
        (acc.1 + s0, acc.2 + (c * K) * s0 + s1)) (0, 0) := by
    intro q hq
    induction q with
    | zero => rfl
    | succ q ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih (Nat.le_of_succ_le hq)]
      obtain ⟨h0, h1⟩ := hpart q hq
      unfold lowSumsChunk44 at h0 h1
      dsimp only
      rw [h0, h1]
  unfold lowSumsRange44to30FromPre lowSumsRange44to30 lowSumsRange44FromPre lowSumsRange44
  dsimp only
  simp only [lowSumsFast44With_eq]
  rw [hfold (cut / K) le_rfl]
  by_cases h0 : cut % K = 0
  · simp [h0]
  · obtain ⟨hr0, hr1⟩ := hrem h0
    unfold lowSumsRem44 at hr0 hr1
    rw [if_neg h0] at hr0 hr1
    dsimp only
    rw [if_neg h0, if_neg h0, hr0, hr1]

theorem evalStageMom44SideSplit_pair_pre_eq {k p : ℕ} (hp1 : p ≠ 1) {chunks : List ℕ}
    {low : ℕ × ℕ} {winU : ℕ}
    (hlow : low = lowSumsRange44to30 (KStage k p) (stageW0 k p false) chunks)
    (hwin : winU = extractWin44to30 (dChunk k p) (KStage k p) (stageW0 k p false) (evalStageMom44PairSplitLen k p) chunks) :
    (evalStageMom44SideSplit k p false low.1 low.2 winU,
     evalStageMom44SideSplit k p true low.1 low.2 winU) =
      evalStageMom44Pair k p chunks := by
  unfold evalStageMom44SideSplit evalStageMom44Pair
  dsimp only
  rw [if_neg hp1, hlow]
  by_cases hmod : ws k % stageStride p = 0
  · have hlen : evalStageMom44PairSplitLen k p =
        (stageW0 k p true - stageW0 k p false) + (ws k / stageStride p) * (NGrid k - 1) := by
      unfold evalStageMom44PairSplitLen; dsimp only; rw [if_pos hmod]
    rw [hlen] at hwin
    rw [if_pos hmod]
    simp only [hmod, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true, hwin]
  · have hlen : evalStageMom44PairSplitLen k p =
        max (((stageBase k p false % stageStride p) / ws k + NGrid k - 1) /
              (2 ^ (if stageStride p / ws k = 2 then 1 else if stageStride p / ws k = 4 then 2 else 3)))
          ((stageW0 k p true - stageW0 k p false) +
            ((stageBase k p true % stageStride p) / ws k + NGrid k - 1) /
              (2 ^ (if stageStride p / ws k = 2 then 1 else if stageStride p / ws k = 4 then 2 else 3))) := by
      unfold evalStageMom44PairSplitLen; dsimp only; rw [if_neg hmod]
    rw [hlen] at hwin
    rw [if_neg hmod]
    simp only [hmod, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true, hwin]

theorem stageMom0SideSplitPre_sound {k σ p : ℕ} (hk : k ≤ 4)
    (hp : p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ)) (hp1 : p ≠ 1)
    {xs : List ℕ} (hxs : BlockStage0 k σ p xs)
    (h28 : ∀ m < limS k p, stageFn k p m < 2 ^ 28)
    {partials : List (List ℕ)} {rem0 rem1 winU : ℕ}
    (hpart : ∀ c < stageW0 k p false / KStage k p,
      (partials.getD c []).getD 0 0 = (lowSumsChunk44 (KStage k p) (xs.getD c 0)).1 ∧
      (partials.getD c []).getD 1 0 = (lowSumsChunk44 (KStage k p) (xs.getD c 0)).2)
    (hrem : stageW0 k p false % KStage k p ≠ 0 →
      rem0 = (lowSumsRem44 (KStage k p) (stageW0 k p false) (xs.getD (stageW0 k p false / KStage k p) 0)).1 ∧
      rem1 = (lowSumsRem44 (KStage k p) (stageW0 k p false) (xs.getD (stageW0 k p false / KStage k p) 0)).2)
    (hwin : winU =
      (if evalStageMom44PairSplitLen k p = 0 then 0
       else
         let K := KStage k p
         let start := stageW0 k p false
         let c0 := start / K
         let c1 := (start + evalStageMom44PairSplitLen k p - 1) / K
         ((List.range (c1 + 1 - c0)).map fun i =>
           extractWinSeg44to30 K start (evalStageMom44PairSplitLen k p) (c0 + i) (xs.getD (c0 + i) 0)).sum)) :
    let low := lowSumsRange44to30FromPre (KStage k p) (stageW0 k p false) partials rem0 rem1
    StageMom0Sound k σ p
      (evalStageMom44SideSplit k p false low.1 low.2 winU,
       evalStageMom44SideSplit k p true low.1 low.2 winU) := by
  dsimp only
  have hlow := lowSumsRange44to30FromPre_eq hpart hrem
  have hwin' : winU = extractWin44to30 (dChunk k p) (KStage k p) (stageW0 k p false) (evalStageMom44PairSplitLen k p) xs := by
    rw [hwin, ← extractWin44to30_eq_sum_segs]
  rw [evalStageMom44SideSplit_pair_pre_eq hp1 hlow hwin']
  exact stageMom0_sound hk hp hxs h28

theorem stageMomPosChSideSplitPre_sound {k σ t p u : ℕ} (hk : k ≤ 4) (ht1 : 1 ≤ t) (ht : t ≤ k)
    (hp : p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ)) (hp1 : p ≠ 1) (hu : u < 2 ^ (t - 1))
    {xs : List (List ℕ)} (hxs : BlockStagePos k σ t p xs)
    (h28 : ∀ m < limS k p, stageFn k p m < 2 ^ 28)
    {partials : List (List ℕ)} {rem0 rem1 winU : ℕ}
    (hpart : ∀ c < stageW0 k p false / KStage k p,
      (partials.getD c []).getD 0 0 = (lowSumsChunk44 (KStage k p) ((xs.getD c []).getD u 0)).1 ∧
      (partials.getD c []).getD 1 0 = (lowSumsChunk44 (KStage k p) ((xs.getD c []).getD u 0)).2)
    (hrem : stageW0 k p false % KStage k p ≠ 0 →
      rem0 = (lowSumsRem44 (KStage k p) (stageW0 k p false) ((xs.getD (stageW0 k p false / KStage k p) []).getD u 0)).1 ∧
      rem1 = (lowSumsRem44 (KStage k p) (stageW0 k p false) ((xs.getD (stageW0 k p false / KStage k p) []).getD u 0)).2)
    (hwin : winU =
      (if evalStageMom44PairSplitLen k p = 0 then 0
       else
         let K := KStage k p
         let start := stageW0 k p false
         let c0 := start / K
         let c1 := (start + evalStageMom44PairSplitLen k p - 1) / K
         ((List.range (c1 + 1 - c0)).map fun i =>
           extractWinSeg44to30 K start (evalStageMom44PairSplitLen k p) (c0 + i) ((xs.getD (c0 + i) []).getD u 0)).sum)) :
    let low := lowSumsRange44to30FromPre (KStage k p) (stageW0 k p false) partials rem0 rem1
    StageMomPosChSound k σ t p u
      (evalStageMom44SideSplit k p false low.1 low.2 winU,
       evalStageMom44SideSplit k p true low.1 low.2 winU) := by
  dsimp only
  have hcol : ∀ c, ((xs.map fun row => row.getD u 0).getD c 0) = (xs.getD c []).getD u 0 := fun c => by
    by_cases hcl : c < xs.length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hcl]
    · have hcge : xs.length ≤ c := Nat.le_of_not_lt hcl
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hcge, List.getElem?_eq_none (by simpa using hcge)]
  have hpart' : ∀ c < stageW0 k p false / KStage k p,
      (partials.getD c []).getD 0 0 = (lowSumsChunk44 (KStage k p) ((xs.map fun row => row.getD u 0).getD c 0)).1 ∧
      (partials.getD c []).getD 1 0 = (lowSumsChunk44 (KStage k p) ((xs.map fun row => row.getD u 0).getD c 0)).2 :=
    fun c hc => by rw [hcol c]; exact hpart c hc
  have hrem' : stageW0 k p false % KStage k p ≠ 0 →
      rem0 = (lowSumsRem44 (KStage k p) (stageW0 k p false) ((xs.map fun row => row.getD u 0).getD (stageW0 k p false / KStage k p) 0)).1 ∧
      rem1 = (lowSumsRem44 (KStage k p) (stageW0 k p false) ((xs.map fun row => row.getD u 0).getD (stageW0 k p false / KStage k p) 0)).2 :=
    fun hm => by rw [hcol _]; exact hrem hm
  have hlow := lowSumsRange44to30FromPre_eq hpart' hrem'
  have hwin' : winU = extractWin44to30 (dChunk k p) (KStage k p) (stageW0 k p false) (evalStageMom44PairSplitLen k p) (xs.map fun row => row.getD u 0) := by
    rw [hwin]
    simp_rw [← hcol]
    rw [← extractWin44to30_eq_sum_segs]
  rw [evalStageMom44SideSplit_pair_pre_eq hp1 hlow hwin']
  exact stageMomPosCh_sound hk ht1 ht hp hu hxs h28

def stageMomP1FromPre (k : ℕ) (partials : List (List ℕ)) : List ℕ :=
  let K := KStage k 1
  let cut := c1NumChunks k * K
  let (low0, low1) := lowSumsRange44to30FromPre K cut partials 0 0
  let ones := onesFast 240 (NGrid k)
  [(stageA k 1 false * low0 + low1) * ones,
   (stageA k 1 true  * low0 + low1) * ones]

theorem stageMomP1FromPre_len (k : ℕ) (partials : List (List ℕ)) :
    (stageMomP1FromPre k partials).length = 2 := by
  simp [stageMomP1FromPre]

theorem stageMom0P1FromPre_sound {k σ : ℕ} (hk : k ≤ 4)
    {xs : List ℕ} (hxs : BlockStage0 k σ 1 xs)
    (h28 : ∀ m < limS k 1, stageFn k 1 m < 2 ^ 28)
    {partials : List (List ℕ)}
    (hpart : ∀ c < c1NumChunks k,
      (partials.getD c []).getD 0 0 = (lowSumsChunk44 (KStage k 1) (xs.getD c 0)).1 ∧
      (partials.getD c []).getD 1 0 = (lowSumsChunk44 (KStage k 1) (xs.getD c 0)).2) :
    let m := stageMomP1FromPre k partials
    StageMom0Sound k σ 1 (m.getD 0 0, m.getD 1 0) := by
  have hKpos : 0 < KStage k 1 := (coord_params_ok k hk 1 (by decide)).2.2.2.1
  have hmod0 : (c1NumChunks k * KStage k 1) % KStage k 1 = 0 := Nat.mul_mod_left _ _
  have hdiv : (c1NumChunks k * KStage k 1) / KStage k 1 = c1NumChunks k := Nat.mul_div_cancel _ hKpos
  have hlow := lowSumsRange44to30FromPre_eq (K := KStage k 1) (cut := c1NumChunks k * KStage k 1)
    (chunks := xs) (partials := partials) (rem0 := 0) (rem1 := 0)
    (fun c hc => hpart c (hdiv ▸ hc)) (fun hm => (hm hmod0).elim)
  have hpair : ((stageMomP1FromPre k partials).getD 0 0, (stageMomP1FromPre k partials).getD 1 0) =
      evalStageMom44Pair k 1 xs := by
    dsimp only [stageMomP1FromPre]
    rw [hlow]
    unfold evalStageMom44Pair
    simp
  dsimp only
  rw [hpair]
  exact stageMom0_sound hk (by decide) hxs h28

theorem stageMomPosChP1FromPre_sound {k σ t u : ℕ} (hk : k ≤ 4) (ht1 : 1 ≤ t) (ht : t ≤ k)
    (hu : u < 2 ^ (t - 1)) {xs : List (List ℕ)} (hxs : BlockStagePos k σ t 1 xs)
    (h28 : ∀ m < limS k 1, stageFn k 1 m < 2 ^ 28)
    {partials : List (List ℕ)}
    (hpart : ∀ c < c1NumChunks k,
      (partials.getD c []).getD 0 0 = (lowSumsChunk44 (KStage k 1) ((xs.getD c []).getD u 0)).1 ∧
      (partials.getD c []).getD 1 0 = (lowSumsChunk44 (KStage k 1) ((xs.getD c []).getD u 0)).2) :
    let m := stageMomP1FromPre k partials
    StageMomPosChSound k σ t 1 u (m.getD 0 0, m.getD 1 0) := by
  have hKpos : 0 < KStage k 1 := (coord_params_ok k hk 1 (by decide)).2.2.2.1
  have hmod0 : (c1NumChunks k * KStage k 1) % KStage k 1 = 0 := Nat.mul_mod_left _ _
  have hdiv : (c1NumChunks k * KStage k 1) / KStage k 1 = c1NumChunks k := Nat.mul_div_cancel _ hKpos
  have hcol : ∀ c, ((xs.map fun row => row.getD u 0).getD c 0) = (xs.getD c []).getD u 0 := fun c => by
    by_cases hcl : c < xs.length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hcl]
    · have hcge : xs.length ≤ c := Nat.le_of_not_lt hcl
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hcge, List.getElem?_eq_none (by simpa using hcge)]
  have hlow := lowSumsRange44to30FromPre_eq (K := KStage k 1) (cut := c1NumChunks k * KStage k 1)
    (chunks := xs.map fun row => row.getD u 0) (partials := partials) (rem0 := 0) (rem1 := 0)
    (fun c hc => by rw [hcol c]; exact hpart c (hdiv ▸ hc)) (fun hm => (hm hmod0).elim)
  have hpair : ((stageMomP1FromPre k partials).getD 0 0, (stageMomP1FromPre k partials).getD 1 0) =
      stageMomPosCh k 1 u xs := by
    dsimp only [stageMomP1FromPre, stageMomPosCh]
    rw [hlow]
    unfold evalStageMom44Pair
    simp
  dsimp only
  rw [hpair]
  exact stageMomPosCh_sound hk ht1 ht (by decide) hu hxs h28

def streamChunk2Tail (k c x : ℕ) : List ℕ :=
  let K := KStage k 2
  let W0 := stageW0 k 2 false
  let len := evalStageMom44PairSplitLen k 2
  let (r0, r1) := if c = W0 / K then lowSumsRem44 K W0 x else (0, 0)
  let seg := extractWinSeg44to30 K W0 len c x
  [r0, r1, seg]

def streamChunk3 (k c x : ℕ) : List ℕ :=
  let K := KStage k 3
  let W0 := stageW0 k 3 false
  let len := evalStageMom44PairSplitLen k 3
  let (s0, s1) := if c < W0 / K then lowSumsChunk44 K x else (0, 0)
  let (r0, r1) := if c = W0 / K then lowSumsRem44 K W0 x else (0, 0)
  let seg := extractWinSeg44to30 K W0 len c x
  let co64 := if c < nOutStage k 7 then coarsenTruncChunkZ 6 44 (Kchunk k / 64) (limStage k 7) c x else 0
  [s0, s1, r0, r1, seg, co64]

def streamChunk4 (k c x : ℕ) : List ℕ :=
  let K := KStage k 4
  let W0 := stageW0 k 4 false
  let len := evalStageMom44PairSplitLen k 4
  let (s0, s1) := if c < W0 / K then lowSumsChunk44 K x else (0, 0)
  let (r0, r1) := if c = W0 / K then lowSumsRem44 K W0 x else (0, 0)
  let seg := extractWinSeg44to30 K W0 len c x
  let co4 := if c < nOutStage k 5 then coarsenTruncChunkZ 2 44 (Kchunk k / 4) (limStage k 5) c x else 0
  let co16 := if c < nOutStage k 6 then coarsenTruncChunkZ 4 44 (Kchunk k / 16) (limStage k 6) c x else 0
  let co64 := if c < nOutStage k 7 then coarsenTruncChunkZ 6 44 (Kchunk k / 64) (limStage k 7) c x else 0
  let co256 := if c = 0 then coarsenTruncChunkZ 8 44 (Kchunk k / 256) (limStage k 8) 0 x else 0
  [s0, s1, r0, r1, seg, co4, co16, co64, co256]

theorem streamChunk2Tail_len (k c x : ℕ) : (streamChunk2Tail k c x).length = 3 := by
  simp [streamChunk2Tail]

theorem streamChunk3_len (k c x : ℕ) : (streamChunk3 k c x).length = 6 := by
  simp [streamChunk3]

theorem streamChunk4_len (k c x : ℕ) : (streamChunk4 k c x).length = 9 := by
  simp [streamChunk4]

def stage3Out0 (k : ℕ) (b1 b2 : List ℕ) : List (List ℕ) :=
  bindF (runStage3_0 k b1 b2) fun b3 =>
    let m3 := evalStageMom44Pair k 3 b3
    [[m3.1, m3.2], coarsenTruncListZ 6 44 (Kchunk k / 64) (limStage k 7) b3]

theorem stage3Out0_len (k : ℕ) (b1 b2 : List ℕ) : (stage3Out0 k b1 b2).length = 2 := by
  simp [stage3Out0, bindF]

theorem stage3Out0_sound {k σ : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k) {b1 b2 : List ℕ}
    (hb1 : BlockStage0 k σ 1 b1) (hb2 : BlockStage0 k σ 2 b2) :
    let o := stage3Out0 k b1 b2
    StageMom0Sound k σ 3 ((o.getD 0 []).getD 0 0, (o.getD 0 []).getD 1 0) ∧
    BlockStage0 k σ 3 (runStage3_0 k b1 b2) ∧
    o.getD 1 [] = coarsenTruncListZ 6 44 (Kchunk k / 64) (limStage k 7) (runStage3_0 k b1 b2) := by
  have hb3 := stage3_1D_sound hk hSupp hb hb1 hb2
  have h28 : ∀ m < limS k 3, stageFn k 3 m < 2 ^ 28 := fun m hm => hb.stage_lt 3 (by decide) m hm
  have hm3 := stageMom0_sound hk (by decide) hb3 h28
  unfold stageMom0 at hm3
  exact ⟨by simpa [stage3Out0, bindF] using hm3, hb3, by simp [stage3Out0, bindF]⟩

def stage4Out0 (k : ℕ) (b2 : List ℕ) : List (List ℕ) :=
  bindF (runStage4_0 k b2) fun b4 =>
    let m4 := evalStageMom44Pair k 4 b4
    [[m4.1, m4.2],
     coarsenTruncListZ 2 44 (Kchunk k / 4) (limStage k 5) b4,
     coarsenTruncListZ 4 44 (Kchunk k / 16) (limStage k 6) b4,
     coarsenTruncListZ 6 44 (Kchunk k / 64) (limStage k 7) b4,
     [coarsenTruncChunkZ 8 44 (Kchunk k / 256) (limStage k 8) 0 (b4.getD 0 0)]]

theorem stage4Out0_len (k : ℕ) (b2 : List ℕ) : (stage4Out0 k b2).length = 5 := by
  simp [stage4Out0, bindF]

theorem stage4Out0_sound {k σ : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k) {b2 : List ℕ} (hb2 : BlockStage0 k σ 2 b2) :
    let o := stage4Out0 k b2
    StageMom0Sound k σ 4 ((o.getD 0 []).getD 0 0, (o.getD 0 []).getD 1 0) ∧
    BlockStage0 k σ 4 (runStage4_0 k b2) ∧
    o.getD 1 [] = coarsenTruncListZ 2 44 (Kchunk k / 4) (limStage k 5) (runStage4_0 k b2) ∧
    o.getD 2 [] = coarsenTruncListZ 4 44 (Kchunk k / 16) (limStage k 6) (runStage4_0 k b2) ∧
    o.getD 3 [] = coarsenTruncListZ 6 44 (Kchunk k / 64) (limStage k 7) (runStage4_0 k b2) ∧
    (o.getD 4 []).getD 0 0 = coarsenTruncChunkZ 8 44 (Kchunk k / 256) (limStage k 8) 0 ((runStage4_0 k b2).getD 0 0) := by
  have hb4 := stage4_1D_sound hk hSupp hb hb2
  have h28 : ∀ m < limS k 4, stageFn k 4 m < 2 ^ 28 := fun m hm => hb.stage_lt 4 (by decide) m hm
  have hm4 := stageMom0_sound hk (by decide) hb4 h28
  unfold stageMom0 at hm4
  exact ⟨by simpa [stage4Out0, bindF] using hm4, hb4, by simp [stage4Out0, bindF],
    by simp [stage4Out0, bindF], by simp [stage4Out0, bindF], by simp [stage4Out0, bindF]⟩

def stageMomPosRange (k p u0 len : ℕ) (xs : List (List ℕ)) : List ℕ :=
  (List.range len).flatMap fun i =>
    let pr := evalStageMom44Pair k p (xs.map fun r => r.getD (u0 + i) 0)
    [pr.1, pr.2]

theorem stageMomPosRange_len (k p u0 len : ℕ) (xs : List (List ℕ)) :
    (stageMomPosRange k p u0 len xs).length = 2 * len := by
  induction len with
  | zero => simp [stageMomPosRange]
  | succ len ih =>
    unfold stageMomPosRange at ih ⊢
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp; omega

theorem stageMomPosRange_getD (k p u0 len : ℕ) (xs : List (List ℕ)) {i : ℕ} (hi : i < len) :
    ((stageMomPosRange k p u0 len xs).getD (2 * i) 0,
     (stageMomPosRange k p u0 len xs).getD (2 * i + 1) 0) =
      stageMomPosCh k p (u0 + i) xs := by
  induction len with
  | zero => omega
  | succ len ih =>
    unfold stageMomPosRange
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hlen : (stageMomPosRange k p u0 len xs).length = 2 * len := stageMomPosRange_len k p u0 len xs
    by_cases hlt : i < len
    · have h1 : 2 * i < (stageMomPosRange k p u0 len xs).length := by omega
      have h2 : 2 * i + 1 < (stageMomPosRange k p u0 len xs).length := by omega
      change ((stageMomPosRange k p u0 len xs ++ [_, _]).getD (2 * i) 0,
              (stageMomPosRange k p u0 len xs ++ [_, _]).getD (2 * i + 1) 0) = _
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left h1, List.getElem?_append_left h2]
      exact ih hlt
    · have hieq : i = len := by omega
      subst hieq
      change ((stageMomPosRange k p u0 i xs ++ [_, _]).getD (2 * i) 0,
              (stageMomPosRange k p u0 i xs ++ [_, _]).getD (2 * i + 1) 0) = _
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      rw [hlen, show 2 * i - 2 * i = 0 by omega, show 2 * i + 1 - 2 * i = 1 by omega]
      simp [stageMomPosCh]

theorem stageMomPosRange_sound {k σ t p u0 len : ℕ} (hk : k ≤ 4) (ht1 : 1 ≤ t) (ht : t ≤ k)
    (hp : p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ)) (hle : u0 + len ≤ 2 ^ (t - 1))
    {xs : List (List ℕ)} (hxs : BlockStagePos k σ t p xs)
    (h28 : ∀ m < limS k p, stageFn k p m < 2 ^ 28) :
    ∀ i < len, StageMomPosChSound k σ t p (u0 + i)
      ((stageMomPosRange k p u0 len xs).getD (2 * i) 0,
       (stageMomPosRange k p u0 len xs).getD (2 * i + 1) 0) := fun i hi => by
  rw [stageMomPosRange_getD k p u0 len xs hi]
  exact stageMomPosCh_sound hk ht1 ht hp (by omega) hxs h28

def stage3OutPos (k t : ℕ) (b1 b2 : List (List ℕ)) : List (List ℕ) :=
  bindF (runStage3_pos k t b1 b2) fun b3 =>
    let m3 := stageMomPosRange k 3 0 (2 ^ (t - 1)) b3
    m3 :: coarsenTruncVecZ 6 44 (Kchunk k / 64) (limStage k 7) b3

theorem stage3OutPos_len (k t : ℕ) (b1 b2 : List (List ℕ)) :
    0 < (stage3OutPos k t b1 b2).length := by
  simp [stage3OutPos, bindF]

theorem stage3OutPos_sound {k σ t : ℕ} (hk : k ≤ 4) (ht1 : 1 ≤ t) (ht : t ≤ k)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k) {b1 b2 : List (List ℕ)}
    (hb1 : BlockStagePos k σ t 1 b1) (hb2 : BlockStagePos k σ t 2 b2) :
    let o := stage3OutPos k t b1 b2
    (∀ u < 2 ^ (t - 1), StageMomPosChSound k σ t 3 u
      ((o.getD 0 []).getD (2 * u) 0, (o.getD 0 []).getD (2 * u + 1) 0)) ∧
    BlockStagePos k σ t 3 (runStage3_pos k t b1 b2) ∧
    o.tail = coarsenTruncVecZ 6 44 (Kchunk k / 64) (limStage k 7) (runStage3_pos k t b1 b2) := by
  have hb3 := stage3Vec_sound hk ht1 ht hSupp hb hb1 hb2
  have h28 : ∀ m < limS k 3, stageFn k 3 m < 2 ^ 28 := fun m hm => hb.stage_lt 3 (by decide) m hm
  have hm3 := stageMomPosRange_sound hk ht1 ht (by decide) (u0 := 0) (len := 2 ^ (t - 1)) (by omega) hb3 h28
  refine ⟨fun u hu => ?_, hb3, by simp [stage3OutPos, bindF]⟩
  have h0 := hm3 u hu
  simpa [stage3OutPos, bindF] using h0

def stage4OutPos (k t : ℕ) (b2 : List (List ℕ)) : List (List (List ℕ)) :=
  bindF (runStage4_pos k t b2) fun b4 =>
    let m4 := stageMomPosRange k 4 0 (2 ^ (t - 1)) b4
    [[m4],
     coarsenTruncVecZ 2 44 (Kchunk k / 4) (limStage k 5) b4,
     coarsenTruncVecZ 4 44 (Kchunk k / 16) (limStage k 6) b4,
     coarsenTruncVecZ 6 44 (Kchunk k / 64) (limStage k 7) b4]

theorem stage4OutPos_len (k t : ℕ) (b2 : List (List ℕ)) :
    (stage4OutPos k t b2).length = 4 := by
  simp [stage4OutPos, bindF]

theorem stage4OutPos_sound {k σ t : ℕ} (hk : k ≤ 4) (ht1 : 1 ≤ t) (ht : t ≤ k)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k) {b2 : List (List ℕ)} (hb2 : BlockStagePos k σ t 2 b2) :
    let o := stage4OutPos k t b2
    (∀ u < 2 ^ (t - 1), StageMomPosChSound k σ t 4 u
      (((o.getD 0 []).getD 0 []).getD (2 * u) 0,
       ((o.getD 0 []).getD 0 []).getD (2 * u + 1) 0)) ∧
    BlockStagePos k σ t 4 (runStage4_pos k t b2) ∧
    o.getD 1 [] = coarsenTruncVecZ 2 44 (Kchunk k / 4) (limStage k 5) (runStage4_pos k t b2) ∧
    o.getD 2 [] = coarsenTruncVecZ 4 44 (Kchunk k / 16) (limStage k 6) (runStage4_pos k t b2) ∧
    o.getD 3 [] = coarsenTruncVecZ 6 44 (Kchunk k / 64) (limStage k 7) (runStage4_pos k t b2) := by
  have hb4 := stage4Vec_sound hk ht1 ht hSupp hb hb2
  have h28 : ∀ m < limS k 4, stageFn k 4 m < 2 ^ 28 := fun m hm => hb.stage_lt 4 (by decide) m hm
  have hm4 := stageMomPosRange_sound hk ht1 ht (by decide) (u0 := 0) (len := 2 ^ (t - 1)) (by omega) hb4 h28
  refine ⟨fun u hu => ?_, hb4, by simp [stage4OutPos, bindF], by simp [stage4OutPos, bindF], by simp [stage4OutPos, bindF]⟩
  have h0 := hm4 u hu
  simpa [stage4OutPos, bindF] using h0

def combineFlatMoms0 (bp : BiasPack) (m1 m2 m3 m4 m5 m6 m7 : List ℕ) : List (ℕ × ℕ) :=
  [combineStageMoms0 bp (m1.getD 0 0, m1.getD 1 0) (m2.getD 0 0, m2.getD 1 0)
    (m3.getD 0 0, m3.getD 1 0) (m4.getD 0 0, m4.getD 1 0) (m5.getD 0 0, m5.getD 1 0)
    (m6.getD 0 0, m6.getD 1 0) (m7.getD 0 0, m7.getD 1 0)]

theorem combineFlatMoms0_sound {k σ : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    {m1 m2 m3 m4 m5 m6 m7 : List ℕ}
    (hm1 : StageMom0Sound k σ 1 (m1.getD 0 0, m1.getD 1 0))
    (hm2 : StageMom0Sound k σ 2 (m2.getD 0 0, m2.getD 1 0))
    (hm3 : StageMom0Sound k σ 3 (m3.getD 0 0, m3.getD 1 0))
    (hm4 : StageMom0Sound k σ 4 (m4.getD 0 0, m4.getD 1 0))
    (hm5 : StageMom0Sound k σ 5 (m5.getD 0 0, m5.getD 1 0))
    (hm6 : StageMom0Sound k σ 6 (m6.getD 0 0, m6.getD 1 0))
    (hm7 : StageMom0Sound k σ 7 (m7.getD 0 0, m7.getD 1 0))
    (hlt28 : ∀ p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ m < limS k p, stageFn k p m < 2 ^ 28) :
    PairSoundAt k σ 0 (combineFlatMoms0 (mkBiasPack k) m1 m2 m3 m4 m5 m6 m7) :=
  combineStageMoms0_sound hk hSupp hm1 hm2 hm3 hm4 hm5 hm6 hm7 hlt28

def combineFlatMomsPos (t : ℕ) (bp : BiasPack) (m1 m2 m3 m4 m5 m6 m7 : List ℕ) : List (ℕ × ℕ) :=
  (List.range (2 ^ (t - 1))).map fun u =>
    combineStageMoms0 bp
      (m1.getD (2 * u) 0, m1.getD (2 * u + 1) 0)
      (m2.getD (2 * u) 0, m2.getD (2 * u + 1) 0)
      (m3.getD (2 * u) 0, m3.getD (2 * u + 1) 0)
      (m4.getD (2 * u) 0, m4.getD (2 * u + 1) 0)
      (m5.getD (2 * u) 0, m5.getD (2 * u + 1) 0)
      (m6.getD (2 * u) 0, m6.getD (2 * u + 1) 0)
      (m7.getD (2 * u) 0, m7.getD (2 * u + 1) 0)

theorem combineFlatMomsPos_sound {k σ t : ℕ} (hk : k ≤ 4) (ht1 : 1 ≤ t) (ht : t ≤ k)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    {m1 m2 m3 m4 m5 m6 m7 : List ℕ}
    (hm1 : ∀ u < 2 ^ (t - 1), StageMomPosChSound k σ t 1 u (m1.getD (2 * u) 0, m1.getD (2 * u + 1) 0))
    (hm2 : ∀ u < 2 ^ (t - 1), StageMomPosChSound k σ t 2 u (m2.getD (2 * u) 0, m2.getD (2 * u + 1) 0))
    (hm3 : ∀ u < 2 ^ (t - 1), StageMomPosChSound k σ t 3 u (m3.getD (2 * u) 0, m3.getD (2 * u + 1) 0))
    (hm4 : ∀ u < 2 ^ (t - 1), StageMomPosChSound k σ t 4 u (m4.getD (2 * u) 0, m4.getD (2 * u + 1) 0))
    (hm5 : ∀ u < 2 ^ (t - 1), StageMomPosChSound k σ t 5 u (m5.getD (2 * u) 0, m5.getD (2 * u + 1) 0))
    (hm6 : ∀ u < 2 ^ (t - 1), StageMomPosChSound k σ t 6 u (m6.getD (2 * u) 0, m6.getD (2 * u + 1) 0))
    (hm7 : ∀ u < 2 ^ (t - 1), StageMomPosChSound k σ t 7 u (m7.getD (2 * u) 0, m7.getD (2 * u + 1) 0))
    (hlt28 : ∀ p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ m < limS k p, stageFn k p m < 2 ^ 28) :
    PairSoundAt k σ t (combineFlatMomsPos t (mkBiasPack k) m1 m2 m3 m4 m5 m6 m7) := by
  refine combineStageMomsPos_of_ch_sound hk ht1 ht hSupp hm1 hm2 hm3 hm4 hm5 hm6 hm7 hlt28
    (by simp [combineFlatMomsPos]) fun u hu => ?_
  unfold combineFlatMomsPos
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu, Option.map_some, Option.getD_some]

def streamChunkMomLit (K W0 len c x : ℕ) : List ℕ :=
  let s := if c < W0 / K then lowSumsChunk44 K x else (0, 0)
  let r := if c = W0 / K then lowSumsRem44 K W0 x else (0, 0)
  let seg := extractWinSeg44to30 K W0 len c x
  [s.1, s.2, r.1, r.2, seg]

theorem streamChunkMomLit_get0 (K W0 len c x : ℕ) (h : c < W0 / K) :
    (streamChunkMomLit K W0 len c x).getD 0 0 = (lowSumsChunk44 K x).1 := by
  unfold streamChunkMomLit
  simp only [h, ite_true, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]

theorem streamChunkMomLit_get1 (K W0 len c x : ℕ) (h : c < W0 / K) :
    (streamChunkMomLit K W0 len c x).getD 1 0 = (lowSumsChunk44 K x).2 := by
  unfold streamChunkMomLit
  simp only [h, ite_true, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]

theorem streamChunkMomLit_get2 (K W0 len c x : ℕ) (h : c = W0 / K) :
    (streamChunkMomLit K W0 len c x).getD 2 0 = (lowSumsRem44 K W0 x).1 := by
  unfold streamChunkMomLit
  simp only [h, ite_true, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]

theorem streamChunkMomLit_get3 (K W0 len c x : ℕ) (h : c = W0 / K) :
    (streamChunkMomLit K W0 len c x).getD 3 0 = (lowSumsRem44 K W0 x).2 := by
  unfold streamChunkMomLit
  simp only [h, ite_true, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]

theorem streamChunkMomLit_get4 (K W0 len c x : ℕ) :
    (streamChunkMomLit K W0 len c x).getD 4 0 = extractWinSeg44to30 K W0 len c x := by
  unfold streamChunkMomLit
  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]

def streamChunk3Mom (k c x : ℕ) : List ℕ :=
  streamChunkMomLit (KStage k 3) (stageW0 k 3 false) (evalStageMom44PairSplitLen k 3) c x

def streamChunk4Mom (k c x : ℕ) : List ℕ :=
  streamChunkMomLit (KStage k 4) (stageW0 k 4 false) (evalStageMom44PairSplitLen k 4) c x

def streamChunk2TailLit (K W0 len c x : ℕ) : List ℕ :=
  let r := if c = W0 / K then lowSumsRem44 K W0 x else (0, 0)
  let seg := extractWinSeg44to30 K W0 len c x
  [r.1, r.2, seg]

theorem streamChunk2TailLit_get0 (K W0 len c x : ℕ) (h : c = W0 / K) :
    (streamChunk2TailLit K W0 len c x).getD 0 0 = (lowSumsRem44 K W0 x).1 := by
  unfold streamChunk2TailLit
  simp only [h, ite_true, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]

theorem streamChunk2TailLit_get1 (K W0 len c x : ℕ) (h : c = W0 / K) :
    (streamChunk2TailLit K W0 len c x).getD 1 0 = (lowSumsRem44 K W0 x).2 := by
  unfold streamChunk2TailLit
  simp only [h, ite_true, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]

theorem streamChunk2TailLit_get2 (K W0 len c x : ℕ) :
    (streamChunk2TailLit K W0 len c x).getD 2 0 = extractWinSeg44to30 K W0 len c x := by
  unfold streamChunk2TailLit
  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]

theorem streamChunk2Tail_eq_lit (k c x : ℕ) :
    streamChunk2Tail k c x = streamChunk2TailLit (KStage k 2) (stageW0 k 2 false) (evalStageMom44PairSplitLen k 2) c x := rfl


theorem packed_of_lt (w n x : ℕ) (hx : x < 2 ^ (w * n)) :
    packed w n (fun i => (x >>> (w * i)) % 2 ^ w) = x := by
  induction n generalizing x with
  | zero =>
    simp only [Nat.mul_zero, pow_zero] at hx
    have h0 : x = 0 := by omega
    subst h0; simp [packed, word]
  | succ n ih =>
    have hpow : 2 ^ (w * (n + 1)) = 2 ^ w * 2 ^ (w * n) := by rw [Nat.mul_succ, pow_add, Nat.mul_comm]
    have hdiv : x / 2 ^ w < 2 ^ (w * n) := Nat.div_lt_of_lt_mul (hpow ▸ hx)
    have h1 : x = x % 2 ^ w + 2 ^ w * (x / 2 ^ w) := (Nat.mod_add_div x (2 ^ w)).symm
    have hsp := Ap2PowWords.split (2 ^ w) 1 n (fun i => (x >>> (w * i)) % 2 ^ w)
    rw [show 1 + n = n + 1 by omega] at hsp
    change word (2 ^ w) (n + 1) _ = x
    rw [hsp]
    have hhead : word (2 ^ w) 1 (fun i => (x >>> (w * i)) % 2 ^ w) = x % 2 ^ w := by simp [word]
    have htail : word (2 ^ w) n (fun i => (x >>> (w * (1 + i))) % 2 ^ w) = x / 2 ^ w := by
      have heq : (fun i => (x >>> (w * (1 + i))) % 2 ^ w) = (fun i => ((x / 2 ^ w) >>> (w * i)) % 2 ^ w) := by
        funext i
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add,
          show w * (1 + i) = w + w * i by ring]
      rw [heq]; exact ih (x / 2 ^ w) hdiv
    rw [hhead, htail, pow_one]; exact h1.symm

def compact480to240_chunks (d m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, z =>
    let piece := z % (1 <<< (480 * m))
    compactFast d 480 240 piece + (compact480to240_chunks d m n (z >>> (480 * m)) <<< (240 * m))

theorem compact480to240_chunks_eq (d m n : ℕ) (hm : m ≤ 2 ^ d) (f : ℕ → ℕ)
    (hf : Fits 240 (n * m) f) :
    compact480to240_chunks d m n (packed 480 (n * m) f) = packed 240 (n * m) f := by
  induction n generalizing f with
  | zero => simp [compact480to240_chunks, packed, word]
  | succ n ih =>
    have hnm : (n + 1) * m = m + n * m := by ring
    have hf1 : Fits 240 m f := fun i hi => hf i (by omega)
    have hf1_480 : Fits 480 m f := fun i hi => lt_trans (hf1 i hi) (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 240 < 480))
    have hf2 : Fits 240 (n * m) (fun i => f (m + i)) := fun i hi => hf (m + i) (by omega)
    have hsp480 := Ap2PowWords.split (2 ^ 480) m (n * m) f
    have hsp240 := Ap2PowWords.split (2 ^ 240) m (n * m) f
    have hlt : word (2 ^ 480) m f < (2 ^ 480) ^ m := by
      rw [← pow_mul]; exact packed_lt 480 m f hf1_480
    have hmod : packed 480 (m + n * m) f % (1 <<< (480 * m)) = packed 480 m f := by
      change word (2 ^ 480) (m + n * m) f % (1 <<< (480 * m)) = word (2 ^ 480) m f
      rw [hsp480, Nat.one_shiftLeft, pow_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hdiv : packed 480 (m + n * m) f >>> (480 * m) = packed 480 (n * m) (fun i => f (m + i)) := by
      rw [Nat.shiftRight_eq_div_pow]
      change word (2 ^ 480) (m + n * m) f / 2 ^ (480 * m) = _
      rw [hsp480, pow_mul, Nat.add_mul_div_left _ _ (Nat.pow_pos (Nat.two_pow_pos 480)),
        Nat.div_eq_of_lt hlt, Nat.zero_add]
    rw [hnm, compact480to240_chunks]
    change compactFast d 480 240 (packed 480 (m + n * m) f % (1 <<< (480 * m))) +
        compact480to240_chunks d m n (packed 480 (m + n * m) f >>> (480 * m)) <<< (240 * m) =
      packed 240 (m + n * m) f
    rw [hmod, hdiv, compactFast_eq _ _ _ _ (by decide), compact_n (by decide) (by decide) hm f hf1, ih _ hf2]
    rw [Nat.shiftLeft_eq]
    change word (2 ^ 240) m f + word (2 ^ 240) (n * m) (fun i => f (m + i)) * 2 ^ (240 * m) = word (2 ^ 240) (m + n * m) f
    rw [hsp240, pow_mul, Nat.mul_comm ((2 ^ 240) ^ m)]

def fold4OneCompact8 (dc M z : ℕ) : ℕ × ℕ :=
  let m := (M + 7) / 8
  let (c8, d8) := foldFast (2 * M) z
  let h4 := oddsFast 240 M c8
  let y4 := evensFast 240 M c8 + h4
  let d4 := evensFast 240 M d8 + oddsFast 240 M d8 + 8 * h4
  let z240 := compact480to240_chunks dc m 8 (y4 + (d4 <<< 60))
  let o := onesFast 240 M
  let m60 := (o <<< 60) - o
  (z240 &&& m60, (z240 >>> 60) &&& m60)

theorem fold4OneCompact8_eq_foldB {d dc M : ℕ}
    (hMd : M ≤ 2 ^ d) (hM26 : 8 * M < 2 ^ 28) (hm : (M + 7) / 8 ≤ 2 ^ dc)
    (win : ℕ) (hwin : win < 2 ^ (30 * (16 * M))) :
    fold4OneCompact8 dc M win = foldB 4 d M win := by
  let g : ℕ → ℕ := fun j => (win >>> (30 * j)) % 2 ^ 30
  have hg : Fits 30 (16 * M) g := fun j _ => Nat.mod_lt _ (by decide)
  have hpack : packed 30 (16 * M) g = win := packed_of_lt 30 (16 * M) win hwin
  rw [← hpack]
  have hfb := foldB_eq (b := 4) (d := d) (M := M) (by decide) hMd hM26 g hg
  rw [show (2 ^ 4 : ℕ) = 16 from rfl] at hfb
  rw [hfb]
  have hM28 : M < 2 ^ 28 := by omega
  have hff : foldFast (2 * M) (packed 30 (16 * M) g) =
      (packed 240 (2 * M) (cnt8 g), packed 240 (2 * M) (delta8 g)) := by
    have h := foldFast_eq (nb := 2 * M) (by omega) g (by simpa only [show 2 * (2 * (2 * (2 * M))) = 16 * M by ring] using hg)
    simpa only [show 2 * (2 * (2 * (2 * M))) = 16 * M by ring] using h
  have hfitc : Fits 240 (2 * M) (cnt8 g) := fun j hj => by
    have h0 := hg (8 * j) (by omega); have h1 := hg (8 * j + 1) (by omega)
    have h2 := hg (8 * j + 2) (by omega); have h3 := hg (8 * j + 3) (by omega)
    have h4 := hg (8 * j + 4) (by omega); have h5 := hg (8 * j + 5) (by omega)
    have h6 := hg (8 * j + 6) (by omega); have h7 := hg (8 * j + 7) (by omega)
    unfold cnt8; refine lt_of_lt_of_le ?_ (by norm_num : 8 * 2 ^ 30 ≤ 2 ^ 240); omega
  have hfitd : Fits 240 (2 * M) (delta8 g) := fun j hj => by
    have h1 := hg (8 * j + 1) (by omega); have h2 := hg (8 * j + 2) (by omega)
    have h3 := hg (8 * j + 3) (by omega); have h4 := hg (8 * j + 4) (by omega)
    have h5 := hg (8 * j + 5) (by omega); have h6 := hg (8 * j + 6) (by omega)
    have h7 := hg (8 * j + 7) (by omega)
    unfold delta8; refine lt_of_lt_of_le ?_ (by norm_num : 28 * 2 ^ 30 ≤ 2 ^ 240); omega
  let c16 : ℕ → ℕ := fun t => ∑ r ∈ range 16, g (16 * t + r)
  let d16 : ℕ → ℕ := fun t => ∑ r ∈ range 16, r * g (16 * t + r)
  have hc16_lt : Fits 60 M c16 := fun t ht => by
    have hle : c16 t ≤ ∑ _ ∈ range 16, (2 ^ 30 - 1) := Finset.sum_le_sum fun r hr => by
      have := hg (16 * t + r) (by have := Finset.mem_range.mp hr; omega); omega
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
    exact lt_of_le_of_lt hle (by decide)
  have hd16_lt : Fits 60 M d16 := fun t ht => by
    have hle : d16 t ≤ ∑ _ ∈ range 16, (15 * 2 ^ 30) := Finset.sum_le_sum fun r hr => by
      have hr' := Finset.mem_range.mp hr
      have hgr := hg (16 * t + r) (by omega)
      exact Nat.mul_le_mul (by omega) hgr.le
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
    exact lt_of_le_of_lt hle (by decide)
  have hcomb_lt : Fits 240 M (fun t => c16 t + d16 t * 2 ^ 60) := fun t ht => by
    have hc := hc16_lt t ht; have hd := hd16_lt t ht
    refine lt_of_lt_of_le ?_ (by norm_num : 2 ^ 60 + 2 ^ 60 * 2 ^ 60 ≤ 2 ^ 240)
    nlinarith
  let m := (M + 7) / 8
  have hMle : M ≤ 8 * m := by omega
  let combPad : ℕ → ℕ := fun t => if t < M then c16 t + d16 t * 2 ^ 60 else 0
  have hcombPad_lt : Fits 240 (8 * m) combPad := fun t _ => by
    dsimp only [combPad]; split_ifs with ht
    · exact hcomb_lt t ht
    · exact Nat.two_pow_pos _
  unfold fold4OneCompact8
  rw [hff]; dsimp only
  rw [evensFast_eq (by decide) hM28, oddsFast_eq (by decide) hM28,
    evensFast_eq (by decide) hM28, oddsFast_eq (by decide) hM28,
    evens_eq (by decide) _ hfitc, odds_eq (by decide) _ hfitc,
    evens_eq (by decide) _ hfitd, odds_eq (by decide) _ hfitd]
  rw [scale_pack, pack_add, pack_add, pack_add]
  have hy4 : packed 480 M (fun t => cnt8 g (2 * t) + cnt8 g (2 * t + 1)) = packed 480 M c16 :=
    pack_congr 480 M fun t _ => by simp only [c16, Finset.sum_range_succ, Finset.sum_range_zero, cnt8]; ring_nf
  have hd4 : packed 480 M (fun t => delta8 g (2 * t) + delta8 g (2 * t + 1) + 8 * cnt8 g (2 * t + 1)) = packed 480 M d16 :=
    pack_congr 480 M fun t _ => by simp only [d16, Finset.sum_range_succ, Finset.sum_range_zero, cnt8, delta8]; ring_nf
  rw [hy4, hd4, Nat.shiftLeft_eq, Nat.mul_comm (packed 480 M d16), scale_pack, pack_add]
  have hz_pack : packed 480 M (fun t => c16 t + 2 ^ 60 * d16 t) = packed 480 (8 * m) combPad := by
    rw [show packed 480 M (fun t => c16 t + 2 ^ 60 * d16 t) = packed 480 M (fun t => c16 t + d16 t * 2 ^ 60) from
      pack_congr 480 M fun t _ => by ring]
    exact (padded 480 M (8 * m) (fun t => c16 t + d16 t * 2 ^ 60) hMle).symm
  rw [hz_pack, compact480to240_chunks_eq dc m 8 hm combPad hcombPad_lt,
    padded 240 M (8 * m) (fun t => c16 t + d16 t * 2 ^ 60) hMle]
  have hm1 : (packed 240 M (fun t => c16 t + d16 t * 2 ^ 60)) &&& ((onesFast 240 M <<< 60) - onesFast 240 M) = packed 240 M c16 := by
    have hs := sliceFast_eq (w := 240) (n := M) (s := 0) (k := 60) (x := packed 240 M (fun t => c16 t + d16 t * 2 ^ 60)) (by decide) hM28
    unfold sliceFast at hs; dsimp only at hs; rw [Nat.shiftRight_zero] at hs
    rw [hs, slice_eq (by decide) 0 60 _ hcomb_lt (by decide)]
    exact pack_congr 240 M fun t ht => by
      rw [Nat.shiftRight_zero, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hc16_lt t ht)]
  have hm2 : ((packed 240 M (fun t => c16 t + d16 t * 2 ^ 60)) >>> 60) &&& ((onesFast 240 M <<< 60) - onesFast 240 M) = packed 240 M d16 := by
    have hs := sliceFast_eq (w := 240) (n := M) (s := 60) (k := 60) (x := packed 240 M (fun t => c16 t + d16 t * 2 ^ 60)) (by decide) hM28
    unfold sliceFast at hs; dsimp only at hs
    rw [hs, slice_eq (by decide) 60 60 _ hcomb_lt (by decide)]
    exact pack_congr 240 M fun t ht => by
      rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (hc16_lt t ht), Nat.zero_add, Nat.mod_eq_of_lt (hd16_lt t ht)]
  exact Prod.ext hm1 hm2

def evalStageMom44SideSplitFast (k dc p : ℕ) (isHi : Bool) (low0F low1F winU : ℕ) : ℕ :=
  let s := stageStride p
  let N := NGrid k
  let W0F := stageW0 k p false
  let W0T := stageW0 k p true
  let AF := stageA k p false
  let AT := stageA k p true
  let delta := W0T - W0F
  let step := 16
  let len := step * (N - 1)
  let d := dGrid k
  let ones := onesFast 240 N
  if !isHi then
    let winF := winU % (1 <<< (30 * len))
    let (cntWF, delWF) := fold4OneCompact8 dc (N - 1) winF
    let c0F := (prefixW 240 (N - 1) cntWF) <<< 240
    let d0F := (prefixW 240 (N - 1) delWF) <<< 240
    let c1F := (prefixW 240 (N - 1) (fast d 240 cntWF)) <<< 240
    (AF * low0F + s * low1F) * ones + (AF + s * W0F) * c0F + s * d0F + (s * step) * c1F
  else
    let (low0T, low1T) := addWinDelta W0F delta winU low0F low1F
    let winT := (winU >>> (30 * delta)) % (1 <<< (30 * len))
    let (cntWT, delWT) := fold4OneCompact8 dc (N - 1) winT
    let c0T := (prefixW 240 (N - 1) cntWT) <<< 240
    let d0T := (prefixW 240 (N - 1) delWT) <<< 240
    let c1T := (prefixW 240 (N - 1) (fast d 240 cntWT)) <<< 240
    (AT * low0T + s * low1T) * ones + (AT + s * W0T) * c0T + s * d0T + (s * step) * c1T

theorem evalStageMom44SideSplitFast_eq {k dc p : ℕ}
    (hk : k = 0 ∨ k = 1 ∨ k = 2) (hp : p = 2 ∨ p = 3 ∨ p = 4)
    (hdc : (NGrid k - 1 + 7) / 8 ≤ 2 ^ dc)
    (isHi : Bool) (low0F low1F winU : ℕ) :
    evalStageMom44SideSplitFast k dc p isHi low0F low1F winU =
    evalStageMom44SideSplit k p isHi low0F low1F winU := by
  have hmod : ws k % stageStride p = 0 := by rcases hk with rfl | rfl | rfl <;> rcases hp with rfl | rfl | rfl <;> decide
  have hstep : ws k / stageStride p = 16 := by rcases hk with rfl | rfl | rfl <;> rcases hp with rfl | rfl | rfl <;> decide
  have hMd : NGrid k - 1 ≤ 2 ^ dGrid k := by rcases hk with rfl | rfl | rfl <;> decide
  have hM26 : 8 * (NGrid k - 1) < 2 ^ 28 := by rcases hk with rfl | rfl | rfl <;> decide
  have hb4 : (if (16 : ℕ) = 1 then 0 else if 16 = 2 then 1 else if 16 = 4 then 2 else if 16 = 8 then 3 else 4) = 4 := rfl
  unfold evalStageMom44SideSplitFast evalStageMom44SideSplit
  dsimp only
  simp only [hmod, ↓reduceIte, hstep, hb4]
  cases isHi
  · simp only [Bool.not_false, ↓reduceIte]
    rw [fold4OneCompact8_eq_foldB hMd hM26 hdc _ (by rw [Nat.one_shiftLeft]; exact Nat.mod_lt _ (Nat.two_pow_pos _))]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [fold4OneCompact8_eq_foldB hMd hM26 hdc _ (by rw [Nat.one_shiftLeft]; exact Nat.mod_lt _ (Nat.two_pow_pos _))]



end Ap2PowMomentEngine
end
