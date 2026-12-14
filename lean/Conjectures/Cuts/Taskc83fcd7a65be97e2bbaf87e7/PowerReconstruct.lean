import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.PowerStage

/- Adapted from yxydw98, 77918ecd6, Apache-2.0.
Conjectures.Cuts.Task526c9b49614d44d25300ea64, EngineB09–11. -/
namespace QuadAP.Power
open Finset Ap2PowWords Ap2PowMomentLaw Ap2PowDilate Ap2PowIntPoly Ap2PowGroupFFT
open Ap2PowSignedOps Ap2PowCoordTransform Ap2PowHistBank Ap2PowScalarChain Ap2PowCoordEngine
open Ap2PowLogShort Ap2PowAtomTuples Ap2PowBinTransfer Ap2PowCoarsePair Ap2PowEdges Ap2PowShortInt Ap2PowResolvedCoarse Ap2PowBoxes

variable (seg : Fin 2)

/- The inverse transform returns the strict box on each odd residue. Each signed lane has a
single bias of 2 ^ 239 and a scale factor of 2 ^ k. -/

set_option maxHeartbeats 8000000 in
theorem reconstructFromPairs_eq {k : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k)
    {p0 p1 : List (List (ℕ × ℕ))}
    (hp0 : ∀ t ≤ k, PairSoundAt seg k 0 t (p0.getD t []))
    (hp1 : ∀ t ≤ k, PairSoundAt seg k 1 t (p1.getD t [])) :
    (reconstructFromPairs seg k p0 p1).length = 2 * 2 ^ k ∧
    ∀ u < 2 * 2 ^ k,
      (reconstructFromPairs seg k p0 p1).getD u (0, 0) =
        (encZ 240 (QuadAP.NGrid k seg) (fun i => (2 ^ k : ℤ) *
          (strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (QuadAP.JStart k seg + QuadAP.ws k seg * i)).lo),
         encZ 240 (QuadAP.NGrid k seg) (fun i => (2 ^ k : ℤ) *
          (strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (QuadAP.JStart k seg + QuadAP.ws k seg * i)).hi)) := by
  have hN20 := (mom_params_ok seg k hk 1 (by decide)).2.2.1
  have hN28 : QuadAP.NGrid k seg < 2 ^ 28 := hN20.trans (by decide)
  have hlt28 : ∀ p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ m < limS k p, stageFn k p m < 2 ^ 28 :=
    fun p hp m hm => hb.stage_lt p (by clear hm; revert p hp; decide) m hm
  have hf_bnd := short1to7_bounds seg hk hSupp hlt28
  have hB110 : (2 ^ (k + 2) : ℤ) * (2 ^ 110 : ℤ) < (2 ^ (240 - 1) : ℤ) := by
    have : (2 ^ (k + 2) : ℤ) ≤ 2 ^ 6 := pow_le_pow_right₀ (by decide) (by omega)
    linarith [show (2 : ℤ) ^ 6 * 2 ^ 110 < 2 ^ (240 - 1) by norm_num]
  have hget_map : ∀ (lst : List (List (ℕ × ℕ))) (t : ℕ) (f : ℕ × ℕ → ℕ),
      (lst.map (List.map f)).getD t [] = (lst.getD t []).map f := fun lst t f => by
    by_cases ht_len : t < lst.length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem ht_len]
    · have ht_ge : lst.length ≤ t := Nat.le_of_not_lt ht_len
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none ht_ge]
  have hb0_lo : ∀ t ≤ k, EncList 240 (QuadAP.NGrid k seg) (coordDim t) ((p0.map (List.map Prod.fst)).getD t []) (fwdBlock k 0 t (short1to7Lo seg k)) :=
    fun t ht => by rw [hget_map]; exact (hp0 t ht).1
  have hb0_hi : ∀ t ≤ k, EncList 240 (QuadAP.NGrid k seg) (coordDim t) ((p0.map (List.map Prod.snd)).getD t []) (fwdBlock k 0 t (short1to7Hi seg k)) :=
    fun t ht => by rw [hget_map]; exact (hp0 t ht).2
  have hb1_lo : ∀ t ≤ k, EncList 240 (QuadAP.NGrid k seg) (coordDim t) ((p1.map (List.map Prod.fst)).getD t []) (fwdBlock k 1 t (short1to7Lo seg k)) :=
    fun t ht => by rw [hget_map]; exact (hp1 t ht).1
  have hb1_hi : ∀ t ≤ k, EncList 240 (QuadAP.NGrid k seg) (coordDim t) ((p1.map (List.map Prod.snd)).getD t []) (fwdBlock k 1 t (short1to7Hi seg k)) :=
    fun t ht => by rw [hget_map]; exact (hp1 t ht).2
  have hinvLo := invFwdW_eq (W := 240) (N := QuadAP.NGrid k seg) (by decide) hN28 k (fun v hv i => (hf_bnd v hv i).1) hB110
    hb0_lo hb1_lo
  have hinvHi := invFwdW_eq (W := 240) (N := QuadAP.NGrid k seg) (by decide) hN28 k (fun v hv i => (hf_bnd v hv i).2) hB110
    hb0_hi hb1_hi
  refine ⟨by simp [reconstructFromPairs], fun u hu => ?_⟩
  unfold reconstructFromPairs
  dsimp only
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hu, Option.map_some, Option.getD_some]
  have h2Lo : InBounds 240 (QuadAP.NGrid k seg) (fun i => 2 * (2 ^ k : ℤ) * short1to7Lo seg k u i) := fun i _ => by
    have : |2 * (2 ^ k : ℤ) * short1to7Lo seg k u i| ≤ (2 ^ 5 : ℤ) * 2 ^ 110 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul (by exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by decide) hk) (by norm_num))
        (hf_bnd u hu i).1 (abs_nonneg _) (by positivity)
    exact abs_lt.mp (this.trans_lt (by norm_num : (2 : ℤ) ^ 5 * 2 ^ 110 < 2 ^ (240 - 1))) |> fun ⟨l, r⟩ => ⟨l.le, r⟩
  have h2Hi : InBounds 240 (QuadAP.NGrid k seg) (fun i => 2 * (2 ^ k : ℤ) * short1to7Hi seg k u i) := fun i _ => by
    have : |2 * (2 ^ k : ℤ) * short1to7Hi seg k u i| ≤ (2 ^ 5 : ℤ) * 2 ^ 110 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul (by exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by decide) hk) (by norm_num))
        (hf_bnd u hu i).2 (abs_nonneg _) (by positivity)
    exact abs_lt.mp (this.trans_lt (by norm_num : (2 : ℤ) ^ 5 * 2 ^ 110 < 2 ^ (240 - 1))) |> fun ⟨l, r⟩ => ⟨l.le, r⟩
  have hdivLo := ediv2ZFast_eq (W := 240) (n := QuadAP.NGrid k seg) (by decide) hN28 h2Lo
    (fun i _ => ⟨(2 ^ k : ℤ) * short1to7Lo seg k u i, by ring⟩)
  have hdivHi := ediv2ZFast_eq (W := 240) (n := QuadAP.NGrid k seg) (by decide) hN28 h2Hi
    (fun i _ => ⟨(2 ^ k : ℤ) * short1to7Hi seg k u i, by ring⟩)
  rw [hinvLo u hu, hinvHi u hu, hdivLo, hdivHi]
  refine Prod.ext ?_ ?_
  · rw [encZ, encZ]
    refine pack_congr 240 (QuadAP.NGrid k seg) fun i hi => ?_
    have hdiv_eq : 2 * (2 ^ k : ℤ) * short1to7Lo seg k u i / 2 = (2 ^ k : ℤ) * short1to7Lo seg k u i := by
      rw [mul_assoc, Int.mul_ediv_cancel_left _ (by decide)]
    rw [hdiv_eq]
    simp only [short1to7Lo, hi, ↓reduceIte, List.getD_eq_getElem?_getD]
  · rw [encZ, encZ]
    refine pack_congr 240 (QuadAP.NGrid k seg) fun i hi => ?_
    have hdiv_eq : 2 * (2 ^ k : ℤ) * short1to7Hi seg k u i / 2 = (2 ^ k : ℤ) * short1to7Hi seg k u i := by
      rw [mul_assoc, Int.mul_ediv_cancel_left _ (by decide)]
    rw [hdiv_eq]
    simp only [short1to7Hi, hi, ↓reduceIte, List.getD_eq_getElem?_getD]

set_option maxHeartbeats 8000000 in
theorem reconstructFromPairs_lane_eq {k : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hb : ScalarBounds k)
    {p0 p1 : List (List (ℕ × ℕ))}
    (hp0 : ∀ t ≤ k, PairSoundAt seg k 0 t (p0.getD t []))
    (hp1 : ∀ t ≤ k, PairSoundAt seg k 1 t (p1.getD t []))
    {u m : ℕ} (hu : u < 2 * 2 ^ k) (hm : m < QuadAP.NGrid k seg) :
    ((lane 240 m ((reconstructFromPairs seg k p0 p1).getD u (0, 0)).1 : ℤ) - 2 ^ 239 =
      (2 ^ k : ℤ) * (strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (QuadAP.JStart k seg + QuadAP.ws k seg * m)).lo) ∧
    ((lane 240 m ((reconstructFromPairs seg k p0 p1).getD u (0, 0)).2 : ℤ) - 2 ^ 239 =
      (2 ^ k : ℤ) * (strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (QuadAP.JStart k seg + QuadAP.ws k seg * m)).hi) := by
  have hget := (reconstructFromPairs_eq seg hk hSupp hb hp0 hp1).2 u hu
  have hlt28 : ∀ p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ m < limS k p, stageFn k p m < 2 ^ 28 :=
    fun p hp m hm => hb.stage_lt p (by clear hm; revert p hp; decide) m hm
  have hf_bnd := short1to7_bounds seg hk hSupp hlt28
  have h2k : (2 ^ k : ℤ) ≤ 2 ^ 4 := by exact_mod_cast Nat.pow_le_pow_right (by decide) hk
  have h2k_nn : (0 : ℤ) ≤ 2 ^ k := by positivity
  have hLo_in : InBounds 240 (QuadAP.NGrid k seg) (fun i => (2 ^ k : ℤ) *
      (strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (QuadAP.JStart k seg + QuadAP.ws k seg * i)).lo) :=
    fun i hi => by
      have hf_eq : short1to7Lo seg k u i =
          (strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (QuadAP.JStart k seg + QuadAP.ws k seg * i)).lo := by
        simp only [short1to7Lo, hi, ↓reduceIte]
      have habs : |(2 ^ k : ℤ) * (strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (QuadAP.JStart k seg + QuadAP.ws k seg * i)).lo| <
          2 ^ (240 - 1) := by
        rw [← hf_eq, abs_mul, abs_of_nonneg h2k_nn]
        have h1 : (2 ^ k : ℤ) * |short1to7Lo seg k u i| ≤ 2 ^ 4 * (2 ^ 110 : ℤ) :=
          mul_le_mul h2k (hf_bnd u hu i).1 (abs_nonneg _) (by positivity)
        exact h1.trans_lt (by norm_num)
      exact abs_lt.mp habs |> fun ⟨l, r⟩ => ⟨l.le, r⟩
  have hHi_in : InBounds 240 (QuadAP.NGrid k seg) (fun i => (2 ^ k : ℤ) *
      (strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (QuadAP.JStart k seg + QuadAP.ws k seg * i)).hi) :=
    fun i hi => by
      have hf_eq : short1to7Hi seg k u i =
          (strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (QuadAP.JStart k seg + QuadAP.ws k seg * i)).hi := by
        simp only [short1to7Hi, hi, ↓reduceIte]
      have habs : |(2 ^ k : ℤ) * (strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (QuadAP.JStart k seg + QuadAP.ws k seg * i)).hi| <
          2 ^ (240 - 1) := by
        rw [← hf_eq, abs_mul, abs_of_nonneg h2k_nn]
        have h1 : (2 ^ k : ℤ) * |short1to7Hi seg k u i| ≤ 2 ^ 4 * (2 ^ 110 : ℤ) :=
          mul_le_mul h2k (hf_bnd u hu i).2 (abs_nonneg _) (by positivity)
        exact h1.trans_lt (by norm_num)
      exact abs_lt.mp habs |> fun ⟨l, r⟩ => ⟨l.le, r⟩
  rw [hget]
  dsimp only
  constructor
  · unfold encZ
    rw [lane_packed 240 (QuadAP.NGrid k seg) _ (encZ_fits (by decide) hLo_in) m, ite_eq_left hm]
    have hnn : (0 : ℤ) ≤ (2 ^ k : ℤ) * (strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (QuadAP.JStart k seg + QuadAP.ws k seg * m)).lo +
        2 ^ (240 - 1) := (hLo_in m hm).1 |> fun h => by linarith
    rw [Int.toNat_of_nonneg hnn]
    have h239 : (2 ^ (240 - 1) : ℤ) = 2 ^ 239 := by norm_num
    rw [h239]; ring
  · unfold encZ
    rw [lane_packed 240 (QuadAP.NGrid k seg) _ (encZ_fits (by decide) hHi_in) m, ite_eq_left hm]
    have hnn : (0 : ℤ) ≤ (2 ^ k : ℤ) * (strictCoarseExact (4194304 / 2 ^ k) (4 * 2 ^ k) capB ((oddResidues k).getD u 0) (QuadAP.JStart k seg + QuadAP.ws k seg * m)).hi +
        2 ^ (240 - 1) := (hHi_in m hm).1 |> fun h => by linarith
    rw [Int.toNat_of_nonneg hnn]
    have h239 : (2 ^ (240 - 1) : ℤ) = 2 ^ 239 := by norm_num
    rw [h239]; ring

end QuadAP.Power
