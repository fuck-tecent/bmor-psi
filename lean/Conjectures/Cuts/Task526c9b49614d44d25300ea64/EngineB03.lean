import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB02

section
namespace Ap2PowCoordEngine
open Finset Ap2PowWords Ap2PowMomentLaw Ap2PowDilate Ap2PowIntPoly Ap2PowGroupFFT Ap2PowSignedOps Ap2PowCoordTransform Ap2PowHistBank Ap2PowScalarChain Ap2PowLogShort Ap2PowAtomTuples Ap2PowBinTransfer Ap2PowCoarsePair Ap2PowEdges Ap2PowShortInt Ap2PowResolvedCoarse

private theorem chunkNegSq_off_eq {W K d nOut nA : ℕ} (hW : 2 ≤ W) (hK : 0 < K) (hK28 : 2 * K < 2 ^ 28)
    {F : ℕ → ℕ → ℤ} {SA : ℕ → ℕ}
    (hFSA : ∀ x < nA * K, ∑ u ∈ range (2 ^ d), |F u x| ≤ (SA x : ℤ))
    (hSA0 : ∀ x, nA * K ≤ x → SA x = 0)
    (hSA : ∀ x < nA * K, (SA x : ℤ) < 2 ^ (W - 1))
    (hGuard : ∀ m < nOut * K, (3 : ℤ) * (fullConvN SA SA m : ℤ) < 2 ^ (W - 1))
    {i₀ : ℕ} (hi₀ : i₀ < nA)
    (a : List ℕ) (ha : EncList W K (2 ^ d) a (fun u r => F u (i₀ * K + r)))
    (j₀ : ℕ) (hj₀_gt : i₀ < j₀) (bs : List (List ℕ)) (hbs_len : j₀ + bs.length = nA)
    (hbs_get : ∀ j < bs.length,
      EncList W K (2 ^ d) (bs.getD j []) (fun v s => F v ((j₀ + j) * K + s)))
    (acc : List (List ℕ)) (hacc_len : acc.length = nOut)
    (hacc_enc : ∀ c < nOut, EncList W K (2 ^ d) (acc.getD c []) (partialNegSqZ K nA nOut d F i₀ j₀ c)) :
    (chunkNegSq_off W K d nOut (biasFast W K) (biasFast W (2 * K)) i₀ a j₀ bs acc).length = nOut ∧
    (∀ c < nOut, EncList W K (2 ^ d)
      ((chunkNegSq_off W K d nOut (biasFast W K) (biasFast W (2 * K)) i₀ a j₀ bs acc).getD c [])
      (partialNegSqZ K nA nOut d F i₀ nA c)) := by
  have hK28' : K < 2 ^ 28 := by omega
  induction bs generalizing j₀ acc with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hbs_len
    subst hbs_len
    exact ⟨hacc_len, hacc_enc⟩
  | cons b bs ih =>
    simp only [List.length_cons] at hbs_len
    have hj₀A : j₀ < nA := by omega
    have hb_spec := hbs_get 0 (by simp)
    simp only [Nat.add_zero, List.getD_cons_zero] at hb_spec
    have hbs_rest : ∀ j < bs.length,
        EncList W K (2 ^ d) (bs.getD j []) (fun v s => F v ((j₀ + 1 + j) * K + s)) := fun j hj => by
      simpa only [List.getD_cons_succ, show j₀ + (j + 1) = j₀ + 1 + j by omega] using hbs_get (j + 1) (Nat.succ_lt_succ hj)
    have hnext_bnd : ∀ c < nOut, ∀ t < 2 ^ d,
        InBounds W K (fun m => partialNegSqZ K nA nOut d F i₀ (j₀ + 1) c t m) := fun c hc t ht m hm => by
      have hab := partialNegSqZ_abs_le (nOut := nOut) (c := c) hK ht hm hFSA hSA0 i₀ (j₀ + 1)
      have hlt1 : (fullConvN SA SA (c * K + m) : ℤ) < 2 ^ (W - 1) :=
        (le_mul_of_one_le_left (Int.natCast_nonneg _) (by decide : (1 : ℤ) ≤ 3)).trans_lt (hGuard _ (mul_add_lt_mul hc hm))
      exact abs_lt.mp (hab.trans_lt hlt1) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
    have hstep_sum : ∀ c t m, partialNegSqZ K nA nOut d F i₀ (j₀ + 1) c t m =
        partialNegSqZ K nA nOut d F i₀ j₀ c t m +
          2 * (negSqLo K d nOut c t m F i₀ j₀ + negSqHi K d nOut c t m F i₀ j₀) := by
      intro c t m
      have hum : upperMult i₀ j₀ = 2 := by unfold upperMult; rw [if_neg (by omega), if_pos hj₀_gt]
      have hs := sum_sqPairWeight_step hi₀ hj₀_gt.le hj₀A
        (fun i j => negSqLo K d nOut c t m F i j + negSqHi K d nOut c t m F i j)
      unfold partialNegSqZ; simp_rw [← mul_add]; rw [hs, hum]
    by_cases hij : i₀ + j₀ < nOut
    · have hLi : L1Bounded K (2 ^ d) (fun u r => F u (i₀ * K + r)) (fun r => (SA (i₀ * K + r) : ℤ)) :=
        fun r hr => hFSA _ (by nlinarith)
      have hLj : L1Bounded K (2 ^ d) (fun v s => F v (j₀ * K + s)) (fun s => (SA (j₀ * K + s) : ℤ)) :=
        fun s hs => hFSA _ (by nlinarith)
      have hSAi0 : ∀ r < K, (0 : ℤ) ≤ (SA (i₀ * K + r) : ℤ) := fun _ _ => Int.natCast_nonneg _
      have hSBj0 : ∀ s < K, (0 : ℤ) ≤ (SA (j₀ * K + s) : ℤ) := fun _ _ => Int.natCast_nonneg _
      have hSAi : ∀ r < K, (SA (i₀ * K + r) : ℤ) < 2 ^ (W - 1) := fun r hr => hSA _ (by nlinarith)
      have hSBj : ∀ s < K, (SA (j₀ * K + s) : ℤ) < 2 ^ (W - 1) := fun s hs => hSA _ (by nlinarith)
      have hlo_bnd : ∀ t < 2 ^ d,
          InBounds W K (specNeg d K (fun u r => F u (i₀ * K + r)) (fun v s => F v (j₀ * K + s)) t) := by
        intro t ht z hz
        have hconv_eq : convZ K (fun r => (SA (i₀ * K + r) : ℤ)) (fun s => (SA (j₀ * K + s) : ℤ)) z =
            (convN K (fun r => SA (i₀ * K + r)) (fun s => SA (j₀ * K + s)) z : ℤ) := by
          unfold convZ convN; push_cast; refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
        have hab := (specNeg_entry_le hLi hLj ht z).trans_eq hconv_eq
        have hle := convN_piece_le_full (SA := SA) (SB := SA) K i₀ j₀ z
        have hlt1 : (fullConvN SA SA ((i₀ + j₀) * K + z) : ℤ) < 2 ^ (W - 1) :=
          (le_mul_of_one_le_left (Int.natCast_nonneg _) (by decide : (1 : ℤ) ≤ 3)).trans_lt (hGuard _ (mul_add_lt_mul hij hz))
        exact abs_lt.mp (hab.trans_lt ((Int.ofNat_le.mpr hle).trans_lt hlt1)) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
      have hneg_lo := negConvI_lo_eq hW ha hb_spec hLi hLj hSAi hSBj hlo_bnd
      rw [← biasFast_eq (by omega) hK28', ← biasFast_eq (by omega) hK28] at hneg_lo
      let prod := negConvI (biasFast W K) (biasFast W (2 * K)) d a b
      let sp := prod.map (splitChunkZ W K)
      let lo := sp.map Prod.fst
      have hlo_enc : EncList W K (2 ^ d) lo
          (fun t m => specNeg d K (fun u r => F u (i₀ * K + r)) (fun v s => F v (j₀ * K + s)) t m) := by
        refine ⟨by simp only [lo, sp, List.length_map]; exact hneg_lo.1, fun t ht => ?_⟩
        have ht_len : t < prod.length := by rw [hneg_lo.1]; exact ht
        refine ⟨hlo_bnd t ht, ?_⟩
        simp only [lo, sp, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem ht_len, Option.map_some, Option.getD_some, Function.comp_apply]
        have h := hneg_lo.2 t ht
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_len, Option.getD_some] at h
      let acc1 := listVecAddAtZ (biasFast W K) (i₀ + j₀) lo acc
      let acc2 := listVecAddAtZ (biasFast W K) (i₀ + j₀) lo acc1
      have hacc1_len : acc1.length = nOut := by rw [listVecAddAtZ_len, hacc_len]
      have hacc2_len : acc2.length = nOut := by rw [listVecAddAtZ_len, hacc1_len]
      have hw_bnd : ∀ (k1 k2 : ℤ), 0 ≤ k1 → k1 ≤ 2 → 0 ≤ k2 → k2 ≤ 2 → ∀ c < nOut, ∀ t < 2 ^ d,
          InBounds W K (fun m => partialNegSqZ K nA nOut d F i₀ j₀ c t m +
            (k1 * negSqLo K d nOut c t m F i₀ j₀ + k2 * negSqHi K d nOut c t m F i₀ j₀)) := by
        intro k1 k2 hk10 hk12 hk20 hk22 c hc t ht m hm
        have hw1 : ∀ i j, 0 ≤ sqPairWeight i₀ j₀ i j + (if i = i₀ ∧ j = j₀ then k1 else 0) ∧
            sqPairWeight i₀ j₀ i j + (if i = i₀ ∧ j = j₀ then k1 else 0) ≤ upperMult i j := fun i j => by
          unfold sqPairWeight upperMult; split_ifs <;> omega
        have hw2 : ∀ i j, 0 ≤ sqPairWeight i₀ j₀ i j + (if i = i₀ ∧ j = j₀ then k2 else 0) ∧
            sqPairWeight i₀ j₀ i j + (if i = i₀ ∧ j = j₀ then k2 else 0) ≤ upperMult i j := fun i j => by
          unfold sqPairWeight upperMult; split_ifs <;> omega
        have heq := sum_add_single_1D hi₀ hj₀A (sqPairWeight i₀ j₀) (sqPairWeight i₀ j₀)
          (fun i j => negSqLo K d nOut c t m F i j) (fun i j => negSqHi K d nOut c t m F i j) k1 k2
        have hbd := partialNegSqZ_bound (nOut := nOut) (c := c) hK ht hm hFSA hSA0 _ _ hw1 hw2
        rw [← heq] at hbd
        have hlt1 : (fullConvN SA SA (c * K + m) : ℤ) < 2 ^ (W - 1) :=
          (le_mul_of_one_le_left (Int.natCast_nonneg _) (by decide : (1 : ℤ) ≤ 3)).trans_lt (hGuard _ (mul_add_lt_mul hc hm))
        exact abs_lt.mp (hbd.trans_lt hlt1) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
      have hacc1_in := hw_bnd 1 0 (by omega) (by omega) (by omega) (by omega)
      have hacc2_in := hw_bnd 2 0 (by omega) (by omega) (by omega) (by omega)
      have hacc1_enc : ∀ c < nOut, EncList W K (2 ^ d) (acc1.getD c []) (fun t m =>
          partialNegSqZ K nA nOut d F i₀ j₀ c t m +
            (1 * negSqLo K d nOut c t m F i₀ j₀ + 0 * negSqHi K d nOut c t m F i₀ j₀)) := by
        intro c hc; dsimp only [acc1]; rw [listVecAddAtZ_getD, hacc_len]
        by_cases hcc : c = i₀ + j₀
        · subst hcc; rw [if_pos ⟨hij, rfl⟩, biasFast_eq (by omega) hK28']
          have hfn : (fun t m => partialNegSqZ K nA nOut d F i₀ j₀ (i₀ + j₀) t m +
              (1 * negSqLo K d nOut (i₀ + j₀) t m F i₀ j₀ + 0 * negSqHi K d nOut (i₀ + j₀) t m F i₀ j₀)) =
              (fun t m => partialNegSqZ K nA nOut d F i₀ j₀ (i₀ + j₀) t m +
                specNeg d K (fun u r => F u (i₀ * K + r)) (fun v s => F v (j₀ * K + s)) t m) := funext fun t => funext fun m => by
            simp [negSqLo, hij]
          rw [hfn]
          exact EncList_add hW (hacc_enc _ hij) hlo_enc (fun t ht => congrFun hfn t ▸ hacc1_in _ hij t ht)
        · rw [if_neg (fun h => hcc h.2)]
          exact EncList_congr (hacc_enc c hc) fun t _ m _ => by simp [negSqLo, show i₀ + j₀ ≠ c by omega]
      have hacc2_enc : ∀ c < nOut, EncList W K (2 ^ d) (acc2.getD c []) (fun t m =>
          partialNegSqZ K nA nOut d F i₀ j₀ c t m +
            (2 * negSqLo K d nOut c t m F i₀ j₀ + 0 * negSqHi K d nOut c t m F i₀ j₀)) := by
        intro c hc; dsimp only [acc2]; rw [listVecAddAtZ_getD, hacc1_len]
        by_cases hcc : c = i₀ + j₀
        · subst hcc; rw [if_pos ⟨hij, rfl⟩, biasFast_eq (by omega) hK28']
          have hfn : (fun t m => partialNegSqZ K nA nOut d F i₀ j₀ (i₀ + j₀) t m +
              (1 * negSqLo K d nOut (i₀ + j₀) t m F i₀ j₀ + 0 * negSqHi K d nOut (i₀ + j₀) t m F i₀ j₀) +
              specNeg d K (fun u r => F u (i₀ * K + r)) (fun v s => F v (j₀ * K + s)) t m) =
              (fun t m => partialNegSqZ K nA nOut d F i₀ j₀ (i₀ + j₀) t m +
                (2 * negSqLo K d nOut (i₀ + j₀) t m F i₀ j₀ + 0 * negSqHi K d nOut (i₀ + j₀) t m F i₀ j₀)) :=
            funext fun t => funext fun m => by simp only [negSqLo, hij, and_self, ↓reduceIte, zero_mul, add_zero]; ring
          rw [← hfn]
          exact EncList_add hW (hacc1_enc _ hij) hlo_enc (fun t ht => (congrFun hfn t).symm ▸ hacc2_in _ hij t ht)
        · rw [if_neg (fun h => hcc h.2)]
          exact EncList_congr (hacc1_enc c hc) fun t _ m _ => by simp [negSqLo, show i₀ + j₀ ≠ c by omega]
      by_cases hij1 : i₀ + j₀ + 1 < nOut
      · have hSP : ∀ z < 2 * K, 3 * convZ K (fun r => (SA (i₀ * K + r) : ℤ))
            (fun s => (SA (j₀ * K + s) : ℤ)) z < 2 ^ (W - 1) := fun z hz => by
          have hconv_eq : convZ K (fun r => (SA (i₀ * K + r) : ℤ)) (fun s => (SA (j₀ * K + s) : ℤ)) z =
              (convN K (fun r => SA (i₀ * K + r)) (fun s => SA (j₀ * K + s)) z : ℤ) := by
            unfold convZ convN; push_cast; refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
          have hle := convN_piece_le_full (SA := SA) (SB := SA) K i₀ j₀ z
          have hlt_full : (i₀ + j₀) * K + z < nOut * K := by have : i₀ + j₀ + 2 ≤ nOut := hij1; nlinarith
          rw [hconv_eq]; exact (Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hle) (by decide)).trans_lt (hGuard _ hlt_full)
        have hneg_enc := negConvI_eq W K hW (fun r => (SA (i₀ * K + r) : ℤ))
          (fun s => (SA (j₀ * K + s) : ℤ)) hSAi0 hSBj0 hSAi hSBj hSP d a b _ _ ha hb_spec hLi hLj
        rw [← biasFast_eq (by omega) hK28', ← biasFast_eq (by omega) hK28] at hneg_enc
        let hi := sp.map Prod.snd
        have hhi_enc : EncList W K (2 ^ d) hi
            (fun t m => specNeg d K (fun u r => F u (i₀ * K + r)) (fun v s => F v (j₀ * K + s)) t (K + m)) := by
          refine ⟨by simp only [hi, sp, List.length_map]; exact hneg_enc.1, fun t ht => ?_⟩
          have ht_len : t < prod.length := by rw [hneg_enc.1]; exact ht
          have hsp := splitChunkZ_eq hW (hneg_enc.2 t ht).1
          refine ⟨fun m hm => (hneg_enc.2 t ht).1 (K + m) (by omega), ?_⟩
          simp only [hi, sp, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem ht_len, Option.map_some, Option.getD_some, Function.comp_apply]
          have hget : prod[t]'ht_len = encZ W (2 * K) (specNeg d K (fun u r => F u (i₀ * K + r))
              (fun v s => F v (j₀ * K + s)) t) := by
            have h := (hneg_enc.2 t ht).2
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_len, Option.getD_some] at h; exact h
          rw [hget, hsp]
        let acc3 := listVecAddAtZ (biasFast W K) (i₀ + j₀ + 1) hi acc2
        let acc4 := listVecAddAtZ (biasFast W K) (i₀ + j₀ + 1) hi acc3
        have hacc3_len : acc3.length = nOut := by rw [listVecAddAtZ_len, hacc2_len]
        have hacc4_len : acc4.length = nOut := by rw [listVecAddAtZ_len, hacc3_len]
        have hacc3_in := hw_bnd 2 1 (by omega) (by omega) (by omega) (by omega)
        have hacc3_enc : ∀ c < nOut, EncList W K (2 ^ d) (acc3.getD c []) (fun t m =>
            partialNegSqZ K nA nOut d F i₀ j₀ c t m +
              (2 * negSqLo K d nOut c t m F i₀ j₀ + 1 * negSqHi K d nOut c t m F i₀ j₀)) := by
          intro c hc; dsimp only [acc3]; rw [listVecAddAtZ_getD, hacc2_len]
          by_cases hcc : c = i₀ + j₀ + 1
          · subst hcc; rw [if_pos ⟨hij1, rfl⟩, biasFast_eq (by omega) hK28']
            have hfn : (fun t m => partialNegSqZ K nA nOut d F i₀ j₀ (i₀ + j₀ + 1) t m +
                (2 * negSqLo K d nOut (i₀ + j₀ + 1) t m F i₀ j₀ + 0 * negSqHi K d nOut (i₀ + j₀ + 1) t m F i₀ j₀) +
                specNeg d K (fun u r => F u (i₀ * K + r)) (fun v s => F v (j₀ * K + s)) t (K + m)) =
                (fun t m => partialNegSqZ K nA nOut d F i₀ j₀ (i₀ + j₀ + 1) t m +
                  (2 * negSqLo K d nOut (i₀ + j₀ + 1) t m F i₀ j₀ + 1 * negSqHi K d nOut (i₀ + j₀ + 1) t m F i₀ j₀)) :=
              funext fun t => funext fun m => by simp only [negSqHi, hij, hij1, and_self, ↓reduceIte, zero_mul, add_zero, one_mul]; ring
            rw [← hfn]
            exact EncList_add hW (hacc2_enc _ hij1) hhi_enc (fun t ht => (congrFun hfn t).symm ▸ hacc3_in _ hij1 t ht)
          · rw [if_neg (fun h => hcc h.2)]
            exact EncList_congr (hacc2_enc c hc) fun t _ m _ => by simp [negSqHi, show i₀ + j₀ + 1 ≠ c by omega]
        have hacc4_enc : ∀ c < nOut, EncList W K (2 ^ d) (acc4.getD c []) (partialNegSqZ K nA nOut d F i₀ (j₀ + 1) c) := by
          intro c hc; dsimp only [acc4]; rw [listVecAddAtZ_getD, hacc3_len]
          by_cases hcc : c = i₀ + j₀ + 1
          · subst hcc; rw [if_pos ⟨hij1, rfl⟩, biasFast_eq (by omega) hK28']
            have hfn : (fun t m => partialNegSqZ K nA nOut d F i₀ j₀ (i₀ + j₀ + 1) t m +
                (2 * negSqLo K d nOut (i₀ + j₀ + 1) t m F i₀ j₀ + 1 * negSqHi K d nOut (i₀ + j₀ + 1) t m F i₀ j₀) +
                specNeg d K (fun u r => F u (i₀ * K + r)) (fun v s => F v (j₀ * K + s)) t (K + m)) =
                partialNegSqZ K nA nOut d F i₀ (j₀ + 1) (i₀ + j₀ + 1) := funext fun t => funext fun m => by
              rw [hstep_sum (i₀ + j₀ + 1) t m]; simp only [negSqHi, hij, hij1, and_self, ↓reduceIte, one_mul]; ring
            rw [← hfn]
            exact EncList_add hW (hacc3_enc _ hij1) hhi_enc (fun t ht => (congrFun hfn t).symm ▸ hnext_bnd _ hij1 t ht)
          · rw [if_neg (fun h => hcc h.2)]
            exact EncList_congr (hacc3_enc c hc) fun t _ m _ => by
              rw [hstep_sum c t m]; simp [negSqHi, show i₀ + j₀ + 1 ≠ c by omega]
        have hsub := ih (j₀ + 1) (by omega) (by omega) hbs_rest acc4 hacc4_len hacc4_enc
        simpa only [chunkNegSq_off, if_pos hij, if_pos hij1] using hsub
      · have hacc2_enc' : ∀ c < nOut, EncList W K (2 ^ d) (acc2.getD c []) (partialNegSqZ K nA nOut d F i₀ (j₀ + 1) c) :=
          fun c hc => EncList_congr (hacc2_enc c hc) fun t _ m _ => by
            rw [hstep_sum c t m]; simp [negSqHi, hij1]
        have hsub := ih (j₀ + 1) (by omega) (by omega) hbs_rest acc2 hacc2_len hacc2_enc'
        simpa only [chunkNegSq_off, if_pos hij, if_neg hij1] using hsub
    · have hacc_enc' : ∀ c < nOut, EncList W K (2 ^ d) (acc.getD c []) (partialNegSqZ K nA nOut d F i₀ (j₀ + 1) c) :=
        fun c hc => EncList_congr (hacc_enc c hc) fun t _ m _ => by
          rw [hstep_sum c t m]; simp [negSqLo, negSqHi, hij]
      have hsub := ih (j₀ + 1) (by omega) (by omega) hbs_rest acc hacc_len hacc_enc'
      simpa only [chunkNegSq_off, if_neg hij] using hsub

private theorem chunkNegSq_outer_eq {W K d nOut nA : ℕ} (hW : 2 ≤ W) (hK : 0 < K) (hK28 : 2 * K < 2 ^ 28)
    {F : ℕ → ℕ → ℤ} {SA : ℕ → ℕ}
    (hFSA : ∀ x < nA * K, ∑ u ∈ range (2 ^ d), |F u x| ≤ (SA x : ℤ))
    (hSA0 : ∀ x, nA * K ≤ x → SA x = 0)
    (hSA : ∀ x < nA * K, (SA x : ℤ) < 2 ^ (W - 1))
    (hGuard : ∀ m < nOut * K, (3 : ℤ) * (fullConvN SA SA m : ℤ) < 2 ^ (W - 1))
    (i₀ : ℕ) (as : List (List ℕ)) (has_len : i₀ + as.length = nA)
    (has_get : ∀ i < as.length,
      EncList W K (2 ^ d) (as.getD i []) (fun u r => F u ((i₀ + i) * K + r)))
    (acc : List (List ℕ)) (hacc_len : acc.length = nOut)
    (hacc_enc : ∀ c < nOut, EncList W K (2 ^ d) (acc.getD c []) (partialNegSqZ K nA nOut d F i₀ i₀ c)) :
    (chunkNegSq_outer W K d nOut (biasFast W K) (biasFast W (2 * K)) i₀ as acc).length = nOut ∧
    (∀ c < nOut, EncList W K (2 ^ d)
      ((chunkNegSq_outer W K d nOut (biasFast W K) (biasFast W (2 * K)) i₀ as acc).getD c [])
      (partialNegSqZ K nA nOut d F nA nA c)) := by
  induction as generalizing i₀ acc with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at has_len
    subst has_len
    exact ⟨hacc_len, hacc_enc⟩
  | cons a as ih =>
    simp only [List.length_cons] at has_len
    have hi₀A : i₀ < nA := by omega
    have ha_spec := has_get 0 (by simp)
    simp only [Nat.add_zero, List.getD_cons_zero] at ha_spec
    have has_rest : ∀ i < as.length,
        EncList W K (2 ^ d) (as.getD i []) (fun u r => F u ((i₀ + 1 + i) * K + r)) := fun i hi => by
      simpa only [List.getD_cons_succ, show i₀ + (i + 1) = i₀ + 1 + i by omega] using has_get (i + 1) (Nat.succ_lt_succ hi)
    have hdiag := chunkNegSq_diag_eq hW hK hK28 hFSA hSA0 hSA hGuard hi₀A a ha_spec acc hacc_len hacc_enc
    have hoff := chunkNegSq_off_eq hW hK hK28 hFSA hSA0 hSA hGuard hi₀A a ha_spec
      (i₀ + 1) (by omega) as (by omega) has_rest _ hdiag.1 hdiag.2
    have hshift : ∀ c t m, partialNegSqZ K nA nOut d F (i₀ + 1) (i₀ + 1) c t m =
        partialNegSqZ K nA nOut d F i₀ nA c t m := fun c t m => by
      unfold partialNegSqZ; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
      rw [sqPairWeight_next_row (mem_range.mp hj)]
    have heq' : ∀ c < nOut, EncList W K (2 ^ d)
        ((chunkNegSq_off W K d nOut (biasFast W K) (biasFast W (2 * K)) i₀ a (i₀ + 1) as _).getD c [])
        (partialNegSqZ K nA nOut d F (i₀ + 1) (i₀ + 1) c) := fun c hc =>
      EncList_congr (hoff.2 c hc) fun t _ m _ => (hshift c t m).symm
    exact ih (i₀ + 1) (by omega) has_rest _ hoff.1 heq'

theorem chunkNegSq_eq {W K d nOut : ℕ} (hW : 2 ≤ W) (hK : 0 < K) (hK28 : 2 * K < 2 ^ 28)
    {as : List (List ℕ)} {F : ℕ → ℕ → ℤ} {SA : ℕ → ℕ}
    (has : ∀ i < as.length,
      EncList W K (2 ^ d) (as.getD i []) (fun u r => F u (i * K + r)))
    (hFSA : ∀ x < as.length * K, ∑ u ∈ range (2 ^ d), |F u x| ≤ (SA x : ℤ))
    (hF0 : ∀ x, as.length * K ≤ x → ∀ u < 2 ^ d, F u x = 0)
    (hSA0 : ∀ x, as.length * K ≤ x → SA x = 0)
    (hSA : ∀ x < as.length * K, (SA x : ℤ) < 2 ^ (W - 1))
    (hGuard : ∀ m < nOut * K, (3 : ℤ) * (fullConvN SA SA m : ℤ) < 2 ^ (W - 1)) :
    ∀ c < nOut, EncList W K (2 ^ d) ((chunkNegSq W K d nOut as).getD c [])
      (fun t m => fullNegConv d F F t (c * K + m)) := by
  have hK28' : K < 2 ^ 28 := by omega
  have hinit_zero : ∀ c t m, partialNegSqZ K as.length nOut d F 0 0 c t m = 0 := fun c t m => by
    unfold partialNegSqZ sqPairWeight; simp
  have hinit_enc : ∀ c < nOut, EncList W K (2 ^ d)
      ((List.replicate nOut (List.replicate (2 ^ d) (biasFast W K))).getD c [])
      (partialNegSqZ K as.length nOut d F 0 0 c) := fun c hc => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hc, ↓reduceIte, Option.getD_some]
    refine ⟨List.length_replicate .., fun t ht => ?_⟩
    rw [biasFast_eq (by omega) hK28']
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, ht, ↓reduceIte, Option.getD_some]
    rw [bias_eq W K (by omega), encZ]
    have hb : InBounds W K (partialNegSqZ K as.length nOut d F 0 0 c t) := fun m _ => by
      rw [hinit_zero c t m]
      exact ⟨by linarith [show (0 : ℤ) < 2 ^ (W - 1) by positivity], by positivity⟩
    refine ⟨hb, pack_congr W K fun m _ => ?_⟩
    rw [hinit_zero c t m, zero_add]; exact (Int.toNat_natCast (2 ^ (W - 1))).symm
  have hout := chunkNegSq_outer_eq hW hK hK28 hFSA hSA0 hSA hGuard 0 as
    (Nat.zero_add _) (by simpa only [Nat.zero_add] using has)
    (List.replicate nOut (List.replicate (2 ^ d) (biasFast W K))) (List.length_replicate ..) hinit_enc
  intro c hc
  change EncList W K (2 ^ d)
    ((chunkNegSq_outer W K d nOut (biasFast W K) (biasFast W (2 * K)) 0 as
      (List.replicate nOut (List.replicate (2 ^ d) (biasFast W K)))).getD c []) _
  refine EncList_congr (hout.2 c hc) fun t _ m hm => ?_
  let T : ℕ → ℕ → ℤ := fun i j => negSqLo K d nOut c t m F i j + negSqHi K d nOut c t m F i j
  have hTsym : ∀ i j, T i j = T j i := fun i j => by
    dsimp only [T, negSqLo, negSqHi]
    rw [show i + j = j + i by omega, specNeg_symm d K _ _ (by omega : m < 2 * K),
      specNeg_symm d K _ _ (by omega : K + m < 2 * K)]
  have hsum_w : partialNegSqZ K as.length nOut d F as.length as.length c t m =
      ∑ i ∈ range as.length, ∑ j ∈ range as.length, upperMult i j * T i j := by
    unfold partialNegSqZ; refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
    have hw : sqPairWeight as.length as.length i j = upperMult i j := by
      unfold sqPairWeight; rw [if_pos (mem_range.mp hi)]
    rw [hw]; dsimp only [T]; ring
  rw [hsum_w, sum_upperMult_eq as.length T hTsym, fullNegConv_chunk hK hF0 hF0 t c m hm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only [T, negSqLo, negSqHi]
  by_cases h1 : i + j = c
  · rw [if_pos ⟨by omega, h1⟩, if_neg (by omega), if_pos h1, if_neg (by omega), add_zero]
  · by_cases h2 : i + j + 1 = c
    · rw [if_neg (by omega), if_pos ⟨by omega, by omega, h2⟩, if_neg h1, if_pos h2, zero_add]
    · rw [if_neg (by omega), if_neg (by omega), if_neg h1, if_neg h2, add_zero]


/-! ## Generalized Truncation, Coarsening, and Repack Helpers (`W = 44 -> 30`) -/

private theorem filterMap_zip_range_prefix {α β : Type*} (d0 : α) (f : ℕ → α → β)
    (m : ℕ) (p : ℕ → Prop) [DecidablePred p]
    (c₀ : ℕ) (xs : List α) (hp : ∀ c, p (c₀ + c) ↔ c < m) :
    ((xs.zip (List.range' c₀ xs.length)).filterMap (fun ⟨x, c⟩ => if p c then some (f c x) else none)) =
      (List.range (min xs.length m)).map (fun c => f (c₀ + c) (xs.getD c d0)) := by
  induction xs generalizing m c₀ with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.range'_succ, List.zip_cons_cons, List.filterMap_cons]
    cases m with
    | zero =>
      have hp0 : ¬ p c₀ := by simpa only [Nat.add_zero] using mt (hp 0).mp (Nat.not_lt_zero _)
      rw [if_neg hp0]
      dsimp only
      have hp' : ∀ c, p ((c₀ + 1) + c) ↔ c < 0 := fun c => by
        have h := hp (c + 1); rw [show c₀ + (c + 1) = (c₀ + 1) + c by omega] at h; rw [h]; omega
      rw [ih 0 (c₀ + 1) hp']
      simp
    | succ m' =>
      have hp0 : p c₀ := by simpa only [Nat.add_zero] using (hp 0).mpr (Nat.zero_lt_succ m')
      rw [if_pos hp0]
      dsimp only
      have hp' : ∀ c, p ((c₀ + 1) + c) ↔ c < m' := fun c => by
        have h := hp (c + 1); rw [show c₀ + (c + 1) = (c₀ + 1) + c by omega] at h; rw [h]; omega
      rw [ih m' (c₀ + 1) hp', show min (xs.length + 1) (m' + 1) = min xs.length m' + 1 by omega,
        List.range_succ_eq_map, List.map_cons, Nat.add_zero]
      refine congrArg₂ List.cons rfl ?_
      rw [List.map_map]
      refine List.map_congr_left fun c _ => ?_
      simp only [Function.comp_apply, show c₀ + 1 + c = c₀ + (c + 1) by omega, List.getD_cons_succ]

theorem truncChunksZ_len {W K lim : ℕ} (hK : 0 < K) (cs : List ℕ) :
    (truncChunksZ W K lim cs).length = min cs.length (nChunks K lim) := by
  unfold truncChunksZ
  rw [show List.range cs.length = List.range' 0 cs.length from (List.range_eq_range' ..)]
  rw [filterMap_zip_range_prefix 0 (fun c x => truncChunkZ W K lim c x) (nChunks K lim)
    (fun c => c * K < lim) 0 cs (fun c => by rw [Nat.zero_add, ← lt_nChunks_iff hK])]
  simp

theorem truncChunksZ_getD {W K lim : ℕ} (hW : 2 ≤ W) (hK : 0 < K) (hK28 : K < 2 ^ 28)
    {cs : List ℕ} {F : ℕ → ℤ}
    (hcs : ∀ c < cs.length, InBounds W K (fun i => F (c * K + i)) ∧
      cs.getD c 0 = encZ W K (fun i => F (c * K + i))) :
    ∀ c < min cs.length (nChunks K lim), (truncChunksZ W K lim cs).getD c 0 =
      encZ W K (fun i => truncFnZ lim F (c * K + i)) := by
  intro c hc
  have hcl : c < cs.length := hc.trans_le (min_le_left _ _)
  unfold truncChunksZ
  rw [show List.range cs.length = List.range' 0 cs.length from (List.range_eq_range' ..)]
  rw [filterMap_zip_range_prefix 0 (fun c x => truncChunkZ W K lim c x) (nChunks K lim)
    (fun c => c * K < lim) 0 cs (fun c => by rw [Nat.zero_add, ← lt_nChunks_iff hK])]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc, Option.map_some,
    Option.getD_some, Nat.zero_add, (hcs c hcl).2, truncChunkZ_eq hW hK28 (hcs c hcl).1]
  rfl

theorem map_range_getD_eq_map {α β : Type*} (d : α) (f : α → β) (xs : List α) :
    (List.range xs.length).map (fun u => f (xs.getD u d)) = xs.map f := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1)]

def truncVecZ (W K lim : ℕ) (xs : List (List ℕ)) : List (List ℕ) :=
  (List.range (min xs.length (nChunks K lim))).map fun c =>
    let tail := truncChunkZTail W K lim c
    let row := xs.getD c []
    (List.range row.length).map fun u => truncChunkZWith W K lim c tail (row.getD u 0)

theorem truncVecZ_len (W K lim : ℕ) (xs : List (List ℕ)) :
    (truncVecZ W K lim xs).length = min xs.length (nChunks K lim) := by
  simp [truncVecZ]

theorem truncVecZ_enc {W K lim d : ℕ} (hW : 2 ≤ W) (hK28 : K < 2 ^ 28)
    {xs : List (List ℕ)} {F : ℕ → ℕ → ℤ}
    (hxs : ∀ c < xs.length, EncList W K (2 ^ d) (xs.getD c []) (fun u r => F u (c * K + r))) :
    ∀ c < (truncVecZ W K lim xs).length,
      EncList W K (2 ^ d) ((truncVecZ W K lim xs).getD c [])
        (fun u r => truncFnZ lim (F u) (c * K + r)) := by
  intro c hc
  rw [truncVecZ_len] at hc
  have hcs : c < xs.length := hc.trans_le (min_le_left _ _)
  unfold truncVecZ
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc, Option.map_some,
    Option.getD_some]
  dsimp only
  rw [map_range_getD_eq_map 0]
  have hrow := hxs c hcs
  refine ⟨by rw [List.length_map, hrow.1], fun t ht => ?_⟩
  have htr := hrow.2 t ht
  refine ⟨fun m hm => ?_, ?_⟩
  · dsimp only [truncFnZ]
    split_ifs
    · exact htr.1 m hm
    · have hpos : (0 : ℤ) < 2 ^ (W - 1) := by positivity
      exact ⟨by linarith, hpos⟩
  · have ht_len : t < (xs.getD c []).length := hrow.1.symm ▸ ht
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem ht_len,
      Option.map_some, Option.getD_some]
    have hget : (xs.getD c [])[t]'ht_len = encZ W K (fun r => F t (c * K + r)) := by
      have h := htr.2
      rw [List.getD_eq_getElem?_getD (l := xs.getD c []), List.getElem?_eq_getElem ht_len, Option.getD_some] at h
      exact h
    rw [hget, truncChunkZWith_eq, truncChunkZ_eq hW hK28 htr.1]
    rfl

def coarsenVecZ (s d1 K : ℕ) (xs : List (List ℕ)) : List (List ℕ) :=
  match s with
  | 4 => xs.map (fun row => row.map (coarsen4Z 44 (d1 - 2) (K / 4)))
  | 16 => xs.map (fun row => row.map (coarsen16Z 44 (d1 - 4) (K / 16)))
  | 64 => xs.map (fun row => row.map (coarsen64Z 44 (d1 - 6) (K / 64)))
  | _ => xs

theorem coarsenVecZ_len (s d1 K : ℕ) (xs : List (List ℕ)) :
    (coarsenVecZ s d1 K xs).length = xs.length := by
  unfold coarsenVecZ
  split <;> simp

def coarsenListZ (s d1 K : ℕ) (xs : List ℕ) : List ℕ :=
  match s with
  | 4 => xs.map (coarsen4Z 44 (d1 - 2) (K / 4))
  | 16 => xs.map (coarsen16Z 44 (d1 - 4) (K / 16))
  | 64 => xs.map (coarsen64Z 44 (d1 - 6) (K / 64))
  | _ => xs

theorem coarsenListZ_len (s d1 K : ℕ) (xs : List ℕ) :
    (coarsenListZ s d1 K xs).length = xs.length := by
  unfold coarsenListZ
  split <;> simp

theorem coarsenListZ_step_eq {s M nOut : ℕ}
    {B : ℤ} (hSB : (s : ℤ) * B < (2 ^ 43 : ℤ)) (op : ℕ → ℕ)
    (hop : ∀ {f : ℕ → ℤ}, (∀ j < s * M, |f j| ≤ B) →
      op (encZ 44 (s * M) f) = encZ 44 M (fun i => ∑ k ∈ range s, f (s * i + k)))
    {xs : List ℕ} {F : ℕ → ℤ}
    (hlen : xs.length = nOut)
    (hxs : ∀ c < nOut, xs.getD c 0 = encZ 44 (s * M) (fun r => F (c * (s * M) + r)))
    (hF_le : ∀ x < nOut * (s * M), |F x| ≤ B) :
    (xs.map op).length = nOut ∧
    (∀ c < nOut, InBounds 44 M (fun i => coarsenFnZ s F (c * M + i)) ∧
      (xs.map op).getD c 0 = encZ 44 M (fun i => coarsenFnZ s F (c * M + i))) := by
  refine ⟨by simp [hlen], fun c hc => ?_⟩
  have hIn : InBounds 44 M (fun i => coarsenFnZ s F (c * M + i)) := fun i hi => by
    have hle : |coarsenFnZ s F (c * M + i)| ≤ (s : ℤ) * B := by
      unfold coarsenFnZ
      calc |∑ r ∈ range s, F (s * (c * M + i) + r)|
          ≤ ∑ r ∈ range s, |F (s * (c * M + i) + r)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ range s, B := Finset.sum_le_sum fun r hr => by
            have hr_lt := mem_range.mp hr
            refine hF_le _ ?_
            calc s * (c * M + i) + r < s * (c * M + i) + s := by omega
              _ = c * (s * M) + s * (i + 1) := by ring
              _ ≤ c * (s * M) + s * M := Nat.add_le_add_left (Nat.mul_le_mul_left s hi) _
              _ = (c + 1) * (s * M) := by ring
              _ ≤ nOut * (s * M) := Nat.mul_le_mul_right _ hc
        _ = (s : ℤ) * B := by simp
    exact abs_lt.mp (hle.trans_lt hSB) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
  refine ⟨hIn, ?_⟩
  have hcl : c < xs.length := hlen.symm ▸ hc
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hcl,
    Option.map_some, Option.getD_some]
  have hget : xs[c]'hcl = encZ 44 (s * M) (fun r => F (c * (s * M) + r)) := by
    have h := hxs c hc
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcl, Option.getD_some] using h
  have hfc : ∀ j < s * M, |F (c * (s * M) + j)| ≤ B := fun j hj =>
    hF_le _ (by calc c * (s * M) + j < c * (s * M) + s * M := by omega
        _ = (c + 1) * (s * M) := by ring
        _ ≤ nOut * (s * M) := Nat.mul_le_mul_right _ hc)
  rw [hget, hop hfc]
  exact congrArg (encZ 44 M) (funext fun i => by
    unfold coarsenFnZ; refine Finset.sum_congr rfl fun r _ => ?_
    congr 1; ring)

private theorem coarsenVecZ_step_eq {s d M nOut : ℕ}
    {B : ℤ} (hSB : (s : ℤ) * B < (2 ^ 43 : ℤ)) (op : ℕ → ℕ)
    (hop : ∀ {f : ℕ → ℤ}, (∀ j < s * M, |f j| ≤ B) →
      op (encZ 44 (s * M) f) = encZ 44 M (fun i => ∑ k ∈ range s, f (s * i + k)))
    {xs : List (List ℕ)} {F : ℕ → ℕ → ℤ}
    (hlen : xs.length = nOut)
    (hxs : ∀ c < nOut, EncList 44 (s * M) (2 ^ d) (xs.getD c []) (fun u r => F u (c * (s * M) + r)))
    (hF_le : ∀ t < 2 ^ d, ∀ x < nOut * (s * M), |F t x| ≤ B) :
    (xs.map (fun row => row.map op)).length = nOut ∧
    ∀ c < nOut, EncList 44 M (2 ^ d) ((xs.map (fun row => row.map op)).getD c [])
      (fun u i => coarsenFnZ s (F u) (c * M + i)) := by
  refine ⟨by simp [hlen], fun c hc => ?_⟩
  have hcl : c < xs.length := hlen.symm ▸ hc
  have hrow := hxs c hc
  have hrow_len : (xs[c]'hcl).length = 2 ^ d := by
    have := hrow.1
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcl, Option.getD_some] using this
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hcl,
    Option.map_some, Option.getD_some]
  refine ⟨by rw [List.length_map, hrow_len], fun t ht => ?_⟩
  have hIn : InBounds 44 M (fun i => coarsenFnZ s (F t) (c * M + i)) := fun i hi => by
    have hle : |coarsenFnZ s (F t) (c * M + i)| ≤ (s : ℤ) * B := by
      unfold coarsenFnZ
      calc |∑ r ∈ range s, F t (s * (c * M + i) + r)|
          ≤ ∑ r ∈ range s, |F t (s * (c * M + i) + r)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ range s, B := Finset.sum_le_sum fun r hr => by
            have hr_lt := mem_range.mp hr
            refine hF_le t ht _ ?_
            calc s * (c * M + i) + r < s * (c * M + i) + s := by omega
              _ = c * (s * M) + s * (i + 1) := by ring
              _ ≤ c * (s * M) + s * M := Nat.add_le_add_left (Nat.mul_le_mul_left s hi) _
              _ = (c + 1) * (s * M) := by ring
              _ ≤ nOut * (s * M) := Nat.mul_le_mul_right _ hc
        _ = (s : ℤ) * B := by simp
    exact abs_lt.mp (hle.trans_lt hSB) |> fun ⟨l, u⟩ => ⟨l.le, u⟩
  refine ⟨hIn, ?_⟩
  have htl : t < (xs[c]'hcl).length := hrow_len.symm ▸ ht
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem htl,
    Option.map_some, Option.getD_some]
  have hget : (xs[c]'hcl)[t]'htl = encZ 44 (s * M) (fun r => F t (c * (s * M) + r)) := by
    have h := (hrow.2 t ht).2
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcl, List.getElem?_eq_getElem htl,
      Option.getD_some] using h
  have hfc : ∀ j < s * M, |F t (c * (s * M) + j)| ≤ B := fun j hj =>
    hF_le t ht _ (by calc c * (s * M) + j < c * (s * M) + s * M := by omega
        _ = (c + 1) * (s * M) := by ring
        _ ≤ nOut * (s * M) := Nat.mul_le_mul_right _ hc)
  rw [hget, hop hfc]
  exact congrArg (encZ 44 M) (funext fun i => by
    unfold coarsenFnZ; refine Finset.sum_congr rfl fun r _ => ?_; congr 1; ring)

theorem coarsenFnZ_step (a b : ℕ) (F : ℕ → ℤ) (m : ℕ) :
    coarsenFnZ a (coarsenFnZ b F) m = coarsenFnZ (b * a) F m := by
  unfold coarsenFnZ
  have h := sum_block_mul F a b (a * m)
  have h2 : (∑ k ∈ range (a * b), F (b * (a * m) + k)) =
      ∑ k ∈ range (b * a), F (b * a * m + k) := by
    rw [show a * b = b * a by ring]
    exact Finset.sum_congr rfl fun k _ => by congr 1; ring
  exact h.trans h2

private theorem coarsenFnZ_trunc_cascade {s1 s2 lim1 lim2 : ℕ} (hlim : s2 * lim2 ≤ lim1)
    (F : ℕ → ℤ) (x : ℕ) :
    truncFnZ lim2 (coarsenFnZ s2 (truncFnZ lim1 (coarsenFnZ s1 F))) x =
      truncFnZ lim2 (coarsenFnZ (s1 * s2) F) x := by
  unfold truncFnZ
  split_ifs with hx
  · rw [← coarsenFnZ_step s2 s1 F x]
    unfold coarsenFnZ
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := mem_range.mp hr
    have hrlt : s2 * x + r < lim1 :=
      calc s2 * x + r < s2 * x + s2 := by omega
        _ = s2 * (x + 1) := by ring
        _ ≤ s2 * lim2 := Nat.mul_le_mul_left s2 hx
        _ ≤ lim1 := hlim
    simp only [truncFnZ, if_pos hrlt]
  · rfl

def coarsenTruncListZ (r W Kout lim : ℕ) (xs : List ℕ) : List ℕ :=
  let nOut := min xs.length (nChunks Kout lim)
  (List.range nOut).map fun c =>
    let plan := mkCoarsenPlan r W Kout (min Kout (lim - c * Kout))
    applyCoarsenPlan plan (xs.getD c 0)

def coarsenTruncVecZ (r W Kout lim : ℕ) (xs : List (List ℕ)) : List (List ℕ) :=
  let nOut := min xs.length (nChunks Kout lim)
  (List.range nOut).map fun c =>
    let plan := mkCoarsenPlan r W Kout (min Kout (lim - c * Kout))
    let row := xs.getD c []
    (List.range row.length).map fun u => applyCoarsenPlan plan (row.getD u 0)

theorem coarsenTruncListZ_len (r W Kout lim : ℕ) (xs : List ℕ) :
    (coarsenTruncListZ r W Kout lim xs).length = min xs.length (nChunks Kout lim) := by
  simp [coarsenTruncListZ]

theorem coarsenTruncVecZ_len (r W Kout lim : ℕ) (xs : List (List ℕ)) :
    (coarsenTruncVecZ r W Kout lim xs).length = min xs.length (nChunks Kout lim) := by
  simp [coarsenTruncVecZ]

def coarsenTruncChunkZ (r W Kout lim c chunk : ℕ) : ℕ :=
  let plan := mkCoarsenPlan r W Kout (min Kout (lim - c * Kout))
  applyCoarsenPlan plan chunk

def coarsenTruncVecChunkZ (r W Kout lim c : ℕ) (row : List ℕ) : List ℕ :=
  let plan := mkCoarsenPlan r W Kout (min Kout (lim - c * Kout))
  (List.range row.length).map fun u => applyCoarsenPlan plan (row.getD u 0)

theorem coarsenTruncListZ_eq_of_chunks {r W Kout lim : ℕ} {xs ys : List ℕ}
    (hle : nChunks Kout lim ≤ xs.length) (hylen : ys.length = nChunks Kout lim)
    (hget : ∀ c < nChunks Kout lim, ys.getD c 0 = coarsenTruncChunkZ r W Kout lim c (xs.getD c 0)) :
    ys = coarsenTruncListZ r W Kout lim xs := by
  apply List.ext_getElem
  · rw [coarsenTruncListZ_len, min_eq_right hle, hylen]
  · intro c h1 h2
    have hc : c < nChunks Kout lim := hylen ▸ h1
    have hy : ys[c]'h1 = ys.getD c 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
    rw [hy, hget c hc]
    unfold coarsenTruncListZ coarsenTruncChunkZ
    simp

theorem coarsenTruncVecZ_eq_of_chunks {r W Kout lim : ℕ} {xs ys : List (List ℕ)}
    (hle : nChunks Kout lim ≤ xs.length) (hylen : ys.length = nChunks Kout lim)
    (hget : ∀ c < nChunks Kout lim, ys.getD c [] = coarsenTruncVecChunkZ r W Kout lim c (xs.getD c [])) :
    ys = coarsenTruncVecZ r W Kout lim xs := by
  apply List.ext_getElem
  · rw [coarsenTruncVecZ_len, min_eq_right hle, hylen]
  · intro c h1 h2
    have hc : c < nChunks Kout lim := hylen ▸ h1
    have hy : ys[c]'h1 = ys.getD c [] := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
    rw [hy, hget c hc]
    unfold coarsenTruncVecZ coarsenTruncVecChunkZ
    simp

theorem coarsenTruncVecChunkZ_eq_of_ch {r W Kout lim c : ℕ} {row ys : List ℕ}
    (hylen : ys.length = row.length)
    (hget : ∀ u < row.length, ys.getD u 0 = coarsenTruncChunkZ r W Kout lim c (row.getD u 0)) :
    ys = coarsenTruncVecChunkZ r W Kout lim c row := by
  apply List.ext_getElem (by simp [coarsenTruncVecChunkZ, hylen])
  intro u h1 h2
  have hu : u < row.length := hylen ▸ h1
  have hy : ys[u]'h1 = ys.getD u 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  rw [hy, hget u hu]
  unfold coarsenTruncVecChunkZ coarsenTruncChunkZ
  simp

theorem coarsenTruncListZ_sound {r Kout lim : ℕ} (hr : 1 ≤ r) (hKout : 0 < Kout)
    (hK28 : 2 ^ (r - 1) * Kout < 2 ^ 28)
    {xs : List ℕ} {F : ℕ → ℤ} {B : ℤ}
    (hle_n : nChunks Kout lim ≤ xs.length)
    (hB : 0 ≤ B) (hSB : ((2 ^ r : ℕ) : ℤ) * B < (2 ^ 43 : ℤ))
    (hF_le : ∀ x < nChunks Kout lim * (2 ^ r * Kout), |F x| ≤ B)
    (hxs : ∀ c < xs.length, xs.getD c 0 = encZ 44 (2 ^ r * Kout) (fun j => F (c * (2 ^ r * Kout) + j))) :
    (coarsenTruncListZ r 44 Kout lim xs).length = nChunks Kout lim ∧
    (∀ c < nChunks Kout lim,
      (∀ i < Kout, |truncFnZ lim (coarsenFnZ (2 ^ r) F) (c * Kout + i)| < (2 ^ 43 : ℤ)) ∧
      (coarsenTruncListZ r 44 Kout lim xs).getD c 0 =
        encZ 44 Kout (fun i => truncFnZ lim (coarsenFnZ (2 ^ r) F) (c * Kout + i))) ∧
    (∀ x, nChunks Kout lim * Kout ≤ x → truncFnZ lim (coarsenFnZ (2 ^ r) F) x = 0) := by
  have hlen : (coarsenTruncListZ r 44 Kout lim xs).length = nChunks Kout lim := by
    rw [coarsenTruncListZ_len, min_eq_right hle_n]
  have hlim_le : lim ≤ nChunks Kout lim * Kout := by
    have hdiv := Nat.div_add_mod (lim + Kout - 1) Kout
    have hmod := Nat.mod_lt (lim + Kout - 1) hKout
    rw [Nat.mul_comm] at hdiv; unfold nChunks; omega
  refine ⟨hlen, fun c hc => ?_, fun x hx => by simp [truncFnZ, if_neg (by omega : ¬ (x < lim))]⟩
  have hc_xs : c < xs.length := hc.trans_le hle_n
  have hIn : ∀ i < Kout, |truncFnZ lim (coarsenFnZ (2 ^ r) F) (c * Kout + i)| < (2 ^ 43 : ℤ) := fun i hi => by
    unfold truncFnZ
    split_ifs
    · have hle : |coarsenFnZ (2 ^ r) F (c * Kout + i)| ≤ ((2 ^ r : ℕ) : ℤ) * B := by
        unfold coarsenFnZ
        calc |∑ k ∈ range (2 ^ r), F (2 ^ r * (c * Kout + i) + k)|
            ≤ ∑ k ∈ range (2 ^ r), |F (2 ^ r * (c * Kout + i) + k)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ range (2 ^ r), B := Finset.sum_le_sum fun k hk => by
              have hk' := mem_range.mp hk
              refine hF_le _ ?_
              calc 2 ^ r * (c * Kout + i) + k < 2 ^ r * (c * Kout + i) + 2 ^ r := by omega
                _ = c * (2 ^ r * Kout) + 2 ^ r * (i + 1) := by ring
                _ ≤ c * (2 ^ r * Kout) + 2 ^ r * Kout := Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _
                _ = (c + 1) * (2 ^ r * Kout) := by ring
                _ ≤ nChunks Kout lim * (2 ^ r * Kout) := Nat.mul_le_mul_right _ hc
          _ = ((2 ^ r : ℕ) : ℤ) * B := by simp
      exact hle.trans_lt hSB
    · norm_num
  refine ⟨hIn, ?_⟩
  unfold coarsenTruncListZ
  have hcl : c < min xs.length (nChunks Kout lim) := by rw [min_eq_right hle_n]; exact hc
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hcl, Option.map_some, Option.getD_some]
  rw [hxs c hc_xs]
  rw [applyCoarsenPlan_eq]
  have hfc : ∀ j < 2 ^ r * Kout, |F (c * (2 ^ r * Kout) + j)| ≤ B := fun j hj =>
    hF_le _ (by
      calc c * (2 ^ r * Kout) + j < c * (2 ^ r * Kout) + 2 ^ r * Kout := Nat.add_lt_add_left hj _
        _ = (c + 1) * (2 ^ r * Kout) := by ring
        _ ≤ nChunks Kout lim * (2 ^ r * Kout) := Nat.mul_le_mul_right _ hc)
  have hce := coarsenTruncChunkZ_eq (W := 44) hr (by decide) (min_le_left Kout (lim - c * Kout)) hK28 hB hSB hfc
  rw [hce]
  unfold encZ
  refine pack_congr 44 Kout fun i hiK => congrArg (fun z : ℤ => (z + 2 ^ (44 - 1)).toNat) ?_
  have hiff : i < min Kout (lim - c * Kout) ↔ c * Kout + i < lim := by omega
  unfold truncFnZ coarsenFnZ
  simp only [hiff]
  split_ifs
  · refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; ring
  · rfl

theorem coarsenTruncVecZ_sound {r d Kout lim : ℕ} (hr : 1 ≤ r) (hKout : 0 < Kout)
    (hK28 : 2 ^ (r - 1) * Kout < 2 ^ 28)
    {xs : List (List ℕ)} {F : ℕ → ℕ → ℤ} {B : ℤ}
    (hle_n : nChunks Kout lim ≤ xs.length)
    (hB : 0 ≤ B) (hSB : ((2 ^ r : ℕ) : ℤ) * B < (2 ^ 43 : ℤ))
    (hF_le : ∀ u < 2 ^ d, ∀ x < nChunks Kout lim * (2 ^ r * Kout), |F u x| ≤ B)
    (hxs : ∀ c < xs.length, EncList 44 (2 ^ r * Kout) (2 ^ d) (xs.getD c [])
      (fun u j => F u (c * (2 ^ r * Kout) + j))) :
    (coarsenTruncVecZ r 44 Kout lim xs).length = nChunks Kout lim ∧
    (∀ c < nChunks Kout lim,
      EncList 44 Kout (2 ^ d) ((coarsenTruncVecZ r 44 Kout lim xs).getD c [])
        (fun u i => truncFnZ lim (coarsenFnZ (2 ^ r) (F u)) (c * Kout + i))) ∧
    (∀ u x, nChunks Kout lim * Kout ≤ x → truncFnZ lim (coarsenFnZ (2 ^ r) (F u)) x = 0) := by
  have hlen : (coarsenTruncVecZ r 44 Kout lim xs).length = nChunks Kout lim := by
    rw [coarsenTruncVecZ_len, min_eq_right hle_n]
  have hlim_le : lim ≤ nChunks Kout lim * Kout := by
    have hdiv := Nat.div_add_mod (lim + Kout - 1) Kout
    have hmod := Nat.mod_lt (lim + Kout - 1) hKout
    rw [Nat.mul_comm] at hdiv; unfold nChunks; omega
  refine ⟨hlen, fun c hc => ?_, fun u x hx => by simp [truncFnZ, if_neg (by omega : ¬ (x < lim))]⟩
  have hc_xs : c < xs.length := hc.trans_le hle_n
  have hcl : c < min xs.length (nChunks Kout lim) := by rw [min_eq_right hle_n]; exact hc
  unfold coarsenTruncVecZ
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hcl, Option.map_some, Option.getD_some]
  dsimp only
  rw [map_range_getD_eq_map 0]
  have hrow := hxs c hc_xs
  refine ⟨by rw [List.length_map, hrow.1], fun u hu => ?_⟩
  have hIn : InBounds 44 Kout (fun i => truncFnZ lim (coarsenFnZ (2 ^ r) (F u)) (c * Kout + i)) := fun i hi => by
    dsimp only
    unfold truncFnZ
    split_ifs
    · have hle : |coarsenFnZ (2 ^ r) (F u) (c * Kout + i)| ≤ ((2 ^ r : ℕ) : ℤ) * B := by
        unfold coarsenFnZ
        calc |∑ k ∈ range (2 ^ r), F u (2 ^ r * (c * Kout + i) + k)|
            ≤ ∑ k ∈ range (2 ^ r), |F u (2 ^ r * (c * Kout + i) + k)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ range (2 ^ r), B := Finset.sum_le_sum fun k hk => by
              have hk' := mem_range.mp hk
              refine hF_le u hu _ ?_
              calc 2 ^ r * (c * Kout + i) + k < 2 ^ r * (c * Kout + i) + 2 ^ r := by omega
                _ = c * (2 ^ r * Kout) + 2 ^ r * (i + 1) := by ring
                _ ≤ c * (2 ^ r * Kout) + 2 ^ r * Kout := Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _
                _ = (c + 1) * (2 ^ r * Kout) := by ring
                _ ≤ nChunks Kout lim * (2 ^ r * Kout) := Nat.mul_le_mul_right _ hc
          _ = ((2 ^ r : ℕ) : ℤ) * B := by simp
      exact abs_lt.mp (hle.trans_lt hSB) |> fun ⟨l, u'⟩ => ⟨l.le, u'⟩
    · have hpos : (0 : ℤ) < 2 ^ (44 - 1) := by norm_num
      exact ⟨by linarith, hpos⟩
  refine ⟨hIn, ?_⟩
  have hu_len : u < (xs.getD c []).length := hrow.1.symm ▸ hu
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hu_len, Option.map_some, Option.getD_some]
  have hget : (xs.getD c [])[u]'hu_len = encZ 44 (2 ^ r * Kout) (fun j => F u (c * (2 ^ r * Kout) + j)) := by
    have h := (hrow.2 u hu).2
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu_len, Option.getD_some] at h
  have hfc : ∀ j < 2 ^ r * Kout, |F u (c * (2 ^ r * Kout) + j)| ≤ B := fun j hj =>
    hF_le u hu _ (by
      calc c * (2 ^ r * Kout) + j < c * (2 ^ r * Kout) + 2 ^ r * Kout := Nat.add_lt_add_left hj _
        _ = (c + 1) * (2 ^ r * Kout) := by ring
        _ ≤ nChunks Kout lim * (2 ^ r * Kout) := Nat.mul_le_mul_right _ hc)
  have hce := coarsenTruncChunkZ_eq (W := 44) hr (by decide) (min_le_left Kout (lim - c * Kout)) hK28 hB hSB hfc
  rw [applyCoarsenPlan_eq, hget, hce]
  unfold encZ
  refine pack_congr 44 Kout fun i hiK => congrArg (fun z : ℤ => (z + 2 ^ (44 - 1)).toNat) ?_
  have hiff : i < min Kout (lim - c * Kout) ↔ c * Kout + i < lim := by omega
  unfold truncFnZ coarsenFnZ
  simp only [hiff]
  split_ifs
  · refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; ring
  · rfl

def repackList44to30 (d M : ℕ) (xs : List ℕ) : List ℕ :=
  xs.map (repackZ44to30 d M)

def repackVec44to30 (d M : ℕ) (xs : List (List ℕ)) : List (List ℕ) :=
  xs.map (fun row => row.map (repackZ44to30 d M))

def expandList30to44 (d M : ℕ) (xs : List ℕ) : List ℕ :=
  xs.map (repackZ30to44 d M)

def expandVec30to44 (d M : ℕ) (xs : List (List ℕ)) : List (List ℕ) :=
  xs.map (fun row => row.map (repackZ30to44 d M))


private def mergeTuple {B p r : ℕ} (a : Tuple B p) (b : Tuple B r) : Tuple B (p + r) :=
  Fin.append a b

private theorem splitL_merge {B p r : ℕ} (a : Tuple B p) (b : Tuple B r) :
    splitL (mergeTuple a b) = a := by
  funext i; simp [splitL, mergeTuple, Fin.append_left]

private theorem splitR_merge {B p r : ℕ} (a : Tuple B p) (b : Tuple B r) :
    splitR (mergeTuple a b) = b := by
  funext j; simp [splitR, mergeTuple, Fin.append_right]

private theorem merge_split {B p r : ℕ} (t : Tuple B (p + r)) :
    mergeTuple (splitL t) (splitR t) = t := by
  funext k
  by_cases h : k.val < p
  · simp [mergeTuple, splitL, Fin.append, Fin.addCases, h]
  · simp [mergeTuple, splitR, Fin.append, Fin.addCases, h]

private theorem product_split {B p r : ℕ} (t : Tuple B (p + r)) :
    product t = product (splitL t) * product (splitR t) := by
  simp only [product, splitL, splitR, Fin.prod_univ_add]

private theorem index_split {B p r : ℕ} (bin : ℕ → ℕ) (t : Tuple B (p + r)) :
    index bin t = index bin (splitL t) + index bin (splitR t) := by
  simp only [index, splitL, splitR, Fin.sum_univ_add]

/-! ## Residue-Resolved Stage Functions and `fwdBlock` Commutation -/

noncomputable def resStageFn (k p u m : ℕ) : ℤ :=
  let R := 4194304 / 2 ^ k
  if p ≤ 4 then
    (count (4 * 2 ^ k) capB (logBin R) p ((oddResidues k).getD u 0) (p * jBase k + m) : ℤ)
  else
    (pairConvCount (4 * 2 ^ k) capB (logBin R) (stageStride p) 4 (p - 4)
      ((oddResidues k).getD u 0) ((p * jBase k) / stageStride p + m) : ℤ)

private theorem oddResidues_unique {k : ℕ} (hk : k ≤ 4) :
    ∀ r < 4 * 2 ^ k, r.Coprime (4 * 2 ^ k) → ∃! u, u < 2 * 2 ^ k ∧ (oddResidues k).getD u 0 = r := by
  have hok : ∀ k ≤ 4, (List.range (4 * 2 ^ k)).all (fun r =>
      !r.Coprime (4 * 2 ^ k) || (oddResidues k).contains r) = true := by decide
  have hlen : ∀ k ≤ 4, (oddResidues k).length = 2 * 2 ^ k := by decide
  have hnd : ∀ k ≤ 4, (oddResidues k).Nodup := by decide
  intro r hr hcop
  have hmem : r ∈ oddResidues k := by
    have ha := List.all_eq_true.mp (hok k hk) r (List.mem_range.mpr hr)
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq] at ha
    rcases ha with hfalse | hmem
    · exact absurd (decide_eq_true hcop) (by simp [hfalse])
    · exact hmem
  obtain ⟨u, hu, hget⟩ := List.mem_iff_getElem.mp hmem
  have hgetu : (oddResidues k).getD u 0 = r := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some, hget]
  refine ⟨u, ⟨by rw [← hlen k hk]; exact hu, hgetu⟩, ?_⟩
  rintro v ⟨hv, hgetv⟩
  have hv' : v < (oddResidues k).length := by rw [hlen k hk]; exact hv
  have h1 : (oddResidues k)[u]'hu = (oddResidues k)[v]'hv' := by
    have hg1 : (oddResidues k).getD u 0 = (oddResidues k)[u]'hu := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
    have hg2 : (oddResidues k).getD v 0 = (oddResidues k)[v]'hv' := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv', Option.getD_some]
    exact ((hg1.symm.trans hgetu).trans hgetv.symm).trans hg2
  exact ((List.Nodup.getElem_inj_iff (hnd k hk)).mp h1).symm

private theorem oddResidues_lt_q {k : ℕ} (hk : k ≤ 4) {u : ℕ} (hu : u < 2 * 2 ^ k) :
    (oddResidues k).getD u 0 < 4 * 2 ^ k := by
  have hbd : ∀ k ≤ 4, (oddResidues k).all (fun r => r < 4 * 2 ^ k) = true := by decide
  have hlen : ∀ k ≤ 4, (oddResidues k).length = 2 * 2 ^ k := by decide
  have hu' : u < (oddResidues k).length := by rw [hlen k hk]; exact hu
  have hm := List.all_eq_true.mp (hbd k hk) _ (List.getElem_mem hu')
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu', Option.getD_some,
    decide_eq_true_eq] using hm

theorem sum_oddResidues_pairConv {k B s p r : ℕ} (hk : k ≤ 4) (hs : 0 < s) (bin : ℕ → ℕ) (i : ℕ) :
    (∑ u ∈ range (2 * 2 ^ k), pairConvCount (4 * 2 ^ k) B bin s p r ((oddResidues k).getD u 0) i) =
      pairConvCount 1 B bin s p r 0 i := by
  classical
  have hq_pos : 0 < 4 * 2 ^ k := by positivity
  simp_rw [pairConvCount_tuples hs hq_pos, pairConvCount_tuples hs (by decide : 0 < 1)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hi : pairIndex s bin t = i
  · have hcop_prod : (product t).Coprime wheel := by
      unfold product; exact Nat.Coprime.prod_left fun j _ => (t j).prop.2
    have hcop_q : (product t).Coprime (4 * 2 ^ k) := coprime_pow2_of_wheel k hcop_prod
    have hcop_mod : (product t % (4 * 2 ^ k)).Coprime (4 * 2 ^ k) := by
      rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]; exact hcop_q
    obtain ⟨u0, ⟨hu0, hget0⟩, hu_uniq⟩ :=
      oddResidues_unique hk (product t % (4 * 2 ^ k)) (Nat.mod_lt _ hq_pos) hcop_mod
    rw [Finset.sum_eq_single u0]
    · have hm0 : (oddResidues k).getD u0 0 % (4 * 2 ^ k) = product t % (4 * 2 ^ k) := by
        rw [hget0, Nat.mod_mod]
      rw [hm0]
      simp [hi, Nat.mod_one]
    · intro u hu hne
      have hu_lt := mem_range.mp hu
      have hne_mod : product t % (4 * 2 ^ k) ≠ (oddResidues k).getD u 0 % (4 * 2 ^ k) := by
        intro heq
        rw [Nat.mod_eq_of_lt (oddResidues_lt_q hk hu_lt)] at heq
        exact hne (hu_uniq u ⟨hu_lt, heq.symm⟩)
      simp only [List.getD_eq_getElem?_getD] at hne_mod
      simp [hi, hne_mod, Nat.mod_one]
    · intro hnot; exact (hnot (mem_range.mpr hu0)).elim
  · simp [hi, Nat.mod_one]

theorem sum_resStageFn {k p : ℕ} (hk : k ≤ 4) (hp : 1 ≤ p) (hp8 : p ≤ 7) (m : ℕ) :
    (∑ u ∈ range (2 * 2 ^ k), |resStageFn k p u m|) = (stageFn k p m : ℤ) := by
  have hnn : ∀ u, |resStageFn k p u m| = resStageFn k p u m := fun u => by
    unfold resStageFn; split_ifs <;> exact abs_of_nonneg (Int.natCast_nonneg _)
  simp_rw [hnn]
  unfold resStageFn stageFn
  by_cases hp4 : p ≤ 4
  · simp only [hp4, ↓reduceIte]
    exact_mod_cast sum_oddResidues_count hk _ _
  · have hs_pos : 0 < stageStride p := by
      have hp5 : p = 5 ∨ p = 6 ∨ p = 7 := by omega
      rcases hp5 with rfl | rfl | rfl <;> decide
    simp only [hp4, ↓reduceIte]
    exact_mod_cast sum_oddResidues_pairConv hk hs_pos _ _

private theorem count_group_conv {k : ℕ} (hk : k ≤ 4) (B p r : ℕ) (bin : ℕ → ℕ)
    {u : ℕ} (hu : u < 2 * 2 ^ k) (m : ℕ) :
    (count (4 * 2 ^ k) B bin (p + r) ((oddResidues k).getD u 0) m : ℤ) =
      fullGroupConv k
        (fun u1 x => (count (4 * 2 ^ k) B bin p ((oddResidues k).getD u1 0) x : ℤ))
        (fun u2 y => (count (4 * 2 ^ k) B bin r ((oddResidues k).getD u2 0) y : ℤ)) u m := by
  classical
  have hq_pos : 0 < 4 * 2 ^ k := by positivity
  have hcov := oddResidues_unique hk
  have hlt : ∀ u < 2 * 2 ^ k, (oddResidues k).getD u 0 < 4 * 2 ^ k := fun u hu => oddResidues_lt_q hk hu
  have hnat :
      count (4 * 2 ^ k) B bin (p + r) ((oddResidues k).getD u 0) m =
      ∑ x ∈ range (m + 1), ∑ u1 ∈ range (2 * 2 ^ k), ∑ u2 ∈ range (2 * 2 ^ k),
        if groupMulIdx k u1 u2 = u then
          count (4 * 2 ^ k) B bin p ((oddResidues k).getD u1 0) x *
          count (4 * 2 ^ k) B bin r ((oddResidues k).getD u2 0) (m - x)
        else 0 := by
    simp only [count_tuples]
    have hsplit_sum :
        (∑ x ∈ range (m + 1), ∑ u1 ∈ range (2 * 2 ^ k), ∑ u2 ∈ range (2 * 2 ^ k),
          if groupMulIdx k u1 u2 = u then
            (∑ a : Tuple B p, if index bin a = x ∧ product a % (4 * 2 ^ k) = (oddResidues k).getD u1 0 % (4 * 2 ^ k) then 1 else 0) *
            (∑ b : Tuple B r, if index bin b = m - x ∧ product b % (4 * 2 ^ k) = (oddResidues k).getD u2 0 % (4 * 2 ^ k) then 1 else 0)
          else 0) =
        ∑ a : Tuple B p, ∑ b : Tuple B r,
          if index bin a + index bin b = m ∧ (product a * product b) % (4 * 2 ^ k) = (oddResidues k).getD u 0 % (4 * 2 ^ k) then 1 else 0 := by
      have hexp : ∀ x u1 u2,
          (if groupMulIdx k u1 u2 = u then
            (∑ a : Tuple B p, if index bin a = x ∧ product a % (4 * 2 ^ k) = (oddResidues k).getD u1 0 % (4 * 2 ^ k) then 1 else 0) *
            (∑ b : Tuple B r, if index bin b = m - x ∧ product b % (4 * 2 ^ k) = (oddResidues k).getD u2 0 % (4 * 2 ^ k) then 1 else 0)
          else 0) =
          ∑ a : Tuple B p, ∑ b : Tuple B r,
            if groupMulIdx k u1 u2 = u ∧ index bin a = x ∧ index bin b = m - x ∧
               product a % (4 * 2 ^ k) = (oddResidues k).getD u1 0 % (4 * 2 ^ k) ∧
               product b % (4 * 2 ^ k) = (oddResidues k).getD u2 0 % (4 * 2 ^ k) then 1 else 0 := by
        intro x u1 u2
        by_cases hg : groupMulIdx k u1 u2 = u
        · rw [if_pos hg, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases h1 : index bin a = x ∧ product a % (4 * 2 ^ k) = (oddResidues k).getD u1 0 % (4 * 2 ^ k) <;>
          by_cases h2 : index bin b = m - x ∧ product b % (4 * 2 ^ k) = (oddResidues k).getD u2 0 % (4 * 2 ^ k)
          · simp [hg, h1, h2]
          · rw [if_neg h2, mul_zero, if_neg (fun h => h2 ⟨h.2.2.1, h.2.2.2.2⟩)]
          · rw [if_neg h1, zero_mul, if_neg (fun h => h1 ⟨h.2.1, h.2.2.2.1⟩)]
          · rw [if_neg h1, zero_mul, if_neg (fun h => h1 ⟨h.2.1, h.2.2.2.1⟩)]
        · rw [if_neg hg]; symm; apply Finset.sum_eq_zero; intro a _; apply Finset.sum_eq_zero; intro b _
          rw [if_neg (fun h => hg h.1)]
      simp_rw [hexp]
      have hcomm1 : ∀ x, (∑ u1 ∈ range (2 * 2 ^ k), ∑ u2 ∈ range (2 * 2 ^ k), ∑ a : Tuple B p, ∑ b : Tuple B r,
          if groupMulIdx k u1 u2 = u ∧ index bin a = x ∧ index bin b = m - x ∧
             product a % (4 * 2 ^ k) = (oddResidues k).getD u1 0 % (4 * 2 ^ k) ∧
             product b % (4 * 2 ^ k) = (oddResidues k).getD u2 0 % (4 * 2 ^ k) then 1 else 0) =
          ∑ a : Tuple B p, ∑ b : Tuple B r, ∑ u1 ∈ range (2 * 2 ^ k), ∑ u2 ∈ range (2 * 2 ^ k),
            if groupMulIdx k u1 u2 = u ∧ index bin a = x ∧ index bin b = m - x ∧
               product a % (4 * 2 ^ k) = (oddResidues k).getD u1 0 % (4 * 2 ^ k) ∧
               product b % (4 * 2 ^ k) = (oddResidues k).getD u2 0 % (4 * 2 ^ k) then 1 else 0 := by
        intro x
        calc _ = ∑ u1 ∈ range (2 * 2 ^ k), ∑ a : Tuple B p, ∑ u2 ∈ range (2 * 2 ^ k), ∑ b : Tuple B r, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ u1 ∈ range (2 * 2 ^ k), ∑ a : Tuple B p, ∑ b : Tuple B r, ∑ u2 ∈ range (2 * 2 ^ k), _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ a : Tuple B p, ∑ u1 ∈ range (2 * 2 ^ k), ∑ b : Tuple B r, ∑ u2 ∈ range (2 * 2 ^ k), _ :=
              Finset.sum_comm
          _ = ∑ a : Tuple B p, ∑ b : Tuple B r, ∑ u1 ∈ range (2 * 2 ^ k), ∑ u2 ∈ range (2 * 2 ^ k), _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      simp_rw [hcomm1]
      rw [Finset.sum_comm]
      calc _ = ∑ a : Tuple B p, ∑ b : Tuple B r, ∑ x ∈ range (m + 1),
            ∑ u1 ∈ range (2 * 2 ^ k), ∑ u2 ∈ range (2 * 2 ^ k),
              if groupMulIdx k u1 u2 = u ∧ index bin a = x ∧ index bin b = m - x ∧
                 product a % (4 * 2 ^ k) = (oddResidues k).getD u1 0 % (4 * 2 ^ k) ∧
                 product b % (4 * 2 ^ k) = (oddResidues k).getD u2 0 % (4 * 2 ^ k) then 1 else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a : Tuple B p, ∑ b : Tuple B r,
            if index bin a + index bin b = m ∧ (product a * product b) % (4 * 2 ^ k) = (oddResidues k).getD u 0 % (4 * 2 ^ k) then 1 else 0 := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            have hcopA : ((product a) % (4 * 2 ^ k)).Coprime (4 * 2 ^ k) := by
              rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
              exact coprime_pow2_of_wheel k (Nat.Coprime.prod_left fun j _ => (a j).prop.2)
            have hcopB : ((product b) % (4 * 2 ^ k)).Coprime (4 * 2 ^ k) := by
              rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
              exact coprime_pow2_of_wheel k (Nat.Coprime.prod_left fun j _ => (b j).prop.2)
            obtain ⟨u1₀, ⟨hu1₀, hget1⟩, hu1_uniq⟩ := hcov _ (Nat.mod_lt _ hq_pos) hcopA
            obtain ⟨u2₀, ⟨hu2₀, hget2⟩, hu2_uniq⟩ := hcov _ (Nat.mod_lt _ hq_pos) hcopB
            have hmul_grp : (product a * product b) % (4 * 2 ^ k) =
                (oddResidues k).getD (groupMulIdx k u1₀ u2₀) 0 := by
              rw [Nat.mul_mod, ← hget1, ← hget2, ← oddResidues_mul_spec hk hu1₀ hu2₀]
            have hgrp_iff : groupMulIdx k u1₀ u2₀ = u ↔
                (product a * product b) % (4 * 2 ^ k) = (oddResidues k).getD u 0 % (4 * 2 ^ k) := by
              rw [hmul_grp, Nat.mod_eq_of_lt (hlt u hu)]
              constructor
              · rintro rfl; rfl
              · intro heq
                have hcop_u : ((oddResidues k).getD u 0).Coprime (4 * 2 ^ k) := by
                  have hcop_mul : ((oddResidues k).getD (groupMulIdx k u1₀ u2₀) 0).Coprime (4 * 2 ^ k) := by
                    rw [← hmul_grp, Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
                    exact (coprime_pow2_of_wheel k (Nat.Coprime.prod_left fun j _ => (a j).prop.2)).mul_left
                      (coprime_pow2_of_wheel k (Nat.Coprime.prod_left fun j _ => (b j).prop.2))
                  rw [heq] at hcop_mul; exact hcop_mul
                obtain ⟨_, _, huniq⟩ := hcov ((oddResidues k).getD u 0) (hlt u hu) hcop_u
                exact (huniq (groupMulIdx k u1₀ u2₀) ⟨groupMulIdx_lt hu1₀ hu2₀, heq⟩).trans (huniq u ⟨hu, rfl⟩).symm
            by_cases hmab : index bin a + index bin b = m
            · have hx0 : index bin a ∈ range (m + 1) := mem_range.mpr (by omega)
              rw [Finset.sum_eq_single (index bin a)
                (fun x _ hne => Finset.sum_eq_zero fun u1 _ => Finset.sum_eq_zero fun u2 _ => if_neg fun h => hne h.2.1.symm)
                (fun h => (h hx0).elim)]
              rw [Finset.sum_eq_single u1₀
                (fun u1 hu1 hne => Finset.sum_eq_zero fun u2 _ => if_neg fun h => by
                  have heq : (oddResidues k).getD u1 0 = product a % (4 * 2 ^ k) := by
                    have := h.2.2.2.1; rw [Nat.mod_eq_of_lt (hlt u1 (mem_range.mp hu1))] at this; exact this.symm
                  exact hne (hu1_uniq u1 ⟨mem_range.mp hu1, heq⟩))
                (fun h => (h (mem_range.mpr hu1₀)).elim)]
              rw [Finset.sum_eq_single u2₀
                (fun u2 hu2 hne => if_neg fun h => by
                  have heq : (oddResidues k).getD u2 0 = product b % (4 * 2 ^ k) := by
                    have := h.2.2.2.2; rw [Nat.mod_eq_of_lt (hlt u2 (mem_range.mp hu2))] at this; exact this.symm
                  exact hne (hu2_uniq u2 ⟨mem_range.mp hu2, heq⟩))
                (fun h => (h (mem_range.mpr hu2₀)).elim)]
              by_cases hmod : (product a * product b) % (4 * 2 ^ k) = (oddResidues k).getD u 0 % (4 * 2 ^ k)
              · have hg0 := hgrp_iff.mpr hmod
                simp only [List.getD_eq_getElem?_getD] at hget1 hget2 hmod
                simp [hmab, hmod, hg0, hget1, hget2, show m - index bin a = index bin b by omega]
              · have hg0 : groupMulIdx k u1₀ u2₀ ≠ u := fun h => hmod (hgrp_iff.mp h)
                simp only [List.getD_eq_getElem?_getD] at hmod
                simp [hmab, hmod, hg0]
            · rw [if_neg (fun h => hmab h.1)]
              refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun u1 _ => Finset.sum_eq_zero fun u2 _ => ?_
              refine if_neg fun ⟨_, hxa, hxb, _, _⟩ => ?_
              have hxm : x ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hx)
              apply hmab; omega
    rw [hsplit_sum, ← Fintype.sum_prod_type']
    apply Fintype.sum_equiv (⟨fun t => (splitL t, splitR t), fun ab => mergeTuple ab.1 ab.2,
      merge_split, fun ab => Prod.ext (splitL_merge ab.1 ab.2) (splitR_merge ab.1 ab.2)⟩)
    intro t
    simp only [Equiv.coe_fn_mk, index_split, product_split]
  unfold fullGroupConv groupMulZ
  rw [show (count (4 * 2 ^ k) B bin (p + r) ((oddResidues k).getD u 0) m : ℤ) =
      ↑(∑ x ∈ range (m + 1), ∑ u1 ∈ range (2 * 2 ^ k), ∑ u2 ∈ range (2 * 2 ^ k),
        if groupMulIdx k u1 u2 = u then
          count (4 * 2 ^ k) B bin p ((oddResidues k).getD u1 0) x *
          count (4 * 2 ^ k) B bin r ((oddResidues k).getD u2 0) (m - x)
        else 0) from congrArg Nat.cast hnat]
  push_cast
  simp [apply_ite Nat.cast]

private theorem pairConv_group_conv {k : ℕ} (hk : k ≤ 4) (B s r : ℕ) (hs : 0 < s) (bin : ℕ → ℕ)
    {u : ℕ} (hu : u < 2 * 2 ^ k) (m : ℕ) :
    (pairConvCount (4 * 2 ^ k) B bin s 4 r ((oddResidues k).getD u 0) m : ℤ) =
      fullGroupConv k
        (fun u1 x => (coarsenCount (4 * 2 ^ k) B bin s 4 ((oddResidues k).getD u1 0) x : ℤ))
        (fun u2 y => (coarsenCount (4 * 2 ^ k) B bin s r ((oddResidues k).getD u2 0) y : ℤ)) u m := by
  classical
  have hq_pos : 0 < 4 * 2 ^ k := by positivity
  have hcov := oddResidues_unique hk
  have hlt : ∀ u < 2 * 2 ^ k, (oddResidues k).getD u 0 < 4 * 2 ^ k := fun u hu => oddResidues_lt_q hk hu
  have hnat :
      pairConvCount (4 * 2 ^ k) B bin s 4 r ((oddResidues k).getD u 0) m =
      ∑ x ∈ range (m + 1), ∑ u1 ∈ range (2 * 2 ^ k), ∑ u2 ∈ range (2 * 2 ^ k),
        if groupMulIdx k u1 u2 = u then
          coarsenCount (4 * 2 ^ k) B bin s 4 ((oddResidues k).getD u1 0) x *
          coarsenCount (4 * 2 ^ k) B bin s r ((oddResidues k).getD u2 0) (m - x)
        else 0 := by
    simp only [pairConvCount_tuples hs hq_pos, coarsenCount_tuples hs]
    have hsplit_sum :
        (∑ x ∈ range (m + 1), ∑ u1 ∈ range (2 * 2 ^ k), ∑ u2 ∈ range (2 * 2 ^ k),
          if groupMulIdx k u1 u2 = u then
            (∑ a : Tuple B 4, if index bin a / s = x ∧ product a % (4 * 2 ^ k) = (oddResidues k).getD u1 0 % (4 * 2 ^ k) then 1 else 0) *
            (∑ b : Tuple B r, if index bin b / s = m - x ∧ product b % (4 * 2 ^ k) = (oddResidues k).getD u2 0 % (4 * 2 ^ k) then 1 else 0)
          else 0) =
        ∑ a : Tuple B 4, ∑ b : Tuple B r,
          if index bin a / s + index bin b / s = m ∧ (product a * product b) % (4 * 2 ^ k) = (oddResidues k).getD u 0 % (4 * 2 ^ k) then 1 else 0 := by
      have hexp : ∀ x u1 u2,
          (if groupMulIdx k u1 u2 = u then
            (∑ a : Tuple B 4, if index bin a / s = x ∧ product a % (4 * 2 ^ k) = (oddResidues k).getD u1 0 % (4 * 2 ^ k) then 1 else 0) *
            (∑ b : Tuple B r, if index bin b / s = m - x ∧ product b % (4 * 2 ^ k) = (oddResidues k).getD u2 0 % (4 * 2 ^ k) then 1 else 0)
          else 0) =
          ∑ a : Tuple B 4, ∑ b : Tuple B r,
            if groupMulIdx k u1 u2 = u ∧ index bin a / s = x ∧ index bin b / s = m - x ∧
               product a % (4 * 2 ^ k) = (oddResidues k).getD u1 0 % (4 * 2 ^ k) ∧
               product b % (4 * 2 ^ k) = (oddResidues k).getD u2 0 % (4 * 2 ^ k) then 1 else 0 := by
        intro x u1 u2
        by_cases hg : groupMulIdx k u1 u2 = u
        · rw [if_pos hg, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases h1 : index bin a / s = x ∧ product a % (4 * 2 ^ k) = (oddResidues k).getD u1 0 % (4 * 2 ^ k) <;>
          by_cases h2 : index bin b / s = m - x ∧ product b % (4 * 2 ^ k) = (oddResidues k).getD u2 0 % (4 * 2 ^ k)
          · simp [hg, h1, h2]
          · rw [if_neg h2, mul_zero, if_neg (fun h => h2 ⟨h.2.2.1, h.2.2.2.2⟩)]
          · rw [if_neg h1, zero_mul, if_neg (fun h => h1 ⟨h.2.1, h.2.2.2.1⟩)]
          · rw [if_neg h1, zero_mul, if_neg (fun h => h1 ⟨h.2.1, h.2.2.2.1⟩)]
        · rw [if_neg hg]; symm; apply Finset.sum_eq_zero; intro a _; apply Finset.sum_eq_zero; intro b _
          rw [if_neg (fun h => hg h.1)]
      simp_rw [hexp]
      have hcomm1 : ∀ x, (∑ u1 ∈ range (2 * 2 ^ k), ∑ u2 ∈ range (2 * 2 ^ k), ∑ a : Tuple B 4, ∑ b : Tuple B r,
          if groupMulIdx k u1 u2 = u ∧ index bin a / s = x ∧ index bin b / s = m - x ∧
             product a % (4 * 2 ^ k) = (oddResidues k).getD u1 0 % (4 * 2 ^ k) ∧
             product b % (4 * 2 ^ k) = (oddResidues k).getD u2 0 % (4 * 2 ^ k) then 1 else 0) =
          ∑ a : Tuple B 4, ∑ b : Tuple B r, ∑ u1 ∈ range (2 * 2 ^ k), ∑ u2 ∈ range (2 * 2 ^ k),
            if groupMulIdx k u1 u2 = u ∧ index bin a / s = x ∧ index bin b / s = m - x ∧
               product a % (4 * 2 ^ k) = (oddResidues k).getD u1 0 % (4 * 2 ^ k) ∧
               product b % (4 * 2 ^ k) = (oddResidues k).getD u2 0 % (4 * 2 ^ k) then 1 else 0 := by
        intro x
        calc _ = ∑ u1 ∈ range (2 * 2 ^ k), ∑ a : Tuple B 4, ∑ u2 ∈ range (2 * 2 ^ k), ∑ b : Tuple B r, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ u1 ∈ range (2 * 2 ^ k), ∑ a : Tuple B 4, ∑ b : Tuple B r, ∑ u2 ∈ range (2 * 2 ^ k), _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ a : Tuple B 4, ∑ u1 ∈ range (2 * 2 ^ k), ∑ b : Tuple B r, ∑ u2 ∈ range (2 * 2 ^ k), _ :=
              Finset.sum_comm
          _ = ∑ a : Tuple B 4, ∑ b : Tuple B r, ∑ u1 ∈ range (2 * 2 ^ k), ∑ u2 ∈ range (2 * 2 ^ k), _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      simp_rw [hcomm1]
      rw [Finset.sum_comm]
      calc _ = ∑ a : Tuple B 4, ∑ b : Tuple B r, ∑ x ∈ range (m + 1),
            ∑ u1 ∈ range (2 * 2 ^ k), ∑ u2 ∈ range (2 * 2 ^ k),
              if groupMulIdx k u1 u2 = u ∧ index bin a / s = x ∧ index bin b / s = m - x ∧
                 product a % (4 * 2 ^ k) = (oddResidues k).getD u1 0 % (4 * 2 ^ k) ∧
                 product b % (4 * 2 ^ k) = (oddResidues k).getD u2 0 % (4 * 2 ^ k) then 1 else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a : Tuple B 4, ∑ b : Tuple B r,
            if index bin a / s + index bin b / s = m ∧ (product a * product b) % (4 * 2 ^ k) = (oddResidues k).getD u 0 % (4 * 2 ^ k) then 1 else 0 := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            have hcopA : ((product a) % (4 * 2 ^ k)).Coprime (4 * 2 ^ k) := by
              rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
              exact coprime_pow2_of_wheel k (Nat.Coprime.prod_left fun j _ => (a j).prop.2)
            have hcopB : ((product b) % (4 * 2 ^ k)).Coprime (4 * 2 ^ k) := by
              rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
              exact coprime_pow2_of_wheel k (Nat.Coprime.prod_left fun j _ => (b j).prop.2)
            obtain ⟨u1₀, ⟨hu1₀, hget1⟩, hu1_uniq⟩ := hcov _ (Nat.mod_lt _ hq_pos) hcopA
            obtain ⟨u2₀, ⟨hu2₀, hget2⟩, hu2_uniq⟩ := hcov _ (Nat.mod_lt _ hq_pos) hcopB
            have hmul_grp : (product a * product b) % (4 * 2 ^ k) =
                (oddResidues k).getD (groupMulIdx k u1₀ u2₀) 0 := by
              rw [Nat.mul_mod, ← hget1, ← hget2, ← oddResidues_mul_spec hk hu1₀ hu2₀]
            have hgrp_iff : groupMulIdx k u1₀ u2₀ = u ↔
                (product a * product b) % (4 * 2 ^ k) = (oddResidues k).getD u 0 % (4 * 2 ^ k) := by
              rw [hmul_grp, Nat.mod_eq_of_lt (hlt u hu)]
              constructor
              · rintro rfl; rfl
              · intro heq
                have hcop_u : ((oddResidues k).getD u 0).Coprime (4 * 2 ^ k) := by
                  have hcop_mul : ((oddResidues k).getD (groupMulIdx k u1₀ u2₀) 0).Coprime (4 * 2 ^ k) := by
                    rw [← hmul_grp, Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
                    exact (coprime_pow2_of_wheel k (Nat.Coprime.prod_left fun j _ => (a j).prop.2)).mul_left
                      (coprime_pow2_of_wheel k (Nat.Coprime.prod_left fun j _ => (b j).prop.2))
                  rw [heq] at hcop_mul; exact hcop_mul
                obtain ⟨_, _, huniq⟩ := hcov ((oddResidues k).getD u 0) (hlt u hu) hcop_u
                exact (huniq (groupMulIdx k u1₀ u2₀) ⟨groupMulIdx_lt hu1₀ hu2₀, heq⟩).trans (huniq u ⟨hu, rfl⟩).symm
            by_cases hmab : index bin a / s + index bin b / s = m
            · have hx0 : index bin a / s ∈ range (m + 1) :=
                mem_range.mpr (Nat.lt_succ_of_le (hmab ▸ Nat.le_add_right _ _))
              rw [Finset.sum_eq_single (index bin a / s)
                (fun x _ hne => Finset.sum_eq_zero fun u1 _ => Finset.sum_eq_zero fun u2 _ => if_neg fun h => hne h.2.1.symm)
                (fun h => (h hx0).elim)]
              rw [Finset.sum_eq_single u1₀
                (fun u1 hu1 hne => Finset.sum_eq_zero fun u2 _ => if_neg fun h => by
                  have heq : (oddResidues k).getD u1 0 = product a % (4 * 2 ^ k) := by
                    have := h.2.2.2.1; rw [Nat.mod_eq_of_lt (hlt u1 (mem_range.mp hu1))] at this; exact this.symm
                  exact hne (hu1_uniq u1 ⟨mem_range.mp hu1, heq⟩))
                (fun h => (h (mem_range.mpr hu1₀)).elim)]
              rw [Finset.sum_eq_single u2₀
                (fun u2 hu2 hne => if_neg fun h => by
                  have heq : (oddResidues k).getD u2 0 = product b % (4 * 2 ^ k) := by
                    have := h.2.2.2.2; rw [Nat.mod_eq_of_lt (hlt u2 (mem_range.mp hu2))] at this; exact this.symm
                  exact hne (hu2_uniq u2 ⟨mem_range.mp hu2, heq⟩))
                (fun h => (h (mem_range.mpr hu2₀)).elim)]
              have hsub_eq : m - index bin a / s = index bin b / s :=
                Nat.sub_eq_of_eq_add (hmab.symm.trans (Nat.add_comm _ _))
              by_cases hmod : (product a * product b) % (4 * 2 ^ k) = (oddResidues k).getD u 0 % (4 * 2 ^ k)
              · have hg0 := hgrp_iff.mpr hmod
                simp only [List.getD_eq_getElem?_getD] at hget1 hget2 hmod
                simp [hmab, hmod, hg0, hget1, hget2, hsub_eq]
              · have hg0 : groupMulIdx k u1₀ u2₀ ≠ u := fun h => hmod (hgrp_iff.mp h)
                simp only [List.getD_eq_getElem?_getD] at hmod
                simp [hmab, hmod, hg0]
            · rw [if_neg (fun h => hmab h.1)]
              refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun u1 _ => Finset.sum_eq_zero fun u2 _ => ?_
              refine if_neg fun ⟨_, hxa, hxb, _, _⟩ => ?_
              have hxm : x ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hx)
              apply hmab; rw [hxa, hxb, Nat.add_sub_cancel' hxm]
    rw [hsplit_sum, ← Fintype.sum_prod_type']
    apply Fintype.sum_equiv (⟨fun t => (splitL t, splitR t), fun ab => mergeTuple ab.1 ab.2,
      merge_split, fun ab => Prod.ext (splitL_merge ab.1 ab.2) (splitR_merge ab.1 ab.2)⟩)
    intro t
    simp only [Equiv.coe_fn_mk, pairIndex, product_split]
  unfold fullGroupConv groupMulZ
  rw [show (pairConvCount (4 * 2 ^ k) B bin s 4 r ((oddResidues k).getD u 0) m : ℤ) =
      ↑(∑ x ∈ range (m + 1), ∑ u1 ∈ range (2 * 2 ^ k), ∑ u2 ∈ range (2 * 2 ^ k),
        if groupMulIdx k u1 u2 = u then
          coarsenCount (4 * 2 ^ k) B bin s 4 ((oddResidues k).getD u1 0) x *
          coarsenCount (4 * 2 ^ k) B bin s r ((oddResidues k).getD u2 0) (m - x)
        else 0) from congrArg Nat.cast hnat]
  push_cast
  simp [apply_ite Nat.cast]

private theorem fullGroupConv_shift (k : ℕ) {F G : ℕ → ℕ → ℤ} (o1 o2 m : ℕ)
    (hF : ∀ u < 2 * 2 ^ k, ∀ x < o1, F u x = 0)
    (hG : ∀ v < 2 * 2 ^ k, ∀ y < o2, G v y = 0) (u : ℕ) :
    fullGroupConv k (fun u1 x => F u1 (o1 + x)) (fun u2 y => G u2 (o2 + y)) u m =
      fullGroupConv k F G u (o1 + o2 + m) := by
  unfold fullGroupConv
  have hz1 : ∀ x < o1, groupMulZ k (fun u1 => F u1 x) (fun u2 => G u2 (o1 + o2 + m - x)) u = 0 := by
    intro x hx; unfold groupMulZ
    apply Finset.sum_eq_zero; intro u1 hu1
    apply Finset.sum_eq_zero; intro u2 _
    split_ifs <;> simp [hF u1 (mem_range.mp hu1) x hx]
  have hz2 : ∀ x, o1 + m < x → x ≤ o1 + o2 + m →
      groupMulZ k (fun u1 => F u1 x) (fun u2 => G u2 (o1 + o2 + m - x)) u = 0 := by
    intro x hx1 hx2; unfold groupMulZ
    apply Finset.sum_eq_zero; intro u1 _
    apply Finset.sum_eq_zero; intro u2 hu2
    split_ifs
    · simp [hG u2 (mem_range.mp hu2) (o1 + o2 + m - x) (by omega)]
    · rfl
  conv_rhs => rw [show o1 + o2 + m + 1 = (o1 + (m + 1)) + o2 by omega, Finset.sum_range_add, Finset.sum_range_add]
  have hlo : (∑ x ∈ range o1, groupMulZ k (fun u1 => F u1 x) (fun u2 => G u2 (o1 + o2 + m - x)) u) = 0 :=
    Finset.sum_eq_zero fun x hx => hz1 x (mem_range.mp hx)
  have hhi : (∑ x ∈ range o2, groupMulZ k (fun u1 => F u1 (o1 + (m + 1) + x))
      (fun u2 => G u2 (o1 + o2 + m - (o1 + (m + 1) + x))) u) = 0 :=
    Finset.sum_eq_zero fun x hx => hz2 _ (by omega) (by have := mem_range.mp hx; omega)
  rw [hlo, hhi, zero_add, add_zero]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx_le : x ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hx)
  rw [show o1 + o2 + m - (o1 + x) = o2 + (m - x) by omega]

private theorem fullGroupConv_trunc_eq (k : ℕ) {F G F' G' : ℕ → ℕ → ℤ} {lim1 lim2 : ℕ}
    (hF : ∀ u < 2 * 2 ^ k, ∀ x < lim1, F' u x = F u x)
    (hG : ∀ v < 2 * 2 ^ k, ∀ y < lim2, G' v y = G v y)
    {m : ℕ} (hm1 : m < lim1) (hm2 : m < lim2) (u : ℕ) :
    fullGroupConv k F' G' u m = fullGroupConv k F G u m := by
  unfold fullGroupConv groupMulZ
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxm : x ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hx)
  refine Finset.sum_congr rfl fun u1 hu1 => Finset.sum_congr rfl fun u2 hu2 => ?_
  split_ifs
  · dsimp only; rw [hF u1 (mem_range.mp hu1) x (by omega), hG u2 (mem_range.mp hu2) (m - x) (by omega)]
  · rfl

theorem resStage_lo_zero {k p : ℕ} (hp : 1 ≤ p) (hp4 : p ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a))
    {u x : ℕ} (hx : x < p * jBase k) :
    count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) p ((oddResidues k).getD u 0) x = 0 := by
  rw [count_tuples]
  apply Finset.sum_eq_zero; intro t _
  have hge : p * jBase k ≤ index (logBin (4194304 / 2 ^ k)) t := by
    unfold index
    calc p * jBase k = ∑ _j : Fin p, jBase k := by simp
      _ ≤ ∑ j : Fin p, logBin (4194304 / 2 ^ k) (value (t j)) := Finset.sum_le_sum fun j _ => hSupp (t j)
  rw [if_neg (by omega)]

theorem resStage_add_conv {k p r : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a))
    (hp : 1 ≤ p) (hr : 1 ≤ r) (hpr : p + r ≤ 4) {u : ℕ} (hu : u < 2 * 2 ^ k) (m : ℕ) :
    resStageFn k (p + r) u m = fullGroupConv k (resStageFn k p) (resStageFn k r) u m := by
  have h1 : p ≤ 4 := by omega
  have h2 : r ≤ 4 := by omega
  have h12 : p + r ≤ 4 := by omega
  have hs_fn : ∀ s ≤ 4, resStageFn k s = fun u1 x =>
      (count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) s ((oddResidues k).getD u1 0) (s * jBase k + x) : ℤ) :=
    fun s hs => funext fun u1 => funext fun x => by unfold resStageFn; rw [if_pos hs]
  rw [hs_fn p h1, hs_fn r h2, hs_fn (p + r) h12]
  dsimp only
  rw [show (p + r) * jBase k + m = p * jBase k + r * jBase k + m by ring]
  let F : ℕ → ℕ → ℤ := fun u1 x =>
    (count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) p ((oddResidues k).getD u1 0) x : ℤ)
  let G : ℕ → ℕ → ℤ := fun u2 y =>
    (count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) r ((oddResidues k).getD u2 0) y : ℤ)
  have hc := count_group_conv hk capB p r (logBin (4194304 / 2 ^ k)) hu (p * jBase k + r * jBase k + m)
  have hsh := fullGroupConv_shift k (F := F) (G := G) (p * jBase k) (r * jBase k) m
    (fun u1 _ x hx => by dsimp only [F]; exact_mod_cast resStage_lo_zero hp h1 hSupp (u := u1) hx)
    (fun u2 _ y hy => by dsimp only [G]; exact_mod_cast resStage_lo_zero hr h2 hSupp (u := u2) hy) u
  exact hc.trans hsh.symm

private theorem resCoarsen_trunc_eq {k p s lim limOut : ℕ} (hp4 : p ≤ 4)
    (hs_dvd : s ∣ jBase k) (hlim_le : limOut * s ≤ lim) (u : ℕ) :
    ∀ m < limOut, coarsenFnZ s (truncFnZ lim (resStageFn k p u)) m =
      (coarsenCount (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) s p
        ((oddResidues k).getD u 0) ((p * jBase k) / s + m) : ℤ) := by
  intro m hm
  have hpj : s ∣ p * jBase k := dvd_mul_of_dvd_right hs_dvd p
  have hmul : s * ((p * jBase k) / s + m) = p * jBase k + s * m := by
    rw [Nat.mul_add, Nat.mul_div_cancel' hpj]
  unfold coarsenFnZ coarsenCount
  have hico : Ico (s * ((p * jBase k) / s + m)) (s * ((p * jBase k) / s + m) + s) =
      (range s).image (fun r => s * ((p * jBase k) / s + m) + r) := by
    ext x; simp only [mem_Ico, mem_image, mem_range]; constructor
    · intro ⟨hlo, hhi⟩; exact ⟨x - s * ((p * jBase k) / s + m), by omega, by omega⟩
    · rintro ⟨r, hr, rfl⟩; omega
  rw [hico, Finset.sum_image (by intro a _ b _ h; exact Nat.add_left_cancel h), Nat.cast_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr_lt := mem_range.mp hr
  have hsmr : s * m + r < lim := by
    have : s * m + s ≤ limOut * s := by
      calc s * m + s = (m + 1) * s := by ring
        _ ≤ limOut * s := Nat.mul_le_mul_right s hm
    omega
  rw [hmul, Nat.add_assoc, truncFnZ, if_pos hsmr]
  simp [resStageFn, hp4]

theorem resPairStage_conv_eq {k r s : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a))
    (hr : 1 ≤ r) (hr4 : r ≤ 4) (hs_pos : 0 < s) (hs_dvd : s ∣ jBase k)
    (lim4 limR limOut : ℕ) (h4 : limOut * s ≤ lim4) (hR : limOut * s ≤ limR)
    (hs_eq : stageStride (4 + r) = s) {u : ℕ} (hu : u < 2 * 2 ^ k) :
    ∀ m < limOut, resStageFn k (4 + r) u m =
      fullGroupConv k
        (fun u1 => coarsenFnZ s (truncFnZ lim4 (resStageFn k 4 u1)))
        (fun u2 => coarsenFnZ s (truncFnZ limR (resStageFn k r u2))) u m := by
  intro m hm
  have hnot : ¬ (4 + r ≤ 4) := by omega
  simp only [resStageFn, hnot, ↓reduceIte, Nat.add_sub_cancel_left, hs_eq]
  rw [pairConv_group_conv hk capB s r hs_pos (logBin (4194304 / 2 ^ k)) hu]
  have hoff : ((4 + r) * jBase k) / s = (4 * jBase k) / s + (r * jBase k) / s :=
    Nat.add_mul _ _ _ ▸ Nat.add_div_of_dvd_right (dvd_mul_of_dvd_right hs_dvd 4)
  rw [hoff]
  let F : ℕ → ℕ → ℤ := fun u1 x =>
    (coarsenCount (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) s 4 ((oddResidues k).getD u1 0) x : ℤ)
  let G : ℕ → ℕ → ℤ := fun u2 y =>
    (coarsenCount (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) s r ((oddResidues k).getD u2 0) y : ℤ)
  have hzero4 : ∀ u1 < 2 * 2 ^ k, ∀ x < (4 * jBase k) / s, F u1 x = 0 := by
    intro u1 _ x hx
    dsimp only [F]; norm_cast; unfold coarsenCount
    apply Finset.sum_eq_zero; intro j hj
    have hj_lt := (mem_Ico.mp hj).2
    have hmul : s * ((4 * jBase k) / s) = 4 * jBase k := Nat.mul_div_cancel' (dvd_mul_of_dvd_right hs_dvd 4)
    have hx_le : s * x + s ≤ s * ((4 * jBase k) / s) := by
      calc s * x + s = s * (x + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left s hx
    exact resStage_lo_zero (by decide) (by decide) hSupp (by omega)
  have hzeroR : ∀ u2 < 2 * 2 ^ k, ∀ y < (r * jBase k) / s, G u2 y = 0 := by
    intro u2 _ y hy
    dsimp only [G]; norm_cast; unfold coarsenCount
    apply Finset.sum_eq_zero; intro j hj
    have hj_lt := (mem_Ico.mp hj).2
    have hmul : s * ((r * jBase k) / s) = r * jBase k := Nat.mul_div_cancel' (dvd_mul_of_dvd_right hs_dvd r)
    have hy_le : s * y + s ≤ s * ((r * jBase k) / s) := by
      calc s * y + s = s * (y + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left s hy
    exact resStage_lo_zero hr hr4 hSupp (by omega)
  have hsh := fullGroupConv_shift k (F := F) (G := G) ((4 * jBase k) / s) ((r * jBase k) / s) m hzero4 hzeroR u
  have htr := fullGroupConv_trunc_eq k
    (F := fun u1 x => F u1 ((4 * jBase k) / s + x))
    (G := fun u2 y => G u2 ((r * jBase k) / s + y))
    (F' := fun w => coarsenFnZ s (truncFnZ lim4 (resStageFn k 4 w)))
    (G' := fun w => coarsenFnZ s (truncFnZ limR (resStageFn k r w)))
    (fun u1 _ x hx => resCoarsen_trunc_eq (by decide) hs_dvd h4 u1 x hx)
    (fun u2 _ y hy => resCoarsen_trunc_eq hr4 hs_dvd hR u2 y hy) hm hm u
  exact hsh.symm.trans htr.symm

/-! ### Commutation of `fwdBlock` with `truncFnZ`, `coarsenFnZ`, and `fullGroupConv` -/

theorem fwdCyc_pt (t d : ℕ) (P Q : ℕ → ℕ → ℤ) {m : ℕ}
    (h : ∀ v, P v m = Q v m) (u : ℕ) :
    fwdCyc t d P u m = fwdCyc t d Q u m := by
  induction d generalizing P Q with
  | zero => exact h u
  | succ r ih =>
    by_cases htr : t = r + 1
    · simp only [fwdCyc, htr, ↓reduceIte, h u, h (2 ^ r + u)]
    · simp only [fwdCyc, htr, ↓reduceIte]
      exact ih _ _ fun v => by rw [h v, h (2 ^ r + v)]

theorem fwdCyc_col_const (t d : ℕ) (P : ℕ → ℕ → ℤ) (n u m : ℕ) :
    fwdCyc t d (fun v _ => P v n) u m = fwdCyc t d P u n := by
  induction d generalizing P with
  | zero => rfl
  | succ r ih =>
    by_cases htr : t = r + 1
    · simp only [fwdCyc, htr, ↓reduceIte]
    · simp only [fwdCyc, htr, ↓reduceIte]
      exact ih (fun v i => P v i + P (2 ^ r + v) i)

private theorem fwdCyc_linear (t d : ℕ) (f g : ℕ → ℕ → ℤ) (u m : ℕ) :
    fwdCyc t d (fun v i => f v i + g v i) u m = fwdCyc t d f u m + fwdCyc t d g u m := by
  induction d generalizing f g with
  | zero => rfl
  | succ r ih =>
    by_cases htr : t = r + 1
    · simp only [fwdCyc, htr, ↓reduceIte]; ring
    · simp only [fwdCyc, htr, ↓reduceIte]
      have heq : (fun v i => (f v i + g v i) + (f (2 ^ r + v) i + g (2 ^ r + v) i)) =
          (fun v i => (f v i + f (2 ^ r + v) i) + (g v i + g (2 ^ r + v) i)) := by
        funext v i; ring
      rw [heq, ih]

private theorem fwdCyc_zero (t d : ℕ) (u m : ℕ) :
    fwdCyc t d (fun _ _ => 0) u m = 0 := by
  induction d with
  | zero => rfl
  | succ r ih =>
    by_cases htr : t = r + 1
    · simp only [fwdCyc, htr, ↓reduceIte, sub_self]
    · simp only [fwdCyc, htr, ↓reduceIte, add_zero]
      exact ih

private theorem fwdCyc_sum {α : Type*} (t d : ℕ) (s : Finset α) (F : α → ℕ → ℕ → ℤ) (u m : ℕ) :
    fwdCyc t d (fun v i => ∑ x ∈ s, F x v i) u m = ∑ x ∈ s, fwdCyc t d (F x) u m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fwdCyc_zero]
  | @insert x s hxs ih =>
    simp_rw [Finset.sum_insert hxs]
    rw [fwdCyc_linear, ih]

private theorem fwdBlock_zero (k σ t u m : ℕ) :
    fwdBlock k σ t (fun _ _ => 0) u m = 0 := by
  unfold fwdBlock c2Branch
  have h1 : (fun (_ _ : ℕ) => if σ = 0 then (0 : ℤ) + 0 else 0 - 0) = fun (_ _ : ℕ) => (0 : ℤ) := by
    funext _ _; split_ifs <;> ring
  rw [h1, fwdCyc_zero]

private theorem fwdBlock_shift_m (k σ t off : ℕ) (F : ℕ → ℕ → ℤ) (u i : ℕ) :
    fwdBlock k σ t (fun v j => F v (off + j)) u i = fwdBlock k σ t F u (off + i) := by
  unfold fwdBlock c2Branch
  exact (fwdCyc_pt t k _ (fun v _ => if σ = 0 then F v (off + i) + F (2 ^ k + v) (off + i)
      else F v (off + i) - F (2 ^ k + v) (off + i)) (fun _ => rfl) u).trans
    (fwdCyc_col_const t k (fun w n => if σ = 0 then F w n + F (2 ^ k + w) n else F w n - F (2 ^ k + w) n) (off + i) u i)

theorem fwdBlock_truncFnZ (k σ t lim : ℕ) (F : ℕ → ℕ → ℤ) (u m : ℕ) :
    fwdBlock k σ t (fun v => truncFnZ lim (F v)) u m = truncFnZ lim (fwdBlock k σ t F u) m := by
  by_cases hm : m < lim
  · simp only [truncFnZ, hm, ↓reduceIte]
    unfold fwdBlock c2Branch
    exact (fwdCyc_pt t k _ (fun v _ => if σ = 0 then F v m + F (2 ^ k + v) m
        else F v m - F (2 ^ k + v) m) (fun v => by simp only [truncFnZ, hm, ↓reduceIte]) u).trans
      (fwdCyc_col_const t k (fun w n => if σ = 0 then F w n + F (2 ^ k + w) n else F w n - F (2 ^ k + w) n) m u m)
  · simp only [truncFnZ, hm, ↓reduceIte]
    unfold fwdBlock c2Branch
    exact (fwdCyc_pt t k _ (fun _ _ => (0 : ℤ))
      (fun v => by simp only [truncFnZ, hm, ↓reduceIte]; split_ifs <;> ring) u).trans
      (fwdCyc_zero t k u m)

theorem fwdBlock_coarsenFnZ (k σ t s : ℕ) (F : ℕ → ℕ → ℤ) (u m : ℕ) :
    fwdBlock k σ t (fun v => coarsenFnZ s (F v)) u m = coarsenFnZ s (fwdBlock k σ t F u) m := by
  unfold fwdBlock coarsenFnZ c2Branch
  have h1 := fwdCyc_pt t k (m := m)
    (fun v i => if σ = 0 then (∑ r ∈ range s, F v (s * i + r)) + ∑ r ∈ range s, F (2 ^ k + v) (s * i + r)
      else (∑ r ∈ range s, F v (s * i + r)) - ∑ r ∈ range s, F (2 ^ k + v) (s * i + r))
    (fun v _ => ∑ r ∈ range s, if σ = 0 then F v (s * m + r) + F (2 ^ k + v) (s * m + r)
      else F v (s * m + r) - F (2 ^ k + v) (s * m + r))
    (fun v => by by_cases hs : σ = 0 <;> simp only [hs, ↓reduceIte, Finset.sum_add_distrib, Finset.sum_sub_distrib]) u
  rw [h1, fwdCyc_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact fwdCyc_col_const t k (fun v j => if σ = 0 then F v j + F (2 ^ k + v) j else F v j - F (2 ^ k + v) j) (s * m + r) u m

theorem fwdBlock_fullGroupConv (k σ t : ℕ) (ht : t ≤ k) (F G : ℕ → ℕ → ℤ) (u m : ℕ) :
    (t = 0 → u = 0 → fwdBlock k σ 0 (fullGroupConv k F G) 0 m =
      fullConvZ (fun x => fwdBlock k σ 0 F 0 x) (fun y => fwdBlock k σ 0 G 0 y) m) ∧
    (1 ≤ t → u < 2 ^ (t - 1) → fwdBlock k σ t (fullGroupConv k F G) u m =
      fullNegConv (t - 1) (fwdBlock k σ t F) (fwdBlock k σ t G) u m) := by
  have hpt : ∀ {u' : ℕ} (A B : ℕ → ℕ → ℤ), (∀ v, A v m = B v m) →
      fwdBlock k σ t A u' m = fwdBlock k σ t B u' m := fun {u'} A B hAB => by
    unfold fwdBlock c2Branch
    exact fwdCyc_pt t k _ _ (fun v => by by_cases hs : σ = 0 <;> simp [hs, hAB v, hAB (2 ^ k + v)]) u'
  have hlin : ∀ (u' : ℕ) (F' : ℕ → ℕ → ℕ → ℤ),
      fwdBlock k σ t (fun v i => ∑ x ∈ range (m + 1), F' x v i) u' m =
        ∑ x ∈ range (m + 1), fwdBlock k σ t (F' x) u' m := by
    intro u' F'
    unfold fwdBlock c2Branch
    have hc2 : (fun v i => if σ = 0 then (∑ x ∈ range (m + 1), F' x v i) + (∑ x ∈ range (m + 1), F' x (2 ^ k + v) i)
          else (∑ x ∈ range (m + 1), F' x v i) - (∑ x ∈ range (m + 1), F' x (2 ^ k + v) i)) =
        fun v i => ∑ x ∈ range (m + 1), if σ = 0 then F' x v i + F' x (2 ^ k + v) i
          else F' x v i - F' x (2 ^ k + v) i := by
      funext v i; by_cases hs : σ = 0 <;> simp [hs, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hc2, fwdCyc_sum]
  have hshift_m : ∀ (H : ℕ → ℕ → ℤ) (n u' : ℕ),
      fwdBlock k σ t (fun v _ => H v n) u' m = fwdBlock k σ t H u' n := fun H n u' => by
    unfold fwdBlock c2Branch; dsimp only
    exact fwdCyc_col_const t k (fun v i => if σ = 0 then H v i + H (2 ^ k + v) i else H v i - H (2 ^ k + v) i) n u' m
  have hshift_0 : ∀ (H : ℕ → ℕ → ℤ) (n u' : ℕ),
      fwdBlock k σ t (fun v _ => H v n) u' 0 = fwdBlock k σ t H u' n := fun H n u' => by
    unfold fwdBlock c2Branch; dsimp only
    exact fwdCyc_col_const t k (fun v i => if σ = 0 then H v i + H (2 ^ k + v) i else H v i - H (2 ^ k + v) i) n u' 0
  have hterm0 : ∀ x v, groupMulZ k (fun u1 => F u1 x) (fun u2 => G u2 (m - x)) v =
      specGroup k 1 (fun u1 _ => F u1 x) (fun u2 _ => G u2 (m - x)) v 0 := fun x v => by
    unfold groupMulZ specGroup convZ; simp
  constructor
  · intro ht0 hu0
    subst ht0; subst hu0
    have hL : fwdBlock k σ 0 (fullGroupConv k F G) 0 m =
        ∑ x ∈ range (m + 1), fwdBlock k σ 0 (fun v _ => groupMulZ k (fun u1 => F u1 x) (fun u2 => G u2 (m - x)) v) 0 m := by
      rw [hpt (fullGroupConv k F G)
        (fun v _ => ∑ x ∈ range (m + 1), groupMulZ k (fun u1 => F u1 x) (fun u2 => G u2 (m - x)) v)
        (fun _ => rfl)]
      exact hlin 0 (fun x v _ => groupMulZ k (fun u1 => F u1 x) (fun u2 => G u2 (m - x)) v)
    rw [hL]
    unfold fullConvZ
    refine Finset.sum_congr rfl fun x _ => ?_
    have hconst : fwdBlock k σ 0 (fun v _ => groupMulZ k (fun u1 => F u1 x) (fun u2 => G u2 (m - x)) v) 0 m =
        fwdBlock k σ 0 (fun v _ => groupMulZ k (fun u1 => F u1 x) (fun u2 => G u2 (m - x)) v) 0 0 := by
      rw [hshift_m (fun v _ => groupMulZ k (fun u1 => F u1 x) (fun u2 => G u2 (m - x)) v) 0 0,
          hshift_0 (fun v _ => groupMulZ k (fun u1 => F u1 x) (fun u2 => G u2 (m - x)) v) 0 0]
    have hpt0 : fwdBlock k σ 0 (fun v _ => groupMulZ k (fun u1 => F u1 x) (fun u2 => G u2 (m - x)) v) 0 0 =
        fwdBlock k σ 0 (specGroup k 1 (fun u1 _ => F u1 x) (fun u2 _ => G u2 (m - x))) 0 0 := by
      unfold fwdBlock c2Branch
      exact fwdCyc_pt 0 k _ _ (fun v => by
        by_cases hs : σ = 0 <;> simp [hs, hterm0 x v, hterm0 x (2 ^ k + v)]) 0
    rw [hconst, hpt0]
    have hhom := (fwdBlock_ring_hom (k := k) (σ := σ) (t := 0) (K := 1) ht
      (fun u1 _ => F u1 x) (fun u2 _ => G u2 (m - x)) 0).1 rfl
    rw [hhom]
    unfold convZ
    simp only [Nat.zero_add, Nat.sub_zero, min_self, range_one, sum_singleton, Nat.lt_one_iff, ↓reduceIte]
    rw [hshift_0 F x 0, hshift_0 G (m - x) 0]
  · intro ht1 hu
    have hL : fwdBlock k σ t (fullGroupConv k F G) u m =
        ∑ x ∈ range (m + 1), fwdBlock k σ t (fun v _ => groupMulZ k (fun u1 => F u1 x) (fun u2 => G u2 (m - x)) v) u m := by
      rw [hpt (fullGroupConv k F G)
        (fun v _ => ∑ x ∈ range (m + 1), groupMulZ k (fun u1 => F u1 x) (fun u2 => G u2 (m - x)) v)
        (fun _ => rfl)]
      exact hlin u (fun x v _ => groupMulZ k (fun u1 => F u1 x) (fun u2 => G u2 (m - x)) v)
    rw [hL]
    unfold fullNegConv
    refine Finset.sum_congr rfl fun x _ => ?_
    have hconst : fwdBlock k σ t (fun v _ => groupMulZ k (fun u1 => F u1 x) (fun u2 => G u2 (m - x)) v) u m =
        fwdBlock k σ t (fun v _ => groupMulZ k (fun u1 => F u1 x) (fun u2 => G u2 (m - x)) v) u 0 := by
      rw [hshift_m (fun v _ => groupMulZ k (fun u1 => F u1 x) (fun u2 => G u2 (m - x)) v) 0 u,
          hshift_0 (fun v _ => groupMulZ k (fun u1 => F u1 x) (fun u2 => G u2 (m - x)) v) 0 u]
    have hpt0 : fwdBlock k σ t (fun v _ => groupMulZ k (fun u1 => F u1 x) (fun u2 => G u2 (m - x)) v) u 0 =
        fwdBlock k σ t (specGroup k 1 (fun u1 _ => F u1 x) (fun u2 _ => G u2 (m - x))) u 0 := by
      unfold fwdBlock c2Branch
      exact fwdCyc_pt t k _ _ (fun v => by
        by_cases hs : σ = 0 <;> simp [hs, hterm0 x v, hterm0 x (2 ^ k + v)]) u
    rw [hconst, hpt0]
    have hhom := (fwdBlock_ring_hom (k := k) (σ := σ) (t := t) (K := 1) ht
      (fun u1 _ => F u1 x) (fun u2 _ => G u2 (m - x)) 0).2 ht1 u hu
    rw [hhom]
    unfold specNeg specOpen negMulZ convZ
    simp only [Nat.zero_add, Nat.sub_zero, min_self, range_one, sum_singleton, Nat.lt_one_iff, ↓reduceIte]
    refine congrArg₂ (· - ·) ?_ ?_ <;>
    · refine Finset.sum_congr rfl fun u1 _ => Finset.sum_congr rfl fun u2 _ => ?_
      split_ifs
      · rw [hshift_0 F x u1, hshift_0 G (m - x) u2]
      · rfl

/-! ## Coordinate-Block Pipelines `runBlock0` (`t = 0`) and `runBlockPos` (`1 ≤ t ≤ k`) -/

structure BlockOut0 where
  s1 : List ℕ
  s2 : List ℕ
  s3 : List ℕ
  s4 : List ℕ
  s5 : List ℕ
  s6 : List ℕ
  s7 : List ℕ

structure BlockOutPos where
  s1 : List (List ℕ)
  s2 : List (List ℕ)
  s3 : List (List ℕ)
  s4 : List (List ℕ)
  s5 : List (List ℕ)
  s6 : List (List ℕ)
  s7 : List (List ℕ)

def bindB {α β : Type} (x : α) (f : α → β) : β := f x

theorem bindB_apply {α β : Type} (a : α) (f : α → β) (P : β → Prop)
    (h : ∀ x, x = a → P (f x)) : P (bindB a f) :=
  h a rfl


def padC1_44 (k : ℕ) (c1 : List (List ℕ)) : List (List ℕ) :=
  (List.range (c1NumChunks k)).map (fun c => (c1.getD c []).map (pad8to44Z k c))

def c2SignLists {α : Type*} (k σ : ℕ) (xs : List α) : List (List α × List α) :=
  let n := 1 <<< k
  let lo := xs.take n
  let hi := xs.drop n
  if σ = 0 then List.zipWith (fun a b => ([a, b], [])) lo hi
  else List.zipWith (fun a b => ([a], [b])) lo hi

def fwdCycSign {α : Type*} (t : ℕ) : ℕ → List (List α × List α) → List (List α × List α)
  | 0, xs => xs
  | m + 1, xs =>
    let n := 1 <<< m
    let lo := xs.take n
    let hi := xs.drop n
    if t = m + 1 then List.zipWith (fun a b => (a.1 ++ b.2, a.2 ++ b.1)) lo hi
    else fwdCycSign t m (List.zipWith (fun a b => (a.1 ++ b.1, a.2 ++ b.2)) lo hi)

def fwdSignLists {α : Type*} (k σ t : ℕ) (xs : List α) : List (List α × List α) :=
  fwdCycSign t k (c2SignLists k σ xs)

def evalSignedPair44 (k c : ℕ) (pn : List ℕ × List ℕ) : ℕ :=
  if pn.1.length ≤ 4 && pn.2.length ≤ 4 then
    let Kt := c1ChunkTiles k c * 2 ^ (19 - k)
    let p8 := pn.1.foldl (· + ·) 0
    let n8 := pn.2.foldl (· + ·) 0
    let z8 := p8 + biasFast 8 Kt - n8
    repackZ8to44Fast k c z8
  else
    let K := Kchunk k
    let pg := sum8Groups pn.1
    let ng := sum8Groups pn.2
    let p44 := ((List.range pg.length).map fun i => expandC1Fast k c 44 (pg.getD i 0)).foldl (· + ·) 0
    let n44 := ((List.range ng.length).map fun i => expandC1Fast k c 44 (ng.getD i 0)).foldl (· + ·) 0
    p44 + biasFast 44 K - n44

def mkB1ChunkPosCh (k σ t c u : ℕ) (row : List ℕ) : ℕ :=
  evalSignedPair44 k c ((fwdSignLists k σ t row).getD u ([], []))

def mkB1ChunkPos (k σ t c : ℕ) (row : List ℕ) : List ℕ :=
  let pairs := fwdSignLists k σ t row
  (List.range pairs.length).map fun u => evalSignedPair44 k c (pairs.getD u ([], []))

def mkB1Chunk0 (k σ c : ℕ) (row : List ℕ) : ℕ :=
  (mkB1ChunkPos k σ 0 c row).getD 0 0

def mkB1_0 (k σ : ℕ) (c1 : List (List ℕ)) : List ℕ :=
  (List.range (c1NumChunks k)).map (fun c => mkB1Chunk0 k σ c (c1.getD c []))

def mkB1_pos (k σ t : ℕ) (c1 : List (List ℕ)) : List (List ℕ) :=
  (List.range (c1NumChunks k)).map (fun c => mkB1ChunkPos k σ t c (c1.getD c []))

def runStage2_0 (k : ℕ) (b1 : List ℕ) : List ℕ :=
  let K1 := Kchunk k
  bindB (chunkSqZ 44 K1 (nOutStage k 2) b1) fun b2R =>
  truncChunksZ 44 K1 (limStage k 2) b2R

def runStage3_0 (k : ℕ) (b1 b2 : List ℕ) : List ℕ :=
  let K1 := Kchunk k
  bindB (truncChunksZ 44 K1 (limStage k 3) b2) fun b2_3 =>
  bindB (chunkMulZ 44 K1 (nOutStage k 3) b2_3 b1) fun b3R =>
  truncChunksZ 44 K1 (limStage k 3) b3R

def runStage4_0 (k : ℕ) (b2 : List ℕ) : List ℕ :=
  let K1 := Kchunk k
  bindB (truncChunksZ 44 K1 (limStage k 4) b2) fun b2_4 =>
  bindB (chunkSqZ 44 K1 (nOutStage k 4) b2_4) fun b4R =>
  truncChunksZ 44 K1 (limStage k 4) b4R

def runStages567_0 (k : ℕ) (b1 b2 b3 b4 : List ℕ) : List ℕ × List ℕ × List ℕ :=
  let K1 := Kchunk k
  bindB (coarsenTruncListZ 2 44 (K1 / 4) (limStage k 5) b4) fun b4_4 =>
  bindB (coarsenTruncListZ 2 44 (K1 / 4) (limStage k 5) b1) fun b1_4 =>
  bindB (chunkMulZ 44 (K1 / 4) (nOutStage k 5) b4_4 b1_4) fun b5R =>
  bindB (truncChunksZ 44 (K1 / 4) (limStage k 5) b5R) fun b5 =>
  bindB (coarsenTruncListZ 4 44 (K1 / 16) (limStage k 6) b4) fun b4_16 =>
  bindB (coarsenTruncListZ 4 44 (K1 / 16) (limStage k 6) b2) fun b2_16 =>
  bindB (chunkMulZ 44 (K1 / 16) (nOutStage k 6) b4_16 b2_16) fun b6R =>
  bindB (truncChunksZ 44 (K1 / 16) (limStage k 6) b6R) fun b6 =>
  bindB (coarsenTruncListZ 6 44 (K1 / 64) (limStage k 7) b4) fun b4_64 =>
  bindB (coarsenTruncListZ 6 44 (K1 / 64) (limStage k 7) b3) fun b3_64 =>
  bindB (chunkMulZ 44 (K1 / 64) (nOutStage k 7) b4_64 b3_64) fun b7R =>
  bindB (truncChunksZ 44 (K1 / 64) (limStage k 7) b7R) fun b7 =>
  (b5, b6, b7)

def runStage5_0_of_co (k : ℕ) (b1_4 b4_4 : List ℕ) : List ℕ :=
  let K1 := Kchunk k
  bindB (chunkMulZ 44 (K1 / 4) (nOutStage k 5) b4_4 b1_4) fun b5R =>
  truncChunksZ 44 (K1 / 4) (limStage k 5) b5R

def runStage6_0_of_co (k : ℕ) (b2_16 b4_16 : List ℕ) : List ℕ :=
  let K1 := Kchunk k
  bindB (chunkMulZ 44 (K1 / 16) (nOutStage k 6) b4_16 b2_16) fun b6R =>
  truncChunksZ 44 (K1 / 16) (limStage k 6) b6R

def runStage7_0_of_co (k : ℕ) (b3_64 b4_64 : List ℕ) : List ℕ :=
  let K1 := Kchunk k
  bindB (chunkMulZ 44 (K1 / 64) (nOutStage k 7) b4_64 b3_64) fun b7R =>
  truncChunksZ 44 (K1 / 64) (limStage k 7) b7R

def runStage5_0 (k : ℕ) (b1 b4 : List ℕ) : List ℕ :=
  let K1 := Kchunk k
  runStage5_0_of_co k
    (coarsenTruncListZ 2 44 (K1 / 4) (limStage k 5) b1)
    (coarsenTruncListZ 2 44 (K1 / 4) (limStage k 5) b4)

def runStage6_0 (k : ℕ) (b2 b4 : List ℕ) : List ℕ :=
  let K1 := Kchunk k
  runStage6_0_of_co k
    (coarsenTruncListZ 4 44 (K1 / 16) (limStage k 6) b2)
    (coarsenTruncListZ 4 44 (K1 / 16) (limStage k 6) b4)

def runStage7_0 (k : ℕ) (b3 b4 : List ℕ) : List ℕ :=
  let K1 := Kchunk k
  runStage7_0_of_co k
    (coarsenTruncListZ 6 44 (K1 / 64) (limStage k 7) b3)
    (coarsenTruncListZ 6 44 (K1 / 64) (limStage k 7) b4)

def runStage2_pos (k t : ℕ) (b1 : List (List ℕ)) : List (List ℕ) :=
  let K1 := Kchunk k
  let d := t - 1
  bindB (chunkNegSq 44 K1 d (nOutStage k 2) b1) fun b2R =>
  truncVecZ 44 K1 (limStage k 2) b2R

def runStage3_pos (k t : ℕ) (b1 b2 : List (List ℕ)) : List (List ℕ) :=
  let K1 := Kchunk k
  let d := t - 1
  bindB (truncVecZ 44 K1 (limStage k 3) b2) fun b2_3 =>
  bindB (chunkNegConv 44 K1 d (nOutStage k 3) b2_3 b1) fun b3R =>
  truncVecZ 44 K1 (limStage k 3) b3R

def runStage4_pos (k t : ℕ) (b2 : List (List ℕ)) : List (List ℕ) :=
  let K1 := Kchunk k
  let d := t - 1
  bindB (truncVecZ 44 K1 (limStage k 4) b2) fun b2_4 =>
  bindB (chunkNegSq 44 K1 d (nOutStage k 4) b2_4) fun b4R =>
  truncVecZ 44 K1 (limStage k 4) b4R

def runStages567_pos (k t : ℕ) (b1 b2 b3 b4 : List (List ℕ)) :
    List (List ℕ) × List (List ℕ) × List (List ℕ) :=
  let K1 := Kchunk k
  let d := t - 1
  bindB (coarsenTruncVecZ 2 44 (K1 / 4) (limStage k 5) b4) fun b4_4 =>
  bindB (coarsenTruncVecZ 2 44 (K1 / 4) (limStage k 5) b1) fun b1_4 =>
  bindB (chunkNegConv 44 (K1 / 4) d (nOutStage k 5) b4_4 b1_4) fun b5R =>
  bindB (truncVecZ 44 (K1 / 4) (limStage k 5) b5R) fun b5 =>
  bindB (coarsenTruncVecZ 4 44 (K1 / 16) (limStage k 6) b4) fun b4_16 =>
  bindB (coarsenTruncVecZ 4 44 (K1 / 16) (limStage k 6) b2) fun b2_16 =>
  bindB (chunkNegConv 44 (K1 / 16) d (nOutStage k 6) b4_16 b2_16) fun b6R =>
  bindB (truncVecZ 44 (K1 / 16) (limStage k 6) b6R) fun b6 =>
  bindB (coarsenTruncVecZ 6 44 (K1 / 64) (limStage k 7) b4) fun b4_64 =>
  bindB (coarsenTruncVecZ 6 44 (K1 / 64) (limStage k 7) b3) fun b3_64 =>
  bindB (chunkNegConv 44 (K1 / 64) d (nOutStage k 7) b4_64 b3_64) fun b7R =>
  bindB (truncVecZ 44 (K1 / 64) (limStage k 7) b7R) fun b7 =>
  (b5, b6, b7)

def runStage5_pos_of_co (k t : ℕ) (b1_4 b4_4 : List (List ℕ)) : List (List ℕ) :=
  let K1 := Kchunk k
  let d := t - 1
  bindB (chunkNegConv 44 (K1 / 4) d (nOutStage k 5) b4_4 b1_4) fun b5R =>
  truncVecZ 44 (K1 / 4) (limStage k 5) b5R

def runStage6_pos_of_co (k t : ℕ) (b2_16 b4_16 : List (List ℕ)) : List (List ℕ) :=
  let K1 := Kchunk k
  let d := t - 1
  bindB (chunkNegConv 44 (K1 / 16) d (nOutStage k 6) b4_16 b2_16) fun b6R =>
  truncVecZ 44 (K1 / 16) (limStage k 6) b6R

def runStage7_pos_of_co (k t : ℕ) (b3_64 b4_64 : List (List ℕ)) : List (List ℕ) :=
  let K1 := Kchunk k
  let d := t - 1
  bindB (chunkNegConv 44 (K1 / 64) d (nOutStage k 7) b4_64 b3_64) fun b7R =>
  truncVecZ 44 (K1 / 64) (limStage k 7) b7R

def runStage5_pos (k t : ℕ) (b1 b4 : List (List ℕ)) : List (List ℕ) :=
  let K1 := Kchunk k
  runStage5_pos_of_co k t
    (coarsenTruncVecZ 2 44 (K1 / 4) (limStage k 5) b1)
    (coarsenTruncVecZ 2 44 (K1 / 4) (limStage k 5) b4)

def runStage6_pos (k t : ℕ) (b2 b4 : List (List ℕ)) : List (List ℕ) :=
  let K1 := Kchunk k
  runStage6_pos_of_co k t
    (coarsenTruncVecZ 4 44 (K1 / 16) (limStage k 6) b2)
    (coarsenTruncVecZ 4 44 (K1 / 16) (limStage k 6) b4)

def runStage7_pos (k t : ℕ) (b3 b4 : List (List ℕ)) : List (List ℕ) :=
  let K1 := Kchunk k
  runStage7_pos_of_co k t
    (coarsenTruncVecZ 6 44 (K1 / 64) (limStage k 7) b3)
    (coarsenTruncVecZ 6 44 (K1 / 64) (limStage k 7) b4)

def runBlock0_from_b1 (k : ℕ) (b1 : List ℕ) : BlockOut0 :=
  bindB (runStage2_0 k b1) fun b2 =>
  bindB (runStage3_0 k b1 b2) fun b3 =>
  bindB (runStage4_0 k b2) fun b4 =>
  bindB (runStages567_0 k b1 b2 b3 b4) fun b567 =>
  ⟨b1, b2, b3, b4, b567.1, b567.2.1, b567.2.2⟩

def runBlock0_44 (k σ : ℕ) (c1 : List (List ℕ)) : BlockOut0 :=
  bindB (mkB1_0 k σ c1) fun b1 =>
  runBlock0_from_b1 k b1

def runBlock0 (k σ : ℕ) (c1 : List (List ℕ)) : BlockOut0 :=
  runBlock0_44 k σ c1

def runBlockPos_from_b1 (k t : ℕ) (b1 : List (List ℕ)) : BlockOutPos :=
  bindB (runStage2_pos k t b1) fun b2 =>
  bindB (runStage3_pos k t b1 b2) fun b3 =>
  bindB (runStage4_pos k t b2) fun b4 =>
  bindB (runStages567_pos k t b1 b2 b3 b4) fun b567 =>
  ⟨b1, b2, b3, b4, b567.1, b567.2.1, b567.2.2⟩

def runBlockPos_44 (k σ t : ℕ) (c1 : List (List ℕ)) : BlockOutPos :=
  bindB (mkB1_pos k σ t c1) fun b1 =>
  runBlockPos_from_b1 k t b1

def runBlockPos (k σ t : ℕ) (c1 : List (List ℕ)) : BlockOutPos :=
  runBlockPos_44 k σ t c1

def BlockStage0 (k σ p : ℕ) (xs : List ℕ) : Prop :=
  xs.length = nOutStage k p ∧
  ∀ c < nOutStage k p,
    xs.getD c 0 = encZ 44 (KStage k p) (fun i => truncFnZ (limS k p) (fwdBlock k σ 0 (resStageFn k p) 0) (c * KStage k p + i))

def BlockSound0 (k σ : ℕ) (o : BlockOut0) : Prop :=
  BlockStage0 k σ 1 o.s1 ∧
  BlockStage0 k σ 2 o.s2 ∧
  BlockStage0 k σ 3 o.s3 ∧
  BlockStage0 k σ 4 o.s4 ∧
  BlockStage0 k σ 5 o.s5 ∧
  BlockStage0 k σ 6 o.s6 ∧
  BlockStage0 k σ 7 o.s7

def BlockStagePos (k σ t p : ℕ) (xs : List (List ℕ)) : Prop :=
  xs.length = nOutStage k p ∧
  ∀ c < nOutStage k p,
    EncList 44 (KStage k p) (coordDim t) (xs.getD c [])
      (fun u i => truncFnZ (limS k p) (fwdBlock k σ t (resStageFn k p) u) (c * KStage k p + i))

def BlockSoundPos (k σ t : ℕ) (o : BlockOutPos) : Prop :=
  BlockStagePos k σ t 1 o.s1 ∧
  BlockStagePos k σ t 2 o.s2 ∧
  BlockStagePos k σ t 3 o.s3 ∧
  BlockStagePos k σ t 4 o.s4 ∧
  BlockStagePos k σ t 5 o.s5 ∧
  BlockStagePos k σ t 6 o.s6 ∧
  BlockStagePos k σ t 7 o.s7

def BlockStage0_30 (k σ p : ℕ) (xs : List ℕ) : Prop :=
  xs.length = nOutStage k p ∧
  ∀ c < nOutStage k p,
    xs.getD c 0 = encZ 30 (KStage k p) (fun i => truncFnZ (limS k p) (fwdBlock k σ 0 (resStageFn k p) 0) (c * KStage k p + i))

def BlockStagePos_30 (k σ t p : ℕ) (xs : List (List ℕ)) : Prop :=
  xs.length = nOutStage k p ∧
  ∀ c < nOutStage k p,
    EncList 30 (KStage k p) (coordDim t) (xs.getD c [])
      (fun u i => truncFnZ (limS k p) (fwdBlock k σ t (resStageFn k p) u) (c * KStage k p + i))

theorem c1_pad_res_eq {k c u i : ℕ} (hk : k ≤ 4) (hc : c < c1NumChunks k)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    (hi : i < Kchunk k) :
    (if i < c1ChunkTiles k c * 2 ^ (19 - k) then resStageFn k 1 u (c * Kchunk k + i) else 0) =
      resStageFn k 1 u (c * Kchunk k + i) := by
  have h132 : ∀ k ≤ 4, ∀ c < c1NumChunks k,
      c + 1 < c1NumChunks k ∧ c1ChunkTiles k c = c1ChunkBlks k ∨
      c * c1ChunkBlks k + c1ChunkTiles k c = 132 := by decide
  split_ifs with hti
  · rfl
  · rcases h132 k hk c hc with ⟨_, hbl⟩ | hsum
    · rw [hbl] at hti
      exact absurd (show i < Kchunk k from hi) (by simpa [Kchunk] using hti)
    · have hge : 132 * 2 ^ (19 - k) ≤ c * Kchunk k + i := by
        calc 132 * 2 ^ (19 - k)
            = (c * c1ChunkBlks k + c1ChunkTiles k c) * 2 ^ (19 - k) := by rw [hsum]
          _ = c * Kchunk k + c1ChunkTiles k c * 2 ^ (19 - k) := by unfold Kchunk; ring
          _ ≤ c * Kchunk k + i := Nat.add_le_add_left (by omega) _
      unfold resStageFn
      simp only [show (1 : ℕ) ≤ 4 by decide, ↓reduceIte, Nat.one_mul]
      exact (congrArg Int.ofNat (count_hi_zero (fun a => (hSupp a).2) (by omega))).symm


end Ap2PowCoordEngine
end
