import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineA5

noncomputable section
namespace Ap2PowScalarChain
open Finset Ap2PowWords Ap2PowMomentLaw Ap2PowDilate Ap2PowIntPoly Ap2PowSignedOps Ap2PowHistBank Ap2PowLogShort
open Ap2PowAtomTuples Ap2PowBinTransfer Ap2PowCoarsePair Ap2PowEdges Ap2PowResolvedCoarse

theorem scalarBounds_of_top4
    (hSuppAll : ∀ k ≤ 4, ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    {c1 : List (List ℕ)}
    (hc1_row : ∀ c < c1NumChunks 4, (c1.getD c []).length = 2 * 2 ^ 4)
    (hc1_fit : ∀ c < c1NumChunks 4, ∀ u < 2 * 2 ^ 4,
      Fits 8 (c1ChunkTiles 4 c * 2 ^ (19 - 4))
        (fun i => count (4 * 2 ^ 4) capB (logBin (4194304 / 2 ^ 4)) 1
          ((oddResidues 4).getD u 0) (jBase 4 + c * Kchunk 4 + i)))
    (hc1_get : ∀ c < c1NumChunks 4, ∀ u < 2 * 2 ^ 4,
      (c1.getD c []).getD u 0 =
        packed 8 (c1ChunkTiles 4 c * 2 ^ (19 - 4))
          (fun i => count (4 * 2 ^ 4) capB (logBin (4194304 / 2 ^ 4)) 1
            ((oddResidues 4).getD u 0) (jBase 4 + c * Kchunk 4 + i)))
    (hok : checkScalarTop4 (runScalarChainTop4 c1) = true) :
    ∀ k ≤ 4, ScalarBounds k := by
  have htop := checkScalarTop4_sound (hSuppAll 4 (by decide)) hc1_row hc1_fit hc1_get hok
  have hStage4 := htop.1
  have hRaw4 := htop.2.1
  have hSupp4 : ∀ a : Atom capB, jBase 4 ≤ logBin (4194304 / 2 ^ 4) (value a) := fun a =>
    (hSuppAll 4 (by decide) a).1
  have ht_lim := top4_params_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ht_raw := top4_params_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb_top4 : ∀ p ∈ ({1, 2, 3, 4} : Finset ℕ), ∀ m < (if p = 1 then c1NumChunks 4 * Kchunk 4 else limTop4 p),
      (∑ t : Tuple capB p, if index (logBin (4194304 / 2 ^ 4)) t = p * jBase 4 + m then 1 else 0) < 2 ^ top4OutBits p := by
    intro p hp m hm
    have hlt := hStage4 p (by grind) m hm
    have hp4 : p ≤ 4 := by rcases (by grind : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4) with rfl | rfl | rfl | rfl <;> decide
    simpa [stageFn, if_pos hp4, count_tuples, Nat.mod_one] using hlt
  have hb_pair4 : ∀ p ∈ ({5, 6, 7, 8} : Finset ℕ), ∀ m < limTop4 p,
      (∑ a : Tuple capB 4, ∑ b : Tuple capB (p - 4),
        if index (logBin (4194304 / 2 ^ 4)) a / stageStride p +
            index (logBin (4194304 / 2 ^ 4)) b / stageStride p =
            (p * jBase 4) / stageStride p + m then 1 else 0) < 2 ^ top4OutBits p := by
    intro p hp m hm
    have hp_cases : p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 := by simp only [mem_insert, mem_singleton] at hp; omega
    have hlt := hStage4 p (by rcases hp_cases with rfl | rfl | rfl | rfl <;> decide) m
      (by rcases hp_cases with rfl | rfl | rfl | rfl <;> simpa using hm)
    have hp5 : 5 ≤ p := by omega
    have hp4 : ¬ p ≤ 4 := by omega
    have hs_pos : 0 < stageStride p := by rcases hp_cases with rfl | rfl | rfl | rfl <;> decide
    have heq : pairConvCount 1 capB (logBin (4194304 / 2 ^ 4)) (stageStride p) 4 (p - 4) 0
        ((p * jBase 4) / stageStride p + m) =
        ∑ a : Tuple capB 4, ∑ b : Tuple capB (p - 4),
          if index (logBin (4194304 / 2 ^ 4)) a / stageStride p +
              index (logBin (4194304 / 2 ^ 4)) b / stageStride p =
              (p * jBase 4) / stageStride p + m then 1 else 0 := by
      rcases hp_cases with rfl | rfl | rfl | rfl
      · have hpt' := pairConvCount_tuples hs_pos (by decide : 0 < 1) capB (logBin (4194304 / 2 ^ 4)) 4 1 0 (5 * jBase 4 / stageStride 5 + m)
        rw [hpt', ← Fintype.sum_prod_type']
        refine Fintype.sum_equiv (tupleSplitEquiv capB 4 1) _ _ fun t => ?_
        dsimp only [tupleSplitEquiv, Equiv.coe_fn_mk]
        simp only [pairIndex, Nat.mod_one, and_true]
      · have hpt' := pairConvCount_tuples hs_pos (by decide : 0 < 1) capB (logBin (4194304 / 2 ^ 4)) 4 2 0 (6 * jBase 4 / stageStride 6 + m)
        rw [hpt', ← Fintype.sum_prod_type']
        refine Fintype.sum_equiv (tupleSplitEquiv capB 4 2) _ _ fun t => ?_
        dsimp only [tupleSplitEquiv, Equiv.coe_fn_mk]
        simp only [pairIndex, Nat.mod_one, and_true]
      · have hpt' := pairConvCount_tuples hs_pos (by decide : 0 < 1) capB (logBin (4194304 / 2 ^ 4)) 4 3 0 (7 * jBase 4 / stageStride 7 + m)
        rw [hpt', ← Fintype.sum_prod_type']
        refine Fintype.sum_equiv (tupleSplitEquiv capB 4 3) _ _ fun t => ?_
        dsimp only [tupleSplitEquiv, Equiv.coe_fn_mk]
        simp only [pairIndex, Nat.mod_one, and_true]
      · have hpt' := pairConvCount_tuples hs_pos (by decide : 0 < 1) capB (logBin (4194304 / 2 ^ 4)) 4 4 0 (8 * jBase 4 / stageStride 8 + m)
        rw [hpt', ← Fintype.sum_prod_type']
        refine Fintype.sum_equiv (tupleSplitEquiv capB 4 4) _ _ fun t => ?_
        dsimp only [tupleSplitEquiv, Equiv.coe_fn_mk]
        simp only [pairIndex, Nat.mod_one, and_true]
    rw [← heq]
    simpa [stageFn, if_neg hp4] using hlt
  intro k hk
  let D := 2 ^ (4 - k)
  have hD : 0 < D := Nat.two_pow_pos _
  have hSuppK : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) := fun a =>
    (hSuppAll k hk a).1
  refine ⟨?_, ?_⟩
  · intro p hp m hm
    obtain ⟨hm_pos, hm_div⟩ := ht_lim k hk p hp
    have hm_le : m / D < if p = 1 then c1NumChunks 4 * Kchunk 4 else limTop4 p :=
      (Nat.div_le_div_right (Nat.le_pred_of_lt hm)).trans_lt hm_div
    by_cases hp4 : p ≤ 4
    · have hp14 : p ∈ ({1, 2, 3, 4} : Finset ℕ) := by
        have : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 := by
          simp only [mem_insert, mem_singleton] at hp; omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | omega
      have hp_pos : 1 ≤ p := by rcases (by simp only [mem_insert, mem_singleton] at hp14; omega : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4) with rfl | rfl | rfl | rfl <;> decide
      have hproj := tuple_proj_sum hk hp_pos (fun _ => True) (fun _ => True) (fun _ h => h) hSupp4 m
      have hst : stageFn k p m ≤ ∑ r ∈ range p, if r ≤ m / D then
          (∑ t : Tuple capB p, if index (logBin (4194304 / 2 ^ 4)) t = p * jBase 4 + (m / D - r) then 1 else 0) else 0 := by
        simpa [stageFn, if_pos hp4, count_tuples, Nat.mod_one] using hproj
      have hsum_lt : (∑ r ∈ range p, if r ≤ m / D then
          (∑ t : Tuple capB p, if index (logBin (4194304 / 2 ^ 4)) t = p * jBase 4 + (m / D - r) then 1 else 0) else 0) <
          p * 2 ^ top4OutBits p := by
        calc _ < ∑ _r ∈ range p, 2 ^ top4OutBits p := by
              refine Finset.sum_lt_sum (fun r _ => ?_) ⟨0, mem_range.mpr hp_pos, ?_⟩
              · split_ifs with hr
                · exact (hb_top4 p hp14 (m / D - r) (by omega)).le
                · exact Nat.zero_le _
              · rw [if_pos (Nat.zero_le _), Nat.sub_zero]; exact hb_top4 p hp14 (m / D) hm_le
          _ = p * 2 ^ top4OutBits p := by simp
      have hcap_p : p * 2 ^ top4OutBits p ≤ 2 ^ 28 := by
        rcases (by simp only [mem_insert, mem_singleton] at hp14; omega : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4) with rfl | rfl | rfl | rfl <;> decide
      exact (hst.trans_lt hsum_lt).trans_le hcap_p
    · have hp58 : p ∈ ({5, 6, 7, 8} : Finset ℕ) := by
        have : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 := by
          simp only [mem_insert, mem_singleton] at hp; omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | decide
      have hp_cases : p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 := by simp only [mem_insert, mem_singleton] at hp58; omega
      have hs_pos : 0 < stageStride p := by rcases hp_cases with rfl | rfl | rfl | rfl <;> decide
      have hproj := pair_proj_sum hk hp58 (fun _ => True) (fun _ => True) (fun _ h => h) hSupp4 m
      dsimp only at hproj; simp only [and_true] at hproj
      have heqk : stageFn k p m = ∑ a : Tuple capB 4, ∑ b : Tuple capB (p - 4),
          if index (logBin (4194304 / 2 ^ k)) a / stageStride p +
              index (logBin (4194304 / 2 ^ k)) b / stageStride p =
              (p * jBase k) / stageStride p + m then 1 else 0 := by
        rcases hp_cases with rfl | rfl | rfl | rfl
        · rw [stageFn, if_neg hp4]
          have hpt' := pairConvCount_tuples hs_pos (by decide : 0 < 1) capB (logBin (4194304 / 2 ^ k)) 4 1 0 (5 * jBase k / stageStride 5 + m)
          change pairConvCount 1 capB (logBin (4194304 / 2 ^ k)) (stageStride 5) 4 1 0 (5 * jBase k / stageStride 5 + m) = _
          rw [hpt', ← Fintype.sum_prod_type']
          refine Fintype.sum_equiv (tupleSplitEquiv capB 4 1) _ _ fun t => ?_
          dsimp only [tupleSplitEquiv, Equiv.coe_fn_mk]
          simp only [pairIndex, Nat.mod_one, and_true]
        · rw [stageFn, if_neg hp4]
          have hpt' := pairConvCount_tuples hs_pos (by decide : 0 < 1) capB (logBin (4194304 / 2 ^ k)) 4 2 0 (6 * jBase k / stageStride 6 + m)
          change pairConvCount 1 capB (logBin (4194304 / 2 ^ k)) (stageStride 6) 4 2 0 (6 * jBase k / stageStride 6 + m) = _
          rw [hpt', ← Fintype.sum_prod_type']
          refine Fintype.sum_equiv (tupleSplitEquiv capB 4 2) _ _ fun t => ?_
          dsimp only [tupleSplitEquiv, Equiv.coe_fn_mk]
          simp only [pairIndex, Nat.mod_one, and_true]
        · rw [stageFn, if_neg hp4]
          have hpt' := pairConvCount_tuples hs_pos (by decide : 0 < 1) capB (logBin (4194304 / 2 ^ k)) 4 3 0 (7 * jBase k / stageStride 7 + m)
          change pairConvCount 1 capB (logBin (4194304 / 2 ^ k)) (stageStride 7) 4 3 0 (7 * jBase k / stageStride 7 + m) = _
          rw [hpt', ← Fintype.sum_prod_type']
          refine Fintype.sum_equiv (tupleSplitEquiv capB 4 3) _ _ fun t => ?_
          dsimp only [tupleSplitEquiv, Equiv.coe_fn_mk]
          simp only [pairIndex, Nat.mod_one, and_true]
        · rw [stageFn, if_neg hp4]
          have hpt' := pairConvCount_tuples hs_pos (by decide : 0 < 1) capB (logBin (4194304 / 2 ^ k)) 4 4 0 (8 * jBase k / stageStride 8 + m)
          change pairConvCount 1 capB (logBin (4194304 / 2 ^ k)) (stageStride 8) 4 4 0 (8 * jBase k / stageStride 8 + m) = _
          rw [hpt', ← Fintype.sum_prod_type']
          refine Fintype.sum_equiv (tupleSplitEquiv capB 4 4) _ _ fun t => ?_
          dsimp only [tupleSplitEquiv, Equiv.coe_fn_mk]
          simp only [pairIndex, Nat.mod_one, and_true]
      rw [heqk]
      have hm_top4 : m / D < limTop4 p := by
        have : p ≠ 1 := by omega
        simpa [this] using hm_le
      have hsum_lt : (∑ r' ∈ range 3, if r' ≤ m / D then
          ∑ a : Tuple capB 4, ∑ b : Tuple capB (p - 4),
            if index (logBin (4194304 / 2 ^ 4)) a / stageStride p +
                index (logBin (4194304 / 2 ^ 4)) b / stageStride p =
                (p * jBase 4) / stageStride p + (m / D - r') then 1 else 0 else 0) <
          3 * 2 ^ top4OutBits p := by
        calc _ < ∑ _r' ∈ range 3, 2 ^ top4OutBits p := by
              refine Finset.sum_lt_sum (fun r' _ => ?_) ⟨0, mem_range.mpr (by decide), ?_⟩
              · split_ifs with hr'
                · exact (hb_pair4 p hp58 (m / D - r') (by omega)).le
                · exact Nat.zero_le _
              · rw [if_pos (Nat.zero_le _), Nat.sub_zero]; exact hb_pair4 p hp58 (m / D) hm_top4
          _ = 3 * 2 ^ top4OutBits p := by simp
      have hcap_p : 3 * 2 ^ top4OutBits p ≤ 2 ^ 28 := by
        rcases hp_cases with rfl | rfl | rfl | rfl <;> decide
      exact (hproj.trans_lt hsum_lt).trans_le hcap_p
  · intro p hp m hm
    obtain ⟨_, hr_div⟩ := ht_raw k hk p hp
    have hm_div : m / D < limTop4Raw p := (Nat.div_le_div_right (Nat.le_pred_of_lt hm)).trans_lt hr_div
    have hcut_ok : ∀ q ∈ ({1, 3, 4, 5, 6, 7} : Finset ℕ), ∀ x,
        q * jBase 4 ≤ x → D * x < D * (q * jBase 4) + limS k q →
        x < q * jBase 4 + (if q = 1 then c1NumChunks 4 * Kchunk 4 else limTop4 q) := by
      intro q hq x hxq hxlt
      have hq8 : q ∈ ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ) := by
        have : q = 1 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by simp only [mem_insert, mem_singleton] at hq; omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      obtain ⟨_, hq_div⟩ := ht_lim k hk q hq8
      have h1 : D * (x - q * jBase 4) ≤ limS k q - 1 := by
        rw [Nat.mul_sub]; omega
      have h2 : x - q * jBase 4 ≤ (limS k q - 1) / D :=
        (Nat.le_div_iff_mul_le hD).mpr (by rw [Nat.mul_comm]; exact h1)
      change (limS k q - 1) / D < _ at hq_div
      omega
    have idx_proj4 : ∀ q (t : Tuple capB q), D * index (logBin (4194304 / 2 ^ 4)) t ≤ index (logBin (4194304 / 2 ^ k)) t := by
      intro q t; unfold index; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [logBin_top4 hk]; exact Nat.mul_div_le _ _
    have div_proj4 : ∀ s (hs_pos : 0 < s) q (t : Tuple capB q),
        D * (index (logBin (4194304 / 2 ^ 4)) t / s) ≤ index (logBin (4194304 / 2 ^ k)) t / s := by
      intro s hs_pos q t
      refine (Nat.le_div_iff_mul_le hs_pos).mpr ?_
      calc (D * (index (logBin (4194304 / 2 ^ 4)) t / s)) * s
          = D * ((index (logBin (4194304 / 2 ^ 4)) t / s) * s) := by ring
        _ ≤ D * index (logBin (4194304 / 2 ^ 4)) t := Nat.mul_le_mul_left D (Nat.div_mul_le_self _ _)
        _ ≤ index (logBin (4194304 / 2 ^ k)) t := idx_proj4 q t
    have top4_stage_sum : ∀ a b limA limB (ha : 1 ≤ a) (hb : 1 ≤ b) m',
        (∑ t : Tuple capB (a + b),
          if index (logBin (4194304 / 2 ^ 4)) t = (a + b) * jBase 4 + m' ∧
              index (logBin (4194304 / 2 ^ 4)) (splitL t) < a * jBase 4 + limA ∧
              index (logBin (4194304 / 2 ^ 4)) (splitR t) < b * jBase 4 + limB then 1 else 0) =
        fullConvN (truncFn limA (fun x => count 1 capB (logBin (4194304 / 2 ^ 4)) a 0 (a * jBase 4 + x)))
                  (truncFn limB (fun y => count 1 capB (logBin (4194304 / 2 ^ 4)) b 0 (b * jBase 4 + y))) m' :=
      fun a b limA limB _ _ m' => (fullConvN_trunc_tuple_sum hSupp4 limA limB m').symm
    have hst_fn : ∀ q ≤ 4, stageFn k q = fun x => count 1 capB (logBin (4194304 / 2 ^ k)) q 0 (q * jBase k + x) :=
      fun q hq => funext fun x => if_pos hq
    have hst_fn4 : ∀ q ≤ 4, stageFn 4 q = fun x => count 1 capB (logBin (4194304 / 2 ^ 4)) q 0 (q * jBase 4 + x) :=
      fun q hq => funext fun x => if_pos hq
    rcases (by simp only [mem_insert, mem_singleton] at hp; omega : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl
    · -- p = 2: a = 1, b = 1
      have hs_eq : stageRawFn k 2 m = fullConvN (truncFn (limS k 1) (fun x => count 1 capB (logBin (4194304 / 2 ^ k)) 1 0 (1 * jBase k + x)))
          (truncFn (limS k 1) (fun y => count 1 capB (logBin (4194304 / 2 ^ k)) 1 0 (1 * jBase k + y))) m := by
        simp only [stageRawFn, limS, ↓reduceIte, hst_fn 1 (by decide), Nat.one_mul]
      rw [hs_eq, fullConvN_trunc_tuple_sum hSuppK]
      have hPQ : ∀ t : Tuple capB (1 + 1),
          (index (logBin (4194304 / 2 ^ k)) (splitL t) < 1 * jBase k + limS k 1 ∧
           index (logBin (4194304 / 2 ^ k)) (splitR t) < 1 * jBase k + limS k 1) →
          (index (logBin (4194304 / 2 ^ 4)) (splitL t) < 1 * jBase 4 + c1NumChunks 4 * Kchunk 4 ∧
           index (logBin (4194304 / 2 ^ 4)) (splitR t) < 1 * jBase 4 + c1NumChunks 4 * Kchunk 4) := fun t ⟨hL, hR⟩ => by
        have h14L : 1 * jBase 4 ≤ index (logBin (4194304 / 2 ^ 4)) (splitL t) := by
          unfold index; simpa using hSupp4 (splitL t 0)
        have h14R : 1 * jBase 4 ≤ index (logBin (4194304 / 2 ^ 4)) (splitR t) := by
          unfold index; simpa using hSupp4 (splitR t 0)
        have hL4 : index (logBin (4194304 / 2 ^ 4)) (splitL t) < 1 * jBase 4 + c1NumChunks 4 * Kchunk 4 := by
          have := hcut_ok 1 (by decide) _ h14L (by calc D * index (logBin (4194304 / 2 ^ 4)) (splitL t) ≤ index (logBin (4194304 / 2 ^ k)) (splitL t) := idx_proj4 1 (splitL t)
            _ < 1 * jBase k + limS k 1 := hL
            _ = D * (1 * jBase 4) + limS k 1 := by rw [jBase_eq_top4 hk]; ring)
          simpa using this
        have hR4 : index (logBin (4194304 / 2 ^ 4)) (splitR t) < 1 * jBase 4 + c1NumChunks 4 * Kchunk 4 := by
          have := hcut_ok 1 (by decide) _ h14R (by calc D * index (logBin (4194304 / 2 ^ 4)) (splitR t) ≤ index (logBin (4194304 / 2 ^ k)) (splitR t) := idx_proj4 1 (splitR t)
            _ < 1 * jBase k + limS k 1 := hR
            _ = D * (1 * jBase 4) + limS k 1 := by rw [jBase_eq_top4 hk]; ring)
          simpa using this
        exact ⟨hL4, hR4⟩
      have hproj := tuple_proj_sum hk (by decide : 1 ≤ 1 + 1) _ _ hPQ hSupp4 m
      have hbound : ∀ r ∈ range 2, ∀ (hr : r ≤ m / D),
          (∑ t : Tuple capB (1 + 1), if index (logBin (4194304 / 2 ^ 4)) t = (1 + 1) * jBase 4 + (m / D - r) ∧
              index (logBin (4194304 / 2 ^ 4)) (splitL t) < 1 * jBase 4 + c1NumChunks 4 * Kchunk 4 ∧
              index (logBin (4194304 / 2 ^ 4)) (splitR t) < 1 * jBase 4 + c1NumChunks 4 * Kchunk 4 then 1 else 0) < 2 ^ top4RawBits 2 := by
        intro r _ _
        rw [top4_stage_sum 1 1 (c1NumChunks 4 * Kchunk 4) (c1NumChunks 4 * Kchunk 4) (by decide) (by decide)]
        have h := hRaw4 2 (by decide) (m / D - r) (by omega)
        dsimp only [top4RawFn] at h
        rw [hst_fn4 1 (by decide)] at h
        exact h
      have hsum_lt : (∑ r ∈ range (1 + 1), if r ≤ m / D then
          (∑ t : Tuple capB (1 + 1), if index (logBin (4194304 / 2 ^ 4)) t = (1 + 1) * jBase 4 + (m / D - r) ∧
              index (logBin (4194304 / 2 ^ 4)) (splitL t) < 1 * jBase 4 + c1NumChunks 4 * Kchunk 4 ∧
              index (logBin (4194304 / 2 ^ 4)) (splitR t) < 1 * jBase 4 + c1NumChunks 4 * Kchunk 4 then 1 else 0) else 0) < 2 * 2 ^ top4RawBits 2 := by
        calc _ < ∑ _r ∈ range (1 + 1), 2 ^ top4RawBits 2 := by
              refine Finset.sum_lt_sum (fun r hr => ?_) ⟨0, mem_range.mpr (by decide), ?_⟩
              · split_ifs with hrm; exact (hbound r hr hrm).le; exact Nat.zero_le _
              · rw [if_pos (Nat.zero_le _)]; exact hbound 0 (by decide) (Nat.zero_le _)
          _ = 2 * 2 ^ top4RawBits 2 := by simp
      exact (hproj.trans_lt hsum_lt).trans_le (by decide : 2 * 2 ^ top4RawBits 2 ≤ 2 ^ 41)
    · -- p = 3: a = 2, b = 1
      have hs_eq : stageRawFn k 3 m = fullConvN (truncFn (limS k 3) (fun x => count 1 capB (logBin (4194304 / 2 ^ k)) 2 0 (2 * jBase k + x)))
          (truncFn (limS k 1) (fun y => count 1 capB (logBin (4194304 / 2 ^ k)) 1 0 (1 * jBase k + y))) m := by
        simp only [stageRawFn, limS, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte, hst_fn 2 (by decide), hst_fn 1 (by decide), Nat.one_mul]
      rw [hs_eq, fullConvN_trunc_tuple_sum hSuppK]
      have hPQ : ∀ t : Tuple capB (2 + 1),
          (index (logBin (4194304 / 2 ^ k)) (splitL t) < 2 * jBase k + limS k 3 ∧
           index (logBin (4194304 / 2 ^ k)) (splitR t) < 1 * jBase k + limS k 1) →
          (index (logBin (4194304 / 2 ^ 4)) (splitL t) < 2 * jBase 4 + limTop4 3 ∧
           index (logBin (4194304 / 2 ^ 4)) (splitR t) < 1 * jBase 4 + c1NumChunks 4 * Kchunk 4) := fun t ⟨hL, hR⟩ => by
        have h24L : 2 * jBase 4 ≤ index (logBin (4194304 / 2 ^ 4)) (splitL t) := by
          unfold index
          calc 2 * jBase 4 = ∑ _j : Fin 2, jBase 4 := by simp
            _ ≤ ∑ j : Fin 2, logBin (4194304 / 2 ^ 4) (value (splitL t j)) := Finset.sum_le_sum fun j _ => hSupp4 _
        have h14R : 1 * jBase 4 ≤ index (logBin (4194304 / 2 ^ 4)) (splitR t) := by
          unfold index; simpa using hSupp4 (splitR t 0)
        have hL4 : index (logBin (4194304 / 2 ^ 4)) (splitL t) < 2 * jBase 4 + limTop4 3 := by
          obtain ⟨_, h3_div⟩ := ht_lim k hk 3 (by decide)
          have h1 : D * (index (logBin (4194304 / 2 ^ 4)) (splitL t) - 2 * jBase 4) ≤ limS k 3 - 1 := by
            have hd := idx_proj4 2 (splitL t)
            have hj2 : 2 * jBase k = D * (2 * jBase 4) := by rw [jBase_eq_top4 hk]; ring
            rw [Nat.mul_sub]; omega
          have h2 : index (logBin (4194304 / 2 ^ 4)) (splitL t) - 2 * jBase 4 ≤ (limS k 3 - 1) / D :=
            (Nat.le_div_iff_mul_le hD).mpr (by rw [Nat.mul_comm]; exact h1)
          simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte] at h3_div
          change (limS k 3 - 1) / D < limTop4 3 at h3_div
          omega
        have hR4 : index (logBin (4194304 / 2 ^ 4)) (splitR t) < 1 * jBase 4 + c1NumChunks 4 * Kchunk 4 := by
          have := hcut_ok 1 (by decide) _ h14R (by calc D * index (logBin (4194304 / 2 ^ 4)) (splitR t) ≤ index (logBin (4194304 / 2 ^ k)) (splitR t) := idx_proj4 1 (splitR t)
            _ < 1 * jBase k + limS k 1 := hR
            _ = D * (1 * jBase 4) + limS k 1 := by rw [jBase_eq_top4 hk]; ring)
          simpa using this
        exact ⟨hL4, hR4⟩
      have hproj := tuple_proj_sum hk (by decide : 1 ≤ 2 + 1) _ _ hPQ hSupp4 m
      have hbound : ∀ r ∈ range 3, ∀ (hr : r ≤ m / D),
          (∑ t : Tuple capB (2 + 1), if index (logBin (4194304 / 2 ^ 4)) t = (2 + 1) * jBase 4 + (m / D - r) ∧
              index (logBin (4194304 / 2 ^ 4)) (splitL t) < 2 * jBase 4 + limTop4 3 ∧
              index (logBin (4194304 / 2 ^ 4)) (splitR t) < 1 * jBase 4 + c1NumChunks 4 * Kchunk 4 then 1 else 0) < 2 ^ top4RawBits 3 := by
        intro r _ _
        rw [top4_stage_sum 2 1 (limTop4 3) (c1NumChunks 4 * Kchunk 4) (by decide) (by decide)]
        have h := hRaw4 3 (by decide) (m / D - r) (by omega)
        dsimp only [top4RawFn] at h
        rw [hst_fn4 2 (by decide), hst_fn4 1 (by decide)] at h
        exact h
      have hsum_lt : (∑ r ∈ range (2 + 1), if r ≤ m / D then
          (∑ t : Tuple capB (2 + 1), if index (logBin (4194304 / 2 ^ 4)) t = (2 + 1) * jBase 4 + (m / D - r) ∧
              index (logBin (4194304 / 2 ^ 4)) (splitL t) < 2 * jBase 4 + limTop4 3 ∧
              index (logBin (4194304 / 2 ^ 4)) (splitR t) < 1 * jBase 4 + c1NumChunks 4 * Kchunk 4 then 1 else 0) else 0) < 3 * 2 ^ top4RawBits 3 := by
        calc _ < ∑ _r ∈ range (2 + 1), 2 ^ top4RawBits 3 := by
              refine Finset.sum_lt_sum (fun r hr => ?_) ⟨0, mem_range.mpr (by decide), ?_⟩
              · split_ifs with hrm; exact (hbound r hr hrm).le; exact Nat.zero_le _
              · rw [if_pos (Nat.zero_le _)]; exact hbound 0 (by decide) (Nat.zero_le _)
          _ = 3 * 2 ^ top4RawBits 3 := by simp
      exact (hproj.trans_lt hsum_lt).trans_le (by decide : 3 * 2 ^ top4RawBits 3 ≤ 2 ^ 41)
    · -- p = 4: a = 2, b = 2
      have hs_eq : stageRawFn k 4 m = fullConvN (truncFn (limS k 4) (fun x => count 1 capB (logBin (4194304 / 2 ^ k)) 2 0 (2 * jBase k + x)))
          (truncFn (limS k 4) (fun y => count 1 capB (logBin (4194304 / 2 ^ k)) 2 0 (2 * jBase k + y))) m := by
        simp only [stageRawFn, limS, show (4 : ℕ) ≠ 1 by decide, ↓reduceIte, hst_fn 2 (by decide)]
      rw [hs_eq, fullConvN_trunc_tuple_sum hSuppK]
      have h4_bound : ∀ (u : Tuple capB 2), index (logBin (4194304 / 2 ^ k)) u < 2 * jBase k + limS k 4 →
          index (logBin (4194304 / 2 ^ 4)) u < 2 * jBase 4 + limTop4 4 := by
        intro u hu
        have h24 : 2 * jBase 4 ≤ index (logBin (4194304 / 2 ^ 4)) u := by
          unfold index
          calc 2 * jBase 4 = ∑ _j : Fin 2, jBase 4 := by simp
            _ ≤ ∑ j : Fin 2, logBin (4194304 / 2 ^ 4) (value (u j)) := Finset.sum_le_sum fun j _ => hSupp4 _
        obtain ⟨_, h4_div⟩ := ht_lim k hk 4 (by decide)
        simp only [show (4 : ℕ) ≠ 1 by decide, ↓reduceIte] at h4_div
        have h1 : D * (index (logBin (4194304 / 2 ^ 4)) u - 2 * jBase 4) ≤ limS k 4 - 1 := by
          have hd := idx_proj4 2 u
          have hj2 : 2 * jBase k = D * (2 * jBase 4) := by rw [jBase_eq_top4 hk]; ring
          rw [Nat.mul_sub]; omega
        have h2 : index (logBin (4194304 / 2 ^ 4)) u - 2 * jBase 4 ≤ (limS k 4 - 1) / D :=
          (Nat.le_div_iff_mul_le hD).mpr (by rw [Nat.mul_comm]; exact h1)
        change (limS k 4 - 1) / D < limTop4 4 at h4_div
        omega
      have hPQ : ∀ t : Tuple capB (2 + 2),
          (index (logBin (4194304 / 2 ^ k)) (splitL t) < 2 * jBase k + limS k 4 ∧
           index (logBin (4194304 / 2 ^ k)) (splitR t) < 2 * jBase k + limS k 4) →
          (index (logBin (4194304 / 2 ^ 4)) (splitL t) < 2 * jBase 4 + limTop4 4 ∧
           index (logBin (4194304 / 2 ^ 4)) (splitR t) < 2 * jBase 4 + limTop4 4) := fun t ⟨hL, hR⟩ =>
        ⟨h4_bound (splitL t) hL, h4_bound (splitR t) hR⟩
      have hproj := tuple_proj_sum hk (by decide : 1 ≤ 2 + 2) _ _ hPQ hSupp4 m
      have hbound : ∀ r ∈ range 4, ∀ (hr : r ≤ m / D),
          (∑ t : Tuple capB (2 + 2), if index (logBin (4194304 / 2 ^ 4)) t = (2 + 2) * jBase 4 + (m / D - r) ∧
              index (logBin (4194304 / 2 ^ 4)) (splitL t) < 2 * jBase 4 + limTop4 4 ∧
              index (logBin (4194304 / 2 ^ 4)) (splitR t) < 2 * jBase 4 + limTop4 4 then 1 else 0) < 2 ^ top4RawBits 4 := by
        intro r _ _
        rw [top4_stage_sum 2 2 (limTop4 4) (limTop4 4) (by decide) (by decide)]
        have h := hRaw4 4 (by decide) (m / D - r) (by omega)
        dsimp only [top4RawFn] at h
        rw [hst_fn4 2 (by decide)] at h
        exact h
      have hsum_lt : (∑ r ∈ range (2 + 2), if r ≤ m / D then
          (∑ t : Tuple capB (2 + 2), if index (logBin (4194304 / 2 ^ 4)) t = (2 + 2) * jBase 4 + (m / D - r) ∧
              index (logBin (4194304 / 2 ^ 4)) (splitL t) < 2 * jBase 4 + limTop4 4 ∧
              index (logBin (4194304 / 2 ^ 4)) (splitR t) < 2 * jBase 4 + limTop4 4 then 1 else 0) else 0) < 4 * 2 ^ top4RawBits 4 := by
        calc _ < ∑ _r ∈ range (2 + 2), 2 ^ top4RawBits 4 := by
              refine Finset.sum_lt_sum (fun r hr => ?_) ⟨0, mem_range.mpr (by decide), ?_⟩
              · split_ifs with hrm; exact (hbound r hr hrm).le; exact Nat.zero_le _
              · rw [if_pos (Nat.zero_le _)]; exact hbound 0 (by decide) (Nat.zero_le _)
          _ = 4 * 2 ^ top4RawBits 4 := by simp
      exact (hproj.trans_lt hsum_lt).trans_le (by decide : 4 * 2 ^ top4RawBits 4 ≤ 2 ^ 41)
    · -- p = 5
      have hs_dvd : stageStride 5 ∣ 256 := by decide
      have hs_pos : 0 < stageStride 5 := by decide
      have hk_dvd : stageStride 5 ∣ jBase k := dvd_trans hs_dvd ((scalar_params_ok k hk).2.2.2.2.2.2.1)
      have h4_dvd : stageStride 5 ∣ jBase 4 := dvd_trans hs_dvd ((scalar_params_ok 4 (by decide)).2.2.2.2.2.2.1)
      have hl54 : limStage k 5 * 4 ≤ limStage k 4 := (scalar_params_ok2 k hk).2.2.1
      have hl51 : limStage k 5 * 4 ≤ c1NumChunks k * Kchunk k := (scalar_params_ok2 k hk).2.2.2.1
      change fullConvN (truncFn (limStage k 5) (coarsenFn 4 (limStage k 4) (stageFn k 4))) (truncFn (limStage k 5) (coarsenFn 4 (c1NumChunks k * Kchunk k) (stageFn k 1))) m < 2 ^ 41
      have hpt := pair_trunc_tuple_sum hk (p := 5) (by decide) (by decide) (by decide : (4 : ℕ) = stageStride 5) hs_pos hk_dvd hSuppK (limStage k 4) (c1NumChunks k * Kchunk k) (limStage k 5) m hl54 hl51
      dsimp only at hpt
      rw [hpt]
      have hPQ : ∀ ab : Tuple capB 4 × Tuple capB 1,
          (index (logBin (4194304 / 2 ^ k)) ab.1 / stageStride 5 < (4 * jBase k) / stageStride 5 + limStage k 5 ∧
           index (logBin (4194304 / 2 ^ k)) ab.2 / stageStride 5 < (1 * jBase k) / stageStride 5 + limStage k 5) →
          (index (logBin (4194304 / 2 ^ 4)) ab.1 / stageStride 5 < (4 * jBase 4) / stageStride 5 + limTop4 5 ∧
           index (logBin (4194304 / 2 ^ 4)) ab.2 / stageStride 5 < (1 * jBase 4) / stageStride 5 + limTop4 5) := by
        intro ⟨a, b⟩ ⟨hL, hR⟩
        dsimp only at hL hR
        obtain ⟨h5_pos, h5_div⟩ := ht_lim k hk 5 (by decide)
        simp only [show (5 : ℕ) ≠ 1 by decide, limS, ↓reduceIte] at h5_pos h5_div
        change (limStage k 5 - 1) / D < limTop4 5 at h5_div
        have h4a : (4 * jBase 4) / stageStride 5 ≤ index (logBin (4194304 / 2 ^ 4)) a / stageStride 5 := by
          refine Nat.div_le_div_right ?_; unfold index
          calc 4 * jBase 4 = ∑ _j : Fin 4, jBase 4 := by simp
            _ ≤ _ := Finset.sum_le_sum fun j _ => hSupp4 _
        have h1b : (1 * jBase 4) / stageStride 5 ≤ index (logBin (4194304 / 2 ^ 4)) b / stageStride 5 := by
          refine Nat.div_le_div_right ?_; unfold index; simpa using hSupp4 (b 0)
        have hL4 : index (logBin (4194304 / 2 ^ 4)) a / stageStride 5 < (4 * jBase 4) / stageStride 5 + limTop4 5 := by
          have hd := div_proj4 (stageStride 5) hs_pos 4 a
          have hmul := Nat.mul_le_mul_left D h4a
          have hL' : index (logBin (4194304 / 2 ^ k)) a / stageStride 5 <
              D * ((4 * jBase 4) / stageStride 5) + limStage k 5 := by
            rwa [div_mul_jBase_top4 hk hs_dvd 4] at hL
          have h1 : D * (index (logBin (4194304 / 2 ^ 4)) a / stageStride 5 - (4 * jBase 4) / stageStride 5) ≤ limStage k 5 - 1 := by
            rw [Nat.mul_sub]; omega
          have h2 : index (logBin (4194304 / 2 ^ 4)) a / stageStride 5 - (4 * jBase 4) / stageStride 5 ≤ (limStage k 5 - 1) / D :=
            (Nat.le_div_iff_mul_le hD).mpr (by rw [Nat.mul_comm]; exact h1)
          omega
        have hR4 : index (logBin (4194304 / 2 ^ 4)) b / stageStride 5 < (1 * jBase 4) / stageStride 5 + limTop4 5 := by
          have hd := div_proj4 (stageStride 5) hs_pos 1 b
          have hmul := Nat.mul_le_mul_left D h1b
          have hR' : index (logBin (4194304 / 2 ^ k)) b / stageStride 5 <
              D * ((1 * jBase 4) / stageStride 5) + limStage k 5 := by
            rwa [div_mul_jBase_top4 hk hs_dvd 1] at hR
          have h1 : D * (index (logBin (4194304 / 2 ^ 4)) b / stageStride 5 - (1 * jBase 4) / stageStride 5) ≤ limStage k 5 - 1 := by
            rw [Nat.mul_sub]; omega
          have h2 : index (logBin (4194304 / 2 ^ 4)) b / stageStride 5 - (1 * jBase 4) / stageStride 5 ≤ (limStage k 5 - 1) / D :=
            (Nat.le_div_iff_mul_le hD).mpr (by rw [Nat.mul_comm]; exact h1)
          omega
        exact ⟨hL4, hR4⟩
      have hproj := pair_proj_sum hk (by decide : 5 ∈ ({5, 6, 7, 8} : Finset ℕ)) _ _ hPQ hSupp4 m
      dsimp only at hproj
      have htop_eq := fun m' => pair_trunc_tuple_sum (k := 4) (s := stageStride 5) (p := 5) (by decide) (by decide) (by decide) rfl hs_pos h4_dvd hSupp4 (limTop4 4) (c1NumChunks 4 * Kchunk 4) (limTop4 5) m' (by decide) (by decide)
      have hbound : ∀ r' ∈ range 3, ∀ (hr : r' ≤ m / D),
          (∑ a : Tuple capB 4, ∑ b : Tuple capB 1,
            if index (logBin (4194304 / 2 ^ 4)) a / stageStride 5 + index (logBin (4194304 / 2 ^ 4)) b / stageStride 5 =
                (5 * jBase 4) / stageStride 5 + (m / D - r') ∧
                index (logBin (4194304 / 2 ^ 4)) a / stageStride 5 < (4 * jBase 4) / stageStride 5 + limTop4 5 ∧
                index (logBin (4194304 / 2 ^ 4)) b / stageStride 5 < (1 * jBase 4) / stageStride 5 + limTop4 5 then 1 else 0) < 2 ^ top4RawBits 5 := by
        intro r' _ _
        rw [← htop_eq (m / D - r')]
        have h := hRaw4 5 (by decide) (m / D - r') (by omega)
        dsimp only [top4RawFn] at h
        exact h
      have hsum_lt : (∑ r' ∈ range 3, if r' ≤ m / D then
          (∑ a : Tuple capB 4, ∑ b : Tuple capB 1,
            if index (logBin (4194304 / 2 ^ 4)) a / stageStride 5 + index (logBin (4194304 / 2 ^ 4)) b / stageStride 5 =
                (5 * jBase 4) / stageStride 5 + (m / D - r') ∧
                index (logBin (4194304 / 2 ^ 4)) a / stageStride 5 < (4 * jBase 4) / stageStride 5 + limTop4 5 ∧
                index (logBin (4194304 / 2 ^ 4)) b / stageStride 5 < (1 * jBase 4) / stageStride 5 + limTop4 5 then 1 else 0) else 0) < 3 * 2 ^ top4RawBits 5 := by
        calc _ < ∑ _r' ∈ range 3, 2 ^ top4RawBits 5 := by
              refine Finset.sum_lt_sum (fun r' hr' => ?_) ⟨0, mem_range.mpr (by decide), ?_⟩
              · split_ifs with hrm; exact (hbound r' hr' hrm).le; exact Nat.zero_le _
              · rw [if_pos (Nat.zero_le _)]; exact hbound 0 (by decide) (Nat.zero_le _)
          _ = 3 * 2 ^ top4RawBits 5 := by simp
      have hcap_5 : 3 * 2 ^ top4RawBits 5 ≤ 2 ^ 41 := by decide
      have h2 := (hproj.trans_lt hsum_lt).trans_le hcap_5
      refine lt_of_eq_of_lt ?_ h2
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      exact if_congr Iff.rfl rfl rfl
    · -- p = 6
      have hs_dvd : stageStride 6 ∣ 256 := by decide
      have hs_pos : 0 < stageStride 6 := by decide
      have hk_dvd : stageStride 6 ∣ jBase k := dvd_trans hs_dvd ((scalar_params_ok k hk).2.2.2.2.2.2.1)
      have h4_dvd : stageStride 6 ∣ jBase 4 := dvd_trans hs_dvd ((scalar_params_ok 4 (by decide)).2.2.2.2.2.2.1)
      have hl64_k : limStage k 6 * 16 ≤ limStage k 4 := (scalar_params_ok2 k hk).2.2.2.2.1
      have hl62_k : limStage k 6 * 16 ≤ limStage k 2 := (scalar_params_ok2 k hk).2.2.2.2.2.1
      change fullConvN (truncFn (limStage k 6) (coarsenFn 16 (limStage k 4) (stageFn k 4))) (truncFn (limStage k 6) (coarsenFn 16 (limStage k 2) (stageFn k 2))) m < 2 ^ 41
      have hpt := pair_trunc_tuple_sum hk (p := 6) (by decide) (by decide) (by decide : (16 : ℕ) = stageStride 6) hs_pos hk_dvd hSuppK (limStage k 4) (limStage k 2) (limStage k 6) m hl64_k hl62_k
      dsimp only at hpt
      rw [hpt]
      have hPQ : ∀ ab : Tuple capB 4 × Tuple capB 2,
          (index (logBin (4194304 / 2 ^ k)) ab.1 / stageStride 6 < (4 * jBase k) / stageStride 6 + limStage k 6 ∧
           index (logBin (4194304 / 2 ^ k)) ab.2 / stageStride 6 < (2 * jBase k) / stageStride 6 + limStage k 6) →
          (index (logBin (4194304 / 2 ^ 4)) ab.1 / stageStride 6 < (4 * jBase 4) / stageStride 6 + limTop4 6 ∧
           index (logBin (4194304 / 2 ^ 4)) ab.2 / stageStride 6 < (2 * jBase 4) / stageStride 6 + limTop4 6) := by
        intro ⟨a, b⟩ ⟨hL, hR⟩
        dsimp only at hL hR
        obtain ⟨h6_pos, h6_div⟩ := ht_lim k hk 6 (by decide)
        simp only [show (6 : ℕ) ≠ 1 by decide, limS, ↓reduceIte] at h6_pos h6_div
        change (limStage k 6 - 1) / D < limTop4 6 at h6_div
        have h4a : (4 * jBase 4) / stageStride 6 ≤ index (logBin (4194304 / 2 ^ 4)) a / stageStride 6 := by
          refine Nat.div_le_div_right ?_; unfold index
          calc 4 * jBase 4 = ∑ _j : Fin 4, jBase 4 := by simp
            _ ≤ _ := Finset.sum_le_sum fun j _ => hSupp4 _
        have h2b : (2 * jBase 4) / stageStride 6 ≤ index (logBin (4194304 / 2 ^ 4)) b / stageStride 6 := by
          refine Nat.div_le_div_right ?_; unfold index
          calc 2 * jBase 4 = ∑ _j : Fin 2, jBase 4 := by simp
            _ ≤ _ := Finset.sum_le_sum fun j _ => hSupp4 _
        have hL4 : index (logBin (4194304 / 2 ^ 4)) a / stageStride 6 < (4 * jBase 4) / stageStride 6 + limTop4 6 := by
          have hd := div_proj4 (stageStride 6) hs_pos 4 a
          have hmul := Nat.mul_le_mul_left D h4a
          have hL' : index (logBin (4194304 / 2 ^ k)) a / stageStride 6 <
              D * ((4 * jBase 4) / stageStride 6) + limStage k 6 := by
            rwa [div_mul_jBase_top4 hk hs_dvd 4] at hL
          have h1 : D * (index (logBin (4194304 / 2 ^ 4)) a / stageStride 6 - (4 * jBase 4) / stageStride 6) ≤ limStage k 6 - 1 := by
            rw [Nat.mul_sub]; omega
          have h2 : index (logBin (4194304 / 2 ^ 4)) a / stageStride 6 - (4 * jBase 4) / stageStride 6 ≤ (limStage k 6 - 1) / D :=
            (Nat.le_div_iff_mul_le hD).mpr (by rw [Nat.mul_comm]; exact h1)
          omega
        have hR4 : index (logBin (4194304 / 2 ^ 4)) b / stageStride 6 < (2 * jBase 4) / stageStride 6 + limTop4 6 := by
          have hd := div_proj4 (stageStride 6) hs_pos 2 b
          have hmul := Nat.mul_le_mul_left D h2b
          have hR' : index (logBin (4194304 / 2 ^ k)) b / stageStride 6 <
              D * ((2 * jBase 4) / stageStride 6) + limStage k 6 := by
            rwa [div_mul_jBase_top4 hk hs_dvd 2] at hR
          have h1 : D * (index (logBin (4194304 / 2 ^ 4)) b / stageStride 6 - (2 * jBase 4) / stageStride 6) ≤ limStage k 6 - 1 := by
            rw [Nat.mul_sub]; omega
          have h2 : index (logBin (4194304 / 2 ^ 4)) b / stageStride 6 - (2 * jBase 4) / stageStride 6 ≤ (limStage k 6 - 1) / D :=
            (Nat.le_div_iff_mul_le hD).mpr (by rw [Nat.mul_comm]; exact h1)
          omega
        exact ⟨hL4, hR4⟩
      have hproj := pair_proj_sum hk (by decide : 6 ∈ ({5, 6, 7, 8} : Finset ℕ)) _ _ hPQ hSupp4 m
      dsimp only at hproj
      have htop_eq := fun m' => pair_trunc_tuple_sum (k := 4) (s := stageStride 6) (p := 6) (by decide) (by decide) (by decide) rfl hs_pos h4_dvd hSupp4 (limTop4 4) (limTop4 2) (limTop4 6) m' (by decide) (by decide)
      have hbound : ∀ r' ∈ range 3, ∀ (hr : r' ≤ m / D),
          (∑ a : Tuple capB 4, ∑ b : Tuple capB 2,
            if index (logBin (4194304 / 2 ^ 4)) a / stageStride 6 + index (logBin (4194304 / 2 ^ 4)) b / stageStride 6 =
                (6 * jBase 4) / stageStride 6 + (m / D - r') ∧
                index (logBin (4194304 / 2 ^ 4)) a / stageStride 6 < (4 * jBase 4) / stageStride 6 + limTop4 6 ∧
                index (logBin (4194304 / 2 ^ 4)) b / stageStride 6 < (2 * jBase 4) / stageStride 6 + limTop4 6 then 1 else 0) < 2 ^ top4RawBits 6 := by
        intro r' _ _
        rw [← htop_eq (m / D - r')]
        have h := hRaw4 6 (by decide) (m / D - r') (by omega)
        dsimp only [top4RawFn] at h
        exact h
      have hsum_lt : (∑ r' ∈ range 3, if r' ≤ m / D then
          (∑ a : Tuple capB 4, ∑ b : Tuple capB 2,
            if index (logBin (4194304 / 2 ^ 4)) a / stageStride 6 + index (logBin (4194304 / 2 ^ 4)) b / stageStride 6 =
                (6 * jBase 4) / stageStride 6 + (m / D - r') ∧
                index (logBin (4194304 / 2 ^ 4)) a / stageStride 6 < (4 * jBase 4) / stageStride 6 + limTop4 6 ∧
                index (logBin (4194304 / 2 ^ 4)) b / stageStride 6 < (2 * jBase 4) / stageStride 6 + limTop4 6 then 1 else 0) else 0) < 3 * 2 ^ top4RawBits 6 := by
        calc _ < ∑ _r' ∈ range 3, 2 ^ top4RawBits 6 := by
              refine Finset.sum_lt_sum (fun r' hr' => ?_) ⟨0, mem_range.mpr (by decide), ?_⟩
              · split_ifs with hrm; exact (hbound r' hr' hrm).le; exact Nat.zero_le _
              · rw [if_pos (Nat.zero_le _)]; exact hbound 0 (by decide) (Nat.zero_le _)
          _ = 3 * 2 ^ top4RawBits 6 := by simp
      have hcap_6 : 3 * 2 ^ top4RawBits 6 ≤ 2 ^ 41 := by decide
      have h2 := (hproj.trans_lt hsum_lt).trans_le hcap_6
      refine lt_of_eq_of_lt ?_ h2
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      exact if_congr Iff.rfl rfl rfl
    · -- p = 7
      have hs_dvd : stageStride 7 ∣ 256 := by decide
      have hs_pos : 0 < stageStride 7 := by decide
      have hk_dvd : stageStride 7 ∣ jBase k := dvd_trans hs_dvd ((scalar_params_ok k hk).2.2.2.2.2.2.1)
      have h4_dvd : stageStride 7 ∣ jBase 4 := dvd_trans hs_dvd ((scalar_params_ok 4 (by decide)).2.2.2.2.2.2.1)
      have hl74_k : limStage k 7 * 64 ≤ limStage k 4 := (scalar_params_ok2 k hk).2.2.2.2.2.2.1
      have hl73_k : limStage k 7 * 64 ≤ limStage k 3 := (scalar_params_ok2 k hk).2.2.2.2.2.2.2.1
      change fullConvN (truncFn (limStage k 7) (coarsenFn 64 (limStage k 4) (stageFn k 4))) (truncFn (limStage k 7) (coarsenFn 64 (limStage k 3) (stageFn k 3))) m < 2 ^ 41
      have hpt := pair_trunc_tuple_sum hk (p := 7) (by decide) (by decide) (by decide : (64 : ℕ) = stageStride 7) hs_pos hk_dvd hSuppK (limStage k 4) (limStage k 3) (limStage k 7) m hl74_k hl73_k
      dsimp only at hpt
      rw [hpt]
      have hPQ : ∀ ab : Tuple capB 4 × Tuple capB 3,
          (index (logBin (4194304 / 2 ^ k)) ab.1 / stageStride 7 < (4 * jBase k) / stageStride 7 + limStage k 7 ∧
           index (logBin (4194304 / 2 ^ k)) ab.2 / stageStride 7 < (3 * jBase k) / stageStride 7 + limStage k 7) →
          (index (logBin (4194304 / 2 ^ 4)) ab.1 / stageStride 7 < (4 * jBase 4) / stageStride 7 + limTop4 7 ∧
           index (logBin (4194304 / 2 ^ 4)) ab.2 / stageStride 7 < (3 * jBase 4) / stageStride 7 + limTop4 7) := by
        intro ⟨a, b⟩ ⟨hL, hR⟩
        dsimp only at hL hR
        obtain ⟨h7_pos, h7_div⟩ := ht_lim k hk 7 (by decide)
        simp only [show (7 : ℕ) ≠ 1 by decide, limS, ↓reduceIte] at h7_pos h7_div
        change (limStage k 7 - 1) / D < limTop4 7 at h7_div
        have h4a : (4 * jBase 4) / stageStride 7 ≤ index (logBin (4194304 / 2 ^ 4)) a / stageStride 7 := by
          refine Nat.div_le_div_right ?_; unfold index
          calc 4 * jBase 4 = ∑ _j : Fin 4, jBase 4 := by simp
            _ ≤ _ := Finset.sum_le_sum fun j _ => hSupp4 _
        have h3b : (3 * jBase 4) / stageStride 7 ≤ index (logBin (4194304 / 2 ^ 4)) b / stageStride 7 := by
          refine Nat.div_le_div_right ?_; unfold index
          calc 3 * jBase 4 = ∑ _j : Fin 3, jBase 4 := by simp
            _ ≤ _ := Finset.sum_le_sum fun j _ => hSupp4 _
        have hL4 : index (logBin (4194304 / 2 ^ 4)) a / stageStride 7 < (4 * jBase 4) / stageStride 7 + limTop4 7 := by
          have hd := div_proj4 (stageStride 7) hs_pos 4 a
          have hmul := Nat.mul_le_mul_left D h4a
          have hL' : index (logBin (4194304 / 2 ^ k)) a / stageStride 7 <
              D * ((4 * jBase 4) / stageStride 7) + limStage k 7 := by
            rwa [div_mul_jBase_top4 hk hs_dvd 4] at hL
          have h1 : D * (index (logBin (4194304 / 2 ^ 4)) a / stageStride 7 - (4 * jBase 4) / stageStride 7) ≤ limStage k 7 - 1 := by
            rw [Nat.mul_sub]; omega
          have h2 : index (logBin (4194304 / 2 ^ 4)) a / stageStride 7 - (4 * jBase 4) / stageStride 7 ≤ (limStage k 7 - 1) / D :=
            (Nat.le_div_iff_mul_le hD).mpr (by rw [Nat.mul_comm]; exact h1)
          omega
        have hR4 : index (logBin (4194304 / 2 ^ 4)) b / stageStride 7 < (3 * jBase 4) / stageStride 7 + limTop4 7 := by
          have hd := div_proj4 (stageStride 7) hs_pos 3 b
          have hmul := Nat.mul_le_mul_left D h3b
          have hR' : index (logBin (4194304 / 2 ^ k)) b / stageStride 7 <
              D * ((3 * jBase 4) / stageStride 7) + limStage k 7 := by
            rwa [div_mul_jBase_top4 hk hs_dvd 3] at hR
          have h1 : D * (index (logBin (4194304 / 2 ^ 4)) b / stageStride 7 - (3 * jBase 4) / stageStride 7) ≤ limStage k 7 - 1 := by
            rw [Nat.mul_sub]; omega
          have h2 : index (logBin (4194304 / 2 ^ 4)) b / stageStride 7 - (3 * jBase 4) / stageStride 7 ≤ (limStage k 7 - 1) / D :=
            (Nat.le_div_iff_mul_le hD).mpr (by rw [Nat.mul_comm]; exact h1)
          omega
        exact ⟨hL4, hR4⟩
      have hproj := pair_proj_sum hk (by decide : 7 ∈ ({5, 6, 7, 8} : Finset ℕ)) _ _ hPQ hSupp4 m
      dsimp only at hproj
      have htop_eq := fun m' => pair_trunc_tuple_sum (k := 4) (s := stageStride 7) (p := 7) (by decide) (by decide) (by decide) rfl hs_pos h4_dvd hSupp4 (limTop4 4) (limTop4 3) (limTop4 7) m' (by decide) (by decide)
      have hbound : ∀ r' ∈ range 3, ∀ (hr : r' ≤ m / D),
          (∑ a : Tuple capB 4, ∑ b : Tuple capB 3,
            if index (logBin (4194304 / 2 ^ 4)) a / stageStride 7 + index (logBin (4194304 / 2 ^ 4)) b / stageStride 7 =
                (7 * jBase 4) / stageStride 7 + (m / D - r') ∧
                index (logBin (4194304 / 2 ^ 4)) a / stageStride 7 < (4 * jBase 4) / stageStride 7 + limTop4 7 ∧
                index (logBin (4194304 / 2 ^ 4)) b / stageStride 7 < (3 * jBase 4) / stageStride 7 + limTop4 7 then 1 else 0) < 2 ^ top4RawBits 7 := by
        intro r' _ _
        rw [← htop_eq (m / D - r')]
        have h := hRaw4 7 (by decide) (m / D - r') (by omega)
        dsimp only [top4RawFn] at h
        exact h
      have hsum_lt : (∑ r' ∈ range 3, if r' ≤ m / D then
          (∑ a : Tuple capB 4, ∑ b : Tuple capB 3,
            if index (logBin (4194304 / 2 ^ 4)) a / stageStride 7 + index (logBin (4194304 / 2 ^ 4)) b / stageStride 7 =
                (7 * jBase 4) / stageStride 7 + (m / D - r') ∧
                index (logBin (4194304 / 2 ^ 4)) a / stageStride 7 < (4 * jBase 4) / stageStride 7 + limTop4 7 ∧
                index (logBin (4194304 / 2 ^ 4)) b / stageStride 7 < (3 * jBase 4) / stageStride 7 + limTop4 7 then 1 else 0) else 0) < 3 * 2 ^ top4RawBits 7 := by
        calc _ < ∑ _r' ∈ range 3, 2 ^ top4RawBits 7 := by
              refine Finset.sum_lt_sum (fun r' hr' => ?_) ⟨0, mem_range.mpr (by decide), ?_⟩
              · split_ifs with hrm; exact (hbound r' hr' hrm).le; exact Nat.zero_le _
              · rw [if_pos (Nat.zero_le _)]; exact hbound 0 (by decide) (Nat.zero_le _)
          _ = 3 * 2 ^ top4RawBits 7 := by simp
      have hcap_7 : 3 * 2 ^ top4RawBits 7 ≤ 2 ^ 41 := by decide
      have h2 := (hproj.trans_lt hsum_lt).trans_le hcap_7
      refine lt_of_eq_of_lt ?_ h2
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      exact if_congr Iff.rfl rfl rfl

theorem s8Mom_eq_of_eq {k : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    {s8_0 : ℕ}
    (hs8_eq : s8_0 = packed 96 (nOutStage k 8 * KStage k 8) (fun i => truncFn (limStage k 8) (stageFn k 8) i))
    (hs8_lt : ∀ m < limStage k 8, stageFn k 8 m < 2 ^ 28) :
    s8Mom k s8_0 =
      packed 240 (NGrid k) (fun i =>
        scalarUpperR (4194304 / 2 ^ k) 256 518 capB 4 4 (JStart k + ws k * i)) := by
  have hp1 := scalar_params_ok k hk
  have hp2 := scalar_params_ok2 k hk
  rcases hp1 with ⟨hK1_pos, _, _, _, _, hK256_le, hjB256, hK256, hws256, hJS, hJS8, _, hlim8_pos, hlim8_le, _, _, _, _, _, _, _, _, _⟩
  rcases hp2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlim8_d8, hK8_le16, _⟩
  set m := limStage k 8
  set d := d8 k
  set r := if k ≤ 2 then 4 else 5
  set i_on := (8 * jBase k - JStart k) / ws k
  set off := (8 * jBase k) / 256
  have hfit8 : Fits 96 (nOutStage k 8 * KStage k 8) (fun i => truncFn m (stageFn k 8) i) := fun i _ => by
    dsimp only [truncFn]; split_ifs with hm
    · exact lt_of_lt_of_le (hs8_lt i hm) (by norm_num)
    · exact Nat.two_pow_pos 96
  have hsp : expandPow2 16 96 240 s8_0 = packed 240 (nOutStage k 8 * KStage k 8) (fun i => truncFn m (stageFn k 8) i) := by
    rw [hs8_eq]
    exact expandPow2_n (by decide) (by decide) hK8_le16 _ hfit8
  have hfit240 : Fits 240 (nOutStage k 8 * KStage k 8) (fun i => truncFn m (stageFn k 8) i) := fun i hi =>
    lt_of_lt_of_le (hfit8 i hi) (by norm_num)
  have hs240 : (expandPow2 16 96 240 s8_0) % (1 <<< (240 * m)) = packed 240 m (fun i => stageFn k 8 i) := by
    rw [hsp, low_lanes 240 m _ (by decide)]
    refine pack_congr 240 m fun t ht => ?_
    rw [lane_packed 240 (nOutStage k 8 * KStage k 8) _ hfit240 t, if_pos (ht.trans_le hlim8_le), truncFn, if_pos ht]
  have hfit_m : Fits 240 m (fun i => stageFn k 8 i) := fun i hi =>
    lt_of_lt_of_le (hs8_lt i hi) (by norm_num)
  have htot0 : total (fun i => stageFn k 8 i) m < 2 ^ 240 - 1 := by
    have h1 := total_cap (f := fun i => stageFn k 8 i) (n := m) (L := 2 ^ 28) fun i hi => (hs8_lt i hi).le
    have hm_le : m ≤ 2 ^ 16 := hlim8_le.trans hK8_le16
    have : m * 2 ^ 28 < 2 ^ 240 - 1 := by
      calc m * 2 ^ 28 ≤ 2 ^ 16 * 2 ^ 28 := Nat.mul_le_mul_right _ hm_le
        _ < 2 ^ 240 - 1 := by norm_num
    exact h1.trans_lt this
  have htot1 : total (fun i => i * stageFn k 8 i) m < 2 ^ 240 - 1 := by
    have h1 := total_cap (f := fun i => i * stageFn k 8 i) (n := m) (L := m * 2 ^ 28) fun i hi =>
      Nat.mul_le_mul hi.le (hs8_lt i hi).le
    have hm_le : m ≤ 2 ^ 16 := hlim8_le.trans hK8_le16
    have : m * (m * 2 ^ 28) < 2 ^ 240 - 1 := by
      calc m * (m * 2 ^ 28) ≤ 2 ^ 16 * (2 ^ 16 * 2 ^ 28) := Nat.mul_le_mul hm_le (Nat.mul_le_mul_right _ hm_le)
        _ < 2 ^ 240 - 1 := by norm_num
    exact h1.trans_lt this
  have hsum0 : prefixW 240 m ((expandPow2 16 96 240 s8_0) % (1 <<< (240 * m))) =
      packed 240 m (cumulative (fun i => stageFn k 8 i)) := by
    rw [hs240]; exact prefix_eq (by decide) _ m htot0
  have hfast : fast d 240 ((expandPow2 16 96 240 s8_0) % (1 <<< (240 * m))) =
      packed 240 m (fun i => i * stageFn k 8 i) := by
    rw [hs240]; exact fast_ok (by decide) hlim8_d8 _ hfit_m
  have hsum1 : prefixW 240 m (fast d 240 ((expandPow2 16 96 240 s8_0) % (1 <<< (240 * m)))) =
      packed 240 m (cumulative (fun i => i * stageFn k 8 i)) := by
    rw [hfast]; exact prefix_eq (by decide) _ m htot1
  have hoff8 : 256 * off = 8 * jBase k := Nat.mul_div_cancel' (dvd_mul_of_dvd_right hjB256 8)
  have hpair_zero : ∀ b < off, pairConvCount 1 capB (logBin (4194304 / 2 ^ k)) 256 4 4 0 b = 0 := by
    intro b hb
    rw [pairConvCount_one_conv 256 capB 4 4 b (by decide)]
    unfold fullConvN
    apply Finset.sum_eq_zero; intro x _
    have hlo : ∀ y < (4 * jBase k) / 256, coarsenCount 1 capB (logBin (4194304 / 2 ^ k)) 256 4 0 y = 0 := by
      intro y hy
      unfold coarsenCount; apply Finset.sum_eq_zero; intro z hz
      have hzt := (mem_Ico.mp hz).2
      have hm4 : 256 * ((4 * jBase k) / 256) = 4 * jBase k := Nat.mul_div_cancel' (dvd_mul_of_dvd_right hjB256 4)
      have h2 : 256 * y + 256 ≤ 4 * jBase k := by
        have : y + 1 ≤ (4 * jBase k) / 256 := hy
        calc 256 * y + 256 = 256 * (y + 1) := by ring
          _ ≤ 256 * ((4 * jBase k) / 256) := Nat.mul_le_mul_left _ this
          _ = 4 * jBase k := hm4
      exact count_lo_zero (fun a => (hSupp a).1) (by omega)
    have hoff2 : off = (4 * jBase k) / 256 + (4 * jBase k) / 256 := by
      dsimp [off]
      have hd : 256 ∣ 4 * jBase k := dvd_mul_of_dvd_right hjB256 4
      rw [show 8 * jBase k = 4 * jBase k + 4 * jBase k by ring, Nat.add_div_of_dvd_right hd]
    by_cases hx4 : x < (4 * jBase k) / 256
    · rw [hlo x hx4, zero_mul]
    · rw [hlo (b - x) (by omega), mul_zero]
  have hFmom_eq : ∀ q < m,
      (256 * off + 518) * cumulative (fun i => stageFn k 8 i) q + 256 * cumulative (fun i => i * stageFn k 8 i) q =
        scalarUpperR (4194304 / 2 ^ k) 256 518 capB 4 4 (8 * jBase k + 256 * q) := by
    intro q _
    unfold scalarUpperR cumulative total
    have hdiv : (8 * jBase k + 256 * q) / 256 = off + q := by
      rw [← hoff8, ← Nat.mul_add, Nat.mul_div_right _ (by decide : 0 < 256)]
    conv_rhs => rw [hdiv, Nat.add_assoc, Finset.sum_range_add]
    have hz : (∑ i ∈ range off, (256 * i + 518) * pairConvCount 1 capB (logBin (4194304 / 2 ^ k)) 256 4 4 0 i) = 0 :=
      Finset.sum_eq_zero fun b hb => by rw [hpair_zero b (mem_range.mp hb), mul_zero]
    rw [hz, zero_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have heq_fn : pairConvCount 1 capB (logBin (4194304 / 2 ^ k)) 256 4 4 0 (off + t) = stageFn k 8 t := by
      unfold stageFn; rw [if_neg (by decide)]; rfl
    rw [heq_fn]; ring
  have hmom_pack : (256 * off + 518) * prefixW 240 m ((expandPow2 16 96 240 s8_0) % (1 <<< (240 * m))) +
      256 * prefixW 240 m (fast d 240 ((expandPow2 16 96 240 s8_0) % (1 <<< (240 * m)))) =
      packed 240 (2 ^ d) (fun q => if q < m then scalarUpperR (4194304 / 2 ^ k) 256 518 capB 4 4 (8 * jBase k + 256 * q) else 0) := by
    rw [hsum0, hsum1, scale_pack, scale_pack, pack_add, ← padded 240 m (2 ^ d) _ hlim8_d8]
    exact pack_congr 240 (2 ^ d) fun q _ => by
      split_ifs with hq
      · exact hFmom_eq q hq
      · rfl
  have hmom_fit : Fits 240 (2 ^ d) (fun q => if q < m then scalarUpperR (4194304 / 2 ^ k) 256 518 capB 4 4 (8 * jBase k + 256 * q) else 0) := by
    intro q _
    dsimp only; split_ifs with hq
    · rw [← hFmom_eq q hq]
      have hs0 : cumulative (fun i => stageFn k 8 i) q ≤ m * 2 ^ 28 :=
        (total_cap (f := fun i => stageFn k 8 i) (n := q + 1) fun i hi => (hs8_lt i (by omega)).le).trans
          (Nat.mul_le_mul_right _ (by omega))
      have hs1 : cumulative (fun i => i * stageFn k 8 i) q ≤ m * (m * 2 ^ 28) :=
        (total_cap (f := fun i => i * stageFn k 8 i) (n := q + 1) (L := m * 2 ^ 28) fun i hi =>
          Nat.mul_le_mul (by omega) (hs8_lt i (by omega)).le).trans
          (Nat.mul_le_mul (by omega) le_rfl)
      have hoff_le : off ≤ 2 ^ 20 := by
        dsimp [off, jBase]
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
      have hm_le : m ≤ 2 ^ 16 := hlim8_le.trans hK8_le16
      have hbd : (256 * off + 518) * (m * 2 ^ 28) + 256 * (m * (m * 2 ^ 28)) < 2 ^ 240 := by
        calc (256 * off + 518) * (m * 2 ^ 28) + 256 * (m * (m * 2 ^ 28))
            ≤ (256 * 2 ^ 20 + 518) * (2 ^ 16 * 2 ^ 28) + 256 * (2 ^ 16 * (2 ^ 16 * 2 ^ 28)) := by gcongr
          _ < 2 ^ 240 := by norm_num
      calc (256 * off + 518) * cumulative (fun i => stageFn k 8 i) q +
            256 * cumulative (fun i => i * stageFn k 8 i) q
          ≤ (256 * off + 518) * (m * 2 ^ 28) + 256 * (m * (m * 2 ^ 28)) := by gcongr
        _ < 2 ^ 240 := hbd
    · exact Nat.two_pow_pos 240
  have hdup := dupPow2_eq r d 240 (by decide) _ hmom_fit
  have hr_ws : 2 ^ r * ws k = 256 := by
    dsimp [r, ws]; rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
  have hi_on_eq : ws k * i_on = 8 * jBase k - JStart k := by
    dsimp [i_on]; exact Nat.mul_div_cancel' (Nat.dvd_sub (dvd_mul_of_dvd_right (dvd_trans hws256 hjB256) 8) hJS)
  have hfit_dup : Fits 240 (2 ^ (d + r))
      (fun i => if i / 2 ^ r < m then scalarUpperR (4194304 / 2 ^ k) 256 518 capB 4 4 (8 * jBase k + 256 * (i / 2 ^ r)) else 0) :=
    fun i hi => hmom_fit (i / 2 ^ r) (by rw [pow_add] at hi; exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r)).mpr hi)
  unfold s8Mom; dsimp only
  rw [hmom_pack, hdup, low_lanes 240 (NGrid k) _ (by decide)]
  refine pack_congr 240 (NGrid k) fun i hi => ?_
  rw [lane_shl 240 ((8 * jBase k - JStart k) / ws k) i _ (by decide)]
  have hws_pos : 0 < ws k := by dsimp [ws]; split_ifs <;> decide
  by_cases hion : i_on ≤ i
  · rw [if_pos hion, lane_packed 240 (2 ^ (d + r)) _ hfit_dup (i - i_on)]
    have hdiv_r : (i - i_on) / 2 ^ r = (ws k * (i - i_on)) / 256 := by
      rw [← hr_ws, Nat.mul_comm (2 ^ r) (ws k), Nat.mul_div_mul_left _ _ hws_pos]
    have hdiv_lt : (i - i_on) / 2 ^ r < m := by
      have hi_le : i ≤ NGrid k - 1 := Nat.le_pred_of_lt hi
      have h1 : ws k * (i - i_on) ≤ JEnd k - 8 * jBase k := by
        have hsub : ws k * (i - i_on) + ws k * i_on = ws k * i := by rw [← Nat.mul_add, Nat.sub_add_cancel hion]
        have hm2 : ws k * i ≤ ws k * (NGrid k - 1) := Nat.mul_le_mul_left _ hi_le
        dsimp [JEnd]; omega
      rw [hdiv_r]
      have hje : 8 * jBase k ≤ JEnd k := by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
      have hdiv_sub : (JEnd k - 8 * jBase k) / 256 = JEnd k / 256 - off := by omega
      have hm_sub : m = JEnd k / 256 + 1 - off := by dsimp [m, limStage, stageStride, off]; rfl
      have hoff_je : off ≤ JEnd k / 256 := by
        have h1 := Nat.div_le_div_right (c := 256) hje
        rwa [← hoff8, Nat.mul_div_right _ (by decide : 0 < 256)] at h1
      calc (ws k * (i - i_on)) / 256 ≤ (JEnd k - 8 * jBase k) / 256 := Nat.div_le_div_right h1
        _ = JEnd k / 256 - off := hdiv_sub
        _ < m := by omega
    rw [if_pos (by rw [pow_add]; exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r)).mp (hdiv_lt.trans_le hlim8_d8)),
      if_pos hdiv_lt]
    have hdiv_eq : (8 * jBase k + 256 * ((i - i_on) / 2 ^ r)) / 256 = (JStart k + ws k * i) / 256 := by
      have hj1 : JStart k + ws k * i = 8 * jBase k + ws k * (i - i_on) := by
        have hsub : ws k * (i - i_on) + ws k * i_on = ws k * i := by rw [← Nat.mul_add, Nat.sub_add_cancel hion]
        omega
      rw [hj1, ← hoff8, ← Nat.mul_add, Nat.mul_div_right _ (by decide : 0 < 256),
        Nat.add_div_of_dvd_right (dvd_mul_right 256 off), Nat.mul_div_right _ (by decide : 0 < 256), hdiv_r]
    unfold scalarUpperR; rw [hdiv_eq]
  · rw [if_neg hion]
    have hj_lt : JStart k + ws k * i < 8 * jBase k := by
      have hlt : ws k * i < ws k * i_on := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge hion) hws_pos
      omega
    have hj_div : (JStart k + ws k * i) / 256 < (8 * jBase k) / 256 := by
      have hmul : 256 * ((8 * jBase k) / 256) = 8 * jBase k := Nat.mul_div_cancel' (dvd_mul_of_dvd_right hjB256 8)
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr (by rw [Nat.mul_comm _ 256, hmul]; exact hj_lt)
    symm; unfold scalarUpperR; apply Finset.sum_eq_zero; intro b hb
    rw [hpair_zero b (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hb)) hj_div), mul_zero]


end Ap2PowScalarChain
end
