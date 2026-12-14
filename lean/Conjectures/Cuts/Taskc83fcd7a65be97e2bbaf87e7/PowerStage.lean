import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.PowerSum

/- Adapted from yxydw98, 77918ecd6, Apache-2.0.
Conjectures.Cuts.Task526c9b49614d44d25300ea64, EngineB09–11. -/
namespace QuadAP.Power
open Finset Ap2PowWords Ap2PowMomentLaw Ap2PowDilate Ap2PowIntPoly Ap2PowGroupFFT
open Ap2PowSignedOps Ap2PowCoordTransform Ap2PowHistBank Ap2PowScalarChain Ap2PowCoordEngine
open Ap2PowLogShort Ap2PowAtomTuples Ap2PowBinTransfer Ap2PowCoarsePair Ap2PowEdges Ap2PowShortInt Ap2PowResolvedCoarse Ap2PowBoxes
open Ap2PowMomentEngine (combineStageMoms0 combineStageMomsPos encChannelPair encChannelPairOfPairs_eq extractWin44to30 lowSumsRange44to30 mem7_props stageA)

variable (seg : Fin 2)

/- The certificate may evaluate individual columns of the signed transform, split the two
endpoints for a long column, or evaluate both together. -/

private theorem stage_entry_bound28_single {k σ t p u : ℕ} (hk : k ≤ 4) (ht : t ≤ k)
    (hp : p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ)) (hu : u < coordDim t)
    (h28 : ∀ m < limS k p, stageFn k p m < 2 ^ 28) :
    ∀ m < nOutStage k p * KStage k p,
      (truncFnZ (limS k p) (fwdBlock k σ t (resStageFn k p) u) m + 2 ^ 29).toNat < 2 ^ 30 := fun m _ => by
  have hge1 : 1 ≤ p := (mem7_props hk hp).1
  have hle7 : p ≤ 7 := (mem7_props hk hp).2.1
  have hb := stage_entry_lt28 hk hge1 hle7 ht h28 u hu (limS k p) m le_rfl (σ := σ)
  obtain ⟨hlB, huB⟩ := abs_lt.mp hb
  have hnn : (0 : ℤ) ≤ truncFnZ (limS k p) (fwdBlock k σ t (resStageFn k p) u) m + 2 ^ 29 := by
    linarith [hlB, show (2 : ℤ) ^ 28 ≤ 2 ^ 29 by norm_num]
  have hlt30 : truncFnZ (limS k p) (fwdBlock k σ t (resStageFn k p) u) m + 2 ^ 29 < ((2 ^ 30 : ℕ) : ℤ) := by
    linarith [huB, show (2 : ℤ) ^ 28 + 2 ^ 29 < ((2 ^ 30 : ℕ) : ℤ) by norm_num]
  rw [← Int.ofNat_lt, Int.toNat_of_nonneg hnn]
  exact hlt30

set_option maxHeartbeats 8000000 in
theorem stageMom0_sound {k σ p : ℕ} (hk : k ≤ 4) (hp : p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ))
    {xs : List ℕ} (hxs : BlockStage0 k σ p xs)
    (h28 : ∀ m < limS k p, stageFn k p m < 2 ^ 28) :
    StageMom0Sound seg k σ p (stageMom0 seg k p xs) := by
  have hg_fit : ∀ m < nOutStage k p * KStage k p,
      (truncFnZ (limS k p) (fwdBlock k σ 0 (resStageFn k p) 0) m + 2 ^ 29).toNat < 2 ^ 30 :=
    stage_entry_bound28_single hk (Nat.zero_le k) hp (by decide : 0 < coordDim 0) h28 (σ := σ)
  have hchunks : ∀ c < nOutStage k p, xs.getD c 0 = packed 44 (KStage k p) (fun r =>
      (truncFnZ (limS k p) (fwdBlock k σ 0 (resStageFn k p) 0) (c * KStage k p + r) + 2 ^ 29).toNat +
        (2 ^ 43 - 2 ^ 29)) := by
    intro c hc
    have hc44 := hxs.2 c hc
    unfold encZ at hc44
    rw [hc44]
    refine pack_congr 44 (KStage k p) fun r _ => ?_
    have hge1 : 1 ≤ p := (mem7_props hk hp).1
    have hle7 : p ≤ 7 := (mem7_props hk hp).2.1
    have hb := stage_entry_lt28 hk hge1 hle7 (Nat.zero_le k) h28 0 (by decide) (limS k p) (c * KStage k p + r) le_rfl (σ := σ)
    obtain ⟨hlB, _⟩ := abs_lt.mp hb
    have hnn29 : (0 : ℤ) ≤ truncFnZ (limS k p) (fwdBlock k σ 0 (resStageFn k p) 0) (c * KStage k p + r) + 2 ^ 29 := by
      linarith [hlB, show (2 : ℤ) ^ 28 ≤ 2 ^ 29 by norm_num]
    have hnn43 : (0 : ℤ) ≤ truncFnZ (limS k p) (fwdBlock k σ 0 (resStageFn k p) 0) (c * KStage k p + r) + 2 ^ 43 := by
      linarith [hlB, show (2 : ℤ) ^ 28 ≤ 2 ^ 43 by norm_num]
    rw [show (2 : ℤ) ^ (44 - 1) = 2 ^ 43 by norm_num, ← Int.ofNat_inj,
      Int.toNat_of_nonneg hnn43, Nat.cast_add, Int.toNat_of_nonneg hnn29]
    have hd : ((2 ^ 43 - 2 ^ 29 : ℕ) : ℤ) = (2 : ℤ) ^ 43 - 2 ^ 29 := by norm_num
    rw [hd]; ring
  unfold StageMom0Sound stageMom0
  rw [evalStageMom44Pair_eq seg hk hp hg_fit hchunks,
    evalStageMom44_eq seg hk hp false hg_fit hchunks,
    evalStageMom44_eq seg hk hp true hg_fit hchunks]

set_option maxHeartbeats 8000000 in
theorem stageMomPos_sound {k σ t p : ℕ} (hk : k ≤ 4) (ht1 : 1 ≤ t) (ht : t ≤ k)
    (hp : p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ))
    {xs : List (List ℕ)} (hxs : BlockStagePos k σ t p xs)
    (h28 : ∀ m < limS k p, stageFn k p m < 2 ^ 28) :
    StageMomPosSound seg k σ t p (stageMomPos seg k t p xs) := by
  have hdim_t : coordDim t = 2 ^ (t - 1) := by
    obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    simp [coordDim]
  refine ⟨by simp [stageMomPos], fun u hu => ?_⟩
  have hu_dim : u < coordDim t := hdim_t ▸ hu
  have hg_fit : ∀ m < nOutStage k p * KStage k p,
      (truncFnZ (limS k p) (fwdBlock k σ t (resStageFn k p) u) m + 2 ^ 29).toNat < 2 ^ 30 :=
    stage_entry_bound28_single hk (by omega) hp hu_dim h28 (σ := σ)
  have hchunks : ∀ c < nOutStage k p, (xs.map fun row => row.getD u 0).getD c 0 = packed 44 (KStage k p) (fun r =>
      (truncFnZ (limS k p) (fwdBlock k σ t (resStageFn k p) u) (c * KStage k p + r) + 2 ^ 29).toNat +
        (2 ^ 43 - 2 ^ 29)) := by
    intro c hc
    have hcl : c < xs.length := hxs.1.symm ▸ hc
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hcl, Option.map_some, Option.getD_some]
    have henc := ((hxs.2 c hc).2 u hu_dim).2
    have henc' : (xs[c]'hcl).getD u 0 = encZ 44 (KStage k p)
        (fun i => truncFnZ (limS k p) (fwdBlock k σ t (resStageFn k p) u) (c * KStage k p + i)) := by
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcl, Option.getD_some] using henc
    rw [henc']
    unfold encZ
    refine pack_congr 44 (KStage k p) fun r _ => ?_
    have hge1 : 1 ≤ p := (mem7_props hk hp).1
    have hle7 : p ≤ 7 := (mem7_props hk hp).2.1
    have hb := stage_entry_lt28 hk hge1 hle7 (by omega) h28 u hu_dim (limS k p) (c * KStage k p + r) le_rfl (σ := σ)
    obtain ⟨hlB, _⟩ := abs_lt.mp hb
    have hnn29 : (0 : ℤ) ≤ truncFnZ (limS k p) (fwdBlock k σ t (resStageFn k p) u) (c * KStage k p + r) + 2 ^ 29 := by
      linarith [hlB, show (2 : ℤ) ^ 28 ≤ 2 ^ 29 by norm_num]
    have hnn43 : (0 : ℤ) ≤ truncFnZ (limS k p) (fwdBlock k σ t (resStageFn k p) u) (c * KStage k p + r) + 2 ^ 43 := by
      linarith [hlB, show (2 : ℤ) ^ 28 ≤ 2 ^ 43 by norm_num]
    rw [show (2 : ℤ) ^ (44 - 1) = 2 ^ 43 by norm_num, ← Int.ofNat_inj,
      Int.toNat_of_nonneg hnn43, Nat.cast_add, Int.toNat_of_nonneg hnn29]
    have hd : ((2 ^ 43 - 2 ^ 29 : ℕ) : ℤ) = (2 : ℤ) ^ 43 - 2 ^ 29 := by norm_num
    rw [hd]; ring
  unfold stageMomPos
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu, Option.map_some, Option.getD_some,
    evalStageMom44Pair_eq seg hk hp hg_fit hchunks,
    evalStageMom44_eq seg hk hp false hg_fit hchunks,
    evalStageMom44_eq seg hk hp true hg_fit hchunks]

set_option maxHeartbeats 8000000 in
theorem combineStageMoms0_sound {k σ : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    {m1 m2 m3 m4 m5 m6 m7 : ℕ × ℕ}
    (hm1 : StageMom0Sound seg k σ 1 m1) (hm2 : StageMom0Sound seg k σ 2 m2)
    (hm3 : StageMom0Sound seg k σ 3 m3) (hm4 : StageMom0Sound seg k σ 4 m4)
    (hm5 : StageMom0Sound seg k σ 5 m5) (hm6 : StageMom0Sound seg k σ 6 m6)
    (hm7 : StageMom0Sound seg k σ 7 m7)
    (hlt28 : ∀ p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ m < limS k p, stageFn k p m < 2 ^ 28) :
    PairSoundAt seg k σ 0 [combineStageMoms0 (mkBiasPack seg k) m1 m2 m3 m4 m5 m6 m7] := by
  let getM : ℕ → Bool → ℕ := fun p isHi =>
    packed 240 (QuadAP.NGrid k seg) (fun i =>
      ∑ r ∈ range (stageLim seg k p isHi i), (stageA k p isHi + stageStride p * r) *
        (truncFnZ (limS k p) (fwdBlock k σ 0 (resStageFn k p) 0) r + 2 ^ 29).toNat)
  have hbp_eq : combineStageMoms0 (mkBiasPack seg k) m1 m2 m3 m4 m5 m6 m7 = encChannelPair (mkBiasPack seg k) getM := by
    unfold combineStageMoms0
    refine encChannelPairOfPairs_eq _ _ _ fun p hp => ?_
    rcases Finset.mem_insert.mp hp with rfl | h
    · exact hm1
    · rcases Finset.mem_insert.mp h with rfl | h
      · exact hm2
      · rcases Finset.mem_insert.mp h with rfl | h
        · exact hm3
        · rcases Finset.mem_insert.mp h with rfl | h
          · exact hm4
          · rcases Finset.mem_insert.mp h with rfl | h
            · exact hm5
            · rcases Finset.mem_insert.mp h with rfl | h
              · exact hm6
              · rcases Finset.mem_singleton.mp h with rfl; exact hm7
  have hpair := encChannelPair_eq seg (k := k) (σ := σ) (t := 0) (u := 0) hk (Nat.zero_le k) (by decide)
    hSupp getM (fun _ _ _ => rfl) hlt28
  have hdim0 : coordDim 0 = 1 := by simp [coordDim]
  have hin := short1to7_fwd_in seg (k := k) (σ := σ) (t := 0) hk (Nat.zero_le k) hSupp hlt28 (u := 0) (by decide)
  constructor <;> refine ⟨by simp [hdim0], fun u hu => ?_⟩
  · have hu0 : u = 0 := by omega
    subst hu0
    refine ⟨hin.1, ?_⟩
    simp only [List.map_cons, List.map_nil, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
    rw [hbp_eq, congrArg Prod.fst hpair, encZ, encZ]
    exact pack_congr 240 (QuadAP.NGrid k seg) fun i hi => by rw [(fwd_col_congr seg hi).1]
  · have hu0 : u = 0 := by omega
    subst hu0
    refine ⟨hin.2, ?_⟩
    simp only [List.map_cons, List.map_nil, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
    rw [hbp_eq, congrArg Prod.snd hpair, encZ, encZ]
    exact pack_congr 240 (QuadAP.NGrid k seg) fun i hi => by rw [(fwd_col_congr seg hi).2]

set_option maxHeartbeats 8000000 in
theorem combineStageMomsPos_sound {k σ t : ℕ} (hk : k ≤ 4) (ht1 : 1 ≤ t) (ht : t ≤ k)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    {m1 m2 m3 m4 m5 m6 m7 : List (ℕ × ℕ)}
    (hm1 : StageMomPosSound seg k σ t 1 m1) (hm2 : StageMomPosSound seg k σ t 2 m2)
    (hm3 : StageMomPosSound seg k σ t 3 m3) (hm4 : StageMomPosSound seg k σ t 4 m4)
    (hm5 : StageMomPosSound seg k σ t 5 m5) (hm6 : StageMomPosSound seg k σ t 6 m6)
    (hm7 : StageMomPosSound seg k σ t 7 m7)
    (hlt28 : ∀ p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∀ m < limS k p, stageFn k p m < 2 ^ 28) :
    PairSoundAt seg k σ t (combineStageMomsPos t (mkBiasPack seg k) m1 m2 m3 m4 m5 m6 m7) := by
  have hdim_t : coordDim t = 2 ^ (t - 1) := by
    obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    simp [coordDim]
  let getM : ℕ → ℕ → Bool → ℕ := fun u p isHi =>
    packed 240 (QuadAP.NGrid k seg) (fun i =>
      ∑ r ∈ range (stageLim seg k p isHi i), (stageA k p isHi + stageStride p * r) *
        (truncFnZ (limS k p) (fwdBlock k σ t (resStageFn k p) u) r + 2 ^ 29).toNat)
  have hbp_pos : ∀ u < 2 ^ (t - 1),
      combineStageMoms0 (mkBiasPack seg k) (m1.getD u (0, 0)) (m2.getD u (0, 0)) (m3.getD u (0, 0))
        (m4.getD u (0, 0)) (m5.getD u (0, 0)) (m6.getD u (0, 0)) (m7.getD u (0, 0)) =
      encChannelPair (mkBiasPack seg k) (getM u) := fun u hu => by
    unfold combineStageMoms0
    refine encChannelPairOfPairs_eq _ _ _ fun p hp => ?_
    rcases Finset.mem_insert.mp hp with rfl | h
    · exact hm1.2 u hu
    · rcases Finset.mem_insert.mp h with rfl | h
      · exact hm2.2 u hu
      · rcases Finset.mem_insert.mp h with rfl | h
        · exact hm3.2 u hu
        · rcases Finset.mem_insert.mp h with rfl | h
          · exact hm4.2 u hu
          · rcases Finset.mem_insert.mp h with rfl | h
            · exact hm5.2 u hu
            · rcases Finset.mem_insert.mp h with rfl | h
              · exact hm6.2 u hu
              · rcases Finset.mem_singleton.mp h with rfl; exact hm7.2 u hu
  constructor <;> refine ⟨by simp [combineStageMomsPos, hdim_t], fun u hu => ?_⟩
  · have hu' : u < 2 ^ (t - 1) := hdim_t ▸ hu
    refine ⟨(short1to7_fwd_in seg hk ht hSupp hlt28 hu).1, ?_⟩
    simp only [combineStageMomsPos, List.map_map, Function.comp_def]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu', Option.map_some, Option.getD_some]
    have hpt := encChannelPair_eq seg (k := k) (σ := σ) (t := t) (u := u) hk ht hu hSupp (getM u)
      (fun _ _ _ => rfl) hlt28
    rw [hbp_pos u hu', congrArg Prod.fst hpt, encZ, encZ]
    exact pack_congr 240 (QuadAP.NGrid k seg) fun i hi => by rw [(fwd_col_congr seg hi).1]
  · have hu' : u < 2 ^ (t - 1) := hdim_t ▸ hu
    refine ⟨(short1to7_fwd_in seg hk ht hSupp hlt28 hu).2, ?_⟩
    simp only [combineStageMomsPos, List.map_map, Function.comp_def]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu', Option.map_some, Option.getD_some]
    have hpt := encChannelPair_eq seg (k := k) (σ := σ) (t := t) (u := u) hk ht hu hSupp (getM u)
      (fun _ _ _ => rfl) hlt28
    rw [hbp_pos u hu', congrArg Prod.snd hpt, encZ, encZ]
    exact pack_congr 240 (QuadAP.NGrid k seg) fun i hi => by rw [(fwd_col_congr seg hi).2]

set_option maxHeartbeats 8000000 in
theorem stageMomPosCh_sound {k σ t p u : ℕ} (hk : k ≤ 4) (ht1 : 1 ≤ t) (ht : t ≤ k)
    (hp : p ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ)) (hu : u < 2 ^ (t - 1))
    {xs : List (List ℕ)} (hxs : BlockStagePos k σ t p xs)
    (h28 : ∀ m < limS k p, stageFn k p m < 2 ^ 28) :
    StageMomPosChSound seg k σ t p u (stageMomPosCh seg k p u xs) := by
  have hs := stageMomPos_sound seg hk ht1 ht hp hxs h28
  have h := hs.2 u hu
  unfold stageMomPos at h
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu, Option.map_some, Option.getD_some] at h
  exact h



set_option maxHeartbeats 8000000 in
theorem evalStageMom44SideSplit_pair_pre_eq {k p : ℕ} (hp1 : p ≠ 1) {chunks : List ℕ}
    {low : ℕ × ℕ} {winU : ℕ}
    (hlow : low = lowSumsRange44to30 (KStage k p) (stageW0 seg k p false) chunks)
    (hwin : winU = extractWin44to30 (dChunk k p) (KStage k p) (stageW0 seg k p false) (evalStageMom44PairSplitLen seg k p) chunks) :
    (evalStageMom44SideSplit seg k p false low.1 low.2 winU,
     evalStageMom44SideSplit seg k p true low.1 low.2 winU) =
      evalStageMom44Pair seg k p chunks := by
  unfold evalStageMom44SideSplit evalStageMom44Pair
  dsimp only
  rw [ite_eq_right hp1, hlow]
  by_cases hmod : QuadAP.ws k seg % stageStride p = 0
  · have hlen : evalStageMom44PairSplitLen seg k p =
        (stageW0 seg k p true - stageW0 seg k p false) + (QuadAP.ws k seg / stageStride p) * (QuadAP.NGrid k seg - 1) := by
      unfold evalStageMom44PairSplitLen; dsimp only; rw [ite_eq_left hmod]
    rw [hlen] at hwin
    rw [ite_eq_left hmod]
    simp only [hmod, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true, hwin]
  · have hlen : evalStageMom44PairSplitLen seg k p =
        max (((stageBase seg k p false % stageStride p) / QuadAP.ws k seg + QuadAP.NGrid k seg - 1) /
              (2 ^ (Nat.log2 (stageStride p / QuadAP.ws k seg))))
          ((stageW0 seg k p true - stageW0 seg k p false) +
            ((stageBase seg k p true % stageStride p) / QuadAP.ws k seg + QuadAP.NGrid k seg - 1) /
              (2 ^ (Nat.log2 (stageStride p / QuadAP.ws k seg)))) := by
      unfold evalStageMom44PairSplitLen; dsimp only; rw [ite_eq_right hmod]
    rw [hlen] at hwin
    rw [ite_eq_right hmod]
    simp only [hmod, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true, hwin]

end QuadAP.Power
