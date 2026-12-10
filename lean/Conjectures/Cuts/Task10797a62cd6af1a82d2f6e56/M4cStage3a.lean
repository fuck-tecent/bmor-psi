import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M4cStage3aP1

noncomputable section
namespace Bmor10797aEngine

open Finset Bmor10797aCore.Edges Bmor10797aCore.Density Bmor10797aCore.SparsePeriod
open Bmor10797aCore.SparseScan Bmor10797aCore.EndpointRank Bmor10797aCore.LogShort
open Bmor10797aCore.AtomTuples Bmor10797aCore.BinTransfer Bmor10797aCore.ShortMass
open Bmor10797aCore.Stage3Bridge Bmor10797aCore.WheelSheets Bmor10797aCore.Stage1Bridge
open Bmor10797aCore.RegState Bmor10797aCore.IntegerNode Bmor10797aCore.Grid
open Bmor10797aCore.Boxes Bmor10797aConv Bmor10797aCore.FastMu Bmor10797aCore.Center
open Bmor10797aCore.SharpLong Bmor10797aCore.WheelCert Bmor10797aCore


theorem buildRefTreeStride_sound {stride3 M0v bLog wd D q phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch nSteps : ℕ}
    (hM : 0 < M0v) (hbM : M0v ≤ bLog) (hwd : 0 < wd) (hW : wheel ∣ W) (hq : 0 < q) (hphi : phiQ = q.totient)
    (hdDen : dDen = 420 * M0v * F * wd) (hfWd : fWd = F * wd)
    (hc1 : c420phi = 420 * phiWheel) (hc2 : c420FphiB = 420 * F * phiWheel * B0)
    (hdMax_lt : dMaxBatch < 9409)
    (hwb_lt : winBase < 2 ^ 22) (hwinLen_ub : 8 + nSteps * (3 * stride3) < 2 ^ 19) (hM_wb : M0v ≤ winBase)
    (hS : 0 < stride3) (hS_le : 3 * stride3 ≤ jMin) (hjMin : jMin = winBase + 8) (hjMax : jMax = jMin + nSteps * (3 * stride3))
    (hjLt : jMin < jMax)
    (unit : ℕ × ℕ) (hu : Covers M0v 1 unit) (seed : ℕ → ℕ × ℕ)
    (esMod dLogList : List ℕ)
    (hesLen : esMod.length = nSteps + 3)
    (hesGet : ∀ i < nSteps + 3, esMod.getD i 0 = fastEdge unit seed (jMin - 3 * stride3 + i * (3 * stride3)))
    (hdLen : dLogList.length = dMaxBatch + 1)
    (hdGet : ∀ d, 37 ≤ d → d ≤ dMaxBatch → dLogList.getD d 0 = logBin M0v d) :
    ∀ fuel t0 cnt es dCur dLogs rCur,
      cnt ≤ 2 ^ fuel →
      t0 + cnt ≤ nSteps + 1 →
      es = esMod.drop t0 →
      dLogs = dLogList.drop (dCur + 1) →
      rCur.Inv c420FphiB (bLog - M0v) →
      Reg.Correct M0v W dCur rCur.toReg →
      dCur ≤ dMaxBatch →
      (buildRefTreeStride stride3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch
        (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) fuel t0 cnt es dCur dLogs rCur).ok = true →
      ∃ loFn hiDiffFn : ℕ → ℕ,
        let st := buildRefTreeStride stride3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch
          (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) fuel t0 cnt es dCur dLogs rCur
        (∀ t < cnt, loFn t < 2 ^ 72 ∧ (2 ^ 73 - hiDiffFn t) < 2 ^ 72 ∧ hiDiffFn t + (2 ^ 73 - hiDiffFn t) = 2 ^ 73 ∧
          loFn t < 2 ^ 81 ∧ hiDiffFn t < 2 ^ 81) ∧
        st.loW = word (2 ^ (81 * stride3)) cnt loFn ∧
        st.hiDiffW = word (2 ^ (81 * stride3)) cnt hiDiffFn ∧
        st.es = esMod.drop (t0 + cnt) ∧
        st.dLogs = dLogList.drop (st.dCur + 1) ∧
        st.rCur.Inv c420FphiB (bLog - M0v) ∧
        Reg.Correct M0v W st.dCur st.rCur.toReg ∧
        st.dCur ≤ dMaxBatch ∧
        (∀ t < cnt,
          let S := 3 * stride3
          let idx := t0 + t
          let j := jMin + idx * S
          let xPrev := fastEdge unit seed (j - S)
          let x := fastEdge unit seed j
          let xNext := fastEdge unit seed (j + S)
          let u := 8 + idx * S
          let lv : ℕ := loFn t
          let hv : ℕ := 2 ^ 73 - hiDiffFn t
          let biasLo : ℕ := B_ref + B_winLo winBase u
          let biasHi : ℕ := B_ref + B_winHi winBase u
          100000 ≤ x ∧ x ≤ 1200000000000 ∧ 100000 ≤ xNext ∧ xPrev ≤ x ∧ x ≤ xNext ∧
          (j = jMin → x ≤ 10000000000) ∧
          (j = jMax → hiBound ≤ x) ∧
          ∃ rNode : Reg, Reg.Correct M0v W (x / B0) rNode ∧
            nodeCheckRStride S M0v B0 bLog wd D q resv xPrev x xNext j rNode
              ((lv : ℤ) - (biasLo : ℤ) + (bias : ℤ)).toNat ((hv : ℤ) - (biasHi : ℤ) + (bias : ℤ)).toNat = true) := by
  intro fuel
  induction fuel with
  | zero =>
    intro t0 cnt es dCur dLogs rCur hpow htc hes hdl hinv hcor hcur hok
    rw [buildRefTreeStride_zero] at hok ⊢
    by_cases h0 : cnt = 0
    · subst h0
      simp only [Nat.beq_refl, ↓reduceIte] at ⊢
      refine ⟨fun _ => 0, fun _ => 0, fun t ht => by omega,
        by simp [word], by simp [word], by simpa using hes, hdl, hinv, hcor, hcur, fun t ht => by omega⟩
    · have h1 : cnt = 1 := by simp at hpow; omega
      subst h1
      have hbf : Nat.beq 1 0 = false := by decide
      rw [hbf] at hok ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
      have hs := leafStrideNode_sound hM hbM hwd hW hq hphi hdDen hfWd hc1 hc2 hdMax_lt hwb_lt hwinLen_ub hM_wb
        hS hS_le hjMin hjMax hjLt unit hu seed esMod dLogList hesLen hesGet hdLen hdGet t0 (by omega)
        es dCur dLogs rCur hes hdl hinv hcor hcur hok
      set st := leafStrideNode stride3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch
        (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) t0 es dCur dLogs rCur
      rcases hs with ⟨hs1, hs2, hs3, hs4, hs5, hes', hdl', hinv', hcor', hcur', h100k, hx12, hxn, hxp, hxn', hjmin, hjmax, hrcor, hchk⟩
      refine ⟨fun _ => st.loW, fun _ => st.hiDiffW, fun t ht => ⟨hs1, hs2, hs3, hs4, hs5⟩,
        by simp [word], by simp [word], hes', hdl', hinv', hcor', hcur', fun t ht => ?_⟩
      have ht0' : t = 0 := by omega
      subst ht0'
      simpa using And.intro h100k (And.intro hx12 (And.intro hxn (And.intro hxp (And.intro hxn'
        (And.intro hjmin (And.intro hjmax ⟨st.rCur.toReg, hrcor, hchk⟩))))))
  | succ fuel ih =>
    intro t0 cnt es dCur dLogs rCur hpow htc hes hdl hinv hcor hcur hok
    rw [buildRefTreeStride_succ] at hok ⊢
    dsimp only at hok ⊢
    by_cases hle1 : cnt ≤ 1
    · have hble : Nat.ble cnt 1 = true := Nat.ble_eq.mpr hle1
      rw [hble] at hok ⊢
      simp only [↓reduceIte] at hok ⊢
      by_cases h0 : cnt = 0
      · subst h0
        simp only [Nat.beq_refl, ↓reduceIte] at ⊢
        refine ⟨fun _ => 0, fun _ => 0, fun t ht => by omega,
          by simp [word], by simp [word], by simpa using hes, hdl, hinv, hcor, hcur, fun t ht => by omega⟩
      · have h1 : cnt = 1 := by omega
        subst h1
        have hbf : Nat.beq 1 0 = false := by decide
        rw [hbf] at hok ⊢
        simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
        have hs := leafStrideNode_sound hM hbM hwd hW hq hphi hdDen hfWd hc1 hc2 hdMax_lt hwb_lt hwinLen_ub hM_wb
          hS hS_le hjMin hjMax hjLt unit hu seed esMod dLogList hesLen hesGet hdLen hdGet t0 (by omega)
          es dCur dLogs rCur hes hdl hinv hcor hcur hok
        set st := leafStrideNode stride3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch
          (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) t0 es dCur dLogs rCur
        rcases hs with ⟨hs1, hs2, hs3, hs4, hs5, hes', hdl', hinv', hcor', hcur', h100k, hx12, hxn, hxp, hxn', hjmin, hjmax, hrcor, hchk⟩
        refine ⟨fun _ => st.loW, fun _ => st.hiDiffW, fun t ht => ⟨hs1, hs2, hs3, hs4, hs5⟩,
          by simp [word], by simp [word], hes', hdl', hinv', hcor', hcur', fun t ht => ?_⟩
        have ht0' : t = 0 := by omega
        subst ht0'
        simpa using And.intro h100k (And.intro hx12 (And.intro hxn (And.intro hxp (And.intro hxn'
          (And.intro hjmin (And.intro hjmax ⟨st.rCur.toReg, hrcor, hchk⟩))))))
    · have hble : Nat.ble cnt 1 = false := by rw [Bool.eq_false_iff]; intro h; exact hle1 (Nat.ble_eq.mp h)
      rw [hble] at hok ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
      set nL := Nat.div cnt 2
      set nR := Nat.sub cnt nL
      have hnL_eq : nL = cnt / 2 := rfl
      have hnR_eq : nR = cnt - cnt / 2 := rfl
      have hnL_pow : nL ≤ 2 ^ fuel := by rw [hnL_eq]; rw [Nat.pow_succ'] at hpow; omega
      have hnR_pow : nR ≤ 2 ^ fuel := by rw [hnR_eq]; rw [Nat.pow_succ'] at hpow; omega
      have hnLR : nL + nR = cnt := by rw [hnL_eq, hnR_eq]; omega
      rcases hstL : buildRefTreeStride stride3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch
          (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) fuel t0 nL es dCur dLogs rCur with
        ⟨okL, loL_v, hiL_v, esL_v, dL_v, dlL_v, rL_v⟩
      simp only [hstL] at hok ⊢
      have hLok : okL = true := by cases okL <;> simp at hok ⊢
      subst hLok
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      obtain ⟨lL, hL, hbL, hwLoL, hwHiL, hesL, hdlL, hinvL, hcorL, hcurL, hnodesL⟩ :=
        ih t0 nL es dCur dLogs rCur hnL_pow (by omega) hes hdl hinv hcor hcur (by rw [hstL])
      simp only [hstL] at hwLoL hwHiL hesL hdlL hinvL hcorL hcurL hnodesL
      have hadd_t0 : Nat.add t0 nL = t0 + nL := rfl
      simp only [hadd_t0] at hok ⊢
      rcases hstR : buildRefTreeStride stride3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB W resv winBase jMin jMax hiBound dMaxBatch
          (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) fuel (t0 + nL) nR esL_v dL_v dlL_v rL_v with
        ⟨okR, loR_v, hiR_v, esR_v, dR_v, dlR_v, rR_v⟩
      simp only [hstR] at hok ⊢
      have hRok : okR = true := by cases okR <;> simp at hok ⊢
      subst hRok
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, fBeq_eq, beq_merge_add_3a] at ⊢
      obtain ⟨lR, hR, hbR, hwLoR, hwHiR, hesR, hdlR, hinvR, hcorR, hcurR, hnodesR⟩ :=
        ih (t0 + nL) nR esL_v dL_v dlL_v rL_v hnR_pow (by omega) hesL hdlL hinvL hcorL hcurL (by rw [hstR])
      simp only [hstR] at hwLoR hwHiR hesR hdlR hinvR hcorR hcurR hnodesR
      let fnMerge (fL fR : ℕ → ℕ) : ℕ → ℕ := fun t => if t < nL then fL t else fR (t - nL)
      have hmerge_w (sL sR : ℕ) (fL fR : ℕ → ℕ)
          (hL' : sL = word (2 ^ (81 * stride3)) nL fL) (hR' : sR = word (2 ^ (81 * stride3)) nR fR) :
          Nat.add sL (Nat.shiftLeft sR (Nat.mul (Nat.mul 81 stride3) nL)) =
            word (2 ^ (81 * stride3)) cnt (fnMerge fL fR) := by
        change sL + (sR <<< (81 * stride3 * nL)) = _
        rw [← hnLR, ← word_merge_stride stride3 nL nR (fnMerge fL fR), hL', hR']
        congr 1
        · apply word_congr; intro t ht; dsimp [fnMerge]; rw [ite_eq_left ht]
        · refine congrArg (fun x => x <<< (81 * stride3 * nL)) ?_
          apply word_congr; intro t _; dsimp [fnMerge]; rw [ite_eq_right (by omega), show nL + t - nL = t by omega]
      refine ⟨fnMerge lL lR, fnMerge hL hR, fun t ht => ?_,
        hmerge_w _ _ _ _ hwLoL hwLoR, hmerge_w _ _ _ _ hwHiL hwHiR,
        by rw [← hnLR, ← Nat.add_assoc]; exact hesR, hdlR, hinvR, hcorR, hcurR, fun t ht => ?_⟩
      · dsimp [fnMerge]; by_cases htL : t < nL
        · simp [htL]; exact hbL t htL
        · simp [htL]; exact hbR (t - nL) (by omega)
      · by_cases htL : t < nL
        · simpa [fnMerge, htL] using hnodesL t htL
        · have hidx : t0 + nL + (t - nL) = t0 + t := by omega
          simpa [fnMerge, htL, hidx] using hnodesR (t - nL) (by omega)


def embedLo (stride3 nNodes : ℕ) (f : ℕ → ℕ) (m : ℕ) : ℕ :=
  if 2 ≤ m ∧ (m - 2) % stride3 = 0 ∧ (m - 2) / stride3 < nNodes then f ((m - 2) / stride3) else 0


def embedHi (stride3 nNodes : ℕ) (g : ℕ → ℕ) (m : ℕ) : ℕ :=
  if 2 ≤ m ∧ (m - 2) % stride3 = 0 ∧ (m - 2) / stride3 < nNodes then g ((m - 2) / stride3) else 2 ^ 73


theorem word_stride_embed (stride3 nNodes mBlk : ℕ) (hS : 0 < stride3) (hn : 0 < nNodes)
    (hfit : 2 + (nNodes - 1) * stride3 < mBlk) (f : ℕ → ℕ) (hf : ∀ t < nNodes, f t < 2 ^ 81) :
    Nat.shiftLeft (word (2 ^ (81 * stride3)) nNodes f) 162 = word (2 ^ 81) mBlk (embedLo stride3 nNodes f) := by
  change (word (2 ^ (81 * stride3)) nNodes f) <<< 162 = _
  rw [Nat.shiftLeft_eq]
  unfold word
  rw [Finset.sum_mul]
  have hzero_filter : (∑ m ∈ Finset.range mBlk, embedLo stride3 nNodes f m * (2 ^ 81) ^ m) =
      ∑ m ∈ (Finset.range mBlk).filter (fun m => 2 ≤ m ∧ (m - 2) % stride3 = 0 ∧ (m - 2) / stride3 < nNodes),
        f ((m - 2) / stride3) * (2 ^ 81) ^ m := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range mBlk)
      (fun m => 2 ≤ m ∧ (m - 2) % stride3 = 0 ∧ (m - 2) / stride3 < nNodes)]
    have h2 : ∑ m ∈ (Finset.range mBlk).filter (fun m => ¬ (2 ≤ m ∧ (m - 2) % stride3 = 0 ∧ (m - 2) / stride3 < nNodes)),
        embedLo stride3 nNodes f m * (2 ^ 81) ^ m = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      have hnot := (Finset.mem_filter.mp hm).2
      simp [embedLo, hnot]
    rw [h2, add_zero]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hok := (Finset.mem_filter.mp hm).2
    simp [embedLo, hok]
  rw [hzero_filter]
  refine Finset.sum_bij (fun t _ => 2 + t * stride3) ?_ ?_ ?_ ?_
  · intro t ht
    have ht' := Finset.mem_range.mp ht
    have hlt : 2 + t * stride3 < mBlk := by
      have : t * stride3 ≤ (nNodes - 1) * stride3 := Nat.mul_le_mul_right _ (by omega)
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, by omega, by simp, ?_⟩
    simpa [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hS] using ht'
  · intro a _ b _ hab
    have : a * stride3 = b * stride3 := by omega
    exact Nat.eq_of_mul_eq_mul_right hS this
  · intro m hm
    rcases Finset.mem_filter.mp hm with ⟨_, h2, hmod, hdiv⟩
    refine ⟨(m - 2) / stride3, Finset.mem_range.mpr hdiv, ?_⟩
    have hdm := Nat.div_add_mod (m - 2) stride3
    rw [hmod, add_zero, mul_comm] at hdm
    omega
  · intro t _
    have hexp : (2 ^ (81 * stride3)) ^ t * 2 ^ 162 = (2 ^ 81) ^ (2 + t * stride3) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, show 81 * stride3 * t + 162 = 81 * (2 + t * stride3) by ring]
    rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hS, mul_assoc (f t), hexp]


theorem word_stride_hi_embed (stride3 nNodes mBlk : ℕ) (hS : 0 < stride3) (hn : 0 < nNodes)
    (hfit : 2 + (nNodes - 1) * stride3 < mBlk) (g : ℕ → ℕ) (hg : ∀ t < nNodes, g t ≤ 2 ^ 73) :
    Nat.sub (Nat.mul (fastOnes 81 mBlk) (Nat.shiftLeft 1 73))
      (Nat.shiftLeft (word (2 ^ (81 * stride3)) nNodes (fun t => 2 ^ 73 - g t)) 162) =
      word (2 ^ 81) mBlk (embedHi stride3 nNodes g) := by
  have hf : ∀ t < nNodes, 2 ^ 73 - g t < 2 ^ 81 := fun t _ => lt_of_le_of_lt (Nat.sub_le _ _) (by decide)
  rw [word_stride_embed stride3 nNodes mBlk hS hn hfit _ hf]
  have hsum : word (2 ^ 81) mBlk (embedLo stride3 nNodes (fun t => 2 ^ 73 - g t)) +
      word (2 ^ 81) mBlk (embedHi stride3 nNodes g) =
      Nat.mul (fastOnes 81 mBlk) (Nat.shiftLeft 1 73) := by
    unfold word
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ m ∈ Finset.range mBlk,
        embedLo stride3 nNodes (fun t => 2 ^ 73 - g t) m * (2 ^ 81) ^ m +
        embedHi stride3 nNodes g m * (2 ^ 81) ^ m = 2 ^ 73 * (2 ^ 81) ^ m := fun m _ => by
      unfold embedLo embedHi
      split_ifs with h
      · have hle := hg _ h.2.2
        have hsub_add : 2 ^ 73 - g ((m - 2) / stride3) + g ((m - 2) / stride3) = 2 ^ 73 :=
          Nat.sub_add_cancel hle
        rw [← Nat.add_mul, hsub_add]
      · simp
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    have ho : fastOnes 81 mBlk = ∑ m ∈ Finset.range mBlk, (2 ^ 81) ^ m := by
      rw [fastOnes_eq]; unfold word; simp
    rw [← ho, show Nat.mul (fastOnes 81 mBlk) (Nat.shiftLeft 1 73) = fastOnes 81 mBlk * 2 ^ 73 by rfl, mul_comm]
  change (Nat.mul (fastOnes 81 mBlk) (Nat.shiftLeft 1 73)) -
    (word (2 ^ 81) mBlk (embedLo stride3 nNodes (fun t => 2 ^ 73 - g t))) = _
  exact Nat.sub_eq_of_eq_add (hsum.symm.trans (Nat.add_comm _ _))


theorem between_mid_resv_stride {q a M jMin nSteps S resv hiBound : ℕ} {edge : ℕ → ℕ}
    (hq0 : 0 < q) (hM : 0 < M) (hS : 0 < S) (hnSteps : 0 < nSteps)
    (hlow : edge jMin ≤ 10000000000)
    (hhigh : hiBound ≤ edge (jMin + nSteps * S))
    (hx2 : ∀ t ≤ nSteps, 2 ≤ edge (jMin + t * S))
    (hmono : ∀ t < nSteps, edge (jMin + t * S) ≤ edge (jMin + (t + 1) * S))
    (hlog : ∀ t < nSteps, Real.log (edge (jMin + (t + 1) * S) : ℝ) < (((jMin + (t + 1) * S : ℕ) : ℝ) + 1) / M)
    (hnodes : ∀ t ≤ nSteps,
      (t < nSteps → -((M : ℝ) * edge (jMin + t * S) / (840 * (((jMin + (t + 1) * S : ℕ) : ℝ) + 1))) + (resv : ℝ) ≤
        (psi q a (edge (jMin + t * S)) - edge (jMin + t * S) / q.totient) -
        ((edge (jMin + (t + 1) * S) : ℝ) - edge (jMin + t * S)) / q.totient) ∧
      (0 < t → (psi q a (edge (jMin + t * S)) - edge (jMin + t * S) / q.totient) +
        ((edge (jMin + t * S) : ℝ) - edge (jMin + (t - 1) * S)) / q.totient + (resv : ℝ) ≤
        (M : ℝ) * edge (jMin + (t - 1) * S) / (840 * (((jMin + t * S : ℕ) : ℝ) + 1)))) :
    ∀ n : ℕ, 10000000000 < n → n < hiBound →
      |psi q a n - (n : ℝ) / q.totient| + (resv : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) := by
  intro n h1 h2
  have hge : edge jMin ≤ n := le_trans hlow (by omega)
  have hle : n ≤ edge (jMin + nSteps * S) := le_trans h2.le hhigh
  let T := (Finset.range nSteps).filter (fun t => edge (jMin + t * S) ≤ n)
  have hTne : T.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnSteps, by simpa using hge⟩⟩
  let t := T.max' hTne
  have htT : t ∈ T := Finset.max'_mem T hTne
  have ht_lt : t < nSteps := Finset.mem_range.mp (Finset.mem_filter.mp htT).1
  have hn0 : edge (jMin + t * S) ≤ n := (Finset.mem_filter.mp htT).2
  have hn1 : n ≤ edge (jMin + (t + 1) * S) := by
    by_cases hlast : t + 1 = nSteps
    · rw [hlast]; exact hle
    · have hmemR : t + 1 ∈ Finset.range nSteps := Finset.mem_range.mpr (by omega)
      by_contra hgt
      have hmemT : t + 1 ∈ T := Finset.mem_filter.mpr ⟨hmemR, by omega⟩
      have hle_max := Finset.le_max' T (t + 1) hmemT
      omega
  have hx0_2 := hx2 t ht_lt.le
  have h01 := hmono t ht_lt
  have hlogj := hlog t ht_lt
  have hlo := (hnodes t ht_lt.le).1 ht_lt
  have hhi := (hnodes (t + 1) (by omega)).2 (by omega)
  have hsub1 : (jMin + (t + 1) * S - 1 : ℕ) + 2 = (jMin + (t + 1) * S : ℝ) + 1 := by
    have hge1 : 1 ≤ jMin + (t + 1) * S := by nlinarith
    zify [hge1]; ring
  have hj_cast : (((jMin + (t + 1) * S - 1 : ℕ) : ℝ) + 2) = ((jMin + (t + 1) * S : ℕ) : ℝ) + 1 := by
    have hge1 : 1 ≤ jMin + (t + 1) * S := by nlinarith
    exact_mod_cast show (jMin + (t + 1) * S - 1) + 2 = jMin + (t + 1) * S + 1 by omega
  have hhi' : (psi q a (edge (jMin + (t + 1) * S)) - edge (jMin + (t + 1) * S) / q.totient) +
      ((edge (jMin + (t + 1) * S) : ℝ) - edge (jMin + t * S)) / q.totient + (resv : ℝ) ≤
      (M : ℝ) * edge (jMin + t * S) / (840 * (((jMin + (t + 1) * S - 1 : ℕ) : ℝ) + 2)) := by
    rw [hj_cast]
    simpa only [Nat.add_sub_cancel] using hhi
  have hlo' : -((M : ℝ) * edge (jMin + t * S) / (840 * (((jMin + (t + 1) * S - 1 : ℕ) : ℝ) + 2))) + (resv : ℝ) ≤
      (psi q a (edge (jMin + t * S)) - edge (jMin + t * S) / q.totient) -
      ((edge (jMin + (t + 1) * S) : ℝ) - edge (jMin + t * S)) / q.totient := by
    rw [hj_cast]; exact hlo
  have hlog' : Real.log (edge (jMin + (t + 1) * S) : ℝ) < (((jMin + (t + 1) * S - 1 : ℕ) : ℝ) + 2) / M := by
    rw [hj_cast]; exact hlogj
  exact Bmor10797aCore.Grid.interpolate_resv hq0 hM hx0_2 h01 hn0 hn1 hlog' hlo' hhi'


-- ============================================================
-- 6. Hoisted Fast Leaf + Piecewise Decreasing-Stride Zones
-- ============================================================

theorem B_winLo_fast_eq (winBase u wbBA wbBABC : ℕ)
    (h1 : wbBA = Nat.mul winBase B_A) (h2 : wbBABC = Nat.add wbBA B_C) :
    B_winLo winBase u =
      Nat.add (Nat.mul (Nat.add u 1) wbBABC)
        (Nat.shiftLeft (Nat.shiftRight (Nat.mul u (Nat.add u 1)) 1) 29) := by
  have hBA : B_A = 2 ^ 29 := by decide
  have hdiv : (u * (u + 1)) >>> 1 = winSumU u := by
    change (u * (u + 1)) >>> 1 = u * (u + 1) / 2
    rw [Nat.shiftRight_eq_div_pow, pow_one]
  unfold B_winLo
  change (u + 1) * (winBase * B_A + B_C) + winSumU u * B_A =
    (u + 1) * wbBABC + (((u * (u + 1)) >>> 1) <<< 29)
  rw [h2, h1, hdiv, Nat.shiftLeft_eq, ← hBA]; rfl


theorem B_winHi_fast_eq (winBase u wbBA : ℕ) (h1 : wbBA = Nat.mul winBase B_A) :
    B_winHi winBase u =
      Nat.add (Nat.mul (Nat.add u 1) wbBA)
        (Nat.shiftLeft (Nat.shiftRight (Nat.mul u (Nat.add u 1)) 1) 29) := by
  have hBA : B_A = 2 ^ 29 := by decide
  have hdiv : (u * (u + 1)) >>> 1 = winSumU u := by
    change (u * (u + 1)) >>> 1 = u * (u + 1) / 2
    rw [Nat.shiftRight_eq_div_pow, pow_one]
  unfold B_winHi
  change (u + 1) * (winBase * B_A) + winSumU u * B_A =
    (u + 1) * wbBA + (((u * (u + 1)) >>> 1) <<< 29)
  rw [h1, hdiv, Nat.shiftLeft_eq, ← hBA]; rfl


def leafRefHoistStrideFast (S M0v D phiQ dDen fWd c420phi c420fWd dDenPhiM resvPhi c840phi : ℕ)
    (xPrev x xNext j rc invLo invHi t23PosLo t23NegLo t23PosHi t23NegHi biasLo biasHi : ℕ) :
    Bool × ℕ × ℕ :=
  let jM_lo := Nat.sub j M0v
  let jM_hi := Nat.add jM_lo 1
  let c1 := Nat.mul c420phi x
  let pLo := Nat.mul c1 (Nat.mul invLo jM_lo)
  let pHi := Nat.mul c1 (Nat.mul invHi jM_hi)
  let dx := Nat.mul dDen x
  let t4NegLo := Nat.div (Nat.sub (Nat.add dx phiQ) 1) phiQ
  let t4NegHi := Nat.div dx phiQ
  let cbLoPos := Nat.add pLo t23PosLo
  let cbLoNeg := Nat.add t23NegLo t4NegLo
  let cbHiPos := Nat.add pHi t23PosHi
  let cbHiNeg := Nat.add t23NegHi t4NegHi
  let jS1 := Nat.add (Nat.add j S) 1
  let aLo := Nat.mul c840phi jS1
  let bLo := Nat.mul aLo fWd
  let errLo := Nat.mul c420fWd (Nat.mul (Nat.mul rc D) (Nat.add j 1))
  let numLoPos := Nat.add (Nat.mul dDen (Nat.mul (Nat.mul 840 jS1) (Nat.add (Nat.sub xNext x) resvPhi)))
    (Nat.add (Nat.mul aLo (Nat.add cbLoNeg errLo)) (Nat.add (Nat.mul bLo biasLo) (Nat.sub bLo 1)))
  let numLoNeg := Nat.add (Nat.mul dDenPhiM x) (Nat.mul aLo cbLoPos)
  let rLo := Nat.div (Nat.sub numLoPos numLoNeg) bLo
  let aHi := Nat.mul c840phi (Nat.add j 1)
  let bHi := Nat.mul aHi fWd
  let errHi := Nat.mul c420fWd (Nat.mul (Nat.add (Nat.mul rc D) 11) (Nat.add j 1))
  let numHiPos := Nat.add (Nat.mul dDenPhiM xPrev)
    (Nat.add (Nat.mul bHi biasHi) (Nat.mul aHi cbHiNeg))
  let numHiNeg := Nat.add (Nat.mul dDen (Nat.mul (Nat.mul 840 (Nat.add j 1)) (Nat.add (Nat.sub x xPrev) resvPhi)))
    (Nat.mul aHi (Nat.add cbHiPos errHi))
  let okHi := Nat.ble numHiNeg numHiPos
  let rHi := Nat.div (Nat.sub numHiPos numHiNeg) bHi
  (okHi, rLo, rHi)


theorem leafRefHoistStrideFast_eq (S M0v D phiQ dDen fWd c420phi c420fWd dDenPhiM resvPhi c840phi resv : ℕ)
    (hcw : c420fWd = Nat.mul 420 fWd) (hdm : dDenPhiM = Nat.mul dDen (Nat.mul phiQ M0v))
    (hrp : resvPhi = Nat.mul resv phiQ) (hcp : c840phi = Nat.mul 840 phiQ)
    (xPrev x xNext j rc invLo invHi t23PosLo t23NegLo t23PosHi t23NegHi biasLo biasHi : ℕ) :
    leafRefHoistStrideFast S M0v D phiQ dDen fWd c420phi c420fWd dDenPhiM resvPhi c840phi
      xPrev x xNext j rc invLo invHi t23PosLo t23NegLo t23PosHi t23NegHi biasLo biasHi =
    leafRefHoistStride S M0v D phiQ dDen fWd c420phi resv
      xPrev x xNext j rc invLo invHi t23PosLo t23NegLo t23PosHi t23NegHi biasLo biasHi := by
  unfold leafRefHoistStrideFast leafRefHoistStride
  subst hcw hdm hrp hcp
  dsimp only
  have h1 : Nat.mul (Nat.mul 840 phiQ) (Nat.add (Nat.add j S) 1) = Nat.mul (Nat.mul 840 (Nat.add (Nat.add j S) 1)) phiQ := by
    change 840 * phiQ * (j + S + 1) = 840 * (j + S + 1) * phiQ; ring
  have h2 : Nat.mul (Nat.mul 840 phiQ) (Nat.add j 1) = Nat.mul (Nat.mul 840 (Nat.add j 1)) phiQ := by
    change 840 * phiQ * (j + 1) = 840 * (j + 1) * phiQ; ring
  have h3 (z : ℕ) : Nat.mul (Nat.mul dDen (Nat.mul phiQ M0v)) z = Nat.mul dDen (Nat.mul (Nat.mul phiQ M0v) z) := by
    change dDen * (phiQ * M0v) * z = dDen * (phiQ * M0v * z); ring
  simp only [h1, h2, h3]


def leafStrideNodeFast (u0 stride3 M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch pow72 pow73 t : ℕ)
    (esTail : List ℕ) (dCur : ℕ) (dLogsTail : List ℕ) (rCur : RegNat) : RefTreeStateStride :=
  let S := Nat.mul 3 stride3
  let u := Nat.add u0 (Nat.mul t S)
  let j := Nat.add winBase u
  match esTail with
  | xPrev :: x :: xNext :: rest =>
    let dTarget := Nat.div x B0
    if Nat.blt dTarget dCur || Nat.blt dMaxBatch dTarget then
      ⟨false, 0, 0, x :: xNext :: rest, dCur, dLogsTail, rCur⟩
    else
      match advanceRegNat W c420FphiB bMLo (Nat.sub dTarget dCur) dCur dLogsTail rCur with
      | none => ⟨false, 0, 0, x :: xNext :: rest, dCur, dLogsTail, rCur⟩
      | some (d', dLogs', r') =>
        let tri := Nat.shiftLeft (Nat.shiftRight (Nat.mul u (Nat.add u 1)) 1) 29
        let u1 := Nat.add u 1
        let biasLo := Nat.add (Nat.add B_ref (Nat.mul u1 wbBABC)) tri
        let biasHi := Nat.add (Nat.add B_ref (Nat.mul u1 wbBA)) tri
        match leafRefHoistStrideFast S M0v D phiQ dDen fWd c420phi c420fWd dDenPhiM resvPhi c840phi xPrev x xNext j
          r'.c r'.invLo r'.invHi r'.t23PosLo r'.t23NegLo r'.t23PosHi r'.t23NegHi biasLo biasHi with
        | (okLeaf, rLo, rHi) =>
          forceN rLo fun rLoF =>
          forceN rHi fun rHiF =>
          if okLeaf && leafOkFlag jMin jMax hiBound xPrev x xNext j rLoF rHiF pow72 then
            ⟨true, rLoF, Nat.sub pow73 rHiF, x :: xNext :: rest, d', dLogs', r'⟩
          else ⟨false, 0, 0, x :: xNext :: rest, d', dLogs', r'⟩
  | _ => ⟨false, 0, 0, esTail, dCur, dLogsTail, rCur⟩


def buildRefTreeStrideFast (u0 stride3 M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch pow72 pow73 : ℕ)
    (fuel t0 cnt : ℕ) (es : List ℕ) (dCur : ℕ) (dLogs : List ℕ) (rCur : RegNat) : RefTreeStateStride :=
  @Nat.rec (fun _ => ℕ → ℕ → List ℕ → ℕ → List ℕ → RegNat → RefTreeStateStride)
    (fun t0 cnt es dCur dLogs rCur =>
      if Nat.beq cnt 0 then ⟨true, 0, 0, es, dCur, dLogs, rCur⟩
      else leafStrideNodeFast u0 stride3 M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch pow72 pow73
        t0 es dCur dLogs rCur)
    (fun _ ih t0 cnt es dCur dLogs rCur =>
      if Nat.ble cnt 1 then
        if Nat.beq cnt 0 then ⟨true, 0, 0, es, dCur, dLogs, rCur⟩
        else leafStrideNodeFast u0 stride3 M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch pow72 pow73
          t0 es dCur dLogs rCur
      else
        let nL := Nat.div cnt 2
        let nR := Nat.sub cnt nL
        match ih t0 nL es dCur dLogs rCur with
        | ⟨okL, loL, hiL, esL, dL, dlL, rL⟩ =>
          if !okL then ⟨false, loL, hiL, esL, dL, dlL, rL⟩
          else
            match ih (Nat.add t0 nL) nR esL dL dlL rL with
            | ⟨okR, loR, hiR, esR, dR, dlR, rR⟩ =>
              if !okR then ⟨false, loR, hiR, esR, dR, dlR, rR⟩
              else
                let sh := Nat.mul (Nat.mul 81 stride3) nL
                let loM := if Nat.beq loR 0 then loL else Nat.add loL (Nat.shiftLeft loR sh)
                let hiM := if Nat.beq hiR 0 then hiL else Nat.add hiL (Nat.shiftLeft hiR sh)
                fBeq loM fun loM' =>
                fBeq hiM fun hiM' =>
                ⟨true, loM', hiM', esR, dR, dlR, rR⟩)
    fuel t0 cnt es dCur dLogs rCur


theorem leafStrideNodeFast_sound {u0 stride3 M0v bLog wd D q phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC W resv winBase jMin jMax hiBound dMaxBatch cnt : ℕ}
    (hM : 0 < M0v) (hbM : M0v ≤ bLog) (hwd : 0 < wd) (hW : wheel ∣ W) (hq : 0 < q) (hphi : phiQ = q.totient)
    (hdDen : dDen = 420 * M0v * F * wd) (hfWd : fWd = F * wd)
    (hc1 : c420phi = 420 * phiWheel) (hc2 : c420FphiB = 420 * F * phiWheel * B0)
    (hcw : c420fWd = Nat.mul 420 fWd) (hdm : dDenPhiM = Nat.mul dDen (Nat.mul phiQ M0v))
    (hrp : resvPhi = Nat.mul resv phiQ) (hcp : c840phi = Nat.mul 840 phiQ)
    (hwb1 : wbBA = Nat.mul winBase B_A) (hwb2 : wbBABC = Nat.add wbBA B_C)
    (hdMax_lt : dMaxBatch < 9409)
    (hwb_lt : winBase < 2 ^ 22) (hu0_7 : 7 ≤ u0) (hwinLen_ub : u0 + cnt * (3 * stride3) < 2 ^ 19) (hM_wb : M0v ≤ winBase)
    (hS : 0 < stride3) (hjFirst_ge : 3 * stride3 ≤ winBase + u0)
    (hjMin_le : jMin ≤ winBase + u0) (hjMax_ge : winBase + u0 + (cnt - 1) * (3 * stride3) ≤ jMax)
    (unit : ℕ × ℕ) (hu : Covers M0v 1 unit) (seed : ℕ → ℕ × ℕ)
    (esMod dLogList : List ℕ)
    (hesLen : esMod.length = cnt + 2)
    (hesGet : ∀ i < cnt + 2, esMod.getD i 0 = fastEdge unit seed (winBase + u0 - 3 * stride3 + i * (3 * stride3)))
    (hdLen : dLogList.length = dMaxBatch + 1)
    (hdGet : ∀ d, 37 ≤ d → d ≤ dMaxBatch → dLogList.getD d 0 = logBin M0v d)
    (t : ℕ) (ht_lt : t < cnt)
    (esTail : List ℕ) (dCur : ℕ) (dLogsTail : List ℕ) (rCur : RegNat)
    (hes : esTail = esMod.drop t)
    (hdl : dLogsTail = dLogList.drop (dCur + 1))
    (hinv : rCur.Inv c420FphiB (bLog - M0v))
    (hcor : Reg.Correct M0v W dCur rCur.toReg)
    (hcur_le : dCur ≤ dMaxBatch)
    (hok : (leafStrideNodeFast u0 stride3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
      (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) t esTail dCur dLogsTail rCur).ok = true) :
    let st := leafStrideNodeFast u0 stride3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
      (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) t esTail dCur dLogsTail rCur
    let S := 3 * stride3
    let jFirst := winBase + u0
    let j := jFirst + t * S
    let xPrev := fastEdge unit seed (j - S)
    let x := fastEdge unit seed j
    let xNext := fastEdge unit seed (j + S)
    let u := u0 + t * S
    let biasLo := B_ref + B_winLo winBase u
    let biasHi := B_ref + B_winHi winBase u
    let rHi := 2 ^ 73 - st.hiDiffW
    st.loW < 2 ^ 72 ∧ rHi < 2 ^ 72 ∧ st.hiDiffW + rHi = 2 ^ 73 ∧ st.loW < 2 ^ 81 ∧ st.hiDiffW < 2 ^ 81 ∧
    st.es = esMod.drop (t + 1) ∧
    st.dLogs = dLogList.drop (st.dCur + 1) ∧
    st.rCur.Inv c420FphiB (bLog - M0v) ∧
    Reg.Correct M0v W st.dCur st.rCur.toReg ∧
    st.dCur ≤ dMaxBatch ∧
    100000 ≤ x ∧ x ≤ 1200000000000 ∧ 100000 ≤ xNext ∧ xPrev ≤ x ∧ x ≤ xNext ∧
    (j = jMin → x ≤ 10000000000) ∧
    (j = jMax → hiBound ≤ x) ∧
    Reg.Correct M0v W (x / B0) st.rCur.toReg ∧
    nodeCheckRStride S M0v B0 bLog wd D q resv xPrev x xNext j st.rCur.toReg
      ((st.loW : ℤ) - biasLo + bias).toNat ((rHi : ℤ) - biasHi + bias).toNat = true := by
  dsimp only
  unfold leafStrideNodeFast at hok ⊢
  dsimp only at hok ⊢
  have hdrop_len : 3 ≤ esTail.length := by rw [hes, List.length_drop, hesLen]; omega
  rcases hes_split : esTail with _ | ⟨xPrev, _ | ⟨x, _ | ⟨xNext, rest⟩⟩⟩
  · rw [hes_split] at hdrop_len; simp at hdrop_len
  · rw [hes_split] at hdrop_len; simp at hdrop_len
  · rw [hes_split] at hdrop_len; simp at hdrop_len
  · simp only [hes_split] at hok ⊢
    have hxPrev_eq : xPrev = fastEdge unit seed (winBase + u0 + t * (3 * stride3) - 3 * stride3) := by
      have h0 : (esMod.drop t).getD 0 0 = xPrev := by rw [← hes, hes_split]; rfl
      have h1 : (esMod.drop t).getD 0 0 = esMod.getD t 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
      rw [← h0, h1, hesGet t (by omega)]
      congr 1; omega
    have hx_eq : x = fastEdge unit seed (winBase + u0 + t * (3 * stride3)) := by
      have h0 : (esMod.drop t).getD 1 0 = x := by rw [← hes, hes_split]; rfl
      have h1 : (esMod.drop t).getD 1 0 = esMod.getD (t + 1) 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
      rw [← h0, h1, hesGet (t + 1) (by omega)]
      congr 1
      have hmul : (t + 1) * (3 * stride3) = 3 * stride3 + t * (3 * stride3) := by ring
      rw [hmul]; omega
    have hxNext_eq : xNext = fastEdge unit seed (winBase + u0 + t * (3 * stride3) + 3 * stride3) := by
      have h0 : (esMod.drop t).getD 2 0 = xNext := by rw [← hes, hes_split]; rfl
      have h1 : (esMod.drop t).getD 2 0 = esMod.getD (t + 2) 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
      rw [← h0, h1, hesGet (t + 2) (by omega)]
      congr 1
      have hmul : (t + 2) * (3 * stride3) = 3 * stride3 + 3 * stride3 + t * (3 * stride3) := by ring
      rw [hmul]; omega
    by_cases hbad : (Nat.blt (Nat.div x B0) dCur || Nat.blt dMaxBatch (Nat.div x B0)) = true
    · rw [ite_eq_left hbad] at hok; simp at hok
    · have hbad_f : (Nat.blt (Nat.div x B0) dCur || Nat.blt dMaxBatch (Nat.div x B0)) = false :=
        Bool.eq_false_iff.mpr hbad
      rw [ite_eq_right (by simp [hbad_f])] at hok ⊢
      have hd_rng : dCur ≤ x / B0 ∧ x / B0 ≤ dMaxBatch := by
        have hnot : ¬ (x / B0 < dCur ∨ dMaxBatch < x / B0) := fun h => by
          apply hbad; change (Nat.blt (x / B0) dCur || Nat.blt dMaxBatch (x / B0)) = true
          simpa [Bool.or_eq_true, Nat.blt_eq] using h
        omega
      cases hadv : advanceRegNat W c420FphiB (bLog - M0v) (Nat.sub (Nat.div x B0) dCur) dCur dLogsTail rCur with
      | none => rw [hadv] at hok; simp at hok
      | some resAdv =>
        rcases resAdv with ⟨d', dLogs', r'⟩
        rw [hadv] at hok
        dsimp only at hok ⊢
        set S := Nat.mul 3 stride3
        set u := Nat.add u0 (Nat.mul t S)
        set j := Nat.add winBase u
        have hj_eq : j = winBase + u0 + t * (3 * stride3) := by dsimp [j, u, S]; omega
        have hbLo_f : Nat.add (Nat.add B_ref (Nat.mul (Nat.add u 1) wbBABC))
            (Nat.shiftLeft (Nat.shiftRight (Nat.mul u (Nat.add u 1)) 1) 29) = B_ref + B_winLo winBase u := by
          rw [B_winLo_fast_eq winBase u wbBA wbBABC hwb1 hwb2]
          change B_ref + (u + 1) * wbBABC + ((u * (u + 1)) >>> 1 <<< 29) = B_ref + ((u + 1) * wbBABC + ((u * (u + 1)) >>> 1 <<< 29))
          omega
        have hbHi_f : Nat.add (Nat.add B_ref (Nat.mul (Nat.add u 1) wbBA))
            (Nat.shiftLeft (Nat.shiftRight (Nat.mul u (Nat.add u 1)) 1) 29) = B_ref + B_winHi winBase u := by
          rw [B_winHi_fast_eq winBase u wbBA hwb1]
          change B_ref + (u + 1) * wbBA + ((u * (u + 1)) >>> 1 <<< 29) = B_ref + ((u + 1) * wbBA + ((u * (u + 1)) >>> 1 <<< 29))
          omega
        have hfast_eq : leafRefHoistStrideFast S M0v D phiQ dDen fWd c420phi c420fWd dDenPhiM resvPhi c840phi xPrev x xNext j
            r'.c r'.invLo r'.invHi r'.t23PosLo r'.t23NegLo r'.t23PosHi r'.t23NegHi
            (Nat.add (Nat.add B_ref (Nat.mul (Nat.add u 1) wbBABC)) (Nat.shiftLeft (Nat.shiftRight (Nat.mul u (Nat.add u 1)) 1) 29))
            (Nat.add (Nat.add B_ref (Nat.mul (Nat.add u 1) wbBA)) (Nat.shiftLeft (Nat.shiftRight (Nat.mul u (Nat.add u 1)) 1) 29)) =
            leafRefHoistStride S M0v D phiQ dDen fWd c420phi resv xPrev x xNext j
            r'.c r'.invLo r'.invHi r'.t23PosLo r'.t23NegLo r'.t23PosHi r'.t23NegHi
            (B_ref + B_winLo winBase u) (B_ref + B_winHi winBase u) := by
          rw [hbLo_f, hbHi_f]
          exact leafRefHoistStrideFast_eq S M0v D phiQ dDen fWd c420phi c420fWd dDenPhiM resvPhi c840phi resv
            hcw hdm hrp hcp xPrev x xNext j r'.c r'.invLo r'.invHi r'.t23PosLo r'.t23NegLo r'.t23PosHi r'.t23NegHi _ _
        simp only [hbLo_f, hbHi_f] at hok ⊢
        set rp := leafRefHoistStrideFast S M0v D phiQ dDen fWd c420phi c420fWd dDenPhiM resvPhi c840phi xPrev x xNext j
          r'.c r'.invLo r'.invHi r'.t23PosLo r'.t23NegLo r'.t23PosHi r'.t23NegHi
          (B_ref + B_winLo winBase u) (B_ref + B_winHi winBase u)
        have hrp_fast : rp = leafRefHoistStride S M0v D phiQ dDen fWd c420phi resv xPrev x xNext j
            r'.c r'.invLo r'.invHi r'.t23PosLo r'.t23NegLo r'.t23PosHi r'.t23NegHi
            (B_ref + B_winLo winBase u) (B_ref + B_winHi winBase u) := by
          dsimp [rp]
          exact leafRefHoistStrideFast_eq S M0v D phiQ dDen fWd c420phi c420fWd dDenPhiM resvPhi c840phi resv
            hcw hdm hrp hcp xPrev x xNext j r'.c r'.invLo r'.invHi r'.t23PosLo r'.t23NegLo r'.t23PosHi r'.t23NegHi _ _
        rcases hrlp : rp with ⟨okLeaf, rLo, rHi⟩
        simp only [hrlp, forceN_eq] at hok ⊢
        have hpair : (okLeaf && leafOkFlag jMin jMax hiBound xPrev x xNext j rLo rHi (Nat.shiftLeft 1 72)) = true := by
          cases hcond : (okLeaf && leafOkFlag jMin jMax hiBound xPrev x xNext j rLo rHi (Nat.shiftLeft 1 72))
          · rw [hcond] at hok; simp at hok
          · rfl
        rw [ite_eq_left hpair]
        dsimp only
        simp only [Bool.and_eq_true] at hpair
        rcases hpair with ⟨hrp1_b, hlok⟩
        have hrp1 : (leafRefHoistStride S M0v D phiQ dDen fWd c420phi resv xPrev x xNext j
            r'.c r'.invLo r'.invHi r'.t23PosLo r'.t23NegLo r'.t23PosHi r'.t23NegHi
            (B_ref + B_winLo winBase u) (B_ref + B_winHi winBase u)).1 = true := by
          rw [← hrp_fast, hrlp]; exact hrp1_b
        unfold leafOkFlag at hlok
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hlok
        rcases hlok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hx8193, hx12e11⟩, hxn8193⟩, hxp_le⟩, hx_le⟩, hrl0⟩, hrl_pow⟩, hrh0⟩, hrh_pow⟩, hjmin_f⟩, hjmax_f⟩
        have hpow72 : Nat.shiftLeft 1 72 = 2 ^ 72 := by decide
        have hpow73 : Nat.shiftLeft 1 73 = 2 ^ 73 := by decide
        rw [hpow72] at hrl_pow hrh_pow
        rw [hpow73]
        have hrHi_sum : 2 ^ 73 - rHi + rHi = 2 ^ 73 := Nat.sub_add_cancel (hrh_pow.le.trans (by decide))
        have hrHi_eq : 2 ^ 73 - (2 ^ 73 - rHi) = rHi := by omega
        obtain ⟨hd'_eq, hdl'_eq, hinv', hcor'⟩ := advanceRegNat_sound hM hW
          hdMax_lt dLogList hdLen hdGet (x / B0 - dCur) dCur dLogsTail rCur r' d' dLogs'
          (by omega) hdl hinv hcor hadv
        have hd'_val : d' = x / B0 := by omega
        have hcor'' : Reg.Correct M0v W (x / B0) r'.toReg := hd'_val ▸ hcor'
        have hrest_drop : x :: xNext :: rest = esMod.drop (t + 1) := by
          have hd1 : esTail.drop 1 = x :: xNext :: rest := by rw [hes_split]; rfl
          rw [← hd1, hes, List.drop_drop]
        have hu_lt : u < 2 ^ 19 := by
          dsimp [u, S]
          have hmul : t * (3 * stride3) ≤ cnt * (3 * stride3) := Nat.mul_le_mul_right _ ht_lt.le
          omega
        have hbiasLo_lt : B_ref + B_winLo winBase u < bias := B_winLo_lt_bias hwb_lt hu_lt
        have hbiasHi_lt : B_ref + B_winHi winBase u < bias := B_winHi_lt_bias hwb_lt hu_lt
        have hord' : r'.invLo ≤ r'.invHi := by
          have hct := hcor''.2.2.1
          have hleR : (r'.toReg.invLo : ℝ) ≤ (r'.toReg.invHi : ℝ) := hct.1.trans hct.2
          exact_mod_cast (by simpa [RegNat.toReg] using hleR : (r'.invLo : ℝ) ≤ (r'.invHi : ℝ))
        have hnc := leafRefHoistStride_sound (S := S) (M0v := M0v) (bLog := bLog) (wd := wd) (D := D) (q := q)
          (phiQ := phiQ) (dDen := dDen) (fWd := fWd) (c420phi := c420phi) (c420FphiB := c420FphiB)
          (resv := resv) hM hwd hq hphi hdDen hfWd hc1 hc2
          xPrev x xNext j (B_ref + B_winLo winBase u) (B_ref + B_winHi winBase u)
          (by omega) hxp_le hx_le hbiasLo_lt hbiasHi_lt hinv' hbM hord' hrp1
        dsimp only at hnc
        have hrlp' := hrlp
        rw [hrp_fast] at hrlp'
        rw [hrlp'] at hnc
        dsimp only at hnc
        have hrHi_sub : Nat.sub (2 ^ 73) rHi = 2 ^ 73 - rHi := rfl
        simp only [hrHi_sub, hrHi_eq]
        refine ⟨hrl_pow, hrh_pow, hrHi_sum, hrl_pow.trans (by decide), by omega, hrest_drop, hdl'_eq,
          hinv', hcor', by omega, ?_⟩
        have hjm : (j = jMin) → x ≤ 10000000000 := fun h => by
          have hbeq : Nat.beq j jMin = true := Nat.beq_eq.mpr h
          rw [hbeq] at hjmin_f; simpa [Nat.ble_eq] using hjmin_f
        have hjM : (j = jMax) → hiBound ≤ x := fun h => by
          have hbeq : Nat.beq j jMax = true := Nat.beq_eq.mpr h
          rw [hbeq] at hjmax_f; simpa [Nat.ble_eq] using hjmax_f
        rw [← hxPrev_eq, ← hx_eq, ← hxNext_eq, ← hj_eq]
        exact ⟨hx8193, hx12e11, hxn8193, hxp_le, hx_le, hjm, hjM, hcor'', hnc⟩


private theorem buildRefTreeStrideFast_zero (u0 stride3 M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch pow72 pow73 : ℕ)
    (t0 cnt : ℕ) (es : List ℕ) (dCur : ℕ) (dLogs : List ℕ) (rCur : RegNat) :
    buildRefTreeStrideFast u0 stride3 M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch pow72 pow73
      0 t0 cnt es dCur dLogs rCur =
    (if Nat.beq cnt 0 then ⟨true, 0, 0, es, dCur, dLogs, rCur⟩
     else leafStrideNodeFast u0 stride3 M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch pow72 pow73
       t0 es dCur dLogs rCur) := rfl


private theorem buildRefTreeStrideFast_succ (u0 stride3 M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch pow72 pow73 : ℕ)
    (fuel t0 cnt : ℕ) (es : List ℕ) (dCur : ℕ) (dLogs : List ℕ) (rCur : RegNat) :
    buildRefTreeStrideFast u0 stride3 M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch pow72 pow73
      (fuel + 1) t0 cnt es dCur dLogs rCur =
    (if Nat.ble cnt 1 then
       if Nat.beq cnt 0 then ⟨true, 0, 0, es, dCur, dLogs, rCur⟩
       else leafStrideNodeFast u0 stride3 M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch pow72 pow73
         t0 es dCur dLogs rCur
     else
       let nL := Nat.div cnt 2
       let nR := Nat.sub cnt nL
       match buildRefTreeStrideFast u0 stride3 M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch pow72 pow73
           fuel t0 nL es dCur dLogs rCur with
       | ⟨okL, loL, hiL, esL, dL, dlL, rL⟩ =>
         if !okL then ⟨false, loL, hiL, esL, dL, dlL, rL⟩
         else
           match buildRefTreeStrideFast u0 stride3 M0v bMLo D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch pow72 pow73
               fuel (Nat.add t0 nL) nR esL dL dlL rL with
           | ⟨okR, loR, hiR, esR, dR, dlR, rR⟩ =>
             if !okR then ⟨false, loR, hiR, esR, dR, dlR, rR⟩
             else
               let sh := Nat.mul (Nat.mul 81 stride3) nL
               let loM := if Nat.beq loR 0 then loL else Nat.add loL (Nat.shiftLeft loR sh)
               let hiM := if Nat.beq hiR 0 then hiL else Nat.add hiL (Nat.shiftLeft hiR sh)
               fBeq loM fun loM' =>
               fBeq hiM fun hiM' =>
               ⟨true, loM', hiM', esR, dR, dlR, rR⟩) := rfl


theorem buildRefTreeStrideFast_sound {u0 stride3 M0v bLog wd D q phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC W resv winBase jMin jMax hiBound dMaxBatch nCnt : ℕ}
    (hM : 0 < M0v) (hbM : M0v ≤ bLog) (hwd : 0 < wd) (hW : wheel ∣ W) (hq : 0 < q) (hphi : phiQ = q.totient)
    (hdDen : dDen = 420 * M0v * F * wd) (hfWd : fWd = F * wd)
    (hc1 : c420phi = 420 * phiWheel) (hc2 : c420FphiB = 420 * F * phiWheel * B0)
    (hcw : c420fWd = Nat.mul 420 fWd) (hdm : dDenPhiM = Nat.mul dDen (Nat.mul phiQ M0v))
    (hrp : resvPhi = Nat.mul resv phiQ) (hcp : c840phi = Nat.mul 840 phiQ)
    (hwb1 : wbBA = Nat.mul winBase B_A) (hwb2 : wbBABC = Nat.add wbBA B_C)
    (hdMax_lt : dMaxBatch < 9409)
    (hwb_lt : winBase < 2 ^ 22) (hu0_7 : 7 ≤ u0) (hwinLen_ub : u0 + nCnt * (3 * stride3) < 2 ^ 19) (hM_wb : M0v ≤ winBase)
    (hS : 0 < stride3) (hjFirst_ge : 3 * stride3 ≤ winBase + u0)
    (hjMin_le : jMin ≤ winBase + u0) (hjMax_ge : winBase + u0 + (nCnt - 1) * (3 * stride3) ≤ jMax)
    (unit : ℕ × ℕ) (hu : Covers M0v 1 unit) (seed : ℕ → ℕ × ℕ)
    (esMod dLogList : List ℕ)
    (hesLen : esMod.length = nCnt + 2)
    (hesGet : ∀ i < nCnt + 2, esMod.getD i 0 = fastEdge unit seed (winBase + u0 - 3 * stride3 + i * (3 * stride3)))
    (hdLen : dLogList.length = dMaxBatch + 1)
    (hdGet : ∀ d, 37 ≤ d → d ≤ dMaxBatch → dLogList.getD d 0 = logBin M0v d) :
    ∀ fuel t0 cnt es dCur dLogs rCur,
      cnt ≤ 2 ^ fuel →
      t0 + cnt ≤ nCnt →
      es = esMod.drop t0 →
      dLogs = dLogList.drop (dCur + 1) →
      rCur.Inv c420FphiB (bLog - M0v) →
      Reg.Correct M0v W dCur rCur.toReg →
      dCur ≤ dMaxBatch →
      (buildRefTreeStrideFast u0 stride3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
        (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) fuel t0 cnt es dCur dLogs rCur).ok = true →
      ∃ loFn hiDiffFn : ℕ → ℕ,
        let st := buildRefTreeStrideFast u0 stride3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
          (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) fuel t0 cnt es dCur dLogs rCur
        (∀ t < cnt, loFn t < 2 ^ 72 ∧ (2 ^ 73 - hiDiffFn t) < 2 ^ 72 ∧ hiDiffFn t + (2 ^ 73 - hiDiffFn t) = 2 ^ 73 ∧
          loFn t < 2 ^ 81 ∧ hiDiffFn t < 2 ^ 81) ∧
        st.loW = word (2 ^ (81 * stride3)) cnt loFn ∧
        st.hiDiffW = word (2 ^ (81 * stride3)) cnt hiDiffFn ∧
        st.es = esMod.drop (t0 + cnt) ∧
        st.dLogs = dLogList.drop (st.dCur + 1) ∧
        st.rCur.Inv c420FphiB (bLog - M0v) ∧
        Reg.Correct M0v W st.dCur st.rCur.toReg ∧
        st.dCur ≤ dMaxBatch ∧
        (∀ t < cnt,
          let S := 3 * stride3
          let idx := t0 + t
          let j := winBase + u0 + idx * S
          let xPrev := fastEdge unit seed (j - S)
          let x := fastEdge unit seed j
          let xNext := fastEdge unit seed (j + S)
          let u := u0 + idx * S
          let lv : ℕ := loFn t
          let hv : ℕ := 2 ^ 73 - hiDiffFn t
          let biasLo : ℕ := B_ref + B_winLo winBase u
          let biasHi : ℕ := B_ref + B_winHi winBase u
          100000 ≤ x ∧ x ≤ 1200000000000 ∧ 100000 ≤ xNext ∧ xPrev ≤ x ∧ x ≤ xNext ∧
          (j = jMin → x ≤ 10000000000) ∧
          (j = jMax → hiBound ≤ x) ∧
          ∃ rNode : Reg, Reg.Correct M0v W (x / B0) rNode ∧
            nodeCheckRStride S M0v B0 bLog wd D q resv xPrev x xNext j rNode
              ((lv : ℤ) - (biasLo : ℤ) + (bias : ℤ)).toNat ((hv : ℤ) - (biasHi : ℤ) + (bias : ℤ)).toNat = true) := by
  intro fuel
  induction fuel with
  | zero =>
    intro t0 cnt es dCur dLogs rCur hpow htc hes hdl hinv hcor hcur hok
    rw [buildRefTreeStrideFast_zero] at hok ⊢
    by_cases h0 : cnt = 0
    · subst h0
      simp only [Nat.beq_refl, ↓reduceIte] at ⊢
      refine ⟨fun _ => 0, fun _ => 0, fun t ht => by omega,
        by simp [word], by simp [word], by simpa using hes, hdl, hinv, hcor, hcur, fun t ht => by omega⟩
    · have h1 : cnt = 1 := by simp at hpow; omega
      subst h1
      have hbf : Nat.beq 1 0 = false := by decide
      rw [hbf] at hok ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
      have hs := leafStrideNodeFast_sound hM hbM hwd hW hq hphi hdDen hfWd hc1 hc2 hcw hdm hrp hcp hwb1 hwb2 hdMax_lt hwb_lt hu0_7 hwinLen_ub hM_wb
        hS hjFirst_ge hjMin_le hjMax_ge unit hu seed esMod dLogList hesLen hesGet hdLen hdGet t0 (by omega)
        es dCur dLogs rCur hes hdl hinv hcor hcur hok
      set st := leafStrideNodeFast u0 stride3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
        (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) t0 es dCur dLogs rCur
      rcases hs with ⟨hs1, hs2, hs3, hs4, hs5, hes', hdl', hinv', hcor', hcur', h100k, hx12, hxn, hxp, hxn', hjmin, hjmax, hrcor, hchk⟩
      refine ⟨fun _ => st.loW, fun _ => st.hiDiffW, fun t ht => ⟨hs1, hs2, hs3, hs4, hs5⟩,
        by simp [word], by simp [word], hes', hdl', hinv', hcor', hcur', fun t ht => ?_⟩
      have ht0' : t = 0 := by omega
      subst ht0'
      simpa using And.intro h100k (And.intro hx12 (And.intro hxn (And.intro hxp (And.intro hxn'
        (And.intro hjmin (And.intro hjmax ⟨st.rCur.toReg, hrcor, hchk⟩))))))
  | succ fuel ih =>
    intro t0 cnt es dCur dLogs rCur hpow htc hes hdl hinv hcor hcur hok
    rw [buildRefTreeStrideFast_succ] at hok ⊢
    dsimp only at hok ⊢
    by_cases hle1 : cnt ≤ 1
    · have hble : Nat.ble cnt 1 = true := Nat.ble_eq.mpr hle1
      rw [hble] at hok ⊢
      simp only [↓reduceIte] at hok ⊢
      by_cases h0 : cnt = 0
      · subst h0
        simp only [Nat.beq_refl, ↓reduceIte] at ⊢
        refine ⟨fun _ => 0, fun _ => 0, fun t ht => by omega,
          by simp [word], by simp [word], by simpa using hes, hdl, hinv, hcor, hcur, fun t ht => by omega⟩
      · have h1 : cnt = 1 := by omega
        subst h1
        have hbf : Nat.beq 1 0 = false := by decide
        rw [hbf] at hok ⊢
        simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
        have hs := leafStrideNodeFast_sound hM hbM hwd hW hq hphi hdDen hfWd hc1 hc2 hcw hdm hrp hcp hwb1 hwb2 hdMax_lt hwb_lt hu0_7 hwinLen_ub hM_wb
          hS hjFirst_ge hjMin_le hjMax_ge unit hu seed esMod dLogList hesLen hesGet hdLen hdGet t0 (by omega)
          es dCur dLogs rCur hes hdl hinv hcor hcur hok
        set st := leafStrideNodeFast u0 stride3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
          (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) t0 es dCur dLogs rCur
        rcases hs with ⟨hs1, hs2, hs3, hs4, hs5, hes', hdl', hinv', hcor', hcur', h100k, hx12, hxn, hxp, hxn', hjmin, hjmax, hrcor, hchk⟩
        refine ⟨fun _ => st.loW, fun _ => st.hiDiffW, fun t ht => ⟨hs1, hs2, hs3, hs4, hs5⟩,
          by simp [word], by simp [word], hes', hdl', hinv', hcor', hcur', fun t ht => ?_⟩
        have ht0' : t = 0 := by omega
        subst ht0'
        simpa using And.intro h100k (And.intro hx12 (And.intro hxn (And.intro hxp (And.intro hxn'
          (And.intro hjmin (And.intro hjmax ⟨st.rCur.toReg, hrcor, hchk⟩))))))
    · have hble : Nat.ble cnt 1 = false := by rw [Bool.eq_false_iff]; intro h; exact hle1 (Nat.ble_eq.mp h)
      rw [hble] at hok ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
      set nL := Nat.div cnt 2
      set nR := Nat.sub cnt nL
      have hnL_eq : nL = cnt / 2 := rfl
      have hnR_eq : nR = cnt - cnt / 2 := rfl
      have hnL_pow : nL ≤ 2 ^ fuel := by rw [hnL_eq]; rw [Nat.pow_succ'] at hpow; omega
      have hnR_pow : nR ≤ 2 ^ fuel := by rw [hnR_eq]; rw [Nat.pow_succ'] at hpow; omega
      have hnLR : nL + nR = cnt := by rw [hnL_eq, hnR_eq]; omega
      rcases hstL : buildRefTreeStrideFast u0 stride3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
          (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) fuel t0 nL es dCur dLogs rCur with
        ⟨okL, loL_v, hiL_v, esL_v, dL_v, dlL_v, rL_v⟩
      simp only [hstL] at hok ⊢
      have hLok : okL = true := by cases okL <;> simp at hok ⊢
      subst hLok
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      obtain ⟨lL, hL, hbL, hwLoL, hwHiL, hesL, hdlL, hinvL, hcorL, hcurL, hnodesL⟩ :=
        ih t0 nL es dCur dLogs rCur hnL_pow (by omega) hes hdl hinv hcor hcur (by rw [hstL])
      simp only [hstL] at hwLoL hwHiL hesL hdlL hinvL hcorL hcurL hnodesL
      have hadd_t0 : Nat.add t0 nL = t0 + nL := rfl
      simp only [hadd_t0] at hok ⊢
      rcases hstR : buildRefTreeStrideFast u0 stride3 M0v (bLog - M0v) D phiQ dDen fWd c420phi c420FphiB c420fWd dDenPhiM resvPhi c840phi wbBA wbBABC W winBase jMin jMax hiBound dMaxBatch
          (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) fuel (t0 + nL) nR esL_v dL_v dlL_v rL_v with
        ⟨okR, loR_v, hiR_v, esR_v, dR_v, dlR_v, rR_v⟩
      simp only [hstR] at hok ⊢
      have hRok : okR = true := by cases okR <;> simp at hok ⊢
      subst hRok
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, fBeq_eq, beq_merge_add_3a] at ⊢
      obtain ⟨lR, hR, hbR, hwLoR, hwHiR, hesR, hdlR, hinvR, hcorR, hcurR, hnodesR⟩ :=
        ih (t0 + nL) nR esL_v dL_v dlL_v rL_v hnR_pow (by omega) hesL hdlL hinvL hcorL hcurL (by rw [hstR])
      simp only [hstR] at hwLoR hwHiR hesR hdlR hinvR hcorR hcurR hnodesR
      let fnMerge (fL fR : ℕ → ℕ) : ℕ → ℕ := fun t => if t < nL then fL t else fR (t - nL)
      have hmerge_w (sL sR : ℕ) (fL fR : ℕ → ℕ)
          (hL' : sL = word (2 ^ (81 * stride3)) nL fL) (hR' : sR = word (2 ^ (81 * stride3)) nR fR) :
          Nat.add sL (Nat.shiftLeft sR (Nat.mul (Nat.mul 81 stride3) nL)) =
            word (2 ^ (81 * stride3)) cnt (fnMerge fL fR) := by
        change sL + (sR <<< (81 * stride3 * nL)) = _
        rw [← hnLR, ← word_merge_stride stride3 nL nR (fnMerge fL fR), hL', hR']
        congr 1
        · apply word_congr; intro t ht; dsimp [fnMerge]; rw [ite_eq_left ht]
        · refine congrArg (fun x => x <<< (81 * stride3 * nL)) ?_
          apply word_congr; intro t _; dsimp [fnMerge]; rw [ite_eq_right (by omega), show nL + t - nL = t by omega]
      refine ⟨fnMerge lL lR, fnMerge hL hR, fun t ht => ?_,
        hmerge_w _ _ _ _ hwLoL hwLoR, hmerge_w _ _ _ _ hwHiL hwHiR,
        by rw [← hnLR, ← Nat.add_assoc]; exact hesR, hdlR, hinvR, hcorR, hcurR, fun t ht => ?_⟩
      · dsimp [fnMerge]; by_cases htL : t < nL
        · simp [htL]; exact hbL t htL
        · simp [htL]; exact hbR (t - nL) (by omega)
      · by_cases htL : t < nL
        · simpa [fnMerge, htL] using hnodesL t htL
        · have hidx : t0 + nL + (t - nL) = t0 + t := by omega
          simpa [fnMerge, htL, hidx] using hnodesR (t - nL) (by omega)


-- Multi-zone decreasing-stride builder & grid interpolation

def checkZonesTail (jCur prevS jMax : ℕ) : List (ℕ × ℕ) → Bool
  | [] => Nat.beq jCur jMax
  | (s, n) :: rest =>
    Nat.blt 0 s && Nat.blt 0 n && Nat.ble s prevS &&
    checkZonesTail (Nat.add jCur (Nat.mul n (Nat.mul 3 s))) s jMax rest


def checkZonesValid (jMin jMax : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | (s0, n0) :: rest =>
    Nat.blt 0 s0 && Nat.blt 0 n0 &&
    checkZonesTail (Nat.add jMin (Nat.mul n0 (Nat.mul 3 s0))) s0 jMax rest


def zonesLastStride : ℕ → List (ℕ × ℕ) → ℕ
  | dflt, [] => dflt
  | _, (s, _) :: [] => s
  | dflt, _ :: rest => zonesLastStride dflt rest


def zonesMaxSpan : List (ℕ × ℕ) → ℕ → ℕ
  | [], prev => prev
  | (s, n) :: rest, prev =>
    if Nat.blt prev (Nat.add (Nat.mul 3 s) (Nat.mul n (Nat.mul 3 s))) then
      zonesMaxSpan rest (Nat.add (Nat.mul 3 s) (Nat.mul n (Nat.mul 3 s)))
    else zonesMaxSpan rest prev


theorem between_mid_resv_grid {q a M N resv hiBound : ℕ} {edge g : ℕ → ℕ}
    (hq0 : 0 < q) (hM : 0 < M) (hnPos : 0 < N)
    (hg_mono : ∀ t < N, g t < g (t + 1))
    (hlow : edge (g 0) ≤ 10000000000)
    (hhigh : hiBound ≤ edge (g N))
    (hx2 : ∀ t ≤ N, 2 ≤ edge (g t))
    (hmono : ∀ t < N, edge (g t) ≤ edge (g (t + 1)))
    (hlog : ∀ t < N, Real.log (edge (g (t + 1)) : ℝ) < ((g (t + 1) : ℝ) + 1) / M)
    (hnodes : ∀ t < N,
      (-((M : ℝ) * edge (g t) / (840 * ((g (t + 1) : ℝ) + 1))) + (resv : ℝ) ≤
        (psi q a (edge (g t)) - edge (g t) / q.totient) -
        ((edge (g (t + 1)) : ℝ) - edge (g t)) / q.totient) ∧
      ((psi q a (edge (g (t + 1))) - edge (g (t + 1)) / q.totient) +
        ((edge (g (t + 1)) : ℝ) - edge (g t)) / q.totient + (resv : ℝ) ≤
        (M : ℝ) * edge (g t) / (840 * ((g (t + 1) : ℝ) + 1)))) :
    ∀ n : ℕ, 10000000000 < n → n < hiBound →
      |psi q a n - (n : ℝ) / q.totient| + (resv : ℝ) ≤ (n : ℝ) / (840 * Real.log (n : ℝ)) := by
  intro n h1 h2
  have hge : edge (g 0) ≤ n := le_trans hlow (by omega)
  have hle : n ≤ edge (g N) := le_trans h2.le hhigh
  let T := (Finset.range N).filter (fun t => edge (g t) ≤ n)
  have hTne : T.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnPos, hge⟩⟩
  let t := T.max' hTne
  have htT : t ∈ T := Finset.max'_mem T hTne
  have ht_lt : t < N := Finset.mem_range.mp (Finset.mem_filter.mp htT).1
  have hn0 : edge (g t) ≤ n := (Finset.mem_filter.mp htT).2
  have hn1 : n ≤ edge (g (t + 1)) := by
    by_cases hlast : t + 1 = N
    · rw [hlast]; exact hle
    · have hmemR : t + 1 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
      by_contra hgt
      have hmemT : t + 1 ∈ T := Finset.mem_filter.mpr ⟨hmemR, by omega⟩
      have hle_max := Finset.le_max' T (t + 1) hmemT
      omega
  have hx0_2 := hx2 t ht_lt.le
  have h01 := hmono t ht_lt
  have hlogj := hlog t ht_lt
  have hlo := (hnodes t ht_lt).1
  have hhi := (hnodes t ht_lt).2
  have hge1 : 1 ≤ g (t + 1) := by have := Nat.lt_of_le_of_lt (Nat.zero_le (g t)) (hg_mono t ht_lt); omega
  have hj_cast : (((g (t + 1) - 1 : ℕ) : ℝ) + 2) = (g (t + 1) : ℝ) + 1 := by
    exact_mod_cast show (g (t + 1) - 1) + 2 = g (t + 1) + 1 by omega
  have hhi' : (psi q a (edge (g (t + 1))) - edge (g (t + 1)) / q.totient) +
      ((edge (g (t + 1)) : ℝ) - edge (g t)) / q.totient + (resv : ℝ) ≤
      (M : ℝ) * edge (g t) / (840 * (((g (t + 1) - 1 : ℕ) : ℝ) + 2)) := by
    rw [hj_cast]; exact hhi
  have hlo' : -((M : ℝ) * edge (g t) / (840 * (((g (t + 1) - 1 : ℕ) : ℝ) + 2))) + (resv : ℝ) ≤
      (psi q a (edge (g t)) - edge (g t) / q.totient) -
      ((edge (g (t + 1)) : ℝ) - edge (g t)) / q.totient := by
    rw [hj_cast]; exact hlo
  have hlog' : Real.log (edge (g (t + 1)) : ℝ) < (((g (t + 1) - 1 : ℕ) : ℝ) + 2) / M := by
    rw [hj_cast]; exact hlogj
  exact Bmor10797aCore.Grid.interpolate_resv hq0 hM hx0_2 h01 hn0 hn1 hlog' hlo' hhi'


theorem lower_bound_weaken_S {M q j S S' x xNext xNext' resv : ℕ} {ψ : ℝ}
    (hM : 0 < M) (hq : 0 < q) (hS : S' ≤ S) (hxn : xNext' ≤ xNext)
    (hlo : -((M : ℝ) * x / (840 * ((j : ℝ) + S + 1))) + (resv : ℝ) ≤
      (ψ - x / q.totient) - ((xNext : ℝ) - x) / q.totient) :
    -((M : ℝ) * x / (840 * ((j : ℝ) + S' + 1))) + (resv : ℝ) ≤
      (ψ - x / q.totient) - ((xNext' : ℝ) - x) / q.totient := by
  have h1 : (M : ℝ) * x / (840 * ((j : ℝ) + S + 1)) ≤ (M : ℝ) * x / (840 * ((j : ℝ) + S' + 1)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
  have h2 : ((xNext' : ℝ) - x) / q.totient ≤ ((xNext : ℝ) - x) / q.totient :=
    div_le_div_of_nonneg_right (by linarith [show (xNext' : ℝ) ≤ xNext by exact_mod_cast hxn]) (by positivity)
  linarith

end Bmor10797aEngine
end
