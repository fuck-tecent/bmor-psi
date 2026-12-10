import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M4aStage01P1

noncomputable section
namespace Bmor10797aEngine

open Finset Bmor10797aCore.Edges Bmor10797aCore.Density Bmor10797aCore.SparsePeriod
open Bmor10797aCore.SparseScan Bmor10797aCore.EndpointRank Bmor10797aCore.LogShort
open Bmor10797aCore.AtomTuples Bmor10797aCore.BinTransfer Bmor10797aCore.ShortMass
open Bmor10797aCore.Stage3Bridge Bmor10797aCore.WheelSheets Bmor10797aCore.Stage1Bridge
open Bmor10797aCore.RegState Bmor10797aCore.IntegerNode Bmor10797aCore.Grid
open Bmor10797aCore.Boxes Bmor10797aConv


theorem evalTileBlock_eq {M : ℕ} {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (ps specs : List (ℕ × ℕ × ℕ)) (maxSpan wTot n72 : ℕ)
    (hps : ps = specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
    (hc : specsContig 0 specs) (hwTot : wTot = 72 * n72) (hG : (specs.map fun t => t.2.2).sum ≤ 3 * n72)
    (hspanCap : maxSpan ≤ cap) (hqSpan : ∀ q bg gi, (q, bg, gi) ∈ specs → maxSpan ≤ 253 * q)
    (b : ℕ) (hb : b + 1 < 16384)
    (hp0 : tilePasses loWord hiWord (atIndex (atIndex unit 256)) b = true)
    (hp1 : tilePasses loWord hiWord (atIndex (atIndex unit 256)) (b + 1) = true)
    (hmono : ∀ k < 256, clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + k)) ≤
      clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + k + 1)))
    (res : ℕ)
    (hok : evalTileBlock ps maxSpan wTot loWord (2 ^ 288 - 1) (2 ^ 48 - 1)
      ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast)
      (atIndex unit 256) b = some res) :
    res = word (2 ^ wTot) 256 (fun k =>
      let e0 := clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + k))
      let e1 := clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + k + 1))
      if e1 - e0 = 0 then 0 else packBatchCell ps (e0 + 1) (sievedWord (e0 + 1) (e1 - e0))) ∧
    (∀ k < 256,
      let e0 := clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + k))
      let e1 := clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + k + 1))
      e1 - e0 ≤ maxSpan) := by
  let seed := atIndex (atIndex unit 256)
  let fe : ℕ → ℕ := fastEdge unit seed
  have hmono_all : ∀ l h, l ≤ h → h ≤ 256 → clampEdge (fe (256 * b + l)) ≤ clampEdge (fe (256 * b + h)) := by
    intro l h hlh hhd
    induction h with
    | zero => rw [show l = 0 by omega]
    | succ h ih =>
      rcases eq_or_lt_of_le hlh with rfl | hlt
      · exact le_rfl
      · exact (ih (by omega) (by omega)).trans (hmono h (by omega))
  unfold evalTileBlock at hok
  simp only [fBeq_eq] at hok
  rw [seedPowS_eq (atIndex unit 256) b (by omega), tileEdge0_eq hu hm b hp0] at hok
  by_cases he0 : Nat.beq (clampEdge (fe (256 * b))) B0 = true
  · rw [ite_eq_left he0] at hok
    injection hok with hres; subst hres
    have hB0 : clampEdge (fe (256 * b)) = B0 := Nat.beq_eq.mp he0
    have hconst : ∀ k < 256, clampEdge (fe (256 * b + k)) = B0 := fun k hk => by
      have ha := hmono_all 0 k (Nat.zero_le _) hk.le
      rw [Nat.add_zero, hB0] at ha
      have hb' : clampEdge (fe (256 * b + k)) ≤ B0 := min_le_left _ _
      exact le_antisymm hb' ha
    have hconst_next : ∀ k < 256, clampEdge (fe (256 * b + k + 1)) = B0 := fun k hk => by
      have ha := hmono_all 0 (k + 1) (Nat.zero_le _) (by omega)
      rw [Nat.add_zero, hB0] at ha
      have hb' : clampEdge (fe (256 * b + k + 1)) ≤ B0 := min_le_left _ _
      exact le_antisymm hb' ha
    constructor
    · symm; unfold word
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      dsimp only
      rw [hconst k hk', hconst_next k hk', Nat.sub_self]; simp
    · intro k hk; dsimp only; rw [hconst k hk, hconst_next k hk, Nat.sub_self]; exact Nat.zero_le _
  · rw [ite_eq_right he0] at hok
    rw [seedPowS_eq (atIndex unit 256) (b + 1) (by omega), tileEdge0_eq hu hm (b + 1) hp1] at hok
    have h48 : ∀ k < 256, fe (256 * b + k) < 2 ^ 48 := fun k hk => by
      dsimp only [fe, fastEdge, ceilProd]
      have hts : tileSize = 256 := by decide
      rw [hts, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hk, Nat.add_zero,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
      have hs1 : (seed b).1 ≤ 2 ^ 153 := by
        have hp' := hp0
        unfold tilePasses at hp'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp'
        exact (ordered_covers (seedPow_covers hu b)).trans hp'.1
      have hk1 : (atIndex unit k).1 ≤ 2 ^ 113 := by
        have hm' := hm
        unfold checkMicro at hm'
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hm'
        exact (ordered_covers (atIndex_covers hu k)).trans (hm'.2 k (by simpa [tileSize] using hk))
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 224)]
      have hmul : (seed b).1 * (atIndex unit k).1 ≤ 2 ^ 266 := by
        rw [show (2 ^ 266 : ℕ) = 2 ^ 153 * 2 ^ 113 by rw [← pow_add]]
        exact Nat.mul_le_mul hs1 hk1
      have h1 : 2 ^ 224 - 1 < 2 ^ 224 := Nat.sub_lt (Nat.two_pow_pos 224) (by decide)
      have h2 : 2 ^ 266 + 2 ^ 224 < 2 ^ 272 := by
        have ha : 2 ^ 266 + 2 ^ 224 < 2 ^ 267 := by
          rw [pow_succ']
          exact Nat.add_lt_add_left (Nat.pow_lt_pow_right (by decide) (by decide)) _
        exact ha.trans (Nat.pow_lt_pow_right (by decide) (by decide))
      rw [show 2 ^ 48 * 2 ^ 224 = 2 ^ 272 by rw [← pow_add]]
      omega
    have hpw : ∀ k < 2 ^ 8,
        (packedTileFast ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast)
          ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast) loWord (seed b).1 >>> (288 * k)) % 2 ^ 288 =
          fe (256 * b + k) := fun k hk => by
      have h256 : (2 ^ 8 : ℕ) = 256 := by decide
      have hk' : k < 256 := by omega
      have hu0 := unpackTile256_getD hu hm b k hk' hp0
      dsimp only [fe, seed]
      rw [← hu0, unpack288_getD 256 _ k hk', packedTileFast_eq]
      rfl
    have hmono' : ∀ k, k + 1 < 2 ^ 8 → clampEdge (fe (256 * b + k)) ≤ clampEdge (fe (256 * b + k + 1)) := by
      have h256 : (2 ^ 8 : ℕ) = 256 := by decide
      intro k hk; exact hmono k (by omega)
    have htop : clampEdge (fe (256 * b + (2 ^ 8 - 1))) ≤ clampEdge (fe (256 * (b + 1))) := by
      rw [show 256 * (b + 1) = 256 * b + 256 by ring]
      exact hmono_all (2 ^ 8 - 1) 256 (by decide) le_rfl
    have h48_ub : ∀ k < 2 ^ 8, fe (256 * b + k) < 2 ^ 48 := fun k hk => by
      have h256 : (2 ^ 8 : ℕ) = 256 := by decide
      exact h48 k (by omega)
    have hok' : evalBlockAdaptive ps maxSpan wTot a1.val a2.val a3.val (2 ^ 48 - 1) 8
        (packedTileFast ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast)
          ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast) loWord (seed b).1)
        (clampEdge (fe (256 * b))) (clampEdge (fe (256 * (b + 1)))) = some res := by
      change evalBlockAdaptive ps maxSpan wTot a1.val a2.val a3.val (2 ^ 48 - 1) 8 _ _ _ = some res
      exact hok
    have hev := evalBlockAdaptive_eq ps specs maxSpan wTot n72 (2 ^ 48 - 1) hps hc hwTot hG hspanCap hqSpan rfl
      (fun j => fe j) 8 (256 * b)
      (packedTileFast ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast)
        ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast) loWord (seed b).1)
      (clampEdge (fe (256 * (b + 1)))) res hpw h48_ub hmono' htop hok'
    have hfn_eq : ∀ k < 256,
        (if (if k + 1 < 2 ^ 8 then clampEdge (fe (256 * b + k + 1)) else clampEdge (fe (256 * (b + 1)))) - clampEdge (fe (256 * b + k)) = 0 then 0 else
          packBatchCell ps (clampEdge (fe (256 * b + k)) + 1)
            (sievedWord (clampEdge (fe (256 * b + k)) + 1) ((if k + 1 < 2 ^ 8 then clampEdge (fe (256 * b + k + 1)) else clampEdge (fe (256 * (b + 1)))) - clampEdge (fe (256 * b + k))))) =
        (if clampEdge (fe (256 * b + k + 1)) - clampEdge (fe (256 * b + k)) = 0 then 0 else
          packBatchCell ps (clampEdge (fe (256 * b + k)) + 1)
            (sievedWord (clampEdge (fe (256 * b + k)) + 1) (clampEdge (fe (256 * b + k + 1)) - clampEdge (fe (256 * b + k))))) := fun k hk => by
      by_cases hk1 : k + 1 < 2 ^ 8
      · rw [ite_eq_left hk1]
      · have h256 : (2 ^ 8 : ℕ) = 256 := by decide
        have hk255 : k = 255 := by omega
        subst hk255
        rw [ite_eq_right hk1, show 256 * (b + 1) = 256 * b + 255 + 1 by ring]
    constructor
    · rw [hev.1, show (2 ^ 8 : ℕ) = 256 by decide]
      dsimp only [fe, seed]
      exact word_congr (2 ^ wTot) 256 _ _ hfn_eq
    · intro k hk
      have h256 : (2 ^ 8 : ℕ) = 256 := by decide
      have h2 := hev.2 k (by omega)
      dsimp only [fe, seed] at h2 ⊢
      by_cases hk1 : k + 1 < 2 ^ 8
      · rw [ite_eq_left hk1] at h2; exact h2
      · have hk255 : k = 255 := by omega
        subst hk255
        rw [ite_eq_right hk1, show 256 * (b + 1) = 256 * b + 255 + 1 by ring] at h2
        exact h2


theorem evalPageTree_eq {M : ℕ} {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (ps specs : List (ℕ × ℕ × ℕ)) (maxSpan wTot n72 : ℕ)
    (hps : ps = specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
    (hc : specsContig 0 specs) (hwTot : wTot = 72 * n72) (hG : (specs.map fun t => t.2.2).sum ≤ 3 * n72)
    (hspanCap : maxSpan ≤ cap) (hqSpan : ∀ q bg gi, (q, bg, gi) ∈ specs → maxSpan ≤ 253 * q)
    (b0 nMax : ℕ) (hnt : b0 + nMax < 16384)
    (hp : ∀ t, b0 ≤ t → t ≤ b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (hmono : ∀ j, 256 * b0 ≤ j → j < 256 * (b0 + nMax) →
      clampEdge (fastEdge unit (atIndex (atIndex unit 256)) j) ≤
      clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (j + 1))) :
    ∀ dT b res, b0 ≤ b → b + 2 ^ dT ≤ b0 + nMax →
      evalPageTree ps maxSpan wTot loWord (2 ^ 288 - 1) (2 ^ 48 - 1)
        ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast)
        (atIndex unit 256) dT b = some res →
      res = word (2 ^ wTot) (2 ^ (8 + dT)) (fun r =>
        let e0 := clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r))
        let e1 := clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r + 1))
        if e1 - e0 = 0 then 0 else packBatchCell ps (e0 + 1) (sievedWord (e0 + 1) (e1 - e0))) ∧
      (∀ r < 2 ^ (8 + dT),
        let e0 := clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r))
        let e1 := clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r + 1))
        e1 - e0 ≤ maxSpan) := by
  intro dT
  induction dT with
  | zero =>
    intro b res hb hbu hok
    rw [evalPageTree_zero] at hok
    simpa only [Nat.pow_zero, Nat.add_zero, show (2 ^ 8 : ℕ) = 256 by decide] using
      evalTileBlock_eq hu hm ps specs maxSpan wTot n72 hps hc hwTot hG hspanCap hqSpan b (by omega)
        (hp b hb (by omega)) (hp (b + 1) (by omega) (by omega))
        (fun k hk => hmono (256 * b + k) (by omega) (by omega)) res hok
  | succ dT ih =>
    intro b res hb hbu hok
    have hlt_cell : ∀ s' n', n' ≤ maxSpan →
        (if n' = 0 then 0 else packBatchCell ps (s' + 1) (sievedWord (s' + 1) n')) < 2 ^ wTot := fun s' n' hn' => by
      split_ifs with h0
      · exact Nat.two_pow_pos _
      · rw [hwTot]
        exact packBatchCell_lt ps specs n72 hps hc hG (hn'.trans hspanCap) fun q bg gi hmem a ha => by
          have hqsp := hqSpan q bg gi hmem
          have hq0 : 0 < q := by omega
          have hcc := cellCount_le_div_succ q (s' + 1) n' a hq0
          have hnd : n' / q ≤ 253 := Nat.div_le_of_le_mul (by omega)
          omega
    rw [evalPageTree_succ] at hok
    dsimp only at hok
    simp only [fBeq_eq, beq_merge_add] at hok
    set half := Nat.shiftLeft 1 dT
    have hhalf : half = 2 ^ dT := by simp [half, Nat.shiftLeft_eq]
    cases hL : evalPageTree ps maxSpan wTot loWord (2 ^ 288 - 1) (2 ^ 48 - 1)
        ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast)
        (atIndex unit 256) dT b with
    | none => rw [hL] at hok; cases hok
    | some lo =>
      rw [hL] at hok
      cases hR : evalPageTree ps maxSpan wTot loWord (2 ^ 288 - 1) (2 ^ 48 - 1)
          ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast)
          (atIndex unit 256) dT (Nat.add b half) with
      | none => rw [hR] at hok; cases hok
      | some hi =>
        rw [hR] at hok
        injection hok with hres; subst hres
        have h2d_eq : 2 ^ (dT + 1) = 2 ^ dT + 2 ^ dT := by rw [Nat.pow_succ']; ring
        have h2d8_eq : 2 ^ (8 + (dT + 1)) = 2 ^ (8 + dT) + 2 ^ (8 + dT) := by
          rw [show 8 + (dT + 1) = (8 + dT) + 1 by ring, Nat.pow_succ']; ring
        have ihL := ih b lo hb (by omega) hL
        have ihR := ih (b + 2 ^ dT) hi (by omega) (by omega) (by simpa [hhalf] using hR)
        have hsp_r : ∀ r < 2 ^ (8 + (dT + 1)),
            (let e0 := clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r))
             let e1 := clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r + 1))
             e1 - e0) ≤ maxSpan := fun r hr => by
          have h256d : 2 ^ (8 + dT) = 256 * 2 ^ dT := by rw [pow_add, show (2 ^ 8 : ℕ) = 256 by decide]
          by_cases hrL : r < 2 ^ (8 + dT)
          · exact ihL.2 r hrL
          · have hrR := ihR.2 (r - 2 ^ (8 + dT)) (by rw [h2d8_eq] at hr; omega)
            rw [show 256 * (b + 2 ^ dT) + (r - 2 ^ (8 + dT)) = 256 * b + r by rw [h256d] at hrL ⊢; omega] at hrR
            exact hrR
        refine ⟨?_, hsp_r⟩
        have hcomb : Nat.add lo (Nat.shiftLeft hi (Nat.mul wTot (Nat.mul 256 half))) =
            lo + hi * 2 ^ (wTot * 2 ^ (8 + dT)) := by
          have hpow : 256 * half = 2 ^ (8 + dT) := by
            rw [hhalf, pow_add, show (2 ^ 8 : ℕ) = 256 by decide]
          change Nat.add lo (hi <<< (wTot * (256 * half))) = _
          rw [Nat.add_eq, Nat.shiftLeft_eq, hpow]
        rw [hcomb, ihL.1, ihR.1]
        have hfn_r : ∀ r < 2 ^ (8 + dT),
            (if clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * (b + 2 ^ dT) + r + 1)) -
                clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * (b + 2 ^ dT) + r)) = 0 then 0 else
              packBatchCell ps (clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * (b + 2 ^ dT) + r)) + 1)
                (sievedWord (clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * (b + 2 ^ dT) + r)) + 1)
                  (clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * (b + 2 ^ dT) + r + 1)) -
                    clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * (b + 2 ^ dT) + r))))) =
            (if clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + (r + 2 ^ (8 + dT)) + 1)) -
                clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + (r + 2 ^ (8 + dT)))) = 0 then 0 else
              packBatchCell ps (clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + (r + 2 ^ (8 + dT)))) + 1)
                (sievedWord (clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + (r + 2 ^ (8 + dT)))) + 1)
                  (clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + (r + 2 ^ (8 + dT)) + 1)) -
                    clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + (r + 2 ^ (8 + dT))))))) := fun r _ => by
          rw [show 256 * (b + 2 ^ dT) + r = 256 * b + (r + 2 ^ (8 + dT)) by
            rw [pow_add, show (2 ^ 8 : ℕ) = 256 by decide]; ring]
        rw [word_congr (2 ^ wTot) (2 ^ (8 + dT)) _ _ hfn_r, show 8 + (dT + 1) = (8 + dT) + 1 by ring]
        exact evalBlock_concat wTot (8 + dT) _ (fun r hr => hlt_cell _ _ (hsp_r r (by simpa [show 8 + (dT + 1) = (8 + dT) + 1 by ring] using hr)))


-- Wrap cell fn cleanly for batch extraction
def batchCellGroupVal (specs : List (ℕ × ℕ × ℕ)) (seed : ℕ → ℕ × ℕ) (unit : ℕ × ℕ) (rIdx g : ℕ) : ℕ :=
  let e0 := clampEdge (fastEdge unit seed rIdx)
  let e1 := clampEdge (fastEdge unit seed (rIdx + 1))
  if e1 - e0 = 0 then 0 else batchGroupCell specs (e0 + 1) (e1 - e0) g


theorem batchCellGroupVal_lt (specs : List (ℕ × ℕ × ℕ)) (seed : ℕ → ℕ × ℕ) (unit : ℕ × ℕ)
    (rIdx g maxSpan : ℕ) (hsp : clampEdge (fastEdge unit seed (rIdx + 1)) - clampEdge (fastEdge unit seed rIdx) ≤ maxSpan)
    (hqSpan : ∀ q bg gi, (q, bg, gi) ∈ specs → 1 < q ∧ maxSpan ≤ 253 * q) :
    batchCellGroupVal specs seed unit rIdx g < 2 ^ 24 := by
  unfold batchCellGroupVal
  dsimp only
  split_ifs with h0
  · decide
  · refine batchGroupCell_lt specs _ _ g fun q bg gi hm a _ => ?_
    obtain ⟨hq1, hqsp⟩ := hqSpan q bg gi hm
    have hcc := cellCount_le_div_succ q (clampEdge (fastEdge unit seed rIdx) + 1)
      (clampEdge (fastEdge unit seed (rIdx + 1)) - clampEdge (fastEdge unit seed rIdx)) a (by omega)
    have hnd : (clampEdge (fastEdge unit seed (rIdx + 1)) - clampEdge (fastEdge unit seed rIdx)) / q ≤ 253 :=
      Nat.div_le_of_le_mul (hsp.trans (hqsp.trans (le_of_eq (mul_comm 253 q))))
    omega


theorem batchGroupCell_ge_sum (cur : ℕ) (specs : List (ℕ × ℕ × ℕ)) (hc : specsContig cur specs)
    (s n g : ℕ) (hge : cur + (specs.map fun t => t.2.2).sum ≤ g) :
    batchGroupCell specs s n g = 0 := by
  induction specs generalizing cur with
  | nil => simp [batchGroupCell]
  | cons hd rest ih =>
    rcases hd with ⟨q0, bg0, gi0⟩
    rcases hc with ⟨_, hbg0, _, hcre⟩
    simp only [List.map_cons, List.sum_cons] at hge
    unfold batchGroupCell
    rw [ite_eq_right (by omega)]
    exact ih (cur + gi0) hcre (by omega)


theorem specsContig_mem_props (cur : ℕ) (specs : List (ℕ × ℕ × ℕ)) (hc : specsContig cur specs)
    {q bg gi : ℕ} (hmem : (q, bg, gi) ∈ specs) :
    1 < q ∧ cur ≤ bg ∧ gi = (q + 1) / 3 ∧ bg + gi ≤ cur + (specs.map fun t => t.2.2).sum := by
  induction specs generalizing cur with
  | nil => simp at hmem
  | cons hd rest ih =>
    rcases hd with ⟨q0, bg0, gi0⟩
    rcases hc with ⟨hq0, hbg0, hgi0, hcre⟩
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hmem with h1 | h2
    · cases h1
      refine ⟨hq0, le_of_eq hbg0.symm, hgi0, ?_⟩
      rw [hbg0]
      exact Nat.add_le_add_left (Nat.le_add_right _ _) _
    · obtain ⟨h1, h2', h3, h4⟩ := ih (cur + gi0) hcre h2
      exact ⟨h1, by omega, h3, by omega⟩


theorem evalPageSplit_eq {M : ℕ} {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (ps specs : List (ℕ × ℕ × ℕ)) (maxSpan n72 : ℕ)
    (hps : ps = specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
    (hc : specsContig 0 specs) (hG : (specs.map fun t => t.2.2).sum ≤ 3 * n72) (hn72 : 1 ≤ n72) (hn72_ub : n72 ≤ 128)
    (hspanCap : maxSpan ≤ cap) (hqSpan : ∀ q bg gi, (q, bg, gi) ∈ specs → 1 < q ∧ maxSpan ≤ 253 * q)
    (b0 nMax : ℕ) (hnt : b0 + nMax < 16384)
    (hp : ∀ t, b0 ≤ t → t ≤ b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (hmono : ∀ j, 256 * b0 ≤ j → j < 256 * (b0 + nMax) →
      clampEdge (fastEdge unit (atIndex (atIndex unit 256)) j) ≤
      clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (j + 1)))
    (dTile b pgW : ℕ) (hb : b0 ≤ b) (hbu : b + 2 ^ dTile ≤ b0 + nMax)
    (hpg : evalPageTree ps maxSpan (72 * n72) loWord (2 ^ 288 - 1) (2 ^ 48 - 1)
      ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast)
      (atIndex unit 256) dTile b = some pgW) :
    let seed := atIndex (atIndex unit 256)
    let gs := split72Run (mkSplit72Plan (8 + dTile) n72) pgW
    gs.length = 3 * n72 ∧
    (∀ g < 3 * n72, gs.getD g 0 = word (2 ^ 27) (2 ^ (8 + dTile)) (fun r => batchCellGroupVal specs seed unit (256 * b + r) g)) ∧
    (∀ r < 2 ^ (8 + dTile), clampEdge (fastEdge unit seed (256 * b + r + 1)) - clampEdge (fastEdge unit seed (256 * b + r)) ≤ maxSpan) := by
  have hev := evalPageTree_eq hu hm ps specs maxSpan (72 * n72) n72 hps hc rfl hG hspanCap
    (fun q bg gi hm => (hqSpan q bg gi hm).2) b0 nMax hnt hp hmono dTile b pgW hb hbu hpg
  let seed := atIndex (atIndex unit 256)
  let F : ℕ → ℕ := fun r =>
    let e0 := clampEdge (fastEdge unit seed (256 * b + r))
    let e1 := clampEdge (fastEdge unit seed (256 * b + r + 1))
    if e1 - e0 = 0 then 0 else
      word (2 ^ 24) (specs.map fun t => t.2.2).sum (fun g => batchGroupCell specs (e0 + 1) (e1 - e0) g)
  have hF_eq : ∀ r < 2 ^ (8 + dTile),
      (let e0 := clampEdge (fastEdge unit seed (256 * b + r))
       let e1 := clampEdge (fastEdge unit seed (256 * b + r + 1))
       if e1 - e0 = 0 then 0 else packBatchCell ps (e0 + 1) (sievedWord (e0 + 1) (e1 - e0))) = F r := fun r hr => by
    dsimp only [F, seed]
    split_ifs with h0
    · rfl
    · have hsp := hev.2 r hr
      dsimp only at hsp
      unfold packBatchCell
      rw [hps, ← segF_eq_sieved _ _ (hsp.trans hspanCap), packBatchCell_eq specs 0 _ _ hc (hsp.trans hspanCap)
        (fun q bg gi hmem a ha => by
          obtain ⟨hq1, hqsp⟩ := hqSpan q bg gi hmem
          have hcc := cellCount_le_div_succ q (clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r)) + 1)
            (clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r + 1)) - clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r))) a (by omega)
          have hnd : (clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r + 1)) - clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r))) / q ≤ 253 :=
            Nat.div_le_of_le_mul (hsp.trans (hqsp.trans (le_of_eq (mul_comm 253 q))))
          omega) 0]
      simp [Nat.add_comm]
  have hF_lt : ∀ r < 2 ^ (8 + dTile), F r < 2 ^ (72 * n72) := fun r hr => by
    dsimp only [F, seed]
    split_ifs with h0
    · exact Nat.two_pow_pos _
    · have hsp := hev.2 r hr
      dsimp only at hsp
      refine (word_lt_two_pow 24 _ _ fun g _ => batchGroupCell_lt specs _ _ g fun q bg gi hmem a _ => ?_).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))
      obtain ⟨hq1, hqsp⟩ := hqSpan q bg gi hmem
      have hcc := cellCount_le_div_succ q (clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r)) + 1)
        (clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r + 1)) - clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r))) a (by omega)
      have hnd : (clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r + 1)) - clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r))) / q ≤ 253 :=
        Nat.div_le_of_le_mul (hsp.trans (hqsp.trans (le_of_eq (mul_comm 253 q))))
      omega
  have hpg_F : pgW = word (2 ^ (72 * n72)) (2 ^ (8 + dTile)) F := by
    rw [hev.1]; exact word_congr (2 ^ (72 * n72)) (2 ^ (8 + dTile)) _ F hF_eq
  rw [hpg_F]
  have hs72 := split72Run_eq (8 + dTile) 7 n72 F hn72 (by simpa using hn72_ub) hF_lt
  refine ⟨hs72.1, fun g hg => ?_, hev.2⟩
  unfold mkSplit72Plan
  rw [hs72.2 g hg]
  apply word_congr; intro r hr
  dsimp only [F, batchCellGroupVal]
  split_ifs with h0
  · simp
  · have hsp := hev.2 r hr
    dsimp only at hsp
    have h24 := word_group_24_lt_72 n72 (specs.map fun t => t.2.2).sum
      (fun g' => batchGroupCell specs (clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r)) + 1)
        (clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r + 1)) - clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r))) g')
      hG (fun g' _ => batchGroupCell_lt specs _ _ g' fun q bg gi hmem a _ => by
        obtain ⟨hq1, hqsp⟩ := hqSpan q bg gi hmem
        have hcc := cellCount_le_div_succ q (clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r)) + 1)
          (clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r + 1)) - clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r))) a (by omega)
        have hnd : (clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r + 1)) - clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r))) / q ≤ 253 :=
          Nat.div_le_of_le_mul (hsp.trans (hqsp.trans (le_of_eq (mul_comm 253 q))))
        omega) g hg
    rw [h24]
    by_cases hlt : g < (specs.map fun t => t.2.2).sum
    · rw [ite_eq_left hlt]
    · rw [ite_eq_right hlt]
      exact (batchGroupCell_ge_sum 0 specs hc _ _ g (by simpa using Nat.le_of_not_lt hlt)).symm


theorem evalBatchPages_eq {M : ℕ} {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (ps specs : List (ℕ × ℕ × ℕ)) (maxSpan n72 : ℕ)
    (hps : ps = specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
    (hc : specsContig 0 specs) (hG : (specs.map fun t => t.2.2).sum ≤ 3 * n72) (hn72 : 1 ≤ n72) (hn72_ub : n72 ≤ 128)
    (hspanCap : maxSpan ≤ cap) (hqSpan : ∀ q bg gi, (q, bg, gi) ∈ specs → 1 < q ∧ maxSpan ≤ 253 * q)
    (b0 nMax : ℕ) (hnt : b0 + nMax < 16384)
    (hp : ∀ t, b0 ≤ t → t ≤ b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (hmono : ∀ j, 256 * b0 ≤ j → j < 256 * (b0 + nMax) →
      clampEdge (fastEdge unit (atIndex (atIndex unit 256)) j) ≤
      clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (j + 1)))
    (dTile : ℕ) :
    ∀ k mDone acc bCur res,
      b0 + (mDone + k) * 2 ^ dTile ≤ b0 + nMax →
      (0 < k → bCur = b0 + (k - 1) * 2 ^ dTile) →
      (mDone = 0 → acc = []) →
      (0 < mDone → acc.length = 3 * n72 ∧
        ∀ g < 3 * n72, acc.getD g 0 = word (2 ^ 27) (mDone * 2 ^ (8 + dTile))
          (fun r => batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * (b0 + k * 2 ^ dTile) + r) g)) →
      (∀ r < mDone * 2 ^ (8 + dTile),
        clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * (b0 + k * 2 ^ dTile) + r + 1)) -
          clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * (b0 + k * 2 ^ dTile) + r)) ≤ maxSpan) →
      evalBatchPages ps maxSpan (72 * n72) loWord (2 ^ 288 - 1) (2 ^ 48 - 1)
        ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast)
        (atIndex unit 256) dTile (mkSplit72Plan (8 + dTile) n72) (27 * 2 ^ (8 + dTile)) k bCur acc = some res →
      res.length = (if k + mDone = 0 then 0 else 3 * n72) ∧
      (∀ g < 3 * n72, res.getD g 0 = word (2 ^ 27) ((k + mDone) * 2 ^ (8 + dTile))
        (fun r => batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * b0 + r) g)) ∧
      (∀ r < (k + mDone) * 2 ^ (8 + dTile),
        clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b0 + r + 1)) -
          clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b0 + r)) ≤ maxSpan) := by
  intro k
  induction k with
  | zero =>
    intro mDone acc bCur res hbd _ hm0 hacc hsp hok
    unfold evalBatchPages at hok
    injection hok with hr; subst hr
    simp only [Nat.zero_add]
    by_cases hm : mDone = 0
    · subst hm; simp [hm0 rfl, word]
    · have ha := hacc (Nat.pos_of_ne_zero hm)
      simp only [hm, ↓reduceIte, Nat.zero_add, Nat.zero_mul, Nat.add_zero] at ha ⊢
      exact ⟨ha.1, ha.2, by simpa only [Nat.zero_mul, Nat.add_zero] using hsp⟩
  | succ k ih =>
    intro mDone acc bCur res hbd hbCur hm0 hacc hsp hok
    unfold evalBatchPages at hok
    have hbCur0 := hbCur (Nat.succ_pos k)
    have hb_ge : b0 ≤ bCur := by rw [hbCur0]; exact Nat.le_add_right _ _
    have hb_le : bCur + 2 ^ dTile ≤ b0 + nMax := by
      rw [hbCur0, show k + 1 - 1 = k by omega]
      have hk1 : k + 1 ≤ mDone + (k + 1) := Nat.le_add_left _ _
      nlinarith
    cases hpg : evalPageTree ps maxSpan (72 * n72) loWord (2 ^ 288 - 1) (2 ^ 48 - 1)
        ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast)
        (atIndex unit 256) dTile bCur with
    | none => rw [hpg] at hok; cases hok
    | some pgW =>
      rw [hpg] at hok
      simp only [forceN_eq, forceListN_eq] at hok
      have hps_eq := evalPageSplit_eq hu hm ps specs maxSpan n72 hps hc hG hn72 hn72_ub hspanCap hqSpan
        b0 nMax hnt hp hmono dTile bCur pgW hb_ge hb_le hpg
      set gs := split72Run (mkSplit72Plan (8 + dTile) n72) pgW
      set nextAcc := if acc.isEmpty then gs else mergeSplitPages (27 * 2 ^ (8 + dTile)) gs acc
      have hnext_len : nextAcc.length = 3 * n72 := by
        dsimp [nextAcc]
        by_cases hem : acc.isEmpty = true
        · simp [hem, hps_eq.1]
        · have hmpos : 0 < mDone := by
            by_contra hmz
            simp [hm0 (by omega)] at hem
          have ha := hacc hmpos
          simp only [hem, Bool.false_eq_true, ↓reduceIte]
          clear hem hm0 hok hpg hbd hb_le hb_ge hacc hsp
          have hgl : gs.length = acc.length := by rw [hps_eq.1, ha.1]
          have hmlen : ∀ (xs ys : List ℕ), xs.length = ys.length → (mergeSplitPages (27 * 2 ^ (8 + dTile)) xs ys).length = xs.length := by
            intro xs
            induction xs with
            | nil => intro ys hy; cases ys <;> simp [mergeSplitPages] at hy ⊢
            | cons a as iha =>
              intro ys hy; cases ys with
              | nil => simp at hy
              | cons b bs =>
                simp only [List.length_cons, Nat.add_right_cancel_iff] at hy
                simp [mergeSplitPages, iha bs hy]
          rw [hmlen gs acc hgl, hps_eq.1]
      have hnext_get : ∀ g < 3 * n72, nextAcc.getD g 0 = word (2 ^ 27) ((mDone + 1) * 2 ^ (8 + dTile))
          (fun r => batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (256 * (b0 + k * 2 ^ dTile) + r) g) := by
        intro g hg
        have hbCur' : bCur = b0 + k * 2 ^ dTile := by rw [hbCur (Nat.succ_pos k)]; simp
        dsimp [nextAcc]
        by_cases hem : acc.isEmpty = true
        · have hmz : mDone = 0 := by
            by_contra hmpos
            have ha := hacc (Nat.pos_of_ne_zero hmpos)
            cases acc with
            | nil => simp at ha; omega
            | cons _ _ => simp at hem
          subst hmz
          simp only [hem, ↓reduceIte, Nat.zero_add, Nat.one_mul]
          rw [← hbCur']; exact hps_eq.2.1 g hg
        · have hmpos : 0 < mDone := by
            by_contra hm0'; simp [hm0 (by omega)] at hem
          have ha := hacc hmpos
          rw [ite_eq_right (by simp [hem]), mergeSplitPages_getD _ gs acc g (by rw [hps_eq.1, ha.1]) (by rw [hps_eq.1]; exact hg)]
          rw [hps_eq.2.1 g hg, ha.2 g hg, hbCur']
          conv_rhs =>
            rw [show (mDone + 1) * 2 ^ (8 + dTile) = 2 ^ (8 + dTile) + mDone * 2 ^ (8 + dTile) by ring,
              show (134217728 : ℕ) = 2 ^ 27 by decide,
              word_split (2 ^ 27) (2 ^ (8 + dTile)) (mDone * 2 ^ (8 + dTile)),
              ← pow_mul, mul_comm (2 ^ (27 * 2 ^ (8 + dTile)))]
          refine congrArg₂ (· + ·) rfl (congrArg (· * 2 ^ (27 * 2 ^ (8 + dTile))) ?_)
          apply word_congr; intro r _
          have h256 : 2 ^ (8 + dTile) = 256 * 2 ^ dTile := by rw [pow_add, show (2 ^ 8 : ℕ) = 256 by decide]
          rw [h256]
          congr 1
          rw [show 256 * (b0 + (k + 1) * 2 ^ dTile) + r = 256 * (b0 + k * 2 ^ dTile) + (256 * 2 ^ dTile + r) by ring]
      have hnext_sp : ∀ r < (mDone + 1) * 2 ^ (8 + dTile),
          clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * (b0 + k * 2 ^ dTile) + r + 1)) -
            clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * (b0 + k * 2 ^ dTile) + r)) ≤ maxSpan := by
        intro r hr
        have hbCur' : bCur = b0 + k * 2 ^ dTile := by rw [hbCur (Nat.succ_pos k)]; simp
        by_cases hr1 : r < 2 ^ (8 + dTile)
        · rw [← hbCur']; exact hps_eq.2.2 r hr1
        · have hsp' := hsp (r - 2 ^ (8 + dTile)) (by
            have h1 : (mDone + 1) * 2 ^ (8 + dTile) = mDone * 2 ^ (8 + dTile) + 2 ^ (8 + dTile) := by ring
            omega)
          have h256 : 2 ^ (8 + dTile) = 256 * 2 ^ dTile := by rw [pow_add, show (2 ^ 8 : ℕ) = 256 by decide]
          have hidx : 256 * (b0 + (k + 1) * 2 ^ dTile) + (r - 2 ^ (8 + dTile)) = 256 * (b0 + k * 2 ^ dTile) + r := by
            rw [h256] at hr1 ⊢; ring_nf; omega
          rwa [hidx] at hsp'
      have hrec := ih (mDone + 1) nextAcc (Nat.sub bCur (Nat.shiftLeft 1 dTile)) res
        (by rw [show mDone + 1 + k = mDone + (k + 1) by omega]; exact hbd)
        (fun hkpos => by
          have hk' : 0 < k := hkpos
          change bCur - Nat.shiftLeft 1 dTile = _
          rw [hbCur (Nat.succ_pos k), show Nat.shiftLeft 1 dTile = 2 ^ dTile by simp [Nat.shiftLeft_eq],
            show k + 1 - 1 = k by omega]
          obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk'.ne'
          rw [Nat.succ_sub_one, Nat.succ_mul, ← Nat.add_assoc, Nat.add_sub_cancel])
        (fun h => by omega) (fun _ => ⟨hnext_len, hnext_get⟩) hnext_sp hok
      rw [show k + (mDone + 1) = k + 1 + mDone by omega] at hrec
      exact hrec


def trimBatchBank (skip0 mLenB24 : ℕ) (bank : List ℕ) : List ℕ :=
  forceN (Nat.mul 27 skip0) fun sh =>
  forceN mLenB24 fun mLenB24 =>
  bank.map fun w => Nat.land (Nat.shiftRight w sh) mLenB24


def extractRes (bank : List ℕ) (baseGrp mLenB a : ℕ) : ℕ :=
  let gi := Nat.add baseGrp (Nat.div (Nat.sub a 1) 3)
  let l := Nat.mod (Nat.sub a 1) 3
  Nat.land (Nat.shiftRight (bank.getD gi 0) (Nat.mul 8 l)) mLenB


theorem trimBatchBank_eq (specs : List (ℕ × ℕ × ℕ)) (seed : ℕ → ℕ × ℕ) (unit : ℕ × ℕ)
    (b0 nPages dTile off skip0 lenB n72 maxSpan : ℕ)
    (hoff : off = 256 * b0 + skip0)
    (hcov : skip0 + lenB ≤ nPages * 2 ^ (8 + dTile))
    (hqSpan : ∀ q bg gi, (q, bg, gi) ∈ specs → 1 < q ∧ maxSpan ≤ 253 * q)
    (bank : List ℕ) (hbank_len : bank.length = 3 * n72)
    (hbank_get : ∀ g < 3 * n72, bank.getD g 0 = word (2 ^ 27) (nPages * 2 ^ (8 + dTile))
      (fun r => batchCellGroupVal specs seed unit (256 * b0 + r) g))
    (hsp : ∀ r < nPages * 2 ^ (8 + dTile),
      clampEdge (fastEdge unit seed (256 * b0 + r + 1)) - clampEdge (fastEdge unit seed (256 * b0 + r)) ≤ maxSpan) :
    let tb := trimBatchBank skip0 (fastOnes 27 lenB * (2 ^ 24 - 1)) bank
    tb.length = 3 * n72 ∧
    ∀ g < 3 * n72, tb.getD g 0 = word (2 ^ 27) lenB (fun r => batchCellGroupVal specs seed unit (off + r) g) := by
  dsimp only
  unfold trimBatchBank
  rw [forceN_eq, forceN_eq]
  refine ⟨by simp [hbank_len], fun g hg => ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega),
    Option.map_some, Option.getD_some]
  have hget : bank[g]'(by omega) = bank.getD g 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [hget, hbank_get g hg]
  change Nat.land (word (2 ^ 27) (nPages * 2 ^ (8 + dTile)) _ >>> (27 * skip0)) (fastOnes 27 lenB * (2 ^ 24 - 1)) = _
  have h24 : ∀ r < nPages * 2 ^ (8 + dTile), batchCellGroupVal specs seed unit (256 * b0 + r) g < 2 ^ 24 :=
    fun r hr => batchCellGroupVal_lt specs seed unit (256 * b0 + r) g maxSpan (hsp r hr) hqSpan
  have h27 : ∀ r < nPages * 2 ^ (8 + dTile), batchCellGroupVal specs seed unit (256 * b0 + r) g < 2 ^ 27 :=
    fun r hr => (h24 r hr).trans (by decide)
  have hshr : (word (2 ^ 27) (nPages * 2 ^ (8 + dTile)) (fun r => batchCellGroupVal specs seed unit (256 * b0 + r) g)) >>> (27 * skip0) =
      word (2 ^ 27) (lenB + (nPages * 2 ^ (8 + dTile) - (skip0 + lenB))) (fun r => batchCellGroupVal specs seed unit (off + r) g) := by
    conv_lhs =>
      rw [show nPages * 2 ^ (8 + dTile) = skip0 + (lenB + (nPages * 2 ^ (8 + dTile) - (skip0 + lenB))) by omega]
    rw [shiftRight_mul_word_split 27 skip0 _ _ (fun r hr => h27 r (by omega))]
    apply word_congr; intro r _; rw [hoff, Nat.add_assoc]
  rw [hshr]
  have hf_ext : ∀ r < lenB + (nPages * 2 ^ (8 + dTile) - (skip0 + lenB)),
      batchCellGroupVal specs seed unit (off + r) g < 2 ^ 27 := fun r hr => by
    rw [hoff, Nat.add_assoc]; exact h27 (skip0 + r) (by omega)
  have hm_w : fastOnes 27 lenB * (2 ^ 24 - 1) =
      word (2 ^ 27) (lenB + (nPages * 2 ^ (8 + dTile) - (skip0 + lenB))) (fun r => if r < lenB then 2 ^ 24 - 1 else 0) := by
    rw [← word_zero_tail (2 ^ 27) lenB _ _ (Nat.le_add_right _ _) (fun k hk _ => ite_eq_right (by omega))]
    rw [fastOnes_eq]
    unfold word; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr => ?_
    dsimp only
    rw [ite_eq_left (Finset.mem_range.mp hr)]; ring
  change word (2 ^ 27) (lenB + (nPages * 2 ^ (8 + dTile) - (skip0 + lenB))) _ &&&
      (fastOnes 27 lenB * (2 ^ 24 - 1)) = _
  rw [hm_w]
  have h1 : ∀ r < lenB, batchCellGroupVal specs seed unit (off + r) g < 2 ^ 24 := fun r hr => by
    rw [hoff, Nat.add_assoc]; exact h24 (skip0 + r) (by omega)
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_and, Bmor10797aCore.word_testBit 27 (lenB + (nPages * 2 ^ (8 + dTile) - (skip0 + lenB))) _ hf_ext t,
    Bmor10797aCore.word_testBit 27 (lenB + (nPages * 2 ^ (8 + dTile) - (skip0 + lenB))) _ (fun r _ => by split_ifs <;> decide) t]
  by_cases ht : t < 27 * lenB
  · have hlt2 : t < 27 * (lenB + (nPages * 2 ^ (8 + dTile) - (skip0 + lenB))) := by omega
    have hdiv : t / 27 < lenB := (Nat.div_lt_iff_lt_mul (by decide : 0 < 27)).mpr (by rw [mul_comm]; exact ht)
    rw [Bmor10797aCore.word_testBit 27 lenB _ (fun r hr => (h1 r hr).trans (by decide)) t,
      ite_eq_left hlt2, ite_eq_left hlt2, ite_eq_left ht, ite_eq_left hdiv]
    by_cases hm24 : t % 27 < 24
    · have htb : (2 ^ 24 - 1).testBit (t % 27) = true := by rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hm24
      rw [htb, hoff, Nat.add_assoc]
      simp
    · have htb : (2 ^ 24 - 1).testBit (t % 27) = false := by rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false hm24
      have hb24 : (batchCellGroupVal specs seed unit (off + t / 27) g).testBit (t % 27) = false :=
        Nat.testBit_lt_two_pow ((h1 (t / 27) hdiv).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [htb, hb24]
  · rw [Bmor10797aCore.word_testBit 27 lenB _ (fun r hr => (h1 r hr).trans (by decide)) t, ite_eq_right ht]
    by_cases hlt2 : t < 27 * (lenB + (nPages * 2 ^ (8 + dTile) - (skip0 + lenB)))
    · have hdiv : ¬ t / 27 < lenB := fun h => ht (by have := Nat.div_add_mod t 27; omega)
      simp [hlt2, hdiv]
    · simp [hlt2]


theorem extractRes_eq {M : ℕ} (hM : 0 < M) {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (specs : List (ℕ × ℕ × ℕ)) (hc : specsContig 0 specs)
    (n72 off lenB b0 nMax maxSpan : ℕ) (hG : (specs.map fun t => t.2.2).sum ≤ 3 * n72)
    (hfe_rng : ∀ r < lenB, b0 ≤ (off + r) / 256 ∧ (off + r) / 256 < b0 + nMax ∧
      b0 ≤ (off + r + 1) / 256 ∧ (off + r + 1) / 256 < b0 + nMax)
    (hp : ∀ t, b0 ≤ t → t < b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (tb : List ℕ) (htb_len : tb.length = 3 * n72)
    (htb_get : ∀ g < 3 * n72, tb.getD g 0 = word (2 ^ 27) lenB (fun r => batchCellGroupVal specs (atIndex (atIndex unit 256)) unit (off + r) g))
    (hqSpan : ∀ q bg gi, (q, bg, gi) ∈ specs → 1 < q ∧ maxSpan ≤ 253 * q)
    (hsp : ∀ r < lenB, clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (off + r + 1)) -
      clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (off + r)) ≤ maxSpan)
    (hoff_pos : ∀ r < lenB, 1 ≤ off + r)
    (q baseGrp gi : ℕ) (hmem : (q, baseGrp, gi) ∈ specs)
    (a : ℕ) (ha1 : 1 ≤ a) (haq : a < q) :
    extractRes tb baseGrp (fastOnes 27 lenB * 255) a =
      word (2 ^ 27) lenB (fun r => count q wheel B0 (logBin M) 1 a (off + r)) ∧
    ∀ r < lenB, count q wheel B0 (logBin M) 1 a (off + r) < 256 := by
  let seed := atIndex (atIndex unit 256)
  obtain ⟨hq1, _, hgi_eq, hbg_le⟩ := specsContig_mem_props 0 specs hc hmem
  have hgp_lt : (a - 1) / 3 < gi := by rw [hgi_eq]; omega
  have hgi_lt : baseGrp + (a - 1) / 3 < 3 * n72 := by omega
  have hcc_row : ∀ r < lenB,
      let e0 := clampEdge (fastEdge unit seed (off + r))
      let e1 := clampEdge (fastEdge unit seed (off + r + 1))
      cellCount q (e0 + 1) (e1 - e0) a = count q wheel B0 (logBin M) 1 a (off + r) := fun r hr => by
    have hrng := hfe_rng r hr
    have hfe0 : ∀ n, 0 < n → (fastEdge unit seed (off + r) ≤ n ↔ off + r ≤ logBin M n) := fun n hn =>
      fastEdge_le_index hM hu hm (seedPow_covers hu) (by simpa [tileSize] using hp _ hrng.1 hrng.2.1) hn
    have hfe1 : ∀ n, 0 < n → (fastEdge unit seed (off + r + 1) ≤ n ↔ off + r + 1 ≤ logBin M n) := fun n hn =>
      fastEdge_le_index hM hu hm (seedPow_covers hu) (by simpa [tileSize] using hp _ hrng.2.2.1 hrng.2.2.2) hn
    exact cell_row_s1 B0_pos haq (hoff_pos r hr) hfe0 hfe1
  have hlt255 : ∀ r < lenB, ∀ b < q,
      let e0 := clampEdge (fastEdge unit seed (off + r))
      let e1 := clampEdge (fastEdge unit seed (off + r + 1))
      cellCount q (e0 + 1) (e1 - e0) b < 255 := fun r hr b _ => by
    dsimp only
    have hcc := cellCount_le_div_succ q (clampEdge (fastEdge unit seed (off + r)) + 1)
      (clampEdge (fastEdge unit seed (off + r + 1)) - clampEdge (fastEdge unit seed (off + r))) b (by omega)
    have hnd : (clampEdge (fastEdge unit seed (off + r + 1)) - clampEdge (fastEdge unit seed (off + r))) / q ≤ 253 := by
      have hsp1 : clampEdge (fastEdge unit seed (off + r + 1)) - clampEdge (fastEdge unit seed (off + r)) ≤ maxSpan := hsp r hr
      have hqsp : maxSpan ≤ 253 * q := (hqSpan q baseGrp gi hmem).2
      exact Nat.div_le_of_le_mul (hsp1.trans (hqsp.trans (le_of_eq (mul_comm 253 q))))
    omega
  have hlt256 : ∀ r < lenB, count q wheel B0 (logBin M) 1 a (off + r) < 256 := fun r hr => by
    rw [← hcc_row r hr]
    exact (hlt255 r hr a haq).trans (by decide)
  refine ⟨?_, hlt256⟩
  have hgrp : tb.getD (baseGrp + (a - 1) / 3) 0 = word (2 ^ 27) lenB (fun r =>
      (if 3 * ((a - 1) / 3) + 1 < q then count q wheel B0 (logBin M) 1 (3 * ((a - 1) / 3) + 1) (off + r) else 0) +
      2 ^ 8 * (if 3 * ((a - 1) / 3) + 2 < q then count q wheel B0 (logBin M) 1 (3 * ((a - 1) / 3) + 2) (off + r) else 0) +
      2 ^ 16 * (if 3 * ((a - 1) / 3) + 3 < q then count q wheel B0 (logBin M) 1 (3 * ((a - 1) / 3) + 3) (off + r) else 0)) := by
    rw [htb_get _ hgi_lt]
    apply word_congr; intro r hr
    unfold batchCellGroupVal
    have hrng := hfe_rng r hr
    have hfe0 : ∀ n, 0 < n → (fastEdge unit seed (off + r) ≤ n ↔ off + r ≤ logBin M n) := fun n hn =>
      fastEdge_le_index hM hu hm (seedPow_covers hu) (by simpa [tileSize] using hp _ hrng.1 hrng.2.1) hn
    have hfe1 : ∀ n, 0 < n → (fastEdge unit seed (off + r + 1) ≤ n ↔ off + r + 1 ≤ logBin M n) := fun n hn =>
      fastEdge_le_index hM hu hm (seedPow_covers hu) (by simpa [tileSize] using hp _ hrng.2.2.1 hrng.2.2.2) hn
    dsimp only
    by_cases h0 : clampEdge (fastEdge unit seed (off + r + 1)) - clampEdge (fastEdge unit seed (off + r)) = 0
    · rw [ite_eq_left h0]
      have hc0 : ∀ b < q, count q wheel B0 (logBin M) 1 b (off + r) = 0 := fun b hb => by
        rw [← cell_row_s1 B0_pos hb (hoff_pos r hr) hfe0 hfe1]
        change cellCount q (clampEdge (fastEdge unit seed (off + r)) + 1)
          (clampEdge (fastEdge unit seed (off + r + 1)) - clampEdge (fastEdge unit seed (off + r))) b = 0
        rw [h0]
        simp [cellCount]
      have hf1 : (if 3 * ((a - 1) / 3) + 1 < q then count q wheel B0 (logBin M) 1 (3 * ((a - 1) / 3) + 1) (off + r) else 0) = 0 := by
        by_cases h1 : 3 * ((a - 1) / 3) + 1 < q
        · rw [ite_eq_left h1]; exact hc0 _ h1
        · rw [ite_eq_right h1]
      have hf2 : (if 3 * ((a - 1) / 3) + 2 < q then count q wheel B0 (logBin M) 1 (3 * ((a - 1) / 3) + 2) (off + r) else 0) = 0 := by
        by_cases h2 : 3 * ((a - 1) / 3) + 2 < q
        · rw [ite_eq_left h2]; exact hc0 _ h2
        · rw [ite_eq_right h2]
      have hf3 : (if 3 * ((a - 1) / 3) + 3 < q then count q wheel B0 (logBin M) 1 (3 * ((a - 1) / 3) + 3) (off + r) else 0) = 0 := by
        by_cases h3 : 3 * ((a - 1) / 3) + 3 < q
        · rw [ite_eq_left h3]; exact hc0 _ h3
        · rw [ite_eq_right h3]
      rw [hf1, hf2, hf3]
      simp
    · rw [ite_eq_right h0]
      rw [(batchGroupCell_spec 0 specs hc _ _ (baseGrp + (a - 1) / 3)).2 q baseGrp gi hmem (Nat.le_add_right _ _) (by omega)]
      simp only [Nat.add_sub_cancel_left, group24]
      congr 1
      · congr 1
        · by_cases h1 : 3 * ((a - 1) / 3) + 1 < q
          · rw [ite_eq_left h1, ite_eq_left h1]; exact cell_row_s1 B0_pos h1 (hoff_pos r hr) hfe0 hfe1
          · rw [ite_eq_right h1, ite_eq_right h1]
        · congr 1
          by_cases h2 : 3 * ((a - 1) / 3) + 2 < q
          · rw [ite_eq_left h2, ite_eq_left h2]; exact cell_row_s1 B0_pos h2 (hoff_pos r hr) hfe0 hfe1
          · rw [ite_eq_right h2, ite_eq_right h2]
      · congr 1
        by_cases h3 : 3 * ((a - 1) / 3) + 3 < q
        · rw [ite_eq_left h3, ite_eq_left h3]; exact cell_row_s1 B0_pos h3 (hoff_pos r hr) hfe0 hfe1
        · rw [ite_eq_right h3, ite_eq_right h3]
  unfold extractRes
  change ((tb.getD (baseGrp + (a - 1) / 3) 0 >>> (8 * ((a - 1) % 3))) &&& (fastOnes 27 lenB * 255)) = _
  rw [hgrp]
  have hm3 : (a - 1) % 3 = 0 ∨ (a - 1) % 3 = 1 ∨ (a - 1) % 3 = 2 := by omega
  generalize hl : (a - 1) % 3 = l at hm3 ⊢
  have hext := extractByte27_sound lenB l
    (fun r => if 3 * ((a - 1) / 3) + 1 < q then count q wheel B0 (logBin M) 1 (3 * ((a - 1) / 3) + 1) (off + r) else 0)
    (fun r => if 3 * ((a - 1) / 3) + 2 < q then count q wheel B0 (logBin M) 1 (3 * ((a - 1) / 3) + 2) (off + r) else 0)
    (fun r => if 3 * ((a - 1) / 3) + 3 < q then count q wheel B0 (logBin M) 1 (3 * ((a - 1) / 3) + 3) (off + r) else 0)
    (by omega)
    (fun r hr => by
      by_cases h1 : 3 * ((a - 1) / 3) + 1 < q
      · rw [ite_eq_left h1]
        have hrng := hfe_rng r hr
        have hfe0 : ∀ n, 0 < n → (fastEdge unit seed (off + r) ≤ n ↔ off + r ≤ logBin M n) := fun n hn =>
          fastEdge_le_index hM hu hm (seedPow_covers hu) (by simpa [tileSize] using hp _ hrng.1 hrng.2.1) hn
        have hfe1 : ∀ n, 0 < n → (fastEdge unit seed (off + r + 1) ≤ n ↔ off + r + 1 ≤ logBin M n) := fun n hn =>
          fastEdge_le_index hM hu hm (seedPow_covers hu) (by simpa [tileSize] using hp _ hrng.2.2.1 hrng.2.2.2) hn
        rw [← cell_row_s1 B0_pos h1 (hoff_pos r hr) hfe0 hfe1]
        exact (hlt255 r hr _ h1).trans (by decide)
      · rw [ite_eq_right h1]; decide)
    (fun r hr => by
      by_cases h2 : 3 * ((a - 1) / 3) + 2 < q
      · rw [ite_eq_left h2]
        have hrng := hfe_rng r hr
        have hfe0 : ∀ n, 0 < n → (fastEdge unit seed (off + r) ≤ n ↔ off + r ≤ logBin M n) := fun n hn =>
          fastEdge_le_index hM hu hm (seedPow_covers hu) (by simpa [tileSize] using hp _ hrng.1 hrng.2.1) hn
        have hfe1 : ∀ n, 0 < n → (fastEdge unit seed (off + r + 1) ≤ n ↔ off + r + 1 ≤ logBin M n) := fun n hn =>
          fastEdge_le_index hM hu hm (seedPow_covers hu) (by simpa [tileSize] using hp _ hrng.2.2.1 hrng.2.2.2) hn
        rw [← cell_row_s1 B0_pos h2 (hoff_pos r hr) hfe0 hfe1]
        exact (hlt255 r hr _ h2).trans (by decide)
      · rw [ite_eq_right h2]; decide)
    (fun r hr => by
      by_cases h3 : 3 * ((a - 1) / 3) + 3 < q
      · rw [ite_eq_left h3]
        have hrng := hfe_rng r hr
        have hfe0 : ∀ n, 0 < n → (fastEdge unit seed (off + r) ≤ n ↔ off + r ≤ logBin M n) := fun n hn =>
          fastEdge_le_index hM hu hm (seedPow_covers hu) (by simpa [tileSize] using hp _ hrng.1 hrng.2.1) hn
        have hfe1 : ∀ n, 0 < n → (fastEdge unit seed (off + r + 1) ≤ n ↔ off + r + 1 ≤ logBin M n) := fun n hn =>
          fastEdge_le_index hM hu hm (seedPow_covers hu) (by simpa [tileSize] using hp _ hrng.2.2.1 hrng.2.2.2) hn
        rw [← cell_row_s1 B0_pos h3 (hoff_pos r hr) hfe0 hfe1]
        exact (hlt255 r hr _ h3).trans (by decide)
      · rw [ite_eq_right h3]; decide)
  change extractByte27 lenB l (word (2 ^ 27) lenB (fun r =>
    (if 3 * ((a - 1) / 3) + 1 < q then count q wheel B0 (logBin M) 1 (3 * ((a - 1) / 3) + 1) (off + r) else 0) +
    2 ^ 8 * (if 3 * ((a - 1) / 3) + 2 < q then count q wheel B0 (logBin M) 1 (3 * ((a - 1) / 3) + 2) (off + r) else 0) +
    2 ^ 16 * (if 3 * ((a - 1) / 3) + 3 < q then count q wheel B0 (logBin M) 1 (3 * ((a - 1) / 3) + 3) (off + r) else 0))) = _
  rw [hext]
  apply word_congr; intro r _
  have hdiv : 3 * ((a - 1) / 3) + l + 1 = a := by omega
  rcases hm3 with rfl | rfl | rfl
  · rw [if_pos (by omega : 3 * ((a - 1) / 3) + 1 < q), show 3 * ((a - 1) / 3) + 1 = a by omega]; rfl
  · rw [if_pos (by omega : 3 * ((a - 1) / 3) + 2 < q), show 3 * ((a - 1) / 3) + 2 = a by omega]; rfl
  · rw [if_pos (by omega : 3 * ((a - 1) / 3) + 3 < q), show 3 * ((a - 1) / 3) + 3 = a by omega]; rfl


-- ============================================================
-- 8. O(p + d) Bit-Transpose Split and Tree Page Merge
-- ============================================================

def trimBeq : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], x => x
  | (w, h, m) :: t, x =>
    fBeq x fun x =>
    trimBeq t (Nat.add (Nat.land x m) (Nat.shiftLeft (Nat.land (Nat.shiftRight x h) m) w))


theorem trimBeq_eq (t : List (ℕ × ℕ × ℕ)) (x : ℕ) : trimBeq t x = trim t x := by
  induction t generalizing x with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨w, h, m⟩
    unfold trimBeq trim
    rw [fBeq_eq, Bmor10797aConv.forceN_eq]
    exact ih _


def trimStrict : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], x => x
  | (w, h, m) :: t, x =>
    Bmor10797aConv.strictN x fun x =>
    trimStrict t (Nat.add (Nat.land x m) (Nat.shiftLeft (Nat.land (Nat.shiftRight x h) m) w))


theorem trimStrict_eq (t : List (ℕ × ℕ × ℕ)) (x : ℕ) : trimStrict t x = trim t x := by
  induction t generalizing x with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨w, h, m⟩
    unfold trimStrict trim
    rw [Bmor10797aConv.strictN_eq, Bmor10797aConv.forceN_eq]
    exact ih _


def trZBeq (t : List (ℕ × ℕ × ℕ)) (x : ℕ) : ℕ :=
  if Nat.beq x 0 then 0 else trimBeq t x


theorem trZBeq_eq (t : List (ℕ × ℕ × ℕ)) (x : ℕ) : trZBeq t x = trZ t x := by
  unfold trZBeq trZ
  by_cases h : Nat.beq x 0 = true
  · simp [h]
  · simp [h, trimBeq_eq]


def sDo3ABeq (t27 : List (ℕ × ℕ × ℕ)) (m24 x : ℕ) : List ℕ :=
  if Nat.beq x 0 then [0, 0, 0]
  else
    [trZBeq t27 (Nat.land x m24), trZBeq t27 (Nat.land (Nat.shiftRight x 24) m24),
     trZBeq t27 (Nat.land (Nat.shiftRight x 48) m24)]


theorem sDo3ABeq_eq (t27 : List (ℕ × ℕ × ℕ)) (m24 x : ℕ) :
    sDo3ABeq t27 m24 x = sDo3A t27 m24 x := by
  unfold sDo3ABeq sDo3A
  rw [forceN_eq]
  by_cases h : Nat.beq x 0 = true
  · have hx : x = 0 := Nat.beq_eq.mp h
    subst hx
    simp [h, trZ]
  · simp [h, trZBeq_eq]


def p72LogAux (k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, d => d
  | fuel + 1, p, d =>
    if Nat.ble k p then d else p72LogAux k fuel (Nat.mul 2 p) (Nat.add d 1)


def p72Log (k : ℕ) : ℕ := p72LogAux k 7 1 0


def p72Of (k : ℕ) : ℕ := Nat.shiftLeft 1 (p72Log k)


private theorem p72LogAux_spec (k : ℕ) :
    ∀ fuel p d, p = 2 ^ d → p ≤ 128 → k ≤ p * 2 ^ fuel → k ≤ 128 →
      k ≤ 2 ^ (p72LogAux k fuel p d) ∧ 2 ^ (p72LogAux k fuel p d) ≤ 128 := by
  intro fuel
  induction fuel with
  | zero =>
    intro p d hp hp128 hk _
    unfold p72LogAux
    rw [← hp]
    exact ⟨by simpa using hk, hp128⟩
  | succ fuel ih =>
    intro p d hp hp128 hk hk128
    unfold p72LogAux
    by_cases hle : k ≤ p
    · have hble : Nat.ble k p = true := Nat.ble_eq.mpr hle
      rw [ite_eq_left hble, ← hp]
      exact ⟨hle, hp128⟩
    · have hble : Nat.ble k p = false := by
        rw [Bool.eq_false_iff]; intro h; exact hle (Nat.ble_eq.mp h)
      rw [ite_eq_right (by simp [hble])]
      have hp' : Nat.mul 2 p = 2 ^ (Nat.add d 1) := by
        rw [Nat.pow_succ', hp]; rfl
      have hd6 : d ≤ 6 := by
        by_contra h7
        have h2d : 128 ≤ 2 ^ d := (by decide : 128 = 2 ^ 7).symm ▸
          Nat.pow_le_pow_right (by decide) (by omega)
        rw [← hp] at h2d
        omega
      have h2p128 : Nat.mul 2 p ≤ 128 := by
        have hp64 : p ≤ 64 := hp ▸ (Nat.pow_le_pow_right (by decide) hd6).trans (by decide)
        change 2 * p ≤ 128
        omega
      have hk' : k ≤ Nat.mul 2 p * 2 ^ fuel := by
        rw [Nat.pow_succ'] at hk
        change k ≤ 2 * p * 2 ^ fuel
        linarith
      exact ih (Nat.mul 2 p) (Nat.add d 1) hp' h2p128 hk' hk128


theorem p72Of_spec (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 128) :
    k ≤ p72Of k ∧ p72Of k ≤ 128 ∧ p72Of k = 2 ^ p72Log k := by
  have haux := p72LogAux_spec k 7 1 0 rfl (by decide) (by simpa using hk2) hk2
  change k ≤ 2 ^ p72Log k ∧ 2 ^ p72Log k ≤ 128 at haux
  have hp : p72Of k = 2 ^ p72Log k := by simp [p72Of, Nat.shiftLeft_eq]
  rw [← hp] at haux
  exact ⟨haux.1, haux.2, hp⟩


theorem p72Of_pos (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 128) : 1 ≤ p72Of k :=
  hk1.trans (p72Of_spec k hk1 hk2).1


private theorem one_testBit (n : ℕ) : (1 : ℕ).testBit n = decide (n = 0) := by
  cases n with
  | zero => decide
  | succ n =>
    rw [Nat.testBit_eq_decide_div_mod_eq,
      Nat.div_eq_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero n))]
    simp


private theorem shl_testBit (a b c : ℕ) :
    (Nat.shiftLeft a b).testBit c = (decide (c ≥ b) && a.testBit (c - b)) := by
  change (a <<< b).testBit c = _
  rw [Nat.testBit_shiftLeft]


def swapBitIdx (i j idx : ℕ) : ℕ :=
  if idx.testBit i == idx.testBit j then idx
  else Nat.xor idx (Nat.lor (Nat.shiftLeft 1 i) (Nat.shiftLeft 1 j))


theorem swapBitIdx_testBit (i j idx k : ℕ) (hij : i < j) :
    (swapBitIdx i j idx).testBit k =
      if k = i then idx.testBit j
      else if k = j then idx.testBit i
      else idx.testBit k := by
  unfold swapBitIdx
  by_cases heq : idx.testBit i = idx.testBit j
  · have hbe : (idx.testBit i == idx.testBit j) = true := beq_iff_eq.mpr heq
    rw [ite_eq_left hbe]
    split_ifs with h1 h2
    · subst h1; exact heq
    · subst h2; exact heq.symm
    · rfl
  · have hbe : (idx.testBit i == idx.testBit j) = false := beq_false_of_ne heq
    rw [ite_eq_right (by simp [hbe])]
    simp only [show ∀ a b : ℕ, Nat.xor a b = a ^^^ b from fun _ _ => rfl,
      show ∀ a b : ℕ, Nat.lor a b = a ||| b from fun _ _ => rfl,
      show ∀ a b : ℕ, Nat.shiftLeft a b = a <<< b from fun _ _ => rfl,
      Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft, one_testBit]
    by_cases hk1 : k = i
    · rw [if_pos hk1, hk1]
      have hne : ¬ (i ≥ j) := by omega
      simp [hne]
      cases hbi : idx.testBit i <;> cases hbj : idx.testBit j <;> simp_all
    · by_cases hk2 : k = j
      · rw [if_neg hk1, if_pos hk2, hk2]
        have hle : j ≥ i := by omega
        have hsub : j - i ≠ 0 := by omega
        simp [hle, hsub]
        cases hbi : idx.testBit i <;> cases hbj : idx.testBit j <;> simp_all
      · rw [if_neg hk1, if_neg hk2]
        have hni : (decide (k ≥ i) && decide (k - i = 0)) = false := by
          by_cases hik : k ≥ i
          · simp [hik, show k - i ≠ 0 by omega]
          · simp [hik]
        have hnj : (decide (k ≥ j) && decide (k - j = 0)) = false := by
          by_cases hjk : k ≥ j
          · simp [hjk, show k - j ≠ 0 by omega]
          · simp [hjk]
        simp [hni, hnj]


theorem swapBitIdx_lt (i j idx nBits : ℕ) (hij : i < j) (hjn : j < nBits) (hidx : idx < 2 ^ nBits) :
    swapBitIdx i j idx < 2 ^ nBits := by
  unfold swapBitIdx
  split_ifs with heq
  · exact hidx
  · apply Nat.lt_pow_two_of_testBit
    intro k hk
    simp only [show ∀ a b : ℕ, Nat.xor a b = a ^^^ b from fun _ _ => rfl,
      show ∀ a b : ℕ, Nat.lor a b = a ||| b from fun _ _ => rfl,
      show ∀ a b : ℕ, Nat.shiftLeft a b = a <<< b from fun _ _ => rfl,
      Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft, one_testBit]
    have hidxk : idx.testBit k = false := Nat.testBit_lt_two_pow (hidx.trans_le (Nat.pow_le_pow_right (by decide) hk))
    have hni : (decide (k ≥ i) && decide (k - i = 0)) = false := by
      by_cases hik : k ≥ i
      · simp [hik, show k - i ≠ 0 by omega]
      · simp [hik]
    have hnj : (decide (k ≥ j) && decide (k - j = 0)) = false := by
      by_cases hjk : k ≥ j
      · simp [hjk, show k - j ≠ 0 by omega]
      · simp [hjk]
    simp [hidxk, hni, hnj]


def mkSwapStep (B nBits i j : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let wi := Nat.mul B (Nat.shiftLeft 1 i)
  let wj := Nat.mul B (Nat.shiftLeft 1 j)
  let sh := Nat.sub wj wi
  let mj := Bmor10797aCore.Stage1Bridge.blockMask (Nat.sub (Nat.sub nBits 1) j) (Nat.mul 2 wj) wj
  let mi := Nat.shiftLeft (Bmor10797aCore.Stage1Bridge.blockMask (Nat.sub (Nat.sub nBits 1) i) (Nat.mul 2 wi) wi) wi
  (i, j, sh, Nat.land mj mi)


def revSwaps (B nBits : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ)
  | 0, _, _ => []
  | fuel + 1, lo, hi =>
    if lo < hi then
      mkSwapStep B nBits lo hi :: revSwaps B nBits fuel (lo + 1) (hi - 1)
    else []


def mkUnrotSteps (B p d : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  if Nat.beq d 0 then [] else
  let nBits := Nat.add p d
  revSwaps B nBits d 0 (Nat.sub d 1) ++
    revSwaps B nBits p d (Nat.sub nBits 1) ++
    revSwaps B nBits nBits 0 (Nat.sub nBits 1)


def applySwap (sh m x : ℕ) : ℕ :=
  fBeq x fun x =>
  let diff := Nat.land (Nat.xor x (Nat.shiftRight x sh)) m
  fBeq diff fun diff =>
  Nat.xor x (Nat.lor diff (Nat.shiftLeft diff sh))


def applySwaps : List (ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], x => x
  | (_, _, sh, m) :: rest, x => applySwaps rest (applySwap sh m x)


def forceSwaps {A : Type} : List (ℕ × ℕ × ℕ × ℕ) → (List (ℕ × ℕ × ℕ × ℕ) → A) → A
  | [], f => f []
  | (i, j, sh, m) :: xs, f =>
    forceN i fun i => forceN j fun j => forceN sh fun sh => fBeq m fun m =>
    forceSwaps xs fun ys => f ((i, j, sh, m) :: ys)


theorem forceSwaps_eq {A : Type} (xs : List (ℕ × ℕ × ℕ × ℕ)) (f : List (ℕ × ℕ × ℕ × ℕ) → A) :
    forceSwaps xs f = f xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, j, sh, m⟩
    unfold forceSwaps
    rw [forceN_eq, forceN_eq, forceN_eq, fBeq_eq, ih]


def forceTables {A : Type} : List (ℕ × ℕ × ℕ) → (List (ℕ × ℕ × ℕ) → A) → A
  | [], f => f []
  | (w, h, m) :: xs, f =>
    forceN w fun w => forceN h fun h => forceN m fun m =>
    forceTables xs fun ys => f ((w, h, m) :: ys)


theorem forceTables_eq {A : Type} (xs : List (ℕ × ℕ × ℕ)) (f : List (ℕ × ℕ × ℕ) → A) :
    forceTables xs f = f xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨w, h, m⟩
    unfold forceTables
    rw [forceN_eq, forceN_eq, forceN_eq, ih]


def forceSplitLevels {A : Type} : List (ℕ × ℕ) → (List (ℕ × ℕ) → A) → A
  | [], f => f []
  | (sh, m) :: xs, f =>
    forceN sh fun sh => fBeq m fun m =>
    forceSplitLevels xs fun ys => f ((sh, m) :: ys)


theorem forceSplitLevels_eq {A : Type} (xs : List (ℕ × ℕ)) (f : List (ℕ × ℕ) → A) :
    forceSplitLevels xs f = f xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨sh, m⟩
    unfold forceSplitLevels
    rw [forceN_eq, fBeq_eq, ih]


def mkSplitBitLevels (wChunk : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | d + 1 =>
    let sh := Nat.mul wChunk (Nat.shiftLeft 1 d)
    (sh, Nat.sub (Nat.shiftLeft 1 sh) 1) :: mkSplitBitLevels wChunk d


def splitWordLevels : List (ℕ × ℕ) → ℕ → List ℕ
  | [], x => [x]
  | (sh, mask) :: rest, x =>
    if Nat.beq x 0 then
      splitWordLevels rest 0 ++ splitWordLevels rest 0
    else
      fBeq (Nat.land x mask) fun lo =>
      fBeq (Nat.shiftRight x sh) fun hi =>
      splitWordLevels rest lo ++ splitWordLevels rest hi


def splitBitRun (t27 : List (ℕ × ℕ × ℕ)) (m24 : ℕ) (unrotSteps : List (ℕ × ℕ × ℕ × ℕ))
    (splitLevels : List (ℕ × ℕ)) (pgW : ℕ) : List ℕ :=
  (splitWordLevels splitLevels (applySwaps unrotSteps pgW)).foldr
    (fun chunk acc => sDo3ABeq t27 m24 chunk ++ acc) []


theorem blockMask_pow2_testBit (B nBits k t : ℕ) (hB : 0 < B) (hk : k < nBits) :
    (Bmor10797aCore.Stage1Bridge.blockMask (Nat.sub (Nat.sub nBits 1) k) (Nat.mul 2 (Nat.mul B (Nat.shiftLeft 1 k)))
      (Nat.mul B (Nat.shiftLeft 1 k))).testBit t =
      if t < B * 2 ^ nBits then !(t / B).testBit k else false := by
  set wk := Nat.mul B (Nat.shiftLeft 1 k)
  have hwk : wk = B * 2 ^ k := by simp [wk, Nat.shiftLeft_eq]
  have hwk_pos : 0 < wk := by rw [hwk]; positivity
  have htot : 2 * wk * 2 ^ (nBits - 1 - k) = B * 2 ^ nBits := by
    rw [hwk, show 2 * (B * 2 ^ k) * 2 ^ (nBits - 1 - k) = B * (2 ^ (k + 1) * 2 ^ (nBits - 1 - k)) by
      rw [Nat.pow_succ']; ring, ← pow_add, show k + 1 + (nBits - 1 - k) = nBits by omega]
  rw [blockMask_eq _ (Nat.mul 2 wk) wk (Nat.le_mul_of_pos_left wk (by decide)) (by change 0 < 2 * wk; omega)]
  have hlt_m : ∀ i < 2 ^ (nBits - 1 - k), (2 ^ wk - 1 : ℕ) < 2 ^ (2 * wk) := fun _ _ =>
    (Nat.sub_lt (by positivity) (by decide)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  change (word (2 ^ (2 * wk)) (2 ^ (nBits - 1 - k)) (fun _ => 2 ^ wk - 1)).testBit t = _
  rw [Bmor10797aCore.word_testBit (2 * wk) (2 ^ (nBits - 1 - k)) _ hlt_m t]
  change (if t < Nat.mul 2 wk * 2 ^ (nBits - 1 - k) then _ else _) = _
  rw [show Nat.mul 2 wk = 2 * wk from rfl, htot]
  split_ifs with ht
  · rw [Nat.testBit_two_pow_sub_one]
    have hdm := Nat.div_add_mod t B
    have htmB : t % B < B := Nat.mod_lt t hB
    set q := t / B
    have hqdm := Nat.div_add_mod q (2 ^ k)
    set q2 := q / 2 ^ k
    have hq2dm := Nat.div_add_mod q2 2
    have hltq2 : q2 % 2 < 2 := Nat.mod_lt q2 (by decide)
    have hltqk : q % 2 ^ k < 2 ^ k := Nat.mod_lt q (Nat.two_pow_pos k)
    have hqm : q % (2 * 2 ^ k) = (q2 % 2) * 2 ^ k + q % 2 ^ k := by
      have h1 : q = (2 * 2 ^ k) * (q2 / 2) + ((q2 % 2) * 2 ^ k + q % 2 ^ k) := by
        calc q = 2 ^ k * q2 + q % 2 ^ k := hqdm.symm
        _ = 2 ^ k * (2 * (q2 / 2) + q2 % 2) + q % 2 ^ k := by conv_lhs => rw [← hq2dm]
        _ = (2 * 2 ^ k) * (q2 / 2) + ((q2 % 2) * 2 ^ k + q % 2 ^ k) := by ring
      have hlt1 : (q2 % 2) * 2 ^ k + q % 2 ^ k < 2 * 2 ^ k := by
        have hmul1 : (q2 % 2) * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
        linarith
      conv_lhs => rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt1]
    have htm2wk : t % (2 * wk) = B * (q % (2 * 2 ^ k)) + t % B := by
      have ht_eq : t = (2 * wk) * (q2 / 2) + (B * (q % (2 * 2 ^ k)) + t % B) := by
        rw [hwk, hqm]
        calc t = B * q + t % B := hdm.symm
        _ = B * (2 ^ k * (2 * (q2 / 2) + q2 % 2) + q % 2 ^ k) + t % B := by
          dsimp only [q2]; rw [hq2dm, hqdm]
        _ = 2 * (B * 2 ^ k) * (q2 / 2) + (B * ((q2 % 2) * 2 ^ k + q % 2 ^ k) + t % B) := by ring
      have hlt2 : B * (q % (2 * 2 ^ k)) + t % B < 2 * wk := by
        rw [hwk]
        have hmq : q % (2 * 2 ^ k) + 1 ≤ 2 * 2 ^ k := Nat.mod_lt q (show 0 < 2 * 2 ^ k by positivity)
        have hmB : B * (q % (2 * 2 ^ k) + 1) ≤ B * (2 * 2 ^ k) := Nat.mul_le_mul_left B hmq
        rw [Nat.mul_add_one] at hmB
        linarith
      conv_lhs => rw [ht_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
    have hlt_wk : B * (q % (2 * 2 ^ k)) + t % B < wk ↔ q % (2 * 2 ^ k) < 2 ^ k := by
      rw [hwk]
      constructor <;> intro h
      · by_contra hge
        have : B * 2 ^ k ≤ B * (q % (2 * 2 ^ k)) := Nat.mul_le_mul_left B (by omega)
        omega
      · have hle : q % (2 * 2 ^ k) + 1 ≤ 2 ^ k := h
        have hml : B * (q % (2 * 2 ^ k) + 1) ≤ B * 2 ^ k := Nat.mul_le_mul_left B hle
        rw [Nat.mul_add_one] at hml; omega
    have hlt2k : q % (2 * 2 ^ k) < 2 ^ k ↔ q2 % 2 = 0 := by
      rw [hqm]
      constructor <;> intro h
      · by_contra hne; have : q2 % 2 = 1 := by omega
        rw [this] at h; omega
      · rw [h, zero_mul, zero_add]; exact hltqk
    rw [htm2wk]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, Bool.not_eq_true', Nat.testBit_eq_decide_div_mod_eq,
      decide_eq_false_iff_not, hlt_wk, hlt2k]
    change q2 % 2 = 0 ↔ q2 % 2 ≠ 1
    omega
  · rfl


theorem mkSwapStep_testBit (B nBits i j t : ℕ) (hB : 0 < B) (hij : i < j) (hjn : j < nBits) :
    (mkSwapStep B nBits i j).2.2.2.testBit t =
      (decide (t < B * 2 ^ nBits) && !(t / B).testBit j && (t / B).testBit i) := by
  unfold mkSwapStep
  dsimp only
  rw [show ∀ a b : ℕ, Nat.land a b = a &&& b from fun _ _ => rfl, Nat.testBit_and,
    shl_testBit,
    blockMask_pow2_testBit B nBits j t hB hjn,
    blockMask_pow2_testBit B nBits i (t - Nat.mul B (Nat.shiftLeft 1 i)) hB (hij.trans hjn)]
  by_cases ht : t < B * 2 ^ nBits
  · simp only [ht, ↓reduceIte, decide_true, Bool.true_and]
    set wi := Nat.mul B (Nat.shiftLeft 1 i)
    have hwi : wi = B * 2 ^ i := by simp [wi, Nat.shiftLeft_eq]
    by_cases hle : wi ≤ t
    · have hsub_lt : t - wi < B * 2 ^ nBits := lt_of_le_of_lt (Nat.sub_le _ _) ht
      have hge_dec : decide (t ≥ wi) = true := decide_eq_true hle
      have hdiv_ge : 2 ^ i ≤ t / B := by
        have := Nat.div_add_mod t B
        have := Nat.mod_lt t hB
        rw [hwi] at hle
        nlinarith
      have hdiv_sub : (t - wi) / B = t / B - 2 ^ i := by
        have hdm := Nat.div_add_mod t B
        have hmB := Nat.mod_lt t hB
        have h1 : t - wi = B * (t / B - 2 ^ i) + t % B := by
          rw [hwi, Nat.mul_sub_left_distrib]
          have : B * 2 ^ i ≤ B * (t / B) := Nat.mul_le_mul_left B hdiv_ge
          omega
        rw [h1, Nat.mul_add_div hB, Nat.div_eq_of_lt hmB, Nat.add_zero]
      have htb_sub : (t / B - 2 ^ i).testBit i = !(t / B).testBit i := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hdm := (Nat.div_add_mod (t / B) (2 ^ i)).symm
        have hpos : 1 ≤ (t / B) / 2 ^ i := Nat.div_pos hdiv_ge (Nat.two_pow_pos i)
        have hdm2 : 2 ^ i * ((t / B) / 2 ^ i - 1) + 2 ^ i = 2 ^ i * ((t / B) / 2 ^ i) := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel hpos]
        have h1 : t / B - 2 ^ i = 2 ^ i * ((t / B) / 2 ^ i - 1) + (t / B) % 2 ^ i := by
          conv_lhs => rw [hdm, ← hdm2]
          omega
        have hltm : (t / B) % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
        rw [h1, Nat.mul_add_div (Nat.two_pow_pos i), Nat.div_eq_of_lt hltm, Nat.add_zero]
        set q := (t / B) / 2 ^ i
        have hq2 : q % 2 = 0 ∨ q % 2 = 1 := by omega
        rcases hq2 with h0 | h1'
        · have : (q - 1) % 2 = 1 := by omega
          simp [h0, this]
        · have : (q - 1) % 2 = 0 := by omega
          simp [h1', this]
      simp [hge_dec, hsub_lt, hdiv_sub, htb_sub]
    · have hge_dec : decide (t ≥ wi) = false := decide_eq_false hle
      have hlti : t / B < 2 ^ i := by
        have hdm := Nat.div_add_mod t B
        rw [hwi] at hle
        have hlt_w : t < B * 2 ^ i := Nat.lt_of_not_ge hle
        by_contra hge
        have h1 : B * 2 ^ i ≤ B * (t / B) := Nat.mul_le_mul_left B (Nat.not_lt.mp hge)
        omega
      have hbi : (t / B).testBit i = false := Nat.testBit_lt_two_pow hlti
      simp [hge_dec, hbi]
  · simp [ht]


private theorem testBit_add_two_pow_of_false (x k m : ℕ) (hx : x.testBit k = false) :
    (x + 2 ^ k).testBit m = if m = k then true else x.testBit m := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hxk0 : (x / 2 ^ k) % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hx
    have := Nat.mod_lt (x / 2 ^ k) (by decide : 0 < 2)
    omega
  split_ifs with hmk
  · subst hmk
    have : (x + 2 ^ m) / 2 ^ m = x / 2 ^ m + 1 := by
      rw [show x + 2 ^ m = x + 1 * 2 ^ m by ring, Nat.add_mul_div_right _ _ (Nat.two_pow_pos m)]
    rw [this, show (x / 2 ^ m + 1) % 2 = 1 by omega]; decide
  · have hlt_gt : m < k ∨ k < m := Nat.lt_or_gt_of_ne hmk
    rw [Nat.testBit_eq_decide_div_mod_eq]
    rcases hlt_gt with hmk' | hkm
    · have hpow : 2 ^ k = 2 ^ (k - m) * 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel hmk'.le]
      have hdiv : (x + 2 ^ k) / 2 ^ m = x / 2 ^ m + 2 ^ (k - m) := by
        rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos m)]
      have heven : 2 ^ (k - m) % 2 = 0 := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show k - m ≠ 0 by omega)
        rw [hd, Nat.pow_succ']; omega
      rw [hdiv, Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod]
    · have hdm := Nat.div_add_mod x (2 ^ m)
      have hxm_lt : x % 2 ^ m < 2 ^ m := Nat.mod_lt x (Nat.two_pow_pos m)
      set y := x % 2 ^ m
      have hyk0 : y.testBit k = false := by
        dsimp only [y]
        rw [Nat.testBit_mod_two_pow, decide_eq_true hkm, Bool.true_and, hx]
      have hyk0' : (y / 2 ^ k) % 2 = 0 := by
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hyk0
        have := Nat.mod_lt (y / 2 ^ k) (by decide : 0 < 2)
        omega
      have h1 := Nat.div_add_mod y (2 ^ k)
      have h2 := Nat.div_add_mod (y / 2 ^ k) 2
      have h2' : y / 2 ^ k = 2 * (y / 2 ^ (k + 1)) := by
        rw [hyk0', Nat.add_zero, Nat.div_div_eq_div_mul, show 2 ^ k * 2 = 2 ^ (k + 1) by rw [Nat.pow_succ]] at h2
        exact h2.symm
      have hy_div_ev : y = 2 ^ (k + 1) * (y / 2 ^ (k + 1)) + y % 2 ^ k := by
        rw [h2'] at h1
        calc y = 2 ^ k * (2 * (y / 2 ^ (k + 1))) + y % 2 ^ k := h1.symm
        _ = 2 ^ (k + 1) * (y / 2 ^ (k + 1)) + y % 2 ^ k := by rw [Nat.pow_succ]; ring
      have hdvd : 2 ^ (k + 1) ∣ 2 ^ m := Nat.pow_dvd_pow 2 hkm
      rcases hdvd with ⟨q, hq⟩
      have hya_lt : y / 2 ^ (k + 1) < q := by
        by_contra hge
        have : 2 ^ m ≤ 2 ^ (k + 1) * (y / 2 ^ (k + 1)) := by rw [hq]; exact Nat.mul_le_mul_left _ (by omega)
        omega
      have hy_add_lt : y + 2 ^ k < 2 ^ m := by
        have h1 : y / 2 ^ (k + 1) + 1 ≤ q := hya_lt
        have h2 : 2 ^ (k + 1) * (y / 2 ^ (k + 1)) + 2 ^ (k + 1) ≤ 2 ^ m := by
          rw [hq, ← Nat.mul_add_one]; exact Nat.mul_le_mul_left _ h1
        have h3 : y % 2 ^ k < 2 ^ k := Nat.mod_lt y (Nat.two_pow_pos k)
        have hps : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; ring
        linarith
      have hdiv : (x + 2 ^ k) / 2 ^ m = x / 2 ^ m := by
        have hx' : x + 2 ^ k = 2 ^ m * (x / 2 ^ m) + (y + 2 ^ k) := by
          calc x + 2 ^ k = (2 ^ m * (x / 2 ^ m) + y) + 2 ^ k := by rw [hdm]
          _ = 2 ^ m * (x / 2 ^ m) + (y + 2 ^ k) := by ring
        rw [hx', Nat.mul_add_div (Nat.two_pow_pos m), Nat.div_eq_of_lt hy_add_lt, Nat.add_zero]
      rw [hdiv]


private theorem testBit_sub_two_pow_of_true (x k m : ℕ) (hx : x.testBit k = true) :
    (x - 2 ^ k).testBit m = if m = k then false else x.testBit m := by
  have hxk1 : (x / 2 ^ k) % 2 = 1 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at hx; exact of_decide_eq_true hx
  have hge : 2 ^ k ≤ x := by
    have hdm := Nat.div_add_mod x (2 ^ k)
    have h1 : 1 ≤ x / 2 ^ k := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hxk1)
    calc 2 ^ k = 2 ^ k * 1 := (Nat.mul_one _).symm
    _ ≤ 2 ^ k * (x / 2 ^ k) := Nat.mul_le_mul_left _ h1
    _ ≤ 2 ^ k * (x / 2 ^ k) + x % 2 ^ k := Nat.le_add_right _ _
    _ = x := hdm
  have hsub_false : (x - 2 ^ k).testBit k = false := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
    have h1 : x - 2 ^ k = 2 ^ k * (x / 2 ^ k - 1) + x % 2 ^ k := by
      have hdm := Nat.div_add_mod x (2 ^ k)
      have hpos : 0 < x / 2 ^ k := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hxk1)
      have h2 : 2 ^ k ≤ 2 ^ k * (x / 2 ^ k) := Nat.le_mul_of_pos_right _ hpos
      calc x - 2 ^ k = (2 ^ k * (x / 2 ^ k) + x % 2 ^ k) - 2 ^ k := by rw [hdm]
      _ = (2 ^ k * (x / 2 ^ k) - 2 ^ k) + x % 2 ^ k := Nat.sub_add_comm h2
      _ = 2 ^ k * (x / 2 ^ k - 1) + x % 2 ^ k := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    rw [h1, Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos k)), Nat.add_zero]
    omega
  have hrec := testBit_add_two_pow_of_false (x - 2 ^ k) k m hsub_false
  rw [Nat.sub_add_cancel hge] at hrec
  split_ifs with hmk
  · subst hmk; exact hsub_false
  · rw [hrec, if_neg hmk]


private theorem ge_two_pow_of_testBit_true {x k : ℕ} (hx : x.testBit k = true) : 2 ^ k ≤ x := by
  rw [Nat.testBit_eq_decide_div_mod_eq] at hx
  have h1 : (x / 2 ^ k) % 2 = 1 := of_decide_eq_true hx
  have hdm := Nat.div_add_mod x (2 ^ k)
  have hpos : 1 ≤ x / 2 ^ k := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at h1)
  calc 2 ^ k = 2 ^ k * 1 := (Nat.mul_one _).symm
  _ ≤ 2 ^ k * (x / 2 ^ k) := Nat.mul_le_mul_left _ hpos
  _ ≤ 2 ^ k * (x / 2 ^ k) + x % 2 ^ k := Nat.le_add_right _ _
  _ = x := hdm


set_option maxHeartbeats 400000 in
theorem applySwap_eq (B nBits i j : ℕ) (hB : 0 < B) (hij : i < j) (hjn : j < nBits)
    (f : ℕ → ℕ) (hf : ∀ idx < 2 ^ nBits, f idx < 2 ^ B) :
    let st := mkSwapStep B nBits i j
    applySwap st.2.2.1 st.2.2.2 (word (2 ^ B) (2 ^ nBits) f) =
      word (2 ^ B) (2 ^ nBits) (fun idx => f (swapBitIdx i j idx)) := by
  dsimp only
  set st := mkSwapStep B nBits i j
  set sh := st.2.2.1
  set m := st.2.2.2
  set x := word (2 ^ B) (2 ^ nBits) f
  have hsh : sh = B * (2 ^ j - 2 ^ i) := by
    dsimp [sh, st, mkSwapStep]
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul, ← Nat.mul_sub_left_distrib]
  have h2ij_pos : 0 < 2 ^ j - 2 ^ i :=
    Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide) hij)
  have hij_pow : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hij.le
  have hf_swap : ∀ idx < 2 ^ nBits, f (swapBitIdx i j idx) < 2 ^ B := fun idx hidx =>
    hf _ (swapBitIdx_lt i j idx nBits hij hjn hidx)
  have hsub_add : ∀ a b c : ℕ, c ≤ b → b ≤ a → a - (b - c) = (a - b) + c := fun a b c hcb hba => by omega
  have hdiv_sub_of_le : ∀ t, 2 ^ j - 2 ^ i ≤ t / B → (t - sh) / B = t / B - (2 ^ j - 2 ^ i) := fun t hle => by
    have hdm := Nat.div_add_mod t B
    have htb : t % B < B := Nat.mod_lt t hB
    have hbm : B * (t / B - (2 ^ j - 2 ^ i)) + sh = B * (t / B) := by
      rw [hsh, ← Nat.mul_add, Nat.sub_add_cancel hle]
    have h1 : t - sh = B * (t / B - (2 ^ j - 2 ^ i)) + t % B := by
      conv_lhs => rw [← hdm, ← hbm]
      omega
    rw [h1, Nat.mul_add_div hB, Nat.div_eq_of_lt htb, Nat.add_zero]
  have hm_shift : ∀ t, m.testBit (t - sh) =
      (decide (t - sh < B * 2 ^ nBits) && !((t - sh) / B).testBit j && ((t - sh) / B).testBit i) :=
    fun t => mkSwapStep_testBit B nBits i j (t - sh) hB hij hjn
  have hx_lt : ∀ t, t < B * 2 ^ nBits → x.testBit t = (f (t / B)).testBit (t % B) := fun t ht => by
    dsimp only [x]
    rw [Bmor10797aCore.word_testBit B (2 ^ nBits) f hf t, if_pos ht]
  apply Nat.eq_of_testBit_eq
  intro t
  unfold applySwap
  rw [fBeq_eq, fBeq_eq]
  simp only [show ∀ a b : ℕ, Nat.xor a b = a ^^^ b from fun _ _ => rfl,
    show ∀ a b : ℕ, Nat.lor a b = a ||| b from fun _ _ => rfl,
    show ∀ a b : ℕ, Nat.land a b = a &&& b from fun _ _ => rfl,
    show ∀ a b : ℕ, Nat.shiftRight a b = a >>> b from fun _ _ => rfl,
    show ∀ a b : ℕ, Nat.shiftLeft a b = a <<< b from fun _ _ => rfl]
  rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight]
  rw [Bmor10797aCore.word_testBit B (2 ^ nBits) f hf t,
    Bmor10797aCore.word_testBit B (2 ^ nBits) (fun idx => f (swapBitIdx i j idx)) hf_swap t]
  have hm_tb := mkSwapStep_testBit B nBits i j t hB hij hjn
  change m.testBit t = _ at hm_tb
  by_cases ht : t < B * 2 ^ nBits
  · simp only [ht, ↓reduceIte, decide_true, Bool.true_and] at hm_tb ⊢
    set idx := t / B
    set b := t % B
    have hidx_lt : idx < 2 ^ nBits := (Nat.div_lt_iff_lt_mul hB).mpr (by rw [Nat.mul_comm]; exact ht)
    have ht_eq : t = B * idx + b := (Nat.div_add_mod t B).symm
    have htb : b < B := Nat.mod_lt t hB
    by_cases hbj : idx.testBit j = true <;> by_cases hbi : idx.testBit i = true
    · have hm0 : m.testBit t = false := by simp [hm_tb, hbj]
      have hsw : swapBitIdx i j idx = idx := by simp [swapBitIdx, hbj, hbi]
      by_cases hle : sh ≤ t
      · have hgej : 2 ^ j ≤ idx := ge_two_pow_of_testBit_true hbj
        have hsub_idx := hdiv_sub_of_le t (le_trans (Nat.sub_le _ _) hgej)
        have hsub_i : (idx - (2 ^ j - 2 ^ i)).testBit i = false := by
          have h1 := hsub_add idx (2 ^ j) (2 ^ i) hij_pow hgej
          have hbi0 : (idx - 2 ^ j).testBit i = true := by
            rw [testBit_sub_two_pow_of_true idx j i hbj, if_neg hij.ne]; exact hbi
          rw [h1, Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
          have : (idx - 2 ^ j + 2 ^ i) / 2 ^ i = (idx - 2 ^ j) / 2 ^ i + 1 := by
            rw [show idx - 2 ^ j + 2 ^ i = (idx - 2 ^ j) + 1 * 2 ^ i by ring,
              Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
          have h1' : ((idx - 2 ^ j) / 2 ^ i) % 2 = 1 := by
            rw [Nat.testBit_eq_decide_div_mod_eq] at hbi0; exact of_decide_eq_true hbi0
          rw [this]; omega
        have hm1 : m.testBit (t - sh) = false := by
          rw [hm_shift t, hsub_idx, hsub_i]; simp
        rw [hm0, hm1, hsw]; simp
      · have hnd : decide (t ≥ sh) = false := decide_eq_false hle
        rw [hm0, hnd, hsw]; simp
    · have hbi' : idx.testBit i = false := Bool.eq_false_iff.mpr hbi
      have hm0 : m.testBit t = false := by simp [hm_tb, hbi']
      have hgej : 2 ^ j ≤ idx := ge_two_pow_of_testBit_true hbj
      have hle : sh ≤ t := by
        rw [hsh, ht_eq]
        have : 2 ^ j - 2 ^ i ≤ idx := le_trans (Nat.sub_le _ _) hgej
        nlinarith
      have hsub_lt : t - sh < B * 2 ^ nBits := lt_of_le_of_lt (Nat.sub_le _ _) ht
      have hsub_idx : (t - sh) / B = idx - (2 ^ j - 2 ^ i) := hdiv_sub_of_le t (le_trans (Nat.sub_le _ _) hgej)
      have hsub_eq := hsub_add idx (2 ^ j) (2 ^ i) hij_pow hgej
      have hdj_i : (idx - 2 ^ j).testBit i = false := by
        rw [testBit_sub_two_pow_of_true idx j i hbj, if_neg hij.ne]; exact hbi'
      have hsub_tb : ∀ k, (idx - (2 ^ j - 2 ^ i)).testBit k =
          if k = i then true else if k = j then false else idx.testBit k := fun k => by
        rw [hsub_eq, testBit_add_two_pow_of_false (idx - 2 ^ j) i k hdj_i,
          testBit_sub_two_pow_of_true idx j k hbj]
      have hsw : swapBitIdx i j idx = idx - (2 ^ j - 2 ^ i) := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [swapBitIdx_testBit i j idx k hij, hsub_tb k, hbj, hbi']
      have hm1 : m.testBit (t - sh) = true := by
        rw [hm_shift t, hsub_idx, hsub_tb j, hsub_tb i]
        simp [hsub_lt, hij.ne']
      have hbmod : (t - sh) % B = b := by
        have hdm := Nat.div_add_mod (t - sh) B
        have hbm : B * (idx - (2 ^ j - 2 ^ i)) + sh = B * idx := by
          rw [hsh, ← Nat.mul_add, Nat.sub_add_cancel (le_trans (Nat.sub_le _ _) hgej)]
        have h1 : t - sh = B * (idx - (2 ^ j - 2 ^ i)) + b := by
          conv_lhs => rw [ht_eq, ← hbm]
          omega
        conv_lhs at hdm => arg 1; arg 2; rw [hsub_idx]
        conv_rhs at hdm => rw [h1]
        exact Nat.add_left_cancel hdm
      have hge_dec : decide (t ≥ sh) = true := decide_eq_true hle
      have hadd_sub : sh + (t - sh) = t := Nat.add_sub_of_le hle
      rw [hm0, hge_dec, hm1, hsw, hadd_sub, hx_lt t ht, hx_lt (t - sh) hsub_lt, hsub_idx, hbmod]
      cases hxb : (f (t / B)).testBit (t % B) <;> cases hxs : (f (idx - (2 ^ j - 2 ^ i))).testBit b <;> simp [hxb, hxs]
    · have hbj' : idx.testBit j = false := Bool.eq_false_iff.mpr hbj
      have hm0 : m.testBit t = true := by simp [hm_tb, hbj', hbi]
      have hgei : 2 ^ i ≤ idx := ge_two_pow_of_testBit_true hbi
      have hadd_eq : idx + (2 ^ j - 2 ^ i) = (idx - 2 ^ i) + 2 ^ j := by omega
      have hdi_j : (idx - 2 ^ i).testBit j = false := by
        rw [testBit_sub_two_pow_of_true idx i j hbi, if_neg hij.ne']; exact hbj'
      have hadd_tb : ∀ k, (idx + (2 ^ j - 2 ^ i)).testBit k =
          if k = i then false else if k = j then true else idx.testBit k := fun k => by
        rw [hadd_eq, testBit_add_two_pow_of_false (idx - 2 ^ i) j k hdi_j,
          testBit_sub_two_pow_of_true idx i k hbi]
        by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp_all [hij.ne]
      have hsw : swapBitIdx i j idx = idx + (2 ^ j - 2 ^ i) := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [swapBitIdx_testBit i j idx k hij, hadd_tb k, hbj', hbi]
      have hadd_lt_idx : idx + (2 ^ j - 2 ^ i) < 2 ^ nBits := by
        rw [← hsw]; exact swapBitIdx_lt i j idx nBits hij hjn hidx_lt
      have htsh_lt : t + sh < B * 2 ^ nBits := by
        rw [ht_eq, hsh]
        have : B * idx + b + B * (2 ^ j - 2 ^ i) = B * (idx + (2 ^ j - 2 ^ i)) + b := by ring
        rw [this]
        nlinarith
      have htsh_div : (t + sh) / B = idx + (2 ^ j - 2 ^ i) := by
        have : t + sh = B * (idx + (2 ^ j - 2 ^ i)) + b := by rw [ht_eq, hsh]; ring
        rw [this, Nat.mul_add_div hB, Nat.div_eq_of_lt htb, Nat.add_zero]
      have htsh_mod : (t + sh) % B = b := by
        have : t + sh = B * (idx + (2 ^ j - 2 ^ i)) + b := by rw [ht_eq, hsh]; ring
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt htb]
      have hsh_add_t : sh + t = t + sh := Nat.add_comm sh t
      by_cases hle : sh ≤ t
      · have hm1 : m.testBit (t - sh) = false := by
          by_contra hm_tr_neg
          have hm_tr : m.testBit (t - sh) = true := Bool.eq_true_of_not_eq_false hm_tr_neg
          rw [hm_shift t] at hm_tr
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hm_tr
          obtain ⟨⟨_, h0j⟩, h1i⟩ := hm_tr
          have hdiv_sub : (t - sh) / B = idx - (2 ^ j - 2 ^ i) := by
            have : 2 ^ j - 2 ^ i ≤ idx := by rw [hsh, ht_eq] at hle; nlinarith
            exact hdiv_sub_of_le t this
          have hgei : 2 ^ i ≤ (t - sh) / B := ge_two_pow_of_testBit_true h1i
          have hsub_i' : ((t - sh) / B - 2 ^ i).testBit j = false := by
            rw [testBit_sub_two_pow_of_true _ i j h1i, if_neg hij.ne']; exact h0j
          have hidx_j : idx.testBit j = true := by
            have hadd : (t - sh) / B + (2 ^ j - 2 ^ i) = idx := by
              rw [hdiv_sub]; have : 2 ^ j - 2 ^ i ≤ idx := by rw [hsh, ht_eq] at hle; nlinarith
              omega
            have hstep : idx = ((t - sh) / B - 2 ^ i) + 2 ^ j := by omega
            rw [hstep, testBit_add_two_pow_of_false _ j j hsub_i', if_pos rfl]
          rw [hbj'] at hidx_j; cases hidx_j
        rw [hm0, hm1, hsw, hsh_add_t, hx_lt (t + sh) htsh_lt, htsh_div, htsh_mod]
        cases hxb : (f (t / B)).testBit (t % B) <;> cases hxs : (f (idx + (2 ^ j - 2 ^ i))).testBit b <;> simp [hxb, hxs]
      · have hnd : decide (t ≥ sh) = false := decide_eq_false hle
        rw [hm0, hnd, hsw, hsh_add_t, hx_lt (t + sh) htsh_lt, htsh_div, htsh_mod]
        cases hxb : (f (t / B)).testBit (t % B) <;> cases hxs : (f (idx + (2 ^ j - 2 ^ i))).testBit b <;> simp [hxb, hxs]
    · have hbj' : idx.testBit j = false := Bool.eq_false_iff.mpr hbj
      have hbi' : idx.testBit i = false := Bool.eq_false_iff.mpr hbi
      have hm0 : m.testBit t = false := by simp [hm_tb, hbi']
      have hsw : swapBitIdx i j idx = idx := by simp [swapBitIdx, hbj', hbi']
      by_cases hle : sh ≤ t
      · have hm1 : m.testBit (t - sh) = false := by
          by_contra hm_tr_neg
          have hm_tr : m.testBit (t - sh) = true := Bool.eq_true_of_not_eq_false hm_tr_neg
          rw [hm_shift t] at hm_tr
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hm_tr
          obtain ⟨⟨_, h0j⟩, h1i⟩ := hm_tr
          have hdiv_sub : (t - sh) / B = idx - (2 ^ j - 2 ^ i) := by
            have : 2 ^ j - 2 ^ i ≤ idx := by rw [hsh, ht_eq] at hle; nlinarith
            exact hdiv_sub_of_le t this
          have hgei : 2 ^ i ≤ (t - sh) / B := ge_two_pow_of_testBit_true h1i
          have hsub_i' : ((t - sh) / B - 2 ^ i).testBit j = false := by
            rw [testBit_sub_two_pow_of_true _ i j h1i, if_neg hij.ne']; exact h0j
          have hidx_j : idx.testBit j = true := by
            have hadd : (t - sh) / B + (2 ^ j - 2 ^ i) = idx := by
              rw [hdiv_sub]; have : 2 ^ j - 2 ^ i ≤ idx := by rw [hsh, ht_eq] at hle; nlinarith
              omega
            have hstep : idx = ((t - sh) / B - 2 ^ i) + 2 ^ j := by omega
            rw [hstep, testBit_add_two_pow_of_false _ j j hsub_i', if_pos rfl]
          rw [hbj'] at hidx_j; cases hidx_j
        rw [hm0, hm1, hsw]; simp
      · have hnd : decide (t ≥ sh) = false := decide_eq_false hle
        rw [hm0, hnd, hsw]; simp
  · have hnot : ¬ (t < B * 2 ^ nBits) := ht
    simp only [hnot, ↓reduceIte, decide_false, Bool.false_and] at hm_tb ⊢
    by_cases hle : sh ≤ t
    · have hm1 : m.testBit (t - sh) = false := by
        by_contra hm_tr_neg
        have hm_tr : m.testBit (t - sh) = true := Bool.eq_true_of_not_eq_false hm_tr_neg
        rw [hm_shift t] at hm_tr
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hm_tr
        obtain ⟨⟨hsub_lt, h0j⟩, h1i⟩ := hm_tr
        have hsub_idx_lt : (t - sh) / B < 2 ^ nBits :=
          (Nat.div_lt_iff_lt_mul hB).mpr (by rw [Nat.mul_comm]; exact hsub_lt)
        have hsum_lt : (t - sh) / B + (2 ^ j - 2 ^ i) < 2 ^ nBits := by
          have : swapBitIdx i j ((t - sh) / B) = (t - sh) / B + (2 ^ j - 2 ^ i) := by
            have hgei : 2 ^ i ≤ (t - sh) / B := ge_two_pow_of_testBit_true h1i
            have hdi_j : ((t - sh) / B - 2 ^ i).testBit j = false := by
              rw [testBit_sub_two_pow_of_true _ i j h1i, if_neg hij.ne']; exact h0j
            apply Nat.eq_of_testBit_eq; intro k
            rw [swapBitIdx_testBit i j _ k hij, h0j, h1i]
            have hst : (t - sh) / B + (2 ^ j - 2 ^ i) = ((t - sh) / B - 2 ^ i) + 2 ^ j := by omega
            rw [hst, testBit_add_two_pow_of_false _ j k hdi_j, testBit_sub_two_pow_of_true _ i k h1i]
            by_cases h1 : k = j
            · simp [h1, hij.ne']
            · by_cases h2 : k = i <;> simp [h1, h2, hij.ne]
          rw [← this]
          exact swapBitIdx_lt i j _ nBits hij hjn hsub_idx_lt
        have hdm := Nat.div_add_mod (t - sh) B
        have hmb := Nat.mod_lt (t - sh) hB
        have : t < B * 2 ^ nBits := by
          calc t = (t - sh) + sh := (Nat.sub_add_cancel hle).symm
          _ = (B * ((t - sh) / B) + (t - sh) % B) + sh := by rw [hdm]
          _ = B * ((t - sh) / B + (2 ^ j - 2 ^ i)) + (t - sh) % B := by rw [hsh]; ring
          _ < B * ((t - sh) / B + (2 ^ j - 2 ^ i)) + B := by omega
          _ = B * ((t - sh) / B + (2 ^ j - 2 ^ i) + 1) := by ring
          _ ≤ B * 2 ^ nBits := Nat.mul_le_mul_left B hsum_lt
        exact hnot this
      rw [hm_tb, hm1]; simp
    · have hnd : decide (t ≥ sh) = false := decide_eq_false hle
      rw [hm_tb, hnd]; simp


def stepPerm : (ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ
  | (i, j, _, _), idx => swapBitIdx i j idx


def swapStepsValid (B nBits : ℕ) (steps : List (ℕ × ℕ × ℕ × ℕ)) : Prop :=
  ∀ s ∈ steps, s.1 < s.2.1 ∧ s.2.1 < nBits ∧ s = mkSwapStep B nBits s.1 s.2.1


theorem applySwaps_eq (B nBits : ℕ) (hB : 0 < B) (steps : List (ℕ × ℕ × ℕ × ℕ))
    (hvalid : swapStepsValid B nBits steps) :
    ∀ f : ℕ → ℕ, (∀ idx < 2 ^ nBits, f idx < 2 ^ B) →
      applySwaps steps (word (2 ^ B) (2 ^ nBits) f) =
        word (2 ^ B) (2 ^ nBits) (fun idx => f (steps.foldr stepPerm idx)) := by
  induction steps with
  | nil => intro f _; rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, j, sh, m⟩
    intro f hf
    have hhd := hvalid (i, j, sh, m) List.mem_cons_self
    dsimp only at hhd
    have htl : swapStepsValid B nBits tl := fun s hs => hvalid s (List.mem_cons_of_mem _ hs)
    have hmk : (i, j, sh, m) = mkSwapStep B nBits i j := hhd.2.2
    have hsh : sh = (mkSwapStep B nBits i j).2.2.1 := congrArg (fun t => t.2.2.1) hmk
    have hm : m = (mkSwapStep B nBits i j).2.2.2 := congrArg (fun t => t.2.2.2) hmk
    unfold applySwaps
    rw [hsh, hm, applySwap_eq B nBits i j hB hhd.1 hhd.2.1 f hf]
    have hf' : ∀ idx < 2 ^ nBits, f (swapBitIdx i j idx) < 2 ^ B := fun idx hidx =>
      hf _ (swapBitIdx_lt i j idx nBits hhd.1 hhd.2.1 hidx)
    rw [ih htl (fun idx => f (swapBitIdx i j idx)) hf']
    rfl


theorem revSwaps_valid (B nBits fuel lo hi : ℕ) (hhi : hi < nBits) :
    swapStepsValid B nBits (revSwaps B nBits fuel lo hi) := by
  induction fuel generalizing lo hi with
  | zero => intro s hs; simp [revSwaps] at hs
  | succ fuel ih =>
    intro s hs
    unfold revSwaps at hs
    split_ifs at hs with hlt
    · rcases List.mem_cons.mp hs with rfl | hs'
      · exact ⟨hlt, hhi, rfl⟩
      · exact ih (lo + 1) (hi - 1) (by omega) s hs'
    · simp at hs


theorem unrotSteps_valid (p d : ℕ) :
    swapStepsValid 72 (p + d) (mkUnrotSteps 72 p d) := by
  unfold mkUnrotSteps
  split_ifs with hd0
  · intro s hs; simp at hs
  · have hdpos : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at hd0)
    intro s hs
    simp only [List.mem_append] at hs
    rcases hs with (hs | hs) | hs
    · exact revSwaps_valid 72 (p + d) d 0 (d - 1) (by omega) s hs
    · by_cases hp : p = 0
      · subst hp; unfold revSwaps at hs; simp at hs
      · exact revSwaps_valid 72 (p + d) p d (p + d - 1) (by omega) s hs
    · exact revSwaps_valid 72 (p + d) (p + d) 0 (p + d - 1) (by omega) s hs


theorem revSwaps_eq (B nBits fuel lo hi idx k : ℕ)
    (hfuel : hi - lo ≤ 2 * fuel) :
    ((revSwaps B nBits fuel lo hi).foldr stepPerm idx).testBit k =
      if lo ≤ k ∧ k ≤ hi then idx.testBit (lo + hi - k) else idx.testBit k := by
  induction fuel generalizing lo hi idx k with
  | zero =>
    have hge : ¬ (lo < hi) := by omega
    unfold revSwaps
    dsimp only [List.foldr]
    split_ifs with hk
    · have h1 : lo = hi := by omega
      have h2 : k = lo := by omega
      simp [h1, h2]
    · rfl
  | succ fuel ih =>
    unfold revSwaps
    by_cases hlt : lo < hi
    · rw [if_pos hlt]
      simp only [List.foldr_cons, stepPerm, mkSwapStep]
      have hsub : (hi - 1) - (lo + 1) ≤ 2 * fuel := by omega
      rw [swapBitIdx_testBit lo hi _ k hlt]
      by_cases hk1 : k = lo
      · rw [if_pos hk1]
        have ih1 := ih (lo + 1) (hi - 1) idx hi hsub
        have hno : ¬ (lo + 1 ≤ hi ∧ hi ≤ hi - 1) := by omega
        rw [if_neg hno] at ih1
        rw [ih1, if_pos (by omega : lo ≤ k ∧ k ≤ hi), hk1, show lo + hi - lo = hi by omega]
      · by_cases hk2 : k = hi
        · rw [if_neg hk1, if_pos hk2]
          have ih1 := ih (lo + 1) (hi - 1) idx lo hsub
          have hno : ¬ (lo + 1 ≤ lo ∧ lo ≤ hi - 1) := by omega
          rw [if_neg hno] at ih1
          rw [ih1, if_pos (by omega : lo ≤ k ∧ k ≤ hi), hk2, show lo + hi - hi = lo by omega]
        · rw [if_neg hk1, if_neg hk2]
          have ih1 := ih (lo + 1) (hi - 1) idx k hsub
          have h1 : (lo ≤ k ∧ k ≤ hi) ↔ (lo + 1 ≤ k ∧ k ≤ hi - 1) := by omega
          rw [ih1]
          by_cases hm : lo + 1 ≤ k ∧ k ≤ hi - 1
          · rw [if_pos hm, if_pos (h1.mpr hm), show lo + 1 + (hi - 1) - k = lo + hi - k by omega]
          · rw [if_neg hm, if_neg (mt h1.mp hm)]
    · rw [if_neg hlt]
      simp only [List.foldr_nil]
      split_ifs with hk
      · have h1 : lo = hi := by omega
        have h2 : k = lo := by omega
        simp [h1, h2]
      · rfl


theorem unrotSteps_eq (p d idx : ℕ) (hidx : idx < 2 ^ (p + d)) :
    (mkUnrotSteps 72 p d).foldr stepPerm idx = (idx % 2 ^ p) * 2 ^ d + idx / 2 ^ p := by
  by_cases hd : d = 0
  · subst hd
    unfold mkUnrotSteps
    simp only [Nat.beq_refl, ↓reduceIte, List.foldr_nil, Nat.pow_zero, Nat.mul_one]
    have hidx' : idx < 2 ^ p := by simpa using hidx
    rw [Nat.mod_eq_of_lt hidx', Nat.div_eq_of_lt hidx', Nat.add_zero]
  · have hd0 : Nat.beq d 0 = false := by
      rw [Bool.eq_false_iff]; intro h; exact hd (Nat.beq_eq.mp h)
    have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    unfold mkUnrotSteps
    rw [ite_eq_right (by simp [hd0])]
    dsimp only
    rw [List.foldr_append, List.foldr_append]
    set r3 := (revSwaps 72 (p + d) (p + d) 0 (p + d - 1)).foldr stepPerm idx
    set r2 := (revSwaps 72 (p + d) p d (p + d - 1)).foldr stepPerm r3
    set r1 := (revSwaps 72 (p + d) d 0 (d - 1)).foldr stepPerm r2
    have hdiv_lt : idx / 2 ^ p < 2 ^ d := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos p), Nat.mul_comm, ← pow_add]; exact hidx
    have hrhs_lt : (idx % 2 ^ p) * 2 ^ d + idx / 2 ^ p < 2 ^ (p + d) := by
      have hmp : idx % 2 ^ p + 1 ≤ 2 ^ p := Nat.mod_lt idx (Nat.two_pow_pos p)
      have h1 : (idx % 2 ^ p) * 2 ^ d ≤ (2 ^ p - 1) * 2 ^ d := Nat.mul_le_mul_right _ (by omega)
      have h2 : (2 ^ p - 1) * 2 ^ d + 2 ^ d = 2 ^ p * 2 ^ d := by
        rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos p))]
      rw [pow_add]; omega
    apply Nat.eq_of_testBit_eq
    intro k
    have h1 : r1.testBit k = if k ≤ d - 1 then r2.testBit (d - 1 - k) else r2.testBit k := by
      simpa [r1] using revSwaps_eq 72 (p + d) d 0 (d - 1) r2 k (by omega)
    have h2 : ∀ k', r2.testBit k' = if d ≤ k' ∧ k' ≤ p + d - 1 then r3.testBit (d + (p + d - 1) - k') else r3.testBit k' := by
      intro k'; simpa [r2] using revSwaps_eq 72 (p + d) p d (p + d - 1) r3 k' (by omega)
    have h3 : ∀ k'', r3.testBit k'' = if k'' ≤ p + d - 1 then idx.testBit (p + d - 1 - k'') else idx.testBit k'' := by
      intro k''; simpa [r3] using revSwaps_eq 72 (p + d) (p + d) 0 (p + d - 1) idx k'' (by omega)
    have hrhs : ((idx % 2 ^ p) * 2 ^ d + idx / 2 ^ p).testBit k =
        if k < d then idx.testBit (p + k) else if k < p + d then idx.testBit (k - d) else false := by
      have hsplit : (idx % 2 ^ p) * 2 ^ d + idx / 2 ^ p = idx / 2 ^ p + 2 ^ d * (idx % 2 ^ p) := by ring
      rw [hsplit]
      split_ifs with hkd hkp
      · have h1' : (idx / 2 ^ p + 2 ^ d * (idx % 2 ^ p)).testBit k = (idx / 2 ^ p).testBit k := by
          have hmod_tb := Nat.testBit_mod_two_pow (idx / 2 ^ p + 2 ^ d * (idx % 2 ^ p)) d k
          rw [decide_eq_true hkd, Bool.true_and, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdiv_lt] at hmod_tb
          exact hmod_tb.symm
        rw [h1', Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          Nat.div_div_eq_div_mul, ← pow_add]
      · have hkd' : d ≤ k := by omega
        have hsh_eq : (idx / 2 ^ p + 2 ^ d * (idx % 2 ^ p)) / 2 ^ d = idx % 2 ^ p := by
          rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos d), Nat.div_eq_of_lt hdiv_lt, zero_add]
        have hev : (idx / 2 ^ p + 2 ^ d * (idx % 2 ^ p)).testBit k = (idx % 2 ^ p).testBit (k - d) := by
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
            show 2 ^ k = 2 ^ d * 2 ^ (k - d) by rw [← pow_add, Nat.add_sub_cancel' hkd'],
            ← Nat.div_div_eq_div_mul, hsh_eq]
        rw [hev, Nat.testBit_mod_two_pow, decide_eq_true (by omega : k - d < p), Bool.true_and]
      · rw [Nat.testBit_lt_two_pow (by linarith [Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show p + d ≤ k by omega)])]
    change r1.testBit k = _
    rw [hrhs, h1]
    by_cases hkd : k < d
    · rw [ite_eq_left (by omega : k ≤ d - 1), ite_eq_left hkd]
      rw [h2 (d - 1 - k), ite_eq_right (by omega : ¬ (d ≤ d - 1 - k ∧ d - 1 - k ≤ p + d - 1)),
        h3 (d - 1 - k), ite_eq_left (by omega : d - 1 - k ≤ p + d - 1),
        show p + d - 1 - (d - 1 - k) = p + k by omega]
    · rw [ite_eq_right (by omega : ¬ (k ≤ d - 1)), ite_eq_right hkd]
      by_cases hkp : k < p + d
      · rw [ite_eq_left hkp, h2 k, ite_eq_left (by omega : d ≤ k ∧ k ≤ p + d - 1),
          h3 (d + (p + d - 1) - k), ite_eq_left (by omega : d + (p + d - 1) - k ≤ p + d - 1),
          show p + d - 1 - (d + (p + d - 1) - k) = k - d by omega]
      · rw [ite_eq_right hkp, h2 k, ite_eq_right (by omega : ¬ (d ≤ k ∧ k ≤ p + d - 1)),
          h3 k, ite_eq_right (by omega : ¬ (k ≤ p + d - 1))]
        exact Nat.testBit_lt_two_pow (hidx.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))


theorem word_nested (W N M : ℕ) (hM : 0 < M) (g : ℕ → ℕ → ℕ)
    (hg : ∀ i < N, ∀ j < M, g i j < 2 ^ W) :
    word (2 ^ (W * M)) N (fun i => word (2 ^ W) M (fun j => g i j)) =
      word (2 ^ W) (N * M) (fun idx => g (idx / M) (idx % M)) := by
  induction N with
  | zero => simp [word]
  | succ N ih =>
    simp only [word, Finset.sum_range_succ]
    change word (2 ^ (W * M)) N (fun i => word (2 ^ W) M (fun j => g i j)) +
        word (2 ^ W) M (fun j => g N j) * (2 ^ (W * M)) ^ N =
      word (2 ^ W) ((N + 1) * M) (fun idx => g (idx / M) (idx % M))
    rw [ih (fun i hi j hj => hg i (Nat.lt_succ_of_lt hi) j hj),
      Nat.succ_mul, word_split (2 ^ W) (N * M) M, ← pow_mul 2 (W * M) N, ← pow_mul 2 W (N * M),
      show W * M * N = W * (N * M) by ring, mul_comm (2 ^ (W * (N * M)))]
    refine congrArg₂ (· + ·) rfl (congrArg (· * 2 ^ (W * (N * M))) ?_)
    apply word_congr; intro j hj
    rw [mul_comm N M, Nat.mul_add_div hM, Nat.div_eq_of_lt hj, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hj]


theorem unrot_eq (p d : ℕ) (F : ℕ → ℕ → ℕ)
    (hF : ∀ r < 2 ^ p, ∀ c < 2 ^ d, F r c < 2 ^ 72) :
    applySwaps (mkUnrotSteps 72 p d)
      (word (2 ^ (72 * 2 ^ d)) (2 ^ p) (fun r => word (2 ^ 72) (2 ^ d) (fun c => F r c))) =
      word (2 ^ (72 * 2 ^ p)) (2 ^ d) (fun c => word (2 ^ 72) (2 ^ p) (fun r => F r c)) := by
  have hdpos : 0 < 2 ^ d := Nat.two_pow_pos d
  have hppos : 0 < 2 ^ p := Nat.two_pow_pos p
  rw [word_nested 72 (2 ^ p) (2 ^ d) hdpos F hF,
    show 2 ^ p * 2 ^ d = 2 ^ (p + d) by rw [← pow_add]]
  have hlt : ∀ idx < 2 ^ (p + d), F (idx / 2 ^ d) (idx % 2 ^ d) < 2 ^ 72 := fun idx hidx =>
    hF (idx / 2 ^ d) ((Nat.div_lt_iff_lt_mul hdpos).mpr (by rw [← pow_add]; exact hidx))
      (idx % 2 ^ d) (Nat.mod_lt _ hdpos)
  rw [applySwaps_eq 72 (p + d) (by decide) (mkUnrotSteps 72 p d) (unrotSteps_valid p d) _ hlt]
  have hcongr : word (2 ^ 72) (2 ^ (p + d))
      (fun idx => F ((mkUnrotSteps 72 p d).foldr stepPerm idx / 2 ^ d)
        ((mkUnrotSteps 72 p d).foldr stepPerm idx % 2 ^ d)) =
      word (2 ^ 72) (2 ^ (p + d)) (fun idx => F (idx % 2 ^ p) (idx / 2 ^ p)) := by
    apply word_congr; intro idx hidx
    rw [unrotSteps_eq p d idx hidx]
    have hdm_lt : idx / 2 ^ p < 2 ^ d := (Nat.div_lt_iff_lt_mul hppos).mpr (by rw [Nat.mul_comm, ← pow_add]; exact hidx)
    rw [show (idx % 2 ^ p) * 2 ^ d + idx / 2 ^ p = idx / 2 ^ p + 2 ^ d * (idx % 2 ^ p) by ring,
      Nat.add_mul_div_left _ _ hdpos, Nat.div_eq_of_lt hdm_lt, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdm_lt]
  rw [hcongr, show 2 ^ (p + d) = 2 ^ d * 2 ^ p by rw [← pow_add, Nat.add_comm]]
  exact (word_nested 72 (2 ^ d) (2 ^ p) hppos (fun c r => F r c) (fun c hc r hr => hF r hr c hc)).symm


theorem splitBitStep_eq (U : ℕ) :
    ∀ d (H : ℕ → ℕ), (∀ c < 2 ^ d, H c < 2 ^ U) →
      let res := splitWordLevels (mkSplitBitLevels U d) (word (2 ^ U) (2 ^ d) H)
      res.length = 2 ^ d ∧ ∀ c < 2 ^ d, res.getD c 0 = H c := by
  intro d
  induction d with
  | zero =>
    intro H _
    unfold mkSplitBitLevels splitWordLevels
    simp only [Nat.pow_zero, word, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
    exact ⟨rfl, fun c hc => by rw [show c = 0 by omega]; simp⟩
  | succ d ih =>
    intro H hH
    unfold mkSplitBitLevels splitWordLevels
    set sh := Nat.mul U (Nat.shiftLeft 1 d)
    have hsh : sh = U * 2 ^ d := by simp [sh, Nat.shiftLeft_eq]
    have h2d1 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ']; ring
    have hsp : word (2 ^ U) (2 ^ (d + 1)) H =
        word (2 ^ U) (2 ^ d) H + word (2 ^ U) (2 ^ d) (fun c => H (c + 2 ^ d)) * 2 ^ sh := by
      rw [h2d1, word_split (2 ^ U) (2 ^ d) (2 ^ d), ← pow_mul, mul_comm (2 ^ (U * 2 ^ d)), hsh]
      refine congrArg₂ (· + ·) rfl (congrArg (· * 2 ^ (U * 2 ^ d)) ?_)
      apply word_congr; intro c _; rw [Nat.add_comm]
    have hlo_lt : word (2 ^ U) (2 ^ d) H < 2 ^ sh := by
      rw [hsh]; exact word_lt_two_pow U (2 ^ d) H (fun c hc => hH c (by omega))
    have hlo : Nat.land (word (2 ^ U) (2 ^ (d + 1)) H) (Nat.sub (Nat.shiftLeft 1 sh) 1) =
        word (2 ^ U) (2 ^ d) H := by
      change (word (2 ^ U) (2 ^ (d + 1)) H &&& ((1 <<< sh) - 1)) = _
      rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod, hsp, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hlo_lt]
    have hhi : Nat.shiftRight (word (2 ^ U) (2 ^ (d + 1)) H) sh =
        word (2 ^ U) (2 ^ d) (fun c => H (c + 2 ^ d)) := by
      change (word (2 ^ U) (2 ^ (d + 1)) H) >>> sh = _
      rw [Nat.shiftRight_eq_div_pow, hsp, Nat.add_mul_div_right _ _ (Nat.two_pow_pos sh),
        Nat.div_eq_of_lt hlo_lt, zero_add]
    have hbranch :
        splitWordLevels (mkSplitBitLevels U d) (word (2 ^ U) (2 ^ d) H) ++
        splitWordLevels (mkSplitBitLevels U d) (word (2 ^ U) (2 ^ d) (fun c => H (c + 2 ^ d))) =
        (if Nat.beq (word (2 ^ U) (2 ^ (d + 1)) H) 0 then
           splitWordLevels (mkSplitBitLevels U d) 0 ++ splitWordLevels (mkSplitBitLevels U d) 0
         else
           fBeq (Nat.land (word (2 ^ U) (2 ^ (d + 1)) H) (Nat.sub (Nat.shiftLeft 1 sh) 1)) fun lo =>
           fBeq (Nat.shiftRight (word (2 ^ U) (2 ^ (d + 1)) H) sh) fun hi =>
           splitWordLevels (mkSplitBitLevels U d) lo ++
           splitWordLevels (mkSplitBitLevels U d) hi) := by
      by_cases hx0 : Nat.beq (word (2 ^ U) (2 ^ (d + 1)) H) 0 = true
      · have hw0 := Nat.beq_eq.mp hx0
        have hlo0 : word (2 ^ U) (2 ^ d) H = 0 := by rw [← hlo, hw0]; simp
        have hhi0 : word (2 ^ U) (2 ^ d) (fun c => H (c + 2 ^ d)) = 0 := by rw [← hhi, hw0]; simp
        simp [hx0, hlo0, hhi0]
      · rw [if_neg hx0]
        simp only [fBeq_eq, hlo, hhi]
    dsimp only
    rw [← hbranch]
    have ihL := ih H (fun c hc => hH c (by omega))
    have ihR := ih (fun c => H (c + 2 ^ d)) (fun c hc => hH (c + 2 ^ d) (by omega))
    refine ⟨by simp [List.length_append, ihL.1, ihR.1, h2d1], fun c hc => ?_⟩
    by_cases hcL : c < 2 ^ d
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [ihL.1]; exact hcL),
        ← List.getD_eq_getElem?_getD]
      exact ihL.2 c hcL
    · have hge' : (splitWordLevels (mkSplitBitLevels U d) (word (2 ^ U) (2 ^ d) H)).length ≤ c := by
        rw [ihL.1]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge', ihL.1,
        ← List.getD_eq_getElem?_getD, ihR.2 (c - 2 ^ d) (by rw [h2d1] at hc; omega),
        Nat.sub_add_cancel (by omega)]


private theorem foldr_sDo3ABeq (t27 : List (ℕ × ℕ × ℕ)) (m24 : ℕ) (chunks : List ℕ) :
    let out := chunks.foldr (fun chunk acc => sDo3ABeq t27 m24 chunk ++ acc) []
    out.length = 3 * chunks.length ∧
    ∀ g < 3 * chunks.length, out.getD g 0 = (sDo3ABeq t27 m24 (chunks.getD (g / 3) 0)).getD (g % 3) 0 := by
  induction chunks with
  | nil => simp
  | cons hd tl ih =>
    dsimp only at ih ⊢
    simp only [List.foldr_cons, List.length_append, List.length_cons]
    have hs3 : (sDo3ABeq t27 m24 hd).length = 3 := by
      unfold sDo3ABeq
      split_ifs <;> simp
    refine ⟨by rw [hs3, ih.1]; ring, fun g hg => ?_⟩
    by_cases hg3 : g < 3
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hs3]; exact hg3),
        ← List.getD_eq_getElem?_getD, show g / 3 = 0 by omega, show g % 3 = g by omega]
      rfl
    · have hle : (sDo3ABeq t27 m24 hd).length ≤ g := by rw [hs3]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hle, hs3,
        ← List.getD_eq_getElem?_getD, ih.2 (g - 3) (by omega),
        show g / 3 = (g - 3) / 3 + 1 by omega, show g % 3 = (g - 3) % 3 by omega]
      rfl


private theorem word_extract_word (W : ℕ) (hW : 0 < W) :
    ∀ N x, x < 2 ^ (W * N) → word (2 ^ W) N (fun c => (x >>> (W * c)) % 2 ^ W) = x := by
  intro N
  induction N with
  | zero =>
    intro x hx
    simp only [Nat.mul_zero, pow_zero] at hx
    simp [word, show x = 0 by omega]
  | succ N ih =>
    intro x hx
    unfold word
    rw [Finset.sum_range_succ']
    have hshift : ∀ c, (x >>> (W * (c + 1))) % 2 ^ W = ((x >>> W) >>> (W * c)) % 2 ^ W := fun c => by
      rw [Nat.mul_add_one, Nat.add_comm, Nat.shiftRight_add]
    have hlt_sh : x >>> W < 2 ^ (W * N) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos W), ← pow_add,
        show W * N + W = W * (N + 1) by ring]
      exact hx
    have hih := ih (x >>> W) hlt_sh
    have hcongr : (∑ c ∈ Finset.range N, ((x >>> (W * (c + 1))) % 2 ^ W) * (2 ^ W) ^ (c + 1)) =
        2 ^ W * word (2 ^ W) N (fun c => ((x >>> W) >>> (W * c)) % 2 ^ W) := by
      unfold word
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl fun c _ => ?_
      rw [hshift c, pow_succ']
      ring
    rw [hcongr, hih, pow_zero, Nat.mul_one]
    dsimp only
    rw [Nat.mul_zero, Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow]
    exact Nat.div_add_mod x (2 ^ W)


theorem splitBitRun_eq (p d72 : ℕ) (F : ℕ → ℕ)
    (hF : ∀ r < 2 ^ p, F r < 2 ^ (72 * 2 ^ d72)) :
    let t27 := tables p 27 72
    let m24 := Bmor10797aCore.Stage1Bridge.blockMask p 72 24
    let unrotSteps := mkUnrotSteps 72 p d72
    let splitLevels := mkSplitBitLevels (72 * 2 ^ p) d72
    let res := splitBitRun t27 m24 unrotSteps splitLevels (word (2 ^ (72 * 2 ^ d72)) (2 ^ p) F)
    res.length = 3 * 2 ^ d72 ∧
    ∀ g < 3 * 2 ^ d72, res.getD g 0 = word (2 ^ 27) (2 ^ p) (fun r => (F r >>> (24 * g)) % 2 ^ 24) := by
  dsimp only
  let G : ℕ → ℕ → ℕ := fun r c => ((F r) >>> (72 * c)) % 2 ^ 72
  have hG : ∀ r < 2 ^ p, ∀ c < 2 ^ d72, G r c < 2 ^ 72 := fun r _ c _ => Nat.mod_lt _ (by decide)
  have hF_nested : word (2 ^ (72 * 2 ^ d72)) (2 ^ p) F =
      word (2 ^ (72 * 2 ^ d72)) (2 ^ p) (fun r => word (2 ^ 72) (2 ^ d72) (fun c => G r c)) := by
    apply word_congr; intro r hr
    exact (word_extract_word 72 (by decide) (2 ^ d72) (F r) (hF r hr)).symm
  unfold splitBitRun
  rw [hF_nested, unrot_eq p d72 G hG]
  have hchunk_lt : ∀ c < 2 ^ d72, word (2 ^ 72) (2 ^ p) (fun r => G r c) < 2 ^ (72 * 2 ^ p) :=
    fun c hc => word_lt_two_pow 72 (2 ^ p) (fun r => G r c) (fun r hr => hG r hr c hc)
  have hsp := splitBitStep_eq (72 * 2 ^ p) d72 (fun c => word (2 ^ 72) (2 ^ p) (fun r => G r c)) hchunk_lt
  set chunks := splitWordLevels (mkSplitBitLevels (72 * 2 ^ p) d72)
      (word (2 ^ (72 * 2 ^ p)) (2 ^ d72) fun c => word (2 ^ 72) (2 ^ p) fun r => G r c)
  have hfold := foldr_sDo3ABeq (tables p 27 72) (Bmor10797aCore.Stage1Bridge.blockMask p 72 24) chunks
  refine ⟨by rw [hfold.1, hsp.1], fun g hg => ?_⟩
  rw [hfold.2 g (by rw [hsp.1]; exact hg)]
  have hg3 : g / 3 < 2 ^ d72 := by omega
  rw [hsp.2 (g / 3) hg3, sDo3ABeq_eq, sDo3A_eq p (tables p 27 72) (Bmor10797aCore.Stage1Bridge.blockMask p 72 24) rfl rfl
    (fun r => G r (g / 3)) (fun r hr => hG r hr (g / 3) hg3)]
  have hm3 : g % 3 = 0 ∨ g % 3 = 1 ∨ g % 3 = 2 := by omega
  have hsh_eq : ∀ r, ((G r (g / 3)) >>> (24 * (g % 3))) % 2 ^ 24 = ((F r) >>> (24 * g)) % 2 ^ 24 := fun r => by
    dsimp only [G]
    rw [mod_shift_mod_24 _ 72 (24 * (g % 3)) (by omega), ← Nat.shiftRight_add,
      show 72 * (g / 3) + 24 * (g % 3) = 24 * g by omega]
  rcases hm3 with hm | hm | hm
  · rw [hm]; simp only [List.getD_cons_zero]; apply word_congr; intro r _; simpa [hm] using hsh_eq r
  · rw [hm]; simp only [List.getD_cons_succ, List.getD_cons_zero]; apply word_congr; intro r _; simpa [hm] using hsh_eq r
  · rw [hm]; simp only [List.getD_cons_succ, List.getD_cons_zero]; apply word_congr; intro r _; simpa [hm] using hsh_eq r


theorem evalPageSplitBit_eq {M : ℕ} {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (ps specs : List (ℕ × ℕ × ℕ)) (maxSpan n72 d72 : ℕ)
    (hn72d : n72 = 2 ^ d72)
    (hps : ps = specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
    (hc : specsContig 0 specs) (hG : (specs.map fun t => t.2.2).sum ≤ 3 * n72) (hn72 : 1 ≤ n72) (hn72_ub : n72 ≤ 128)
    (hspanCap : maxSpan ≤ cap) (hqSpan : ∀ q bg gi, (q, bg, gi) ∈ specs → 1 < q ∧ maxSpan ≤ 253 * q)
    (b0 nMax : ℕ) (hnt : b0 + nMax < 16384)
    (hp : ∀ t, b0 ≤ t → t ≤ b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (hmono : ∀ j, 256 * b0 ≤ j → j < 256 * (b0 + nMax) →
      clampEdge (fastEdge unit (atIndex (atIndex unit 256)) j) ≤
      clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (j + 1)))
    (dTile b pgW : ℕ) (hb : b0 ≤ b) (hbu : b + 2 ^ dTile ≤ b0 + nMax)
    (hpg : evalPageTree ps maxSpan (72 * n72) loWord (2 ^ 288 - 1) (2 ^ 48 - 1)
      ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast)
      (atIndex unit 256) dTile b = some pgW) :
    let seed := atIndex (atIndex unit 256)
    let t27 := tables (8 + dTile) 27 72
    let m24 := Bmor10797aCore.Stage1Bridge.blockMask (8 + dTile) 72 24
    let unrotSteps := mkUnrotSteps 72 (8 + dTile) d72
    let splitLevels := mkSplitBitLevels (72 * 2 ^ (8 + dTile)) d72
    let gs := splitBitRun t27 m24 unrotSteps splitLevels pgW
    gs.length = 3 * n72 ∧
    (∀ g < 3 * n72, gs.getD g 0 = word (2 ^ 27) (2 ^ (8 + dTile)) (fun r => batchCellGroupVal specs seed unit (256 * b + r) g)) ∧
    (∀ r < 2 ^ (8 + dTile), clampEdge (fastEdge unit seed (256 * b + r + 1)) - clampEdge (fastEdge unit seed (256 * b + r)) ≤ maxSpan) := by
  have hev := evalPageTree_eq hu hm ps specs maxSpan (72 * n72) n72 hps hc rfl hG hspanCap
    (fun q bg gi hm => (hqSpan q bg gi hm).2) b0 nMax hnt hp hmono dTile b pgW hb hbu hpg
  let seed := atIndex (atIndex unit 256)
  let F : ℕ → ℕ := fun r =>
    let e0 := clampEdge (fastEdge unit seed (256 * b + r))
    let e1 := clampEdge (fastEdge unit seed (256 * b + r + 1))
    if e1 - e0 = 0 then 0 else
      word (2 ^ 24) (specs.map fun t => t.2.2).sum (fun g => batchGroupCell specs (e0 + 1) (e1 - e0) g)
  have hF_eq : ∀ r < 2 ^ (8 + dTile),
      (let e0 := clampEdge (fastEdge unit seed (256 * b + r))
       let e1 := clampEdge (fastEdge unit seed (256 * b + r + 1))
       if e1 - e0 = 0 then 0 else packBatchCell ps (e0 + 1) (sievedWord (e0 + 1) (e1 - e0))) = F r := fun r hr => by
    dsimp only [F, seed]
    split_ifs with h0
    · rfl
    · have hsp := hev.2 r hr
      dsimp only at hsp
      unfold packBatchCell
      rw [hps, ← segF_eq_sieved _ _ (hsp.trans hspanCap), packBatchCell_eq specs 0 _ _ hc (hsp.trans hspanCap)
        (fun q bg gi hmem a _ => by
          obtain ⟨hq1, hqsp⟩ := hqSpan q bg gi hmem
          have hcc := cellCount_le_div_succ q (clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r)) + 1)
            (clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r + 1)) - clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r))) a (by omega)
          have hnd : (clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r + 1)) - clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r))) / q ≤ 253 :=
            Nat.div_le_of_le_mul (hsp.trans (hqsp.trans (le_of_eq (mul_comm 253 q))))
          omega) 0]
      simp [Nat.add_comm]
  have hF_lt : ∀ r < 2 ^ (8 + dTile), F r < 2 ^ (72 * n72) := fun r hr => by
    dsimp only [F, seed]
    split_ifs with h0
    · exact Nat.two_pow_pos _
    · have hsp := hev.2 r hr
      dsimp only at hsp
      refine (word_lt_two_pow 24 _ _ fun g _ => batchGroupCell_lt specs _ _ g fun q bg gi hmem a _ => ?_).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))
      obtain ⟨hq1, hqsp⟩ := hqSpan q bg gi hmem
      have hcc := cellCount_le_div_succ q (clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r)) + 1)
        (clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r + 1)) - clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r))) a (by omega)
      have hnd : (clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r + 1)) - clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r))) / q ≤ 253 :=
        Nat.div_le_of_le_mul (hsp.trans (hqsp.trans (le_of_eq (mul_comm 253 q))))
      omega
  have hpg_F : pgW = word (2 ^ (72 * 2 ^ d72)) (2 ^ (8 + dTile)) F := by
    rw [hev.1, ← hn72d]; exact word_congr (2 ^ (72 * n72)) (2 ^ (8 + dTile)) _ F hF_eq
  dsimp only
  rw [hpg_F]
  have hs := splitBitRun_eq (8 + dTile) d72 F (by simpa [← hn72d] using hF_lt)
  dsimp only at hs
  refine ⟨by rw [hs.1, ← hn72d], fun g hg => ?_, hev.2⟩
  have hg' : g < 3 * 2 ^ d72 := by rw [← hn72d]; exact hg
  rw [hs.2 g hg']
  apply word_congr; intro r hr
  dsimp only [F, batchCellGroupVal]
  split_ifs with h0
  · simp
  · have hsp := hev.2 r hr
    dsimp only at hsp
    have h24 := word_group_24_lt_72 n72 (specs.map fun t => t.2.2).sum
      (fun g' => batchGroupCell specs (clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r)) + 1)
        (clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r + 1)) - clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r))) g')
      hG (fun g' _ => batchGroupCell_lt specs _ _ g' fun q bg gi hmem a _ => by
        obtain ⟨hq1, hqsp⟩ := hqSpan q bg gi hmem
        have hcc := cellCount_le_div_succ q (clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r)) + 1)
          (clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r + 1)) - clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r))) a (by omega)
        have hnd : (clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r + 1)) - clampEdge (fastEdge unit (atIndex (atIndex unit 256)) (256 * b + r))) / q ≤ 253 :=
          Nat.div_le_of_le_mul (hsp.trans (hqsp.trans (le_of_eq (mul_comm 253 q))))
        omega) g hg
    rw [h24]
    by_cases hlt : g < (specs.map fun t => t.2.2).sum
    · rw [ite_eq_left hlt]
    · rw [ite_eq_right hlt]
      exact (batchGroupCell_ge_sum 0 specs hc _ _ g (by simpa using Nat.le_of_not_lt hlt)).symm


def mergeSplitFast (shPage : ℕ) (xs ys : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ → List ℕ)
    (fun _ => [])
    (fun a _ ih ys =>
      match ys with
      | [] => []
      | b :: bs =>
        let m := if Nat.beq b 0 then a else Nat.add a (Nat.shiftLeft b shPage)
        fBeq m fun m' => m' :: ih bs)
    xs ys


private theorem mergeSplitFast_nil_left (shPage : ℕ) (ys : List ℕ) :
    mergeSplitFast shPage [] ys = [] := rfl


private theorem mergeSplitFast_cons_nil (shPage a : ℕ) (as : List ℕ) :
    mergeSplitFast shPage (a :: as) [] = [] := rfl


private theorem mergeSplitFast_cons_cons (shPage a b : ℕ) (as bs : List ℕ) :
    mergeSplitFast shPage (a :: as) (b :: bs) =
      (if Nat.beq b 0 then a else Nat.add a (Nat.shiftLeft b shPage)) :: mergeSplitFast shPage as bs := by
  change fBeq _ (fun m' => m' :: mergeSplitFast shPage as bs) = _
  rw [fBeq_eq]


theorem mergeSplitFast_length (shPage : ℕ) (xs ys : List ℕ) (hlen : xs.length = ys.length) :
    (mergeSplitFast shPage xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp at hlen ⊢; rfl
  | cons a as ih =>
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp [mergeSplitFast_cons_cons, ih bs hlen]


theorem mergeSplitFast_getD (shPage : ℕ) (xs ys : List ℕ) (g : ℕ)
    (hlen : xs.length = ys.length) (hg : g < xs.length) :
    (mergeSplitFast shPage xs ys).getD g 0 = xs.getD g 0 + ys.getD g 0 * 2 ^ shPage := by
  induction xs generalizing ys g with
  | nil => simp at hg
  | cons a as ih =>
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases g with
      | zero =>
        simp only [mergeSplitFast_cons_cons, List.getD_cons_zero]
        rw [beq_merge_add]; simp [Nat.shiftLeft_eq]
      | succ k =>
        simp only [mergeSplitFast_cons_cons, List.getD_cons_succ]
        exact ih bs k hlen (by simp only [List.length_cons] at hg; omega)


def evalBatchPagesTreeAux (ps : List (ℕ × ℕ × ℕ)) (maxSpan wTot loWord m288 m48 rIn oMask : ℕ)
    (tileUnit : ℕ × ℕ) (dTile : ℕ) (t27 : List (ℕ × ℕ × ℕ)) (m24 : ℕ)
    (unrotSteps : List (ℕ × ℕ × ℕ × ℕ)) (splitLevels : List (ℕ × ℕ))
    (fuel bLo nPages : ℕ) : Option (List ℕ) :=
  @Nat.rec (fun _ => ℕ → ℕ → Option (List ℕ))
    (fun bLo _ =>
      match evalPageTree ps maxSpan wTot loWord m288 m48 rIn oMask tileUnit dTile bLo with
      | none => none
      | some pgW => fBeq pgW fun pgW' => some (splitBitRun t27 m24 unrotSteps splitLevels pgW'))
    (fun _ ih bLo nPages =>
      if Nat.ble nPages 1 then
        match evalPageTree ps maxSpan wTot loWord m288 m48 rIn oMask tileUnit dTile bLo with
        | none => none
        | some pgW => fBeq pgW fun pgW' => some (splitBitRun t27 m24 unrotSteps splitLevels pgW')
      else
        let kL := Nat.div nPages 2
        let kR := Nat.sub nPages kL
        let bMid := Nat.add bLo (Nat.mul kL (Nat.shiftLeft 1 dTile))
        match ih bLo kL, ih bMid kR with
        | some xs, some ys =>
          let sh := Nat.mul 27 (Nat.mul kL (Nat.shiftLeft 1 (Nat.add 8 dTile)))
          some (mergeSplitFast sh xs ys)
        | _, _ => none)
    fuel bLo nPages


theorem evalBatchPagesTreeAux_zero (ps : List (ℕ × ℕ × ℕ)) (maxSpan wTot loWord m288 m48 rIn oMask : ℕ)
    (tileUnit : ℕ × ℕ) (dTile : ℕ) (t27 : List (ℕ × ℕ × ℕ)) (m24 : ℕ)
    (unrotSteps : List (ℕ × ℕ × ℕ × ℕ)) (splitLevels : List (ℕ × ℕ)) (bLo nPages : ℕ) :
    evalBatchPagesTreeAux ps maxSpan wTot loWord m288 m48 rIn oMask tileUnit dTile t27 m24 unrotSteps splitLevels
      0 bLo nPages =
      (match evalPageTree ps maxSpan wTot loWord m288 m48 rIn oMask tileUnit dTile bLo with
       | none => none
       | some pgW => fBeq pgW fun pgW' => some (splitBitRun t27 m24 unrotSteps splitLevels pgW')) := rfl


theorem evalBatchPagesTreeAux_succ (ps : List (ℕ × ℕ × ℕ)) (maxSpan wTot loWord m288 m48 rIn oMask : ℕ)
    (tileUnit : ℕ × ℕ) (dTile : ℕ) (t27 : List (ℕ × ℕ × ℕ)) (m24 : ℕ)
    (unrotSteps : List (ℕ × ℕ × ℕ × ℕ)) (splitLevels : List (ℕ × ℕ)) (fuel bLo nPages : ℕ) :
    evalBatchPagesTreeAux ps maxSpan wTot loWord m288 m48 rIn oMask tileUnit dTile t27 m24 unrotSteps splitLevels
      (fuel + 1) bLo nPages =
      (if Nat.ble nPages 1 then
         match evalPageTree ps maxSpan wTot loWord m288 m48 rIn oMask tileUnit dTile bLo with
         | none => none
         | some pgW => fBeq pgW fun pgW' => some (splitBitRun t27 m24 unrotSteps splitLevels pgW')
       else
         let kL := Nat.div nPages 2
         let kR := Nat.sub nPages kL
         let bMid := Nat.add bLo (Nat.mul kL (Nat.shiftLeft 1 dTile))
         match evalBatchPagesTreeAux ps maxSpan wTot loWord m288 m48 rIn oMask tileUnit dTile t27 m24 unrotSteps splitLevels fuel bLo kL,
               evalBatchPagesTreeAux ps maxSpan wTot loWord m288 m48 rIn oMask tileUnit dTile t27 m24 unrotSteps splitLevels fuel bMid kR with
         | some xs, some ys =>
           let sh := Nat.mul 27 (Nat.mul kL (Nat.shiftLeft 1 (Nat.add 8 dTile)))
           some (mergeSplitFast sh xs ys)
         | _, _ => none) := rfl


def evalBatchPagesTree (ps : List (ℕ × ℕ × ℕ)) (maxSpan n72 d72 loWord m288 m48 rIn oMask : ℕ)
    (tileUnit : ℕ × ℕ) (dTile bLo nPages : ℕ) : Option (List ℕ) :=
  let p := Nat.add 8 dTile
  forceN (Nat.mul 72 n72) fun wTot =>
  forceN (Nat.mul 72 (Nat.shiftLeft 1 p)) fun wChunk =>
  forceTables (tables p 27 72) fun t27 =>
  forceN (Bmor10797aCore.Stage1Bridge.blockMask p 72 24) fun m24 =>
  forceSwaps (mkUnrotSteps 72 p d72) fun unrotSteps =>
  forceSplitLevels (mkSplitBitLevels wChunk d72) fun splitLevels =>
  evalBatchPagesTreeAux ps maxSpan wTot loWord m288 m48 rIn oMask tileUnit dTile
    t27 m24 unrotSteps splitLevels nPages bLo nPages

end Bmor10797aEngine
end
