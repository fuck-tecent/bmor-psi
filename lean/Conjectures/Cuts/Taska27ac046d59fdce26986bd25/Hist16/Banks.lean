import Mathlib
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Hist16.Base
namespace A27AHist16
open Finset A27AWords A27ALanes A27ACompact A27ACompare A27AStride4 A27AFourier A27ABinTransfer A27ACountPoly
open A27AHistSwap A27AHistTile A27AEdgeTable A27AShortBridge A27ACenter A27AScale16Edges

noncomputable section

def qsA : List ℕ := [76, 88, 92]
def unitSlotsA : List ℕ := [1, 3, 5, 7, 9, 11, 13, 15, 17, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 59, 61, 63, 65, 67, 69, 71, 73, 75, 77, 79, 81, 83, 85, 89, 91, 93, 95, 97, 99, 101, 103, 105, 107, 111, 113, 115, 117, 119, 121, 123, 125, 127, 129, 133, 135, 137, 139, 141, 143, 145, 147, 149, 151, 155, 157, 159, 161, 163, 165, 167, 169, 171, 173, 175, 177, 179, 181, 183, 185, 189, 191, 193, 195, 197, 199, 201, 203, 205, 207, 209, 211, 213, 215, 217, 219, 221, 223, 225, 227, 229, 231, 235, 237, 239, 241, 243, 245, 247, 249, 251, 253, 255]

theorem slotVal_q76 (s sz r : ℕ) (hr : r < 76) : slotVal qsA s sz (0 + r) = cellCount 76 s sz r :=
  slotVal_of_head [] [88, 92] 76 s sz r hr
theorem slotVal_q88 (s sz r : ℕ) (hr : r < 88) : slotVal qsA s sz (76 + r) = cellCount 88 s sz r :=
  slotVal_of_head [76] [92] 88 s sz r hr
theorem slotVal_q92 (s sz r : ℕ) (hr : r < 92) : slotVal qsA s sz (164 + r) = cellCount 92 s sz r :=
  slotVal_of_head [76, 88] [] 92 s sz r hr

def r0A (s z : ℕ) : ℕ :=
  Bool.casesOn (Nat.beq z 0)
    (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 76))) 1062275985633534197379176413104937254659186235454063846398888276400807119721704485478325004530458571337778658972493002030693158675305414478819039957533174703887662541670786438063456255) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 88))) 84162174424773976115855838126082058648805436845170781751972494449099714468753293153818664580441415219631727501698851483408310916002940861810045036330430093599283578738055113571066620126149163476340692027772502015) (Nat.shiftLeft (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 92))) 361473786714651839609485931802192366508973300717001923159475447150424810286233407987951861887389439612274926783780351561999781998832434041296198795326329101623141899709787663433296905279066051548640942013290819886814068735) 704)) 608)) 0

theorem r0A_eq (s z : ℕ) : r0A s z = foldList qsA s z := by
  cases hbz : Nat.beq z 0 with
  | true =>
    have hz : z = 0 := Nat.eq_of_beq_eq_true hbz
    subst hz; unfold r0A; rw [hbz, foldList_zero]
  | false =>
    unfold r0A; rw [hbz]
    have hm0 : (1062275985633534197379176413104937254659186235454063846398888276400807119721704485478325004530458571337778658972493002030693158675305414478819039957533174703887662541670786438063456255 : ℕ) = Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 76)) 1 := by decide
    have hm1 : (84162174424773976115855838126082058648805436845170781751972494449099714468753293153818664580441415219631727501698851483408310916002940861810045036330430093599283578738055113571066620126149163476340692027772502015 : ℕ) = Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 88)) 1 := by decide
    have hm2 : (361473786714651839609485931802192366508973300717001923159475447150424810286233407987951861887389439612274926783780351561999781998832434041296198795326329101623141899709787663433296905279066051548640942013290819886814068735 : ℕ) = Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 92)) 1 := by decide
    have hsh0 : (608 : ℕ) = Nat.mul 8 76 := by decide
    have hsh1 : (704 : ℕ) = Nat.mul 8 88 := by decide
    have hz : Nat.shiftLeft 0 (Nat.mul 8 92) = 0 := Nat.zero_shiftLeft _
    have hadd0 : ∀ a : ℕ, Nat.add a 0 = a := Nat.add_zero
    dsimp only [foldList, foldCell, qsA]
    rw [hm0, hm1, hm2, hsh0, hsh1, hz, hadd0]

private def r8A : ℕ → ℕ → ℕ → ℕ := r8_32 cw r0A

noncomputable def rawA (t : ℕ) : ℕ :=
  bindN (boundsWord32Fast lower288 (anchor t).1) fun w =>
  bindN (clipB32Fast w) fun e =>
  bindN (Nat.land e 4294967295) fun s0 =>
  r8A (Nat.add s0 1) e (sievedFast (Nat.add s0 1) (Nat.sub (clipEdge (Nat.mul 256 (Nat.add t 1))) s0))

def slotAtA (j r : ℕ) : ℕ :=
  if r < qsA.sum then slotVal qsA (clipEdge j + 1) (clipEdge (j + 1) - clipEdge j) r else 0

theorem slotAtA_lt (j r : ℕ) (hj1 : 256 * tLo ≤ j) (hj2 : j < 256 * tEnd) : slotAtA j r < 256 := by
  unfold slotAtA
  split_ifs with hr
  · have hsp := histTile_spec (t := j / 256) (by dsimp only [tLo] at hj1 ⊢; omega) (by dsimp only [tEnd] at hj2 ⊢; omega)
    have hgap := (hsp.2.2.2.2 (j % 256) (Nat.mod_lt j (by decide))).2
    rw [Nat.div_add_mod] at hgap
    have hqs : ∀ q ∈ qsA, 0 < q ∧ maxGap < 254 * q := by decide
    have hcap : ∀ l : List ℕ, (∀ q ∈ l, 0 < q ∧ maxGap < 254 * q) → ∀ r0, slotVal l (clipEdge j + 1) (clipEdge (j + 1) - clipEdge j) r0 ≤ 254 := by
      intro l hl
      induction l with
      | nil => intro _; simp [slotVal]
      | cons q l ih =>
        intro r0; unfold slotVal
        split_ifs
        · have hq := hl q List.mem_cons_self
          exact count_cap_gen hq.1 (hgap.trans_lt hq.2)
        · exact ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)) _
    exact (hcap qsA hqs r).trans_lt (by decide)
  · decide

private theorem rawA_eq {t : ℕ} (ht1 : tLo ≤ t) (ht2 : t < tEnd) :
    rawA t = packed cw 256 (fun b => packed 8 (2 ^ C) (slotAtA (256 * t + b))) := by
  have hsp := histTile_spec ht1 (by omega)
  have hlo : boundsWord32Fast lower288 (anchor t).1 = packed 32 256 (fun i => edge (256 * t + i)) := by
    rw [boundsWord32Fast_eq, lower288_eq, boundsWord32_eq (hsp.1.trans (two_pow_lt_of_lt (by decide))) (fun i hi => (t0_lt hi).1)]
    apply same_pack; intro i hi
    unfold edge; rw [show (256 * t + i) / 256 = t by omega, show (256 * t + i) % 256 = i by omega]
  have hclip : clipB32Fast (packed 32 256 (fun i => edge (256 * t + i))) =
      packed 32 256 (fun i => clipEdge (256 * t + i)) := by
    rw [clipB32Fast_eq]
    exact clipB32_eq (by decide : B0 < 2 ^ 30) _ (fun i hi => (hsp.2.2.2.1 i hi).2)
      (fun i hi => by have := (hsp.2.2.2.1 i hi).1; omega)
  have hcfit : Fits 32 256 (fun i => clipEdge (256 * t + i)) := fun i _ =>
    (min_le_left B0 _).trans_lt (by decide : B0 < 2 ^ 32)
  have hs0 : Nat.land (packed 32 256 (fun i => clipEdge (256 * t + i))) 4294967295 =
      clipEdge (256 * t) := by
    have m32 : (4294967295 : ℕ) = (1 <<< 32) - 1 := by decide
    change packed 32 256 _ &&& 4294967295 = _
    rw [m32, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, ← Nat.one_shiftLeft]
    exact firstLane (fun i => clipEdge (256 * t + i)) hcfit (by decide)
  have hmono : ∀ i j, i ≤ j → j ≤ 256 → clipEdge (256 * t + i) ≤ clipEdge (256 * t + j) := by
    intro i j hij hj
    induction j with
    | zero => have : i = 0 := (by omega); subst this; exact le_rfl
    | succ j ih =>
      by_cases h : i ≤ j
      · exact (ih h (by omega)).trans (hsp.2.2.2.2 j (by omega)).1
      · have : i = j + 1 := (by omega); subst this; exact le_rfl
  have hgap : ∀ i < 256, clipEdge (256 * t + (i + 1)) - clipEdge (256 * t + i) ≤ maxGap := fun i hi => by
    have := (hsp.2.2.2.2 i hi).2; simpa only [Nat.add_assoc] using this
  have hspan : clipEdge (256 * (t + 1)) - clipEdge (256 * t) ≤ maxSpan := by
    have hacc : ∀ k ≤ 256, clipEdge (256 * t + k) - clipEdge (256 * t) ≤ k * maxGap := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have h1 := ih (by omega); have h2 := hgap k (by omega)
        have h3 := hmono 0 k (Nat.zero_le _) (by omega); simp only [Nat.add_zero] at h3
        have h4 := (hsp.2.2.2.2 k (by omega)).1; rw [Nat.add_assoc] at h4
        rw [Nat.succ_mul k maxGap]; omega
    have h256 := hacc 256 le_rfl
    rw [show 256 * t + 256 = 256 * (t + 1) by omega] at h256; exact h256
  unfold rawA; simp only [bindN_eq]; rw [hlo, hclip, hs0]
  change r8A (clipEdge (256 * t) + 1) (packed 32 256 (fun i => clipEdge (256 * t + i)))
    (sievedFast (clipEdge (256 * t) + 1) (clipEdge (256 * (t + 1)) - clipEdge (256 * t))) = _
  rw [sievedFast_eq' hspan, show 256 * (t + 1) = 256 * t + 2 ^ 8 by omega,
      show r8A = r8_32 cw r0A from rfl, r8_32_eq cw qsA r0A r0A_eq]
  have hqs : ∀ q ∈ qsA, 0 < q ∧ maxGap < 254 * q := by decide
  have hh := halves32_eq cw qsA hqs 8 (fun i => clipEdge (256 * t + i)) hcfit hmono hgap
  simp only [Nat.add_zero] at hh
  rw [show packed 32 256 (fun i => clipEdge (256 * t + i)) = packed 32 (2 ^ 8) (fun i => clipEdge (256 * t + i)) from rfl, hh]
  rw [show packed cw (2 ^ 8) (blockRow qsA (fun i => clipEdge (256 * t + i))) = packed cw 256 (blockRow qsA (fun i => clipEdge (256 * t + i))) from rfl]
  apply same_pack; intro b hb
  unfold blockRow; dsimp only
  have hpad := padded 8 qsA.sum (2 ^ C) (slotVal qsA (clipEdge (256 * t + b) + 1) (clipEdge (256 * t + (b + 1)) - clipEdge (256 * t + b))) (by decide)
  rw [← hpad]; apply same_pack; intro r _
  simp only [slotAtA, Nat.add_assoc]

noncomputable def joinTilesA : ℕ → ℕ → ℕ
  | 0, t => rawA t
  | m + 1, t =>
    Nat.add (joinTilesA m t)
      (Nat.shiftLeft (joinTilesA m (Nat.add t (Nat.shiftLeft 1 m))) (Nat.mul (cw * 256) (Nat.shiftLeft 1 m)))

private theorem joinTilesA_eq : ∀ m t, tLo ≤ t → t + 2 ^ m ≤ tEnd →
    joinTilesA m t = packed cw (2 ^ (8 + m)) (fun b => packed 8 (2 ^ C) (slotAtA (256 * t + b)))
  | 0, t, ht1, ht2 => by exact rawA_eq ht1 (by omega)
  | m + 1, t, ht1, ht2 => by
    unfold joinTilesA
    change joinTilesA m t + (joinTilesA m (t + (1 <<< m)) <<< (cw * 256 * (1 <<< m))) = _
    rw [Nat.one_shiftLeft]
    have hp2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; omega
    have h1 := joinTilesA_eq m t ht1 (le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) t) (by rwa [← hp2]))
    have h2 := joinTilesA_eq m (t + 2 ^ m) (le_trans ht1 (Nat.le_add_right _ _)) (by rw [hp2] at ht2; omega)
    have hexp : cw * 256 * 2 ^ m = cw * 2 ^ (8 + m) := by rw [pow_add]; ring
    have hdim : 2 ^ (8 + (m + 1)) = 2 ^ (8 + m) + 2 ^ (8 + m) := by
      rw [show 8 + (m + 1) = (8 + m) + 1 by omega, pow_succ]; omega
    have hsh : packed cw (2 ^ (8 + m)) (fun b => packed 8 (2 ^ C) (slotAtA (256 * (t + 2 ^ m) + b))) =
        packed cw (2 ^ (8 + m)) (fun b => packed 8 (2 ^ C) (slotAtA (256 * t + (2 ^ (8 + m) + b)))) := by
      apply same_pack; intro b _
      apply same_pack; intro r _
      exact congrArg (fun x => slotAtA x r) (by rw [pow_add]; ring)
    rw [h1, h2, hexp, shiftLeft_mul_eq, hsh, hdim, packed_split]

noncomputable def bankPackA (t : ℕ) : ℕ :=
  bindN (applySwapsConst (joinTilesA mBank t)) fun tr =>
    packUnitsW rowBits tr unitSlotsA

theorem bankPackA_extractRow {t u : ℕ} (ht1 : tLo ≤ t) (ht2 : t + bankTiles ≤ tEnd) (hu : u < unitSlotsA.length) :
    extractRow u (bankPackA t) = packed 8 bankBins (fun b => slotAtA (256 * t + b) (unitSlotsA.getD u 0)) := by
  have htr := transpose_eq C B swaps swaps_valid (fun i hi => swaps_rho ⟨i, hi⟩)
    (fun b r => if b < bankBins then slotAtA (256 * t + b) r else 0)
    (fun b r => by
      split_ifs with hb
      · exact slotAtA_lt _ _ (by dsimp only [tLo] at ht1 ⊢; omega) (by dsimp only [bankTiles, bankBins, tEnd] at ht2 hb ⊢; omega)
      · decide)
  have hj := joinTilesA_eq mBank t ht1 ht2
  have hjeq : packed (8 * 2 ^ C) (2 ^ B) (fun b => packed 8 (2 ^ C) (fun r => if b < bankBins then slotAtA (256 * t + b) r else 0)) =
      joinTilesA mBank t := by
    rw [hj]; apply same_pack; intro b hb; apply same_pack; intro r _
    rw [ite_eq_left (show b < bankBins from hb)]
  rw [hjeq] at htr
  unfold bankPackA
  rw [bindN_eq, applySwapsConst_eq, htr, packUnitsW_eq, extractRow_eq]
  have hfit_u : Fits rowBits unitSlotsA.length (fun j => extractRow (unitSlotsA.getD j 0) (packed (8 * 2 ^ B) (2 ^ C) (fun r => packed 8 (2 ^ B) (fun b => if b < bankBins then slotAtA (256 * t + b) r else 0)))) := fun j _ => by
    dsimp only; rw [extractRow_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [lane_word rowBits unitSlotsA.length _ hfit_u hu, extractRow_eq]
  have hrlt : unitSlotsA.getD u 0 < 2 ^ C := by
    have hall : unitSlotsA.all (fun r => decide (r < 2 ^ C)) = true := by decide
    have hmem : unitSlotsA.getD u 0 ∈ unitSlotsA := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]; exact List.getElem_mem hu
    simpa using List.all_eq_true.mp hall _ hmem
  have hrb : rowBits = 8 * 2 ^ B := rfl
  have hbb : 2 ^ B = bankBins := rfl
  have hfit : Fits (8 * 2 ^ B) (2 ^ C) (fun r => packed 8 (2 ^ B) (fun b => if b < bankBins then slotAtA (256 * t + b) r else 0)) := fun r _ =>
    packed_bound _ (fun b _ => by
      split_ifs with hb
      · exact slotAtA_lt _ _ (by dsimp only [tLo] at ht1 ⊢; omega) (by dsimp only [bankTiles, bankBins, tEnd] at ht2 hb ⊢; omega)
      · decide)
  rw [hrb, lane_word (8 * 2 ^ B) (2 ^ C) _ hfit hrlt, hbb]
  apply same_pack; intro b hb; rw [ite_eq_left hb]

abbrev PA (t : ℕ) := { x : ℕ // x = bankPackA t }
set_option maxRecDepth 65536 in
def kA0 : PA 862 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA1 : PA 878 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA2 : PA 894 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA3 : PA 910 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA4 : PA 926 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA5 : PA 942 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA6 : PA 958 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA7 : PA 974 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA8 : PA 990 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA9 : PA 1006 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA10 : PA 1022 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA11 : PA 1038 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA12 : PA 1054 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA13 : PA 1070 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA14 : PA 1086 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA15 : PA 1102 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA16 : PA 1118 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA17 : PA 1134 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA18 : PA 1150 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA19 : PA 1166 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA20 : PA 1182 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA21 : PA 1198 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA22 : PA 1214 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA23 : PA 1230 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA24 : PA 1246 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA25 : PA 1262 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA26 : PA 1278 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA27 : PA 1294 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA28 : PA 1310 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA29 : PA 1326 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA30 : PA 1342 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA31 : PA 1358 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA32 : PA 1374 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA33 : PA 1390 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA34 : PA 1406 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA35 : PA 1422 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA36 : PA 1438 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA37 : PA 1454 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA38 : PA 1470 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA39 : PA 1486 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA40 : PA 1502 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA41 : PA 1518 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA42 : PA 1534 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA43 : PA 1550 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA44 : PA 1566 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA45 : PA 1582 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA46 : PA 1598 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA47 : PA 1614 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA48 : PA 1630 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA49 : PA 1646 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA50 : PA 1662 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA51 : PA 1678 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA52 : PA 1694 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA53 : PA 1710 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA54 : PA 1726 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA55 : PA 1742 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA56 : PA 1758 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA57 : PA 1774 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA58 : PA 1790 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA59 : PA 1806 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA60 : PA 1822 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA61 : PA 1838 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA62 : PA 1854 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA63 : PA 1870 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA64 : PA 1886 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA65 : PA 1902 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA66 : PA 1918 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA67 : PA 1934 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA68 : PA 1950 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA69 : PA 1966 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA70 : PA 1982 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA71 : PA 1998 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA72 : PA 2014 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA73 : PA 2030 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA74 : PA 2046 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA75 : PA 2062 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA76 : PA 2078 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA77 : PA 2094 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA78 : PA 2110 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA79 : PA 2126 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA80 : PA 2142 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA81 : PA 2158 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA82 : PA 2174 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA83 : PA 2190 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA84 : PA 2206 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA85 : PA 2222 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA86 : PA 2238 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA87 : PA 2254 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA88 : PA 2270 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA89 : PA 2286 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA90 : PA 2302 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA91 : PA 2318 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA92 : PA 2334 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA93 : PA 2350 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA94 : PA 2366 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA95 : PA 2382 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA96 : PA 2398 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA97 : PA 2414 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA98 : PA 2430 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA99 : PA 2446 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA100 : PA 2462 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA101 : PA 2478 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA102 : PA 2494 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA103 : PA 2510 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA104 : PA 2526 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA105 : PA 2542 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA106 : PA 2558 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA107 : PA 2574 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA108 : PA 2590 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA109 : PA 2606 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA110 : PA 2622 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA111 : PA 2638 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA112 : PA 2654 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA113 : PA 2670 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA114 : PA 2686 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA115 : PA 2702 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA116 : PA 2718 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA117 : PA 2734 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA118 : PA 2750 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA119 : PA 2766 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA120 : PA 2782 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA121 : PA 2798 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA122 : PA 2814 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA123 : PA 2830 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA124 : PA 2846 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA125 : PA 2862 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA126 : PA 2878 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA127 : PA 2894 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA128 : PA 2910 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA129 : PA 2926 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA130 : PA 2942 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA131 : PA 2958 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA132 : PA 2974 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA133 : PA 2990 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA134 : PA 3006 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA135 : PA 3022 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA136 : PA 3038 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA137 : PA 3054 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA138 : PA 3070 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA139 : PA 3086 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA140 : PA 3102 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA141 : PA 3118 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA142 : PA 3134 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA143 : PA 3150 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA144 : PA 3166 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA145 : PA 3182 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA146 : PA 3198 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA147 : PA 3214 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA148 : PA 3230 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA149 : PA 3246 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA150 : PA 3262 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA151 : PA 3278 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA152 : PA 3294 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA153 : PA 3310 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA154 : PA 3326 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA155 : PA 3342 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA156 : PA 3358 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA157 : PA 3374 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA158 : PA 3390 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA159 : PA 3406 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA160 : PA 3422 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA161 : PA 3438 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA162 : PA 3454 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA163 : PA 3470 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA164 : PA 3486 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA165 : PA 3502 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA166 : PA 3518 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA167 : PA 3534 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA168 : PA 3550 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA169 : PA 3566 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA170 : PA 3582 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA171 : PA 3598 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA172 : PA 3614 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA173 : PA 3630 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA174 : PA 3646 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA175 : PA 3662 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA176 : PA 3678 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA177 : PA 3694 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA178 : PA 3710 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA179 : PA 3726 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA180 : PA 3742 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA181 : PA 3758 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA182 : PA 3774 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA183 : PA 3790 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA184 : PA 3806 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA185 : PA 3822 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA186 : PA 3838 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA187 : PA 3854 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA188 : PA 3870 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA189 : PA 3886 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA190 : PA 3902 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA191 : PA 3918 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA192 : PA 3934 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA193 : PA 3950 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA194 : PA 3966 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA195 : PA 3982 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA196 : PA 3998 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA197 : PA 4014 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA198 : PA 4030 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA199 : PA 4046 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA200 : PA 4062 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA201 : PA 4078 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA202 : PA 4094 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA203 : PA 4110 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA204 : PA 4126 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA205 : PA 4142 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA206 : PA 4158 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA207 : PA 4174 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA208 : PA 4190 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA209 : PA 4206 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA210 : PA 4222 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA211 : PA 4238 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA212 : PA 4254 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA213 : PA 4270 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA214 : PA 4286 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA215 : PA 4302 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA216 : PA 4318 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA217 : PA 4334 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA218 : PA 4350 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA219 : PA 4366 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA220 : PA 4382 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA221 : PA 4398 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA222 : PA 4414 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA223 : PA 4430 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA224 : PA 4446 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA225 : PA 4462 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA226 : PA 4478 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA227 : PA 4494 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA228 : PA 4510 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA229 : PA 4526 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA230 : PA 4542 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA231 : PA 4558 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA232 : PA 4574 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA233 : PA 4590 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA234 : PA 4606 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA235 : PA 4622 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA236 : PA 4638 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA237 : PA 4654 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA238 : PA 4670 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA239 : PA 4686 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA240 : PA 4702 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA241 : PA 4718 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA242 : PA 4734 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA243 : PA 4750 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA244 : PA 4766 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA245 : PA 4782 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA246 : PA 4798 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA247 : PA 4814 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA248 : PA 4830 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA249 : PA 4846 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA250 : PA 4862 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA251 : PA 4878 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA252 : PA 4894 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA253 : PA 4910 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA254 : PA 4926 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA255 : PA 4942 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf

private noncomputable def bSA0 : BankTree := N (N (N (N (L kA0.1) (L kA1.1)) (N (L kA2.1) (L kA3.1))) (N (N (L kA4.1) (L kA5.1)) (N (L kA6.1) (L kA7.1)))) (N (N (N (L kA8.1) (L kA9.1)) (N (L kA10.1) (L kA11.1))) (N (N (L kA12.1) (L kA13.1)) (N (L kA14.1) (L kA15.1))))
private noncomputable def bSA1 : BankTree := N (N (N (N (L kA16.1) (L kA17.1)) (N (L kA18.1) (L kA19.1))) (N (N (L kA20.1) (L kA21.1)) (N (L kA22.1) (L kA23.1)))) (N (N (N (L kA24.1) (L kA25.1)) (N (L kA26.1) (L kA27.1))) (N (N (L kA28.1) (L kA29.1)) (N (L kA30.1) (L kA31.1))))
private noncomputable def bSA2 : BankTree := N (N (N (N (L kA32.1) (L kA33.1)) (N (L kA34.1) (L kA35.1))) (N (N (L kA36.1) (L kA37.1)) (N (L kA38.1) (L kA39.1)))) (N (N (N (L kA40.1) (L kA41.1)) (N (L kA42.1) (L kA43.1))) (N (N (L kA44.1) (L kA45.1)) (N (L kA46.1) (L kA47.1))))
private noncomputable def bSA3 : BankTree := N (N (N (N (L kA48.1) (L kA49.1)) (N (L kA50.1) (L kA51.1))) (N (N (L kA52.1) (L kA53.1)) (N (L kA54.1) (L kA55.1)))) (N (N (N (L kA56.1) (L kA57.1)) (N (L kA58.1) (L kA59.1))) (N (N (L kA60.1) (L kA61.1)) (N (L kA62.1) (L kA63.1))))
private noncomputable def bSA4 : BankTree := N (N (N (N (L kA64.1) (L kA65.1)) (N (L kA66.1) (L kA67.1))) (N (N (L kA68.1) (L kA69.1)) (N (L kA70.1) (L kA71.1)))) (N (N (N (L kA72.1) (L kA73.1)) (N (L kA74.1) (L kA75.1))) (N (N (L kA76.1) (L kA77.1)) (N (L kA78.1) (L kA79.1))))
private noncomputable def bSA5 : BankTree := N (N (N (N (L kA80.1) (L kA81.1)) (N (L kA82.1) (L kA83.1))) (N (N (L kA84.1) (L kA85.1)) (N (L kA86.1) (L kA87.1)))) (N (N (N (L kA88.1) (L kA89.1)) (N (L kA90.1) (L kA91.1))) (N (N (L kA92.1) (L kA93.1)) (N (L kA94.1) (L kA95.1))))
private noncomputable def bSA6 : BankTree := N (N (N (N (L kA96.1) (L kA97.1)) (N (L kA98.1) (L kA99.1))) (N (N (L kA100.1) (L kA101.1)) (N (L kA102.1) (L kA103.1)))) (N (N (N (L kA104.1) (L kA105.1)) (N (L kA106.1) (L kA107.1))) (N (N (L kA108.1) (L kA109.1)) (N (L kA110.1) (L kA111.1))))
private noncomputable def bSA7 : BankTree := N (N (N (N (L kA112.1) (L kA113.1)) (N (L kA114.1) (L kA115.1))) (N (N (L kA116.1) (L kA117.1)) (N (L kA118.1) (L kA119.1)))) (N (N (N (L kA120.1) (L kA121.1)) (N (L kA122.1) (L kA123.1))) (N (N (L kA124.1) (L kA125.1)) (N (L kA126.1) (L kA127.1))))
private noncomputable def bSA8 : BankTree := N (N (N (N (L kA128.1) (L kA129.1)) (N (L kA130.1) (L kA131.1))) (N (N (L kA132.1) (L kA133.1)) (N (L kA134.1) (L kA135.1)))) (N (N (N (L kA136.1) (L kA137.1)) (N (L kA138.1) (L kA139.1))) (N (N (L kA140.1) (L kA141.1)) (N (L kA142.1) (L kA143.1))))
private noncomputable def bSA9 : BankTree := N (N (N (N (L kA144.1) (L kA145.1)) (N (L kA146.1) (L kA147.1))) (N (N (L kA148.1) (L kA149.1)) (N (L kA150.1) (L kA151.1)))) (N (N (N (L kA152.1) (L kA153.1)) (N (L kA154.1) (L kA155.1))) (N (N (L kA156.1) (L kA157.1)) (N (L kA158.1) (L kA159.1))))
private noncomputable def bSA10 : BankTree := N (N (N (N (L kA160.1) (L kA161.1)) (N (L kA162.1) (L kA163.1))) (N (N (L kA164.1) (L kA165.1)) (N (L kA166.1) (L kA167.1)))) (N (N (N (L kA168.1) (L kA169.1)) (N (L kA170.1) (L kA171.1))) (N (N (L kA172.1) (L kA173.1)) (N (L kA174.1) (L kA175.1))))
private noncomputable def bSA11 : BankTree := N (N (N (N (L kA176.1) (L kA177.1)) (N (L kA178.1) (L kA179.1))) (N (N (L kA180.1) (L kA181.1)) (N (L kA182.1) (L kA183.1)))) (N (N (N (L kA184.1) (L kA185.1)) (N (L kA186.1) (L kA187.1))) (N (N (L kA188.1) (L kA189.1)) (N (L kA190.1) (L kA191.1))))
private noncomputable def bSA12 : BankTree := N (N (N (N (L kA192.1) (L kA193.1)) (N (L kA194.1) (L kA195.1))) (N (N (L kA196.1) (L kA197.1)) (N (L kA198.1) (L kA199.1)))) (N (N (N (L kA200.1) (L kA201.1)) (N (L kA202.1) (L kA203.1))) (N (N (L kA204.1) (L kA205.1)) (N (L kA206.1) (L kA207.1))))
private noncomputable def bSA13 : BankTree := N (N (N (N (L kA208.1) (L kA209.1)) (N (L kA210.1) (L kA211.1))) (N (N (L kA212.1) (L kA213.1)) (N (L kA214.1) (L kA215.1)))) (N (N (N (L kA216.1) (L kA217.1)) (N (L kA218.1) (L kA219.1))) (N (N (L kA220.1) (L kA221.1)) (N (L kA222.1) (L kA223.1))))
private noncomputable def bSA14 : BankTree := N (N (N (N (L kA224.1) (L kA225.1)) (N (L kA226.1) (L kA227.1))) (N (N (L kA228.1) (L kA229.1)) (N (L kA230.1) (L kA231.1)))) (N (N (N (L kA232.1) (L kA233.1)) (N (L kA234.1) (L kA235.1))) (N (N (L kA236.1) (L kA237.1)) (N (L kA238.1) (L kA239.1))))
private noncomputable def bSA15 : BankTree := N (N (N (N (L kA240.1) (L kA241.1)) (N (L kA242.1) (L kA243.1))) (N (N (L kA244.1) (L kA245.1)) (N (L kA246.1) (L kA247.1)))) (N (N (N (L kA248.1) (L kA249.1)) (N (L kA250.1) (L kA251.1))) (N (N (L kA252.1) (L kA253.1)) (N (L kA254.1) (L kA255.1))))
noncomputable def bankTreeA : BankTree := N (N (N (N (bSA0) (bSA1)) (N (bSA2) (bSA3))) (N (N (bSA4) (bSA5)) (N (bSA6) (bSA7)))) (N (N (N (bSA8) (bSA9)) (N (bSA10) (bSA11))) (N (N (bSA12) (bSA13)) (N (bSA14) (bSA15))))

private theorem bSA0_ok : BankOK bankPackA 4 0 bSA0 := O (O (O (O (J kA0.2) (J kA1.2)) (O (J kA2.2) (J kA3.2))) (O (O (J kA4.2) (J kA5.2)) (O (J kA6.2) (J kA7.2)))) (O (O (O (J kA8.2) (J kA9.2)) (O (J kA10.2) (J kA11.2))) (O (O (J kA12.2) (J kA13.2)) (O (J kA14.2) (J kA15.2))))
private theorem bSA1_ok : BankOK bankPackA 4 16 bSA1 := O (O (O (O (J kA16.2) (J kA17.2)) (O (J kA18.2) (J kA19.2))) (O (O (J kA20.2) (J kA21.2)) (O (J kA22.2) (J kA23.2)))) (O (O (O (J kA24.2) (J kA25.2)) (O (J kA26.2) (J kA27.2))) (O (O (J kA28.2) (J kA29.2)) (O (J kA30.2) (J kA31.2))))
private theorem bSA2_ok : BankOK bankPackA 4 32 bSA2 := O (O (O (O (J kA32.2) (J kA33.2)) (O (J kA34.2) (J kA35.2))) (O (O (J kA36.2) (J kA37.2)) (O (J kA38.2) (J kA39.2)))) (O (O (O (J kA40.2) (J kA41.2)) (O (J kA42.2) (J kA43.2))) (O (O (J kA44.2) (J kA45.2)) (O (J kA46.2) (J kA47.2))))
private theorem bSA3_ok : BankOK bankPackA 4 48 bSA3 := O (O (O (O (J kA48.2) (J kA49.2)) (O (J kA50.2) (J kA51.2))) (O (O (J kA52.2) (J kA53.2)) (O (J kA54.2) (J kA55.2)))) (O (O (O (J kA56.2) (J kA57.2)) (O (J kA58.2) (J kA59.2))) (O (O (J kA60.2) (J kA61.2)) (O (J kA62.2) (J kA63.2))))
private theorem bSA4_ok : BankOK bankPackA 4 64 bSA4 := O (O (O (O (J kA64.2) (J kA65.2)) (O (J kA66.2) (J kA67.2))) (O (O (J kA68.2) (J kA69.2)) (O (J kA70.2) (J kA71.2)))) (O (O (O (J kA72.2) (J kA73.2)) (O (J kA74.2) (J kA75.2))) (O (O (J kA76.2) (J kA77.2)) (O (J kA78.2) (J kA79.2))))
private theorem bSA5_ok : BankOK bankPackA 4 80 bSA5 := O (O (O (O (J kA80.2) (J kA81.2)) (O (J kA82.2) (J kA83.2))) (O (O (J kA84.2) (J kA85.2)) (O (J kA86.2) (J kA87.2)))) (O (O (O (J kA88.2) (J kA89.2)) (O (J kA90.2) (J kA91.2))) (O (O (J kA92.2) (J kA93.2)) (O (J kA94.2) (J kA95.2))))
private theorem bSA6_ok : BankOK bankPackA 4 96 bSA6 := O (O (O (O (J kA96.2) (J kA97.2)) (O (J kA98.2) (J kA99.2))) (O (O (J kA100.2) (J kA101.2)) (O (J kA102.2) (J kA103.2)))) (O (O (O (J kA104.2) (J kA105.2)) (O (J kA106.2) (J kA107.2))) (O (O (J kA108.2) (J kA109.2)) (O (J kA110.2) (J kA111.2))))
private theorem bSA7_ok : BankOK bankPackA 4 112 bSA7 := O (O (O (O (J kA112.2) (J kA113.2)) (O (J kA114.2) (J kA115.2))) (O (O (J kA116.2) (J kA117.2)) (O (J kA118.2) (J kA119.2)))) (O (O (O (J kA120.2) (J kA121.2)) (O (J kA122.2) (J kA123.2))) (O (O (J kA124.2) (J kA125.2)) (O (J kA126.2) (J kA127.2))))
private theorem bSA8_ok : BankOK bankPackA 4 128 bSA8 := O (O (O (O (J kA128.2) (J kA129.2)) (O (J kA130.2) (J kA131.2))) (O (O (J kA132.2) (J kA133.2)) (O (J kA134.2) (J kA135.2)))) (O (O (O (J kA136.2) (J kA137.2)) (O (J kA138.2) (J kA139.2))) (O (O (J kA140.2) (J kA141.2)) (O (J kA142.2) (J kA143.2))))
private theorem bSA9_ok : BankOK bankPackA 4 144 bSA9 := O (O (O (O (J kA144.2) (J kA145.2)) (O (J kA146.2) (J kA147.2))) (O (O (J kA148.2) (J kA149.2)) (O (J kA150.2) (J kA151.2)))) (O (O (O (J kA152.2) (J kA153.2)) (O (J kA154.2) (J kA155.2))) (O (O (J kA156.2) (J kA157.2)) (O (J kA158.2) (J kA159.2))))
private theorem bSA10_ok : BankOK bankPackA 4 160 bSA10 := O (O (O (O (J kA160.2) (J kA161.2)) (O (J kA162.2) (J kA163.2))) (O (O (J kA164.2) (J kA165.2)) (O (J kA166.2) (J kA167.2)))) (O (O (O (J kA168.2) (J kA169.2)) (O (J kA170.2) (J kA171.2))) (O (O (J kA172.2) (J kA173.2)) (O (J kA174.2) (J kA175.2))))
private theorem bSA11_ok : BankOK bankPackA 4 176 bSA11 := O (O (O (O (J kA176.2) (J kA177.2)) (O (J kA178.2) (J kA179.2))) (O (O (J kA180.2) (J kA181.2)) (O (J kA182.2) (J kA183.2)))) (O (O (O (J kA184.2) (J kA185.2)) (O (J kA186.2) (J kA187.2))) (O (O (J kA188.2) (J kA189.2)) (O (J kA190.2) (J kA191.2))))
private theorem bSA12_ok : BankOK bankPackA 4 192 bSA12 := O (O (O (O (J kA192.2) (J kA193.2)) (O (J kA194.2) (J kA195.2))) (O (O (J kA196.2) (J kA197.2)) (O (J kA198.2) (J kA199.2)))) (O (O (O (J kA200.2) (J kA201.2)) (O (J kA202.2) (J kA203.2))) (O (O (J kA204.2) (J kA205.2)) (O (J kA206.2) (J kA207.2))))
private theorem bSA13_ok : BankOK bankPackA 4 208 bSA13 := O (O (O (O (J kA208.2) (J kA209.2)) (O (J kA210.2) (J kA211.2))) (O (O (J kA212.2) (J kA213.2)) (O (J kA214.2) (J kA215.2)))) (O (O (O (J kA216.2) (J kA217.2)) (O (J kA218.2) (J kA219.2))) (O (O (J kA220.2) (J kA221.2)) (O (J kA222.2) (J kA223.2))))
private theorem bSA14_ok : BankOK bankPackA 4 224 bSA14 := O (O (O (O (J kA224.2) (J kA225.2)) (O (J kA226.2) (J kA227.2))) (O (O (J kA228.2) (J kA229.2)) (O (J kA230.2) (J kA231.2)))) (O (O (O (J kA232.2) (J kA233.2)) (O (J kA234.2) (J kA235.2))) (O (O (J kA236.2) (J kA237.2)) (O (J kA238.2) (J kA239.2))))
private theorem bSA15_ok : BankOK bankPackA 4 240 bSA15 := O (O (O (O (J kA240.2) (J kA241.2)) (O (J kA242.2) (J kA243.2))) (O (O (J kA244.2) (J kA245.2)) (O (J kA246.2) (J kA247.2)))) (O (O (O (J kA248.2) (J kA249.2)) (O (J kA250.2) (J kA251.2))) (O (O (J kA252.2) (J kA253.2)) (O (J kA254.2) (J kA255.2))))
theorem bankTreeA_ok_struct : BankOK bankPackA dBank 0 bankTreeA := O (O (O (O (bSA0_ok) (bSA1_ok)) (O (bSA2_ok) (bSA3_ok))) (O (O (bSA4_ok) (bSA5_ok)) (O (bSA6_ok) (bSA7_ok)))) (O (O (O (bSA8_ok) (bSA9_ok)) (O (bSA10_ok) (bSA11_ok))) (O (O (bSA12_ok) (bSA13_ok)) (O (bSA14_ok) (bSA15_ok))))

noncomputable def expRowA (u : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (assembleExpTree u dBank 0 bankTreeA) (Nat.mul 24 o0))
    (Nat.sub (Nat.shiftLeft 1 (Nat.mul 24 n1)) 1)

theorem expRowA_eq_packed (u q off r : ℕ) (hu : u < unitSlotsA.length)
    (hslot : unitSlotsA.getD u 0 = off + r) (hr : r < q)
    (hval : ∀ s sz, slotVal qsA s sz (off + r) = cellCount q s sz r) :
    expRowA u = packed 24 n1 (fun i => count q B0 logBin 1 r (origin + i)) := by
  unfold expRowA
  rw [expRow_eq_slotAt_gen bankTreeA_ok_struct bankPackA_extractRow slotAtA_lt u hu, hslot]
  apply same_pack; intro i hi
  have hrlt : off + r < qsA.sum := by
    have hall : unitSlotsA.all (fun s => decide (s < qsA.sum)) = true := by decide
    have hmem : unitSlotsA.getD u 0 ∈ unitSlotsA := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]; exact List.getElem_mem hu
    rw [← hslot]; simpa using List.all_eq_true.mp hall _ hmem
  unfold slotAtA
  rw [ite_eq_left hrlt, hval]
  have hsum : 256 * tLo + (o0 + i) = origin + i := by dsimp only [tLo, o0, origin]; omega
  rw [hsum]
  have hlo2 : 1 < edge (origin + i) := by
    have hsp := histTile_spec (t := (origin + i) / 256) (by dsimp only [tLo, origin]; omega) (by dsimp only [tEnd, origin, n1] at hi ⊢; omega)
    have h := (hsp.2.2.2.1 ((origin + i) % 256) (Nat.mod_lt _ (by decide))).1
    rw [Nat.div_add_mod] at h; omega
  exact cell_row_of_edges logBin q B0 r (origin + i) (edge (origin + i)) (edge (origin + i + 1)) hr hlo2
    (fun m hm => hist_cutoff (by dsimp only [tLo, origin]; omega) (by dsimp only [tEnd, origin, n1] at hi ⊢; omega) hm)
    (fun m hm => hist_cutoff (by dsimp only [tLo, origin]; omega) (by dsimp only [tEnd, origin, n1] at hi ⊢; omega) hm)

end
end A27AHist16

namespace A27AMod92.Q92
open A27AHist16
abbrev E_92 (u : ℕ) := { x : ℕ // x = expRowA u }
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er0 : E_92 76 := by refine ⟨?v, haveI _x : ?v = expRowA 76 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er1 : E_92 87 := by refine ⟨?v, haveI _x : ?v = expRowA 87 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er2 : E_92 110 := by refine ⟨?v, haveI _x : ?v = expRowA 110 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er3 : E_92 112 := by refine ⟨?v, haveI _x : ?v = expRowA 112 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er4 : E_92 116 := by refine ⟨?v, haveI _x : ?v = expRowA 116 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er5 : E_92 80 := by refine ⟨?v, haveI _x : ?v = expRowA 80 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er6 : E_92 95 := by refine ⟨?v, haveI _x : ?v = expRowA 95 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er7 : E_92 82 := by refine ⟨?v, haveI _x : ?v = expRowA 82 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er8 : E_92 99 := by refine ⟨?v, haveI _x : ?v = expRowA 99 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er9 : E_92 89 := by refine ⟨?v, haveI _x : ?v = expRowA 89 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er10 : E_92 114 := by refine ⟨?v, haveI _x : ?v = expRowA 114 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er11 : E_92 97 := by refine ⟨?v, haveI _x : ?v = expRowA 97 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er12 : E_92 86 := by refine ⟨?v, haveI _x : ?v = expRowA 86 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er13 : E_92 107 := by refine ⟨?v, haveI _x : ?v = expRowA 107 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er14 : E_92 105 := by refine ⟨?v, haveI _x : ?v = expRowA 105 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er15 : E_92 101 := by refine ⟨?v, haveI _x : ?v = expRowA 101 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er16 : E_92 93 := by refine ⟨?v, haveI _x : ?v = expRowA 93 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er17 : E_92 78 := by refine ⟨?v, haveI _x : ?v = expRowA 78 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er18 : E_92 91 := by refine ⟨?v, haveI _x : ?v = expRowA 91 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er19 : E_92 118 := by refine ⟨?v, haveI _x : ?v = expRowA 118 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er20 : E_92 84 := by refine ⟨?v, haveI _x : ?v = expRowA 84 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er21 : E_92 103 := by refine ⟨?v, haveI _x : ?v = expRowA 103 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er22 : E_92 98 := by refine ⟨?v, haveI _x : ?v = expRowA 98 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er23 : E_92 109 := by refine ⟨?v, haveI _x : ?v = expRowA 109 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er24 : E_92 88 := by refine ⟨?v, haveI _x : ?v = expRowA 88 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er25 : E_92 90 := by refine ⟨?v, haveI _x : ?v = expRowA 90 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er26 : E_92 94 := by refine ⟨?v, haveI _x : ?v = expRowA 94 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er27 : E_92 102 := by refine ⟨?v, haveI _x : ?v = expRowA 102 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er28 : E_92 117 := by refine ⟨?v, haveI _x : ?v = expRowA 117 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er29 : E_92 104 := by refine ⟨?v, haveI _x : ?v = expRowA 104 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er30 : E_92 77 := by refine ⟨?v, haveI _x : ?v = expRowA 77 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er31 : E_92 111 := by refine ⟨?v, haveI _x : ?v = expRowA 111 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er32 : E_92 92 := by refine ⟨?v, haveI _x : ?v = expRowA 92 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er33 : E_92 119 := by refine ⟨?v, haveI _x : ?v = expRowA 119 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er34 : E_92 108 := by refine ⟨?v, haveI _x : ?v = expRowA 108 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er35 : E_92 85 := by refine ⟨?v, haveI _x : ?v = expRowA 85 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er36 : E_92 83 := by refine ⟨?v, haveI _x : ?v = expRowA 83 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er37 : E_92 79 := by refine ⟨?v, haveI _x : ?v = expRowA 79 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er38 : E_92 115 := by refine ⟨?v, haveI _x : ?v = expRowA 115 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er39 : E_92 100 := by refine ⟨?v, haveI _x : ?v = expRowA 100 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er40 : E_92 113 := by refine ⟨?v, haveI _x : ?v = expRowA 113 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er41 : E_92 96 := by refine ⟨?v, haveI _x : ?v = expRowA 96 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er42 : E_92 106 := by refine ⟨?v, haveI _x : ?v = expRowA 106 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er43 : E_92 81 := by refine ⟨?v, haveI _x : ?v = expRowA 81 := (by conv => rhs; whnf); ?_⟩; decide +kernel
end A27AMod92.Q92

namespace A27AHist16
open Finset A27AWords A27ALanes A27ACompact A27ACompare A27AStride4 A27AFourier A27ABinTransfer A27ACountPoly
open A27AHistSwap A27AHistTile A27AEdgeTable A27AShortBridge A27ACenter A27AScale16Edges

noncomputable section

def qsB : List ℕ := [100, 104]
def unitSlotsB : List ℕ := [1, 3, 7, 9, 11, 13, 17, 19, 21, 23, 27, 29, 31, 33, 37, 39, 41, 43, 47, 49, 51, 53, 57, 59, 61, 63, 67, 69, 71, 73, 77, 79, 81, 83, 87, 89, 91, 93, 97, 99, 101, 103, 105, 107, 109, 111, 115, 117, 119, 121, 123, 125, 127, 129, 131, 133, 135, 137, 141, 143, 145, 147, 149, 151, 153, 155, 157, 159, 161, 163, 167, 169, 171, 173, 175, 177, 179, 181, 183, 185, 187, 189, 193, 195, 197, 199, 201, 203]

theorem slotVal_q100 (s sz r : ℕ) (hr : r < 100) : slotVal qsB s sz (0 + r) = cellCount 100 s sz r :=
  slotVal_of_head [] [104] 100 s sz r hr
theorem slotVal_q104 (s sz r : ℕ) (hr : r < 104) : slotVal qsB s sz (100 + r) = cellCount 104 s sz r :=
  slotVal_of_head [100] [] 104 s sz r hr

def r0B (s z : ℕ) : ℕ :=
  Bool.casesOn (Nat.beq z 0)
    (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 100))) 6668014432879854274079851790721257797144758322315908160396257811764037237817632071521432200871554290742929910593433240445888801654119365080363356052330830046095157579514014558463078285911814024728965016135886601981690748037476461291163877375) (Nat.shiftLeft (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 104))) 28638903918474961204418783933674838490721739172170652529441449702311064005352904159345284265824628375429359509218999720074396860757073376700445026041564579620512874307979212102266801261478978776245040008231745247475930553606737583615358787106474295295) 800)) 0

theorem r0B_eq (s z : ℕ) : r0B s z = foldList qsB s z := by
  cases hbz : Nat.beq z 0 with
  | true =>
    have hz : z = 0 := Nat.eq_of_beq_eq_true hbz
    subst hz; unfold r0B; rw [hbz, foldList_zero]
  | false =>
    unfold r0B; rw [hbz]
    have hm0 : (6668014432879854274079851790721257797144758322315908160396257811764037237817632071521432200871554290742929910593433240445888801654119365080363356052330830046095157579514014558463078285911814024728965016135886601981690748037476461291163877375 : ℕ) = Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 100)) 1 := by decide
    have hm1 : (28638903918474961204418783933674838490721739172170652529441449702311064005352904159345284265824628375429359509218999720074396860757073376700445026041564579620512874307979212102266801261478978776245040008231745247475930553606737583615358787106474295295 : ℕ) = Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 104)) 1 := by decide
    have hsh0 : (800 : ℕ) = Nat.mul 8 100 := by decide
    have hz : Nat.shiftLeft 0 (Nat.mul 8 104) = 0 := Nat.zero_shiftLeft _
    have hadd0 : ∀ a : ℕ, Nat.add a 0 = a := Nat.add_zero
    dsimp only [foldList, foldCell, qsB]
    rw [hm0, hm1, hsh0, hz, hadd0]

private def r8B : ℕ → ℕ → ℕ → ℕ := r8_32 cw r0B

noncomputable def rawB (t : ℕ) : ℕ :=
  bindN (boundsWord32Fast lower288 (anchor t).1) fun w =>
  bindN (clipB32Fast w) fun e =>
  bindN (Nat.land e 4294967295) fun s0 =>
  r8B (Nat.add s0 1) e (sievedFast (Nat.add s0 1) (Nat.sub (clipEdge (Nat.mul 256 (Nat.add t 1))) s0))

def slotAtB (j r : ℕ) : ℕ :=
  if r < qsB.sum then slotVal qsB (clipEdge j + 1) (clipEdge (j + 1) - clipEdge j) r else 0

theorem slotAtB_lt (j r : ℕ) (hj1 : 256 * tLo ≤ j) (hj2 : j < 256 * tEnd) : slotAtB j r < 256 := by
  unfold slotAtB
  split_ifs with hr
  · have hsp := histTile_spec (t := j / 256) (by dsimp only [tLo] at hj1 ⊢; omega) (by dsimp only [tEnd] at hj2 ⊢; omega)
    have hgap := (hsp.2.2.2.2 (j % 256) (Nat.mod_lt j (by decide))).2
    rw [Nat.div_add_mod] at hgap
    have hqs : ∀ q ∈ qsB, 0 < q ∧ maxGap < 254 * q := by decide
    have hcap : ∀ l : List ℕ, (∀ q ∈ l, 0 < q ∧ maxGap < 254 * q) → ∀ r0, slotVal l (clipEdge j + 1) (clipEdge (j + 1) - clipEdge j) r0 ≤ 254 := by
      intro l hl
      induction l with
      | nil => intro _; simp [slotVal]
      | cons q l ih =>
        intro r0; unfold slotVal
        split_ifs
        · have hq := hl q List.mem_cons_self
          exact count_cap_gen hq.1 (hgap.trans_lt hq.2)
        · exact ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)) _
    exact (hcap qsB hqs r).trans_lt (by decide)
  · decide

private theorem rawB_eq {t : ℕ} (ht1 : tLo ≤ t) (ht2 : t < tEnd) :
    rawB t = packed cw 256 (fun b => packed 8 (2 ^ C) (slotAtB (256 * t + b))) := by
  have hsp := histTile_spec ht1 (by omega)
  have hlo : boundsWord32Fast lower288 (anchor t).1 = packed 32 256 (fun i => edge (256 * t + i)) := by
    rw [boundsWord32Fast_eq, lower288_eq, boundsWord32_eq (hsp.1.trans (two_pow_lt_of_lt (by decide))) (fun i hi => (t0_lt hi).1)]
    apply same_pack; intro i hi
    unfold edge; rw [show (256 * t + i) / 256 = t by omega, show (256 * t + i) % 256 = i by omega]
  have hclip : clipB32Fast (packed 32 256 (fun i => edge (256 * t + i))) =
      packed 32 256 (fun i => clipEdge (256 * t + i)) := by
    rw [clipB32Fast_eq]
    exact clipB32_eq (by decide : B0 < 2 ^ 30) _ (fun i hi => (hsp.2.2.2.1 i hi).2)
      (fun i hi => by have := (hsp.2.2.2.1 i hi).1; omega)
  have hcfit : Fits 32 256 (fun i => clipEdge (256 * t + i)) := fun i _ =>
    (min_le_left B0 _).trans_lt (by decide : B0 < 2 ^ 32)
  have hs0 : Nat.land (packed 32 256 (fun i => clipEdge (256 * t + i))) 4294967295 =
      clipEdge (256 * t) := by
    have m32 : (4294967295 : ℕ) = (1 <<< 32) - 1 := by decide
    change packed 32 256 _ &&& 4294967295 = _
    rw [m32, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, ← Nat.one_shiftLeft]
    exact firstLane (fun i => clipEdge (256 * t + i)) hcfit (by decide)
  have hmono : ∀ i j, i ≤ j → j ≤ 256 → clipEdge (256 * t + i) ≤ clipEdge (256 * t + j) := by
    intro i j hij hj
    induction j with
    | zero => have : i = 0 := (by omega); subst this; exact le_rfl
    | succ j ih =>
      by_cases h : i ≤ j
      · exact (ih h (by omega)).trans (hsp.2.2.2.2 j (by omega)).1
      · have : i = j + 1 := (by omega); subst this; exact le_rfl
  have hgap : ∀ i < 256, clipEdge (256 * t + (i + 1)) - clipEdge (256 * t + i) ≤ maxGap := fun i hi => by
    have := (hsp.2.2.2.2 i hi).2; simpa only [Nat.add_assoc] using this
  have hspan : clipEdge (256 * (t + 1)) - clipEdge (256 * t) ≤ maxSpan := by
    have hacc : ∀ k ≤ 256, clipEdge (256 * t + k) - clipEdge (256 * t) ≤ k * maxGap := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have h1 := ih (by omega); have h2 := hgap k (by omega)
        have h3 := hmono 0 k (Nat.zero_le _) (by omega); simp only [Nat.add_zero] at h3
        have h4 := (hsp.2.2.2.2 k (by omega)).1; rw [Nat.add_assoc] at h4
        rw [Nat.succ_mul k maxGap]; omega
    have h256 := hacc 256 le_rfl
    rw [show 256 * t + 256 = 256 * (t + 1) by omega] at h256; exact h256
  unfold rawB; simp only [bindN_eq]; rw [hlo, hclip, hs0]
  change r8B (clipEdge (256 * t) + 1) (packed 32 256 (fun i => clipEdge (256 * t + i)))
    (sievedFast (clipEdge (256 * t) + 1) (clipEdge (256 * (t + 1)) - clipEdge (256 * t))) = _
  rw [sievedFast_eq' hspan, show 256 * (t + 1) = 256 * t + 2 ^ 8 by omega,
      show r8B = r8_32 cw r0B from rfl, r8_32_eq cw qsB r0B r0B_eq]
  have hqs : ∀ q ∈ qsB, 0 < q ∧ maxGap < 254 * q := by decide
  have hh := halves32_eq cw qsB hqs 8 (fun i => clipEdge (256 * t + i)) hcfit hmono hgap
  simp only [Nat.add_zero] at hh
  rw [show packed 32 256 (fun i => clipEdge (256 * t + i)) = packed 32 (2 ^ 8) (fun i => clipEdge (256 * t + i)) from rfl, hh]
  rw [show packed cw (2 ^ 8) (blockRow qsB (fun i => clipEdge (256 * t + i))) = packed cw 256 (blockRow qsB (fun i => clipEdge (256 * t + i))) from rfl]
  apply same_pack; intro b hb
  unfold blockRow; dsimp only
  have hpad := padded 8 qsB.sum (2 ^ C) (slotVal qsB (clipEdge (256 * t + b) + 1) (clipEdge (256 * t + (b + 1)) - clipEdge (256 * t + b))) (by decide)
  rw [← hpad]; apply same_pack; intro r _
  simp only [slotAtB, Nat.add_assoc]

noncomputable def joinTilesB : ℕ → ℕ → ℕ
  | 0, t => rawB t
  | m + 1, t =>
    Nat.add (joinTilesB m t)
      (Nat.shiftLeft (joinTilesB m (Nat.add t (Nat.shiftLeft 1 m))) (Nat.mul (cw * 256) (Nat.shiftLeft 1 m)))

private theorem joinTilesB_eq : ∀ m t, tLo ≤ t → t + 2 ^ m ≤ tEnd →
    joinTilesB m t = packed cw (2 ^ (8 + m)) (fun b => packed 8 (2 ^ C) (slotAtB (256 * t + b)))
  | 0, t, ht1, ht2 => by exact rawB_eq ht1 (by omega)
  | m + 1, t, ht1, ht2 => by
    unfold joinTilesB
    change joinTilesB m t + (joinTilesB m (t + (1 <<< m)) <<< (cw * 256 * (1 <<< m))) = _
    rw [Nat.one_shiftLeft]
    have hp2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; omega
    have h1 := joinTilesB_eq m t ht1 (le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) t) (by rwa [← hp2]))
    have h2 := joinTilesB_eq m (t + 2 ^ m) (le_trans ht1 (Nat.le_add_right _ _)) (by rw [hp2] at ht2; omega)
    have hexp : cw * 256 * 2 ^ m = cw * 2 ^ (8 + m) := by rw [pow_add]; ring
    have hdim : 2 ^ (8 + (m + 1)) = 2 ^ (8 + m) + 2 ^ (8 + m) := by
      rw [show 8 + (m + 1) = (8 + m) + 1 by omega, pow_succ]; omega
    have hsh : packed cw (2 ^ (8 + m)) (fun b => packed 8 (2 ^ C) (slotAtB (256 * (t + 2 ^ m) + b))) =
        packed cw (2 ^ (8 + m)) (fun b => packed 8 (2 ^ C) (slotAtB (256 * t + (2 ^ (8 + m) + b)))) := by
      apply same_pack; intro b _
      apply same_pack; intro r _
      exact congrArg (fun x => slotAtB x r) (by rw [pow_add]; ring)
    rw [h1, h2, hexp, shiftLeft_mul_eq, hsh, hdim, packed_split]

noncomputable def bankPackB (t : ℕ) : ℕ :=
  bindN (applySwapsConst (joinTilesB mBank t)) fun tr =>
    packUnitsW rowBits tr unitSlotsB

theorem bankPackB_extractRow {t u : ℕ} (ht1 : tLo ≤ t) (ht2 : t + bankTiles ≤ tEnd) (hu : u < unitSlotsB.length) :
    extractRow u (bankPackB t) = packed 8 bankBins (fun b => slotAtB (256 * t + b) (unitSlotsB.getD u 0)) := by
  have htr := transpose_eq C B swaps swaps_valid (fun i hi => swaps_rho ⟨i, hi⟩)
    (fun b r => if b < bankBins then slotAtB (256 * t + b) r else 0)
    (fun b r => by
      split_ifs with hb
      · exact slotAtB_lt _ _ (by dsimp only [tLo] at ht1 ⊢; omega) (by dsimp only [bankTiles, bankBins, tEnd] at ht2 hb ⊢; omega)
      · decide)
  have hj := joinTilesB_eq mBank t ht1 ht2
  have hjeq : packed (8 * 2 ^ C) (2 ^ B) (fun b => packed 8 (2 ^ C) (fun r => if b < bankBins then slotAtB (256 * t + b) r else 0)) =
      joinTilesB mBank t := by
    rw [hj]; apply same_pack; intro b hb; apply same_pack; intro r _
    rw [ite_eq_left (show b < bankBins from hb)]
  rw [hjeq] at htr
  unfold bankPackB
  rw [bindN_eq, applySwapsConst_eq, htr, packUnitsW_eq, extractRow_eq]
  have hfit_u : Fits rowBits unitSlotsB.length (fun j => extractRow (unitSlotsB.getD j 0) (packed (8 * 2 ^ B) (2 ^ C) (fun r => packed 8 (2 ^ B) (fun b => if b < bankBins then slotAtB (256 * t + b) r else 0)))) := fun j _ => by
    dsimp only; rw [extractRow_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [lane_word rowBits unitSlotsB.length _ hfit_u hu, extractRow_eq]
  have hrlt : unitSlotsB.getD u 0 < 2 ^ C := by
    have hall : unitSlotsB.all (fun r => decide (r < 2 ^ C)) = true := by decide
    have hmem : unitSlotsB.getD u 0 ∈ unitSlotsB := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]; exact List.getElem_mem hu
    simpa using List.all_eq_true.mp hall _ hmem
  have hrb : rowBits = 8 * 2 ^ B := rfl
  have hbb : 2 ^ B = bankBins := rfl
  have hfit : Fits (8 * 2 ^ B) (2 ^ C) (fun r => packed 8 (2 ^ B) (fun b => if b < bankBins then slotAtB (256 * t + b) r else 0)) := fun r _ =>
    packed_bound _ (fun b _ => by
      split_ifs with hb
      · exact slotAtB_lt _ _ (by dsimp only [tLo] at ht1 ⊢; omega) (by dsimp only [bankTiles, bankBins, tEnd] at ht2 hb ⊢; omega)
      · decide)
  rw [hrb, lane_word (8 * 2 ^ B) (2 ^ C) _ hfit hrlt, hbb]
  apply same_pack; intro b hb; rw [ite_eq_left hb]

abbrev PB (t : ℕ) := { x : ℕ // x = bankPackB t }
set_option maxRecDepth 65536 in
def kB0 : PB 862 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB1 : PB 878 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB2 : PB 894 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB3 : PB 910 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB4 : PB 926 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB5 : PB 942 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB6 : PB 958 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB7 : PB 974 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB8 : PB 990 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB9 : PB 1006 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB10 : PB 1022 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB11 : PB 1038 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB12 : PB 1054 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB13 : PB 1070 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB14 : PB 1086 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB15 : PB 1102 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB16 : PB 1118 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB17 : PB 1134 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB18 : PB 1150 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB19 : PB 1166 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB20 : PB 1182 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB21 : PB 1198 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB22 : PB 1214 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB23 : PB 1230 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB24 : PB 1246 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB25 : PB 1262 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB26 : PB 1278 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB27 : PB 1294 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB28 : PB 1310 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB29 : PB 1326 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB30 : PB 1342 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB31 : PB 1358 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB32 : PB 1374 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB33 : PB 1390 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB34 : PB 1406 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB35 : PB 1422 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB36 : PB 1438 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB37 : PB 1454 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB38 : PB 1470 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB39 : PB 1486 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB40 : PB 1502 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB41 : PB 1518 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB42 : PB 1534 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB43 : PB 1550 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB44 : PB 1566 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB45 : PB 1582 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB46 : PB 1598 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB47 : PB 1614 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB48 : PB 1630 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB49 : PB 1646 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB50 : PB 1662 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB51 : PB 1678 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB52 : PB 1694 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB53 : PB 1710 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB54 : PB 1726 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB55 : PB 1742 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB56 : PB 1758 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB57 : PB 1774 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB58 : PB 1790 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB59 : PB 1806 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB60 : PB 1822 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB61 : PB 1838 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB62 : PB 1854 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB63 : PB 1870 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB64 : PB 1886 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB65 : PB 1902 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB66 : PB 1918 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB67 : PB 1934 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB68 : PB 1950 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB69 : PB 1966 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB70 : PB 1982 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB71 : PB 1998 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB72 : PB 2014 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB73 : PB 2030 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB74 : PB 2046 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB75 : PB 2062 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB76 : PB 2078 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB77 : PB 2094 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB78 : PB 2110 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB79 : PB 2126 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB80 : PB 2142 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB81 : PB 2158 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB82 : PB 2174 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB83 : PB 2190 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB84 : PB 2206 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB85 : PB 2222 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB86 : PB 2238 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB87 : PB 2254 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB88 : PB 2270 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB89 : PB 2286 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB90 : PB 2302 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB91 : PB 2318 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB92 : PB 2334 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB93 : PB 2350 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB94 : PB 2366 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB95 : PB 2382 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB96 : PB 2398 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB97 : PB 2414 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB98 : PB 2430 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB99 : PB 2446 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB100 : PB 2462 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB101 : PB 2478 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB102 : PB 2494 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB103 : PB 2510 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB104 : PB 2526 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB105 : PB 2542 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB106 : PB 2558 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB107 : PB 2574 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB108 : PB 2590 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB109 : PB 2606 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB110 : PB 2622 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB111 : PB 2638 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB112 : PB 2654 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB113 : PB 2670 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB114 : PB 2686 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB115 : PB 2702 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB116 : PB 2718 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB117 : PB 2734 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB118 : PB 2750 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB119 : PB 2766 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB120 : PB 2782 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB121 : PB 2798 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB122 : PB 2814 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB123 : PB 2830 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB124 : PB 2846 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB125 : PB 2862 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB126 : PB 2878 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB127 : PB 2894 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB128 : PB 2910 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB129 : PB 2926 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB130 : PB 2942 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB131 : PB 2958 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB132 : PB 2974 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB133 : PB 2990 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB134 : PB 3006 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB135 : PB 3022 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB136 : PB 3038 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB137 : PB 3054 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB138 : PB 3070 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB139 : PB 3086 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB140 : PB 3102 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB141 : PB 3118 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB142 : PB 3134 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB143 : PB 3150 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB144 : PB 3166 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB145 : PB 3182 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB146 : PB 3198 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB147 : PB 3214 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB148 : PB 3230 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB149 : PB 3246 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB150 : PB 3262 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB151 : PB 3278 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB152 : PB 3294 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB153 : PB 3310 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB154 : PB 3326 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB155 : PB 3342 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB156 : PB 3358 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB157 : PB 3374 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB158 : PB 3390 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB159 : PB 3406 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB160 : PB 3422 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB161 : PB 3438 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB162 : PB 3454 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB163 : PB 3470 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB164 : PB 3486 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB165 : PB 3502 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB166 : PB 3518 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB167 : PB 3534 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB168 : PB 3550 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB169 : PB 3566 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB170 : PB 3582 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB171 : PB 3598 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB172 : PB 3614 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB173 : PB 3630 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB174 : PB 3646 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB175 : PB 3662 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB176 : PB 3678 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB177 : PB 3694 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB178 : PB 3710 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB179 : PB 3726 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB180 : PB 3742 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB181 : PB 3758 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB182 : PB 3774 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB183 : PB 3790 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB184 : PB 3806 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB185 : PB 3822 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB186 : PB 3838 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB187 : PB 3854 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB188 : PB 3870 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB189 : PB 3886 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB190 : PB 3902 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB191 : PB 3918 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB192 : PB 3934 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB193 : PB 3950 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB194 : PB 3966 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB195 : PB 3982 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB196 : PB 3998 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB197 : PB 4014 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB198 : PB 4030 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB199 : PB 4046 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB200 : PB 4062 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB201 : PB 4078 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB202 : PB 4094 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB203 : PB 4110 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB204 : PB 4126 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB205 : PB 4142 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB206 : PB 4158 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB207 : PB 4174 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB208 : PB 4190 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB209 : PB 4206 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB210 : PB 4222 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB211 : PB 4238 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB212 : PB 4254 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB213 : PB 4270 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB214 : PB 4286 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB215 : PB 4302 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB216 : PB 4318 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB217 : PB 4334 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB218 : PB 4350 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB219 : PB 4366 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB220 : PB 4382 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB221 : PB 4398 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB222 : PB 4414 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB223 : PB 4430 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB224 : PB 4446 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB225 : PB 4462 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB226 : PB 4478 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB227 : PB 4494 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB228 : PB 4510 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB229 : PB 4526 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB230 : PB 4542 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB231 : PB 4558 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB232 : PB 4574 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB233 : PB 4590 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB234 : PB 4606 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB235 : PB 4622 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB236 : PB 4638 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB237 : PB 4654 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB238 : PB 4670 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB239 : PB 4686 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB240 : PB 4702 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB241 : PB 4718 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB242 : PB 4734 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB243 : PB 4750 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB244 : PB 4766 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB245 : PB 4782 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB246 : PB 4798 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB247 : PB 4814 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB248 : PB 4830 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB249 : PB 4846 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB250 : PB 4862 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB251 : PB 4878 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB252 : PB 4894 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB253 : PB 4910 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB254 : PB 4926 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB255 : PB 4942 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf

private noncomputable def bSB0 : BankTree := N (N (N (N (L kB0.1) (L kB1.1)) (N (L kB2.1) (L kB3.1))) (N (N (L kB4.1) (L kB5.1)) (N (L kB6.1) (L kB7.1)))) (N (N (N (L kB8.1) (L kB9.1)) (N (L kB10.1) (L kB11.1))) (N (N (L kB12.1) (L kB13.1)) (N (L kB14.1) (L kB15.1))))
private noncomputable def bSB1 : BankTree := N (N (N (N (L kB16.1) (L kB17.1)) (N (L kB18.1) (L kB19.1))) (N (N (L kB20.1) (L kB21.1)) (N (L kB22.1) (L kB23.1)))) (N (N (N (L kB24.1) (L kB25.1)) (N (L kB26.1) (L kB27.1))) (N (N (L kB28.1) (L kB29.1)) (N (L kB30.1) (L kB31.1))))
private noncomputable def bSB2 : BankTree := N (N (N (N (L kB32.1) (L kB33.1)) (N (L kB34.1) (L kB35.1))) (N (N (L kB36.1) (L kB37.1)) (N (L kB38.1) (L kB39.1)))) (N (N (N (L kB40.1) (L kB41.1)) (N (L kB42.1) (L kB43.1))) (N (N (L kB44.1) (L kB45.1)) (N (L kB46.1) (L kB47.1))))
private noncomputable def bSB3 : BankTree := N (N (N (N (L kB48.1) (L kB49.1)) (N (L kB50.1) (L kB51.1))) (N (N (L kB52.1) (L kB53.1)) (N (L kB54.1) (L kB55.1)))) (N (N (N (L kB56.1) (L kB57.1)) (N (L kB58.1) (L kB59.1))) (N (N (L kB60.1) (L kB61.1)) (N (L kB62.1) (L kB63.1))))
private noncomputable def bSB4 : BankTree := N (N (N (N (L kB64.1) (L kB65.1)) (N (L kB66.1) (L kB67.1))) (N (N (L kB68.1) (L kB69.1)) (N (L kB70.1) (L kB71.1)))) (N (N (N (L kB72.1) (L kB73.1)) (N (L kB74.1) (L kB75.1))) (N (N (L kB76.1) (L kB77.1)) (N (L kB78.1) (L kB79.1))))
private noncomputable def bSB5 : BankTree := N (N (N (N (L kB80.1) (L kB81.1)) (N (L kB82.1) (L kB83.1))) (N (N (L kB84.1) (L kB85.1)) (N (L kB86.1) (L kB87.1)))) (N (N (N (L kB88.1) (L kB89.1)) (N (L kB90.1) (L kB91.1))) (N (N (L kB92.1) (L kB93.1)) (N (L kB94.1) (L kB95.1))))
private noncomputable def bSB6 : BankTree := N (N (N (N (L kB96.1) (L kB97.1)) (N (L kB98.1) (L kB99.1))) (N (N (L kB100.1) (L kB101.1)) (N (L kB102.1) (L kB103.1)))) (N (N (N (L kB104.1) (L kB105.1)) (N (L kB106.1) (L kB107.1))) (N (N (L kB108.1) (L kB109.1)) (N (L kB110.1) (L kB111.1))))
private noncomputable def bSB7 : BankTree := N (N (N (N (L kB112.1) (L kB113.1)) (N (L kB114.1) (L kB115.1))) (N (N (L kB116.1) (L kB117.1)) (N (L kB118.1) (L kB119.1)))) (N (N (N (L kB120.1) (L kB121.1)) (N (L kB122.1) (L kB123.1))) (N (N (L kB124.1) (L kB125.1)) (N (L kB126.1) (L kB127.1))))
private noncomputable def bSB8 : BankTree := N (N (N (N (L kB128.1) (L kB129.1)) (N (L kB130.1) (L kB131.1))) (N (N (L kB132.1) (L kB133.1)) (N (L kB134.1) (L kB135.1)))) (N (N (N (L kB136.1) (L kB137.1)) (N (L kB138.1) (L kB139.1))) (N (N (L kB140.1) (L kB141.1)) (N (L kB142.1) (L kB143.1))))
private noncomputable def bSB9 : BankTree := N (N (N (N (L kB144.1) (L kB145.1)) (N (L kB146.1) (L kB147.1))) (N (N (L kB148.1) (L kB149.1)) (N (L kB150.1) (L kB151.1)))) (N (N (N (L kB152.1) (L kB153.1)) (N (L kB154.1) (L kB155.1))) (N (N (L kB156.1) (L kB157.1)) (N (L kB158.1) (L kB159.1))))
private noncomputable def bSB10 : BankTree := N (N (N (N (L kB160.1) (L kB161.1)) (N (L kB162.1) (L kB163.1))) (N (N (L kB164.1) (L kB165.1)) (N (L kB166.1) (L kB167.1)))) (N (N (N (L kB168.1) (L kB169.1)) (N (L kB170.1) (L kB171.1))) (N (N (L kB172.1) (L kB173.1)) (N (L kB174.1) (L kB175.1))))
private noncomputable def bSB11 : BankTree := N (N (N (N (L kB176.1) (L kB177.1)) (N (L kB178.1) (L kB179.1))) (N (N (L kB180.1) (L kB181.1)) (N (L kB182.1) (L kB183.1)))) (N (N (N (L kB184.1) (L kB185.1)) (N (L kB186.1) (L kB187.1))) (N (N (L kB188.1) (L kB189.1)) (N (L kB190.1) (L kB191.1))))
private noncomputable def bSB12 : BankTree := N (N (N (N (L kB192.1) (L kB193.1)) (N (L kB194.1) (L kB195.1))) (N (N (L kB196.1) (L kB197.1)) (N (L kB198.1) (L kB199.1)))) (N (N (N (L kB200.1) (L kB201.1)) (N (L kB202.1) (L kB203.1))) (N (N (L kB204.1) (L kB205.1)) (N (L kB206.1) (L kB207.1))))
private noncomputable def bSB13 : BankTree := N (N (N (N (L kB208.1) (L kB209.1)) (N (L kB210.1) (L kB211.1))) (N (N (L kB212.1) (L kB213.1)) (N (L kB214.1) (L kB215.1)))) (N (N (N (L kB216.1) (L kB217.1)) (N (L kB218.1) (L kB219.1))) (N (N (L kB220.1) (L kB221.1)) (N (L kB222.1) (L kB223.1))))
private noncomputable def bSB14 : BankTree := N (N (N (N (L kB224.1) (L kB225.1)) (N (L kB226.1) (L kB227.1))) (N (N (L kB228.1) (L kB229.1)) (N (L kB230.1) (L kB231.1)))) (N (N (N (L kB232.1) (L kB233.1)) (N (L kB234.1) (L kB235.1))) (N (N (L kB236.1) (L kB237.1)) (N (L kB238.1) (L kB239.1))))
private noncomputable def bSB15 : BankTree := N (N (N (N (L kB240.1) (L kB241.1)) (N (L kB242.1) (L kB243.1))) (N (N (L kB244.1) (L kB245.1)) (N (L kB246.1) (L kB247.1)))) (N (N (N (L kB248.1) (L kB249.1)) (N (L kB250.1) (L kB251.1))) (N (N (L kB252.1) (L kB253.1)) (N (L kB254.1) (L kB255.1))))
noncomputable def bankTreeB : BankTree := N (N (N (N (bSB0) (bSB1)) (N (bSB2) (bSB3))) (N (N (bSB4) (bSB5)) (N (bSB6) (bSB7)))) (N (N (N (bSB8) (bSB9)) (N (bSB10) (bSB11))) (N (N (bSB12) (bSB13)) (N (bSB14) (bSB15))))

private theorem bSB0_ok : BankOK bankPackB 4 0 bSB0 := O (O (O (O (J kB0.2) (J kB1.2)) (O (J kB2.2) (J kB3.2))) (O (O (J kB4.2) (J kB5.2)) (O (J kB6.2) (J kB7.2)))) (O (O (O (J kB8.2) (J kB9.2)) (O (J kB10.2) (J kB11.2))) (O (O (J kB12.2) (J kB13.2)) (O (J kB14.2) (J kB15.2))))
private theorem bSB1_ok : BankOK bankPackB 4 16 bSB1 := O (O (O (O (J kB16.2) (J kB17.2)) (O (J kB18.2) (J kB19.2))) (O (O (J kB20.2) (J kB21.2)) (O (J kB22.2) (J kB23.2)))) (O (O (O (J kB24.2) (J kB25.2)) (O (J kB26.2) (J kB27.2))) (O (O (J kB28.2) (J kB29.2)) (O (J kB30.2) (J kB31.2))))
private theorem bSB2_ok : BankOK bankPackB 4 32 bSB2 := O (O (O (O (J kB32.2) (J kB33.2)) (O (J kB34.2) (J kB35.2))) (O (O (J kB36.2) (J kB37.2)) (O (J kB38.2) (J kB39.2)))) (O (O (O (J kB40.2) (J kB41.2)) (O (J kB42.2) (J kB43.2))) (O (O (J kB44.2) (J kB45.2)) (O (J kB46.2) (J kB47.2))))
private theorem bSB3_ok : BankOK bankPackB 4 48 bSB3 := O (O (O (O (J kB48.2) (J kB49.2)) (O (J kB50.2) (J kB51.2))) (O (O (J kB52.2) (J kB53.2)) (O (J kB54.2) (J kB55.2)))) (O (O (O (J kB56.2) (J kB57.2)) (O (J kB58.2) (J kB59.2))) (O (O (J kB60.2) (J kB61.2)) (O (J kB62.2) (J kB63.2))))
private theorem bSB4_ok : BankOK bankPackB 4 64 bSB4 := O (O (O (O (J kB64.2) (J kB65.2)) (O (J kB66.2) (J kB67.2))) (O (O (J kB68.2) (J kB69.2)) (O (J kB70.2) (J kB71.2)))) (O (O (O (J kB72.2) (J kB73.2)) (O (J kB74.2) (J kB75.2))) (O (O (J kB76.2) (J kB77.2)) (O (J kB78.2) (J kB79.2))))
private theorem bSB5_ok : BankOK bankPackB 4 80 bSB5 := O (O (O (O (J kB80.2) (J kB81.2)) (O (J kB82.2) (J kB83.2))) (O (O (J kB84.2) (J kB85.2)) (O (J kB86.2) (J kB87.2)))) (O (O (O (J kB88.2) (J kB89.2)) (O (J kB90.2) (J kB91.2))) (O (O (J kB92.2) (J kB93.2)) (O (J kB94.2) (J kB95.2))))
private theorem bSB6_ok : BankOK bankPackB 4 96 bSB6 := O (O (O (O (J kB96.2) (J kB97.2)) (O (J kB98.2) (J kB99.2))) (O (O (J kB100.2) (J kB101.2)) (O (J kB102.2) (J kB103.2)))) (O (O (O (J kB104.2) (J kB105.2)) (O (J kB106.2) (J kB107.2))) (O (O (J kB108.2) (J kB109.2)) (O (J kB110.2) (J kB111.2))))
private theorem bSB7_ok : BankOK bankPackB 4 112 bSB7 := O (O (O (O (J kB112.2) (J kB113.2)) (O (J kB114.2) (J kB115.2))) (O (O (J kB116.2) (J kB117.2)) (O (J kB118.2) (J kB119.2)))) (O (O (O (J kB120.2) (J kB121.2)) (O (J kB122.2) (J kB123.2))) (O (O (J kB124.2) (J kB125.2)) (O (J kB126.2) (J kB127.2))))
private theorem bSB8_ok : BankOK bankPackB 4 128 bSB8 := O (O (O (O (J kB128.2) (J kB129.2)) (O (J kB130.2) (J kB131.2))) (O (O (J kB132.2) (J kB133.2)) (O (J kB134.2) (J kB135.2)))) (O (O (O (J kB136.2) (J kB137.2)) (O (J kB138.2) (J kB139.2))) (O (O (J kB140.2) (J kB141.2)) (O (J kB142.2) (J kB143.2))))
private theorem bSB9_ok : BankOK bankPackB 4 144 bSB9 := O (O (O (O (J kB144.2) (J kB145.2)) (O (J kB146.2) (J kB147.2))) (O (O (J kB148.2) (J kB149.2)) (O (J kB150.2) (J kB151.2)))) (O (O (O (J kB152.2) (J kB153.2)) (O (J kB154.2) (J kB155.2))) (O (O (J kB156.2) (J kB157.2)) (O (J kB158.2) (J kB159.2))))
private theorem bSB10_ok : BankOK bankPackB 4 160 bSB10 := O (O (O (O (J kB160.2) (J kB161.2)) (O (J kB162.2) (J kB163.2))) (O (O (J kB164.2) (J kB165.2)) (O (J kB166.2) (J kB167.2)))) (O (O (O (J kB168.2) (J kB169.2)) (O (J kB170.2) (J kB171.2))) (O (O (J kB172.2) (J kB173.2)) (O (J kB174.2) (J kB175.2))))
private theorem bSB11_ok : BankOK bankPackB 4 176 bSB11 := O (O (O (O (J kB176.2) (J kB177.2)) (O (J kB178.2) (J kB179.2))) (O (O (J kB180.2) (J kB181.2)) (O (J kB182.2) (J kB183.2)))) (O (O (O (J kB184.2) (J kB185.2)) (O (J kB186.2) (J kB187.2))) (O (O (J kB188.2) (J kB189.2)) (O (J kB190.2) (J kB191.2))))
private theorem bSB12_ok : BankOK bankPackB 4 192 bSB12 := O (O (O (O (J kB192.2) (J kB193.2)) (O (J kB194.2) (J kB195.2))) (O (O (J kB196.2) (J kB197.2)) (O (J kB198.2) (J kB199.2)))) (O (O (O (J kB200.2) (J kB201.2)) (O (J kB202.2) (J kB203.2))) (O (O (J kB204.2) (J kB205.2)) (O (J kB206.2) (J kB207.2))))
private theorem bSB13_ok : BankOK bankPackB 4 208 bSB13 := O (O (O (O (J kB208.2) (J kB209.2)) (O (J kB210.2) (J kB211.2))) (O (O (J kB212.2) (J kB213.2)) (O (J kB214.2) (J kB215.2)))) (O (O (O (J kB216.2) (J kB217.2)) (O (J kB218.2) (J kB219.2))) (O (O (J kB220.2) (J kB221.2)) (O (J kB222.2) (J kB223.2))))
private theorem bSB14_ok : BankOK bankPackB 4 224 bSB14 := O (O (O (O (J kB224.2) (J kB225.2)) (O (J kB226.2) (J kB227.2))) (O (O (J kB228.2) (J kB229.2)) (O (J kB230.2) (J kB231.2)))) (O (O (O (J kB232.2) (J kB233.2)) (O (J kB234.2) (J kB235.2))) (O (O (J kB236.2) (J kB237.2)) (O (J kB238.2) (J kB239.2))))
private theorem bSB15_ok : BankOK bankPackB 4 240 bSB15 := O (O (O (O (J kB240.2) (J kB241.2)) (O (J kB242.2) (J kB243.2))) (O (O (J kB244.2) (J kB245.2)) (O (J kB246.2) (J kB247.2)))) (O (O (O (J kB248.2) (J kB249.2)) (O (J kB250.2) (J kB251.2))) (O (O (J kB252.2) (J kB253.2)) (O (J kB254.2) (J kB255.2))))
theorem bankTreeB_ok_struct : BankOK bankPackB dBank 0 bankTreeB := O (O (O (O (bSB0_ok) (bSB1_ok)) (O (bSB2_ok) (bSB3_ok))) (O (O (bSB4_ok) (bSB5_ok)) (O (bSB6_ok) (bSB7_ok)))) (O (O (O (bSB8_ok) (bSB9_ok)) (O (bSB10_ok) (bSB11_ok))) (O (O (bSB12_ok) (bSB13_ok)) (O (bSB14_ok) (bSB15_ok))))

noncomputable def expRowB (u : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (assembleExpTree u dBank 0 bankTreeB) (Nat.mul 24 o0))
    (Nat.sub (Nat.shiftLeft 1 (Nat.mul 24 n1)) 1)

theorem expRowB_eq_packed (u q off r : ℕ) (hu : u < unitSlotsB.length)
    (hslot : unitSlotsB.getD u 0 = off + r) (hr : r < q)
    (hval : ∀ s sz, slotVal qsB s sz (off + r) = cellCount q s sz r) :
    expRowB u = packed 24 n1 (fun i => count q B0 logBin 1 r (origin + i)) := by
  unfold expRowB
  rw [expRow_eq_slotAt_gen bankTreeB_ok_struct bankPackB_extractRow slotAtB_lt u hu, hslot]
  apply same_pack; intro i hi
  have hrlt : off + r < qsB.sum := by
    have hall : unitSlotsB.all (fun s => decide (s < qsB.sum)) = true := by decide
    have hmem : unitSlotsB.getD u 0 ∈ unitSlotsB := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]; exact List.getElem_mem hu
    rw [← hslot]; simpa using List.all_eq_true.mp hall _ hmem
  unfold slotAtB
  rw [ite_eq_left hrlt, hval]
  have hsum : 256 * tLo + (o0 + i) = origin + i := by dsimp only [tLo, o0, origin]; omega
  rw [hsum]
  have hlo2 : 1 < edge (origin + i) := by
    have hsp := histTile_spec (t := (origin + i) / 256) (by dsimp only [tLo, origin]; omega) (by dsimp only [tEnd, origin, n1] at hi ⊢; omega)
    have h := (hsp.2.2.2.1 ((origin + i) % 256) (Nat.mod_lt _ (by decide))).1
    rw [Nat.div_add_mod] at h; omega
  exact cell_row_of_edges logBin q B0 r (origin + i) (edge (origin + i)) (edge (origin + i + 1)) hr hlo2
    (fun m hm => hist_cutoff (by dsimp only [tLo, origin]; omega) (by dsimp only [tEnd, origin, n1] at hi ⊢; omega) hm)
    (fun m hm => hist_cutoff (by dsimp only [tLo, origin]; omega) (by dsimp only [tEnd, origin, n1] at hi ⊢; omega) hm)

end
end A27AHist16
