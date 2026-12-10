import Mathlib
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Hist17.Base

namespace A27AHist17
open Finset A27AWords A27ALanes A27ACompact A27ACompare A27AStride4 A27AFourier A27ABinTransfer A27ACountPoly
open A27AHistSwap A27AHistTile A27AEdgeTable A27AShortBridge A27ACenter A27AScale17Edges

noncomputable section

def qsC : List ℕ := [64, 80, 96]
def unitSlotsC : List ℕ := [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63, 65, 67, 71, 73, 75, 77, 81, 83, 85, 87, 91, 93, 95, 97, 101, 103, 105, 107, 111, 113, 115, 117, 121, 123, 125, 127, 131, 133, 135, 137, 141, 143, 145, 149, 151, 155, 157, 161, 163, 167, 169, 173, 175, 179, 181, 185, 187, 191, 193, 197, 199, 203, 205, 209, 211, 215, 217, 221, 223, 227, 229, 233, 235, 239]

theorem slotVal_q64 (s sz r : ℕ) (hr : r < 64) : slotVal qsC s sz (0 + r) = cellCount 64 s sz r :=
  slotVal_of_head [] [80, 96] 64 s sz r hr
theorem slotVal_q80 (s sz r : ℕ) (hr : r < 80) : slotVal qsC s sz (64 + r) = cellCount 80 s sz r :=
  slotVal_of_head [64] [96] 80 s sz r hr
theorem slotVal_q96 (s sz r : ℕ) (hr : r < 96) : slotVal qsC s sz (144 + r) = cellCount 96 s sz r :=
  slotVal_of_head [64, 80] [] 96 s sz r hr

def r0C (s z : ℕ) : ℕ :=
  Bool.casesOn (Nat.beq z 0)
    (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 64))) 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084095) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 80))) 4562440617622195218641171605700291324893228507248559930579192517899275167208677386505912811317371399778642309573594407310688704721375437998252661319722214188251994674360264950082874192246603775) (Nat.shiftLeft (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 96))) 1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408828646477950487730697131073206171580044114814391444287275041181139204454976020849905550265285631598444825262999193716468750892846853816057855) 640)) 512)) 0

theorem r0C_eq (s z : ℕ) : r0C s z = foldList qsC s z := by
  cases hbz : Nat.beq z 0 with
  | true =>
    have hz : z = 0 := Nat.eq_of_beq_eq_true hbz
    subst hz; unfold r0C; rw [hbz, foldList_zero]
  | false =>
    unfold r0C; rw [hbz]
    have hm0 : (13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084095 : ℕ) = Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 64)) 1 := by decide
    have hm1 : (4562440617622195218641171605700291324893228507248559930579192517899275167208677386505912811317371399778642309573594407310688704721375437998252661319722214188251994674360264950082874192246603775 : ℕ) = Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 80)) 1 := by decide
    have hm2 : (1552518092300708935148979488462502555256886017116696611139052038026050952686376886330878408828646477950487730697131073206171580044114814391444287275041181139204454976020849905550265285631598444825262999193716468750892846853816057855 : ℕ) = Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 96)) 1 := by decide
    have hsh0 : (512 : ℕ) = Nat.mul 8 64 := by decide
    have hsh1 : (640 : ℕ) = Nat.mul 8 80 := by decide
    have hz : Nat.shiftLeft 0 (Nat.mul 8 96) = 0 := Nat.zero_shiftLeft _
    have hadd0 : ∀ a : ℕ, Nat.add a 0 = a := Nat.add_zero
    dsimp only [foldList, foldCell, qsC]
    rw [hm0, hm1, hm2, hsh0, hsh1, hz, hadd0]

private def r8C : ℕ → ℕ → ℕ → ℕ := r8_32 cw r0C

noncomputable def rawC (t : ℕ) : ℕ :=
  bindN (boundsWord32Fast lower288 (anchor t).1) fun w =>
  bindN (clipB32Fast w) fun e =>
  bindN (Nat.land e 4294967295) fun s0 =>
  r8C (Nat.add s0 1) e (sievedFast (Nat.add s0 1) (Nat.sub (clipEdge (Nat.mul 256 (Nat.add t 1))) s0))

def slotAtC (j r : ℕ) : ℕ :=
  if r < qsC.sum then slotVal qsC (clipEdge j + 1) (clipEdge (j + 1) - clipEdge j) r else 0

theorem slotAtC_lt (j r : ℕ) (hj1 : 256 * tLo ≤ j) (hj2 : j < 256 * tEnd) : slotAtC j r < 256 := by
  unfold slotAtC
  split_ifs with hr
  · have hsp := histTile_spec (t := j / 256) (by dsimp only [tLo] at hj1 ⊢; omega) (by dsimp only [tEnd] at hj2 ⊢; omega)
    have hgap := (hsp.2.2.2.2 (j % 256) (Nat.mod_lt j (by decide))).2
    rw [Nat.div_add_mod] at hgap
    have hqs : ∀ q ∈ qsC, 0 < q ∧ maxGap < 254 * q := by decide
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
    exact (hcap qsC hqs r).trans_lt (by decide)
  · decide

private theorem rawC_eq {t : ℕ} (ht1 : tLo ≤ t) (ht2 : t < tEnd) :
    rawC t = packed cw 256 (fun b => packed 8 (2 ^ C) (slotAtC (256 * t + b))) := by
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
  unfold rawC; simp only [bindN_eq]; rw [hlo, hclip, hs0]
  change r8C (clipEdge (256 * t) + 1) (packed 32 256 (fun i => clipEdge (256 * t + i)))
    (sievedFast (clipEdge (256 * t) + 1) (clipEdge (256 * (t + 1)) - clipEdge (256 * t))) = _
  rw [sievedFast_eq' hspan, show 256 * (t + 1) = 256 * t + 2 ^ 8 by omega,
      show r8C = r8_32 cw r0C from rfl, r8_32_eq cw qsC r0C r0C_eq]
  have hqs : ∀ q ∈ qsC, 0 < q ∧ maxGap < 254 * q := by decide
  have hh := halves32_eq cw qsC hqs 8 (fun i => clipEdge (256 * t + i)) hcfit hmono hgap
  simp only [Nat.add_zero] at hh
  rw [show packed 32 256 (fun i => clipEdge (256 * t + i)) = packed 32 (2 ^ 8) (fun i => clipEdge (256 * t + i)) from rfl, hh]
  rw [show packed cw (2 ^ 8) (blockRow qsC (fun i => clipEdge (256 * t + i))) = packed cw 256 (blockRow qsC (fun i => clipEdge (256 * t + i))) from rfl]
  apply same_pack; intro b hb
  unfold blockRow; dsimp only
  have hpad := padded 8 qsC.sum (2 ^ C) (slotVal qsC (clipEdge (256 * t + b) + 1) (clipEdge (256 * t + (b + 1)) - clipEdge (256 * t + b))) (by decide)
  rw [← hpad]; apply same_pack; intro r _
  simp only [slotAtC, Nat.add_assoc]

noncomputable def joinTilesC : ℕ → ℕ → ℕ
  | 0, t => rawC t
  | m + 1, t =>
    Nat.add (joinTilesC m t)
      (Nat.shiftLeft (joinTilesC m (Nat.add t (Nat.shiftLeft 1 m))) (Nat.mul (cw * 256) (Nat.shiftLeft 1 m)))

private theorem joinTilesC_eq : ∀ m t, tLo ≤ t → t + 2 ^ m ≤ tEnd →
    joinTilesC m t = packed cw (2 ^ (8 + m)) (fun b => packed 8 (2 ^ C) (slotAtC (256 * t + b)))
  | 0, t, ht1, ht2 => by exact rawC_eq ht1 (by omega)
  | m + 1, t, ht1, ht2 => by
    unfold joinTilesC
    change joinTilesC m t + (joinTilesC m (t + (1 <<< m)) <<< (cw * 256 * (1 <<< m))) = _
    rw [Nat.one_shiftLeft]
    have hp2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; omega
    have h1 := joinTilesC_eq m t ht1 (le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) t) (by rwa [← hp2]))
    have h2 := joinTilesC_eq m (t + 2 ^ m) (le_trans ht1 (Nat.le_add_right _ _)) (by rw [hp2] at ht2; omega)
    have hexp : cw * 256 * 2 ^ m = cw * 2 ^ (8 + m) := by rw [pow_add]; ring
    have hdim : 2 ^ (8 + (m + 1)) = 2 ^ (8 + m) + 2 ^ (8 + m) := by
      rw [show 8 + (m + 1) = (8 + m) + 1 by omega, pow_succ]; omega
    have hsh : packed cw (2 ^ (8 + m)) (fun b => packed 8 (2 ^ C) (slotAtC (256 * (t + 2 ^ m) + b))) =
        packed cw (2 ^ (8 + m)) (fun b => packed 8 (2 ^ C) (slotAtC (256 * t + (2 ^ (8 + m) + b)))) := by
      apply same_pack; intro b _
      apply same_pack; intro r _
      exact congrArg (fun x => slotAtC x r) (by rw [pow_add]; ring)
    rw [h1, h2, hexp, shiftLeft_mul_eq, hsh, hdim, packed_split]

noncomputable def bankPackC (t : ℕ) : ℕ :=
  bindN (applySwapsConst (joinTilesC mBank t)) fun tr =>
    packUnitsW rowBits tr unitSlotsC

theorem bankPackC_extractRow {t u : ℕ} (ht1 : tLo ≤ t) (ht2 : t + bankTiles ≤ tEnd) (hu : u < unitSlotsC.length) :
    extractRow u (bankPackC t) = packed 8 bankBins (fun b => slotAtC (256 * t + b) (unitSlotsC.getD u 0)) := by
  have htr := transpose_eq C B swaps swaps_valid (fun i hi => swaps_rho ⟨i, hi⟩)
    (fun b r => if b < bankBins then slotAtC (256 * t + b) r else 0)
    (fun b r => by
      split_ifs with hb
      · exact slotAtC_lt _ _ (by dsimp only [tLo] at ht1 ⊢; omega) (by dsimp only [bankTiles, bankBins, tEnd] at ht2 hb ⊢; omega)
      · decide)
  have hj := joinTilesC_eq mBank t ht1 ht2
  have hjeq : packed (8 * 2 ^ C) (2 ^ B) (fun b => packed 8 (2 ^ C) (fun r => if b < bankBins then slotAtC (256 * t + b) r else 0)) =
      joinTilesC mBank t := by
    rw [hj]; apply same_pack; intro b hb; apply same_pack; intro r _
    rw [ite_eq_left (show b < bankBins from hb)]
  rw [hjeq] at htr
  unfold bankPackC
  rw [bindN_eq, applySwapsConst_eq, htr, packUnitsW_eq, extractRow_eq]
  have hfit_u : Fits rowBits unitSlotsC.length (fun j => extractRow (unitSlotsC.getD j 0) (packed (8 * 2 ^ B) (2 ^ C) (fun r => packed 8 (2 ^ B) (fun b => if b < bankBins then slotAtC (256 * t + b) r else 0)))) := fun j _ => by
    dsimp only; rw [extractRow_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [lane_word rowBits unitSlotsC.length _ hfit_u hu, extractRow_eq]
  have hrlt : unitSlotsC.getD u 0 < 2 ^ C := by
    have hall : unitSlotsC.all (fun r => decide (r < 2 ^ C)) = true := by decide
    have hmem : unitSlotsC.getD u 0 ∈ unitSlotsC := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]; exact List.getElem_mem hu
    simpa using List.all_eq_true.mp hall _ hmem
  have hrb : rowBits = 8 * 2 ^ B := rfl
  have hbb : 2 ^ B = bankBins := rfl
  have hfit : Fits (8 * 2 ^ B) (2 ^ C) (fun r => packed 8 (2 ^ B) (fun b => if b < bankBins then slotAtC (256 * t + b) r else 0)) := fun r _ =>
    packed_bound _ (fun b _ => by
      split_ifs with hb
      · exact slotAtC_lt _ _ (by dsimp only [tLo] at ht1 ⊢; omega) (by dsimp only [bankTiles, bankBins, tEnd] at ht2 hb ⊢; omega)
      · decide)
  rw [hrb, lane_word (8 * 2 ^ B) (2 ^ C) _ hfit hrlt, hbb]
  apply same_pack; intro b hb; rw [ite_eq_left hb]

abbrev PC (t : ℕ) := { x : ℕ // x = bankPackC t }
set_option maxRecDepth 65536 in
def kC0 : PC 1724 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC1 : PC 1756 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC2 : PC 1788 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC3 : PC 1820 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC4 : PC 1852 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC5 : PC 1884 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC6 : PC 1916 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC7 : PC 1948 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC8 : PC 1980 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC9 : PC 2012 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC10 : PC 2044 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC11 : PC 2076 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC12 : PC 2108 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC13 : PC 2140 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC14 : PC 2172 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC15 : PC 2204 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC16 : PC 2236 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC17 : PC 2268 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC18 : PC 2300 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC19 : PC 2332 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC20 : PC 2364 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC21 : PC 2396 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC22 : PC 2428 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC23 : PC 2460 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC24 : PC 2492 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC25 : PC 2524 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC26 : PC 2556 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC27 : PC 2588 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC28 : PC 2620 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC29 : PC 2652 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC30 : PC 2684 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC31 : PC 2716 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC32 : PC 2748 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC33 : PC 2780 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC34 : PC 2812 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC35 : PC 2844 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC36 : PC 2876 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC37 : PC 2908 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC38 : PC 2940 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC39 : PC 2972 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC40 : PC 3004 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC41 : PC 3036 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC42 : PC 3068 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC43 : PC 3100 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC44 : PC 3132 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC45 : PC 3164 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC46 : PC 3196 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC47 : PC 3228 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC48 : PC 3260 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC49 : PC 3292 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC50 : PC 3324 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC51 : PC 3356 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC52 : PC 3388 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC53 : PC 3420 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC54 : PC 3452 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC55 : PC 3484 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC56 : PC 3516 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC57 : PC 3548 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC58 : PC 3580 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC59 : PC 3612 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC60 : PC 3644 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC61 : PC 3676 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC62 : PC 3708 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC63 : PC 3740 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC64 : PC 3772 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC65 : PC 3804 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC66 : PC 3836 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC67 : PC 3868 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC68 : PC 3900 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC69 : PC 3932 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC70 : PC 3964 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC71 : PC 3996 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC72 : PC 4028 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC73 : PC 4060 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC74 : PC 4092 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC75 : PC 4124 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC76 : PC 4156 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC77 : PC 4188 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC78 : PC 4220 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC79 : PC 4252 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC80 : PC 4284 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC81 : PC 4316 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC82 : PC 4348 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC83 : PC 4380 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC84 : PC 4412 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC85 : PC 4444 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC86 : PC 4476 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC87 : PC 4508 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC88 : PC 4540 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC89 : PC 4572 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC90 : PC 4604 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC91 : PC 4636 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC92 : PC 4668 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC93 : PC 4700 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC94 : PC 4732 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC95 : PC 4764 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC96 : PC 4796 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC97 : PC 4828 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC98 : PC 4860 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC99 : PC 4892 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC100 : PC 4924 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC101 : PC 4956 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC102 : PC 4988 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC103 : PC 5020 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC104 : PC 5052 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC105 : PC 5084 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC106 : PC 5116 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC107 : PC 5148 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC108 : PC 5180 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC109 : PC 5212 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC110 : PC 5244 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC111 : PC 5276 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC112 : PC 5308 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC113 : PC 5340 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC114 : PC 5372 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC115 : PC 5404 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC116 : PC 5436 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC117 : PC 5468 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC118 : PC 5500 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC119 : PC 5532 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC120 : PC 5564 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC121 : PC 5596 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC122 : PC 5628 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC123 : PC 5660 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC124 : PC 5692 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC125 : PC 5724 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC126 : PC 5756 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC127 : PC 5788 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC128 : PC 5820 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC129 : PC 5852 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC130 : PC 5884 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC131 : PC 5916 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC132 : PC 5948 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC133 : PC 5980 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC134 : PC 6012 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC135 : PC 6044 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC136 : PC 6076 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC137 : PC 6108 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC138 : PC 6140 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC139 : PC 6172 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC140 : PC 6204 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC141 : PC 6236 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC142 : PC 6268 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC143 : PC 6300 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC144 : PC 6332 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC145 : PC 6364 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC146 : PC 6396 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC147 : PC 6428 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC148 : PC 6460 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC149 : PC 6492 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC150 : PC 6524 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC151 : PC 6556 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC152 : PC 6588 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC153 : PC 6620 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC154 : PC 6652 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC155 : PC 6684 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC156 : PC 6716 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC157 : PC 6748 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC158 : PC 6780 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC159 : PC 6812 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC160 : PC 6844 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC161 : PC 6876 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC162 : PC 6908 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC163 : PC 6940 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC164 : PC 6972 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC165 : PC 7004 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC166 : PC 7036 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC167 : PC 7068 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC168 : PC 7100 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC169 : PC 7132 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC170 : PC 7164 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC171 : PC 7196 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC172 : PC 7228 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC173 : PC 7260 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC174 : PC 7292 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC175 : PC 7324 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC176 : PC 7356 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC177 : PC 7388 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC178 : PC 7420 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC179 : PC 7452 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC180 : PC 7484 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC181 : PC 7516 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC182 : PC 7548 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC183 : PC 7580 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC184 : PC 7612 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC185 : PC 7644 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC186 : PC 7676 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC187 : PC 7708 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC188 : PC 7740 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC189 : PC 7772 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC190 : PC 7804 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC191 : PC 7836 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC192 : PC 7868 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC193 : PC 7900 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC194 : PC 7932 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC195 : PC 7964 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC196 : PC 7996 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC197 : PC 8028 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC198 : PC 8060 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC199 : PC 8092 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC200 : PC 8124 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC201 : PC 8156 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC202 : PC 8188 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC203 : PC 8220 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC204 : PC 8252 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC205 : PC 8284 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC206 : PC 8316 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC207 : PC 8348 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC208 : PC 8380 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC209 : PC 8412 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC210 : PC 8444 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC211 : PC 8476 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC212 : PC 8508 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC213 : PC 8540 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC214 : PC 8572 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC215 : PC 8604 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC216 : PC 8636 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC217 : PC 8668 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC218 : PC 8700 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC219 : PC 8732 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC220 : PC 8764 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC221 : PC 8796 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC222 : PC 8828 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC223 : PC 8860 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC224 : PC 8892 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC225 : PC 8924 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC226 : PC 8956 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC227 : PC 8988 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC228 : PC 9020 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC229 : PC 9052 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC230 : PC 9084 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC231 : PC 9116 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC232 : PC 9148 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC233 : PC 9180 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC234 : PC 9212 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC235 : PC 9244 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC236 : PC 9276 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC237 : PC 9308 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC238 : PC 9340 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC239 : PC 9372 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC240 : PC 9404 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC241 : PC 9436 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC242 : PC 9468 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC243 : PC 9500 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC244 : PC 9532 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC245 : PC 9564 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC246 : PC 9596 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC247 : PC 9628 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC248 : PC 9660 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC249 : PC 9692 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC250 : PC 9724 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC251 : PC 9756 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC252 : PC 9788 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC253 : PC 9820 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC254 : PC 9852 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kC255 : PC 9884 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf

private noncomputable def bSC0 : BankTree := N (N (N (N (L kC0.1) (L kC1.1)) (N (L kC2.1) (L kC3.1))) (N (N (L kC4.1) (L kC5.1)) (N (L kC6.1) (L kC7.1)))) (N (N (N (L kC8.1) (L kC9.1)) (N (L kC10.1) (L kC11.1))) (N (N (L kC12.1) (L kC13.1)) (N (L kC14.1) (L kC15.1))))
private noncomputable def bSC1 : BankTree := N (N (N (N (L kC16.1) (L kC17.1)) (N (L kC18.1) (L kC19.1))) (N (N (L kC20.1) (L kC21.1)) (N (L kC22.1) (L kC23.1)))) (N (N (N (L kC24.1) (L kC25.1)) (N (L kC26.1) (L kC27.1))) (N (N (L kC28.1) (L kC29.1)) (N (L kC30.1) (L kC31.1))))
private noncomputable def bSC2 : BankTree := N (N (N (N (L kC32.1) (L kC33.1)) (N (L kC34.1) (L kC35.1))) (N (N (L kC36.1) (L kC37.1)) (N (L kC38.1) (L kC39.1)))) (N (N (N (L kC40.1) (L kC41.1)) (N (L kC42.1) (L kC43.1))) (N (N (L kC44.1) (L kC45.1)) (N (L kC46.1) (L kC47.1))))
private noncomputable def bSC3 : BankTree := N (N (N (N (L kC48.1) (L kC49.1)) (N (L kC50.1) (L kC51.1))) (N (N (L kC52.1) (L kC53.1)) (N (L kC54.1) (L kC55.1)))) (N (N (N (L kC56.1) (L kC57.1)) (N (L kC58.1) (L kC59.1))) (N (N (L kC60.1) (L kC61.1)) (N (L kC62.1) (L kC63.1))))
private noncomputable def bSC4 : BankTree := N (N (N (N (L kC64.1) (L kC65.1)) (N (L kC66.1) (L kC67.1))) (N (N (L kC68.1) (L kC69.1)) (N (L kC70.1) (L kC71.1)))) (N (N (N (L kC72.1) (L kC73.1)) (N (L kC74.1) (L kC75.1))) (N (N (L kC76.1) (L kC77.1)) (N (L kC78.1) (L kC79.1))))
private noncomputable def bSC5 : BankTree := N (N (N (N (L kC80.1) (L kC81.1)) (N (L kC82.1) (L kC83.1))) (N (N (L kC84.1) (L kC85.1)) (N (L kC86.1) (L kC87.1)))) (N (N (N (L kC88.1) (L kC89.1)) (N (L kC90.1) (L kC91.1))) (N (N (L kC92.1) (L kC93.1)) (N (L kC94.1) (L kC95.1))))
private noncomputable def bSC6 : BankTree := N (N (N (N (L kC96.1) (L kC97.1)) (N (L kC98.1) (L kC99.1))) (N (N (L kC100.1) (L kC101.1)) (N (L kC102.1) (L kC103.1)))) (N (N (N (L kC104.1) (L kC105.1)) (N (L kC106.1) (L kC107.1))) (N (N (L kC108.1) (L kC109.1)) (N (L kC110.1) (L kC111.1))))
private noncomputable def bSC7 : BankTree := N (N (N (N (L kC112.1) (L kC113.1)) (N (L kC114.1) (L kC115.1))) (N (N (L kC116.1) (L kC117.1)) (N (L kC118.1) (L kC119.1)))) (N (N (N (L kC120.1) (L kC121.1)) (N (L kC122.1) (L kC123.1))) (N (N (L kC124.1) (L kC125.1)) (N (L kC126.1) (L kC127.1))))
private noncomputable def bSC8 : BankTree := N (N (N (N (L kC128.1) (L kC129.1)) (N (L kC130.1) (L kC131.1))) (N (N (L kC132.1) (L kC133.1)) (N (L kC134.1) (L kC135.1)))) (N (N (N (L kC136.1) (L kC137.1)) (N (L kC138.1) (L kC139.1))) (N (N (L kC140.1) (L kC141.1)) (N (L kC142.1) (L kC143.1))))
private noncomputable def bSC9 : BankTree := N (N (N (N (L kC144.1) (L kC145.1)) (N (L kC146.1) (L kC147.1))) (N (N (L kC148.1) (L kC149.1)) (N (L kC150.1) (L kC151.1)))) (N (N (N (L kC152.1) (L kC153.1)) (N (L kC154.1) (L kC155.1))) (N (N (L kC156.1) (L kC157.1)) (N (L kC158.1) (L kC159.1))))
private noncomputable def bSC10 : BankTree := N (N (N (N (L kC160.1) (L kC161.1)) (N (L kC162.1) (L kC163.1))) (N (N (L kC164.1) (L kC165.1)) (N (L kC166.1) (L kC167.1)))) (N (N (N (L kC168.1) (L kC169.1)) (N (L kC170.1) (L kC171.1))) (N (N (L kC172.1) (L kC173.1)) (N (L kC174.1) (L kC175.1))))
private noncomputable def bSC11 : BankTree := N (N (N (N (L kC176.1) (L kC177.1)) (N (L kC178.1) (L kC179.1))) (N (N (L kC180.1) (L kC181.1)) (N (L kC182.1) (L kC183.1)))) (N (N (N (L kC184.1) (L kC185.1)) (N (L kC186.1) (L kC187.1))) (N (N (L kC188.1) (L kC189.1)) (N (L kC190.1) (L kC191.1))))
private noncomputable def bSC12 : BankTree := N (N (N (N (L kC192.1) (L kC193.1)) (N (L kC194.1) (L kC195.1))) (N (N (L kC196.1) (L kC197.1)) (N (L kC198.1) (L kC199.1)))) (N (N (N (L kC200.1) (L kC201.1)) (N (L kC202.1) (L kC203.1))) (N (N (L kC204.1) (L kC205.1)) (N (L kC206.1) (L kC207.1))))
private noncomputable def bSC13 : BankTree := N (N (N (N (L kC208.1) (L kC209.1)) (N (L kC210.1) (L kC211.1))) (N (N (L kC212.1) (L kC213.1)) (N (L kC214.1) (L kC215.1)))) (N (N (N (L kC216.1) (L kC217.1)) (N (L kC218.1) (L kC219.1))) (N (N (L kC220.1) (L kC221.1)) (N (L kC222.1) (L kC223.1))))
private noncomputable def bSC14 : BankTree := N (N (N (N (L kC224.1) (L kC225.1)) (N (L kC226.1) (L kC227.1))) (N (N (L kC228.1) (L kC229.1)) (N (L kC230.1) (L kC231.1)))) (N (N (N (L kC232.1) (L kC233.1)) (N (L kC234.1) (L kC235.1))) (N (N (L kC236.1) (L kC237.1)) (N (L kC238.1) (L kC239.1))))
private noncomputable def bSC15 : BankTree := N (N (N (N (L kC240.1) (L kC241.1)) (N (L kC242.1) (L kC243.1))) (N (N (L kC244.1) (L kC245.1)) (N (L kC246.1) (L kC247.1)))) (N (N (N (L kC248.1) (L kC249.1)) (N (L kC250.1) (L kC251.1))) (N (N (L kC252.1) (L kC253.1)) (N (L kC254.1) (L kC255.1))))
noncomputable def bankTreeC : BankTree := N (N (N (N (bSC0) (bSC1)) (N (bSC2) (bSC3))) (N (N (bSC4) (bSC5)) (N (bSC6) (bSC7)))) (N (N (N (bSC8) (bSC9)) (N (bSC10) (bSC11))) (N (N (bSC12) (bSC13)) (N (bSC14) (bSC15))))

private theorem bSC0_ok : BankOK bankPackC 4 0 bSC0 := O (O (O (O (J kC0.2) (J kC1.2)) (O (J kC2.2) (J kC3.2))) (O (O (J kC4.2) (J kC5.2)) (O (J kC6.2) (J kC7.2)))) (O (O (O (J kC8.2) (J kC9.2)) (O (J kC10.2) (J kC11.2))) (O (O (J kC12.2) (J kC13.2)) (O (J kC14.2) (J kC15.2))))
private theorem bSC1_ok : BankOK bankPackC 4 16 bSC1 := O (O (O (O (J kC16.2) (J kC17.2)) (O (J kC18.2) (J kC19.2))) (O (O (J kC20.2) (J kC21.2)) (O (J kC22.2) (J kC23.2)))) (O (O (O (J kC24.2) (J kC25.2)) (O (J kC26.2) (J kC27.2))) (O (O (J kC28.2) (J kC29.2)) (O (J kC30.2) (J kC31.2))))
private theorem bSC2_ok : BankOK bankPackC 4 32 bSC2 := O (O (O (O (J kC32.2) (J kC33.2)) (O (J kC34.2) (J kC35.2))) (O (O (J kC36.2) (J kC37.2)) (O (J kC38.2) (J kC39.2)))) (O (O (O (J kC40.2) (J kC41.2)) (O (J kC42.2) (J kC43.2))) (O (O (J kC44.2) (J kC45.2)) (O (J kC46.2) (J kC47.2))))
private theorem bSC3_ok : BankOK bankPackC 4 48 bSC3 := O (O (O (O (J kC48.2) (J kC49.2)) (O (J kC50.2) (J kC51.2))) (O (O (J kC52.2) (J kC53.2)) (O (J kC54.2) (J kC55.2)))) (O (O (O (J kC56.2) (J kC57.2)) (O (J kC58.2) (J kC59.2))) (O (O (J kC60.2) (J kC61.2)) (O (J kC62.2) (J kC63.2))))
private theorem bSC4_ok : BankOK bankPackC 4 64 bSC4 := O (O (O (O (J kC64.2) (J kC65.2)) (O (J kC66.2) (J kC67.2))) (O (O (J kC68.2) (J kC69.2)) (O (J kC70.2) (J kC71.2)))) (O (O (O (J kC72.2) (J kC73.2)) (O (J kC74.2) (J kC75.2))) (O (O (J kC76.2) (J kC77.2)) (O (J kC78.2) (J kC79.2))))
private theorem bSC5_ok : BankOK bankPackC 4 80 bSC5 := O (O (O (O (J kC80.2) (J kC81.2)) (O (J kC82.2) (J kC83.2))) (O (O (J kC84.2) (J kC85.2)) (O (J kC86.2) (J kC87.2)))) (O (O (O (J kC88.2) (J kC89.2)) (O (J kC90.2) (J kC91.2))) (O (O (J kC92.2) (J kC93.2)) (O (J kC94.2) (J kC95.2))))
private theorem bSC6_ok : BankOK bankPackC 4 96 bSC6 := O (O (O (O (J kC96.2) (J kC97.2)) (O (J kC98.2) (J kC99.2))) (O (O (J kC100.2) (J kC101.2)) (O (J kC102.2) (J kC103.2)))) (O (O (O (J kC104.2) (J kC105.2)) (O (J kC106.2) (J kC107.2))) (O (O (J kC108.2) (J kC109.2)) (O (J kC110.2) (J kC111.2))))
private theorem bSC7_ok : BankOK bankPackC 4 112 bSC7 := O (O (O (O (J kC112.2) (J kC113.2)) (O (J kC114.2) (J kC115.2))) (O (O (J kC116.2) (J kC117.2)) (O (J kC118.2) (J kC119.2)))) (O (O (O (J kC120.2) (J kC121.2)) (O (J kC122.2) (J kC123.2))) (O (O (J kC124.2) (J kC125.2)) (O (J kC126.2) (J kC127.2))))
private theorem bSC8_ok : BankOK bankPackC 4 128 bSC8 := O (O (O (O (J kC128.2) (J kC129.2)) (O (J kC130.2) (J kC131.2))) (O (O (J kC132.2) (J kC133.2)) (O (J kC134.2) (J kC135.2)))) (O (O (O (J kC136.2) (J kC137.2)) (O (J kC138.2) (J kC139.2))) (O (O (J kC140.2) (J kC141.2)) (O (J kC142.2) (J kC143.2))))
private theorem bSC9_ok : BankOK bankPackC 4 144 bSC9 := O (O (O (O (J kC144.2) (J kC145.2)) (O (J kC146.2) (J kC147.2))) (O (O (J kC148.2) (J kC149.2)) (O (J kC150.2) (J kC151.2)))) (O (O (O (J kC152.2) (J kC153.2)) (O (J kC154.2) (J kC155.2))) (O (O (J kC156.2) (J kC157.2)) (O (J kC158.2) (J kC159.2))))
private theorem bSC10_ok : BankOK bankPackC 4 160 bSC10 := O (O (O (O (J kC160.2) (J kC161.2)) (O (J kC162.2) (J kC163.2))) (O (O (J kC164.2) (J kC165.2)) (O (J kC166.2) (J kC167.2)))) (O (O (O (J kC168.2) (J kC169.2)) (O (J kC170.2) (J kC171.2))) (O (O (J kC172.2) (J kC173.2)) (O (J kC174.2) (J kC175.2))))
private theorem bSC11_ok : BankOK bankPackC 4 176 bSC11 := O (O (O (O (J kC176.2) (J kC177.2)) (O (J kC178.2) (J kC179.2))) (O (O (J kC180.2) (J kC181.2)) (O (J kC182.2) (J kC183.2)))) (O (O (O (J kC184.2) (J kC185.2)) (O (J kC186.2) (J kC187.2))) (O (O (J kC188.2) (J kC189.2)) (O (J kC190.2) (J kC191.2))))
private theorem bSC12_ok : BankOK bankPackC 4 192 bSC12 := O (O (O (O (J kC192.2) (J kC193.2)) (O (J kC194.2) (J kC195.2))) (O (O (J kC196.2) (J kC197.2)) (O (J kC198.2) (J kC199.2)))) (O (O (O (J kC200.2) (J kC201.2)) (O (J kC202.2) (J kC203.2))) (O (O (J kC204.2) (J kC205.2)) (O (J kC206.2) (J kC207.2))))
private theorem bSC13_ok : BankOK bankPackC 4 208 bSC13 := O (O (O (O (J kC208.2) (J kC209.2)) (O (J kC210.2) (J kC211.2))) (O (O (J kC212.2) (J kC213.2)) (O (J kC214.2) (J kC215.2)))) (O (O (O (J kC216.2) (J kC217.2)) (O (J kC218.2) (J kC219.2))) (O (O (J kC220.2) (J kC221.2)) (O (J kC222.2) (J kC223.2))))
private theorem bSC14_ok : BankOK bankPackC 4 224 bSC14 := O (O (O (O (J kC224.2) (J kC225.2)) (O (J kC226.2) (J kC227.2))) (O (O (J kC228.2) (J kC229.2)) (O (J kC230.2) (J kC231.2)))) (O (O (O (J kC232.2) (J kC233.2)) (O (J kC234.2) (J kC235.2))) (O (O (J kC236.2) (J kC237.2)) (O (J kC238.2) (J kC239.2))))
private theorem bSC15_ok : BankOK bankPackC 4 240 bSC15 := O (O (O (O (J kC240.2) (J kC241.2)) (O (J kC242.2) (J kC243.2))) (O (O (J kC244.2) (J kC245.2)) (O (J kC246.2) (J kC247.2)))) (O (O (O (J kC248.2) (J kC249.2)) (O (J kC250.2) (J kC251.2))) (O (O (J kC252.2) (J kC253.2)) (O (J kC254.2) (J kC255.2))))
theorem bankTreeC_ok_struct : BankOK bankPackC dBank 0 bankTreeC := O (O (O (O (bSC0_ok) (bSC1_ok)) (O (bSC2_ok) (bSC3_ok))) (O (O (bSC4_ok) (bSC5_ok)) (O (bSC6_ok) (bSC7_ok)))) (O (O (O (bSC8_ok) (bSC9_ok)) (O (bSC10_ok) (bSC11_ok))) (O (O (bSC12_ok) (bSC13_ok)) (O (bSC14_ok) (bSC15_ok))))

noncomputable def expRowC (u : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (assembleExpTree u dBank 0 bankTreeC) (Nat.mul 24 o0))
    (Nat.sub (Nat.shiftLeft 1 (Nat.mul 24 n1)) 1)

theorem expRowC_eq_packed (u q off r : ℕ) (hu : u < unitSlotsC.length)
    (hslot : unitSlotsC.getD u 0 = off + r) (hr : r < q)
    (hval : ∀ s sz, slotVal qsC s sz (off + r) = cellCount q s sz r) :
    expRowC u = packed 24 n1 (fun i => count q B0 logBin 1 r (origin + i)) := by
  unfold expRowC
  rw [expRow_eq_slotAt_gen bankTreeC_ok_struct bankPackC_extractRow slotAtC_lt u hu, hslot]
  apply same_pack; intro i hi
  have hrlt : off + r < qsC.sum := by
    have hall : unitSlotsC.all (fun s => decide (s < qsC.sum)) = true := by decide
    have hmem : unitSlotsC.getD u 0 ∈ unitSlotsC := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]; exact List.getElem_mem hu
    rw [← hslot]; simpa using List.all_eq_true.mp hall _ hmem
  unfold slotAtC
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
end A27AHist17

namespace A27AMod64.Q64
open A27AHist17
abbrev E_64 (u : ℕ) := { x : ℕ // x = expRowC u }
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er0 : E_64 0 := by refine ⟨?v, haveI _x : ?v = expRowC 0 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er1 : E_64 2 := by refine ⟨?v, haveI _x : ?v = expRowC 2 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er2 : E_64 12 := by refine ⟨?v, haveI _x : ?v = expRowC 12 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er3 : E_64 30 := by refine ⟨?v, haveI _x : ?v = expRowC 30 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er4 : E_64 24 := by refine ⟨?v, haveI _x : ?v = expRowC 24 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er5 : E_64 26 := by refine ⟨?v, haveI _x : ?v = expRowC 26 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er6 : E_64 4 := by refine ⟨?v, haveI _x : ?v = expRowC 4 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er7 : E_64 22 := by refine ⟨?v, haveI _x : ?v = expRowC 22 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er8 : E_64 16 := by refine ⟨?v, haveI _x : ?v = expRowC 16 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er9 : E_64 18 := by refine ⟨?v, haveI _x : ?v = expRowC 18 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er10 : E_64 28 := by refine ⟨?v, haveI _x : ?v = expRowC 28 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er11 : E_64 14 := by refine ⟨?v, haveI _x : ?v = expRowC 14 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er12 : E_64 8 := by refine ⟨?v, haveI _x : ?v = expRowC 8 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er13 : E_64 10 := by refine ⟨?v, haveI _x : ?v = expRowC 10 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er14 : E_64 20 := by refine ⟨?v, haveI _x : ?v = expRowC 20 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er15 : E_64 6 := by refine ⟨?v, haveI _x : ?v = expRowC 6 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er16 : E_64 31 := by refine ⟨?v, haveI _x : ?v = expRowC 31 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er17 : E_64 29 := by refine ⟨?v, haveI _x : ?v = expRowC 29 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er18 : E_64 19 := by refine ⟨?v, haveI _x : ?v = expRowC 19 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er19 : E_64 1 := by refine ⟨?v, haveI _x : ?v = expRowC 1 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er20 : E_64 7 := by refine ⟨?v, haveI _x : ?v = expRowC 7 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er21 : E_64 5 := by refine ⟨?v, haveI _x : ?v = expRowC 5 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er22 : E_64 27 := by refine ⟨?v, haveI _x : ?v = expRowC 27 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er23 : E_64 9 := by refine ⟨?v, haveI _x : ?v = expRowC 9 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er24 : E_64 15 := by refine ⟨?v, haveI _x : ?v = expRowC 15 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er25 : E_64 13 := by refine ⟨?v, haveI _x : ?v = expRowC 13 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er26 : E_64 3 := by refine ⟨?v, haveI _x : ?v = expRowC 3 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er27 : E_64 17 := by refine ⟨?v, haveI _x : ?v = expRowC 17 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er28 : E_64 23 := by refine ⟨?v, haveI _x : ?v = expRowC 23 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er29 : E_64 21 := by refine ⟨?v, haveI _x : ?v = expRowC 21 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er30 : E_64 11 := by refine ⟨?v, haveI _x : ?v = expRowC 11 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er31 : E_64 25 := by refine ⟨?v, haveI _x : ?v = expRowC 25 := (by conv => rhs; whnf); ?_⟩; decide +kernel
end A27AMod64.Q64
