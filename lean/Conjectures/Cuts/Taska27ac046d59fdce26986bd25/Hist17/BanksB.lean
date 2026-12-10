import Mathlib
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Hist17.Base

namespace A27AHist17
open Finset A27AWords A27ALanes A27ACompact A27ACompare A27AStride4 A27AFourier A27ABinTransfer A27ACountPoly
open A27AHistSwap A27AHistTile A27AEdgeTable A27AShortBridge A27ACenter A27AScale17Edges

noncomputable section

def qsB : List ℕ := [56, 72, 84]
def unitSlotsB : List ℕ := [1, 3, 5, 9, 11, 13, 15, 17, 19, 23, 25, 27, 29, 31, 33, 37, 39, 41, 43, 45, 47, 51, 53, 55, 57, 61, 63, 67, 69, 73, 75, 79, 81, 85, 87, 91, 93, 97, 99, 103, 105, 109, 111, 115, 117, 121, 123, 127, 129, 133, 139, 141, 145, 147, 151, 153, 157, 159, 165, 169, 171, 175, 181, 183, 187, 189, 193, 195, 199, 201, 207, 211]

theorem slotVal_q56 (s sz r : ℕ) (hr : r < 56) : slotVal qsB s sz (0 + r) = cellCount 56 s sz r :=
  slotVal_of_head [] [72, 84] 56 s sz r hr
theorem slotVal_q72 (s sz r : ℕ) (hr : r < 72) : slotVal qsB s sz (56 + r) = cellCount 72 s sz r :=
  slotVal_of_head [56] [84] 72 s sz r hr
theorem slotVal_q84 (s sz r : ℕ) (hr : r < 84) : slotVal qsB s sz (128 + r) = cellCount 84 s sz r :=
  slotVal_of_head [56, 72] [] 84 s sz r hr

def r0B (s z : ℕ) : ℕ :=
  Bool.casesOn (Nat.beq z 0)
    (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 56))) 726838724295606890549323807888004534353641360687318060281490199180639288113397923326191050713763565560762521606266177933534601628614655) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 72))) 247330401473104534060502521019647190035131349101211839914063056092897225106531867170316401061243044989597671426016139339351365034306751209967546155101893167916606772148699135) (Nat.shiftLeft (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 84))) 19595533242629369747791401605606558418088927130487463844933662202465281465266200982457647235235528838735010358900495684567911298014908298340170885513171109743249504533143507682501017145381579984990109695) 576)) 448)) 0

theorem r0B_eq (s z : ℕ) : r0B s z = foldList qsB s z := by
  cases hbz : Nat.beq z 0 with
  | true =>
    have hz : z = 0 := Nat.eq_of_beq_eq_true hbz
    subst hz; unfold r0B; rw [hbz, foldList_zero]
  | false =>
    unfold r0B; rw [hbz]
    have hm0 : (726838724295606890549323807888004534353641360687318060281490199180639288113397923326191050713763565560762521606266177933534601628614655 : ℕ) = Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 56)) 1 := by decide
    have hm1 : (247330401473104534060502521019647190035131349101211839914063056092897225106531867170316401061243044989597671426016139339351365034306751209967546155101893167916606772148699135 : ℕ) = Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 72)) 1 := by decide
    have hm2 : (19595533242629369747791401605606558418088927130487463844933662202465281465266200982457647235235528838735010358900495684567911298014908298340170885513171109743249504533143507682501017145381579984990109695 : ℕ) = Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 84)) 1 := by decide
    have hsh0 : (448 : ℕ) = Nat.mul 8 56 := by decide
    have hsh1 : (576 : ℕ) = Nat.mul 8 72 := by decide
    have hz : Nat.shiftLeft 0 (Nat.mul 8 84) = 0 := Nat.zero_shiftLeft _
    have hadd0 : ∀ a : ℕ, Nat.add a 0 = a := Nat.add_zero
    dsimp only [foldList, foldCell, qsB]
    rw [hm0, hm1, hm2, hsh0, hsh1, hz, hadd0]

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
def kB0 : PB 1724 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB1 : PB 1756 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB2 : PB 1788 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB3 : PB 1820 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB4 : PB 1852 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB5 : PB 1884 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB6 : PB 1916 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB7 : PB 1948 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB8 : PB 1980 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB9 : PB 2012 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB10 : PB 2044 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB11 : PB 2076 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB12 : PB 2108 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB13 : PB 2140 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB14 : PB 2172 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB15 : PB 2204 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB16 : PB 2236 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB17 : PB 2268 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB18 : PB 2300 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB19 : PB 2332 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB20 : PB 2364 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB21 : PB 2396 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB22 : PB 2428 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB23 : PB 2460 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB24 : PB 2492 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB25 : PB 2524 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB26 : PB 2556 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB27 : PB 2588 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB28 : PB 2620 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB29 : PB 2652 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB30 : PB 2684 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB31 : PB 2716 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB32 : PB 2748 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB33 : PB 2780 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB34 : PB 2812 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB35 : PB 2844 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB36 : PB 2876 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB37 : PB 2908 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB38 : PB 2940 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB39 : PB 2972 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB40 : PB 3004 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB41 : PB 3036 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB42 : PB 3068 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB43 : PB 3100 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB44 : PB 3132 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB45 : PB 3164 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB46 : PB 3196 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB47 : PB 3228 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB48 : PB 3260 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB49 : PB 3292 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB50 : PB 3324 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB51 : PB 3356 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB52 : PB 3388 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB53 : PB 3420 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB54 : PB 3452 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB55 : PB 3484 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB56 : PB 3516 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB57 : PB 3548 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB58 : PB 3580 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB59 : PB 3612 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB60 : PB 3644 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB61 : PB 3676 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB62 : PB 3708 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB63 : PB 3740 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB64 : PB 3772 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB65 : PB 3804 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB66 : PB 3836 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB67 : PB 3868 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB68 : PB 3900 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB69 : PB 3932 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB70 : PB 3964 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB71 : PB 3996 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB72 : PB 4028 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB73 : PB 4060 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB74 : PB 4092 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB75 : PB 4124 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB76 : PB 4156 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB77 : PB 4188 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB78 : PB 4220 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB79 : PB 4252 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB80 : PB 4284 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB81 : PB 4316 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB82 : PB 4348 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB83 : PB 4380 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB84 : PB 4412 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB85 : PB 4444 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB86 : PB 4476 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB87 : PB 4508 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB88 : PB 4540 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB89 : PB 4572 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB90 : PB 4604 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB91 : PB 4636 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB92 : PB 4668 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB93 : PB 4700 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB94 : PB 4732 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB95 : PB 4764 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB96 : PB 4796 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB97 : PB 4828 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB98 : PB 4860 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB99 : PB 4892 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB100 : PB 4924 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB101 : PB 4956 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB102 : PB 4988 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB103 : PB 5020 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB104 : PB 5052 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB105 : PB 5084 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB106 : PB 5116 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB107 : PB 5148 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB108 : PB 5180 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB109 : PB 5212 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB110 : PB 5244 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB111 : PB 5276 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB112 : PB 5308 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB113 : PB 5340 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB114 : PB 5372 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB115 : PB 5404 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB116 : PB 5436 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB117 : PB 5468 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB118 : PB 5500 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB119 : PB 5532 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB120 : PB 5564 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB121 : PB 5596 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB122 : PB 5628 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB123 : PB 5660 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB124 : PB 5692 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB125 : PB 5724 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB126 : PB 5756 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB127 : PB 5788 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB128 : PB 5820 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB129 : PB 5852 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB130 : PB 5884 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB131 : PB 5916 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB132 : PB 5948 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB133 : PB 5980 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB134 : PB 6012 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB135 : PB 6044 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB136 : PB 6076 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB137 : PB 6108 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB138 : PB 6140 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB139 : PB 6172 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB140 : PB 6204 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB141 : PB 6236 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB142 : PB 6268 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB143 : PB 6300 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB144 : PB 6332 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB145 : PB 6364 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB146 : PB 6396 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB147 : PB 6428 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB148 : PB 6460 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB149 : PB 6492 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB150 : PB 6524 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB151 : PB 6556 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB152 : PB 6588 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB153 : PB 6620 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB154 : PB 6652 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB155 : PB 6684 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB156 : PB 6716 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB157 : PB 6748 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB158 : PB 6780 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB159 : PB 6812 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB160 : PB 6844 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB161 : PB 6876 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB162 : PB 6908 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB163 : PB 6940 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB164 : PB 6972 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB165 : PB 7004 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB166 : PB 7036 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB167 : PB 7068 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB168 : PB 7100 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB169 : PB 7132 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB170 : PB 7164 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB171 : PB 7196 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB172 : PB 7228 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB173 : PB 7260 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB174 : PB 7292 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB175 : PB 7324 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB176 : PB 7356 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB177 : PB 7388 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB178 : PB 7420 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB179 : PB 7452 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB180 : PB 7484 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB181 : PB 7516 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB182 : PB 7548 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB183 : PB 7580 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB184 : PB 7612 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB185 : PB 7644 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB186 : PB 7676 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB187 : PB 7708 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB188 : PB 7740 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB189 : PB 7772 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB190 : PB 7804 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB191 : PB 7836 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB192 : PB 7868 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB193 : PB 7900 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB194 : PB 7932 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB195 : PB 7964 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB196 : PB 7996 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB197 : PB 8028 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB198 : PB 8060 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB199 : PB 8092 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB200 : PB 8124 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB201 : PB 8156 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB202 : PB 8188 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB203 : PB 8220 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB204 : PB 8252 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB205 : PB 8284 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB206 : PB 8316 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB207 : PB 8348 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB208 : PB 8380 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB209 : PB 8412 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB210 : PB 8444 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB211 : PB 8476 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB212 : PB 8508 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB213 : PB 8540 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB214 : PB 8572 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB215 : PB 8604 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB216 : PB 8636 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB217 : PB 8668 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB218 : PB 8700 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB219 : PB 8732 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB220 : PB 8764 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB221 : PB 8796 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB222 : PB 8828 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB223 : PB 8860 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB224 : PB 8892 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB225 : PB 8924 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB226 : PB 8956 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB227 : PB 8988 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB228 : PB 9020 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB229 : PB 9052 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB230 : PB 9084 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB231 : PB 9116 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB232 : PB 9148 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB233 : PB 9180 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB234 : PB 9212 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB235 : PB 9244 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB236 : PB 9276 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB237 : PB 9308 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB238 : PB 9340 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB239 : PB 9372 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB240 : PB 9404 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB241 : PB 9436 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB242 : PB 9468 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB243 : PB 9500 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB244 : PB 9532 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB245 : PB 9564 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB246 : PB 9596 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB247 : PB 9628 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB248 : PB 9660 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB249 : PB 9692 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB250 : PB 9724 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB251 : PB 9756 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB252 : PB 9788 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB253 : PB 9820 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB254 : PB 9852 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB255 : PB 9884 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf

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
end A27AHist17

namespace A27AMod7284.Q72
open A27AHist17
abbrev E_72 (u : ℕ) := { x : ℕ // x = expRowB u }
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er0 : E_72 24 := by refine ⟨?v, haveI _x : ?v = expRowB 24 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er1 : E_72 40 := by refine ⟨?v, haveI _x : ?v = expRowB 40 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er2 : E_72 32 := by refine ⟨?v, haveI _x : ?v = expRowB 32 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er3 : E_72 29 := by refine ⟨?v, haveI _x : ?v = expRowB 29 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er4 : E_72 37 := by refine ⟨?v, haveI _x : ?v = expRowB 37 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er5 : E_72 45 := by refine ⟨?v, haveI _x : ?v = expRowB 45 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er6 : E_72 36 := by refine ⟨?v, haveI _x : ?v = expRowB 36 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er7 : E_72 28 := by refine ⟨?v, haveI _x : ?v = expRowB 28 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er8 : E_72 44 := by refine ⟨?v, haveI _x : ?v = expRowB 44 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er9 : E_72 41 := by refine ⟨?v, haveI _x : ?v = expRowB 41 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er10 : E_72 25 := by refine ⟨?v, haveI _x : ?v = expRowB 25 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er11 : E_72 33 := by refine ⟨?v, haveI _x : ?v = expRowB 33 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er12 : E_72 42 := by refine ⟨?v, haveI _x : ?v = expRowB 42 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er13 : E_72 34 := by refine ⟨?v, haveI _x : ?v = expRowB 34 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er14 : E_72 26 := by refine ⟨?v, haveI _x : ?v = expRowB 26 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er15 : E_72 47 := by refine ⟨?v, haveI _x : ?v = expRowB 47 := (by conv => rhs; whnf); ?_⟩; decide +kernel
end A27AMod7284.Q72
