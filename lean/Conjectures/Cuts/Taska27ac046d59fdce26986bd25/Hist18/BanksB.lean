import Mathlib
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Hist18.Base

namespace A27AHist18
open Finset A27AWords A27ALanes A27ACompact A27ACompare A27AStride4 A27AFourier A27ABinTransfer A27ACountPoly
open A27AHistSwap A27AHistTile A27AEdgeTable A27AShortBridge A27ACenter A27AScale18Edges

noncomputable section

def qsB : List ℕ := [28, 36, 60]
def unitSlotsB : List ℕ := [1, 3, 5, 9, 11, 13, 15, 17, 19, 23, 25, 27, 29, 33, 35, 39, 41, 45, 47, 51, 53, 57, 59, 63, 65, 71, 75, 77, 81, 83, 87, 93, 95, 101, 105, 107, 111, 113, 117, 123]

theorem slotVal_q28 (s sz r : ℕ) (hr : r < 28) : slotVal qsB s sz (0 + r) = cellCount 28 s sz r :=
  slotVal_of_head [] [36, 60] 28 s sz r hr
theorem slotVal_q36 (s sz r : ℕ) (hr : r < 36) : slotVal qsB s sz (28 + r) = cellCount 36 s sz r :=
  slotVal_of_head [28] [60] 36 s sz r hr
theorem slotVal_q60 (s sz r : ℕ) (hr : r < 60) : slotVal qsB s sz (64 + r) = cellCount 60 s sz r :=
  slotVal_of_head [28, 36] [] 60 s sz r hr

def r0B (s z : ℕ) : ℕ :=
  Bool.casesOn (Nat.beq z 0)
    (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 28))) 26959946667150639794667015087019630673637144422540572481103610249215) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 36))) 497323236409786642155382248146820840100456150797347717440463976893159497012533375533055) (Nat.shiftLeft (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 60))) 3121748550315992231381597229793166305748598142664971150859156959625371738819765620120306103063491971159826931121406622895447975679288285306290175) 288)) 224)) 0

theorem r0B_eq (s z : ℕ) : r0B s z = foldList qsB s z := by
  cases hbz : Nat.beq z 0 with
  | true =>
    have hz : z = 0 := Nat.eq_of_beq_eq_true hbz
    subst hz; unfold r0B; rw [hbz, foldList_zero]
  | false =>
    unfold r0B; rw [hbz]
    have hm0 : (26959946667150639794667015087019630673637144422540572481103610249215 : ℕ) = Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 28)) 1 := by decide
    have hm1 : (497323236409786642155382248146820840100456150797347717440463976893159497012533375533055 : ℕ) = Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 36)) 1 := by decide
    have hm2 : (3121748550315992231381597229793166305748598142664971150859156959625371738819765620120306103063491971159826931121406622895447975679288285306290175 : ℕ) = Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 60)) 1 := by decide
    have hsh0 : (224 : ℕ) = Nat.mul 8 28 := by decide
    have hsh1 : (288 : ℕ) = Nat.mul 8 36 := by decide
    have hz : Nat.shiftLeft 0 (Nat.mul 8 60) = 0 := Nat.zero_shiftLeft _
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
def kB0 : PB 3448 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB1 : PB 3480 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB2 : PB 3512 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB3 : PB 3544 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB4 : PB 3576 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB5 : PB 3608 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB6 : PB 3640 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB7 : PB 3672 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB8 : PB 3704 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB9 : PB 3736 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB10 : PB 3768 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB11 : PB 3800 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB12 : PB 3832 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB13 : PB 3864 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB14 : PB 3896 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB15 : PB 3928 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB16 : PB 3960 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB17 : PB 3992 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB18 : PB 4024 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB19 : PB 4056 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB20 : PB 4088 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB21 : PB 4120 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB22 : PB 4152 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB23 : PB 4184 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB24 : PB 4216 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB25 : PB 4248 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB26 : PB 4280 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB27 : PB 4312 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB28 : PB 4344 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB29 : PB 4376 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB30 : PB 4408 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB31 : PB 4440 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB32 : PB 4472 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB33 : PB 4504 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB34 : PB 4536 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB35 : PB 4568 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB36 : PB 4600 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB37 : PB 4632 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB38 : PB 4664 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB39 : PB 4696 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB40 : PB 4728 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB41 : PB 4760 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB42 : PB 4792 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB43 : PB 4824 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB44 : PB 4856 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB45 : PB 4888 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB46 : PB 4920 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB47 : PB 4952 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB48 : PB 4984 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB49 : PB 5016 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB50 : PB 5048 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB51 : PB 5080 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB52 : PB 5112 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB53 : PB 5144 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB54 : PB 5176 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB55 : PB 5208 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB56 : PB 5240 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB57 : PB 5272 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB58 : PB 5304 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB59 : PB 5336 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB60 : PB 5368 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB61 : PB 5400 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB62 : PB 5432 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB63 : PB 5464 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB64 : PB 5496 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB65 : PB 5528 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB66 : PB 5560 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB67 : PB 5592 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB68 : PB 5624 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB69 : PB 5656 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB70 : PB 5688 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB71 : PB 5720 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB72 : PB 5752 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB73 : PB 5784 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB74 : PB 5816 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB75 : PB 5848 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB76 : PB 5880 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB77 : PB 5912 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB78 : PB 5944 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB79 : PB 5976 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB80 : PB 6008 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB81 : PB 6040 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB82 : PB 6072 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB83 : PB 6104 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB84 : PB 6136 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB85 : PB 6168 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB86 : PB 6200 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB87 : PB 6232 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB88 : PB 6264 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB89 : PB 6296 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB90 : PB 6328 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB91 : PB 6360 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB92 : PB 6392 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB93 : PB 6424 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB94 : PB 6456 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB95 : PB 6488 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB96 : PB 6520 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB97 : PB 6552 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB98 : PB 6584 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB99 : PB 6616 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB100 : PB 6648 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB101 : PB 6680 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB102 : PB 6712 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB103 : PB 6744 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB104 : PB 6776 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB105 : PB 6808 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB106 : PB 6840 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB107 : PB 6872 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB108 : PB 6904 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB109 : PB 6936 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB110 : PB 6968 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB111 : PB 7000 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB112 : PB 7032 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB113 : PB 7064 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB114 : PB 7096 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB115 : PB 7128 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB116 : PB 7160 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB117 : PB 7192 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB118 : PB 7224 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB119 : PB 7256 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB120 : PB 7288 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB121 : PB 7320 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB122 : PB 7352 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB123 : PB 7384 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB124 : PB 7416 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB125 : PB 7448 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB126 : PB 7480 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB127 : PB 7512 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB128 : PB 7544 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB129 : PB 7576 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB130 : PB 7608 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB131 : PB 7640 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB132 : PB 7672 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB133 : PB 7704 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB134 : PB 7736 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB135 : PB 7768 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB136 : PB 7800 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB137 : PB 7832 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB138 : PB 7864 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB139 : PB 7896 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB140 : PB 7928 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB141 : PB 7960 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB142 : PB 7992 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB143 : PB 8024 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB144 : PB 8056 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB145 : PB 8088 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB146 : PB 8120 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB147 : PB 8152 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB148 : PB 8184 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB149 : PB 8216 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB150 : PB 8248 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB151 : PB 8280 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB152 : PB 8312 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB153 : PB 8344 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB154 : PB 8376 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB155 : PB 8408 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB156 : PB 8440 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB157 : PB 8472 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB158 : PB 8504 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB159 : PB 8536 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB160 : PB 8568 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB161 : PB 8600 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB162 : PB 8632 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB163 : PB 8664 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB164 : PB 8696 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB165 : PB 8728 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB166 : PB 8760 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB167 : PB 8792 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB168 : PB 8824 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB169 : PB 8856 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB170 : PB 8888 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB171 : PB 8920 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB172 : PB 8952 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB173 : PB 8984 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB174 : PB 9016 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB175 : PB 9048 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB176 : PB 9080 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB177 : PB 9112 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB178 : PB 9144 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB179 : PB 9176 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB180 : PB 9208 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB181 : PB 9240 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB182 : PB 9272 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB183 : PB 9304 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB184 : PB 9336 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB185 : PB 9368 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB186 : PB 9400 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB187 : PB 9432 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB188 : PB 9464 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB189 : PB 9496 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB190 : PB 9528 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB191 : PB 9560 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB192 : PB 9592 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB193 : PB 9624 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB194 : PB 9656 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB195 : PB 9688 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB196 : PB 9720 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB197 : PB 9752 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB198 : PB 9784 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB199 : PB 9816 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB200 : PB 9848 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB201 : PB 9880 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB202 : PB 9912 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB203 : PB 9944 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB204 : PB 9976 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB205 : PB 10008 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB206 : PB 10040 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB207 : PB 10072 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB208 : PB 10104 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB209 : PB 10136 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB210 : PB 10168 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB211 : PB 10200 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB212 : PB 10232 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB213 : PB 10264 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB214 : PB 10296 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB215 : PB 10328 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB216 : PB 10360 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB217 : PB 10392 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB218 : PB 10424 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB219 : PB 10456 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB220 : PB 10488 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB221 : PB 10520 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB222 : PB 10552 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB223 : PB 10584 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB224 : PB 10616 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB225 : PB 10648 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB226 : PB 10680 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB227 : PB 10712 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB228 : PB 10744 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB229 : PB 10776 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB230 : PB 10808 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB231 : PB 10840 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB232 : PB 10872 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB233 : PB 10904 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB234 : PB 10936 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB235 : PB 10968 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB236 : PB 11000 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB237 : PB 11032 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB238 : PB 11064 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB239 : PB 11096 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB240 : PB 11128 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB241 : PB 11160 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB242 : PB 11192 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB243 : PB 11224 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB244 : PB 11256 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB245 : PB 11288 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB246 : PB 11320 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB247 : PB 11352 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB248 : PB 11384 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB249 : PB 11416 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB250 : PB 11448 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB251 : PB 11480 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB252 : PB 11512 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB253 : PB 11544 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB254 : PB 11576 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB255 : PB 11608 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB256 : PB 11640 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB257 : PB 11672 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB258 : PB 11704 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB259 : PB 11736 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB260 : PB 11768 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB261 : PB 11800 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB262 : PB 11832 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB263 : PB 11864 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB264 : PB 11896 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB265 : PB 11928 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB266 : PB 11960 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB267 : PB 11992 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB268 : PB 12024 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB269 : PB 12056 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB270 : PB 12088 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB271 : PB 12120 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB272 : PB 12152 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB273 : PB 12184 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB274 : PB 12216 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB275 : PB 12248 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB276 : PB 12280 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB277 : PB 12312 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB278 : PB 12344 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB279 : PB 12376 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB280 : PB 12408 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB281 : PB 12440 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB282 : PB 12472 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB283 : PB 12504 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB284 : PB 12536 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB285 : PB 12568 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB286 : PB 12600 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB287 : PB 12632 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB288 : PB 12664 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB289 : PB 12696 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB290 : PB 12728 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB291 : PB 12760 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB292 : PB 12792 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB293 : PB 12824 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB294 : PB 12856 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB295 : PB 12888 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB296 : PB 12920 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB297 : PB 12952 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB298 : PB 12984 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB299 : PB 13016 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB300 : PB 13048 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB301 : PB 13080 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB302 : PB 13112 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB303 : PB 13144 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB304 : PB 13176 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB305 : PB 13208 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB306 : PB 13240 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB307 : PB 13272 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB308 : PB 13304 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB309 : PB 13336 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB310 : PB 13368 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB311 : PB 13400 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB312 : PB 13432 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB313 : PB 13464 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB314 : PB 13496 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB315 : PB 13528 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB316 : PB 13560 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB317 : PB 13592 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB318 : PB 13624 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB319 : PB 13656 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB320 : PB 13688 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB321 : PB 13720 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB322 : PB 13752 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB323 : PB 13784 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB324 : PB 13816 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB325 : PB 13848 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB326 : PB 13880 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB327 : PB 13912 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB328 : PB 13944 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB329 : PB 13976 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB330 : PB 14008 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB331 : PB 14040 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB332 : PB 14072 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB333 : PB 14104 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB334 : PB 14136 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB335 : PB 14168 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB336 : PB 14200 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB337 : PB 14232 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB338 : PB 14264 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB339 : PB 14296 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB340 : PB 14328 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB341 : PB 14360 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB342 : PB 14392 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB343 : PB 14424 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB344 : PB 14456 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB345 : PB 14488 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB346 : PB 14520 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB347 : PB 14552 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB348 : PB 14584 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB349 : PB 14616 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB350 : PB 14648 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB351 : PB 14680 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB352 : PB 14712 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB353 : PB 14744 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB354 : PB 14776 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB355 : PB 14808 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB356 : PB 14840 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB357 : PB 14872 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB358 : PB 14904 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB359 : PB 14936 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB360 : PB 14968 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB361 : PB 15000 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB362 : PB 15032 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB363 : PB 15064 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB364 : PB 15096 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB365 : PB 15128 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB366 : PB 15160 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB367 : PB 15192 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB368 : PB 15224 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB369 : PB 15256 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB370 : PB 15288 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB371 : PB 15320 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB372 : PB 15352 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB373 : PB 15384 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB374 : PB 15416 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB375 : PB 15448 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB376 : PB 15480 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB377 : PB 15512 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB378 : PB 15544 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB379 : PB 15576 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB380 : PB 15608 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB381 : PB 15640 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB382 : PB 15672 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB383 : PB 15704 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB384 : PB 15736 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB385 : PB 15768 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB386 : PB 15800 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB387 : PB 15832 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB388 : PB 15864 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB389 : PB 15896 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB390 : PB 15928 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB391 : PB 15960 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB392 : PB 15992 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB393 : PB 16024 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB394 : PB 16056 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB395 : PB 16088 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB396 : PB 16120 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB397 : PB 16152 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB398 : PB 16184 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB399 : PB 16216 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB400 : PB 16248 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB401 : PB 16280 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB402 : PB 16312 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB403 : PB 16344 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB404 : PB 16376 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB405 : PB 16408 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB406 : PB 16440 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB407 : PB 16472 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB408 : PB 16504 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB409 : PB 16536 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB410 : PB 16568 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB411 : PB 16600 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB412 : PB 16632 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB413 : PB 16664 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB414 : PB 16696 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB415 : PB 16728 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB416 : PB 16760 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB417 : PB 16792 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB418 : PB 16824 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB419 : PB 16856 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB420 : PB 16888 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB421 : PB 16920 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB422 : PB 16952 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB423 : PB 16984 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB424 : PB 17016 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB425 : PB 17048 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB426 : PB 17080 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB427 : PB 17112 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB428 : PB 17144 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB429 : PB 17176 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB430 : PB 17208 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB431 : PB 17240 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB432 : PB 17272 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB433 : PB 17304 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB434 : PB 17336 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB435 : PB 17368 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB436 : PB 17400 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB437 : PB 17432 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB438 : PB 17464 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB439 : PB 17496 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB440 : PB 17528 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB441 : PB 17560 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB442 : PB 17592 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB443 : PB 17624 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB444 : PB 17656 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB445 : PB 17688 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB446 : PB 17720 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB447 : PB 17752 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB448 : PB 17784 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB449 : PB 17816 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB450 : PB 17848 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB451 : PB 17880 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB452 : PB 17912 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB453 : PB 17944 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB454 : PB 17976 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB455 : PB 18008 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB456 : PB 18040 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB457 : PB 18072 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB458 : PB 18104 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB459 : PB 18136 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB460 : PB 18168 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB461 : PB 18200 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB462 : PB 18232 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB463 : PB 18264 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB464 : PB 18296 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB465 : PB 18328 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB466 : PB 18360 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB467 : PB 18392 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB468 : PB 18424 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB469 : PB 18456 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB470 : PB 18488 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB471 : PB 18520 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB472 : PB 18552 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB473 : PB 18584 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB474 : PB 18616 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB475 : PB 18648 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB476 : PB 18680 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB477 : PB 18712 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB478 : PB 18744 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB479 : PB 18776 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB480 : PB 18808 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB481 : PB 18840 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB482 : PB 18872 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB483 : PB 18904 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB484 : PB 18936 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB485 : PB 18968 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB486 : PB 19000 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB487 : PB 19032 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB488 : PB 19064 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB489 : PB 19096 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB490 : PB 19128 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB491 : PB 19160 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB492 : PB 19192 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB493 : PB 19224 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB494 : PB 19256 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB495 : PB 19288 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB496 : PB 19320 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB497 : PB 19352 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB498 : PB 19384 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB499 : PB 19416 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB500 : PB 19448 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB501 : PB 19480 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB502 : PB 19512 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB503 : PB 19544 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB504 : PB 19576 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB505 : PB 19608 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB506 : PB 19640 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB507 : PB 19672 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB508 : PB 19704 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB509 : PB 19736 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB510 : PB 19768 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kB511 : PB 19800 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf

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
private noncomputable def bSB16 : BankTree := N (N (N (N (L kB256.1) (L kB257.1)) (N (L kB258.1) (L kB259.1))) (N (N (L kB260.1) (L kB261.1)) (N (L kB262.1) (L kB263.1)))) (N (N (N (L kB264.1) (L kB265.1)) (N (L kB266.1) (L kB267.1))) (N (N (L kB268.1) (L kB269.1)) (N (L kB270.1) (L kB271.1))))
private noncomputable def bSB17 : BankTree := N (N (N (N (L kB272.1) (L kB273.1)) (N (L kB274.1) (L kB275.1))) (N (N (L kB276.1) (L kB277.1)) (N (L kB278.1) (L kB279.1)))) (N (N (N (L kB280.1) (L kB281.1)) (N (L kB282.1) (L kB283.1))) (N (N (L kB284.1) (L kB285.1)) (N (L kB286.1) (L kB287.1))))
private noncomputable def bSB18 : BankTree := N (N (N (N (L kB288.1) (L kB289.1)) (N (L kB290.1) (L kB291.1))) (N (N (L kB292.1) (L kB293.1)) (N (L kB294.1) (L kB295.1)))) (N (N (N (L kB296.1) (L kB297.1)) (N (L kB298.1) (L kB299.1))) (N (N (L kB300.1) (L kB301.1)) (N (L kB302.1) (L kB303.1))))
private noncomputable def bSB19 : BankTree := N (N (N (N (L kB304.1) (L kB305.1)) (N (L kB306.1) (L kB307.1))) (N (N (L kB308.1) (L kB309.1)) (N (L kB310.1) (L kB311.1)))) (N (N (N (L kB312.1) (L kB313.1)) (N (L kB314.1) (L kB315.1))) (N (N (L kB316.1) (L kB317.1)) (N (L kB318.1) (L kB319.1))))
private noncomputable def bSB20 : BankTree := N (N (N (N (L kB320.1) (L kB321.1)) (N (L kB322.1) (L kB323.1))) (N (N (L kB324.1) (L kB325.1)) (N (L kB326.1) (L kB327.1)))) (N (N (N (L kB328.1) (L kB329.1)) (N (L kB330.1) (L kB331.1))) (N (N (L kB332.1) (L kB333.1)) (N (L kB334.1) (L kB335.1))))
private noncomputable def bSB21 : BankTree := N (N (N (N (L kB336.1) (L kB337.1)) (N (L kB338.1) (L kB339.1))) (N (N (L kB340.1) (L kB341.1)) (N (L kB342.1) (L kB343.1)))) (N (N (N (L kB344.1) (L kB345.1)) (N (L kB346.1) (L kB347.1))) (N (N (L kB348.1) (L kB349.1)) (N (L kB350.1) (L kB351.1))))
private noncomputable def bSB22 : BankTree := N (N (N (N (L kB352.1) (L kB353.1)) (N (L kB354.1) (L kB355.1))) (N (N (L kB356.1) (L kB357.1)) (N (L kB358.1) (L kB359.1)))) (N (N (N (L kB360.1) (L kB361.1)) (N (L kB362.1) (L kB363.1))) (N (N (L kB364.1) (L kB365.1)) (N (L kB366.1) (L kB367.1))))
private noncomputable def bSB23 : BankTree := N (N (N (N (L kB368.1) (L kB369.1)) (N (L kB370.1) (L kB371.1))) (N (N (L kB372.1) (L kB373.1)) (N (L kB374.1) (L kB375.1)))) (N (N (N (L kB376.1) (L kB377.1)) (N (L kB378.1) (L kB379.1))) (N (N (L kB380.1) (L kB381.1)) (N (L kB382.1) (L kB383.1))))
private noncomputable def bSB24 : BankTree := N (N (N (N (L kB384.1) (L kB385.1)) (N (L kB386.1) (L kB387.1))) (N (N (L kB388.1) (L kB389.1)) (N (L kB390.1) (L kB391.1)))) (N (N (N (L kB392.1) (L kB393.1)) (N (L kB394.1) (L kB395.1))) (N (N (L kB396.1) (L kB397.1)) (N (L kB398.1) (L kB399.1))))
private noncomputable def bSB25 : BankTree := N (N (N (N (L kB400.1) (L kB401.1)) (N (L kB402.1) (L kB403.1))) (N (N (L kB404.1) (L kB405.1)) (N (L kB406.1) (L kB407.1)))) (N (N (N (L kB408.1) (L kB409.1)) (N (L kB410.1) (L kB411.1))) (N (N (L kB412.1) (L kB413.1)) (N (L kB414.1) (L kB415.1))))
private noncomputable def bSB26 : BankTree := N (N (N (N (L kB416.1) (L kB417.1)) (N (L kB418.1) (L kB419.1))) (N (N (L kB420.1) (L kB421.1)) (N (L kB422.1) (L kB423.1)))) (N (N (N (L kB424.1) (L kB425.1)) (N (L kB426.1) (L kB427.1))) (N (N (L kB428.1) (L kB429.1)) (N (L kB430.1) (L kB431.1))))
private noncomputable def bSB27 : BankTree := N (N (N (N (L kB432.1) (L kB433.1)) (N (L kB434.1) (L kB435.1))) (N (N (L kB436.1) (L kB437.1)) (N (L kB438.1) (L kB439.1)))) (N (N (N (L kB440.1) (L kB441.1)) (N (L kB442.1) (L kB443.1))) (N (N (L kB444.1) (L kB445.1)) (N (L kB446.1) (L kB447.1))))
private noncomputable def bSB28 : BankTree := N (N (N (N (L kB448.1) (L kB449.1)) (N (L kB450.1) (L kB451.1))) (N (N (L kB452.1) (L kB453.1)) (N (L kB454.1) (L kB455.1)))) (N (N (N (L kB456.1) (L kB457.1)) (N (L kB458.1) (L kB459.1))) (N (N (L kB460.1) (L kB461.1)) (N (L kB462.1) (L kB463.1))))
private noncomputable def bSB29 : BankTree := N (N (N (N (L kB464.1) (L kB465.1)) (N (L kB466.1) (L kB467.1))) (N (N (L kB468.1) (L kB469.1)) (N (L kB470.1) (L kB471.1)))) (N (N (N (L kB472.1) (L kB473.1)) (N (L kB474.1) (L kB475.1))) (N (N (L kB476.1) (L kB477.1)) (N (L kB478.1) (L kB479.1))))
private noncomputable def bSB30 : BankTree := N (N (N (N (L kB480.1) (L kB481.1)) (N (L kB482.1) (L kB483.1))) (N (N (L kB484.1) (L kB485.1)) (N (L kB486.1) (L kB487.1)))) (N (N (N (L kB488.1) (L kB489.1)) (N (L kB490.1) (L kB491.1))) (N (N (L kB492.1) (L kB493.1)) (N (L kB494.1) (L kB495.1))))
private noncomputable def bSB31 : BankTree := N (N (N (N (L kB496.1) (L kB497.1)) (N (L kB498.1) (L kB499.1))) (N (N (L kB500.1) (L kB501.1)) (N (L kB502.1) (L kB503.1)))) (N (N (N (L kB504.1) (L kB505.1)) (N (L kB506.1) (L kB507.1))) (N (N (L kB508.1) (L kB509.1)) (N (L kB510.1) (L kB511.1))))
private noncomputable def bMB0 : BankTree := N (N (N (N (bSB0) (bSB1)) (N (bSB2) (bSB3))) (N (N (bSB4) (bSB5)) (N (bSB6) (bSB7)))) (N (N (N (bSB8) (bSB9)) (N (bSB10) (bSB11))) (N (N (bSB12) (bSB13)) (N (bSB14) (bSB15))))
private noncomputable def bMB1 : BankTree := N (N (N (N (bSB16) (bSB17)) (N (bSB18) (bSB19))) (N (N (bSB20) (bSB21)) (N (bSB22) (bSB23)))) (N (N (N (bSB24) (bSB25)) (N (bSB26) (bSB27))) (N (N (bSB28) (bSB29)) (N (bSB30) (bSB31))))
noncomputable def bankTreeB : BankTree := N (bMB0) (bMB1)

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
private theorem bSB16_ok : BankOK bankPackB 4 256 bSB16 := O (O (O (O (J kB256.2) (J kB257.2)) (O (J kB258.2) (J kB259.2))) (O (O (J kB260.2) (J kB261.2)) (O (J kB262.2) (J kB263.2)))) (O (O (O (J kB264.2) (J kB265.2)) (O (J kB266.2) (J kB267.2))) (O (O (J kB268.2) (J kB269.2)) (O (J kB270.2) (J kB271.2))))
private theorem bSB17_ok : BankOK bankPackB 4 272 bSB17 := O (O (O (O (J kB272.2) (J kB273.2)) (O (J kB274.2) (J kB275.2))) (O (O (J kB276.2) (J kB277.2)) (O (J kB278.2) (J kB279.2)))) (O (O (O (J kB280.2) (J kB281.2)) (O (J kB282.2) (J kB283.2))) (O (O (J kB284.2) (J kB285.2)) (O (J kB286.2) (J kB287.2))))
private theorem bSB18_ok : BankOK bankPackB 4 288 bSB18 := O (O (O (O (J kB288.2) (J kB289.2)) (O (J kB290.2) (J kB291.2))) (O (O (J kB292.2) (J kB293.2)) (O (J kB294.2) (J kB295.2)))) (O (O (O (J kB296.2) (J kB297.2)) (O (J kB298.2) (J kB299.2))) (O (O (J kB300.2) (J kB301.2)) (O (J kB302.2) (J kB303.2))))
private theorem bSB19_ok : BankOK bankPackB 4 304 bSB19 := O (O (O (O (J kB304.2) (J kB305.2)) (O (J kB306.2) (J kB307.2))) (O (O (J kB308.2) (J kB309.2)) (O (J kB310.2) (J kB311.2)))) (O (O (O (J kB312.2) (J kB313.2)) (O (J kB314.2) (J kB315.2))) (O (O (J kB316.2) (J kB317.2)) (O (J kB318.2) (J kB319.2))))
private theorem bSB20_ok : BankOK bankPackB 4 320 bSB20 := O (O (O (O (J kB320.2) (J kB321.2)) (O (J kB322.2) (J kB323.2))) (O (O (J kB324.2) (J kB325.2)) (O (J kB326.2) (J kB327.2)))) (O (O (O (J kB328.2) (J kB329.2)) (O (J kB330.2) (J kB331.2))) (O (O (J kB332.2) (J kB333.2)) (O (J kB334.2) (J kB335.2))))
private theorem bSB21_ok : BankOK bankPackB 4 336 bSB21 := O (O (O (O (J kB336.2) (J kB337.2)) (O (J kB338.2) (J kB339.2))) (O (O (J kB340.2) (J kB341.2)) (O (J kB342.2) (J kB343.2)))) (O (O (O (J kB344.2) (J kB345.2)) (O (J kB346.2) (J kB347.2))) (O (O (J kB348.2) (J kB349.2)) (O (J kB350.2) (J kB351.2))))
private theorem bSB22_ok : BankOK bankPackB 4 352 bSB22 := O (O (O (O (J kB352.2) (J kB353.2)) (O (J kB354.2) (J kB355.2))) (O (O (J kB356.2) (J kB357.2)) (O (J kB358.2) (J kB359.2)))) (O (O (O (J kB360.2) (J kB361.2)) (O (J kB362.2) (J kB363.2))) (O (O (J kB364.2) (J kB365.2)) (O (J kB366.2) (J kB367.2))))
private theorem bSB23_ok : BankOK bankPackB 4 368 bSB23 := O (O (O (O (J kB368.2) (J kB369.2)) (O (J kB370.2) (J kB371.2))) (O (O (J kB372.2) (J kB373.2)) (O (J kB374.2) (J kB375.2)))) (O (O (O (J kB376.2) (J kB377.2)) (O (J kB378.2) (J kB379.2))) (O (O (J kB380.2) (J kB381.2)) (O (J kB382.2) (J kB383.2))))
private theorem bSB24_ok : BankOK bankPackB 4 384 bSB24 := O (O (O (O (J kB384.2) (J kB385.2)) (O (J kB386.2) (J kB387.2))) (O (O (J kB388.2) (J kB389.2)) (O (J kB390.2) (J kB391.2)))) (O (O (O (J kB392.2) (J kB393.2)) (O (J kB394.2) (J kB395.2))) (O (O (J kB396.2) (J kB397.2)) (O (J kB398.2) (J kB399.2))))
private theorem bSB25_ok : BankOK bankPackB 4 400 bSB25 := O (O (O (O (J kB400.2) (J kB401.2)) (O (J kB402.2) (J kB403.2))) (O (O (J kB404.2) (J kB405.2)) (O (J kB406.2) (J kB407.2)))) (O (O (O (J kB408.2) (J kB409.2)) (O (J kB410.2) (J kB411.2))) (O (O (J kB412.2) (J kB413.2)) (O (J kB414.2) (J kB415.2))))
private theorem bSB26_ok : BankOK bankPackB 4 416 bSB26 := O (O (O (O (J kB416.2) (J kB417.2)) (O (J kB418.2) (J kB419.2))) (O (O (J kB420.2) (J kB421.2)) (O (J kB422.2) (J kB423.2)))) (O (O (O (J kB424.2) (J kB425.2)) (O (J kB426.2) (J kB427.2))) (O (O (J kB428.2) (J kB429.2)) (O (J kB430.2) (J kB431.2))))
private theorem bSB27_ok : BankOK bankPackB 4 432 bSB27 := O (O (O (O (J kB432.2) (J kB433.2)) (O (J kB434.2) (J kB435.2))) (O (O (J kB436.2) (J kB437.2)) (O (J kB438.2) (J kB439.2)))) (O (O (O (J kB440.2) (J kB441.2)) (O (J kB442.2) (J kB443.2))) (O (O (J kB444.2) (J kB445.2)) (O (J kB446.2) (J kB447.2))))
private theorem bSB28_ok : BankOK bankPackB 4 448 bSB28 := O (O (O (O (J kB448.2) (J kB449.2)) (O (J kB450.2) (J kB451.2))) (O (O (J kB452.2) (J kB453.2)) (O (J kB454.2) (J kB455.2)))) (O (O (O (J kB456.2) (J kB457.2)) (O (J kB458.2) (J kB459.2))) (O (O (J kB460.2) (J kB461.2)) (O (J kB462.2) (J kB463.2))))
private theorem bSB29_ok : BankOK bankPackB 4 464 bSB29 := O (O (O (O (J kB464.2) (J kB465.2)) (O (J kB466.2) (J kB467.2))) (O (O (J kB468.2) (J kB469.2)) (O (J kB470.2) (J kB471.2)))) (O (O (O (J kB472.2) (J kB473.2)) (O (J kB474.2) (J kB475.2))) (O (O (J kB476.2) (J kB477.2)) (O (J kB478.2) (J kB479.2))))
private theorem bSB30_ok : BankOK bankPackB 4 480 bSB30 := O (O (O (O (J kB480.2) (J kB481.2)) (O (J kB482.2) (J kB483.2))) (O (O (J kB484.2) (J kB485.2)) (O (J kB486.2) (J kB487.2)))) (O (O (O (J kB488.2) (J kB489.2)) (O (J kB490.2) (J kB491.2))) (O (O (J kB492.2) (J kB493.2)) (O (J kB494.2) (J kB495.2))))
private theorem bSB31_ok : BankOK bankPackB 4 496 bSB31 := O (O (O (O (J kB496.2) (J kB497.2)) (O (J kB498.2) (J kB499.2))) (O (O (J kB500.2) (J kB501.2)) (O (J kB502.2) (J kB503.2)))) (O (O (O (J kB504.2) (J kB505.2)) (O (J kB506.2) (J kB507.2))) (O (O (J kB508.2) (J kB509.2)) (O (J kB510.2) (J kB511.2))))
private theorem bMB0_ok : BankOK bankPackB 8 0 bMB0 := O (O (O (O (bSB0_ok) (bSB1_ok)) (O (bSB2_ok) (bSB3_ok))) (O (O (bSB4_ok) (bSB5_ok)) (O (bSB6_ok) (bSB7_ok)))) (O (O (O (bSB8_ok) (bSB9_ok)) (O (bSB10_ok) (bSB11_ok))) (O (O (bSB12_ok) (bSB13_ok)) (O (bSB14_ok) (bSB15_ok))))
private theorem bMB1_ok : BankOK bankPackB 8 256 bMB1 := O (O (O (O (bSB16_ok) (bSB17_ok)) (O (bSB18_ok) (bSB19_ok))) (O (O (bSB20_ok) (bSB21_ok)) (O (bSB22_ok) (bSB23_ok)))) (O (O (O (bSB24_ok) (bSB25_ok)) (O (bSB26_ok) (bSB27_ok))) (O (O (bSB28_ok) (bSB29_ok)) (O (bSB30_ok) (bSB31_ok))))
theorem bankTreeB_ok_struct : BankOK bankPackB dBank 0 bankTreeB := O (bMB0_ok) (bMB1_ok)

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
end A27AHist18

namespace A27AMod2832.Q28
open A27AHist18
abbrev E_28 (u : ℕ) := { x : ℕ // x = expRowB u }
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er0 : E_28 0 := by refine ⟨?v, haveI _x : ?v = expRowB 0 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er1 : E_28 3 := by refine ⟨?v, haveI _x : ?v = expRowB 3 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er2 : E_28 10 := by refine ⟨?v, haveI _x : ?v = expRowB 10 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er3 : E_28 5 := by refine ⟨?v, haveI _x : ?v = expRowB 5 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er4 : E_28 2 := by refine ⟨?v, haveI _x : ?v = expRowB 2 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er5 : E_28 7 := by refine ⟨?v, haveI _x : ?v = expRowB 7 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er6 : E_28 6 := by refine ⟨?v, haveI _x : ?v = expRowB 6 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er7 : E_28 9 := by refine ⟨?v, haveI _x : ?v = expRowB 9 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er8 : E_28 4 := by refine ⟨?v, haveI _x : ?v = expRowB 4 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er9 : E_28 11 := by refine ⟨?v, haveI _x : ?v = expRowB 11 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er10 : E_28 8 := by refine ⟨?v, haveI _x : ?v = expRowB 8 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er11 : E_28 1 := by refine ⟨?v, haveI _x : ?v = expRowB 1 := (by conv => rhs; whnf); ?_⟩; decide +kernel
end A27AMod2832.Q28
