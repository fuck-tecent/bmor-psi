import Mathlib
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Hist18.Base

namespace A27AHist18
open Finset A27AWords A27ALanes A27ACompact A27ACompare A27AStride4 A27AFourier A27ABinTransfer A27ACountPoly
open A27AHistSwap A27AHistTile A27AEdgeTable A27AShortBridge A27ACenter A27AScale18Edges

noncomputable section

def qsA : List ℕ := [32, 40, 48]
def unitSlotsA : List ℕ := [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 39, 41, 43, 45, 49, 51, 53, 55, 59, 61, 63, 65, 69, 71, 73, 77, 79, 83, 85, 89, 91, 95, 97, 101, 103, 107, 109, 113, 115, 119]

theorem slotVal_q32 (s sz r : ℕ) (hr : r < 32) : slotVal qsA s sz (0 + r) = cellCount 32 s sz r :=
  slotVal_of_head [] [40, 48] 32 s sz r hr
theorem slotVal_q40 (s sz r : ℕ) (hr : r < 40) : slotVal qsA s sz (32 + r) = cellCount 40 s sz r :=
  slotVal_of_head [32] [48] 40 s sz r hr
theorem slotVal_q48 (s sz r : ℕ) (hr : r < 48) : slotVal qsA s sz (72 + r) = cellCount 48 s sz r :=
  slotVal_of_head [32, 40] [] 48 s sz r hr

def r0A (s z : ℕ) : ℕ :=
  Bool.casesOn (Nat.beq z 0)
    (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 32))) 115792089237316195423570985008687907853269984665640564039457584007913129639935) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 40))) 2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936575) (Nat.shiftLeft (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 48))) 39402006196394479212279040100143613805079739270465446667948293404245721771497210611414266254884915640806627990306815) 320)) 256)) 0

theorem r0A_eq (s z : ℕ) : r0A s z = foldList qsA s z := by
  cases hbz : Nat.beq z 0 with
  | true =>
    have hz : z = 0 := Nat.eq_of_beq_eq_true hbz
    subst hz; unfold r0A; rw [hbz, foldList_zero]
  | false =>
    unfold r0A; rw [hbz]
    have hm0 : (115792089237316195423570985008687907853269984665640564039457584007913129639935 : ℕ) = Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 32)) 1 := by decide
    have hm1 : (2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936575 : ℕ) = Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 40)) 1 := by decide
    have hm2 : (39402006196394479212279040100143613805079739270465446667948293404245721771497210611414266254884915640806627990306815 : ℕ) = Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 48)) 1 := by decide
    have hsh0 : (256 : ℕ) = Nat.mul 8 32 := by decide
    have hsh1 : (320 : ℕ) = Nat.mul 8 40 := by decide
    have hz : Nat.shiftLeft 0 (Nat.mul 8 48) = 0 := Nat.zero_shiftLeft _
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
def kA0 : PA 3448 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA1 : PA 3480 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA2 : PA 3512 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA3 : PA 3544 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA4 : PA 3576 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA5 : PA 3608 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA6 : PA 3640 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA7 : PA 3672 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA8 : PA 3704 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA9 : PA 3736 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA10 : PA 3768 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA11 : PA 3800 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA12 : PA 3832 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA13 : PA 3864 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA14 : PA 3896 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA15 : PA 3928 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA16 : PA 3960 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA17 : PA 3992 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA18 : PA 4024 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA19 : PA 4056 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA20 : PA 4088 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA21 : PA 4120 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA22 : PA 4152 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA23 : PA 4184 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA24 : PA 4216 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA25 : PA 4248 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA26 : PA 4280 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA27 : PA 4312 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA28 : PA 4344 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA29 : PA 4376 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA30 : PA 4408 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA31 : PA 4440 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA32 : PA 4472 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA33 : PA 4504 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA34 : PA 4536 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA35 : PA 4568 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA36 : PA 4600 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA37 : PA 4632 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA38 : PA 4664 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA39 : PA 4696 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA40 : PA 4728 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA41 : PA 4760 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA42 : PA 4792 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA43 : PA 4824 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA44 : PA 4856 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA45 : PA 4888 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA46 : PA 4920 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA47 : PA 4952 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA48 : PA 4984 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA49 : PA 5016 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA50 : PA 5048 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA51 : PA 5080 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA52 : PA 5112 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA53 : PA 5144 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA54 : PA 5176 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA55 : PA 5208 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA56 : PA 5240 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA57 : PA 5272 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA58 : PA 5304 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA59 : PA 5336 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA60 : PA 5368 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA61 : PA 5400 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA62 : PA 5432 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA63 : PA 5464 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA64 : PA 5496 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA65 : PA 5528 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA66 : PA 5560 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA67 : PA 5592 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA68 : PA 5624 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA69 : PA 5656 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA70 : PA 5688 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA71 : PA 5720 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA72 : PA 5752 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA73 : PA 5784 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA74 : PA 5816 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA75 : PA 5848 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA76 : PA 5880 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA77 : PA 5912 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA78 : PA 5944 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA79 : PA 5976 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA80 : PA 6008 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA81 : PA 6040 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA82 : PA 6072 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA83 : PA 6104 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA84 : PA 6136 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA85 : PA 6168 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA86 : PA 6200 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA87 : PA 6232 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA88 : PA 6264 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA89 : PA 6296 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA90 : PA 6328 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA91 : PA 6360 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA92 : PA 6392 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA93 : PA 6424 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA94 : PA 6456 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA95 : PA 6488 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA96 : PA 6520 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA97 : PA 6552 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA98 : PA 6584 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA99 : PA 6616 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA100 : PA 6648 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA101 : PA 6680 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA102 : PA 6712 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA103 : PA 6744 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA104 : PA 6776 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA105 : PA 6808 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA106 : PA 6840 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA107 : PA 6872 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA108 : PA 6904 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA109 : PA 6936 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA110 : PA 6968 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA111 : PA 7000 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA112 : PA 7032 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA113 : PA 7064 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA114 : PA 7096 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA115 : PA 7128 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA116 : PA 7160 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA117 : PA 7192 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA118 : PA 7224 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA119 : PA 7256 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA120 : PA 7288 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA121 : PA 7320 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA122 : PA 7352 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA123 : PA 7384 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA124 : PA 7416 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA125 : PA 7448 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA126 : PA 7480 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA127 : PA 7512 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA128 : PA 7544 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA129 : PA 7576 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA130 : PA 7608 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA131 : PA 7640 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA132 : PA 7672 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA133 : PA 7704 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA134 : PA 7736 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA135 : PA 7768 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA136 : PA 7800 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA137 : PA 7832 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA138 : PA 7864 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA139 : PA 7896 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA140 : PA 7928 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA141 : PA 7960 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA142 : PA 7992 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA143 : PA 8024 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA144 : PA 8056 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA145 : PA 8088 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA146 : PA 8120 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA147 : PA 8152 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA148 : PA 8184 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA149 : PA 8216 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA150 : PA 8248 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA151 : PA 8280 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA152 : PA 8312 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA153 : PA 8344 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA154 : PA 8376 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA155 : PA 8408 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA156 : PA 8440 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA157 : PA 8472 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA158 : PA 8504 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA159 : PA 8536 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA160 : PA 8568 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA161 : PA 8600 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA162 : PA 8632 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA163 : PA 8664 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA164 : PA 8696 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA165 : PA 8728 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA166 : PA 8760 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA167 : PA 8792 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA168 : PA 8824 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA169 : PA 8856 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA170 : PA 8888 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA171 : PA 8920 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA172 : PA 8952 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA173 : PA 8984 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA174 : PA 9016 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA175 : PA 9048 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA176 : PA 9080 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA177 : PA 9112 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA178 : PA 9144 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA179 : PA 9176 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA180 : PA 9208 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA181 : PA 9240 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA182 : PA 9272 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA183 : PA 9304 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA184 : PA 9336 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA185 : PA 9368 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA186 : PA 9400 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA187 : PA 9432 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA188 : PA 9464 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA189 : PA 9496 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA190 : PA 9528 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA191 : PA 9560 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA192 : PA 9592 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA193 : PA 9624 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA194 : PA 9656 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA195 : PA 9688 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA196 : PA 9720 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA197 : PA 9752 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA198 : PA 9784 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA199 : PA 9816 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA200 : PA 9848 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA201 : PA 9880 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA202 : PA 9912 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA203 : PA 9944 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA204 : PA 9976 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA205 : PA 10008 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA206 : PA 10040 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA207 : PA 10072 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA208 : PA 10104 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA209 : PA 10136 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA210 : PA 10168 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA211 : PA 10200 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA212 : PA 10232 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA213 : PA 10264 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA214 : PA 10296 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA215 : PA 10328 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA216 : PA 10360 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA217 : PA 10392 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA218 : PA 10424 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA219 : PA 10456 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA220 : PA 10488 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA221 : PA 10520 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA222 : PA 10552 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA223 : PA 10584 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA224 : PA 10616 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA225 : PA 10648 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA226 : PA 10680 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA227 : PA 10712 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA228 : PA 10744 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA229 : PA 10776 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA230 : PA 10808 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA231 : PA 10840 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA232 : PA 10872 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA233 : PA 10904 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA234 : PA 10936 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA235 : PA 10968 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA236 : PA 11000 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA237 : PA 11032 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA238 : PA 11064 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA239 : PA 11096 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA240 : PA 11128 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA241 : PA 11160 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA242 : PA 11192 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA243 : PA 11224 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA244 : PA 11256 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA245 : PA 11288 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA246 : PA 11320 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA247 : PA 11352 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA248 : PA 11384 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA249 : PA 11416 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA250 : PA 11448 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA251 : PA 11480 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA252 : PA 11512 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA253 : PA 11544 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA254 : PA 11576 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA255 : PA 11608 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA256 : PA 11640 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA257 : PA 11672 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA258 : PA 11704 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA259 : PA 11736 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA260 : PA 11768 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA261 : PA 11800 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA262 : PA 11832 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA263 : PA 11864 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA264 : PA 11896 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA265 : PA 11928 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA266 : PA 11960 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA267 : PA 11992 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA268 : PA 12024 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA269 : PA 12056 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA270 : PA 12088 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA271 : PA 12120 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA272 : PA 12152 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA273 : PA 12184 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA274 : PA 12216 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA275 : PA 12248 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA276 : PA 12280 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA277 : PA 12312 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA278 : PA 12344 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA279 : PA 12376 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA280 : PA 12408 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA281 : PA 12440 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA282 : PA 12472 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA283 : PA 12504 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA284 : PA 12536 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA285 : PA 12568 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA286 : PA 12600 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA287 : PA 12632 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA288 : PA 12664 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA289 : PA 12696 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA290 : PA 12728 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA291 : PA 12760 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA292 : PA 12792 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA293 : PA 12824 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA294 : PA 12856 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA295 : PA 12888 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA296 : PA 12920 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA297 : PA 12952 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA298 : PA 12984 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA299 : PA 13016 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA300 : PA 13048 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA301 : PA 13080 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA302 : PA 13112 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA303 : PA 13144 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA304 : PA 13176 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA305 : PA 13208 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA306 : PA 13240 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA307 : PA 13272 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA308 : PA 13304 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA309 : PA 13336 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA310 : PA 13368 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA311 : PA 13400 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA312 : PA 13432 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA313 : PA 13464 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA314 : PA 13496 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA315 : PA 13528 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA316 : PA 13560 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA317 : PA 13592 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA318 : PA 13624 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA319 : PA 13656 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA320 : PA 13688 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA321 : PA 13720 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA322 : PA 13752 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA323 : PA 13784 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA324 : PA 13816 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA325 : PA 13848 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA326 : PA 13880 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA327 : PA 13912 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA328 : PA 13944 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA329 : PA 13976 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA330 : PA 14008 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA331 : PA 14040 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA332 : PA 14072 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA333 : PA 14104 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA334 : PA 14136 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA335 : PA 14168 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA336 : PA 14200 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA337 : PA 14232 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA338 : PA 14264 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA339 : PA 14296 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA340 : PA 14328 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA341 : PA 14360 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA342 : PA 14392 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA343 : PA 14424 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA344 : PA 14456 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA345 : PA 14488 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA346 : PA 14520 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA347 : PA 14552 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA348 : PA 14584 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA349 : PA 14616 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA350 : PA 14648 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA351 : PA 14680 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA352 : PA 14712 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA353 : PA 14744 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA354 : PA 14776 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA355 : PA 14808 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA356 : PA 14840 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA357 : PA 14872 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA358 : PA 14904 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA359 : PA 14936 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA360 : PA 14968 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA361 : PA 15000 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA362 : PA 15032 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA363 : PA 15064 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA364 : PA 15096 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA365 : PA 15128 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA366 : PA 15160 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA367 : PA 15192 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA368 : PA 15224 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA369 : PA 15256 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA370 : PA 15288 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA371 : PA 15320 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA372 : PA 15352 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA373 : PA 15384 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA374 : PA 15416 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA375 : PA 15448 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA376 : PA 15480 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA377 : PA 15512 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA378 : PA 15544 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA379 : PA 15576 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA380 : PA 15608 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA381 : PA 15640 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA382 : PA 15672 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA383 : PA 15704 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA384 : PA 15736 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA385 : PA 15768 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA386 : PA 15800 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA387 : PA 15832 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA388 : PA 15864 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA389 : PA 15896 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA390 : PA 15928 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA391 : PA 15960 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA392 : PA 15992 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA393 : PA 16024 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA394 : PA 16056 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA395 : PA 16088 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA396 : PA 16120 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA397 : PA 16152 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA398 : PA 16184 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA399 : PA 16216 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA400 : PA 16248 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA401 : PA 16280 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA402 : PA 16312 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA403 : PA 16344 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA404 : PA 16376 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA405 : PA 16408 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA406 : PA 16440 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA407 : PA 16472 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA408 : PA 16504 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA409 : PA 16536 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA410 : PA 16568 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA411 : PA 16600 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA412 : PA 16632 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA413 : PA 16664 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA414 : PA 16696 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA415 : PA 16728 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA416 : PA 16760 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA417 : PA 16792 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA418 : PA 16824 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA419 : PA 16856 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA420 : PA 16888 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA421 : PA 16920 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA422 : PA 16952 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA423 : PA 16984 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA424 : PA 17016 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA425 : PA 17048 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA426 : PA 17080 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA427 : PA 17112 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA428 : PA 17144 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA429 : PA 17176 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA430 : PA 17208 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA431 : PA 17240 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA432 : PA 17272 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA433 : PA 17304 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA434 : PA 17336 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA435 : PA 17368 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA436 : PA 17400 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA437 : PA 17432 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA438 : PA 17464 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA439 : PA 17496 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA440 : PA 17528 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA441 : PA 17560 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA442 : PA 17592 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA443 : PA 17624 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA444 : PA 17656 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA445 : PA 17688 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA446 : PA 17720 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA447 : PA 17752 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA448 : PA 17784 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA449 : PA 17816 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA450 : PA 17848 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA451 : PA 17880 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA452 : PA 17912 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA453 : PA 17944 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA454 : PA 17976 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA455 : PA 18008 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA456 : PA 18040 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA457 : PA 18072 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA458 : PA 18104 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA459 : PA 18136 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA460 : PA 18168 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA461 : PA 18200 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA462 : PA 18232 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA463 : PA 18264 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA464 : PA 18296 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA465 : PA 18328 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA466 : PA 18360 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA467 : PA 18392 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA468 : PA 18424 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA469 : PA 18456 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA470 : PA 18488 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA471 : PA 18520 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA472 : PA 18552 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA473 : PA 18584 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA474 : PA 18616 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA475 : PA 18648 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA476 : PA 18680 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA477 : PA 18712 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA478 : PA 18744 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA479 : PA 18776 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA480 : PA 18808 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA481 : PA 18840 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA482 : PA 18872 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA483 : PA 18904 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA484 : PA 18936 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA485 : PA 18968 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA486 : PA 19000 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA487 : PA 19032 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA488 : PA 19064 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA489 : PA 19096 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA490 : PA 19128 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA491 : PA 19160 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA492 : PA 19192 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA493 : PA 19224 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA494 : PA 19256 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA495 : PA 19288 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA496 : PA 19320 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA497 : PA 19352 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA498 : PA 19384 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA499 : PA 19416 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA500 : PA 19448 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA501 : PA 19480 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA502 : PA 19512 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA503 : PA 19544 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA504 : PA 19576 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA505 : PA 19608 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA506 : PA 19640 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA507 : PA 19672 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA508 : PA 19704 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA509 : PA 19736 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA510 : PA 19768 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA511 : PA 19800 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf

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
private noncomputable def bSA16 : BankTree := N (N (N (N (L kA256.1) (L kA257.1)) (N (L kA258.1) (L kA259.1))) (N (N (L kA260.1) (L kA261.1)) (N (L kA262.1) (L kA263.1)))) (N (N (N (L kA264.1) (L kA265.1)) (N (L kA266.1) (L kA267.1))) (N (N (L kA268.1) (L kA269.1)) (N (L kA270.1) (L kA271.1))))
private noncomputable def bSA17 : BankTree := N (N (N (N (L kA272.1) (L kA273.1)) (N (L kA274.1) (L kA275.1))) (N (N (L kA276.1) (L kA277.1)) (N (L kA278.1) (L kA279.1)))) (N (N (N (L kA280.1) (L kA281.1)) (N (L kA282.1) (L kA283.1))) (N (N (L kA284.1) (L kA285.1)) (N (L kA286.1) (L kA287.1))))
private noncomputable def bSA18 : BankTree := N (N (N (N (L kA288.1) (L kA289.1)) (N (L kA290.1) (L kA291.1))) (N (N (L kA292.1) (L kA293.1)) (N (L kA294.1) (L kA295.1)))) (N (N (N (L kA296.1) (L kA297.1)) (N (L kA298.1) (L kA299.1))) (N (N (L kA300.1) (L kA301.1)) (N (L kA302.1) (L kA303.1))))
private noncomputable def bSA19 : BankTree := N (N (N (N (L kA304.1) (L kA305.1)) (N (L kA306.1) (L kA307.1))) (N (N (L kA308.1) (L kA309.1)) (N (L kA310.1) (L kA311.1)))) (N (N (N (L kA312.1) (L kA313.1)) (N (L kA314.1) (L kA315.1))) (N (N (L kA316.1) (L kA317.1)) (N (L kA318.1) (L kA319.1))))
private noncomputable def bSA20 : BankTree := N (N (N (N (L kA320.1) (L kA321.1)) (N (L kA322.1) (L kA323.1))) (N (N (L kA324.1) (L kA325.1)) (N (L kA326.1) (L kA327.1)))) (N (N (N (L kA328.1) (L kA329.1)) (N (L kA330.1) (L kA331.1))) (N (N (L kA332.1) (L kA333.1)) (N (L kA334.1) (L kA335.1))))
private noncomputable def bSA21 : BankTree := N (N (N (N (L kA336.1) (L kA337.1)) (N (L kA338.1) (L kA339.1))) (N (N (L kA340.1) (L kA341.1)) (N (L kA342.1) (L kA343.1)))) (N (N (N (L kA344.1) (L kA345.1)) (N (L kA346.1) (L kA347.1))) (N (N (L kA348.1) (L kA349.1)) (N (L kA350.1) (L kA351.1))))
private noncomputable def bSA22 : BankTree := N (N (N (N (L kA352.1) (L kA353.1)) (N (L kA354.1) (L kA355.1))) (N (N (L kA356.1) (L kA357.1)) (N (L kA358.1) (L kA359.1)))) (N (N (N (L kA360.1) (L kA361.1)) (N (L kA362.1) (L kA363.1))) (N (N (L kA364.1) (L kA365.1)) (N (L kA366.1) (L kA367.1))))
private noncomputable def bSA23 : BankTree := N (N (N (N (L kA368.1) (L kA369.1)) (N (L kA370.1) (L kA371.1))) (N (N (L kA372.1) (L kA373.1)) (N (L kA374.1) (L kA375.1)))) (N (N (N (L kA376.1) (L kA377.1)) (N (L kA378.1) (L kA379.1))) (N (N (L kA380.1) (L kA381.1)) (N (L kA382.1) (L kA383.1))))
private noncomputable def bSA24 : BankTree := N (N (N (N (L kA384.1) (L kA385.1)) (N (L kA386.1) (L kA387.1))) (N (N (L kA388.1) (L kA389.1)) (N (L kA390.1) (L kA391.1)))) (N (N (N (L kA392.1) (L kA393.1)) (N (L kA394.1) (L kA395.1))) (N (N (L kA396.1) (L kA397.1)) (N (L kA398.1) (L kA399.1))))
private noncomputable def bSA25 : BankTree := N (N (N (N (L kA400.1) (L kA401.1)) (N (L kA402.1) (L kA403.1))) (N (N (L kA404.1) (L kA405.1)) (N (L kA406.1) (L kA407.1)))) (N (N (N (L kA408.1) (L kA409.1)) (N (L kA410.1) (L kA411.1))) (N (N (L kA412.1) (L kA413.1)) (N (L kA414.1) (L kA415.1))))
private noncomputable def bSA26 : BankTree := N (N (N (N (L kA416.1) (L kA417.1)) (N (L kA418.1) (L kA419.1))) (N (N (L kA420.1) (L kA421.1)) (N (L kA422.1) (L kA423.1)))) (N (N (N (L kA424.1) (L kA425.1)) (N (L kA426.1) (L kA427.1))) (N (N (L kA428.1) (L kA429.1)) (N (L kA430.1) (L kA431.1))))
private noncomputable def bSA27 : BankTree := N (N (N (N (L kA432.1) (L kA433.1)) (N (L kA434.1) (L kA435.1))) (N (N (L kA436.1) (L kA437.1)) (N (L kA438.1) (L kA439.1)))) (N (N (N (L kA440.1) (L kA441.1)) (N (L kA442.1) (L kA443.1))) (N (N (L kA444.1) (L kA445.1)) (N (L kA446.1) (L kA447.1))))
private noncomputable def bSA28 : BankTree := N (N (N (N (L kA448.1) (L kA449.1)) (N (L kA450.1) (L kA451.1))) (N (N (L kA452.1) (L kA453.1)) (N (L kA454.1) (L kA455.1)))) (N (N (N (L kA456.1) (L kA457.1)) (N (L kA458.1) (L kA459.1))) (N (N (L kA460.1) (L kA461.1)) (N (L kA462.1) (L kA463.1))))
private noncomputable def bSA29 : BankTree := N (N (N (N (L kA464.1) (L kA465.1)) (N (L kA466.1) (L kA467.1))) (N (N (L kA468.1) (L kA469.1)) (N (L kA470.1) (L kA471.1)))) (N (N (N (L kA472.1) (L kA473.1)) (N (L kA474.1) (L kA475.1))) (N (N (L kA476.1) (L kA477.1)) (N (L kA478.1) (L kA479.1))))
private noncomputable def bSA30 : BankTree := N (N (N (N (L kA480.1) (L kA481.1)) (N (L kA482.1) (L kA483.1))) (N (N (L kA484.1) (L kA485.1)) (N (L kA486.1) (L kA487.1)))) (N (N (N (L kA488.1) (L kA489.1)) (N (L kA490.1) (L kA491.1))) (N (N (L kA492.1) (L kA493.1)) (N (L kA494.1) (L kA495.1))))
private noncomputable def bSA31 : BankTree := N (N (N (N (L kA496.1) (L kA497.1)) (N (L kA498.1) (L kA499.1))) (N (N (L kA500.1) (L kA501.1)) (N (L kA502.1) (L kA503.1)))) (N (N (N (L kA504.1) (L kA505.1)) (N (L kA506.1) (L kA507.1))) (N (N (L kA508.1) (L kA509.1)) (N (L kA510.1) (L kA511.1))))
private noncomputable def bMA0 : BankTree := N (N (N (N (bSA0) (bSA1)) (N (bSA2) (bSA3))) (N (N (bSA4) (bSA5)) (N (bSA6) (bSA7)))) (N (N (N (bSA8) (bSA9)) (N (bSA10) (bSA11))) (N (N (bSA12) (bSA13)) (N (bSA14) (bSA15))))
private noncomputable def bMA1 : BankTree := N (N (N (N (bSA16) (bSA17)) (N (bSA18) (bSA19))) (N (N (bSA20) (bSA21)) (N (bSA22) (bSA23)))) (N (N (N (bSA24) (bSA25)) (N (bSA26) (bSA27))) (N (N (bSA28) (bSA29)) (N (bSA30) (bSA31))))
noncomputable def bankTreeA : BankTree := N (bMA0) (bMA1)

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
private theorem bSA16_ok : BankOK bankPackA 4 256 bSA16 := O (O (O (O (J kA256.2) (J kA257.2)) (O (J kA258.2) (J kA259.2))) (O (O (J kA260.2) (J kA261.2)) (O (J kA262.2) (J kA263.2)))) (O (O (O (J kA264.2) (J kA265.2)) (O (J kA266.2) (J kA267.2))) (O (O (J kA268.2) (J kA269.2)) (O (J kA270.2) (J kA271.2))))
private theorem bSA17_ok : BankOK bankPackA 4 272 bSA17 := O (O (O (O (J kA272.2) (J kA273.2)) (O (J kA274.2) (J kA275.2))) (O (O (J kA276.2) (J kA277.2)) (O (J kA278.2) (J kA279.2)))) (O (O (O (J kA280.2) (J kA281.2)) (O (J kA282.2) (J kA283.2))) (O (O (J kA284.2) (J kA285.2)) (O (J kA286.2) (J kA287.2))))
private theorem bSA18_ok : BankOK bankPackA 4 288 bSA18 := O (O (O (O (J kA288.2) (J kA289.2)) (O (J kA290.2) (J kA291.2))) (O (O (J kA292.2) (J kA293.2)) (O (J kA294.2) (J kA295.2)))) (O (O (O (J kA296.2) (J kA297.2)) (O (J kA298.2) (J kA299.2))) (O (O (J kA300.2) (J kA301.2)) (O (J kA302.2) (J kA303.2))))
private theorem bSA19_ok : BankOK bankPackA 4 304 bSA19 := O (O (O (O (J kA304.2) (J kA305.2)) (O (J kA306.2) (J kA307.2))) (O (O (J kA308.2) (J kA309.2)) (O (J kA310.2) (J kA311.2)))) (O (O (O (J kA312.2) (J kA313.2)) (O (J kA314.2) (J kA315.2))) (O (O (J kA316.2) (J kA317.2)) (O (J kA318.2) (J kA319.2))))
private theorem bSA20_ok : BankOK bankPackA 4 320 bSA20 := O (O (O (O (J kA320.2) (J kA321.2)) (O (J kA322.2) (J kA323.2))) (O (O (J kA324.2) (J kA325.2)) (O (J kA326.2) (J kA327.2)))) (O (O (O (J kA328.2) (J kA329.2)) (O (J kA330.2) (J kA331.2))) (O (O (J kA332.2) (J kA333.2)) (O (J kA334.2) (J kA335.2))))
private theorem bSA21_ok : BankOK bankPackA 4 336 bSA21 := O (O (O (O (J kA336.2) (J kA337.2)) (O (J kA338.2) (J kA339.2))) (O (O (J kA340.2) (J kA341.2)) (O (J kA342.2) (J kA343.2)))) (O (O (O (J kA344.2) (J kA345.2)) (O (J kA346.2) (J kA347.2))) (O (O (J kA348.2) (J kA349.2)) (O (J kA350.2) (J kA351.2))))
private theorem bSA22_ok : BankOK bankPackA 4 352 bSA22 := O (O (O (O (J kA352.2) (J kA353.2)) (O (J kA354.2) (J kA355.2))) (O (O (J kA356.2) (J kA357.2)) (O (J kA358.2) (J kA359.2)))) (O (O (O (J kA360.2) (J kA361.2)) (O (J kA362.2) (J kA363.2))) (O (O (J kA364.2) (J kA365.2)) (O (J kA366.2) (J kA367.2))))
private theorem bSA23_ok : BankOK bankPackA 4 368 bSA23 := O (O (O (O (J kA368.2) (J kA369.2)) (O (J kA370.2) (J kA371.2))) (O (O (J kA372.2) (J kA373.2)) (O (J kA374.2) (J kA375.2)))) (O (O (O (J kA376.2) (J kA377.2)) (O (J kA378.2) (J kA379.2))) (O (O (J kA380.2) (J kA381.2)) (O (J kA382.2) (J kA383.2))))
private theorem bSA24_ok : BankOK bankPackA 4 384 bSA24 := O (O (O (O (J kA384.2) (J kA385.2)) (O (J kA386.2) (J kA387.2))) (O (O (J kA388.2) (J kA389.2)) (O (J kA390.2) (J kA391.2)))) (O (O (O (J kA392.2) (J kA393.2)) (O (J kA394.2) (J kA395.2))) (O (O (J kA396.2) (J kA397.2)) (O (J kA398.2) (J kA399.2))))
private theorem bSA25_ok : BankOK bankPackA 4 400 bSA25 := O (O (O (O (J kA400.2) (J kA401.2)) (O (J kA402.2) (J kA403.2))) (O (O (J kA404.2) (J kA405.2)) (O (J kA406.2) (J kA407.2)))) (O (O (O (J kA408.2) (J kA409.2)) (O (J kA410.2) (J kA411.2))) (O (O (J kA412.2) (J kA413.2)) (O (J kA414.2) (J kA415.2))))
private theorem bSA26_ok : BankOK bankPackA 4 416 bSA26 := O (O (O (O (J kA416.2) (J kA417.2)) (O (J kA418.2) (J kA419.2))) (O (O (J kA420.2) (J kA421.2)) (O (J kA422.2) (J kA423.2)))) (O (O (O (J kA424.2) (J kA425.2)) (O (J kA426.2) (J kA427.2))) (O (O (J kA428.2) (J kA429.2)) (O (J kA430.2) (J kA431.2))))
private theorem bSA27_ok : BankOK bankPackA 4 432 bSA27 := O (O (O (O (J kA432.2) (J kA433.2)) (O (J kA434.2) (J kA435.2))) (O (O (J kA436.2) (J kA437.2)) (O (J kA438.2) (J kA439.2)))) (O (O (O (J kA440.2) (J kA441.2)) (O (J kA442.2) (J kA443.2))) (O (O (J kA444.2) (J kA445.2)) (O (J kA446.2) (J kA447.2))))
private theorem bSA28_ok : BankOK bankPackA 4 448 bSA28 := O (O (O (O (J kA448.2) (J kA449.2)) (O (J kA450.2) (J kA451.2))) (O (O (J kA452.2) (J kA453.2)) (O (J kA454.2) (J kA455.2)))) (O (O (O (J kA456.2) (J kA457.2)) (O (J kA458.2) (J kA459.2))) (O (O (J kA460.2) (J kA461.2)) (O (J kA462.2) (J kA463.2))))
private theorem bSA29_ok : BankOK bankPackA 4 464 bSA29 := O (O (O (O (J kA464.2) (J kA465.2)) (O (J kA466.2) (J kA467.2))) (O (O (J kA468.2) (J kA469.2)) (O (J kA470.2) (J kA471.2)))) (O (O (O (J kA472.2) (J kA473.2)) (O (J kA474.2) (J kA475.2))) (O (O (J kA476.2) (J kA477.2)) (O (J kA478.2) (J kA479.2))))
private theorem bSA30_ok : BankOK bankPackA 4 480 bSA30 := O (O (O (O (J kA480.2) (J kA481.2)) (O (J kA482.2) (J kA483.2))) (O (O (J kA484.2) (J kA485.2)) (O (J kA486.2) (J kA487.2)))) (O (O (O (J kA488.2) (J kA489.2)) (O (J kA490.2) (J kA491.2))) (O (O (J kA492.2) (J kA493.2)) (O (J kA494.2) (J kA495.2))))
private theorem bSA31_ok : BankOK bankPackA 4 496 bSA31 := O (O (O (O (J kA496.2) (J kA497.2)) (O (J kA498.2) (J kA499.2))) (O (O (J kA500.2) (J kA501.2)) (O (J kA502.2) (J kA503.2)))) (O (O (O (J kA504.2) (J kA505.2)) (O (J kA506.2) (J kA507.2))) (O (O (J kA508.2) (J kA509.2)) (O (J kA510.2) (J kA511.2))))
private theorem bMA0_ok : BankOK bankPackA 8 0 bMA0 := O (O (O (O (bSA0_ok) (bSA1_ok)) (O (bSA2_ok) (bSA3_ok))) (O (O (bSA4_ok) (bSA5_ok)) (O (bSA6_ok) (bSA7_ok)))) (O (O (O (bSA8_ok) (bSA9_ok)) (O (bSA10_ok) (bSA11_ok))) (O (O (bSA12_ok) (bSA13_ok)) (O (bSA14_ok) (bSA15_ok))))
private theorem bMA1_ok : BankOK bankPackA 8 256 bMA1 := O (O (O (O (bSA16_ok) (bSA17_ok)) (O (bSA18_ok) (bSA19_ok))) (O (O (bSA20_ok) (bSA21_ok)) (O (bSA22_ok) (bSA23_ok)))) (O (O (O (bSA24_ok) (bSA25_ok)) (O (bSA26_ok) (bSA27_ok))) (O (O (bSA28_ok) (bSA29_ok)) (O (bSA30_ok) (bSA31_ok))))
theorem bankTreeA_ok_struct : BankOK bankPackA dBank 0 bankTreeA := O (bMA0_ok) (bMA1_ok)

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
end A27AHist18

namespace A27AMod16
open A27AHist18
abbrev E_32 (u : ℕ) := { x : ℕ // x = expRowA u }
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er32_0 : E_32 0 := by refine ⟨?v, haveI _x : ?v = expRowA 0 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er32_1 : E_32 2 := by refine ⟨?v, haveI _x : ?v = expRowA 2 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er32_2 : E_32 12 := by refine ⟨?v, haveI _x : ?v = expRowA 12 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er32_3 : E_32 14 := by refine ⟨?v, haveI _x : ?v = expRowA 14 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er32_4 : E_32 8 := by refine ⟨?v, haveI _x : ?v = expRowA 8 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er32_5 : E_32 10 := by refine ⟨?v, haveI _x : ?v = expRowA 10 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er32_6 : E_32 4 := by refine ⟨?v, haveI _x : ?v = expRowA 4 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er32_7 : E_32 6 := by refine ⟨?v, haveI _x : ?v = expRowA 6 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er32_8 : E_32 15 := by refine ⟨?v, haveI _x : ?v = expRowA 15 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er32_9 : E_32 13 := by refine ⟨?v, haveI _x : ?v = expRowA 13 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er32_10 : E_32 3 := by refine ⟨?v, haveI _x : ?v = expRowA 3 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er32_11 : E_32 1 := by refine ⟨?v, haveI _x : ?v = expRowA 1 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er32_12 : E_32 7 := by refine ⟨?v, haveI _x : ?v = expRowA 7 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er32_13 : E_32 5 := by refine ⟨?v, haveI _x : ?v = expRowA 5 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er32_14 : E_32 11 := by refine ⟨?v, haveI _x : ?v = expRowA 11 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er32_15 : E_32 9 := by refine ⟨?v, haveI _x : ?v = expRowA 9 := (by conv => rhs; whnf); ?_⟩; decide +kernel
end A27AMod16

namespace A27AMod20
open A27AHist18
abbrev E_40 (u : ℕ) := { x : ℕ // x = expRowA u }
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er40_0 : E_40 16 := by refine ⟨?v, haveI _x : ?v = expRowA 16 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er40_1 : E_40 22 := by refine ⟨?v, haveI _x : ?v = expRowA 22 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er40_2 : E_40 19 := by refine ⟨?v, haveI _x : ?v = expRowA 19 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er40_3 : E_40 29 := by refine ⟨?v, haveI _x : ?v = expRowA 29 := (by conv => rhs; whnf); ?_⟩; decide +kernel
end A27AMod20
