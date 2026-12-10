import Mathlib
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Hist17.Base

namespace A27AHist17
open Finset A27AWords A27ALanes A27ACompact A27ACompare A27AStride4 A27AFourier A27ABinTransfer A27ACountPoly
open A27AHistSwap A27AHistTile A27AEdgeTable A27AShortBridge A27ACenter A27AScale17Edges

noncomputable section

def qsA : List ℕ := [44, 52, 68]
def unitSlotsA : List ℕ := [1, 3, 5, 7, 9, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 59, 61, 63, 65, 67, 69, 71, 73, 75, 77, 79, 81, 85, 87, 89, 91, 93, 95, 97, 99, 101, 103, 105, 107, 109, 111, 115, 117, 119, 121, 123, 125, 127, 129, 131, 133, 135, 137, 139, 141, 143, 145, 149, 151, 153, 155, 157, 159, 161, 163]

theorem slotVal_q44 (s sz r : ℕ) (hr : r < 44) : slotVal qsA s sz (0 + r) = cellCount 44 s sz r :=
  slotVal_of_head [] [52, 68] 44 s sz r hr
theorem slotVal_q52 (s sz r : ℕ) (hr : r < 52) : slotVal qsA s sz (44 + r) = cellCount 52 s sz r :=
  slotVal_of_head [44] [68] 52 s sz r hr
theorem slotVal_q68 (s sz r : ℕ) (hr : r < 68) : slotVal qsA s sz (96 + r) = cellCount 68 s sz r :=
  slotVal_of_head [44, 52] [] 68 s sz r hr

def r0A (s z : ℕ) : ℕ :=
  Bool.casesOn (Nat.beq z 0)
    (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 44))) 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495) (Nat.shiftLeft (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 52))) 169230328010303641331690318856389386196071598838855992136870091590247882556495704531248437872567112920983350278405979725889535) (Nat.shiftLeft (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 68))) 57586096570152913699974892898380567793532123114264532903689671329431521032595044740083720782129802971518987656109067457577065805510327036019308994315074097345724415) 416)) 352)) 0

theorem r0A_eq (s z : ℕ) : r0A s z = foldList qsA s z := by
  cases hbz : Nat.beq z 0 with
  | true =>
    have hz : z = 0 := Nat.eq_of_beq_eq_true hbz
    subst hz; unfold r0A; rw [hbz, foldList_zero]
  | false =>
    unfold r0A; rw [hbz]
    have hm0 : (9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495 : ℕ) = Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 44)) 1 := by decide
    have hm1 : (169230328010303641331690318856389386196071598838855992136870091590247882556495704531248437872567112920983350278405979725889535 : ℕ) = Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 52)) 1 := by decide
    have hm2 : (57586096570152913699974892898380567793532123114264532903689671329431521032595044740083720782129802971518987656109067457577065805510327036019308994315074097345724415 : ℕ) = Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 68)) 1 := by decide
    have hsh0 : (352 : ℕ) = Nat.mul 8 44 := by decide
    have hsh1 : (416 : ℕ) = Nat.mul 8 52 := by decide
    have hz : Nat.shiftLeft 0 (Nat.mul 8 68) = 0 := Nat.zero_shiftLeft _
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
def kA0 : PA 1724 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA1 : PA 1756 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA2 : PA 1788 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA3 : PA 1820 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA4 : PA 1852 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA5 : PA 1884 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA6 : PA 1916 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA7 : PA 1948 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA8 : PA 1980 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA9 : PA 2012 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA10 : PA 2044 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA11 : PA 2076 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA12 : PA 2108 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA13 : PA 2140 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA14 : PA 2172 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA15 : PA 2204 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA16 : PA 2236 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA17 : PA 2268 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA18 : PA 2300 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA19 : PA 2332 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA20 : PA 2364 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA21 : PA 2396 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA22 : PA 2428 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA23 : PA 2460 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA24 : PA 2492 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA25 : PA 2524 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA26 : PA 2556 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA27 : PA 2588 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA28 : PA 2620 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA29 : PA 2652 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA30 : PA 2684 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA31 : PA 2716 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA32 : PA 2748 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA33 : PA 2780 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA34 : PA 2812 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA35 : PA 2844 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA36 : PA 2876 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA37 : PA 2908 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA38 : PA 2940 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA39 : PA 2972 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA40 : PA 3004 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA41 : PA 3036 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA42 : PA 3068 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA43 : PA 3100 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA44 : PA 3132 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA45 : PA 3164 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA46 : PA 3196 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA47 : PA 3228 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA48 : PA 3260 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA49 : PA 3292 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA50 : PA 3324 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA51 : PA 3356 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA52 : PA 3388 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA53 : PA 3420 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA54 : PA 3452 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA55 : PA 3484 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA56 : PA 3516 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA57 : PA 3548 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA58 : PA 3580 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA59 : PA 3612 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA60 : PA 3644 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA61 : PA 3676 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA62 : PA 3708 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA63 : PA 3740 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA64 : PA 3772 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA65 : PA 3804 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA66 : PA 3836 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA67 : PA 3868 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA68 : PA 3900 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA69 : PA 3932 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA70 : PA 3964 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA71 : PA 3996 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA72 : PA 4028 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA73 : PA 4060 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA74 : PA 4092 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA75 : PA 4124 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA76 : PA 4156 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA77 : PA 4188 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA78 : PA 4220 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA79 : PA 4252 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA80 : PA 4284 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA81 : PA 4316 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA82 : PA 4348 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA83 : PA 4380 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA84 : PA 4412 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA85 : PA 4444 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA86 : PA 4476 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA87 : PA 4508 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA88 : PA 4540 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA89 : PA 4572 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA90 : PA 4604 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA91 : PA 4636 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA92 : PA 4668 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA93 : PA 4700 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA94 : PA 4732 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA95 : PA 4764 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA96 : PA 4796 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA97 : PA 4828 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA98 : PA 4860 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA99 : PA 4892 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA100 : PA 4924 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA101 : PA 4956 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA102 : PA 4988 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA103 : PA 5020 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA104 : PA 5052 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA105 : PA 5084 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA106 : PA 5116 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA107 : PA 5148 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA108 : PA 5180 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA109 : PA 5212 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA110 : PA 5244 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA111 : PA 5276 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA112 : PA 5308 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA113 : PA 5340 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA114 : PA 5372 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA115 : PA 5404 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA116 : PA 5436 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA117 : PA 5468 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA118 : PA 5500 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA119 : PA 5532 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA120 : PA 5564 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA121 : PA 5596 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA122 : PA 5628 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA123 : PA 5660 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA124 : PA 5692 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA125 : PA 5724 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA126 : PA 5756 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA127 : PA 5788 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA128 : PA 5820 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA129 : PA 5852 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA130 : PA 5884 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA131 : PA 5916 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA132 : PA 5948 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA133 : PA 5980 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA134 : PA 6012 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA135 : PA 6044 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA136 : PA 6076 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA137 : PA 6108 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA138 : PA 6140 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA139 : PA 6172 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA140 : PA 6204 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA141 : PA 6236 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA142 : PA 6268 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA143 : PA 6300 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA144 : PA 6332 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA145 : PA 6364 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA146 : PA 6396 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA147 : PA 6428 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA148 : PA 6460 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA149 : PA 6492 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA150 : PA 6524 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA151 : PA 6556 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA152 : PA 6588 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA153 : PA 6620 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA154 : PA 6652 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA155 : PA 6684 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA156 : PA 6716 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA157 : PA 6748 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA158 : PA 6780 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA159 : PA 6812 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA160 : PA 6844 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA161 : PA 6876 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA162 : PA 6908 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA163 : PA 6940 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA164 : PA 6972 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA165 : PA 7004 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA166 : PA 7036 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA167 : PA 7068 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA168 : PA 7100 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA169 : PA 7132 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA170 : PA 7164 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA171 : PA 7196 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA172 : PA 7228 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA173 : PA 7260 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA174 : PA 7292 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA175 : PA 7324 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA176 : PA 7356 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA177 : PA 7388 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA178 : PA 7420 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA179 : PA 7452 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA180 : PA 7484 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA181 : PA 7516 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA182 : PA 7548 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA183 : PA 7580 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA184 : PA 7612 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA185 : PA 7644 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA186 : PA 7676 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA187 : PA 7708 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA188 : PA 7740 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA189 : PA 7772 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA190 : PA 7804 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA191 : PA 7836 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA192 : PA 7868 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA193 : PA 7900 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA194 : PA 7932 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA195 : PA 7964 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA196 : PA 7996 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA197 : PA 8028 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA198 : PA 8060 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA199 : PA 8092 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA200 : PA 8124 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA201 : PA 8156 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA202 : PA 8188 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA203 : PA 8220 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA204 : PA 8252 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA205 : PA 8284 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA206 : PA 8316 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA207 : PA 8348 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA208 : PA 8380 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA209 : PA 8412 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA210 : PA 8444 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA211 : PA 8476 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA212 : PA 8508 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA213 : PA 8540 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA214 : PA 8572 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA215 : PA 8604 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA216 : PA 8636 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA217 : PA 8668 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA218 : PA 8700 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA219 : PA 8732 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA220 : PA 8764 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA221 : PA 8796 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA222 : PA 8828 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA223 : PA 8860 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA224 : PA 8892 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA225 : PA 8924 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA226 : PA 8956 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA227 : PA 8988 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA228 : PA 9020 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA229 : PA 9052 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA230 : PA 9084 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA231 : PA 9116 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA232 : PA 9148 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA233 : PA 9180 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA234 : PA 9212 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA235 : PA 9244 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA236 : PA 9276 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA237 : PA 9308 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA238 : PA 9340 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA239 : PA 9372 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA240 : PA 9404 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA241 : PA 9436 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA242 : PA 9468 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA243 : PA 9500 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA244 : PA 9532 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA245 : PA 9564 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA246 : PA 9596 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA247 : PA 9628 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA248 : PA 9660 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA249 : PA 9692 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA250 : PA 9724 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA251 : PA 9756 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA252 : PA 9788 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA253 : PA 9820 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA254 : PA 9852 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def kA255 : PA 9884 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf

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
end A27AHist17

namespace A27AMod68.Q68
open A27AHist17
abbrev E_68 (u : ℕ) := { x : ℕ // x = expRowA u }
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er0 : E_68 44 := by refine ⟨?v, haveI _x : ?v = expRowA 44 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er1 : E_68 61 := by refine ⟨?v, haveI _x : ?v = expRowA 61 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er2 : E_68 48 := by refine ⟨?v, haveI _x : ?v = expRowA 48 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er3 : E_68 72 := by refine ⟨?v, haveI _x : ?v = expRowA 72 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er4 : E_68 50 := by refine ⟨?v, haveI _x : ?v = expRowA 50 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er5 : E_68 46 := by refine ⟨?v, haveI _x : ?v = expRowA 46 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er6 : E_68 67 := by refine ⟨?v, haveI _x : ?v = expRowA 67 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er7 : E_68 65 := by refine ⟨?v, haveI _x : ?v = expRowA 65 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er8 : E_68 59 := by refine ⟨?v, haveI _x : ?v = expRowA 59 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er9 : E_68 74 := by refine ⟨?v, haveI _x : ?v = expRowA 74 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er10 : E_68 55 := by refine ⟨?v, haveI _x : ?v = expRowA 55 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er11 : E_68 63 := by refine ⟨?v, haveI _x : ?v = expRowA 63 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er12 : E_68 53 := by refine ⟨?v, haveI _x : ?v = expRowA 53 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er13 : E_68 57 := by refine ⟨?v, haveI _x : ?v = expRowA 57 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er14 : E_68 68 := by refine ⟨?v, haveI _x : ?v = expRowA 68 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er15 : E_68 70 := by refine ⟨?v, haveI _x : ?v = expRowA 70 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er16 : E_68 60 := by refine ⟨?v, haveI _x : ?v = expRowA 60 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er17 : E_68 45 := by refine ⟨?v, haveI _x : ?v = expRowA 45 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er18 : E_68 64 := by refine ⟨?v, haveI _x : ?v = expRowA 64 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er19 : E_68 56 := by refine ⟨?v, haveI _x : ?v = expRowA 56 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er20 : E_68 66 := by refine ⟨?v, haveI _x : ?v = expRowA 66 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er21 : E_68 62 := by refine ⟨?v, haveI _x : ?v = expRowA 62 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er22 : E_68 51 := by refine ⟨?v, haveI _x : ?v = expRowA 51 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er23 : E_68 49 := by refine ⟨?v, haveI _x : ?v = expRowA 49 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er24 : E_68 75 := by refine ⟨?v, haveI _x : ?v = expRowA 75 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er25 : E_68 58 := by refine ⟨?v, haveI _x : ?v = expRowA 58 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er26 : E_68 71 := by refine ⟨?v, haveI _x : ?v = expRowA 71 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er27 : E_68 47 := by refine ⟨?v, haveI _x : ?v = expRowA 47 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er28 : E_68 69 := by refine ⟨?v, haveI _x : ?v = expRowA 69 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er29 : E_68 73 := by refine ⟨?v, haveI _x : ?v = expRowA 73 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er30 : E_68 52 := by refine ⟨?v, haveI _x : ?v = expRowA 52 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def er31 : E_68 54 := by refine ⟨?v, haveI _x : ?v = expRowA 54 := (by conv => rhs; whnf); ?_⟩; decide +kernel
end A27AMod68.Q68
