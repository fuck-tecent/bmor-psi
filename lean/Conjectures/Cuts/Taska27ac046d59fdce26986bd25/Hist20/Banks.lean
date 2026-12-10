import Mathlib
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Hist20.Base

namespace A27AHist20
open Finset A27AWords A27ALanes A27ACompact A27ACompare A27AStride4 A27AFourier A27ABinTransfer A27ACountPoly
open A27AHistSwap A27AHistTile A27AEdgeTable A27AShortBridge A27ACenter A27AScale20Edges

noncomputable section



def slotAt (j r : ℕ) : ℕ :=
  if r < 24 then cellCount 24 (clipEdge j + 1) (clipEdge (j + 1) - clipEdge j) r else 0

theorem slotAt_lt (j r : ℕ) (hj1 : 256 * tLo ≤ j) (hj2 : j < 256 * tEnd) : slotAt j r < 16 := by
  unfold slotAt
  split_ifs with hr
  · have hsp := histTile_spec (t := j / 256) (by dsimp only [tLo] at hj1 ⊢; omega) (by dsimp only [tEnd] at hj2 ⊢; omega)
    have hgap := (hsp.2.2.2.2 (j % 256) (Nat.mod_lt j (by decide))).2
    rw [Nat.div_add_mod] at hgap
    exact (count_cap4 (hgap.trans_lt (by decide : maxGap < 336))).trans_lt (by decide)
  · decide

private theorem raw_eq {t : ℕ} (ht1 : tLo ≤ t) (ht2 : t < tEnd) :
    raw t = packed cw 256 (fun b => packed 4 (2 ^ C) (slotAt (256 * t + b))) := by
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
  unfold raw; simp only [bindN_eq]; rw [hlo, hclip, hs0]
  change r8_4_32 (clipEdge (256 * t) + 1) (packed 32 256 (fun i => clipEdge (256 * t + i)))
    (sievedFast4 (clipEdge (256 * t) + 1) (clipEdge (256 * (t + 1)) - clipEdge (256 * t))) = _
  rw [sievedFast4_eq' hspan, show 256 * (t + 1) = 256 * t + 2 ^ 8 by omega, r8_4_32_eq]
  have hh := halves4_32_eq 8 (fun i => clipEdge (256 * t + i)) hcfit hmono
    (fun i hi => (hgap i hi).trans_lt (by decide : maxGap < 336))
  simp only [Nat.add_zero] at hh
  rw [show packed 32 256 (fun i => clipEdge (256 * t + i)) = packed 32 (2 ^ 8) (fun i => clipEdge (256 * t + i)) from rfl, hh]
  rw [show packed cw 256 (fun b => packed 4 (2 ^ C) (slotAt (256 * t + b))) = packed 128 (2 ^ 8) (fun b => packed 4 32 (slotAt (256 * t + b))) from rfl]
  apply same_pack; intro b _
  unfold blockRow4; dsimp only
  have hpad := padded 4 24 32 (cellCount 24 (clipEdge (256 * t + b) + 1) (clipEdge (256 * t + (b + 1)) - clipEdge (256 * t + b))) (by decide)
  rw [← hpad]; apply same_pack; intro r _
  simp only [slotAt, Nat.add_assoc]


private theorem joinTiles_eq : ∀ m t, tLo ≤ t → t + 2 ^ m ≤ tEnd →
    joinTiles m t = packed cw (2 ^ (8 + m)) (fun b => packed 4 (2 ^ C) (slotAt (256 * t + b)))
  | 0, t, ht1, ht2 => by exact raw_eq ht1 (by omega)
  | m + 1, t, ht1, ht2 => by
    unfold joinTiles
    change joinTiles m t + (joinTiles m (t + (1 <<< m)) <<< (cw * 256 * (1 <<< m))) = _
    rw [Nat.one_shiftLeft]
    have hp2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; omega
    have h1 := joinTiles_eq m t ht1 (le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) t) (by rwa [← hp2]))
    have h2 := joinTiles_eq m (t + 2 ^ m) (le_trans ht1 (Nat.le_add_right _ _)) (by rw [hp2] at ht2; omega)
    have hexp : cw * 256 * 2 ^ m = cw * 2 ^ (8 + m) := by rw [pow_add]; ring
    have hdim : 2 ^ (8 + (m + 1)) = 2 ^ (8 + m) + 2 ^ (8 + m) := by
      rw [show 8 + (m + 1) = (8 + m) + 1 by omega, pow_succ]; omega
    have hsh : packed cw (2 ^ (8 + m)) (fun b => packed 4 (2 ^ C) (slotAt (256 * (t + 2 ^ m) + b))) =
        packed cw (2 ^ (8 + m)) (fun b => packed 4 (2 ^ C) (slotAt (256 * t + (2 ^ (8 + m) + b)))) := by
      apply same_pack; intro b _
      apply same_pack; intro r _
      exact congrArg (fun x => slotAt x r) (by rw [pow_add]; ring)
    rw [h1, h2, hexp, shiftLeft_mul_eq, hsh, hdim, packed_split]


theorem bankPack_extractRow {t u : ℕ} (ht1 : tLo ≤ t) (ht2 : t + bankTiles ≤ tEnd) (hu : u < unitSlots.length) :
    extractRow u (bankPack t) = packed 4 bankBins (fun b => slotAt (256 * t + b) (unitSlots.getD u 0)) := by
  have htr := transpose4_eq C B swaps swaps_valid (fun i hi => swaps_rho ⟨i, hi⟩)
    (fun b r => if b < bankBins then slotAt (256 * t + b) r else 0)
    (fun b r => by
      split_ifs with hb
      · exact slotAt_lt _ _ (by dsimp only [tLo] at ht1 ⊢; omega) (by dsimp only [bankTiles, bankBins, tEnd] at ht2 hb ⊢; omega)
      · decide)
  have hj := joinTiles_eq mBank t ht1 ht2
  have hjeq : packed (4 * 2 ^ C) (2 ^ B) (fun b => packed 4 (2 ^ C) (fun r => if b < bankBins then slotAt (256 * t + b) r else 0)) =
      joinTiles mBank t := by
    rw [hj]; apply same_pack; intro b hb; apply same_pack; intro r _
    rw [ite_eq_left (show b < bankBins from hb)]
  rw [hjeq] at htr
  unfold bankPack
  rw [bindN_eq, applySwapsConst_eq, htr, packUnitsW_eq, extractRow_eq]
  have hfit_u : Fits rowBits unitSlots.length (fun j => extractRow (unitSlots.getD j 0) (packed (4 * 2 ^ B) (2 ^ C) (fun r => packed 4 (2 ^ B) (fun b => if b < bankBins then slotAt (256 * t + b) r else 0)))) := fun j _ => by
    dsimp only; rw [extractRow_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [lane_word rowBits unitSlots.length _ hfit_u hu, extractRow_eq]
  have hrlt : unitSlots.getD u 0 < 2 ^ C := by
    have hall : unitSlots.all (fun r => decide (r < 2 ^ C)) = true := by decide
    have hmem : unitSlots.getD u 0 ∈ unitSlots := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]; exact List.getElem_mem hu
    simpa using List.all_eq_true.mp hall _ hmem
  have hrb : rowBits = 4 * 2 ^ B := rfl
  have hbb : 2 ^ B = bankBins := rfl
  have hfit : Fits (4 * 2 ^ B) (2 ^ C) (fun r => packed 4 (2 ^ B) (fun b => if b < bankBins then slotAt (256 * t + b) r else 0)) := fun r _ =>
    packed_bound _ (fun b _ => by
      split_ifs with hb
      · exact slotAt_lt _ _ (by dsimp only [tLo] at ht1 ⊢; omega) (by dsimp only [bankTiles, bankBins, tEnd] at ht2 hb ⊢; omega)
      · decide)
  rw [hrb, lane_word (4 * 2 ^ B) (2 ^ C) _ hfit hrlt, hbb]
  apply same_pack; intro b hb; rw [ite_eq_left hb]

set_option maxRecDepth 65536 in
def k0 : P 13792 := by refine ⟨?v, Eq.trans ?h (seqN_eq biasHiPack.1 (bankPack 13792))⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k1 : P 13856 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k2 : P 13920 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k3 : P 13984 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k4 : P 14048 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k5 : P 14112 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k6 : P 14176 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k7 : P 14240 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k8 : P 14304 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k9 : P 14368 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k10 : P 14432 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k11 : P 14496 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k12 : P 14560 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k13 : P 14624 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k14 : P 14688 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k15 : P 14752 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k16 : P 14816 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k17 : P 14880 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k18 : P 14944 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k19 : P 15008 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k20 : P 15072 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k21 : P 15136 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k22 : P 15200 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k23 : P 15264 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k24 : P 15328 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k25 : P 15392 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k26 : P 15456 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k27 : P 15520 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k28 : P 15584 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k29 : P 15648 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k30 : P 15712 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k31 : P 15776 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k32 : P 15840 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k33 : P 15904 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k34 : P 15968 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k35 : P 16032 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k36 : P 16096 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k37 : P 16160 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k38 : P 16224 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k39 : P 16288 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k40 : P 16352 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k41 : P 16416 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k42 : P 16480 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k43 : P 16544 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k44 : P 16608 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k45 : P 16672 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k46 : P 16736 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k47 : P 16800 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k48 : P 16864 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k49 : P 16928 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k50 : P 16992 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k51 : P 17056 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k52 : P 17120 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k53 : P 17184 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k54 : P 17248 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k55 : P 17312 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k56 : P 17376 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k57 : P 17440 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k58 : P 17504 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k59 : P 17568 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k60 : P 17632 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k61 : P 17696 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k62 : P 17760 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k63 : P 17824 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k64 : P 17888 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k65 : P 17952 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k66 : P 18016 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k67 : P 18080 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k68 : P 18144 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k69 : P 18208 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k70 : P 18272 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k71 : P 18336 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k72 : P 18400 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k73 : P 18464 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k74 : P 18528 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k75 : P 18592 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k76 : P 18656 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k77 : P 18720 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k78 : P 18784 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k79 : P 18848 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k80 : P 18912 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k81 : P 18976 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k82 : P 19040 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k83 : P 19104 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k84 : P 19168 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k85 : P 19232 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k86 : P 19296 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k87 : P 19360 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k88 : P 19424 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k89 : P 19488 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k90 : P 19552 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k91 : P 19616 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k92 : P 19680 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k93 : P 19744 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k94 : P 19808 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k95 : P 19872 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k96 : P 19936 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k97 : P 20000 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k98 : P 20064 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k99 : P 20128 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k100 : P 20192 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k101 : P 20256 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k102 : P 20320 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k103 : P 20384 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k104 : P 20448 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k105 : P 20512 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k106 : P 20576 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k107 : P 20640 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k108 : P 20704 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k109 : P 20768 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k110 : P 20832 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k111 : P 20896 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k112 : P 20960 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k113 : P 21024 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k114 : P 21088 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k115 : P 21152 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k116 : P 21216 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k117 : P 21280 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k118 : P 21344 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k119 : P 21408 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k120 : P 21472 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k121 : P 21536 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k122 : P 21600 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k123 : P 21664 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k124 : P 21728 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k125 : P 21792 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k126 : P 21856 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k127 : P 21920 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k128 : P 21984 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k129 : P 22048 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k130 : P 22112 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k131 : P 22176 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k132 : P 22240 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k133 : P 22304 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k134 : P 22368 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k135 : P 22432 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k136 : P 22496 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k137 : P 22560 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k138 : P 22624 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k139 : P 22688 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k140 : P 22752 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k141 : P 22816 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k142 : P 22880 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k143 : P 22944 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k144 : P 23008 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k145 : P 23072 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k146 : P 23136 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k147 : P 23200 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k148 : P 23264 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k149 : P 23328 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k150 : P 23392 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k151 : P 23456 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k152 : P 23520 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k153 : P 23584 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k154 : P 23648 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k155 : P 23712 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k156 : P 23776 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k157 : P 23840 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k158 : P 23904 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k159 : P 23968 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k160 : P 24032 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k161 : P 24096 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k162 : P 24160 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k163 : P 24224 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k164 : P 24288 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k165 : P 24352 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k166 : P 24416 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k167 : P 24480 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k168 : P 24544 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k169 : P 24608 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k170 : P 24672 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k171 : P 24736 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k172 : P 24800 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k173 : P 24864 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k174 : P 24928 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k175 : P 24992 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k176 : P 25056 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k177 : P 25120 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k178 : P 25184 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k179 : P 25248 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k180 : P 25312 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k181 : P 25376 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k182 : P 25440 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k183 : P 25504 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k184 : P 25568 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k185 : P 25632 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k186 : P 25696 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k187 : P 25760 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k188 : P 25824 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k189 : P 25888 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k190 : P 25952 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k191 : P 26016 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k192 : P 26080 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k193 : P 26144 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k194 : P 26208 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k195 : P 26272 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k196 : P 26336 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k197 : P 26400 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k198 : P 26464 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k199 : P 26528 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k200 : P 26592 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k201 : P 26656 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k202 : P 26720 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k203 : P 26784 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k204 : P 26848 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k205 : P 26912 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k206 : P 26976 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k207 : P 27040 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k208 : P 27104 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k209 : P 27168 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k210 : P 27232 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k211 : P 27296 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k212 : P 27360 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k213 : P 27424 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k214 : P 27488 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k215 : P 27552 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k216 : P 27616 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k217 : P 27680 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k218 : P 27744 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k219 : P 27808 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k220 : P 27872 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k221 : P 27936 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k222 : P 28000 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k223 : P 28064 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k224 : P 28128 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k225 : P 28192 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k226 : P 28256 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k227 : P 28320 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k228 : P 28384 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k229 : P 28448 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k230 : P 28512 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k231 : P 28576 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k232 : P 28640 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k233 : P 28704 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k234 : P 28768 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k235 : P 28832 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k236 : P 28896 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k237 : P 28960 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k238 : P 29024 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k239 : P 29088 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k240 : P 29152 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k241 : P 29216 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k242 : P 29280 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k243 : P 29344 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k244 : P 29408 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k245 : P 29472 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k246 : P 29536 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k247 : P 29600 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k248 : P 29664 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k249 : P 29728 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k250 : P 29792 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k251 : P 29856 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k252 : P 29920 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k253 : P 29984 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k254 : P 30048 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k255 : P 30112 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k256 : P 30176 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k257 : P 30240 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k258 : P 30304 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k259 : P 30368 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k260 : P 30432 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k261 : P 30496 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k262 : P 30560 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k263 : P 30624 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k264 : P 30688 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k265 : P 30752 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k266 : P 30816 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k267 : P 30880 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k268 : P 30944 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k269 : P 31008 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k270 : P 31072 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k271 : P 31136 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k272 : P 31200 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k273 : P 31264 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k274 : P 31328 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k275 : P 31392 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k276 : P 31456 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k277 : P 31520 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k278 : P 31584 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k279 : P 31648 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k280 : P 31712 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k281 : P 31776 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k282 : P 31840 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k283 : P 31904 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k284 : P 31968 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k285 : P 32032 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k286 : P 32096 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k287 : P 32160 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k288 : P 32224 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k289 : P 32288 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k290 : P 32352 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k291 : P 32416 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k292 : P 32480 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k293 : P 32544 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k294 : P 32608 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k295 : P 32672 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k296 : P 32736 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k297 : P 32800 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k298 : P 32864 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k299 : P 32928 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k300 : P 32992 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k301 : P 33056 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k302 : P 33120 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k303 : P 33184 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k304 : P 33248 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k305 : P 33312 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k306 : P 33376 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k307 : P 33440 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k308 : P 33504 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k309 : P 33568 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k310 : P 33632 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k311 : P 33696 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k312 : P 33760 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k313 : P 33824 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k314 : P 33888 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k315 : P 33952 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k316 : P 34016 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k317 : P 34080 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k318 : P 34144 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k319 : P 34208 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k320 : P 34272 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k321 : P 34336 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k322 : P 34400 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k323 : P 34464 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k324 : P 34528 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k325 : P 34592 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k326 : P 34656 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k327 : P 34720 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k328 : P 34784 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k329 : P 34848 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k330 : P 34912 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k331 : P 34976 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k332 : P 35040 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k333 : P 35104 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k334 : P 35168 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k335 : P 35232 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k336 : P 35296 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k337 : P 35360 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k338 : P 35424 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k339 : P 35488 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k340 : P 35552 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k341 : P 35616 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k342 : P 35680 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k343 : P 35744 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k344 : P 35808 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k345 : P 35872 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k346 : P 35936 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k347 : P 36000 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k348 : P 36064 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k349 : P 36128 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k350 : P 36192 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k351 : P 36256 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k352 : P 36320 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k353 : P 36384 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k354 : P 36448 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k355 : P 36512 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k356 : P 36576 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k357 : P 36640 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k358 : P 36704 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k359 : P 36768 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k360 : P 36832 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k361 : P 36896 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k362 : P 36960 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k363 : P 37024 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k364 : P 37088 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k365 : P 37152 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k366 : P 37216 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k367 : P 37280 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k368 : P 37344 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k369 : P 37408 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k370 : P 37472 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k371 : P 37536 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k372 : P 37600 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k373 : P 37664 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k374 : P 37728 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k375 : P 37792 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k376 : P 37856 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k377 : P 37920 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k378 : P 37984 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k379 : P 38048 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k380 : P 38112 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k381 : P 38176 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k382 : P 38240 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k383 : P 38304 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k384 : P 38368 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k385 : P 38432 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k386 : P 38496 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k387 : P 38560 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k388 : P 38624 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k389 : P 38688 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k390 : P 38752 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k391 : P 38816 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k392 : P 38880 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k393 : P 38944 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k394 : P 39008 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k395 : P 39072 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k396 : P 39136 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k397 : P 39200 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k398 : P 39264 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k399 : P 39328 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k400 : P 39392 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k401 : P 39456 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k402 : P 39520 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k403 : P 39584 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k404 : P 39648 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k405 : P 39712 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k406 : P 39776 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k407 : P 39840 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k408 : P 39904 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k409 : P 39968 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k410 : P 40032 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k411 : P 40096 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k412 : P 40160 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k413 : P 40224 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k414 : P 40288 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k415 : P 40352 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k416 : P 40416 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k417 : P 40480 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k418 : P 40544 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k419 : P 40608 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k420 : P 40672 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k421 : P 40736 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k422 : P 40800 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k423 : P 40864 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k424 : P 40928 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k425 : P 40992 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k426 : P 41056 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k427 : P 41120 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k428 : P 41184 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k429 : P 41248 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k430 : P 41312 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k431 : P 41376 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k432 : P 41440 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k433 : P 41504 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k434 : P 41568 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k435 : P 41632 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k436 : P 41696 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k437 : P 41760 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k438 : P 41824 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k439 : P 41888 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k440 : P 41952 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k441 : P 42016 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k442 : P 42080 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k443 : P 42144 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k444 : P 42208 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k445 : P 42272 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k446 : P 42336 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k447 : P 42400 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k448 : P 42464 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k449 : P 42528 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k450 : P 42592 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k451 : P 42656 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k452 : P 42720 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k453 : P 42784 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k454 : P 42848 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k455 : P 42912 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k456 : P 42976 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k457 : P 43040 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k458 : P 43104 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k459 : P 43168 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k460 : P 43232 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k461 : P 43296 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k462 : P 43360 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k463 : P 43424 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k464 : P 43488 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k465 : P 43552 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k466 : P 43616 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k467 : P 43680 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k468 : P 43744 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k469 : P 43808 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k470 : P 43872 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k471 : P 43936 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k472 : P 44000 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k473 : P 44064 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k474 : P 44128 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k475 : P 44192 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k476 : P 44256 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k477 : P 44320 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k478 : P 44384 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k479 : P 44448 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k480 : P 44512 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k481 : P 44576 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k482 : P 44640 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k483 : P 44704 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k484 : P 44768 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k485 : P 44832 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k486 : P 44896 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k487 : P 44960 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k488 : P 45024 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k489 : P 45088 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k490 : P 45152 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k491 : P 45216 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k492 : P 45280 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k493 : P 45344 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k494 : P 45408 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k495 : P 45472 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k496 : P 45536 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k497 : P 45600 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k498 : P 45664 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k499 : P 45728 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k500 : P 45792 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k501 : P 45856 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k502 : P 45920 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k503 : P 45984 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k504 : P 46048 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k505 : P 46112 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k506 : P 46176 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k507 : P 46240 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k508 : P 46304 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k509 : P 46368 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k510 : P 46432 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf
set_option maxRecDepth 65536 in
def k511 : P 46496 := by refine ⟨?v, ?h⟩; case h => conv => rhs; whnf


noncomputable def bS0 : BankTree := N (N (N (N (L k0.1) (L k1.1)) (N (L k2.1) (L k3.1))) (N (N (L k4.1) (L k5.1)) (N (L k6.1) (L k7.1)))) (N (N (N (L k8.1) (L k9.1)) (N (L k10.1) (L k11.1))) (N (N (L k12.1) (L k13.1)) (N (L k14.1) (L k15.1))))
noncomputable def bS1 : BankTree := N (N (N (N (L k16.1) (L k17.1)) (N (L k18.1) (L k19.1))) (N (N (L k20.1) (L k21.1)) (N (L k22.1) (L k23.1)))) (N (N (N (L k24.1) (L k25.1)) (N (L k26.1) (L k27.1))) (N (N (L k28.1) (L k29.1)) (N (L k30.1) (L k31.1))))
noncomputable def bS2 : BankTree := N (N (N (N (L k32.1) (L k33.1)) (N (L k34.1) (L k35.1))) (N (N (L k36.1) (L k37.1)) (N (L k38.1) (L k39.1)))) (N (N (N (L k40.1) (L k41.1)) (N (L k42.1) (L k43.1))) (N (N (L k44.1) (L k45.1)) (N (L k46.1) (L k47.1))))
noncomputable def bS3 : BankTree := N (N (N (N (L k48.1) (L k49.1)) (N (L k50.1) (L k51.1))) (N (N (L k52.1) (L k53.1)) (N (L k54.1) (L k55.1)))) (N (N (N (L k56.1) (L k57.1)) (N (L k58.1) (L k59.1))) (N (N (L k60.1) (L k61.1)) (N (L k62.1) (L k63.1))))
noncomputable def bS4 : BankTree := N (N (N (N (L k64.1) (L k65.1)) (N (L k66.1) (L k67.1))) (N (N (L k68.1) (L k69.1)) (N (L k70.1) (L k71.1)))) (N (N (N (L k72.1) (L k73.1)) (N (L k74.1) (L k75.1))) (N (N (L k76.1) (L k77.1)) (N (L k78.1) (L k79.1))))
noncomputable def bS5 : BankTree := N (N (N (N (L k80.1) (L k81.1)) (N (L k82.1) (L k83.1))) (N (N (L k84.1) (L k85.1)) (N (L k86.1) (L k87.1)))) (N (N (N (L k88.1) (L k89.1)) (N (L k90.1) (L k91.1))) (N (N (L k92.1) (L k93.1)) (N (L k94.1) (L k95.1))))
noncomputable def bS6 : BankTree := N (N (N (N (L k96.1) (L k97.1)) (N (L k98.1) (L k99.1))) (N (N (L k100.1) (L k101.1)) (N (L k102.1) (L k103.1)))) (N (N (N (L k104.1) (L k105.1)) (N (L k106.1) (L k107.1))) (N (N (L k108.1) (L k109.1)) (N (L k110.1) (L k111.1))))
noncomputable def bS7 : BankTree := N (N (N (N (L k112.1) (L k113.1)) (N (L k114.1) (L k115.1))) (N (N (L k116.1) (L k117.1)) (N (L k118.1) (L k119.1)))) (N (N (N (L k120.1) (L k121.1)) (N (L k122.1) (L k123.1))) (N (N (L k124.1) (L k125.1)) (N (L k126.1) (L k127.1))))
noncomputable def bS8 : BankTree := N (N (N (N (L k128.1) (L k129.1)) (N (L k130.1) (L k131.1))) (N (N (L k132.1) (L k133.1)) (N (L k134.1) (L k135.1)))) (N (N (N (L k136.1) (L k137.1)) (N (L k138.1) (L k139.1))) (N (N (L k140.1) (L k141.1)) (N (L k142.1) (L k143.1))))
noncomputable def bS9 : BankTree := N (N (N (N (L k144.1) (L k145.1)) (N (L k146.1) (L k147.1))) (N (N (L k148.1) (L k149.1)) (N (L k150.1) (L k151.1)))) (N (N (N (L k152.1) (L k153.1)) (N (L k154.1) (L k155.1))) (N (N (L k156.1) (L k157.1)) (N (L k158.1) (L k159.1))))
noncomputable def bS10 : BankTree := N (N (N (N (L k160.1) (L k161.1)) (N (L k162.1) (L k163.1))) (N (N (L k164.1) (L k165.1)) (N (L k166.1) (L k167.1)))) (N (N (N (L k168.1) (L k169.1)) (N (L k170.1) (L k171.1))) (N (N (L k172.1) (L k173.1)) (N (L k174.1) (L k175.1))))
noncomputable def bS11 : BankTree := N (N (N (N (L k176.1) (L k177.1)) (N (L k178.1) (L k179.1))) (N (N (L k180.1) (L k181.1)) (N (L k182.1) (L k183.1)))) (N (N (N (L k184.1) (L k185.1)) (N (L k186.1) (L k187.1))) (N (N (L k188.1) (L k189.1)) (N (L k190.1) (L k191.1))))
noncomputable def bS12 : BankTree := N (N (N (N (L k192.1) (L k193.1)) (N (L k194.1) (L k195.1))) (N (N (L k196.1) (L k197.1)) (N (L k198.1) (L k199.1)))) (N (N (N (L k200.1) (L k201.1)) (N (L k202.1) (L k203.1))) (N (N (L k204.1) (L k205.1)) (N (L k206.1) (L k207.1))))
noncomputable def bS13 : BankTree := N (N (N (N (L k208.1) (L k209.1)) (N (L k210.1) (L k211.1))) (N (N (L k212.1) (L k213.1)) (N (L k214.1) (L k215.1)))) (N (N (N (L k216.1) (L k217.1)) (N (L k218.1) (L k219.1))) (N (N (L k220.1) (L k221.1)) (N (L k222.1) (L k223.1))))
noncomputable def bS14 : BankTree := N (N (N (N (L k224.1) (L k225.1)) (N (L k226.1) (L k227.1))) (N (N (L k228.1) (L k229.1)) (N (L k230.1) (L k231.1)))) (N (N (N (L k232.1) (L k233.1)) (N (L k234.1) (L k235.1))) (N (N (L k236.1) (L k237.1)) (N (L k238.1) (L k239.1))))
noncomputable def bS15 : BankTree := N (N (N (N (L k240.1) (L k241.1)) (N (L k242.1) (L k243.1))) (N (N (L k244.1) (L k245.1)) (N (L k246.1) (L k247.1)))) (N (N (N (L k248.1) (L k249.1)) (N (L k250.1) (L k251.1))) (N (N (L k252.1) (L k253.1)) (N (L k254.1) (L k255.1))))
noncomputable def bM0 : BankTree := N (N (N (N (bS0) (bS1)) (N (bS2) (bS3))) (N (N (bS4) (bS5)) (N (bS6) (bS7)))) (N (N (N (bS8) (bS9)) (N (bS10) (bS11))) (N (N (bS12) (bS13)) (N (bS14) (bS15))))
noncomputable def bS16 : BankTree := N (N (N (N (L k256.1) (L k257.1)) (N (L k258.1) (L k259.1))) (N (N (L k260.1) (L k261.1)) (N (L k262.1) (L k263.1)))) (N (N (N (L k264.1) (L k265.1)) (N (L k266.1) (L k267.1))) (N (N (L k268.1) (L k269.1)) (N (L k270.1) (L k271.1))))
noncomputable def bS17 : BankTree := N (N (N (N (L k272.1) (L k273.1)) (N (L k274.1) (L k275.1))) (N (N (L k276.1) (L k277.1)) (N (L k278.1) (L k279.1)))) (N (N (N (L k280.1) (L k281.1)) (N (L k282.1) (L k283.1))) (N (N (L k284.1) (L k285.1)) (N (L k286.1) (L k287.1))))
noncomputable def bS18 : BankTree := N (N (N (N (L k288.1) (L k289.1)) (N (L k290.1) (L k291.1))) (N (N (L k292.1) (L k293.1)) (N (L k294.1) (L k295.1)))) (N (N (N (L k296.1) (L k297.1)) (N (L k298.1) (L k299.1))) (N (N (L k300.1) (L k301.1)) (N (L k302.1) (L k303.1))))
noncomputable def bS19 : BankTree := N (N (N (N (L k304.1) (L k305.1)) (N (L k306.1) (L k307.1))) (N (N (L k308.1) (L k309.1)) (N (L k310.1) (L k311.1)))) (N (N (N (L k312.1) (L k313.1)) (N (L k314.1) (L k315.1))) (N (N (L k316.1) (L k317.1)) (N (L k318.1) (L k319.1))))
noncomputable def bS20 : BankTree := N (N (N (N (L k320.1) (L k321.1)) (N (L k322.1) (L k323.1))) (N (N (L k324.1) (L k325.1)) (N (L k326.1) (L k327.1)))) (N (N (N (L k328.1) (L k329.1)) (N (L k330.1) (L k331.1))) (N (N (L k332.1) (L k333.1)) (N (L k334.1) (L k335.1))))
noncomputable def bS21 : BankTree := N (N (N (N (L k336.1) (L k337.1)) (N (L k338.1) (L k339.1))) (N (N (L k340.1) (L k341.1)) (N (L k342.1) (L k343.1)))) (N (N (N (L k344.1) (L k345.1)) (N (L k346.1) (L k347.1))) (N (N (L k348.1) (L k349.1)) (N (L k350.1) (L k351.1))))
noncomputable def bS22 : BankTree := N (N (N (N (L k352.1) (L k353.1)) (N (L k354.1) (L k355.1))) (N (N (L k356.1) (L k357.1)) (N (L k358.1) (L k359.1)))) (N (N (N (L k360.1) (L k361.1)) (N (L k362.1) (L k363.1))) (N (N (L k364.1) (L k365.1)) (N (L k366.1) (L k367.1))))
noncomputable def bS23 : BankTree := N (N (N (N (L k368.1) (L k369.1)) (N (L k370.1) (L k371.1))) (N (N (L k372.1) (L k373.1)) (N (L k374.1) (L k375.1)))) (N (N (N (L k376.1) (L k377.1)) (N (L k378.1) (L k379.1))) (N (N (L k380.1) (L k381.1)) (N (L k382.1) (L k383.1))))
noncomputable def bS24 : BankTree := N (N (N (N (L k384.1) (L k385.1)) (N (L k386.1) (L k387.1))) (N (N (L k388.1) (L k389.1)) (N (L k390.1) (L k391.1)))) (N (N (N (L k392.1) (L k393.1)) (N (L k394.1) (L k395.1))) (N (N (L k396.1) (L k397.1)) (N (L k398.1) (L k399.1))))
noncomputable def bS25 : BankTree := N (N (N (N (L k400.1) (L k401.1)) (N (L k402.1) (L k403.1))) (N (N (L k404.1) (L k405.1)) (N (L k406.1) (L k407.1)))) (N (N (N (L k408.1) (L k409.1)) (N (L k410.1) (L k411.1))) (N (N (L k412.1) (L k413.1)) (N (L k414.1) (L k415.1))))
noncomputable def bS26 : BankTree := N (N (N (N (L k416.1) (L k417.1)) (N (L k418.1) (L k419.1))) (N (N (L k420.1) (L k421.1)) (N (L k422.1) (L k423.1)))) (N (N (N (L k424.1) (L k425.1)) (N (L k426.1) (L k427.1))) (N (N (L k428.1) (L k429.1)) (N (L k430.1) (L k431.1))))
noncomputable def bS27 : BankTree := N (N (N (N (L k432.1) (L k433.1)) (N (L k434.1) (L k435.1))) (N (N (L k436.1) (L k437.1)) (N (L k438.1) (L k439.1)))) (N (N (N (L k440.1) (L k441.1)) (N (L k442.1) (L k443.1))) (N (N (L k444.1) (L k445.1)) (N (L k446.1) (L k447.1))))
noncomputable def bS28 : BankTree := N (N (N (N (L k448.1) (L k449.1)) (N (L k450.1) (L k451.1))) (N (N (L k452.1) (L k453.1)) (N (L k454.1) (L k455.1)))) (N (N (N (L k456.1) (L k457.1)) (N (L k458.1) (L k459.1))) (N (N (L k460.1) (L k461.1)) (N (L k462.1) (L k463.1))))
noncomputable def bS29 : BankTree := N (N (N (N (L k464.1) (L k465.1)) (N (L k466.1) (L k467.1))) (N (N (L k468.1) (L k469.1)) (N (L k470.1) (L k471.1)))) (N (N (N (L k472.1) (L k473.1)) (N (L k474.1) (L k475.1))) (N (N (L k476.1) (L k477.1)) (N (L k478.1) (L k479.1))))
noncomputable def bS30 : BankTree := N (N (N (N (L k480.1) (L k481.1)) (N (L k482.1) (L k483.1))) (N (N (L k484.1) (L k485.1)) (N (L k486.1) (L k487.1)))) (N (N (N (L k488.1) (L k489.1)) (N (L k490.1) (L k491.1))) (N (N (L k492.1) (L k493.1)) (N (L k494.1) (L k495.1))))
noncomputable def bS31 : BankTree := N (N (N (N (L k496.1) (L k497.1)) (N (L k498.1) (L k499.1))) (N (N (L k500.1) (L k501.1)) (N (L k502.1) (L k503.1)))) (N (N (N (L k504.1) (L k505.1)) (N (L k506.1) (L k507.1))) (N (N (L k508.1) (L k509.1)) (N (L k510.1) (L k511.1))))
noncomputable def bM1 : BankTree := N (N (N (N (bS16) (bS17)) (N (bS18) (bS19))) (N (N (bS20) (bS21)) (N (bS22) (bS23)))) (N (N (N (bS24) (bS25)) (N (bS26) (bS27))) (N (N (bS28) (bS29)) (N (bS30) (bS31))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def qr0a : { x : ℕ // x = assembleExpTree 0 8 0 bM0 } := by refine ⟨?v, haveI _x : ?v = assembleExpTree 0 8 0 bM0 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def qr1a : { x : ℕ // x = assembleExpTree 1 8 0 bM0 } := by refine ⟨?v, haveI _x : ?v = assembleExpTree 1 8 0 bM0 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def qr2a : { x : ℕ // x = assembleExpTree 2 8 0 bM0 } := by refine ⟨?v, haveI _x : ?v = assembleExpTree 2 8 0 bM0 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def qr3a : { x : ℕ // x = assembleExpTree 3 8 0 bM0 } := by refine ⟨?v, haveI _x : ?v = assembleExpTree 3 8 0 bM0 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def qr4a : { x : ℕ // x = assembleExpTree 4 8 0 bM0 } := by refine ⟨?v, haveI _x : ?v = assembleExpTree 4 8 0 bM0 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def qr5a : { x : ℕ // x = assembleExpTree 5 8 0 bM0 } := by refine ⟨?v, haveI _x : ?v = assembleExpTree 5 8 0 bM0 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def qr6a : { x : ℕ // x = assembleExpTree 6 8 0 bM0 } := by refine ⟨?v, haveI _x : ?v = assembleExpTree 6 8 0 bM0 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def qr7a : { x : ℕ // x = assembleExpTree 7 8 0 bM0 } := by refine ⟨?v, haveI _x : ?v = assembleExpTree 7 8 0 bM0 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def qr0b : { x : ℕ // x = assembleExpTree 0 8 256 bM1 } := by refine ⟨?v, haveI _x : ?v = assembleExpTree 0 8 256 bM1 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def qr1b : { x : ℕ // x = assembleExpTree 1 8 256 bM1 } := by refine ⟨?v, haveI _x : ?v = assembleExpTree 1 8 256 bM1 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def qr2b : { x : ℕ // x = assembleExpTree 2 8 256 bM1 } := by refine ⟨?v, haveI _x : ?v = assembleExpTree 2 8 256 bM1 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def qr3b : { x : ℕ // x = assembleExpTree 3 8 256 bM1 } := by refine ⟨?v, haveI _x : ?v = assembleExpTree 3 8 256 bM1 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def qr4b : { x : ℕ // x = assembleExpTree 4 8 256 bM1 } := by refine ⟨?v, haveI _x : ?v = assembleExpTree 4 8 256 bM1 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def qr5b : { x : ℕ // x = assembleExpTree 5 8 256 bM1 } := by refine ⟨?v, haveI _x : ?v = assembleExpTree 5 8 256 bM1 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def qr6b : { x : ℕ // x = assembleExpTree 6 8 256 bM1 } := by refine ⟨?v, haveI _x : ?v = assembleExpTree 6 8 256 bM1 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def qr7b : { x : ℕ // x = assembleExpTree 7 8 256 bM1 } := by refine ⟨?v, haveI _x : ?v = assembleExpTree 7 8 256 bM1 := (by conv => rhs; whnf); ?_⟩; decide +kernel

end
end A27AHist20
