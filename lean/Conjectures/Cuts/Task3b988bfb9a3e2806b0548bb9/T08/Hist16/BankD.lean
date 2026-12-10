import Mathlib
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.Hist16.Base
namespace O08DBankD
open O08DHist16
open Finset O08DWords O08DLanes O08DCompact O08DCompare O08DStride4 O08DFourier O08DBinTransfer O08DCountPoly
open O08DHistSwap O08DHistTile O08DEdgeTable O08DShortBridge O08DCenter O08DScale16Edges

noncomputable section

def qsA : List ℕ := [105, 99]
def unitSlotsA : List ℕ := [1, 2, 4, 8, 11, 13, 16, 17, 19, 22, 23, 26, 29, 31, 32, 34, 37, 38, 41, 43, 44, 46, 47, 52, 53, 58, 59, 61, 62, 64, 67, 68, 71, 73, 74, 76, 79, 82, 83, 86, 88, 89, 92, 94, 97, 101, 103, 104, 106, 107, 109, 110, 112, 113, 115, 118, 119, 121, 122, 124, 125, 128, 130, 131, 133, 134, 136, 137, 139, 140, 142, 143, 145, 146, 148, 151, 152, 154, 155, 157, 158, 161, 163, 164, 166, 167, 169, 170, 172, 173, 175, 176, 178, 179, 181, 184, 185, 187, 188, 190, 191, 194, 196, 197, 199, 200, 202, 203]
theorem slotVal_q105 (s sz r : ℕ) (hr : r < 105) : slotVal qsA s sz (0 + r) = cellCount 105 s sz r :=
  slotVal_of_head [] [99] 105 s sz r hr
theorem slotVal_q99 (s sz r : ℕ) (hr : r < 99) : slotVal qsA s sz (105 + r) = cellCount 99 s sz r :=
  slotVal_of_head [105] [] 99 s sz r hr
def r0A (s z : ℕ) : ℕ :=
  Bool.casesOn (Nat.beq z 0)
    (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 105))) 7331559403129590068331208687020758653624765228075687047537011123791632385370343464792392772051104864109916034360063928339045596353810784435313926666640532382851295822842678298180301122938618566718730242107326783353838221723324821405531849499257419595775) (Nat.shiftLeft (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 99))) 26046931378436930758124421057504913270096712196546516251547882077203270460225125279380594534654508948214569963255598595491753131461403769845169359579417304867559209294976619368996399554343023534097519594280807038990979484521392426918608895) 840)) 0

theorem r0A_eq (s z : ℕ) : r0A s z = foldList qsA s z := by
  cases hbz : Nat.beq z 0 with
  | true =>
    have hz : z = 0 := Nat.eq_of_beq_eq_true hbz
    subst hz; unfold r0A; rw [hbz, foldList_zero]
  | false =>
    unfold r0A; rw [hbz]
    have hm0 : (7331559403129590068331208687020758653624765228075687047537011123791632385370343464792392772051104864109916034360063928339045596353810784435313926666640532382851295822842678298180301122938618566718730242107326783353838221723324821405531849499257419595775 : ℕ) = Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 105)) 1 := by decide
    have hm1 : (26046931378436930758124421057504913270096712196546516251547882077203270460225125279380594534654508948214569963255598595491753131461403769845169359579417304867559209294976619368996399554343023534097519594280807038990979484521392426918608895 : ℕ) = Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 99)) 1 := by decide
    have hsh0 : (840 : ℕ) = Nat.mul 8 105 := by decide
    have hz : Nat.shiftLeft 0 (Nat.mul 8 99) = 0 := Nat.zero_shiftLeft _
    have hadd0 : ∀ a : ℕ, Nat.add a 0 = a := Nat.add_zero
    dsimp only [foldList, foldCell, qsA]
    rw [hm0, hm1, hsh0, hz, hadd0]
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
end O08DBankD

namespace O08DBankF
open O08DHist16
open Finset O08DWords O08DLanes O08DCompact O08DCompare O08DStride4 O08DFourier O08DBinTransfer O08DCountPoly
open O08DHistSwap O08DHistTile O08DEdgeTable O08DShortBridge O08DCenter O08DScale16Edges

noncomputable section

def qsA : List ℕ := [57, 55]
def unitSlotsA : List ℕ := [1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 20, 22, 23, 25, 26, 28, 29, 31, 32, 34, 35, 37, 40, 41, 43, 44, 46, 47, 49, 50, 52, 53, 55, 56, 58, 59, 60, 61, 63, 64, 65, 66, 69, 70, 71, 73, 74, 75, 76, 78, 80, 81, 83, 84, 85, 86, 88, 89, 91, 93, 94, 95, 96, 98, 99, 100, 103, 104, 105, 106, 108, 109, 110, 111]
theorem slotVal_q57 (s sz r : ℕ) (hr : r < 57) : slotVal qsA s sz (0 + r) = cellCount 57 s sz r :=
  slotVal_of_head [] [55] 57 s sz r hr
theorem slotVal_q55 (s sz r : ℕ) (hr : r < 55) : slotVal qsA s sz (57 + r) = cellCount 55 s sz r :=
  slotVal_of_head [57] [] 55 s sz r hr
def r0A (s z : ℕ) : ℕ :=
  Bool.casesOn (Nat.beq z 0)
    (Nat.add (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 57))) 186070713419675363980626894819329160794532188335953423432061490990243657757029868371504908982723472783555205531204141550984858016925351935) (Nat.shiftLeft (Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s 55))) 2839213766779714416208296124562517712318911565184836172974571090549372219192960637992933791850638927971728600024477257552869537611775) 456)) 0

theorem r0A_eq (s z : ℕ) : r0A s z = foldList qsA s z := by
  cases hbz : Nat.beq z 0 with
  | true =>
    have hz : z = 0 := Nat.eq_of_beq_eq_true hbz
    subst hz; unfold r0A; rw [hbz, foldList_zero]
  | false =>
    unfold r0A; rw [hbz]
    have hm0 : (186070713419675363980626894819329160794532188335953423432061490990243657757029868371504908982723472783555205531204141550984858016925351935 : ℕ) = Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 57)) 1 := by decide
    have hm1 : (2839213766779714416208296124562517712318911565184836172974571090549372219192960637992933791850638927971728600024477257552869537611775 : ℕ) = Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 55)) 1 := by decide
    have hsh0 : (456 : ℕ) = Nat.mul 8 57 := by decide
    have hz : Nat.shiftLeft 0 (Nat.mul 8 55) = 0 := Nat.zero_shiftLeft _
    have hadd0 : ∀ a : ℕ, Nat.add a 0 = a := Nat.add_zero
    dsimp only [foldList, foldCell, qsA]
    rw [hm0, hm1, hsh0, hz, hadd0]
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
end O08DBankF
