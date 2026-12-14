import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseB1
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseSpecs
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseRank2

namespace Task4791Tiers
open Finset Cyclo43.Words Cyclo43.MomentLaw Low43.LogShort Low43.BinTransfer Polynomial
open Task4791Edges Task4791Bridge Task4791Specs Task4791Rank
open Low43.HistLanes (remainder reach)
open Low43.CommonBands (repeatBits)
open Low43.HistSwap (dswap swapMask applySwaps ValidL rho tgt)
open scoped Polynomial
def load {α : Type} (x : ℕ) (f : ℕ → α) : α := if Nat.beq x 0 then f 0 else f x
theorem load_eq {α : Type} (x : ℕ) (f : ℕ → α) : load x f = f x := by
  unfold load; split_ifs with h
  · rw [Nat.eq_of_beq_eq_true h]
  · rfl
def loadPair {α : Type} (p : ℕ × ℕ) (k : ℕ × ℕ → α) : α :=
  load p.1 fun a => load p.2 fun b => k (a, b)
theorem loadPair_eq {α : Type} (p : ℕ × ℕ) (k : ℕ × ℕ → α) : loadPair p k = k p := by
  rcases p with ⟨a, b⟩; simp [loadPair, load_eq]
def loadQuad {α : Type} (q : ℕ × ℕ × ℕ × ℕ) (k : ℕ × ℕ × ℕ × ℕ → α) : α :=
  load q.1 fun a => load q.2.1 fun b => load q.2.2.1 fun c => load q.2.2.2 fun d => k (a, b, c, d)
theorem loadQuad_eq {α : Type} (q : ℕ × ℕ × ℕ × ℕ) (k : ℕ × ℕ × ℕ × ℕ → α) : loadQuad q k = k q := by
  rcases q with ⟨a, b, c, d⟩; simp [loadQuad, load_eq]
def loadList {α : Type} : List ℕ → (List ℕ → α) → α
  | [], k => k []
  | x :: xs, k => load x fun x' => loadList xs fun xs' => k (x' :: xs')
theorem loadList_eq {α : Type} : ∀ (xs : List ℕ) (k : List ℕ → α), loadList xs k = k xs
  | [], _ => rfl
  | x :: xs, k => by unfold loadList; rw [load_eq, loadList_eq]
def loadPairList {α : Type} : List (ℕ × ℕ) → (List (ℕ × ℕ) → α) → α
  | [], k => k []
  | (a, b) :: xs, k => load a fun a => load b fun b => loadPairList xs fun xs => k ((a, b) :: xs)
theorem loadPairList_eq {α : Type} : ∀ (xs : List (ℕ × ℕ)) (k : List (ℕ × ℕ) → α), loadPairList xs k = k xs
  | [], _ => rfl
  | (a, b) :: xs, k => by unfold loadPairList; rw [load_eq, load_eq, loadPairList_eq]
def loadTripleList {α : Type} : List (ℕ × ℕ × ℕ) → (List (ℕ × ℕ × ℕ) → α) → α
  | [], k => k []
  | (a, b, c) :: xs, k => load a fun a => load b fun b => load c fun c => loadTripleList xs fun xs => k ((a, b, c) :: xs)
theorem loadTripleList_eq {α : Type} : ∀ (xs : List (ℕ × ℕ × ℕ)) (k : List (ℕ × ℕ × ℕ) → α), loadTripleList xs k = k xs
  | [], _ => rfl
  | (a, b, c) :: xs, k => by unfold loadTripleList; rw [load_eq, load_eq, load_eq, loadTripleList_eq]
def loadQuadList {α : Type} : List (ℕ × ℕ × ℕ × ℕ) → (List (ℕ × ℕ × ℕ × ℕ) → α) → α
  | [], k => k []
  | q :: qs, k => loadQuad q fun q' => loadQuadList qs fun qs' => k (q' :: qs')
theorem loadQuadList_eq {α : Type} : ∀ (qs : List (ℕ × ℕ × ℕ × ℕ)) (k : List (ℕ × ℕ × ℕ × ℕ) → α),
    loadQuadList qs k = k qs
  | [], _ => rfl
  | q :: qs, k => by unfold loadQuadList; rw [loadQuad_eq, loadQuadList_eq]
def loadBoolNat {α : Type} (p : Bool × ℕ) (k : Bool × ℕ → α) : α :=
  match p.1 with
  | true => load p.2 fun v => k (true, v)
  | false => load p.2 fun v => k (false, v)
theorem loadBoolNat_eq {α : Type} (p : Bool × ℕ) (k : Bool × ℕ → α) : loadBoolNat p k = k p := by
  rcases p with ⟨b, v⟩; cases b <;> simp [loadBoolNat, load_eq]
def loadBoolNatList {α : Type} : List (Bool × ℕ) → (List (Bool × ℕ) → α) → α
  | [], k => k []
  | p :: ps, k => loadBoolNat p fun p' => loadBoolNatList ps fun ps' => k (p' :: ps')
theorem loadBoolNatList_eq {α : Type} : ∀ (ps : List (Bool × ℕ)) (k : List (Bool × ℕ) → α),
    loadBoolNatList ps k = k ps
  | [], _ => rfl
  | p :: ps, k => by unfold loadBoolNatList; rw [loadBoolNat_eq, loadBoolNatList_eq]
def loadTower7 {α : Type} (t : Cyclo43.CycloToom.Tower7) (k : Cyclo43.CycloToom.Tower7 → α) : α :=
  loadList t.p1 fun p1 => loadList t.p2 fun p2 => loadList t.p3 fun p3 =>
  loadList t.p4 fun p4 => loadList t.p5 fun p5 => loadList t.p6 fun p6 =>
  loadList t.p7 fun p7 => k ⟨p1, p2, p3, p4, p5, p6, p7⟩
theorem loadTower7_eq {α : Type} (t : Cyclo43.CycloToom.Tower7) (k : Cyclo43.CycloToom.Tower7 → α) :
    loadTower7 t k = k t := by
  rcases t with ⟨p1, p2, p3, p4, p5, p6, p7⟩; simp [loadTower7, loadList_eq]
def patFastL (w x : ℕ) : ℕ → ℕ
  | 0 => x
  | k + 1 => load (patFastL w x k) fun z => z + (z <<< (w * (1 <<< k)))
private theorem patFastL_eq (w x : ℕ) : ∀ k, patFastL w x k = patFast w x k
  | 0 => rfl
  | k + 1 => by unfold patFastL patFast; rw [load_eq, force_eq, patFastL_eq]
def pat1L (w g : ℕ) : ℕ := patFastL w 1 g
def patMaskL (w b g : ℕ) : ℕ := patFastL w ((1 <<< b) - 1) g
theorem pat1L_eq (w g : ℕ) : pat1L w g = pat1 w g := patFastL_eq w 1 g
theorem patMaskL_eq (w b g : ℕ) : patMaskL w b g = patMask w b g := patFastL_eq w ((1 <<< b) - 1) g
def mkSpreadMasksGoL (d w p : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | k + 1 =>
    let m := 1 <<< k
    load (patMaskL (2 * p * m) (w * m) (d - (k + 1))) fun b =>
      ((p - w) * m, b) :: mkSpreadMasksGoL d w p k
def mkSpreadMasksL (d w p : ℕ) : List (ℕ × ℕ) := mkSpreadMasksGoL d w p d
theorem mkSpreadMasksL_eq (d w p : ℕ) : mkSpreadMasksL d w p = mkSpreadMasks d w p := by
  unfold mkSpreadMasksL mkSpreadMasks
  suffices ∀ k, mkSpreadMasksGoL d w p k = mkSpreadMasksGo d w p k from this d
  intro k; induction k with
  | zero => rfl
  | succ k ih => unfold mkSpreadMasksGoL mkSpreadMasksGo; rw [load_eq, force_eq, patMaskL_eq, ih]
def mkCompactMasksL : ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | 0, _, _ => []
  | d + 1, w, h =>
    load (patMaskL (2 * w) h d) fun b =>
      (w, h, b) :: mkCompactMasksL d (2 * w) (2 * h)
theorem mkCompactMasksL_eq : ∀ d w h, mkCompactMasksL d w h = mkCompactMasks d w h
  | 0, _, _ => rfl
  | d + 1, w, h => by unfold mkCompactMasksL mkCompactMasks; rw [load_eq, force_eq, patMaskL_eq, mkCompactMasksL_eq]
private theorem histOnes_eq (p n : ℕ) : Low43.HistLanes.ones p n = Cyclo43.Words.ones p n := rfl
theorem repeatBits_packed {p n x : ℕ} (hp : 0 < p) :
    repeatBits p n x = packed p n (fun _ => x) := by
  rw [Low43.CommonBands.repeat_eq p n x hp, histOnes_eq, ones_eq p n hp, scale_pack]
  exact pack_congr p n fun _ _ => Nat.mul_one x
theorem repeatBits_mask {p n b : ℕ} (hp : 0 < p) :
    repeatBits p n ((1 <<< b) - 1) = mask p n b := by
  rw [Low43.CommonBands.repeat_eq p n _ hp, histOnes_eq, Cyclo43.Words.mask, Nat.mul_comm]
theorem packed_and_pref_l {w n m : ℕ} (hw : 0 < w) (hmn : m ≤ n)
    (f : ℕ → ℕ) (fit : Fits w n f) :
    packed w n f &&& ((1 <<< (w * m)) - 1) = packed w m f := by
  simpa only [Nat.mul_zero, Nat.shiftRight_zero, Nat.zero_add] using
    packed_slice_range hw (show 0 + m ≤ n by omega) f fit
theorem packed_pad_zero (w n m : ℕ) (hnm : n ≤ m) (f : ℕ → ℕ) :
    packed w n f = packed w m (fun i => if i < n then f i else 0) := by
  unfold packed word
  have hsplit : m = n + (m - n) := (Nat.add_sub_cancel' hnm).symm
  conv_rhs => rw [hsplit, Finset.sum_range_add]
  have h1 : ∑ i ∈ range n, (if i < n then f i else 0) * (2 ^ w) ^ i = ∑ i ∈ range n, f i * (2 ^ w) ^ i :=
    Finset.sum_congr rfl fun i hi => by rw [ite_eq_left (Finset.mem_range.mp hi)]
  have h2 : ∑ i ∈ range (m - n), (if n + i < n then f (n + i) else 0) * (2 ^ w) ^ (n + i) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [ite_eq_right (by omega), Nat.zero_mul]
  rw [h1, h2, Nat.add_zero]
theorem packed_interleave (w nHalf : ℕ) (fE fO : ℕ → ℕ) :
    packed (2 * w) nHalf fE + (packed (2 * w) nHalf fO <<< w) =
      packed w (2 * nHalf) (fun i => if i % 2 = 0 then fE (i / 2) else fO (i / 2)) := by
  induction nHalf with
  | zero => simp [packed, word]
  | succ k ih =>
    have h2s : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    unfold packed word at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.shiftLeft_eq, Nat.add_mul,
      h2s, Finset.sum_range_succ, Finset.sum_range_succ]
    have hev : (2 * k) % 2 = 0 := by omega
    have hod : (2 * k + 1) % 2 ≠ 0 := by omega
    have hd1 : (2 * k) / 2 = k := by omega
    have hd2 : (2 * k + 1) / 2 = k := by omega
    simp only [hev, hod, hd1, hd2, ite_true, ite_false]
    have hp1 : (2 ^ (2 * w)) ^ k = (2 ^ w) ^ (2 * k) := by rw [← pow_mul, ← pow_mul]; ring_nf
    rw [Nat.shiftLeft_eq] at ih
    calc _ = (∑ i ∈ range k, fE i * (2 ^ (2 * w)) ^ i + (∑ i ∈ range k, fO i * (2 ^ (2 * w)) ^ i) * 2 ^ w) +
             fE k * (2 ^ (2 * w)) ^ k + fO k * ((2 ^ (2 * w)) ^ k * 2 ^ w) := by ring
      _ = _ := by rw [ih, hp1, ← pow_succ]
set_option maxRecDepth 20000 in
private theorem sbMaxGap_r2_lt15 :
    (List.range 4).all (fun t => (List.range 221).all (fun k => decide (sbMaxGap t (320 + k) < 2 ^ 15))) = true := by decide +kernel
theorem count_one_lt_2p15 {tk d c i : ℕ} (htk : tk < 4) (hi : i < tierN1 tk) :
    Low43.BinTransfer.count d Bval (logBin (tierR tk)) 1 c (tierO tk + i) < 2 ^ 15 := by
  have hle1 : Low43.BinTransfer.count d Bval (logBin (tierR tk)) 1 c (tierO tk + i) ≤
      Low43.BinTransfer.count 1 Bval (logBin (tierR tk)) 1 0 (tierO tk + i) := by
    rw [count_one_eq_card, count_one_eq_card]
    exact Finset.card_le_card (fun m hm => by
      simp only [mem_filter] at hm ⊢
      exact ⟨hm.1, hm.2.1, hm.2.2.1, show m % 1 = 0 % 1 by rw [Nat.mod_one, Nat.mod_one]⟩)
  have h1 := (oddCellCount_eq_count (tk := tk) (f := 1) (c := 0) (b := tierO tk + i)
    htk (by decide) (by decide) (by decide) (by omega) (by omega)).symm
  have hoc : oddCellCount 1 (oddEdgeC (2 ^ tk * (tierO tk + i)))
      (oddEdgeC (2 ^ tk * (tierO tk + i + 1)) - oddEdgeC (2 ^ tk * (tierO tk + i))) (oddIdx 1 0) ≤
      oddEdgeC (2 ^ tk * (tierO tk + i + 1)) - oddEdgeC (2 ^ tk * (tierO tk + i)) := by
    unfold oddCellCount
    calc ((range _).filter _).card ≤ (range _).card := Finset.card_filter_le _ _
      _ = _ := Finset.card_range _
  have hskip := tierSkip_spec htk
  set g := 14 - tk
  set binOff := tierSkip tk + i
  set idx := binOff / 2 ^ g
  set off := binOff % 2 ^ g
  have hbin_lt : binOff < 2 ^ g * 541 := by
    have : tierSkip tk + tierN1 tk ≤ 2 ^ (14 - tk) * 541 := by interval_cases tk <;> decide
    omega
  have hidx541 : idx < 541 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos g)).mpr (by rw [Nat.mul_comm]; exact hbin_lt)
  have hoff : off < 2 ^ g := Nat.mod_lt binOff (Nat.two_pow_pos g)
  have hpow : 2 ^ tk * 2 ^ g = 16384 := by rw [← pow_add, show tk + g = 14 by omega]; decide
  have hdm := Nat.div_add_mod binOff (2 ^ g)
  have he1 : 2 ^ tk * (tierO tk + i) = 16384 * (123 + idx) + 2 ^ tk * off := by
    have ho : 2 ^ tk * tierO tk = 16384 * 123 + 2 ^ tk * tierSkip tk := by
      calc 2 ^ tk * tierO tk = 2 ^ tk * (123 * 2 ^ g + tierSkip tk) := by rw [hskip.1]
        _ = 123 * (2 ^ tk * 2 ^ g) + 2 ^ tk * tierSkip tk := by ring
        _ = 16384 * 123 + 2 ^ tk * tierSkip tk := by rw [hpow]
    have : 2 ^ tk * (tierO tk + i) = 16384 * 123 + 2 ^ tk * binOff := by
      calc 2 ^ tk * (tierO tk + i) = 2 ^ tk * tierO tk + 2 ^ tk * i := by ring
        _ = 16384 * 123 + 2 ^ tk * tierSkip tk + 2 ^ tk * i := by rw [ho]
        _ = 16384 * 123 + 2 ^ tk * (tierSkip tk + i) := by ring
    rw [this, ← hdm, Nat.mul_add, ← Nat.mul_assoc, hpow]; ring
  have he2 : 2 ^ tk * (tierO tk + i + 1) = 16384 * (123 + idx) + 2 ^ tk * (off + 1) := by
    calc 2 ^ tk * (tierO tk + i + 1) = 2 ^ tk * (tierO tk + i) + 2 ^ tk := by ring
      _ = 16384 * (123 + idx) + 2 ^ tk * off + 2 ^ tk := by rw [he1]
      _ = 16384 * (123 + idx) + 2 ^ tk * (off + 1) := by ring
  have hgap_lt : oddEdgeC (2 ^ tk * (tierO tk + i + 1)) - oddEdgeC (2 ^ tk * (tierO tk + i)) < 2 ^ 15 := by
    by_cases h320 : idx < 320
    · have hr1 := r1_gap_le_pow htk h320 hoff
      rw [← he1, ← he2] at hr1
      have h2' : 2 ^ tk ≤ 8 := Nat.pow_le_pow_right (by decide : 0 < 2) (show tk ≤ 3 by omega)
      omega
    · have hgap := baseGapC_le htk hidx541 hoff
      rw [← he1, ← he2] at hgap
      have hsub := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp sbMaxGap_r2_lt15 tk (List.mem_range.mpr htk)) (idx - 320) (List.mem_range.mpr (show idx - 320 < 221 by omega)))
      rw [show 320 + (idx - 320) = idx by omega] at hsub
      omega
  omega
def applySpreadL : List (ℕ × ℕ) → ℕ → ℕ
  | [], x => x
  | (sh, b) :: rest, x => load x fun x => load (x &&& b) fun lo => applySpreadL rest (lo + ((x - lo) <<< sh))
theorem applySpreadL_eq : ∀ L x, applySpreadL L x = applySpreadMasks L x
  | [], _ => rfl
  | (sh, b) :: rest, x => by unfold applySpreadL applySpreadMasks; rw [load_eq, load_eq, force_eq, force_eq, applySpreadL_eq]
def applyCompactL : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], x => x
  | (w, h, b) :: rest, x => load x fun x => applyCompactL rest ((x &&& b) + (((x >>> w) &&& b) <<< h))
theorem applyCompactL_eq : ∀ L x, applyCompactL L x = applyCompactMasks L x
  | [], _ => rfl
  | (w, h, b) :: rest, x => by unfold applyCompactL applyCompactMasks; rw [load_eq, force_eq, applyCompactL_eq]
def dswapL (s m x : ℕ) : ℕ :=
  load (((x >>> s) ^^^ x) &&& m) fun t => (x ^^^ t) ^^^ (t <<< s)
theorem dswapL_eq (s m x : ℕ) : dswapL s m x = dswap s m x := by
  unfold dswapL dswap; rw [load_eq]; rfl
def applySwapsL : List (ℕ × ℕ) → ℕ → ℕ
  | [], x => x
  | (s, m) :: rest, x => load x fun x => applySwapsL rest (dswapL s m x)
theorem applySwapsL_eq : ∀ L x, applySwapsL L x = applyPreSwaps L x
  | [], _ => rfl
  | (s, m) :: rest, x => by unfold applySwapsL applyPreSwaps; rw [load_eq, force_eq, dswapL_eq, applySwapsL_eq]
def reachL (p op e : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x =>
    load x fun x => load ((e >>> k) &&& op) fun bit => load (x &&& ((bit <<< p) - bit)) fun mv =>
      reachL p op e k (x - mv + (mv <<< (1 <<< k)))
theorem reachL_eq (p op e : ℕ) : ∀ k x, reachL p op e k x = reachF p op e k x
  | 0, _ => rfl
  | k + 1, x => by unfold reachL reachF; rw [load_eq, load_eq, load_eq, force_eq, force_eq, force_eq, reachL_eq]
theorem packed_concat_f (w n1 n2 N : ℕ) (hN : n1 + n2 = N) (f : ℕ → ℕ) :
    packed w n1 f + (packed w n2 (fun i => f (n1 + i)) <<< (w * n1)) = packed w N f := by
  subst hN; rw [Nat.shiftLeft_eq, pow_mul, Nat.mul_comm _ ((2 ^ w) ^ n1)]
  exact (Cyclo43.Words.split (2 ^ w) n1 n2 f).symm
theorem packed_andL {w n : ℕ} (hw : 0 < w) (f g : ℕ → ℕ) (hf : Fits w n f) (hg : Fits w n g) :
    packed w n f &&& packed w n g = packed w n (fun i => f i &&& g i) :=
  Low43.Words.word_and hw f g hf hg
theorem packed_testBit_cd {w n : ℕ} (hw : 0 < w) (f : ℕ → ℕ) (hf : Fits w n f) (k : ℕ) :
    (packed w n f).testBit k = (decide (k / w < n) && (f (k / w)).testBit (k % w)) := by
  by_cases h : k / w < n
  · rw [decide_eq_true h, Bool.true_and]
    have hl := lane_word w n f hf h
    have htb := congrArg (fun z : ℕ => z.testBit (k % w)) hl
    rw [lane, Nat.testBit_mod_two_pow, decide_eq_true (Nat.mod_lt k hw), Bool.true_and,
      Nat.testBit_shiftRight, Nat.div_add_mod] at htb
    exact htb
  · rw [decide_eq_false h, Bool.false_and]
    have hge : w * n ≤ k := by
      have h1 := Nat.div_add_mod k w
      have h2 : w * n ≤ w * (k / w) := Nat.mul_le_mul_left w (Nat.le_of_not_lt h)
      omega
    exact Nat.testBit_lt_two_pow ((packed_lt w n f hf).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
def spreadTreeL (g w1 w2 : ℕ) (sm : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, nc, x =>
    if nc = 0 then 0
    else if nc = 1 then applySpreadL sm x
    else
      let mid := nc / 2; let blk := 1 <<< g
      load (x &&& ((1 <<< (w1 * blk * mid)) - 1)) fun xL =>
      load (x >>> (w1 * blk * mid)) fun xR =>
      load (spreadTreeL g w1 w2 sm fuel mid xL) fun yL =>
      load (spreadTreeL g w1 w2 sm fuel (nc - mid) xR) fun yR =>
        yL + (yR <<< (w2 * blk * mid))
theorem spreadTreeL_eq (g : ℕ) {w1 w2 : ℕ} (hw1 : 0 < w1) (hw : w1 ≤ w2) :
    ∀ fuel nc len (f : ℕ → ℕ), nc ≤ fuel → len ≤ 2 ^ g * nc → Fits w1 len f →
      spreadTreeL g w1 w2 (mkSpreadMasks g w1 w2) fuel nc (packed w1 len f) = packed w2 len f
  | 0, nc, len, _, hnf, hln, _ => by
    have h0 : nc = 0 := by omega
    subst h0; have hl0 : len = 0 := by omega
    subst hl0; simp [spreadTreeL, packed, word]
  | fuel + 1, nc, len, f, hnf, hln, hfit => by
    unfold spreadTreeL
    by_cases h0 : nc = 0
    · subst h0; have hl0 : len = 0 := by omega
      subst hl0; simp [packed, word]
    · rw [ite_eq_right h0]
      by_cases h1 : nc = 1
      · subst h1; rw [ite_eq_left rfl, applySpreadL_eq]
        have hpad : ∀ w, packed w len f = packed w (2 ^ g) (fun i => if i < len then f i else 0) := fun w => by
          unfold packed word
          have hsp : 2 ^ g = len + (2 ^ g - len) := by rw [Nat.mul_one] at hln; omega
          conv_rhs => rw [hsp, Finset.sum_range_add]
          have hz : ∑ x ∈ range (2 ^ g - len), (if len + x < len then f (len + x) else 0) * (2 ^ w) ^ (len + x) = 0 :=
            Finset.sum_eq_zero fun x _ => by simp [show ¬ len + x < len by omega]
          rw [hz, Nat.add_zero]; exact sum_congr rfl fun i hi => by simp [mem_range.mp hi]
        rw [hpad w1, hpad w2]
        exact applySpreadMasks_eq g w1 w2 hw1 hw _ (fun i _ => by split_ifs with h; exact hfit i h; exact Nat.two_pow_pos _)
      · rw [ite_eq_right h1, load_eq, load_eq, load_eq, load_eq, show (1 <<< g) = 2 ^ g by rw [Nat.one_shiftLeft]]
        set mid := nc / 2; set blk := 2 ^ g
        have hblk : 0 < blk := Nat.two_pow_pos g
        have hmpos : 0 < mid := Nat.div_pos (by omega) (by decide)
        have hmlt : mid < nc := Nat.div_lt_self (by omega) (by decide)
        by_cases hle : blk * mid ≤ len
        · have hlo : packed w1 len f &&& ((1 <<< (w1 * blk * mid)) - 1) = packed w1 (blk * mid) f := by
            have hs := packed_slice_range (w := w1) (N := len) (off := 0) (len := blk * mid) hw1 (by omega) f hfit
            simpa only [Nat.mul_zero, Nat.shiftRight_zero, Nat.zero_add, Nat.mul_assoc] using hs
          have hhi : packed w1 len f >>> (w1 * blk * mid) = packed w1 (len - blk * mid) (fun i => f (blk * mid + i)) := by
            have hs := packed_slice_range (w := w1) (N := len) (off := blk * mid) (len := len - blk * mid) hw1 (by omega) f hfit
            have hlt : packed w1 len f >>> (w1 * blk * mid) < 2 ^ (w1 * (len - blk * mid)) := by
              rw [Nat.shiftRight_eq_div_pow]
              apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
              rw [← pow_add, show w1 * (len - blk * mid) + w1 * blk * mid = w1 * len by
                rw [Nat.mul_assoc, ← Nat.mul_add, Nat.sub_add_cancel hle]]
              exact packed_lt w1 len f hfit
            rw [← Nat.mod_eq_of_lt hlt, ← Nat.and_two_pow_sub_one_eq_mod, ← Nat.one_shiftLeft]
            simpa only [Nat.mul_assoc] using hs
          rw [hlo, hhi,
            spreadTreeL_eq g hw1 hw fuel mid (blk * mid) f (by omega) le_rfl (fun i hi => hfit i (by omega)),
            spreadTreeL_eq g hw1 hw fuel (nc - mid) (len - blk * mid)
              (fun i => f (blk * mid + i)) (by omega) (by rw [Nat.mul_sub]; exact Nat.sub_le_sub_right hln _) (fun i hi => hfit _ (by omega)),
            Nat.mul_assoc w2 blk mid]
          exact packed_concat_f w2 (blk * mid) (len - blk * mid) len (by omega) f
        · have hlt_w1 : packed w1 len f < 2 ^ (w1 * blk * mid) :=
            (packed_lt w1 len f hfit).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by
              rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left w1 (by omega)))
          have hlo : packed w1 len f &&& ((1 <<< (w1 * blk * mid)) - 1) = packed w1 len f := by
            rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt_w1]
          have hhi : packed w1 len f >>> (w1 * blk * mid) = 0 := by
            rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt_w1]
          have hz : (0 : ℕ) = packed w1 0 (fun _ => 0) := by simp [packed, word]
          rw [hlo, hhi, spreadTreeL_eq g hw1 hw fuel mid len f (by omega) (by dsimp only [blk] at hle; omega) hfit]
          conv_lhs => rw [hz, spreadTreeL_eq g hw1 hw fuel (nc - mid) 0 (fun _ => 0) (by omega) (by omega) (fun _ h => by omega)]
          simp [packed, word]
def spreadG (g w1 w2 len x : ℕ) : ℕ :=
  if w1 = w2 then x
  else
    let blk := 1 <<< g
    let nc := (len + blk - 1) / blk
    loadPairList (mkSpreadMasksL g w1 w2) fun sm =>
      spreadTreeL g w1 w2 sm nc nc x
theorem spreadG_eq (g : ℕ) {w1 w2 len : ℕ} (hw1 : 0 < w1) (hw : w1 ≤ w2) (f : ℕ → ℕ) (hfit : Fits w1 len f) :
    spreadG g w1 w2 len (packed w1 len f) = packed w2 len f := by
  unfold spreadG; by_cases h : w1 = w2
  · subst h; simp
  · rw [ite_eq_right h, loadPairList_eq, mkSpreadMasksL_eq, Nat.one_shiftLeft]
    have hbd : len ≤ 2 ^ g * ((len + 2 ^ g - 1) / 2 ^ g) := by
      have hpos : 0 < 2 ^ g := Nat.two_pow_pos g
      have hdm := Nat.div_add_mod (len + 2 ^ g - 1) (2 ^ g)
      have hlt := Nat.mod_lt (len + 2 ^ g - 1) hpos
      omega
    exact spreadTreeL_eq g hw1 hw _ _ len f le_rfl hbd hfit
def pairCompactTreeL (g w1 w2 mLo : ℕ) (cm : List (ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, nc, x =>
    if nc = 0 then 0
    else if nc = 1 then
      load ((x &&& mLo) + ((x >>> w1) &&& mLo)) fun s => applyCompactL cm s
    else
      let mid := nc / 2; let blk := 1 <<< g
      load (x &&& ((1 <<< (2 * w1 * blk * mid)) - 1)) fun xL =>
      load (x >>> (2 * w1 * blk * mid)) fun xR =>
      load (pairCompactTreeL g w1 w2 mLo cm fuel mid xL) fun yL =>
      load (pairCompactTreeL g w1 w2 mLo cm fuel (nc - mid) xR) fun yR =>
        yL + (yR <<< (w2 * blk * mid))
theorem pairCompactTreeL_eq (g : ℕ) {w1 w2 : ℕ} (hw1 : 0 < w1) (hw2 : 0 < w2) (hw : w2 ≤ 2 * w1) :
    ∀ fuel nc len (f : ℕ → ℕ), nc ≤ fuel → len ≤ 2 ^ g * nc →
      Fits w1 (2 * len) f → (∀ i < len, f (2 * i) + f (2 * i + 1) < 2 ^ w2) →
      pairCompactTreeL g w1 w2 (patMask (2 * w1) w1 g) (mkCompactMasks g (2 * w1) w2) fuel nc
        (packed w1 (2 * len) f) = packed w2 len (fun i => f (2 * i) + f (2 * i + 1))
  | 0, nc, len, _, hnf, hln, _, _ => by
    have h0 : nc = 0 := by omega
    subst h0; have hl0 : len = 0 := by omega
    subst hl0; simp [pairCompactTreeL, packed, word]
  | fuel + 1, nc, len, f, hnf, hln, hfit, hsum => by
    unfold pairCompactTreeL
    by_cases h0 : nc = 0
    · subst h0; have hl0 : len = 0 := by omega
      subst hl0; simp [packed, word]
    · rw [ite_eq_right h0]
      by_cases h1 : nc = 1
      · subst h1; rw [ite_eq_left rfl, load_eq, applyCompactL_eq]
        have hlenG : len ≤ 2 ^ g := by rw [Nat.mul_one] at hln; omega
        let gv : ℕ → ℕ := fun i => if i < len then f (2 * i) + f (2 * i + 1) * 2 ^ w1 else 0
        have hpairs : packed w1 (2 * len) f = packed (2 * w1) (2 ^ g) gv := by
          change Low43.HistLanes.packed w1 (2 * len) f = _
          rw [Low43.HistLanes.pairs w1 len f]
          change packed (2 * w1) len _ = _
          unfold packed word
          have hsp : 2 ^ g = len + (2 ^ g - len) := by omega
          conv_rhs => rw [hsp, Finset.sum_range_add]
          have hz : ∑ x ∈ range (2 ^ g - len), gv (len + x) * (2 ^ (2 * w1)) ^ (len + x) = 0 :=
            Finset.sum_eq_zero fun x _ => by simp [gv, show ¬ len + x < len by omega]
          rw [hz, Nat.add_zero]; exact sum_congr rfl fun i hi => by simp [gv, mem_range.mp hi]
        have hgv_fit : Fits (2 * w1) (2 ^ g) gv := fun i _ => by
          dsimp only [gv]; split_ifs with hi
          · exact pair_bound le_rfl (hfit (2 * i) (by omega)) (hfit (2 * i + 1) (by omega))
          · exact Nat.two_pow_pos _
        rw [hpairs, patMask_eq (2 * w1) w1 g (by omega),
          packed_and_mask (by omega) (by omega) gv hgv_fit,
          packed_shr_and_mask (by omega) (by omega) gv hgv_fit, pack_add]
        have hsum_pack : packed (2 * w1) (2 ^ g) (fun i => gv i % 2 ^ w1 + (gv i >>> w1) % 2 ^ w1) =
            packed (2 * w1) (2 ^ g) (fun i => if i < len then f (2 * i) + f (2 * i + 1) else 0) := by
          refine pack_congr (2 * w1) (2 ^ g) fun i _ => ?_
          dsimp only [gv]; split_ifs with hi
          · have h0' := hfit (2 * i) (by omega); have h1' := hfit (2 * i + 1) (by omega)
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h0',
              Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos w1),
              Nat.div_eq_of_lt h0', Nat.zero_add, Nat.mod_eq_of_lt h1']
          · simp
        rw [hsum_pack, applyCompactMasks_eq g (2 * w1) w2 hw2 hw _ (fun i _ => by split_ifs with hi; exact hsum i hi; exact Nat.two_pow_pos _)]
        unfold packed word
        have hsp : 2 ^ g = len + (2 ^ g - len) := by omega
        conv_lhs => rw [hsp, Finset.sum_range_add]
        have hz : ∑ x ∈ range (2 ^ g - len), (if len + x < len then f (2 * (len + x)) + f (2 * (len + x) + 1) else 0) * (2 ^ w2) ^ (len + x) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp [show ¬ len + x < len by omega]
        rw [hz, Nat.add_zero]; exact sum_congr rfl fun i hi => by simp [mem_range.mp hi]
      · rw [ite_eq_right h1, load_eq, load_eq, load_eq, load_eq, show (1 <<< g) = 2 ^ g by rw [Nat.one_shiftLeft]]
        set mid := nc / 2; set blk := 2 ^ g
        have hmpos : 0 < mid := Nat.div_pos (by omega) (by decide)
        have hmlt : mid < nc := Nat.div_lt_self (by omega) (by decide)
        have hbits_eq : 2 * w1 * blk * mid = w1 * (2 * (blk * mid)) := by ring
        by_cases hle : blk * mid ≤ len
        · have hlo : packed w1 (2 * len) f &&& ((1 <<< (2 * w1 * blk * mid)) - 1) = packed w1 (2 * (blk * mid)) f := by
            rw [hbits_eq]; simpa only [Nat.mul_zero, Nat.shiftRight_zero, Nat.zero_add] using
              packed_slice_range (w := w1) (N := 2 * len) (off := 0) (len := 2 * (blk * mid)) hw1 (by omega) f hfit
          have hhi : packed w1 (2 * len) f >>> (2 * w1 * blk * mid) =
              packed w1 (2 * (len - blk * mid)) (fun i => f (2 * (blk * mid) + i)) := by
            rw [hbits_eq]
            have hs := packed_slice_range (w := w1) (N := 2 * len) (off := 2 * (blk * mid)) (len := 2 * (len - blk * mid)) hw1 (by omega) f hfit
            have hlt : packed w1 (2 * len) f >>> (w1 * (2 * (blk * mid))) < 2 ^ (w1 * (2 * (len - blk * mid))) := by
              rw [Nat.shiftRight_eq_div_pow]
              apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
              rw [← pow_add, show w1 * (2 * (len - blk * mid)) + w1 * (2 * (blk * mid)) = w1 * (2 * len) by
                rw [← Nat.mul_add, ← Nat.mul_add, Nat.sub_add_cancel hle]]
              exact packed_lt w1 (2 * len) f hfit
            rw [← Nat.mod_eq_of_lt hlt, ← Nat.and_two_pow_sub_one_eq_mod, ← Nat.one_shiftLeft, hs]
          rw [hlo, hhi,
            pairCompactTreeL_eq g hw1 hw2 hw fuel mid (blk * mid) f (by omega) le_rfl (fun i hi => hfit i (by omega)) (fun i hi => hsum i (by omega)),
            pairCompactTreeL_eq g hw1 hw2 hw fuel (nc - mid) (len - blk * mid)
              (fun i => f (2 * (blk * mid) + i)) (by omega) (by rw [Nat.mul_sub]; exact Nat.sub_le_sub_right hln _)
              (fun i hi => hfit _ (by omega)) (fun i hi => by
                rw [show 2 * (blk * mid) + 2 * i = 2 * (blk * mid + i) by ring,
                    show 2 * (blk * mid) + (2 * i + 1) = 2 * (blk * mid + i) + 1 by ring]
                exact hsum _ (by omega))]
          have hR' : packed w2 (len - blk * mid) (fun i => f (2 * (blk * mid) + 2 * i) + f (2 * (blk * mid) + (2 * i + 1))) =
              packed w2 (len - blk * mid) (fun i => f (2 * (blk * mid + i)) + f (2 * (blk * mid + i) + 1)) :=
            pack_congr w2 _ fun i _ => by congr 1 <;> congr 1 <;> ring
          rw [hR', Nat.mul_assoc w2 blk mid]
          exact packed_concat_f w2 (blk * mid) (len - blk * mid) len (by omega) (fun i => f (2 * i) + f (2 * i + 1))
        · have hlt_w1 : packed w1 (2 * len) f < 2 ^ (2 * w1 * blk * mid) :=
            (packed_lt w1 (2 * len) f hfit).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by
              rw [hbits_eq]; exact Nat.mul_le_mul_left w1 (by omega)))
          have hlo : packed w1 (2 * len) f &&& ((1 <<< (2 * w1 * blk * mid)) - 1) = packed w1 (2 * len) f := by
            rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt_w1]
          have hhi : packed w1 (2 * len) f >>> (2 * w1 * blk * mid) = 0 := by
            rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt_w1]
          have hz : (0 : ℕ) = packed w1 (2 * 0) (fun _ => 0) := by simp [packed, word]
          rw [hlo, hhi, pairCompactTreeL_eq g hw1 hw2 hw fuel mid len f (by omega) (by dsimp only [blk] at hle; omega) hfit hsum]
          conv_lhs => rw [hz, pairCompactTreeL_eq g hw1 hw2 hw fuel (nc - mid) 0 (fun _ => 0) (by omega) (by omega) (fun _ h => by omega) (fun _ h => by omega)]
          simp [packed, word]
def r1Sieve96GoL (op96 hi7 e96 : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], live => live
  | (p, m) :: rest, live =>
    let t := (p - 1) / 2
    load (remainder p m op96 e96) fun r =>
    load (r ^^^ (op96 * t)) fun d =>
    load (((hi7 - d) >>> 7) &&& op96) fun hit =>
      r1Sieve96GoL op96 hi7 e96 rest (live &&& (op96 - hit))
private theorem r1Sieve96GoL_eq (op96 hi7 e96 : ℕ) : ∀ ps live,
    r1Sieve96GoL op96 hi7 e96 ps live = r1Sieve96Go op96 hi7 e96 ps live
  | [], _ => rfl
  | (p, m) :: rest, live => by unfold r1Sieve96GoL r1Sieve96Go; simp only [load_eq, force_eq, r1Sieve96GoL_eq]
def r1SieveSBL (op96 hi7 : ℕ) (sm32 : List (ℕ × ℕ)) (cm96 : List (ℕ × ℕ × ℕ)) (e32 eEnd : ℕ) : ℕ :=
  load ((e32 >>> 32) + (eEnd <<< (32 * 16383)) - e32) fun gap32 =>
  load (applySpreadL sm32 e32) fun e96 =>
  load (applySpreadL sm32 gap32) fun gap96 =>
  load (r1Sieve96GoL op96 hi7 e96 oddPrimes43 op96) fun live96 =>
    applyCompactL cm96 (live96 &&& gap96)
theorem r1SieveSBL_eq (op96 hi7 sm32 cm96 e32 eEnd) :
    r1SieveSBL op96 hi7 sm32 cm96 e32 eEnd = r1SieveSBPre op96 hi7 sm32 cm96 e32 eEnd := by
  unfold r1SieveSBL r1SieveSBPre
  simp only [load_eq, force_eq, applySpreadL_eq, applyCompactL_eq, r1Sieve96GoL_eq]
noncomputable def buildR1TreeL (op96 hi7 : ℕ) (sm32 : List (ℕ × ℕ)) (cm96 : List (ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, start, cnt =>
    if cnt = 0 then 0
    else if cnt = 1 then r1SieveSBL op96 hi7 sm32 cm96 (sbEdgesC start) (sbEndC start)
    else
      let mid := cnt / 2
      load (buildR1TreeL op96 hi7 sm32 cm96 fuel start mid) fun lo =>
      load (buildR1TreeL op96 hi7 sm32 cm96 fuel (start + mid) (cnt - mid)) fun hi =>
        lo + (hi <<< (16384 * mid))
theorem buildR1TreeL_eq (op96 hi7 sm32 cm96) : ∀ fuel start cnt,
    buildR1TreeL op96 hi7 sm32 cm96 fuel start cnt = buildR1Tree op96 hi7 sm32 cm96 fuel start cnt
  | 0, _, _ => rfl
  | fuel + 1, start, cnt => by
    unfold buildR1TreeL buildR1Tree; split_ifs
    · rfl
    · exact r1SieveSBL_eq ..
    · simp only [load_eq, force_eq, buildR1TreeL_eq]
def pt96OfL (op96 e96 p m : ℕ) : ℕ :=
  let t := (p - 1) / 2
  load (remainder p m op96 e96) fun r =>
  load (op96 * (p + t) - r) fun x =>
  load (reachL 96 op96 x 7 op96) fun sh =>
    (sh ||| (sh >>> p)) &&& (op96 * ((1 <<< p) - 1))
private theorem pt96OfL_eq (op96 e96 p m : ℕ) : pt96OfL op96 e96 p m = pt96Of op96 e96 p m := by
  unfold pt96OfL pt96Of; simp only [load_eq, force_eq, reachL_eq]
def packGroup96L (op96 e96 : ℕ) : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], acc => acc
  | (p, m, off) :: rest, acc =>
    load acc fun acc => load (pt96OfL op96 e96 p m) fun pt => packGroup96L op96 e96 rest (acc ||| (pt <<< off))
private theorem packGroup96L_eq (op96 e96) : ∀ g acc, packGroup96L op96 e96 g acc = packGroup96 op96 e96 g acc
  | [], _ => rfl
  | (p, m, off) :: rest, acc => by unfold packGroup96L packGroup96; simp only [load_eq, force_eq, pt96OfL_eq, packGroup96L_eq]
def unpackRepeatWL (W opW gW : ℕ) : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], acc => acc
  | (p, _, off) :: rest, acc =>
    load acc fun acc => load ((gW >>> off) &&& (opW * ((1 <<< p) - 1))) fun ptW =>
    load (repeatBits p (W / p) ptW) fun mk => unpackRepeatWL W opW gW rest (acc ||| mk)
private theorem unpackRepeatWL_eq (W opW gW) : ∀ g acc, unpackRepeatWL W opW gW g acc = unpackRepeatW W opW gW g acc
  | [], _ => rfl
  | (p, _, off) :: rest, acc => by unfold unpackRepeatWL unpackRepeatW; simp only [load_eq, force_eq, unpackRepeatWL_eq]
def doGroupL (W op96 opW : ℕ) (sm96 : List (ℕ × ℕ)) (e96 : ℕ) (grp : List (ℕ × ℕ × ℕ)) (acc : ℕ) : ℕ :=
  load acc fun acc => load (packGroup96L op96 e96 grp 0) fun g96 =>
  load (if W = 96 then g96 else applySpreadL sm96 g96) fun gW => unpackRepeatWL W opW gW grp acc
private theorem doGroupL_eq (W op96 opW sm96 e96 grp acc) :
    doGroupL W op96 opW sm96 e96 grp acc = doGroupPre W op96 opW sm96 e96 grp acc := by
  unfold doGroupL doGroupPre; simp only [load_eq, force_eq, packGroup96L_eq, applySpreadL_eq, unpackRepeatWL_eq]
def buildSBR2L (W op96 opW : ℕ) (sm32 sm96 : List (ℕ × ℕ)) (e32 eEnd : ℕ) : ℕ :=
  load (applySpreadL sm32 e32) fun e96 =>
  load ((e32 >>> 32) + (eEnd <<< (32 * 16383)) - e32) fun gap32 =>
  load (applySpreadL sm32 gap32) fun gap96 =>
  load (if W = 96 then gap96 else applySpreadL sm96 gap96) fun gapW =>
  load (reachL W opW gapW 11 opW - opW) fun bandW =>
  load (doGroupL W op96 opW sm96 e96 grp1 0) fun m1 =>
  load (doGroupL W op96 opW sm96 e96 grp2 m1) fun m2 =>
  load (doGroupL W op96 opW sm96 e96 grp3 m2) fun marks =>
    bandW ^^^ (bandW &&& marks)
theorem buildSBR2L_eq (W op96 opW sm32 sm96 e32 eEnd) :
    buildSBR2L W op96 opW sm32 sm96 e32 eEnd = buildSBR2Pre W op96 opW sm32 sm96 e32 eEnd := by
  unfold buildSBR2L buildSBR2Pre; simp only [load_eq, force_eq, applySpreadL_eq, reachL_eq, doGroupL_eq]
noncomputable def buildR2TreeL (W0 op96 opW0 : ℕ) (sm32 sm96 : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, start, cnt =>
    if cnt = 0 then 0
    else if cnt = 1 then buildSBR2L W0 op96 opW0 sm32 sm96 (sbEdgesC start) (sbEndC start)
    else
      let mid := cnt / 2
      load (buildR2TreeL W0 op96 opW0 sm32 sm96 fuel start mid) fun lo =>
      load (buildR2TreeL W0 op96 opW0 sm32 sm96 fuel (start + mid) (cnt - mid)) fun hi =>
        lo + (hi <<< (16384 * W0 * mid))
theorem buildR2TreeL_eq (W0 op96 opW0 sm32 sm96) : ∀ fuel start cnt,
    buildR2TreeL W0 op96 opW0 sm32 sm96 fuel start cnt = buildR2Tree W0 op96 opW0 sm32 sm96 fuel start cnt
  | 0, _, _ => rfl
  | fuel + 1, start, cnt => by
    unfold buildR2TreeL buildR2Tree; split_ifs
    · rfl
    · exact buildSBR2L_eq ..
    · simp only [load_eq, force_eq, buildR2TreeL_eq]
def subEdgesL (m13 m12 m11 : ℕ) (cm13 cm12 cm11 : List (ℕ × ℕ × ℕ)) (tk e14 : ℕ) : ℕ :=
  match tk with
  | 0 => e14
  | 1 => applyCompactL cm13 (e14 &&& m13)
  | 2 => load (applyCompactL cm13 (e14 &&& m13)) fun e13 => applyCompactL cm12 (e13 &&& m12)
  | _ => load (applyCompactL cm13 (e14 &&& m13)) fun e13 => load (applyCompactL cm12 (e13 &&& m12)) fun e12 => applyCompactL cm11 (e12 &&& m11)
theorem subEdgesL_eq (m13 m12 m11 cm13 cm12 cm11 tk e14) :
    subEdgesL m13 m12 m11 cm13 cm12 cm11 tk e14 = subEdgesTier m13 m12 m11 cm13 cm12 cm11 tk e14 := by
  cases tk with
  | zero => rfl
  | succ tk =>
    cases tk with
    | zero => simp [subEdgesL, subEdgesTier, evens32Pre, applyCompactL_eq]
    | succ tk =>
      cases tk with
      | zero => simp [subEdgesL, subEdgesTier, evens32Pre, load_eq, force_eq, applyCompactL_eq]
      | succ tk => simp [subEdgesL, subEdgesTier, evens32Pre, load_eq, force_eq, applyCompactL_eq]
def coarsenSBL (W op2W mLo m32 : ℕ) (cm64 : List (ℕ × ℕ × ℕ)) (sm64 : List (ℕ × ℕ)) (e32 data : ℕ) : ℕ :=
  load (data &&& mLo) fun left => load ((data >>> W) &&& mLo) fun right =>
  load (e32 &&& m32) fun eL => load ((e32 >>> 32) &&& m32) fun eR =>
  load (eR - eL) fun diff64 =>
  load (if 2 * W < 64 then applyCompactL cm64 diff64 else if 2 * W = 64 then diff64 else applySpreadL sm64 diff64) fun diffW =>
    left ||| reachL (2 * W) op2W diffW (Nat.log2 W + 1) right
theorem coarsenSBL_eq (g W op2W mLo m32 cm64 sm64 e32 data) :
    coarsenSBL W op2W mLo m32 cm64 sm64 e32 data = coarsenSBPre g W op2W mLo m32 cm64 sm64 e32 data := by
  unfold coarsenSBL coarsenSBPre; simp only [load_eq, force_eq, applyCompactL_eq, applySpreadL_eq, reachL_eq]
noncomputable def coarsenBandTreeL (tk Wprev W0 op2W mLo m32 m13 m12 m11 : ℕ)
    (cm64 cm13 cm12 cm11 : List (ℕ × ℕ × ℕ)) (sm64 : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | fuel + 1, start, cnt, x =>
    if cnt = 0 then 0
    else if cnt = 1 then
      load (subEdgesL m13 m12 m11 cm13 cm12 cm11 (tk - 1) (sbEdgesC start)) fun ePrev =>
        coarsenSBL Wprev op2W mLo m32 cm64 sm64 ePrev x
    else
      let mid := cnt / 2; let sbBits := 16384 * W0
      load (x &&& ((1 <<< (sbBits * mid)) - 1)) fun xL =>
      load (x >>> (sbBits * mid)) fun xR =>
      load (coarsenBandTreeL tk Wprev W0 op2W mLo m32 m13 m12 m11 cm64 cm13 cm12 cm11 sm64 fuel start mid xL) fun yL =>
      load (coarsenBandTreeL tk Wprev W0 op2W mLo m32 m13 m12 m11 cm64 cm13 cm12 cm11 sm64 fuel (start + mid) (cnt - mid) xR) fun yR =>
        yL + (yR <<< (sbBits * mid))
theorem coarsenBandTreeL_eq (tk Wprev W0 op2W mLo m32 m13 m12 m11 cm64 cm13 cm12 cm11 sm64) :
    ∀ fuel start cnt x,
      coarsenBandTreeL tk Wprev W0 op2W mLo m32 m13 m12 m11 cm64 cm13 cm12 cm11 sm64 fuel start cnt x =
      coarsenBandTree tk Wprev W0 op2W mLo m32 m13 m12 m11 cm64 cm13 cm12 cm11 sm64 fuel start cnt x
  | 0, _, _, _ => rfl
  | fuel + 1, start, cnt, x => by
    unfold coarsenBandTreeL coarsenBandTree; split_ifs
    · rfl
    · simp only [load_eq, force_eq, subEdgesL_eq, coarsenSBL_eq (14 - tk)]
    · simp only [load_eq, force_eq, coarsenBandTreeL_eq]
def sbEdge64 (tk idx : ℕ) : ℕ :=
  packed 64 (2 ^ (14 - tk)) (fun i => oddEdgeC (16384 * (123 + idx) + 2 ^ tk * i))
noncomputable def buildE64TreeL (tk m13 m12 m11 : ℕ) (cm13 cm12 cm11 : List (ℕ × ℕ × ℕ)) (sm32 : List (ℕ × ℕ)) :
    ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, start, cnt =>
    if cnt = 0 then 0
    else if cnt = 1 then
      load (subEdgesL m13 m12 m11 cm13 cm12 cm11 tk (sbEdgesC start)) fun e32 => applySpreadL sm32 e32
    else
      let mid := cnt / 2; let eBits := 64 * (1 <<< (14 - tk))
      load (buildE64TreeL tk m13 m12 m11 cm13 cm12 cm11 sm32 fuel start mid) fun lo =>
      load (buildE64TreeL tk m13 m12 m11 cm13 cm12 cm11 sm32 fuel (start + mid) (cnt - mid)) fun hi =>
        lo + (hi <<< (eBits * mid))
noncomputable def computeE64Slice (tk start cnt : ℕ) : ℕ :=
  let g := 14 - tk
  load (pat1L 64 13 * ((1 <<< 32) - 1)) fun m13 =>
  load (pat1L 64 12 * ((1 <<< 32) - 1)) fun m12 =>
  load (pat1L 64 11 * ((1 <<< 32) - 1)) fun m11 =>
  loadTripleList (if 0 < tk then mkCompactMasksL 13 64 32 else []) fun cm13 =>
  loadTripleList (if 1 < tk then mkCompactMasksL 12 64 32 else []) fun cm12 =>
  loadTripleList (if 2 < tk then mkCompactMasksL 11 64 32 else []) fun cm11 =>
  loadPairList (mkSpreadMasksL g 32 64) fun sm32 =>
    buildE64TreeL tk m13 m12 m11 cm13 cm12 cm11 sm32 cnt start cnt
private theorem subEdgesTier_un (m13 m12 m11 : ℕ) (cm13 cm12 cm11 cm13' cm12' cm11' : List (ℕ × ℕ × ℕ))
    (tk e14 : ℕ) (h1 : 1 ≤ tk → cm13 = cm13') (h2 : 2 ≤ tk → cm12 = cm12') (h3 : 3 ≤ tk → cm11 = cm11') :
    subEdgesTier m13 m12 m11 cm13 cm12 cm11 tk e14 = subEdgesTier m13 m12 m11 cm13' cm12' cm11' tk e14 := by
  cases tk with
  | zero => rfl
  | succ tk =>
    cases tk with
    | zero => simp [subEdgesTier, h1 (by omega)]
    | succ tk =>
      cases tk with
      | zero => simp [subEdgesTier, h1 (by omega), h2 (by omega)]
      | succ tk => simp [subEdgesTier, h1 (by omega), h2 (by omega), h3 (by omega)]
theorem computeE64Slice_eq {tk start cnt : ℕ} (htk : tk < 4) (hbd : start + cnt ≤ 541) :
    computeE64Slice tk start cnt = packed (64 * 2 ^ (14 - tk)) cnt (fun k => sbEdge64 tk (start + k)) := by
  have aux : ∀ fuel s c, c ≤ fuel → s + c ≤ 541 →
      buildE64TreeL tk (pat1 64 13 * ((1 <<< 32) - 1)) (pat1 64 12 * ((1 <<< 32) - 1)) (pat1 64 11 * ((1 <<< 32) - 1))
        (if 0 < tk then mkCompactMasks 13 64 32 else [])
        (if 1 < tk then mkCompactMasks 12 64 32 else [])
        (if 2 < tk then mkCompactMasks 11 64 32 else [])
        (mkSpreadMasks (14 - tk) 32 64) fuel s c =
        packed (64 * 2 ^ (14 - tk)) c (fun k => sbEdge64 tk (s + k)) := by
    intro fuel; induction fuel with
    | zero => intro s c hc _; obtain rfl : c = 0 := (by omega); simp [buildE64TreeL, packed, word]
    | succ fuel ih =>
      intro s c hc hs; unfold buildE64TreeL
      by_cases h0 : c = 0
      · subst h0; simp [packed, word]
      · rw [ite_eq_right h0]
        by_cases h1 : c = 1
        · subst h1; rw [ite_eq_left rfl, load_eq, subEdgesL_eq, applySpreadL_eq]
          rw [subEdgesTier_un _ _ _ _ _ _ (mkCompactMasks 13 64 32) (mkCompactMasks 12 64 32) (mkCompactMasks 11 64 32) tk _
            (fun h => by simp [show 0 < tk by omega]) (fun h => by simp [show 1 < tk by omega]) (fun h => by simp [show 2 < tk by omega]),
            subEdgesTier_eq htk (by omega)]
          rw [applySpreadMasks_eq (14 - tk) 32 64 (by decide) (by decide) _ (fun i _ => (oddEdgeC_le_500M _).trans_lt (by decide))]
          simp [packed, word, sbEdge64]
        · rw [ite_eq_right h1, load_eq, load_eq, show (1 <<< (14 - tk)) = 2 ^ (14 - tk) by rw [Nat.one_shiftLeft]]
          set mid := c / 2
          have hm1 : mid < c := Nat.div_lt_self (by omega) (by decide)
          have hm2 : 0 < mid := Nat.div_pos (by omega) (by decide)
          rw [ih s mid (by omega) (by omega), ih (s + mid) (c - mid) (by omega) (by omega)]
          have hcon : packed (64 * 2 ^ (14 - tk)) (c - mid) (fun k => sbEdge64 tk (s + mid + k)) =
              packed (64 * 2 ^ (14 - tk)) (c - mid) (fun k => sbEdge64 tk (s + (mid + k))) :=
            pack_congr _ _ fun k _ => by congr 1; omega
          rw [hcon]; exact packed_concat_f (64 * 2 ^ (14 - tk)) mid (c - mid) c (by omega) (fun k => sbEdge64 tk (s + k))
  unfold computeE64Slice; simp only [load_eq, loadTripleList_eq, loadPairList_eq, pat1L_eq, mkCompactMasksL_eq, mkSpreadMasksL_eq]
  exact aux cnt start cnt le_rfl hbd
structure TierEdges64 (tk : ℕ) where
  eR1 : ℕ
  e0 : ℕ
  e1 : ℕ
  e2 : ℕ
  e3 : ℕ
  e4 : ℕ
  e5 : ℕ
  e6 : ℕ
  hR1 : eR1 = packed (64 * 2 ^ (14 - tk)) 320 (fun k => sbEdge64 tk k)
  h0 : e0 = packed (64 * 2 ^ (14 - tk)) 126 (fun k => sbEdge64 tk (320 + k))
  h1 : e1 = packed (64 * 2 ^ (14 - tk)) 26 (fun k => sbEdge64 tk (446 + k))
  h2 : e2 = packed (64 * 2 ^ (14 - tk)) 19 (fun k => sbEdge64 tk (472 + k))
  h3 : e3 = packed (64 * 2 ^ (14 - tk)) 16 (fun k => sbEdge64 tk (491 + k))
  h4 : e4 = packed (64 * 2 ^ (14 - tk)) 14 (fun k => sbEdge64 tk (507 + k))
  h5 : e5 = packed (64 * 2 ^ (14 - tk)) 11 (fun k => sbEdge64 tk (521 + k))
  h6 : e6 = packed (64 * 2 ^ (14 - tk)) 9 (fun k => sbEdge64 tk (532 + k))
def mu36 (f : ℕ) : ℕ := ((1 <<< 36) + f - 1) / f
def rem64 (f m28 e64 : ℕ) : ℕ :=
  load (((e64 * mu36 f) >>> 36) &&& m28) fun q => e64 - q * f
theorem rem64_eq {f n : ℕ} (hf : 9 ≤ f) (hf105 : f ≤ 105)
    (u : ℕ → ℕ) (hu : ∀ i < n, u i ≤ 500000000) :
    rem64 f (ones 64 n * ((1 <<< 28) - 1)) (packed 64 n u) = packed 64 n (fun i => u i % f) := by
  have hfpos : 0 < f := by omega
  have hdm := Nat.div_add_mod (2 ^ 36 + f - 1) f
  have hrm := Nat.mod_lt (2 ^ 36 + f - 1) hfpos
  have hmu_lo : 2 ^ 36 ≤ f * mu36 f := by unfold mu36; rw [Nat.one_shiftLeft]; omega
  have hmu_hi : f * mu36 f ≤ 2 ^ 36 + f := by unfold mu36; rw [Nat.one_shiftLeft]; omega
  have h36 : 2 ^ 36 = 68719476736 := by decide
  have h33 : 2 ^ 33 = 8589934592 := by decide
  have h64 : 2 ^ 64 = 18446744073709551616 := by decide
  have h28 : 2 ^ 28 = 268435456 := by decide
  have hmu_lt : mu36 f < 2 ^ 33 := by
    unfold mu36; rw [Nat.one_shiftLeft]
    apply (Nat.div_lt_iff_lt_mul hfpos).mpr; rw [h36, h33]; omega
  have hprod_lt : ∀ i < n, u i * mu36 f < 2 ^ 64 := fun i hi => by
    have h1 := hu i hi; nlinarith
  have hq_eq : ∀ i < n, (u i * mu36 f) / 2 ^ 36 = u i / f := fun i hi => by
    have hui := hu i hi
    have hdm2 := Nat.div_add_mod (u i) f
    have hrm2 := Nat.mod_lt (u i) hfpos
    have hlo : (u i / f) * 2 ^ 36 ≤ u i * mu36 f := by
      have hfm : f * (u i / f) ≤ u i := by omega
      have h1 : f * ((u i / f) * 2 ^ 36) ≤ f * (u i * mu36 f) := by
        calc f * ((u i / f) * 2 ^ 36) = (f * (u i / f)) * 2 ^ 36 := by ring
          _ ≤ u i * (f * mu36 f) := Nat.mul_le_mul hfm hmu_lo
          _ = f * (u i * mu36 f) := by ring
      exact Nat.le_of_mul_le_mul_left h1 hfpos
    have hhi : u i * mu36 f < (u i / f + 1) * 2 ^ 36 := by
      have h1 : f * (u i * mu36 f) ≤ u i * (2 ^ 36 + f) := by
        rw [show f * (u i * mu36 f) = u i * (f * mu36 f) by ring]; exact Nat.mul_le_mul_left (u i) hmu_hi
      have h2 : u i * f < 2 ^ 36 := by nlinarith
      have h3 : f * (u i * mu36 f) < f * ((u i / f + 1) * 2 ^ 36) := by nlinarith
      exact Nat.lt_of_mul_lt_mul_left h3
    have h1 : u i / f ≤ (u i * mu36 f) / 2 ^ 36 := (Nat.le_div_iff_mul_le (by decide)).mpr hlo
    have h2 : (u i * mu36 f) / 2 ^ 36 < u i / f + 1 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hhi
    omega
  have hq_lt28 : ∀ i < n, u i / f < 2 ^ 28 := fun i hi => by
    have hui := hu i hi
    apply (Nat.div_lt_iff_lt_mul hfpos).mpr; nlinarith
  unfold rem64; rw [load_eq, Nat.mul_comm (packed 64 n u), scale_pack]
  have hmask : ones 64 n * ((1 <<< 28) - 1) = Low43.HistLanes.mask 64 n 28 := by
    rw [Low43.HistLanes.mask]; rfl
  rw [hmask]
  have hs := Low43.HistLanes.slice_eq (w := 64) (n := n) (by decide) 36 28 (fun i => mu36 f * u i)
    (fun i hi => by dsimp only; rw [Nat.mul_comm]; exact hprod_lt i hi) (by decide)
  rw [Low43.HistLanes.slice] at hs
  change (packed 64 n (fun i => mu36 f * u i) >>> 36) &&& Low43.HistLanes.mask 64 n 28 = _ at hs
  rw [hs]
  have hqpack : packed 64 n (fun i => ((mu36 f * u i) >>> 36) % 2 ^ 28) = packed 64 n (fun i => u i / f) := by
    refine pack_congr 64 n fun i hi => ?_
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_comm, hq_eq i hi, Nat.mod_eq_of_lt (hq_lt28 i hi)]
  change packed 64 n u - (packed 64 n (fun i => ((mu36 f * u i) >>> 36) % 2 ^ 28)) * f = _
  rw [hqpack, Nat.mul_comm _ f, scale_pack]
  rw [pack_sub 64 n u (fun i => f * (u i / f)) (fun i _ => Nat.mul_div_le (u i) f)]
  refine pack_congr 64 n fun i _ => ?_
  have hdm2 := Nat.div_add_mod (u i) f; omega
def tgtC (cBits rBits bBits i : ℕ) : ℕ :=
  if i < cBits then i else if i < cBits + rBits then i + bBits else i - rBits
private theorem bitsC (cBits u b r W k : ℕ) (hu : u < 2 ^ cBits) (hb : b < 2 ^ W) :
    (2 ^ cBits * (b + 2 ^ W * r) + u).testBit k =
      if k < cBits then u.testBit k else if k - cBits < W then b.testBit (k - cBits) else r.testBit (k - cBits - W) := by
  rw [Nat.testBit_two_pow_mul_add _ hu]
  by_cases h1 : k < cBits
  · simp [h1]
  · simp only [h1, if_false]; rw [Nat.add_comm b, Nat.testBit_two_pow_mul_add _ hb]
theorem transposeC_eq (cBits rBits bBits : ℕ) (L : List (ℕ × ℕ)) (hL : ValidL (cBits + rBits + bBits) L)
    (hr : ∀ i < cBits + rBits + bBits, rho L i = tgtC cBits rBits bBits i)
    (f : ℕ → ℕ → ℕ) (hf : ∀ b r, f b r < 2 ^ (2 ^ cBits)) :
    applySwaps (cBits + rBits + bBits) L
        (packed (2 ^ (cBits + rBits)) (2 ^ bBits) (fun b => packed (2 ^ cBits) (2 ^ rBits) (f b))) =
      packed (2 ^ (cBits + bBits)) (2 ^ rBits) (fun r => packed (2 ^ cBits) (2 ^ bBits) (fun b => f b r)) := by
  set s := 2 ^ cBits
  have hs_pos : 0 < s := Nat.two_pow_pos cBits
  have er : s * 2 ^ rBits = 2 ^ (cBits + rBits) := (pow_add 2 cBits rBits).symm
  have eb : s * 2 ^ bBits = 2 ^ (cBits + bBits) := (pow_add 2 cBits bBits).symm
  have e1 : 2 ^ (cBits + rBits) * 2 ^ bBits = 2 ^ (cBits + rBits + bBits) := (pow_add 2 (cBits + rBits) bBits).symm
  have e3 : 2 ^ (cBits + bBits) * 2 ^ rBits = 2 ^ (cBits + rBits + bBits) := by rw [← pow_add]; congr 1; omega
  have gfit : Fits (2 ^ (cBits + rBits)) (2 ^ bBits) (fun b => packed s (2 ^ rBits) (f b)) := fun b _ => by
    rw [← er]; exact packed_lt s (2 ^ rBits) (f b) (fun r _ => hf b r)
  have Ylt : packed (2 ^ (cBits + rBits)) (2 ^ bBits) (fun b => packed s (2 ^ rBits) (f b)) <
      2 ^ (2 ^ (cBits + rBits + bBits)) := by rw [← e1]; exact packed_lt _ _ _ gfit
  have rfit : Fits (2 ^ (cBits + bBits)) (2 ^ rBits) (fun r => packed s (2 ^ bBits) (fun b => f b r)) := fun r _ => by
    rw [← eb]; exact packed_lt s (2 ^ bBits) _ (fun b _ => hf b r)
  have Rlt : packed (2 ^ (cBits + bBits)) (2 ^ rBits) (fun r => packed s (2 ^ bBits) (fun b => f b r)) <
      2 ^ (2 ^ (cBits + rBits + bBits)) := by rw [← e3]; exact packed_lt _ _ _ rfit
  obtain ⟨Alt, Abit⟩ := Low43.HistSwap.apply_spec (cBits + rBits + bBits) L hL _ Ylt
  apply Nat.eq_of_testBit_eq; intro j
  by_cases hj : j < 2 ^ (cBits + rBits + bBits)
  · rw [Abit]
    let u := j % s; let b := (j / s) % 2 ^ bBits; let r := j / 2 ^ (cBits + bBits)
    have hu : u < s := Nat.mod_lt j hs_pos
    have hb : b < 2 ^ bBits := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hrR : r < 2 ^ rBits := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by rw [Nat.mul_comm, e3]; exact hj)
    have jdec : j = s * (b + 2 ^ bBits * r) + u := by
      have a1 := Nat.div_add_mod j s
      have a2 := Nat.div_add_mod (j / s) (2 ^ bBits)
      have a3 : j / s / 2 ^ bBits = r := by rw [Nat.div_div_eq_div_mul, eb]
      rw [a3] at a2
      calc j = s * (j / s) + u := a1.symm
        _ = s * (2 ^ bBits * r + b) + u := by rw [a2]
        _ = s * (b + 2 ^ bBits * r) + u := by ring
    have hperm : Low43.HistSwap.perm L j = s * (r + 2 ^ rBits * b) + u := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Low43.HistSwap.perm_bit (cBits + rBits + bBits) L hL, bitsC cBits u r b rBits i hu hrR]
      conv_lhs => rw [jdec]
      by_cases hi : i < cBits + rBits + bBits
      · rw [hr i hi, bitsC cBits u b r bBits _ hu hb]; unfold tgtC
        split_ifs <;> first | rfl | (congr 1 <;> omega) | omega
      · rw [Low43.HistSwap.rho_high (cBits + rBits + bBits) L hL i (by omega), bitsC cBits u b r bBits _ hu hb]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          Nat.testBit_lt_two_pow (hrR.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
    have hT : s * (r + 2 ^ rBits * b) + u = 2 ^ (cBits + rBits) * b + (s * r + u) := by rw [← er]; ring
    have hsru : s * r + u < 2 ^ (cBits + rBits) := by rw [← er]; nlinarith
    have hsbu : s * b + u < 2 ^ (cBits + bBits) := by rw [← eb]; nlinarith
    have hbitP : ∀ (w n : ℕ) (g : ℕ → ℕ), 0 < w → Fits w n g → ∀ k,
        (packed w n g).testBit k = (decide (k / w < n) && (g (k / w)).testBit (k % w)) := fun w n g hw hfg k =>
      packed_testBit_cd hw g hfg k
    rw [hperm, hT, hbitP _ _ _ (Nat.two_pow_pos _) gfit]
    have q1 : (2 ^ (cBits + rBits) * b + (s * r + u)) / 2 ^ (cBits + rBits) = b := by
      rw [Nat.mul_comm (2 ^ (cBits + rBits)), Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hsru, Nat.zero_add]
    have q2 : (2 ^ (cBits + rBits) * b + (s * r + u)) % 2 ^ (cBits + rBits) = s * r + u := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hsru]
    have q3 : (s * r + u) / s = r := by rw [Nat.mul_comm s r, Nat.add_comm, Nat.add_mul_div_right _ _ hs_pos, Nat.div_eq_of_lt hu, Nat.zero_add]
    have q4 : (s * r + u) % s = u := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
    rw [q1, q2, decide_eq_true hb, Bool.true_and, hbitP s _ _ hs_pos (fun r' _ => hf b r'), q3, q4, decide_eq_true hrR, Bool.true_and]
    have jT : j = 2 ^ (cBits + bBits) * r + (s * b + u) := by rw [jdec, ← eb]; ring
    have r1 : (2 ^ (cBits + bBits) * r + (s * b + u)) / 2 ^ (cBits + bBits) = r := by
      rw [Nat.mul_comm (2 ^ (cBits + bBits)), Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hsbu, Nat.zero_add]
    have r2 : (2 ^ (cBits + bBits) * r + (s * b + u)) % 2 ^ (cBits + bBits) = s * b + u := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hsbu]
    have r3 : (s * b + u) / s = b := by rw [Nat.mul_comm s b, Nat.add_comm, Nat.add_mul_div_right _ _ hs_pos, Nat.div_eq_of_lt hu, Nat.zero_add]
    have r4 : (s * b + u) % s = u := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
    conv_rhs => rw [jT, hbitP _ _ _ (Nat.two_pow_pos _) rfit, r1, r2, decide_eq_true hrR, Bool.true_and,
      hbitP s _ _ hs_pos (fun b' _ => hf b' r), r3, r4, decide_eq_true hb, Bool.true_and]
  · have hge := Nat.le_of_not_lt hj
    rw [Nat.testBit_lt_two_pow (Alt.trans_le (Nat.pow_le_pow_right (by decide) hge)),
        Nat.testBit_lt_two_pow (Rlt.trans_le (Nat.pow_le_pow_right (by decide) hge))]
def swapsC (cBits rBits bBits : ℕ) : List (ℕ × ℕ) :=
  match cBits, rBits, bBits with
  | 0, 4, 14 => [(4, 0), (5, 1), (6, 2), (7, 3), (8, 4), (9, 5), (10, 6), (11, 7), (12, 8), (13, 9), (14, 10), (15, 11), (16, 12), (17, 13), (16, 14), (17, 15)]
  | 0, 5, 13 => [(5, 0), (6, 1), (7, 2), (8, 3), (9, 4), (10, 5), (11, 6), (12, 7), (13, 8), (14, 9), (15, 10), (16, 11), (17, 12), (15, 13), (16, 14), (17, 15), (17, 16)]
  | 0, 6, 13 => [(6, 0), (7, 1), (8, 2), (9, 3), (10, 4), (11, 5), (12, 6), (13, 7), (14, 8), (15, 9), (16, 10), (17, 11), (18, 12), (18, 13), (18, 14), (18, 15), (18, 16), (18, 17)]
  | 0, 7, 13 => [(7, 0), (8, 1), (9, 2), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (15, 8), (16, 9), (17, 10), (18, 11), (19, 12), (14, 13), (15, 14), (16, 15), (17, 16), (18, 17), (19, 18)]
  | 0, 6, 12 => [(6, 0), (7, 1), (8, 2), (9, 3), (10, 4), (11, 5), (12, 6), (13, 7), (14, 8), (15, 9), (16, 10), (17, 11)]
  | 0, 7, 12 => [(7, 0), (8, 1), (9, 2), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (15, 8), (16, 9), (17, 10), (18, 11), (14, 12), (15, 13), (16, 14), (17, 15), (18, 16), (18, 17)]
  | 0, 7, 11 => [(7, 0), (8, 1), (9, 2), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (15, 8), (16, 9), (17, 10), (14, 11), (15, 12), (16, 13), (17, 14), (17, 15), (17, 16)]
  | 2, 4, 14 => [(6, 2), (7, 3), (8, 4), (9, 5), (10, 6), (11, 7), (12, 8), (13, 9), (14, 10), (15, 11), (16, 12), (17, 13), (18, 14), (19, 15), (18, 16), (19, 17)]
  | 2, 5, 13 => [(7, 2), (8, 3), (9, 4), (10, 5), (11, 6), (12, 7), (13, 8), (14, 9), (15, 10), (16, 11), (17, 12), (18, 13), (19, 14), (17, 15), (18, 16), (19, 17), (19, 18)]
  | 2, 6, 13 => [(8, 2), (9, 3), (10, 4), (11, 5), (12, 6), (13, 7), (14, 8), (15, 9), (16, 10), (17, 11), (18, 12), (19, 13), (20, 14), (20, 15), (20, 16), (20, 17), (20, 18), (20, 19)]
  | 2, 7, 13 => [(9, 2), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (15, 8), (16, 9), (17, 10), (18, 11), (19, 12), (20, 13), (21, 14), (16, 15), (17, 16), (18, 17), (19, 18), (20, 19), (21, 20)]
  | 2, 6, 12 => [(8, 2), (9, 3), (10, 4), (11, 5), (12, 6), (13, 7), (14, 8), (15, 9), (16, 10), (17, 11), (18, 12), (19, 13)]
  | 2, 7, 12 => [(9, 2), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (15, 8), (16, 9), (17, 10), (18, 11), (19, 12), (20, 13), (16, 14), (17, 15), (18, 16), (19, 17), (20, 18), (20, 19)]
  | 2, 7, 11 => [(9, 2), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (15, 8), (16, 9), (17, 10), (18, 11), (19, 12), (16, 13), (17, 14), (18, 15), (19, 16), (19, 17), (19, 18)]
  | 3, rBits, bBits => swapsOf rBits bBits
  | _, _, _ => []
private def checkSwapC (cBits rBits bBits : ℕ) : Bool :=
  let n := cBits + rBits + bBits
  let L := swapsC cBits rBits bBits
  L.all (fun p => decide (p.2 < p.1 ∧ p.1 < n)) &&
  (List.range n).all (fun i => decide (rho L i = tgtC cBits rBits bBits i))
private theorem all_swapsC_ok :
    [0, 2, 3].all (fun c =>
      [(4, 14), (5, 13), (6, 13), (7, 13), (6, 12), (7, 12), (7, 11)].all (fun p => checkSwapC c p.1 p.2)) = true := by
  decide +kernel
theorem swapsC_valid {cBits rBits bBits : ℕ} (hc : cBits ∈ [0, 2, 3])
    (hmem : (rBits, bBits) ∈ [(4, 14), (5, 13), (6, 13), (7, 13), (6, 12), (7, 12), (7, 11)]) :
    ValidL (cBits + rBits + bBits) (swapsC cBits rBits bBits) ∧
    ∀ i < cBits + rBits + bBits, rho (swapsC cBits rBits bBits) i = tgtC cBits rBits bBits i := by
  have h1 := List.all_eq_true.mp all_swapsC_ok cBits hc
  have h2 := List.all_eq_true.mp h1 (rBits, bBits) hmem
  unfold checkSwapC at h2; simp only [Bool.and_eq_true] at h2
  exact ⟨fun p hp => of_decide_eq_true (List.all_eq_true.mp h2.1 p hp),
         fun i hi => of_decide_eq_true (List.all_eq_true.mp h2.2 i (List.mem_range.mpr hi))⟩
def mkOrbitSMasks (sBit f opSF : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | k + 1 =>
    let s := sBit * (1 <<< k)
    load (((opSF <<< s) - opSF) <<< (sBit * f - s)) fun topM =>
      (s, topM) :: mkOrbitSMasks sBit f opSF k
def orbitSL (p op origin : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], _, x => x
  | (s, topM) :: rest, k, x =>
    load x fun x => load ((origin >>> (k - 1)) &&& op) fun tag =>
    load (x &&& ((tag <<< p) - tag)) fun active => load (active &&& topM) fun top =>
      orbitSL p op origin rest (k - 1) (x - active + ((active - top) <<< s) + (top >>> (p - s)))
private theorem rot_laneS_eq {sBit f d : ℕ} (hs : 0 < sBit) (hd : d ≤ f)
    (v : ℕ → ℕ) (hv : Fits sBit f v) :
    let w := packed sBit f v
    let s := sBit * d
    let top := w &&& (((2 ^ s - 1) <<< (sBit * f - s)))
    ((w - top) <<< s) + (top >>> (sBit * f - s)) = packed sBit f (fun r => v ((r + f - d) % f)) := by
  dsimp only
  by_cases hdp : 0 < d
  · set lo := packed sBit (f - d) v
    set hi := packed sBit d (fun j => v (f - d + j))
    have hlo_lt : lo < 2 ^ (sBit * (f - d)) := packed_lt sBit (f - d) v (fun j hj => hv j (by omega))
    have hhi_lt : hi < 2 ^ (sBit * d) := packed_lt sBit d _ (fun j hj => hv (f - d + j) (by omega))
    have hsplit : packed sBit f v = lo + 2 ^ (sBit * (f - d)) * hi := by
      have hf : f = (f - d) + d := by omega
      conv_lhs => rw [hf]
      unfold packed; rw [Cyclo43.Words.split (2 ^ sBit) (f - d) d, ← pow_mul]
    have hps : sBit * f - sBit * d = sBit * (f - d) := (Nat.mul_sub sBit f d).symm
    have htop : (lo + 2 ^ (sBit * (f - d)) * hi) &&& ((2 ^ (sBit * d) - 1) <<< (sBit * (f - d))) =
        2 ^ (sBit * (f - d)) * hi := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
        Nat.add_comm lo, Nat.testBit_two_pow_mul_add _ hlo_lt, Nat.testBit_two_pow_mul]
      by_cases hk : sBit * (f - d) ≤ k
      · simp only [hk, decide_true, Bool.true_and, show ¬ k < sBit * (f - d) by omega, if_false]
        by_cases hk2 : k - sBit * (f - d) < sBit * d
        · simp [hk2]
        · rw [decide_eq_false hk2, Bool.and_false]
          exact (Nat.testBit_lt_two_pow (hhi_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).symm
      · simp [hk, show k < sBit * (f - d) by omega]
    rw [hps, hsplit, htop]
    have hsub : lo + 2 ^ (sBit * (f - d)) * hi - 2 ^ (sBit * (f - d)) * hi = lo := by omega
    have hshr : (2 ^ (sBit * (f - d)) * hi) >>> (sBit * (f - d)) = hi := by
      rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left hi (Nat.two_pow_pos _)]
    rw [hsub, hshr, Nat.shiftLeft_eq, Nat.add_comm, Nat.mul_comm lo]
    have hsp2 : f = d + (f - d) := by omega
    conv_rhs => rw [hsp2]; unfold packed; rw [Cyclo43.Words.split (2 ^ sBit) d (f - d), ← pow_mul]
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      have hjlt : j < d := mem_range.mp hj
      congr 1; congr 1
      have : (j + f - d) % f = f - d + j := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      dsimp only; rw [← hsp2, this]
    · congr 1; refine sum_congr rfl fun j hj => ?_
      have hjlt : j < f - d := mem_range.mp hj
      congr 1; congr 1
      have : (d + j + f - d) % f = j := by rw [show d + j + f - d = j + f by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [← hsp2, this]
  · have hd0 : d = 0 := by omega
    subst hd0; simp only [Nat.mul_zero, Nat.sub_zero, pow_zero, Nat.sub_self, Nat.zero_shiftLeft,
      Nat.and_zero, Nat.zero_shiftRight, Nat.shiftRight_zero, Nat.add_zero, Nat.shiftLeft_zero]
    exact pack_congr sBit f fun r hr => by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]
private theorem orbitSLGo_eq {sBit f n : ℕ} (hs : 0 < sBit) (hf : 0 < f) (rem : ℕ → ℕ) (hrem : ∀ i < n, rem i < f) :
    ∀ k, (k = 0 ∨ 2 ^ (k - 1) ≤ f) →
      ∀ (v : ℕ → ℕ → ℕ), (∀ i < n, Fits sBit f (v i)) →
      orbitSL (sBit * f) (ones (sBit * f) n) (packed (sBit * f) n rem)
        (mkOrbitSMasks sBit f (ones (sBit * f) n) k) k
        (packed (sBit * f) n (fun i => packed sBit f (v i))) =
      packed (sBit * f) n (fun i => packed sBit f (fun r => v i ((r + f - (rem i % 2 ^ k) % f) % f)))
  | 0, _, v, _ => by
    simp only [mkOrbitSMasks, orbitSL, pow_zero, Nat.mod_one, Nat.zero_mod, Nat.sub_zero]
    refine pack_congr (sBit * f) n fun i _ => pack_congr sBit f fun r hr => by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  | k + 1, hk, v, hv => by
    have hk_le : 2 ^ k ≤ f := by rcases hk with h | h <;> [omega; exact h]
    have hp_pos : 0 < sBit * f := Nat.mul_pos hs hf
    have hf_le_sf : f ≤ sBit * f := Nat.le_mul_of_pos_left f hs
    have hrem_fit : Fits (sBit * f) n rem := fun i hi =>
      (hrem i hi).trans (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) hf_le_sf))
    have hx_fit : Fits (sBit * f) n (fun i => packed sBit f (v i)) := fun i hi => packed_lt sBit f (v i) (hv i hi)
    simp only [mkOrbitSMasks, orbitSL, load_eq, Nat.add_sub_cancel, Nat.one_shiftLeft]
    let b : ℕ → ℕ := fun i => (rem i >>> k) % 2
    have hb_lt : ∀ i, b i < 2 := fun _ => Nat.mod_lt _ (by decide)
    have htag : (packed (sBit * f) n rem >>> k) &&& ones (sBit * f) n = packed (sBit * f) n b := by
      have h1 : ones (sBit * f) n = Low43.HistLanes.mask (sBit * f) n 1 := by
        rw [Low43.HistLanes.mask]; change ones (sBit * f) n = ones (sBit * f) n * (2 ^ 1 - 1); simp
      have hk_lt_p : k + 1 ≤ sBit * f := by have := Nat.lt_two_pow_self (n := k); omega
      rw [h1]
      have hs' := Low43.HistLanes.slice_eq hp_pos k 1 rem hrem_fit (by omega)
      rw [Low43.HistLanes.slice] at hs'; exact hs'
    have hact_mask : (packed (sBit * f) n b <<< (sBit * f)) - packed (sBit * f) n b =
        packed (sBit * f) n (fun i => b i * (2 ^ (sBit * f) - 1)) := by
      rw [Nat.shiftLeft_eq, Nat.mul_comm, scale_pack, pack_sub (sBit * f) n _ _ (fun i _ => Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))]
      refine pack_congr (sBit * f) n fun i _ => by rw [Nat.mul_sub, Nat.mul_one, Nat.mul_comm]
    let actFn : ℕ → ℕ := fun i => if b i = 1 then packed sBit f (v i) else 0
    have hact_fit : Fits (sBit * f) n actFn := fun i hi => by dsimp only [actFn]; split_ifs; exact hx_fit i hi; exact Nat.two_pow_pos _
    have hact : packed (sBit * f) n (fun i => packed sBit f (v i)) &&&
        ((packed (sBit * f) n b <<< (sBit * f)) - packed (sBit * f) n b) = packed (sBit * f) n actFn := by
      rw [hact_mask]
      have hmf : Fits (sBit * f) n (fun i => b i * (2 ^ (sBit * f) - 1)) := fun i _ => by
        have := hb_lt i; rcases (show b i = 0 ∨ b i = 1 by omega) with h0 | h1
        · simp [h0, Nat.two_pow_pos]
        · simp [h1, Nat.two_pow_pos]
      rw [packed_andL hp_pos _ _ hx_fit hmf]
      refine pack_congr (sBit * f) n fun i hi => ?_
      have := hb_lt i; rcases (show b i = 0 ∨ b i = 1 by omega) with h0 | h1
      · simp [actFn, h0]
      · simp only [actFn, h1, ite_true, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_eq_of_lt (hx_fit i hi)
    set s := sBit * 2 ^ k
    have hs_le : s ≤ sBit * f := Nat.mul_le_mul_left sBit hk_le
    have htopM : ((ones (sBit * f) n <<< s) - ones (sBit * f) n) <<< (sBit * f - s) =
        packed (sBit * f) n (fun _ => (2 ^ s - 1) <<< (sBit * f - s)) := by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, ones_eq (sBit * f) n hp_pos, Nat.mul_comm _ (2 ^ s), scale_pack,
        pack_sub (sBit * f) n _ _ (fun _ _ => by rw [Nat.mul_one]; exact Nat.one_le_pow _ _ (by decide)), Nat.mul_comm, scale_pack]
      refine pack_congr (sBit * f) n fun _ _ => by rw [Nat.mul_one, Nat.shiftLeft_eq, Nat.mul_comm]
    let topFn : ℕ → ℕ := fun i => actFn i &&& ((2 ^ s - 1) <<< (sBit * f - s))
    have htopM_fit : Fits (sBit * f) n (fun _ => (2 ^ s - 1) <<< (sBit * f - s)) := fun _ _ => by
      dsimp only; rw [Nat.shiftLeft_eq, Nat.sub_mul, Nat.one_mul, ← pow_add, show s + (sBit * f - s) = sBit * f by omega]
      exact Nat.sub_lt (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    have htop : packed (sBit * f) n actFn &&& (((ones (sBit * f) n <<< s) - ones (sBit * f) n) <<< (sBit * f - s)) =
        packed (sBit * f) n topFn := by rw [htopM]; exact packed_andL hp_pos _ _ hact_fit htopM_fit
    have hsub1 : packed (sBit * f) n (fun i => packed sBit f (v i)) - packed (sBit * f) n actFn =
        packed (sBit * f) n (fun i => packed sBit f (v i) - actFn i) :=
      pack_sub (sBit * f) n _ _ (fun i _ => by dsimp only [actFn]; split_ifs <;> omega)
    have hsub2 : packed (sBit * f) n actFn - packed (sBit * f) n topFn =
        packed (sBit * f) n (fun i => actFn i - topFn i) := pack_sub (sBit * f) n _ _ (fun i _ => Nat.and_le_left)
    have hshL : packed (sBit * f) n (fun i => actFn i - topFn i) <<< s =
        packed (sBit * f) n (fun i => (actFn i - topFn i) <<< s) := by
      rw [Nat.shiftLeft_eq, Nat.mul_comm, scale_pack]; exact pack_congr (sBit * f) n fun _ _ => by rw [Nat.shiftLeft_eq, Nat.mul_comm]
    have hshR : packed (sBit * f) n topFn >>> (sBit * f - s) = packed (sBit * f) n (fun i => topFn i >>> (sBit * f - s)) := by
      have htf : Fits (sBit * f) n topFn := fun i hi => Nat.lt_of_le_of_lt Nat.and_le_left (hact_fit i hi)
      have hbitP : ∀ (g : ℕ → ℕ), Fits (sBit * f) n g → ∀ j, (packed (sBit * f) n g).testBit j =
          (decide (j / (sBit * f) < n) && (g (j / (sBit * f))).testBit (j % (sBit * f))) := fun g hg j =>
        packed_testBit_cd hp_pos g hg j
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_shiftRight, hbitP topFn htf, hbitP _ (fun i hi => (Nat.shiftRight_le _ _).trans_lt (htf i hi))]
      by_cases hj : j / (sBit * f) < n
      · rw [decide_eq_true hj, Bool.true_and, Nat.testBit_shiftRight]
        by_cases hjm : j % (sBit * f) < s
        · have hdm := Nat.div_add_mod j (sBit * f)
          have he : sBit * f - s + j = (sBit * f) * (j / (sBit * f)) + (sBit * f - s + j % (sBit * f)) := by omega
          have hlt' : sBit * f - s + j % (sBit * f) < sBit * f := by omega
          rw [he, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hlt', Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt', decide_eq_true hj, Bool.true_and]
        · have hge : s ≤ j % (sBit * f) := Nat.le_of_not_lt hjm
          rw [Nat.testBit_lt_two_pow ((htf _ hj).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
          have hdm := Nat.div_add_mod j (sBit * f); have hrm := Nat.mod_lt j hp_pos
          have he : sBit * f - s + j = (sBit * f) * (j / (sBit * f) + 1) + (j % (sBit * f) - s) := by rw [Nat.mul_add, Nat.mul_one]; omega
          have hmod_lt : (sBit * f - s + j) % (sBit * f) < sBit * f - s := by rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
          have hlz : ∀ q, (topFn q).testBit ((sBit * f - s + j) % (sBit * f)) = false := fun q => by
            dsimp only [topFn]; rw [Nat.testBit_and, Nat.testBit_shiftLeft, decide_eq_false (by omega), Bool.false_and, Bool.and_false]
          rw [hlz, Bool.and_false]
      · rw [decide_eq_false hj, Bool.false_and, decide_eq_false (by have := Nat.div_le_div_right (c := sBit * f) (Nat.le_add_left j (sBit * f - s)); omega), Bool.false_and]
    let v' : ℕ → ℕ → ℕ := fun i r => if b i = 1 then v i ((r + f - 2 ^ k) % f) else v i r
    have hv'_fit : ∀ i < n, Fits sBit f (v' i) := fun i hi r _ => by dsimp only [v']; split_ifs; exact hv i hi _ (Nat.mod_lt _ hf); exact hv i hi r (by assumption)
    have hstep : packed (sBit * f) n (fun i => packed sBit f (v i) - actFn i) +
        packed (sBit * f) n (fun i => (actFn i - topFn i) <<< s) +
        packed (sBit * f) n (fun i => topFn i >>> (sBit * f - s)) = packed (sBit * f) n (fun i => packed sBit f (v' i)) := by
      rw [pack_add, pack_add]; refine pack_congr (sBit * f) n fun i hi => ?_
      have := hb_lt i; rcases (show b i = 0 ∨ b i = 1 by omega) with h0 | h1
      · simp [actFn, topFn, v', h0]
      · simp only [actFn, topFn, v', h1, ite_true, Nat.sub_self, Nat.zero_add]; exact rot_laneS_eq hs hk_le (v i) (hv i hi)
    rw [htag, hact, htop, hsub1, hsub2, hshL, hshR, hstep]
    have hk_prev : k = 0 ∨ 2 ^ (k - 1) ≤ f := by by_cases hk0 : k = 0; exact Or.inl hk0; exact Or.inr ((Nat.pow_le_pow_right (by decide) (by omega)).trans hk_le)
    rw [orbitSLGo_eq hs hf rem hrem k hk_prev v' hv'_fit]
    refine pack_congr (sBit * f) n fun i hi => pack_congr sBit f fun r hr => ?_
    have hsplit : rem i % 2 ^ (k + 1) = rem i % 2 ^ k + 2 ^ k * b i := by dsimp only [b]; rw [Nat.shiftRight_eq_div_pow, pow_succ]; exact Nat.mod_mul
    dsimp only [v']; have := hb_lt i; rcases (show b i = 0 ∨ b i = 1 by omega) with h0 | h1
    · rw [if_neg (by omega), hsplit, h0, Nat.mul_zero, Nat.add_zero]
    · rw [if_pos h1, hsplit, h1, Nat.mul_one]; congr 1
      set a := (rem i % 2 ^ k) % f; have ha : a < f := Nat.mod_lt _ hf
      have hmod2 : (rem i % 2 ^ k + 2 ^ k) % f = (a + 2 ^ k) % f := by simp only [a, Nat.add_mod, Nat.mod_mod]
      rw [hmod2]
      by_cases hle : a ≤ r
      · have e1 : (r + f - a) % f = r - a := by rw [show r + f - a = (r - a) + f by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [e1]
        by_cases hlt2 : a + 2 ^ k < f
        · rw [Nat.mod_eq_of_lt hlt2]
          by_cases hge2 : a + 2 ^ k ≤ r
          · rw [show r - a + f - 2 ^ k = (r - (a + 2 ^ k)) + f by omega, Nat.add_mod_right, show r + f - (a + 2 ^ k) = (r - (a + 2 ^ k)) + f by omega, Nat.add_mod_right]
          · congr 1; omega
        · have hsub : (a + 2 ^ k) % f = a + 2 ^ k - f := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsub, show r + f - (a + 2 ^ k - f) = (r - (a + 2 ^ k - f)) + f by omega, Nat.add_mod_right]; congr 1; omega
      · have e1 : (r + f - a) % f = r + f - a := Nat.mod_eq_of_lt (by omega)
        rw [e1]
        by_cases hlt2 : a + 2 ^ k < f
        · rw [Nat.mod_eq_of_lt hlt2, show r + f - a + f - 2 ^ k = (r + f - (a + 2 ^ k)) + f by omega, Nat.add_mod_right]
        · have hsub : (a + 2 ^ k) % f = a + 2 ^ k - f := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsub]
          by_cases hge2 : a + 2 ^ k - f ≤ r
          · rw [show r + f - a + f - 2 ^ k = (r - (a + 2 ^ k - f)) + f by omega, Nat.add_mod_right,
                show r + f - (a + 2 ^ k - f) = (r - (a + 2 ^ k - f)) + f by omega, Nat.add_mod_right]
          · congr 1; omega
theorem orbitSL_eq {sBit f n : ℕ} (hs : 0 < sBit) (hf : 0 < f) (rem : ℕ → ℕ) (hrem : ∀ i < n, rem i < f)
    (v : ℕ → ℕ → ℕ) (hv : ∀ i < n, Fits sBit f (v i)) :
    let k := Nat.log2 f + 1
    orbitSL (sBit * f) (ones (sBit * f) n) (packed (sBit * f) n rem)
      (mkOrbitSMasks sBit f (ones (sBit * f) n) k) k
      (packed (sBit * f) n (fun i => packed sBit f (v i))) =
    packed (sBit * f) n (fun i => packed sBit f (fun r => v i ((r + f - rem i) % f))) := by
  dsimp only
  rw [orbitSLGo_eq hs hf rem hrem (Nat.log2 f + 1) (Or.inr (Nat.log2_self_le hf.ne')) v hv]
  refine pack_congr (sBit * f) n fun i hi => pack_congr sBit f fun r _ => ?_
  rw [Nat.mod_eq_of_lt ((hrem i hi).trans Nat.lt_log2_self), Nat.mod_eq_of_lt (hrem i hi)]
def finishSBToRowsC (cBits f rBits bBits opSF rowMask : ℕ) (tm smSF ps : List (ℕ × ℕ)) (remSF locSF : ℕ) : List ℕ :=
  let sBit := 1 <<< cBits; let p := sBit * f; let rW := 1 <<< (cBits + rBits)
  load (orbitSL p opSF remSF tm (Nat.log2 f + 1) locSF) fun rot =>
  load (if p = rW then rot else applySpreadL smSF rot) fun wide =>
  load (applySwapsL ps wide) fun trans =>
    extractCopRows f (1 <<< (cBits + bBits)) rowMask trans
theorem packed_extract_lane_f {w n i : ℕ} (f : ℕ → ℕ) (hf : Fits w n f) (hi : i < n) :
    ((packed w n f >>> (w * i)) &&& ((1 <<< w) - 1)) = f i := by
  have hl := lane_word w n f hf hi
  rw [lane, ← Nat.and_two_pow_sub_one_eq_mod] at hl; rw [Nat.one_shiftLeft]; exact hl
theorem finishSBToRowsC_getD {cBits f rBits bBits : ℕ} (hc : cBits ∈ [0, 2, 3])
    (hf : 0 < f) (hrBits : f ≤ 2 ^ rBits)
    (hswap : (rBits, bBits) ∈ [(4, 14), (5, 13), (6, 13), (7, 13), (6, 12), (7, 12), (7, 11)])
    (u len : ℕ → ℕ) (hcnt : ∀ i < 2 ^ bBits, ∀ r < f, localCount f (u i) (len i) r < 2 ^ (2 ^ cBits)) :
    let sBit := 2 ^ cBits; let p := sBit * f; let rW := 1 <<< (cBits + rBits)
    let opSF := pat1 p bBits
    let tm := mkOrbitSMasks sBit f opSF (Nat.log2 f + 1)
    let smSF := if p = rW then [] else mkSpreadMasks bBits p rW
    let ps := preSwaps (cBits + rBits + bBits) (swapsC cBits rBits bBits)
    let rowMask := (1 <<< (1 <<< (cBits + bBits))) - 1
    let remSF := packed p (2 ^ bBits) (fun i => u i % f)
    let locSF := packed p (2 ^ bBits) (fun i => packed sBit f (fun r => localCount f (u i) (len i) r))
    (finishSBToRowsC cBits f rBits bBits opSF rowMask tm smSF ps remSF locSF).length = (copRes f).length ∧
    ∀ j < (copRes f).length,
      (finishSBToRowsC cBits f rBits bBits opSF rowMask tm smSF ps remSF locSF).getD j 0 =
        packed sBit (2 ^ bBits) (fun i => oddCellCount f (u i) (len i) (oddIdx f ((copRes f).getD j 0))) := by
  dsimp only
  set sBit := 2 ^ cBits
  have hsBit_pos : 0 < sBit := Nat.two_pow_pos cBits
  have hp_pos : 0 < sBit * f := Nat.mul_pos hsBit_pos hf
  unfold finishSBToRowsC; dsimp only
  rw [Nat.one_shiftLeft (n := cBits), load_eq, load_eq, load_eq, pat1_eq (sBit * f) bBits hp_pos]
  rw [orbitSL_eq hsBit_pos hf (fun i => u i % f) (fun i _ => Nat.mod_lt (u i) hf)
    (fun i r => localCount f (u i) (len i) r) (fun i hi r hr => hcnt i hi r hr)]
  have hrot_eq : packed (sBit * f) (2 ^ bBits) (fun i => packed sBit f (fun r => localCount f (u i) (len i) ((r + f - u i % f) % f))) =
      packed (sBit * f) (2 ^ bBits) (fun i => packed sBit f (fun r => oddCellCount f (u i) (len i) r)) :=
    pack_congr _ _ fun i _ => pack_congr _ _ fun r hr => localCount_rot_eq hf hr
  rw [hrot_eq]
  have hocc_lt : ∀ i < 2 ^ bBits, ∀ r < f, oddCellCount f (u i) (len i) r < 2 ^ sBit := fun i hi r hr => by
    rw [← localCount_rot_eq hf hr]; exact hcnt i hi _ (Nat.mod_lt _ hf)
  have hsf_le : sBit * f ≤ 2 ^ (cBits + rBits) := by rw [pow_add]; exact Nat.mul_le_mul_left sBit hrBits
  have hfitSF : Fits (sBit * f) (2 ^ bBits) (fun i => packed sBit f (fun r => oddCellCount f (u i) (len i) r)) :=
    fun i hi => packed_lt sBit f _ (fun r hr => hocc_lt i hi r hr)
  have hwide : (if sBit * f = 1 <<< (cBits + rBits) then
        packed (sBit * f) (2 ^ bBits) (fun i => packed sBit f (fun r => oddCellCount f (u i) (len i) r))
      else applySpreadL (if sBit * f = 1 <<< (cBits + rBits) then [] else mkSpreadMasks bBits (sBit * f) (1 <<< (cBits + rBits)))
        (packed (sBit * f) (2 ^ bBits) (fun i => packed sBit f (fun r => oddCellCount f (u i) (len i) r)))) =
      packed (2 ^ (cBits + rBits)) (2 ^ bBits) (fun i => packed sBit (2 ^ rBits) (fun r => if i < 2 ^ bBits ∧ r < f then oddCellCount f (u i) (len i) r else 0)) := by
    have hsp : (if sBit * f = 1 <<< (cBits + rBits) then
          packed (sBit * f) (2 ^ bBits) (fun i => packed sBit f (fun r => oddCellCount f (u i) (len i) r))
        else applySpreadL (if sBit * f = 1 <<< (cBits + rBits) then [] else mkSpreadMasks bBits (sBit * f) (1 <<< (cBits + rBits)))
          (packed (sBit * f) (2 ^ bBits) (fun i => packed sBit f (fun r => oddCellCount f (u i) (len i) r)))) =
        packed (2 ^ (cBits + rBits)) (2 ^ bBits) (fun i => packed sBit f (fun r => oddCellCount f (u i) (len i) r)) := by
      rw [Nat.one_shiftLeft]
      by_cases h : sBit * f = 2 ^ (cBits + rBits)
      · rw [ite_eq_left h, h]
      · rw [ite_eq_right h, ite_eq_right h, applySpreadL_eq]; exact applySpreadMasks_eq bBits (sBit * f) (2 ^ (cBits + rBits)) hp_pos hsf_le _ hfitSF
    rw [hsp]; refine pack_congr _ _ fun i hi => ?_
    unfold packed word
    have hpad : 2 ^ rBits = f + (2 ^ rBits - f) := by omega
    conv_rhs => rw [hpad, Finset.sum_range_add]
    have hz : ∑ x ∈ range (2 ^ rBits - f), (if i < 2 ^ bBits ∧ f + x < f then oddCellCount f (u i) (len i) (f + x) else 0) * (2 ^ sBit) ^ (f + x) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [show ¬ f + x < f by omega]
    rw [hz, Nat.add_zero]; exact sum_congr rfl fun r hr => by simp [hi, mem_range.mp hr]
  rw [hwide, applySwapsL_eq, applyPreSwaps_eq]
  obtain ⟨hval, htgt⟩ := swapsC_valid hc hswap
  let F : ℕ → ℕ → ℕ := fun i r => if i < 2 ^ bBits ∧ r < f then oddCellCount f (u i) (len i) r else 0
  have hF_lt : ∀ i r, F i r < 2 ^ sBit := fun i r => by dsimp only [F]; split_ifs with h; exact hocc_lt i h.1 r h.2; exact Nat.two_pow_pos _
  rw [transposeC_eq cBits rBits bBits (swapsC cBits rBits bBits) hval htgt F hF_lt, Nat.one_shiftLeft]
  refine ⟨by simp [extractCopRows], fun j hj => ?_⟩
  unfold extractCopRows
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getD_eq_getElem _ _ hj]
  set c := (copRes f)[j]
  have hidx_lt : oddIdx f c < f := oddIdx_lt hf c
  have hfitT : Fits (2 ^ (cBits + bBits)) (2 ^ rBits) (fun r => packed sBit (2 ^ bBits) (fun i => F i r)) := fun r _ => by
    rw [show 2 ^ (cBits + bBits) = sBit * 2 ^ bBits by rw [pow_add]]
    exact packed_lt sBit (2 ^ bBits) _ (fun i _ => hF_lt i r)
  rw [packed_extract_lane_f _ hfitT (hidx_lt.trans_le hrBits)]
  exact pack_congr sBit (2 ^ bBits) fun i hi => by simp [F, hi, hidx_lt]
theorem oddPayload_eq_packed1_localCount {f u len : ℕ} (hf : 0 < f) (hlen : len ≤ f) :
    oddPayload u len = packed 1 f (fun r => localCount f u len r) := by
  have hlc_lt : ∀ r < f, localCount f u len r < 2 := fun r _ => by
    have h1 := localCount_le (f := f) (u := u) (len := len) (r := r) hf
    have h2 : (len + f - 1) / f ≤ 1 := (Nat.div_le_iff_le_mul_add_pred hf).mpr (by omega)
    omega
  have hlc_val : ∀ r < f, localCount f u len r = if r < len ∧ oddLive (u + r) then 1 else 0 := fun r hr => by
    unfold localCount
    by_cases hrl : r < len
    · have hfilt : (range len).filter (fun t => oddLive (u + t) && decide (t % f = r)) =
          if oddLive (u + r) then {r} else ∅ := by
        ext t; simp only [mem_filter, mem_range, Bool.and_eq_true, decide_eq_true_eq]
        by_cases hl : oddLive (u + r)
        · simp only [hl, ite_true, mem_singleton]; constructor
          · rintro ⟨htl, _, hmod⟩; rw [Nat.mod_eq_of_lt (by omega)] at hmod; exact hmod
          · rintro rfl; exact ⟨hrl, hl, Nat.mod_eq_of_lt hr⟩
        · simp only [hl, ite_false]
          exact ⟨fun ⟨htl, htlive, hmod⟩ => by rw [Nat.mod_eq_of_lt (by omega)] at hmod; subst hmod; exact absurd htlive hl,
            fun h => absurd h (Finset.notMem_empty t)⟩
      rw [hfilt]; by_cases hl : oddLive (u + r) <;> simp [hrl, hl]
    · have hfilt : (range len).filter (fun t => oddLive (u + t) && decide (t % f = r)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro t ht
        have htl : t < len := mem_range.mp ht
        simp [Nat.mod_eq_of_lt (by omega : t < f), show t ≠ r by omega]
      rw [hfilt]; simp [hrl]
  apply Nat.eq_of_testBit_eq; intro r
  rw [oddPayload_testBit]
  rw [packed_testBit_cd (by decide) (fun r => localCount f u len r) (fun k hk => hlc_lt k hk) r, Nat.div_one, Nat.mod_one]
  by_cases hrf : r < f
  · rw [decide_eq_true hrf, Bool.true_and, hlc_val r hrf]
    by_cases hrl : r < len <;> cases hl : oddLive (u + r) <;> simp [hrl, hl]
  · rw [decide_eq_false hrf, Bool.false_and, decide_eq_false (by omega), Bool.false_and]
def nKeep4 : ℕ := (1 <<< 64) - 1
def nMove4 : ℕ := ((1 <<< 64) - 1) <<< 64
def nKeep3 : ℕ := ((1 <<< 32) - 1) * (1 + (1 <<< 256))
def nMove3 : ℕ := (((1 <<< 32) - 1) <<< 32) * (1 + (1 <<< 256))
def nKeep2 : ℕ := ((1 <<< 16) - 1) * pat1 128 2
def nMove2 : ℕ := (((1 <<< 16) - 1) <<< 16) * pat1 128 2
def nKeep1 : ℕ := ((1 <<< 8) - 1) * pat1 64 3
def nMove1 : ℕ := (((1 <<< 8) - 1) <<< 8) * pat1 64 3
def nKeep0 : ℕ := 0xf * pat1 32 4
def nMove0 : ℕ := (0xf <<< 4) * pat1 32 4
def scatter4L (K k4 m4 k3 m3 k2 m2 k1 m1 k0 m0 x : ℕ) : ℕ :=
  load (if 16 < K then (x &&& k4) ||| ((x &&& m4) <<< 192) else x) fun y0 =>
  load (if 8 < K then (y0 &&& k3) ||| ((y0 &&& m3) <<< 96) else y0) fun y1 =>
  load (if 4 < K then (y1 &&& k2) ||| ((y1 &&& m2) <<< 48) else y1) fun y2 =>
  load (if 2 < K then (y2 &&& k1) ||| ((y2 &&& m1) <<< 24) else y2) fun y3 =>
    if 1 < K then (y3 &&& k0) ||| ((y3 &&& m0) <<< 12) else y3
def scat4Lane (K v : ℕ) : ℕ :=
  let y0 := if 16 < K then (v &&& nKeep4) ||| ((v &&& nMove4) <<< 192) else v
  let y1 := if 8 < K then (y0 &&& nKeep3) ||| ((y0 &&& nMove3) <<< 96) else y0
  let y2 := if 4 < K then (y1 &&& nKeep2) ||| ((y1 &&& nMove2) <<< 48) else y1
  let y3 := if 2 < K then (y2 &&& nKeep1) ||| ((y2 &&& nMove1) <<< 24) else y2
  if 1 < K then (y3 &&& nKeep0) ||| ((y3 &&& nMove0) <<< 12) else y3
private theorem scat4Lane_bit_check :
    (List.range 27).all (fun K =>
      (List.range K).all (fun m =>
        (List.range 4).all (fun u =>
          decide (scat4Lane K (1 <<< (4 * m + u)) = 1 <<< (16 * m + u))))) = true := by decide +kernel
theorem scat4_stage_chk :
    (List.range 27).all (fun K =>
      (List.range (4 * K)).all (fun j =>
        let z := 1 <<< j
        let y0 := if 16 < K then (z &&& nKeep4) ||| ((z &&& nMove4) <<< 192) else z
        let y1 := if 8 < K then (y0 &&& nKeep3) ||| ((y0 &&& nMove3) <<< 96) else y0
        let y2 := if 4 < K then (y1 &&& nKeep2) ||| ((y1 &&& nMove2) <<< 48) else y1
        let y3 := if 2 < K then (y2 &&& nKeep1) ||| ((y2 &&& nMove1) <<< 24) else y2
        let lim := 1 <<< (16 * K)
        decide ((!(16 < K) || ((z &&& nMove4) <<< 192 < lim)) ∧
                (!(8 < K) || ((y0 &&& nMove3) <<< 96 < lim)) ∧
                (!(4 < K) || ((y1 &&& nMove2) <<< 48 < lim)) ∧
                (!(2 < K) || ((y2 &&& nMove1) <<< 24 < lim)) ∧
                (!(1 < K) || ((y3 &&& nMove0) <<< 12 < lim))))) = true := by decide +kernel
theorem or_linear_bound {M B : ℕ} (F : ℕ → ℕ) (h0 : F 0 = 0)
    (hor : ∀ a b, F (a ||| b) = F a ||| F b) (hb : ∀ j < M, F (1 <<< j) < 2 ^ B) :
    ∀ x < 2 ^ M, F x < 2 ^ B := by
  have aux : ∀ N, N ≤ M → ∀ z < 2 ^ N, F z < 2 ^ B := by
    intro N; induction N with
    | zero => intro _ z hz; rw [pow_zero] at hz; obtain rfl : z = 0 := (by omega); rw [h0]; exact Nat.two_pow_pos _
    | succ N ih =>
      intro hN z hz; set lo := z % 2 ^ N; have hlo : lo < 2 ^ N := Nat.mod_lt z (Nat.two_pow_pos N)
      have hsp : z = lo ||| (if z.testBit N then 1 <<< N else 0) := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_or, Nat.testBit_mod_two_pow]
        by_cases hk : k < N
        · rw [decide_eq_true hk, Bool.true_and]; split_ifs <;> simp [Nat.one_shiftLeft, Nat.testBit_two_pow, show N ≠ k by omega]
        · rw [decide_eq_false hk, Bool.false_and, Bool.false_or]
          by_cases hkN : k = N
          · subst hkN; cases h : z.testBit k <;> simp [h, Nat.one_shiftLeft]
          · rw [Nat.testBit_lt_two_pow (hz.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
            split_ifs <;> simp [Nat.one_shiftLeft, Nat.testBit_two_pow, show N ≠ k by omega]
      rw [hsp, hor]; apply Nat.or_lt_two_pow (ih (by omega) lo hlo)
      split_ifs; exact hb N (by omega); rw [h0]; exact Nat.two_pow_pos _
  exact aux M le_rfl
theorem scat4Step_or (F : ℕ → ℕ) (km mm s : ℕ) (hF : ∀ a b, F (a ||| b) = F a ||| F b) (a b : ℕ) :
    ((F (a ||| b) &&& km) ||| ((F (a ||| b) &&& mm) <<< s)) =
    ((F a &&& km) ||| ((F a &&& mm) <<< s)) ||| ((F b &&& km) ||| ((F b &&& mm) <<< s)) := by
  rw [hF]; apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
  cases (F a).testBit k <;> cases (F b).testBit k <;> cases km.testBit k <;>
    cases decide (s ≤ k) <;> cases (F a).testBit (k - s) <;> cases (F b).testBit (k - s) <;> cases mm.testBit (k - s) <;> rfl
theorem scat4Move_or (F : ℕ → ℕ) (mm s : ℕ) (hF : ∀ a b, F (a ||| b) = F a ||| F b) (a b : ℕ) :
    ((F (a ||| b) &&& mm) <<< s) = ((F a &&& mm) <<< s) ||| ((F b &&& mm) <<< s) := by
  rw [hF]; apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
  cases decide (s ≤ k) <;> cases (F a).testBit (k - s) <;> cases (F b).testBit (k - s) <;> cases mm.testBit (k - s) <;> rfl
private theorem scat4Lane_or (K a b : ℕ) : scat4Lane K (a ||| b) = scat4Lane K a ||| scat4Lane K b := by
  let F0 : ℕ → ℕ := fun z => if 16 < K then (z &&& nKeep4) ||| ((z &&& nMove4) <<< 192) else z
  let F1 : ℕ → ℕ := fun z => if 8 < K then (F0 z &&& nKeep3) ||| ((F0 z &&& nMove3) <<< 96) else F0 z
  let F2 : ℕ → ℕ := fun z => if 4 < K then (F1 z &&& nKeep2) ||| ((F1 z &&& nMove2) <<< 48) else F1 z
  let F3 : ℕ → ℕ := fun z => if 2 < K then (F2 z &&& nKeep1) ||| ((F2 z &&& nMove1) <<< 24) else F2 z
  have h0 : ∀ x y, F0 (x ||| y) = F0 x ||| F0 y := fun x y => by dsimp only [F0]; split_ifs; exact scat4Step_or id _ _ _ (fun _ _ => rfl) x y; rfl
  have h1 : ∀ x y, F1 (x ||| y) = F1 x ||| F1 y := fun x y => by dsimp only [F1]; split_ifs; exact scat4Step_or F0 _ _ _ h0 x y; exact h0 x y
  have h2 : ∀ x y, F2 (x ||| y) = F2 x ||| F2 y := fun x y => by dsimp only [F2]; split_ifs; exact scat4Step_or F1 _ _ _ h1 x y; exact h1 x y
  have h3 : ∀ x y, F3 (x ||| y) = F3 x ||| F3 y := fun x y => by dsimp only [F3]; split_ifs; exact scat4Step_or F2 _ _ _ h2 x y; exact h2 x y
  unfold scat4Lane
  change (if 1 < K then (F3 (a ||| b) &&& nKeep0) ||| ((F3 (a ||| b) &&& nMove0) <<< 12) else F3 (a ||| b)) =
    (if 1 < K then (F3 a &&& nKeep0) ||| ((F3 a &&& nMove0) <<< 12) else F3 a) |||
    (if 1 < K then (F3 b &&& nKeep0) ||| ((F3 b &&& nMove0) <<< 12) else F3 b)
  split_ifs; exact scat4Step_or F3 _ _ _ h3 a b; exact h3 a b
private theorem scat4Lane_zero (K : ℕ) : scat4Lane K 0 = 0 := by unfold scat4Lane; split_ifs <;> simp
theorem scat4Lane_packed {K : ℕ} (hK : K ≤ 26) (v : ℕ → ℕ) (hv : Fits 4 K v) :
    scat4Lane K (packed 4 K v) = packed 16 K v := by
  have hbit : ∀ j < 4 * K, scat4Lane K (1 <<< j) = 1 <<< (16 * (j / 4) + j % 4) := fun j hj => by
    have h1 := List.all_eq_true.mp scat4Lane_bit_check K (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h1 (j / 4) (List.mem_range.mpr (by omega))
    have h3 := of_decide_eq_true (List.all_eq_true.mp h2 (j % 4) (List.mem_range.mpr (Nat.mod_lt j (by decide))))
    rwa [Nat.div_add_mod] at h3
  have hgen : ∀ N, N ≤ 4 * K → ∀ x < 2 ^ N,
      ∀ k, (scat4Lane K x).testBit k = (decide (k / 16 < K ∧ k % 16 < 4) && x.testBit (4 * (k / 16) + k % 16)) := by
    intro N; induction N with
    | zero =>
      intro _ x hx k; rw [pow_zero] at hx; have : x = 0 := by omega
      subst this; simp [scat4Lane_zero]
    | succ N ih =>
      intro hN x hx k; set lo := x % 2 ^ N; have hlo : lo < 2 ^ N := Nat.mod_lt x (Nat.two_pow_pos N)
      have hsp : x = lo ||| (if x.testBit N then 1 <<< N else 0) := by
        apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.testBit_or, Nat.testBit_mod_two_pow]
        by_cases hj : j < N
        · rw [decide_eq_true hj, Bool.true_and]; split_ifs <;> simp [Nat.one_shiftLeft, Nat.testBit_two_pow, show N ≠ j by omega]
        · rw [decide_eq_false hj, Bool.false_and, Bool.false_or]
          by_cases hjN : j = N
          · subst hjN; cases h : x.testBit j <;> simp [h, Nat.one_shiftLeft]
          · rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
            split_ifs <;> simp [Nat.one_shiftLeft, Nat.testBit_two_pow, show N ≠ j by omega]
      conv_lhs => rw [hsp, scat4Lane_or, Nat.testBit_or, ih (by omega) lo hlo k]
      have htop : (scat4Lane K (if x.testBit N then 1 <<< N else 0)).testBit k =
          (x.testBit N && decide (16 * (N / 4) + N % 4 = k)) := by
        cases h : x.testBit N
        · simp [scat4Lane_zero]
        · simp only [ite_true, Bool.true_and]; rw [hbit N (by omega), Nat.one_shiftLeft, Nat.testBit_two_pow]
      rw [htop]; dsimp only [lo]; rw [Nat.testBit_mod_two_pow]
      have hNdm := Nat.div_add_mod N 4; have hNrm : N % 4 < 4 := Nat.mod_lt N (by decide)
      have hdm := Nat.div_add_mod k 16; have hkrm : k % 16 < 16 := Nat.mod_lt k (by decide)
      by_cases hcond : k / 16 < K ∧ k % 16 < 4
      · simp only [decide_eq_true hcond, Bool.true_and]
        by_cases heq : 4 * (k / 16) + k % 16 = N
        · have hN1 : N / 4 = k / 16 := by omega
          have hN2 : N % 4 = k % 16 := by omega
          rw [heq, decide_eq_false (by omega), Bool.false_and, Bool.false_or, hN1, hN2, decide_eq_true (by omega), Bool.and_true]
        · have hne2 : 16 * (N / 4) + N % 4 ≠ k := by intro h; omega
          rw [decide_eq_false hne2, Bool.and_false, Bool.or_false]
          by_cases hlt : 4 * (k / 16) + k % 16 < N
          · simp [hlt]
          · rw [decide_eq_false hlt, Bool.false_and,
              Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
      · simp only [decide_eq_false hcond, Bool.false_and, Bool.false_or]
        have hne2 : 16 * (N / 4) + N % 4 ≠ k := by intro h; omega
        rw [decide_eq_false hne2, Bool.and_false]
  apply Nat.eq_of_testBit_eq; intro k
  rw [hgen (4 * K) le_rfl (packed 4 K v) (packed_lt 4 K v hv) k]
  rw [packed_testBit_cd (by decide) v (fun i hi => (hv i hi).trans (by decide)) k]
  by_cases hk : k / 16 < K
  · by_cases hm : k % 16 < 4
    · rw [decide_eq_true ⟨hk, hm⟩, Bool.true_and, decide_eq_true hk, Bool.true_and,
        packed_testBit_cd (by decide) v hv (4 * (k / 16) + k % 16)]
      rw [show (4 * (k / 16) + k % 16) / 4 = k / 16 by omega, show (4 * (k / 16) + k % 16) % 4 = k % 16 by omega, decide_eq_true hk, Bool.true_and]
    · rw [decide_eq_false (by omega), Bool.false_and, decide_eq_true hk, Bool.true_and,
        Nat.testBit_lt_two_pow ((hv (k / 16) hk).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
  · rw [decide_eq_false (by omega), Bool.false_and, decide_eq_false hk, Bool.false_and]
theorem and_trunc_f {a m W : ℕ} (ha : a < 2 ^ W) : a &&& (m &&& ((1 <<< W) - 1)) = a &&& m := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases hk : k < W; simp [hk]
  rw [Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]; simp
theorem scat4Step_packed {W n s km mm : ℕ} (hW : 0 < W)
    (v : ℕ → ℕ) (hv : Fits W n v) (hkm : km < 2 ^ W) (hmm : mm < 2 ^ W)
    (hfit : ∀ i < n, (v i &&& mm) <<< s < 2 ^ W) :
    ((packed W n v &&& (ones W n * km)) ||| ((packed W n v &&& (ones W n * mm)) <<< s)) =
      packed W n (fun i => (v i &&& km) ||| ((v i &&& mm) <<< s)) := by
  rw [constant_eq W n km hW, constant_eq W n mm hW,
    packed_andL hW _ _ hv (fun _ _ => hkm), packed_andL hW _ _ hv (fun _ _ => hmm)]
  have hsh : packed W n (fun i => v i &&& mm) <<< s = packed W n (fun i => (v i &&& mm) <<< s) := by
    rw [Nat.shiftLeft_eq, Nat.mul_comm, scale_pack]; exact pack_congr W n fun _ _ => by rw [Nat.shiftLeft_eq, Nat.mul_comm]
  rw [hsh]; exact Low43.HistLanes.packed_or hW (fun i hi => Nat.lt_of_le_of_lt Nat.and_le_left (hv i hi)) hfit
end Task4791Tiers
