import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCommon

namespace Task4791Tiers
open Finset Cyclo43.Words Cyclo43.MomentLaw Low43.LogShort Low43.BinTransfer
open Task4791Edges Task4791Bridge
open Low43.HistLanes (remainder reach)
open Low43.CommonBands (repeatBits)
open Low43.HistSwap (dswap swapMask applySwaps ValidL rho tgt transpose_eq)
theorem low_packed_eq (w n : ℕ) (f : ℕ → ℕ) :
    Low43.HistLanes.packed w n f = packed w n f := rfl
theorem low_ones_eq (w n : ℕ) :
    Low43.HistLanes.ones w n = ones w n := rfl
theorem packed_and {w n : ℕ} (hw : 0 < w) (f g : ℕ → ℕ) (hf : Fits w n f) (hg : Fits w n g) :
    packed w n f &&& packed w n g = packed w n (fun i => f i &&& g i) :=
  Low43.Words.word_and hw f g hf hg
theorem packed_or' {w n : ℕ} (hw : 0 < w) {f g : ℕ → ℕ} (hf : Fits w n f) (hg : Fits w n g) :
    packed w n f ||| packed w n g = packed w n (fun i => f i ||| g i) :=
  Low43.HistLanes.packed_or hw hf hg
private theorem packed_xor' {w n : ℕ} (hw : 0 < w) {f g : ℕ → ℕ} (hf : Fits w n f) (hg : Fits w n g) :
    packed w n f ^^^ packed w n g = packed w n (fun i => f i ^^^ g i) :=
  Low43.HistLanes.packed_xor hw hf hg
private theorem packed_pairs (w n : ℕ) (f : ℕ → ℕ) :
    packed w (2 * n) f = packed (2 * w) n (fun i => f (2 * i) + f (2 * i + 1) * 2 ^ w) :=
  Low43.HistLanes.pairs w n f
private theorem packed_concat_eq (w n1 n2 N : ℕ) (hN : n1 + n2 = N) (f : ℕ → ℕ) :
    packed w n1 f + (packed w n2 (fun i => f (n1 + i)) <<< (w * n1)) = packed w N f := by
  subst hN
  rw [Nat.shiftLeft_eq, pow_mul, Nat.mul_comm _ ((2 ^ w) ^ n1)]
  exact (Cyclo43.Words.split (2 ^ w) n1 n2 f).symm
private theorem packed_snoc_eq (w n N : ℕ) (hN : n + 1 = N) (f : ℕ → ℕ) :
    packed w n f + (f n <<< (w * n)) = packed w N f := by
  have h := packed_concat_eq w n 1 N hN f
  have h1 : packed w 1 (fun i => f (n + i)) = f n := by simp [packed, word]
  rwa [h1] at h
private theorem clamp_tail_packed (w n1 n2 N k c : ℕ) (hw : 0 < w) (hn : n1 + n2 = N)
    (hk : n2 < 2 ^ k) (hc : c < 2 ^ w) (f g : ℕ → ℕ) (hfit : Fits w N f)
    (hL : ∀ i < n1, f i = g i) (hR : ∀ i < n2, c = g (n1 + i)) :
    force (packed w N f &&& ((1 <<< (w * n1)) - 1)) (fun lo =>
      force (repeatBitsBin k w n2 c) (fun hi => lo + (hi <<< (w * n1)))) = packed w N g := by
  rw [force_eq, force_eq]
  have hs := packed_slice_range (w := w) (N := N) (off := 0) (len := n1) hw (by omega) f hfit
  rw [Nat.mul_zero, Nat.shiftRight_zero] at hs
  have hlo : packed w N f &&& ((1 <<< (w * n1)) - 1) = packed w n1 g :=
    hs.trans (pack_congr w n1 fun i hi => by rw [Nat.zero_add]; exact hL i hi)
  have hhi : repeatBitsBin k w n2 c = packed w n2 (fun i => g (n1 + i)) :=
    (repeatBitsBin_eq k w n2 c hw hc hk).trans (pack_congr w n2 hR)
  rw [hlo, hhi]
  exact packed_concat_eq w n1 n2 N hn g
private theorem shift_snoc_packed (w n N : ℕ) (hw : 0 < w) (hN : n + 1 = N)
    (u : ℕ → ℕ) (hfit : Fits w N u) :
    (packed w N u >>> w) + (u N <<< (w * n)) = packed w N (fun i => u (i + 1)) := by
  have hs := packed_slice_range (w := w) (N := N) (off := 1) (len := n) hw (by omega) u hfit
  have hlt : packed w N u >>> w < 2 ^ (w * n) := by
    rw [Nat.shiftRight_eq_div_pow]
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [← pow_add, show w * n + w = w * N by rw [← hN, Nat.mul_add, Nat.mul_one]]
    exact packed_lt w N u hfit
  have hshr : packed w N u >>> w = packed w n (fun i => u (i + 1)) := by
    rw [← Nat.mod_eq_of_lt hlt, ← Nat.and_two_pow_sub_one_eq_mod, ← Nat.one_shiftLeft]
    rw [Nat.mul_one] at hs
    exact hs.trans (pack_congr w n fun j _ => by rw [Nat.add_comm])
  rw [hshr, show u N = (fun i => u (i + 1)) n by rw [← hN]]
  exact packed_snoc_eq w n N hN (fun i => u (i + 1))
theorem or_eq_add_of_and_zero : ∀ a b : ℕ, a &&& b = 0 → a ||| b = a + b := by
  intro a b h
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases ha : a = 0
    · subst ha; simp
    · by_cases hb : b = 0
      · subst hb; simp
      · have hmod_and : (a % 2) &&& (b % 2) = 0 := by
          have := congrArg (fun z => z % 2) h
          simpa [Nat.and_mod_two_pow (n := 1)] using this
        have hdiv_and : (a / 2) &&& (b / 2) = 0 := by
          have := congrArg (fun z => z / 2) h
          simpa [Nat.and_div_two_pow (n := 1)] using this
        have hrec := ih (a / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)) (b / 2) hdiv_and
        have hdiv_or : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
          simpa using Nat.or_div_two_pow (a := a) (b := b) (n := 1)
        have hmod_or : (a ||| b) % 2 = (a % 2) ||| (b % 2) := by
          simpa using Nat.or_mod_two_pow (a := a) (b := b) (n := 1)
        have hbit : (a % 2) ||| (b % 2) = a % 2 + b % 2 := by
          have ha2 : a % 2 < 2 := Nat.mod_lt a (by decide)
          have hb2 : b % 2 < 2 := Nat.mod_lt b (by decide)
          interval_cases (a % 2) <;> interval_cases (b % 2) <;> simp_all
        have d1 := Nat.div_add_mod (a ||| b) 2
        have d2 := Nat.div_add_mod a 2
        have d3 := Nat.div_add_mod b 2
        omega
theorem packed_testBit {w n : ℕ} (hw : 0 < w) (f : ℕ → ℕ) (hf : Fits w n f) (k : ℕ) :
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
def forcePairList {α : Type} : List (ℕ × ℕ) → (List (ℕ × ℕ) → α) → α
  | [], k => k []
  | (a, b) :: rest, k => force a fun a => force b fun b => forcePairList rest fun r => k ((a, b) :: r)
def forceTripleList {α : Type} : List (ℕ × ℕ × ℕ) → (List (ℕ × ℕ × ℕ) → α) → α
  | [], k => k []
  | (a, b, c) :: rest, k => force a fun a => force b fun b => force c fun c =>
      forceTripleList rest fun r => k ((a, b, c) :: r)
def forceNatList {α : Type} : List ℕ → (List ℕ → α) → α
  | [], k => k []
  | a :: rest, k => force a fun a => forceNatList rest fun r => k (a :: r)
theorem forcePairList_eq {α : Type} : ∀ (L : List (ℕ × ℕ)) (k : List (ℕ × ℕ) → α),
    forcePairList L k = k L
  | [], _ => rfl
  | (a, b) :: rest, k => by simp only [forcePairList, force_eq, forcePairList_eq]
theorem forceTripleList_eq {α : Type} : ∀ (L : List (ℕ × ℕ × ℕ)) (k : List (ℕ × ℕ × ℕ) → α),
    forceTripleList L k = k L
  | [], _ => rfl
  | (a, b, c) :: rest, k => by simp only [forceTripleList, force_eq, forceTripleList_eq]
theorem forceNatList_eq {α : Type} : ∀ (L : List ℕ) (k : List ℕ → α),
    forceNatList L k = k L
  | [], _ => rfl
  | a :: rest, k => by simp only [forceNatList, force_eq, forceNatList_eq]
def reachF (p op addr : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x =>
    force x fun x =>
    force ((addr >>> k) &&& op) fun bit =>
    force (x &&& ((bit <<< p) - bit)) fun moved =>
      reachF p op addr k (x - moved + (moved <<< (1 <<< k)))
theorem reachF_eq (p op addr : ℕ) : ∀ (k x : ℕ), reachF p op addr k x = reach p op addr k x
  | 0, _ => rfl
  | k + 1, x => by
    unfold reachF reach Low43.HistLanes.wideMask
    rw [force_eq, force_eq, force_eq]
    exact reachF_eq p op addr k _
def preSwaps (n : ℕ) (L : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  L.map fun p => ((1 <<< p.1) - (1 <<< p.2), swapMask n p.1 p.2)
def applyPreSwaps : List (ℕ × ℕ) → ℕ → ℕ
  | [], x => x
  | (s, m) :: rest, x => force x fun x => applyPreSwaps rest (dswap s m x)
theorem applyPreSwaps_eq (n : ℕ) : ∀ (L : List (ℕ × ℕ)) (x : ℕ),
    applyPreSwaps (preSwaps n L) x = applySwaps n L x
  | [], _ => rfl
  | p :: rest, x => by
    change applyPreSwaps (((1 <<< p.1) - (1 <<< p.2), swapMask n p.1 p.2) :: preSwaps n rest) x = _
    simp only [applyPreSwaps, force_eq, applySwaps, Low43.HistSwap.swapAB, Nat.one_shiftLeft]
    exact applyPreSwaps_eq n rest _
def oddEdgeC (j : ℕ) : ℕ := min (oddEdge j) 500000000
theorem edge_10864959_le : Task4791Edges.edge 10864959 ≤ 1000000000 := by decide +kernel
theorem edge_10864960_gt : 1000000000 < Task4791Edges.edge 10864960 := by decide +kernel
theorem oddEdge_le_500M {j : ℕ} (hj : j ≤ 10864959) : oddEdge j ≤ 500000000 := by
  have h := (edge_mono hj (by decide)).trans edge_10864959_le
  unfold oddEdge; omega
theorem oddEdge_ge_500M {j : ℕ} (hj1 : 10864960 ≤ j) (hj2 : j < 15826944) :
    500000000 ≤ oddEdge j := by
  have h := edge_10864960_gt.trans_le (edge_mono hj1 hj2)
  unfold oddEdge; omega
theorem oddEdgeC_mono {j1 j2 : ℕ} (h12 : j1 ≤ j2) (hj2 : j2 < 15826944) :
    oddEdgeC j1 ≤ oddEdgeC j2 :=
  min_le_min_right _ (oddEdge_mono h12 hj2)
theorem oddEdgeC_le_500M (j : ℕ) : oddEdgeC j ≤ 500000000 := min_le_right _ _
theorem oddEdgeC_gap_le {j1 j2 : ℕ} (h12 : j1 ≤ j2) (hj2 : j2 < 15826944) :
    oddEdgeC j2 - oddEdgeC j1 ≤ oddEdge j2 - oddEdge j1 := by
  have hm := oddEdge_mono h12 hj2
  unfold oddEdgeC
  omega
theorem baseGapC_le {tk idx i : ℕ} (htk : tk < 4) (hidx : idx < 541) (hi : i < 2 ^ (14 - tk)) :
    oddEdgeC (16384 * (123 + idx) + 2 ^ tk * (i + 1)) -
      oddEdgeC (16384 * (123 + idx) + 2 ^ tk * i) ≤ sbMaxGap tk idx := by
  have hp : 2 ^ tk * 2 ^ (14 - tk) = 16384 := by
    rw [← pow_add, show tk + (14 - tk) = 14 by omega]; decide
  have hm : 2 ^ tk * (i + 1) ≤ 16384 := by nlinarith
  have h1 := oddEdgeC_gap_le (j1 := 16384 * (123 + idx) + 2 ^ tk * i)
    (j2 := 16384 * (123 + idx) + 2 ^ tk * (i + 1))
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_succ i)) _) (by omega)
  exact h1.trans (baseGap_le htk hidx hi)
def oddLive (k : ℕ) : Bool := decide ((2 * k + 1).Coprime wheel43)
def oddPayload (u len : ℕ) : ℕ :=
  packed 1 len (fun t => if oddLive (u + t) then 1 else 0)
theorem oddPayload_lt (u len : ℕ) : oddPayload u len < 2 ^ len := by
  unfold oddPayload
  have h := packed_lt 1 len (fun t => if oddLive (u + t) then 1 else 0) (fun _ _ => by dsimp; split <;> decide)
  simpa only [Nat.one_mul] using h
theorem oddPayload_testBit (u len t : ℕ) :
    (oddPayload u len).testBit t = (decide (t < len) && oddLive (u + t)) := by
  unfold oddPayload
  have hfit : Fits 1 len (fun s => if oddLive (u + s) then 1 else 0) := fun _ _ => by dsimp; split <;> decide
  rw [packed_testBit (by decide) _ hfit t]
  simp only [Nat.div_one, Nat.mod_one]
  by_cases ht : t < len
  · rw [decide_eq_true ht, Bool.true_and, Bool.true_and]
    cases oddLive (u + t) <;> rfl
  · simp [ht]
theorem oddPayload_merge (u l1 l2 : ℕ) :
    oddPayload u l1 ||| (oddPayload (u + l1) l2 <<< l1) = oddPayload u (l1 + l2) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, oddPayload_testBit, oddPayload_testBit, oddPayload_testBit]
  by_cases hlt : t < l1
  · have hlt2 : t < l1 + l2 := by omega
    simp [hlt, hlt2, show ¬ l1 ≤ t by omega]
  · have hge : l1 ≤ t := Nat.le_of_not_lt hlt
    have heq : u + l1 + (t - l1) = u + t := by omega
    have hiff : t - l1 < l2 ↔ t < l1 + l2 := by omega
    simp [hlt, hge, heq, hiff]
def oddCellCount (f u len r : ℕ) : ℕ :=
  ((range len).filter (fun t => oddLive (u + t) && decide ((u + t) % f = r))).card
def oddIdx (f c : ℕ) : ℕ := ((c + f - 1) * ((f + 1) / 2)) % f
theorem oddIdx_lt {f : ℕ} (hf : 0 < f) (c : ℕ) : oddIdx f c < f := Nat.mod_lt _ hf
theorem odd_mod_iff {f c k : ℕ} (hf : 0 < f) (hodd : f % 2 = 1) (hc : c < f) :
    (2 * k + 1) % f = c ↔ k % f = oddIdx f c := by
  set h := (f + 1) / 2
  have h2h : 2 * h = f + 1 := by dsimp only [h]; omega
  have h1 : (2 * k + 1 ≡ c [MOD f]) ↔ (k ≡ (c + f - 1) * h [MOD f]) := by
    constructor
    · intro hm
      have ha : 2 * k + 1 + (f - 1) ≡ c + (f - 1) [MOD f] := hm.add_right (f - 1)
      have hmul : (2 * k + f) * h ≡ (c + f - 1) * h [MOD f] := by
        have e1 : 2 * k + 1 + (f - 1) = 2 * k + f := by omega
        have e2 : c + (f - 1) = c + f - 1 := by omega
        rw [e1, e2] at ha
        exact ha.mul_right h
      have hl : (2 * k + f) * h ≡ k [MOD f] := by
        have e : (2 * k + f) * h = k + f * (k + h) := by
          have := congrArg (fun z => z * k) h2h
          linarith
        rw [e, Nat.ModEq, Nat.add_mul_mod_self_left]
      exact hl.symm.trans hmul
    · intro hm
      have hmul := hm.mul_left 2
      have hr : 2 * ((c + f - 1) * h) + 1 ≡ c [MOD f] := by
        have e : 2 * ((c + f - 1) * h) + 1 = c + f * (c + f) := by
          have : 2 * ((c + f - 1) * h) = (c + f - 1) * (2 * h) := by ring
          rw [this, h2h]
          have hcf : 1 ≤ c + f := by omega
          zify [hcf]; ring
        rw [e, Nat.ModEq, Nat.add_mul_mod_self_left]
      exact (hmul.add_right 1).trans hr
  change (2 * k + 1) % f = c % f ↔ k % f = ((c + f - 1) * h) % f at h1
  rwa [Nat.mod_eq_of_lt hc] at h1
theorem oddCellCount_eq_count {tk f c b : ℕ} (htk : tk < 4) (hf : 0 < f) (hodd : f % 2 = 1)
    (hc : c < f) (hb_lo : tierO tk ≤ b) (hb_hi : b < tierO tk + tierN1 tk) :
    let m := 2 ^ tk
    let u := oddEdgeC (m * b)
    let v := oddEdgeC (m * (b + 1))
    oddCellCount f u (v - u) (oddIdx f c) =
      Low43.BinTransfer.count f Bval (logBin (tierR tk)) 1 c b := by
  dsimp only
  set m := 2 ^ tk
  set u := oddEdgeC (m * b)
  set v := oddEdgeC (m * (b + 1))
  have hmR : m * (tierR tk : ℕ) = 524288 := tierR_mul_pow tk htk
  have hmb_le : m * b ≤ 10864959 := by
    dsimp only [m]
    interval_cases tk <;> simp only [tierO, tierN1] at hb_hi <;> omega
  have hmb1_le : m * (b + 1) ≤ 10864960 := by
    dsimp only [m]
    interval_cases tk <;> simp only [tierO, tierN1] at hb_hi <;> omega
  have hmb_ge : 2018584 ≤ m * b := by
    dsimp only [m]
    interval_cases tk <;> simp only [tierO] at hb_lo <;> omega
  have hu_eq : u = oddEdge (m * b) := min_eq_left (oddEdge_le_500M hmb_le)
  have hv_le : v ≤ 500000000 := oddEdgeC_le_500M _
  have huv : u ≤ v := oddEdgeC_mono (Nat.mul_le_mul_left m (Nat.le_succ b)) (by omega)
  have hu_ge : 23 ≤ u := by
    rw [hu_eq]
    have h46 : 46 ≤ Task4791Edges.edge (m * b) :=
      edge_2015232_ge.trans (edge_mono (by omega) (by omega))
    unfold oddEdge; omega
  rw [count_one_eq_card]
  unfold oddCellCount
  apply Finset.card_bij (fun t _ => 2 * (u + t) + 1)
  · intro t ht
    obtain ⟨htr, hpred⟩ := mem_filter.mp ht
    have htlt : t < v - u := mem_range.mp htr
    simp only [Bool.and_eq_true, oddLive, decide_eq_true_eq] at hpred
    obtain ⟨hcop, hmod⟩ := hpred
    have hk_lt : u + t < 500000000 := by omega
    have hn_ge : 2 ≤ 2 * (u + t) + 1 := by omega
    have hn_le : 2 * (u + t) + 1 ≤ Bval := by unfold Bval; omega
    have hlog_ge : b ≤ logBin (tierR tk) (2 * (u + t) + 1) := by
      rw [← le_index_dyadic hmR (by omega) (by omega)]
      have : oddEdge (m * b) ≤ u + t := by omega
      unfold oddEdge at this; omega
    have hlog_lt : logBin (tierR tk) (2 * (u + t) + 1) < b + 1 := by
      by_contra hge
      have hge' : b + 1 ≤ logBin (tierR tk) (2 * (u + t) + 1) := by omega
      have hed := (le_index_dyadic hmR (by omega) (by omega)).mpr hge'
      have hodd_le : oddEdge (m * (b + 1)) ≤ u + t := by unfold oddEdge; omega
      have : v ≤ u + t := (min_le_left _ _).trans hodd_le
      omega
    have hlog_eq : logBin (tierR tk) (2 * (u + t) + 1) = b := by omega
    have hmod' : (2 * (u + t) + 1) % f = c % f := by
      rw [Nat.mod_eq_of_lt hc, odd_mod_iff hf hodd hc]; exact hmod
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hn_ge, hn_le⟩, hcop, hlog_eq, hmod'⟩
  · intro t1 _ t2 _ heq; omega
  · intro n hn
    obtain ⟨hI, hcop, hlog, hmod⟩ := mem_filter.mp hn
    obtain ⟨hn2, hnB⟩ := mem_Icc.mp hI
    have hcop2 : n.Coprime 2 := hcop.coprime_dvd_right (by decide : 2 ∣ wheel43)
    have hn_odd : n % 2 = 1 := by
      have hndvd : ¬ 2 ∣ n := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop2.symm
      omega
    set k := n / 2
    have hnk : n = 2 * k + 1 := by dsimp only [k]; omega
    have hk_lt500 : k < 500000000 := by unfold Bval at hnB; omega
    have hed1 : Task4791Edges.edge (m * b) ≤ n :=
      (le_index_dyadic hmR (by omega) (by omega)).mpr (by omega)
    have hed2 : n < Task4791Edges.edge (m * (b + 1)) := by
      by_contra hle
      have h1 : m * (b + 1) < 15826944 := by omega
      have := (le_index_dyadic (n := n) hmR h1 (by omega)).mp (by omega)
      omega
    have hku : u ≤ k := by rw [hu_eq]; unfold oddEdge; omega
    have hkv : k < v := by
      unfold v oddEdgeC
      refine lt_min ?_ hk_lt500
      change k < Task4791Edges.edge (m * (b + 1)) / 2
      rw [hnk] at hed2
      omega
    refine ⟨k - u, ?_, by omega⟩
    have hku_add : u + (k - u) = k := by omega
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    simp only [Bool.and_eq_true, oddLive, decide_eq_true_eq, hku_add]
    refine ⟨hnk ▸ hcop, ?_⟩
    rw [← odd_mod_iff hf hodd hc, ← hnk]
    change n % f = c % f at hmod
    rwa [Nat.mod_eq_of_lt hc] at hmod
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cEdges540C : Cache (
  force (sbEdges32 540 &&& ((1 <<< (32 * 2368)) - 1)) fun lo =>
  force (repeatBitsBin 15 32 (16384 - 2368) 500000000) fun hi =>
    lo + (hi <<< (32 * 2368))
) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def sbEdgesC (idx : ℕ) : ℕ :=
  if idx < 540 then sbEdges32 idx else cEdges540C.val
theorem sbEdgesC_spec {idx : ℕ} (hidx : idx < 541) :
    sbEdgesC idx = packed 32 16384 (fun i => oddEdgeC (16384 * (123 + idx) + i)) := by
  unfold sbEdgesC
  by_cases hlt : idx < 540
  · rw [if_pos hlt, sbEdges32_spec hidx]
    refine pack_congr 32 16384 fun i hi => ?_
    exact (min_eq_left (oddEdge_le_500M (by omega))).symm
  · have h540 : idx = 540 := by omega
    subst h540
    rw [if_neg (by omega), cEdges540C.eq, sbEdges32_spec (by decide : 540 < 541)]
    have hfit : Fits 32 16384 (fun i => oddEdge (16384 * (123 + 540) + i)) := fun i hi =>
      (oddEdge_lt_2p30 (by omega)).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 30 ≤ 32))
    exact clamp_tail_packed 32 2368 (16384 - 2368) 16384 15 500000000
      (by decide) (by decide) (by decide) (by decide)
      (fun i => oddEdge (16384 * (123 + 540) + i))
      (fun i => oddEdgeC (16384 * (123 + 540) + i)) hfit
      (fun i hi => (min_eq_left (oddEdge_le_500M (by omega))).symm)
      (fun i hi => (min_eq_right (oddEdge_ge_500M (by omega) (by omega))).symm)
def sbEndC (idx : ℕ) : ℕ :=
  if idx < 540 then fastFirstOddEdge (32 * (123 + idx + 1)) else 500000000
theorem sbEndC_spec {idx : ℕ} (hidx : idx < 541) :
    sbEndC idx = oddEdgeC (16384 * (123 + idx) + 16384) := by
  unfold sbEndC
  by_cases hlt : idx < 540
  · rw [if_pos hlt, fastFirstOddEdge_eq]
    have heq : 512 * (32 * (123 + idx + 1)) = 16384 * (123 + idx) + 16384 := by ring
    rw [heq]
    exact (min_eq_left (oddEdge_le_500M (by omega))).symm
  · rw [if_neg hlt]
    have h540 : idx = 540 := by omega
    subst h540
    exact (min_eq_right (oddEdge_ge_500M (by decide) (by decide))).symm
def evens32Pre (m32 : ℕ) (cm : List (ℕ × ℕ × ℕ)) (x : ℕ) : ℕ :=
  applyCompactMasks cm (x &&& m32)
theorem evens32_eq {g : ℕ} (f : ℕ → ℕ) (hf : Fits 32 (2 ^ (g + 1)) f) :
    evens32Pre (pat1 64 g * ((1 <<< 32) - 1)) (mkCompactMasks g 64 32) (packed 32 (2 ^ (g + 1)) f) =
      packed 32 (2 ^ g) (fun i => f (2 * i)) := by
  unfold evens32Pre
  rw [pat1_eq 64 g (by decide), Nat.one_shiftLeft]
  have h1 : ones 64 (2 ^ g) * (2 ^ 32 - 1) = Low43.HistLanes.mask 64 (2 ^ g) 32 := by
    rw [← low_ones_eq, Low43.HistLanes.mask, Nat.one_shiftLeft]
  have hpairs : packed 32 (2 ^ (g + 1)) f =
      packed 64 (2 ^ g) (fun i => f (2 * i) + f (2 * i + 1) * 2 ^ 32) := by
    rw [pow_succ']
    exact packed_pairs 32 (2 ^ g) f
  have hfit64 : Fits 64 (2 ^ g) (fun i => f (2 * i) + f (2 * i + 1) * 2 ^ 32) := fun i hi => by
    have h0 := hf (2 * i) (by rw [pow_succ']; omega)
    have h1' := hf (2 * i + 1) (by rw [pow_succ']; omega)
    have e : (2 : ℕ) ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
    nlinarith
  have hslice : packed 64 (2 ^ g) (fun i => f (2 * i) + f (2 * i + 1) * 2 ^ 32) &&&
      Low43.HistLanes.mask 64 (2 ^ g) 32 = packed 64 (2 ^ g) (fun i => f (2 * i)) := by
    have hs := Low43.HistLanes.slice_eq (w := 64) (n := 2 ^ g) (by decide) 0 32 _ hfit64 (by decide)
    rw [Low43.HistLanes.slice, Nat.shiftRight_zero, low_packed_eq, low_packed_eq] at hs
    rw [hs]
    refine pack_congr 64 (2 ^ g) fun i hi => ?_
    rw [Nat.shiftRight_zero, Nat.mul_comm (f (2 * i + 1)), Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (hf (2 * i) (by rw [pow_succ']; omega))]
  rw [h1, hpairs, hslice]
  exact applyCompactMasks_eq g 64 32 (by decide) (by decide) _ (fun i hi => hf (2 * i) (by rw [pow_succ']; omega))
def subEdgesTier (m13 m12 m11 : ℕ) (cm13 cm12 cm11 : List (ℕ × ℕ × ℕ)) (tk e14 : ℕ) : ℕ :=
  match tk with
  | 0 => e14
  | 1 => evens32Pre m13 cm13 e14
  | 2 => force (evens32Pre m13 cm13 e14) fun e13 => evens32Pre m12 cm12 e13
  | _ => force (evens32Pre m13 cm13 e14) fun e13 =>
         force (evens32Pre m12 cm12 e13) fun e12 => evens32Pre m11 cm11 e12
theorem subEdgesTier_eq {tk idx : ℕ} (htk : tk < 4) (hidx : idx < 541) :
    subEdgesTier (pat1 64 13 * ((1 <<< 32) - 1)) (pat1 64 12 * ((1 <<< 32) - 1)) (pat1 64 11 * ((1 <<< 32) - 1))
      (mkCompactMasks 13 64 32) (mkCompactMasks 12 64 32) (mkCompactMasks 11 64 32) tk (sbEdgesC idx) =
      packed 32 (2 ^ (14 - tk)) (fun i => oddEdgeC (16384 * (123 + idx) + 2 ^ tk * i)) := by
  have hfit0 : Fits 32 (2 ^ 14) (fun i => oddEdgeC (16384 * (123 + idx) + i)) := fun i _ =>
    (oddEdgeC_le_500M _).trans_lt (by decide)
  have h0 : sbEdgesC idx = packed 32 (2 ^ 14) (fun i => oddEdgeC (16384 * (123 + idx) + i)) :=
    sbEdgesC_spec hidx
  interval_cases tk
  · simpa [subEdgesTier] using h0
  · simp only [subEdgesTier, h0]
    exact evens32_eq _ hfit0
  · simp only [subEdgesTier, h0, force_eq, evens32_eq _ hfit0]
    have hfit1 : Fits 32 (2 ^ 13) (fun i => oddEdgeC (16384 * (123 + idx) + 2 * i)) := fun i _ =>
      (oddEdgeC_le_500M _).trans_lt (by decide)
    rw [evens32_eq _ hfit1]
    refine pack_congr 32 (2 ^ 12) fun i _ => by congr 1; ring
  · simp only [subEdgesTier, h0, force_eq, evens32_eq _ hfit0]
    have hfit1 : Fits 32 (2 ^ 13) (fun i => oddEdgeC (16384 * (123 + idx) + 2 * i)) := fun i _ =>
      (oddEdgeC_le_500M _).trans_lt (by decide)
    rw [evens32_eq _ hfit1]
    have hfit2 : Fits 32 (2 ^ 12) (fun i => oddEdgeC (16384 * (123 + idx) + 2 * (2 * i))) := fun i _ =>
      (oddEdgeC_le_500M _).trans_lt (by decide)
    rw [evens32_eq _ hfit2]
    refine pack_congr 32 (2 ^ 11) fun i _ => by congr 1; ring
def oddPrimes43 : List (ℕ × ℕ) :=
  [(3, 366503875926), (5, 219902325556), (7, 157073089683),
   (11, 99955602526), (13, 84577817522), (17, 64677154576),
   (19, 57869033041), (23, 47804853382), (29, 37914194062),
   (31, 35468117026), (37, 29716530481), (41, 26817356776),
   (43, 25570037856)]
private theorem oddPrimes43_valid :
    ∀ pm ∈ oddPrimes43, pm.1.Prime ∧ pm.1 % 2 = 1 ∧ pm.1 ≤ 43 ∧
      2 ^ 40 ≤ pm.1 * pm.2 ∧ pm.1 * pm.2 ≤ 2 ^ 40 + pm.1 ∧ pm.2 ≤ 2 ^ 40 := by
  intro pm hpm
  simp only [oddPrimes43, List.mem_cons, List.not_mem_nil, or_false] at hpm
  rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem coprime_wheel43_odd_iff (k : ℕ) :
    (2 * k + 1).Coprime wheel43 ↔ ∀ pm ∈ oddPrimes43, ¬ pm.1 ∣ (2 * k + 1) := by
  rw [coprime_wheel43_iff_prim43]
  have hprod : ps43.prod = 2 * (oddPrimes43.map Prod.fst).prod := by decide
  rw [hprod, Nat.coprime_mul_iff_right]
  have h2 : (2 * k + 1).Coprime 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
  rw [and_iff_right h2]
  have aux : ∀ l : List (ℕ × ℕ), (∀ pm ∈ l, pm.1.Prime) →
      ((2 * k + 1).Coprime (l.map Prod.fst).prod ↔ ∀ pm ∈ l, ¬ pm.1 ∣ (2 * k + 1)) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a rest ih =>
      intro hall
      have ha := hall a List.mem_cons_self
      have hrest := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.prod_cons, Nat.coprime_mul_iff_right,
        Nat.coprime_comm (n := 2 * k + 1) (m := a.1), ha.coprime_iff_not_dvd, hrest,
        List.forall_mem_cons]
  exact aux oddPrimes43 (fun pm hpm => (oddPrimes43_valid pm hpm).1)
def r1Sieve96Go (op96 hi7 e96 : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], live => live
  | (p, m) :: rest, live =>
    let tgt := (p - 1) / 2
    force (remainder p m op96 e96) fun r =>
    force (r ^^^ (op96 * tgt)) fun d =>
    force (((hi7 - d) >>> 7) &&& op96) fun hit =>
      r1Sieve96Go op96 hi7 e96 rest (live &&& (op96 - hit))
private theorem r1Sieve96Go_eq {n : ℕ} (u : ℕ → ℕ) (hu : ∀ i < n, u i ≤ 1000000000) :
    ∀ (ps : List (ℕ × ℕ)),
      (∀ pm ∈ ps, pm.1.Prime ∧ pm.1 % 2 = 1 ∧ pm.1 ≤ 43 ∧
        2 ^ 40 ≤ pm.1 * pm.2 ∧ pm.1 * pm.2 ≤ 2 ^ 40 + pm.1 ∧ pm.2 ≤ 2 ^ 40) →
      ∀ (live : ℕ → ℕ), (∀ i < n, live i ≤ 1) →
      r1Sieve96Go (ones 96 n) (ones 96 n <<< 7) (packed 96 n u) ps (packed 96 n live) =
        packed 96 n (fun i => if live i = 1 ∧ ∀ pm ∈ ps, ¬ pm.1 ∣ (2 * u i + 1) then 1 else 0)
  | [], _, live, hlive => by
    simp only [r1Sieve96Go, List.not_mem_nil, false_implies, implies_true, and_true]
    refine pack_congr 96 n fun i hi => ?_
    have h := hlive i hi
    rcases (show live i = 0 ∨ live i = 1 by omega) with hz | ho
    · simp [hz]
    · simp [ho]
  | (p, m) :: rest, hps, live, hlive => by
    obtain ⟨hp, hodd, hle43, hpm1, hpm2, hmle⟩ := hps (p, m) List.mem_cons_self
    have hrest := fun x hx => hps x (List.mem_cons_of_mem _ hx)
    simp only [r1Sieve96Go, force_eq]
    have hsmall : 1000000000 * p < 2 ^ 40 := (Nat.mul_le_mul_left 1000000000 hle43).trans_lt (by decide)
    have hrem : remainder p m (ones 96 n) (packed 96 n u) = packed 96 n (fun i => u i % p) := by
      rw [← low_ones_eq, ← low_packed_eq]
      exact Low43.HistLanes.remainder_eq hp.pos hpm1 hpm2 hsmall hmle u hu
    have hr_fit : Fits 96 n (fun i => u i % p) := fun i _ =>
      (Nat.mod_lt (u i) hp.pos).trans_le (hle43.trans (by decide))
    have htgt_lt : (p - 1) / 2 < 64 := by omega
    have htgt_fit : Fits 96 n (fun _ => (p - 1) / 2) := fun _ _ => htgt_lt.trans (by decide)
    have hxor : packed 96 n (fun i => u i % p) ^^^ (ones 96 n * ((p - 1) / 2)) =
        packed 96 n (fun i => (u i % p) ^^^ ((p - 1) / 2)) := by
      rw [constant_eq 96 n ((p - 1) / 2) (by decide)]
      exact Low43.HistLanes.packed_xor (by decide) hr_fit htgt_fit
    have hd_lt : ∀ i < n, (u i % p) ^^^ ((p - 1) / 2) < 64 := fun i _ =>
      Nat.xor_lt_two_pow (n := 6) ((Nat.mod_lt (u i) hp.pos).trans_le (by omega)) htgt_lt
    have hhi : ones 96 n <<< 7 = packed 96 n (fun _ => 128) := by
      rw [Nat.shiftLeft_eq, constant_eq 96 n 128 (by decide)]
    have hsub : (ones 96 n <<< 7) - packed 96 n (fun i => (u i % p) ^^^ ((p - 1) / 2)) =
        packed 96 n (fun i => 128 - ((u i % p) ^^^ ((p - 1) / 2))) := by
      rw [hhi, pack_sub 96 n _ _ (fun i hi => by have := hd_lt i hi; omega)]
    have hsub_fit : Fits 96 n (fun i => 128 - ((u i % p) ^^^ ((p - 1) / 2))) := fun i hi => by
      dsimp only; have := hd_lt i hi; omega
    have hhit : ((packed 96 n (fun i => 128 - ((u i % p) ^^^ ((p - 1) / 2))) >>> 7) &&& ones 96 n) =
        packed 96 n (fun i => if p ∣ (2 * u i + 1) then 1 else 0) := by
      have h1 : ones 96 n = Low43.HistLanes.mask 96 n 1 := by
        rw [← low_ones_eq, Low43.HistLanes.mask]; simp
      rw [h1]
      have hs := Low43.HistLanes.slice_eq (w := 96) (n := n) (by decide) 7 1 _ hsub_fit (by decide)
      rw [Low43.HistLanes.slice, low_packed_eq, low_packed_eq] at hs
      rw [hs]
      refine pack_congr 96 n fun i hi => ?_
      have hd := hd_lt i hi
      have hiff : ((u i % p) ^^^ ((p - 1) / 2)) = 0 ↔ p ∣ (2 * u i + 1) := by
        have hxz : ∀ a b : ℕ, (a ^^^ b = 0) ↔ a = b := fun a b => by
          constructor
          · intro h
            apply Nat.eq_of_testBit_eq; intro k
            have hk := congrArg (fun z => z.testBit k) h
            rw [Nat.testBit_xor, Nat.zero_testBit] at hk
            cases ha : a.testBit k <;> cases hb : b.testBit k <;> simp_all
          · intro h; subst h; simp
        rw [hxz, Nat.dvd_iff_mod_eq_zero]
        have hlt : u i % p < p := Nat.mod_lt (u i) hp.pos
        have hdm := Nat.div_add_mod (u i) p
        constructor
        · intro he
          have hp2 : 2 * ((p - 1) / 2) + 1 = p := by omega
          have : 2 * u i + 1 = p * (2 * (u i / p) + 1) := by
            calc 2 * u i + 1 = 2 * (p * (u i / p) + u i % p) + 1 := by rw [hdm]
              _ = 2 * (p * (u i / p) + (p - 1) / 2) + 1 := by rw [he]
              _ = p * (2 * (u i / p)) + (2 * ((p - 1) / 2) + 1) := by ring
              _ = p * (2 * (u i / p)) + p := by rw [hp2]
              _ = p * (2 * (u i / p) + 1) := by ring
          rw [this, Nat.mul_mod_right]
        · intro hm0
          have hrem2 : (2 * (u i % p) + 1) % p = 0 := by
            have : 2 * u i + 1 = 2 * (u i % p) + 1 + p * (2 * (u i / p)) := by
              calc 2 * u i + 1 = 2 * (p * (u i / p) + u i % p) + 1 := by rw [hdm]
                _ = 2 * (u i % p) + 1 + p * (2 * (u i / p)) := by ring
            rwa [this, Nat.add_mul_mod_self_left] at hm0
          obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hrem2
          have hq1 : q = 1 := by
            have : 0 < 2 * (u i % p) + 1 := by omega
            have : 2 * (u i % p) + 1 < 2 * p := by omega
            nlinarith
          have hq1' : 2 * (u i % p) + 1 = p := by rw [hq, hq1, Nat.mul_one]
          omega
      rw [Nat.shiftRight_eq_div_pow]
      by_cases hdvd : p ∣ (2 * u i + 1)
      · have hz := hiff.mpr hdvd
        rw [hz, if_pos hdvd]; decide
      · have hne : (u i % p) ^^^ ((p - 1) / 2) ≠ 0 := fun h => hdvd (hiff.mp h)
        rw [if_neg hdvd]
        have h0 : (128 - ((u i % p) ^^^ ((p - 1) / 2))) / 2 ^ 7 = 0 := by
          apply Nat.div_eq_of_lt; omega
        rw [h0]; rfl
    have hcomp : ones 96 n - packed 96 n (fun i => if p ∣ (2 * u i + 1) then 1 else 0) =
        packed 96 n (fun i => if p ∣ (2 * u i + 1) then 0 else 1) := by
      rw [ones_eq 96 n (by decide), pack_sub 96 n _ _ (fun i _ => by split_ifs <;> decide)]
      refine pack_congr 96 n fun i _ => by split_ifs <;> decide
    have hand : packed 96 n live &&& packed 96 n (fun i => if p ∣ (2 * u i + 1) then 0 else 1) =
        packed 96 n (fun i => if live i = 1 ∧ ¬ p ∣ (2 * u i + 1) then 1 else 0) := by
      have hf1 : Fits 96 n live := fun i hi => (hlive i hi).trans_lt (by decide)
      have hf2 : Fits 96 n (fun i => if p ∣ (2 * u i + 1) then 0 else 1) := fun _ _ => by dsimp only; split_ifs <;> decide
      rw [packed_and (by decide) _ _ hf1 hf2]
      refine pack_congr 96 n fun i hi => ?_
      have hl := hlive i hi
      rcases (show live i = 0 ∨ live i = 1 by omega) with hz | ho
      · by_cases hd : p ∣ (2 * u i + 1) <;> simp [hz, hd]
      · by_cases hd : p ∣ (2 * u i + 1) <;> simp [ho, hd]
    rw [hrem, hxor, hsub, hhit, hcomp, hand]
    rw [r1Sieve96Go_eq u hu rest hrest _ (fun i _ => by split_ifs <;> decide)]
    refine pack_congr 96 n fun i _ => ?_
    simp only [List.forall_mem_cons]
    by_cases h1 : live i = 1 <;> by_cases h2 : p ∣ (2 * u i + 1) <;>
      by_cases h3 : ∀ q ∈ rest, ¬ q.1 ∣ (2 * u i + 1) <;>
      simp only [h1, h2, h3, true_and, false_and, and_true, and_false, not_true_eq_false, not_false_eq_true, ite_true, ite_false, Nat.zero_ne_one]
def r1SieveSBPre (op96 hi7 : ℕ) (sm32to96 : List (ℕ × ℕ)) (cm96to1 : List (ℕ × ℕ × ℕ))
    (e32 eEnd : ℕ) : ℕ :=
  force ((e32 >>> 32) + (eEnd <<< (32 * 16383)) - e32) fun gap32 =>
  force (applySpreadMasks sm32to96 e32) fun e96 =>
  force (applySpreadMasks sm32to96 gap32) fun gap96 =>
  force (r1Sieve96Go op96 hi7 e96 oddPrimes43 op96) fun live96 =>
    applyCompactMasks cm96to1 (live96 &&& gap96)
private theorem r1SieveSBPre_gen (g n : ℕ) (hn : n + 1 = 2 ^ g) (u : ℕ → ℕ)
    (hu_le : ∀ i < 2 ^ g, u i ≤ 1000000000)
    (hmono : ∀ i < 2 ^ g, u i ≤ u (i + 1))
    (hgap_le : ∀ i < 2 ^ g, u (i + 1) - u i ≤ 1) :
    let e32 := packed 32 (2 ^ g) u
    let eEnd := u (2 ^ g)
    force ((e32 >>> 32) + (eEnd <<< (32 * n)) - e32) (fun gap32 =>
    force (applySpreadMasks (mkSpreadMasks g 32 96) e32) fun e96 =>
    force (applySpreadMasks (mkSpreadMasks g 32 96) gap32) fun gap96 =>
    force (r1Sieve96Go (pat1 96 g) (pat1 96 g <<< 7) e96 oddPrimes43 (pat1 96 g)) fun live96 =>
      applyCompactMasks (mkCompactMasks g 96 1) (live96 &&& gap96)) =
      packed 1 (2 ^ g) (fun i => oddPayload (u i) (u (i + 1) - u i)) := by
  dsimp only
  rw [force_eq, force_eq, force_eq, force_eq, pat1_eq 96 g (by decide)]
  have hu_fit32 : Fits 32 (2 ^ g) u := fun i hi => (hu_le i hi).trans_lt (by decide)
  have hnext : (packed 32 (2 ^ g) u >>> 32) + (u (2 ^ g) <<< (32 * n)) =
      packed 32 (2 ^ g) (fun i => u (i + 1)) :=
    shift_snoc_packed 32 n (2 ^ g) (by decide) hn u hu_fit32
  have hgap32 : (packed 32 (2 ^ g) u >>> 32) + (u (2 ^ g) <<< (32 * n)) - packed 32 (2 ^ g) u =
      packed 32 (2 ^ g) (fun i => u (i + 1) - u i) := by
    rw [hnext, pack_sub 32 (2 ^ g) _ u hmono]
  have hgap_fit32 : Fits 32 (2 ^ g) (fun i => u (i + 1) - u i) := fun i hi =>
    (hgap_le i hi).trans_lt (by decide)
  rw [hgap32,
    applySpreadMasks_eq g 32 96 (by decide) (by decide) u hu_fit32,
    applySpreadMasks_eq g 32 96 (by decide) (by decide) _ hgap_fit32]
  have hlive_eq : r1Sieve96Go (ones 96 (2 ^ g)) (ones 96 (2 ^ g) <<< 7) (packed 96 (2 ^ g) u)
      oddPrimes43 (ones 96 (2 ^ g)) =
      packed 96 (2 ^ g) (fun i => if oddLive (u i) then 1 else 0) := by
    conv_lhs => arg 5; rw [ones_eq 96 (2 ^ g) (by decide)]
    rw [r1Sieve96Go_eq u hu_le oddPrimes43 oddPrimes43_valid (fun _ => 1) (fun _ _ => le_rfl)]
    refine pack_congr 96 (2 ^ g) fun i _ => ?_
    simp only [true_and, oddLive]
    by_cases h : ∀ pm ∈ oddPrimes43, ¬ pm.1 ∣ (2 * u i + 1)
    · have hc : (2 * u i + 1).Coprime wheel43 := (coprime_wheel43_odd_iff (u i)).mpr h
      simp only [if_pos h, decide_eq_true hc]; rfl
    · have hc : ¬ (2 * u i + 1).Coprime wheel43 := fun h' => h ((coprime_wheel43_odd_iff (u i)).mp h')
      simp only [if_neg h, decide_eq_false hc]; rfl
  rw [hlive_eq]
  have hf1 : Fits 96 (2 ^ g) (fun i => if oddLive (u i) then 1 else 0) := fun _ _ => by dsimp; split <;> decide
  have hf2 : Fits 96 (2 ^ g) (fun i => u (i + 1) - u i) := fun i hi => (hgap_le i hi).trans_lt (by decide)
  rw [packed_and (by decide) _ _ hf1 hf2]
  have hpay : packed 96 (2 ^ g) (fun i => (if oddLive (u i) then 1 else 0) &&& (u (i + 1) - u i)) =
      packed 96 (2 ^ g) (fun i => oddPayload (u i) (u (i + 1) - u i)) := by
    refine pack_congr 96 (2 ^ g) fun i hi => ?_
    have hg := hgap_le i hi
    rcases (show u (i + 1) - u i = 0 ∨ u (i + 1) - u i = 1 by omega) with hz | ho
    · rw [hz]; simp [oddPayload, packed, word]
    · rw [ho]
      unfold oddPayload packed word
      simp only [Finset.sum_range_one, pow_zero, mul_one, Nat.add_zero]
      cases oddLive (u i) <;> decide
  rw [hpay]
  have hfit1 : Fits 1 (2 ^ g) (fun i => oddPayload (u i) (u (i + 1) - u i)) := fun i hi => by
    have := oddPayload_lt (u i) (u (i + 1) - u i)
    have hg := hgap_le i hi
    exact this.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hg)
  exact applyCompactMasks_eq g 96 1 (by decide) (by decide) _ hfit1
theorem r1SieveSBPre_eq {idx : ℕ} (hidx : idx < 320) :
    r1SieveSBPre (pat1 96 14) (pat1 96 14 <<< 7) (mkSpreadMasks 14 32 96) (mkCompactMasks 14 96 1)
      (sbEdgesC idx) (sbEndC idx) =
      packed 1 16384 (fun i => oddPayload (oddEdgeC (16384 * (123 + idx) + i))
        (oddEdgeC (16384 * (123 + idx) + (i + 1)) - oddEdgeC (16384 * (123 + idx) + i))) := by
  unfold r1SieveSBPre
  have hidx541 : idx < 541 := by omega
  let u : ℕ → ℕ := fun i => oddEdgeC (16384 * (123 + idx) + i)
  have he32 : sbEdgesC idx = packed 32 (2 ^ 14) u := sbEdgesC_spec hidx541
  have hend : sbEndC idx = u (2 ^ 14) := sbEndC_spec hidx541
  rw [he32, hend]
  exact r1SieveSBPre_gen 14 16383 (by decide) u
    (fun i _ => (oddEdgeC_le_500M _).trans (by decide))
    (fun i hi => oddEdgeC_mono (by omega) (by omega))
    (fun i hi => by
      have h := baseGapC_le (tk := 0) (idx := idx) (i := i) (by decide) hidx541 hi
      have hr1 : sbMaxGap 0 idx = 1 := by unfold sbMaxGap tierR1Count; simp [hidx]
      simpa [u, hr1] using h)
def oddOffset (p u : ℕ) : ℕ := (p + (p - 1) / 2 - u % p) % p
theorem oddOffset_lt {p : ℕ} (hp : 0 < p) (u : ℕ) : oddOffset p u < p := Nat.mod_lt _ hp
theorem oddOffset_iff {p : ℕ} (hp : 0 < p) (hodd : p % 2 = 1) (u k : ℕ) :
    k % p = oddOffset p u ↔ p ∣ (2 * (u + k) + 1) := by
  rw [Nat.dvd_iff_mod_eq_zero]
  have h1 : (2 * (u + k) + 1) % p = 0 ↔ (u + k) % p = (p - 1) / 2 := by
    rw [odd_mod_iff hp hodd hp]
    have hidx : oddIdx p 0 = (p - 1) / 2 := by
      unfold oddIdx
      have h2 : (p - 1) * ((p + 1) / 2) = (p - 1) / 2 + p * ((p - 1) / 2) := by
        set q := (p - 1) / 2
        have e : p = 2 * q + 1 := by omega
        have e2 : (p + 1) / 2 = q + 1 := by omega
        have e3 : p - 1 = 2 * q := by omega
        calc (p - 1) * ((p + 1) / 2)
            = (2 * q) * (q + 1) := by rw [e3, e2]
          _ = q + (2 * q + 1) * q := by ring
          _ = q + p * q := by rw [← e]
      rw [Nat.zero_add, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hidx]
  rw [h1]
  unfold oddOffset
  have hu : u % p < p := Nat.mod_lt u hp
  have hk : k % p < p := Nat.mod_lt k hp
  have ht : (p - 1) / 2 < p := by omega
  have hmod : (u + k) % p = (u % p + k % p) % p := Nat.add_mod u k p
  rw [hmod]
  by_cases hle : u % p ≤ (p - 1) / 2
  · have e1 : (p + (p - 1) / 2 - u % p) % p = (p - 1) / 2 - u % p := by
      rw [show p + (p - 1) / 2 - u % p = ((p - 1) / 2 - u % p) + p by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [e1]
    constructor
    · intro he; rw [he, show u % p + ((p - 1) / 2 - u % p) = (p - 1) / 2 by omega, Nat.mod_eq_of_lt ht]
    · intro hm
      by_cases hs : u % p + k % p < p
      · rw [Nat.mod_eq_of_lt hs] at hm; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm; omega
  · have e1 : (p + (p - 1) / 2 - u % p) % p = p + (p - 1) / 2 - u % p :=
      Nat.mod_eq_of_lt (by omega)
    rw [e1]
    constructor
    · intro he
      rw [he, show u % p + (p + (p - 1) / 2 - u % p) = (p - 1) / 2 + p by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt ht]
    · intro hm
      by_cases hs : u % p + k % p < p
      · rw [Nat.mod_eq_of_lt hs] at hm; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm; omega
def oddMark (p W u : ℕ) : ℕ := 2 ^ (oddOffset p u) * ones p (W / p)
theorem oddMark_lt {p : ℕ} (hp : 0 < p) (W u : ℕ) : oddMark p W u < 2 ^ W := by
  unfold oddMark
  rw [Nat.mul_comm, constant_eq p (W / p) (2 ^ oddOffset p u) hp]
  exact (packed_lt p (W / p) _ (fun _ _ => Nat.pow_lt_pow_right (by decide) (oddOffset_lt hp u))).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_div_le W p))
theorem oddMark_testBit {p W k : ℕ} (hp : 0 < p) (hodd : p % 2 = 1) (u : ℕ) (hk : k < p * (W / p)) :
    (oddMark p W u).testBit k = decide (p ∣ (2 * (u + k) + 1)) := by
  unfold oddMark
  rw [Nat.mul_comm, constant_eq p (W / p) (2 ^ oddOffset p u) hp]
  have hdiv : k / p < W / p := (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [Nat.mul_comm] using hk)
  have hfit : Fits p (W / p) (fun _ => 2 ^ oddOffset p u) := fun _ _ =>
    Nat.pow_lt_pow_right (by decide) (oddOffset_lt hp u)
  rw [packed_testBit hp _ hfit k, decide_eq_true hdiv, Bool.true_and, Nat.testBit_two_pow]
  exact decide_eq_decide.mpr (eq_comm.trans (oddOffset_iff hp hodd u k))
def pt96Of (op96 e96 p m : ℕ) : ℕ :=
  let tgt := (p - 1) / 2
  force (remainder p m op96 e96) fun r =>
  force (op96 * (p + tgt) - r) fun t =>
  force (reachF 96 op96 t 7 op96) fun sh =>
    (sh ||| (sh >>> p)) &&& (op96 * ((1 <<< p) - 1))
theorem pt96Of_eq {n p m : ℕ} (hp : p.Prime) (hle : p ≤ 43)
    (hpm1 : 2 ^ 40 ≤ p * m) (hpm2 : p * m ≤ 2 ^ 40 + p) (hmle : m ≤ 2 ^ 40)
    (u : ℕ → ℕ) (hu : ∀ i < n, u i ≤ 1000000000) :
    pt96Of (ones 96 n) (packed 96 n u) p m = packed 96 n (fun i => 2 ^ oddOffset p (u i)) := by
  unfold pt96Of
  dsimp only
  rw [force_eq, force_eq, force_eq, reachF_eq]
  have hsmall : 1000000000 * p < 2 ^ 40 := (Nat.mul_le_mul_left 1000000000 hle).trans_lt (by decide)
  have hrem : remainder p m (ones 96 n) (packed 96 n u) = packed 96 n (fun i => u i % p) := by
    rw [← low_ones_eq, ← low_packed_eq]
    exact Low43.HistLanes.remainder_eq hp.pos hpm1 hpm2 hsmall hmle u hu
  let t : ℕ → ℕ := fun i => p + (p - 1) / 2 - u i % p
  have ht_lt : ∀ i < n, t i < 86 := fun i _ => by dsimp only [t]; omega
  have ht_fit : Fits 96 n t := fun i hi => (ht_lt i hi).trans (by decide)
  have hsub : ones 96 n * (p + (p - 1) / 2) - packed 96 n (fun i => u i % p) = packed 96 n t := by
    rw [constant_eq 96 n (p + (p - 1) / 2) (by decide),
      pack_sub 96 n _ _ (fun i _ => by have := Nat.mod_lt (u i) hp.pos; omega)]
  have hsh : reach 96 (ones 96 n) (packed 96 n t) 7 (ones 96 n) = packed 96 n (fun i => 2 ^ t i) := by
    have hmd : ∀ i < n, t i % 2 ^ 7 = t i := fun i hi => Nat.mod_eq_of_lt ((ht_lt i hi).trans (by decide))
    have hfit2 : ∀ i < n, 1 * 2 ^ (t i % 2 ^ 7) < 2 ^ 96 := fun i hi => by
      rw [hmd i hi, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) ((ht_lt i hi).trans (by decide))
    rw [← low_ones_eq, ← low_packed_eq]
    have hr := Low43.HistLanes.reach_eq (p := 96) (n := n) (by decide) t ht_fit 7 (by decide) (fun _ => 1) hfit2
    rw [← Low43.HistLanes.ones_eq 96 n (by decide)] at hr
    rw [hr, low_packed_eq]
    exact pack_congr 96 n fun i hi => by rw [hmd i hi, Nat.one_mul]
  have hsh_fit : Fits 96 n (fun i => 2 ^ t i) := fun i hi =>
    Nat.pow_lt_pow_right (by decide) ((ht_lt i hi).trans (by decide))
  have hm_fit : Fits 96 n (fun _ => 2 ^ p - 1) := fun _ _ =>
    (Nat.sub_lt (Nat.two_pow_pos p) (by decide)).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have hout_fit : Fits 96 n (fun i => 2 ^ oddOffset p (u i)) := fun i _ =>
    Nat.pow_lt_pow_right (by decide) ((oddOffset_lt hp.pos (u i)).trans_le (by omega))
  rw [hrem, hsub, hsh, Nat.one_shiftLeft, constant_eq 96 n (2 ^ p - 1) (by decide)]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight,
    packed_testBit (by decide) _ hsh_fit k,
    packed_testBit (by decide) _ hsh_fit (p + k),
    packed_testBit (by decide) _ hm_fit k,
    packed_testBit (by decide) _ hout_fit k]
  by_cases hi : k / 96 < n
  · rw [decide_eq_true hi, Bool.true_and, Bool.true_and, Nat.testBit_two_pow_sub_one]
    by_cases hmod : k % 96 < p
    · rw [decide_eq_true hmod, Bool.and_true]
      have hpk_lt : p + k % 96 < 96 := by omega
      have hdiv_eq : (p + k) / 96 = k / 96 := by
        have hdm := Nat.div_add_mod k 96
        have : p + k = 96 * (k / 96) + (p + k % 96) := by omega
        rw [this, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hpk_lt, Nat.add_zero]
      have hmod_eq : (p + k) % 96 = p + k % 96 := by
        have hdm := Nat.div_add_mod k 96
        have : p + k = 96 * (k / 96) + (p + k % 96) := by omega
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hpk_lt]
      rw [hdiv_eq, hmod_eq, decide_eq_true hi, Bool.true_and,
        Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.testBit_two_pow]
      have ht_bound : t (k / 96) < 2 * p := by dsimp only [t]; omega
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, Bool.true_and, decide_eq_true_eq]
      change t (k / 96) = k % 96 ∨ t (k / 96) = p + k % 96 ↔ t (k / 96) % p = k % 96
      by_cases htp : t (k / 96) < p
      · rw [Nat.mod_eq_of_lt htp]; omega
      · have h1 : p ≤ t (k / 96) := by omega
        have h2 : t (k / 96) - p < p := by omega
        rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt h2]; omega
    · rw [decide_eq_false hmod, Bool.and_false, Nat.testBit_two_pow]
      have : oddOffset p (u (k / 96)) ≠ k % 96 := by have := oddOffset_lt hp.pos (u (k / 96)); omega
      simp [this]
  · simp [hi]
def packGroup96 (op96 e96 : ℕ) : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], acc => acc
  | (p, m, off) :: rest, acc =>
    force acc fun acc =>
    force (pt96Of op96 e96 p m) fun pt =>
      packGroup96 op96 e96 rest (acc ||| (pt <<< off))
def unpackRepeatW (W opW gW : ℕ) : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], acc => acc
  | (p, _, off) :: rest, acc =>
    force acc fun acc =>
    force ((gW >>> off) &&& (opW * ((1 <<< p) - 1))) fun ptW =>
    force (repeatBits p (W / p) ptW) fun mk =>
      unpackRepeatW W opW gW rest (acc ||| mk)
def grp1 : List (ℕ × ℕ × ℕ) :=
  [(43, 25570037856, 0), (37, 29716530481, 43), (13, 84577817522, 80), (3, 366503875926, 93)]
def grp2 : List (ℕ × ℕ × ℕ) :=
  [(41, 26817356776, 0), (31, 35468117026, 41), (19, 57869033041, 72), (5, 219902325556, 91)]
def grp3 : List (ℕ × ℕ × ℕ) :=
  [(29, 37914194062, 0), (23, 47804853382, 29), (17, 64677154576, 52), (11, 99955602526, 69), (7, 157073089683, 80)]
def grpLaneVal (u : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (p, _, off) :: rest => (2 ^ oddOffset p u <<< off) ||| grpLaneVal u rest
def grpMarkVal (W u : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (p, _, _) :: rest => oddMark p W u ||| grpMarkVal W u rest
private def GroupValid (g : List (ℕ × ℕ × ℕ)) : Prop :=
  (∀ x ∈ g, x.1.Prime ∧ x.1 % 2 = 1 ∧ x.1 ≤ 43 ∧
    2 ^ 40 ≤ x.1 * x.2.1 ∧ x.1 * x.2.1 ≤ 2 ^ 40 + x.1 ∧ x.2.1 ≤ 2 ^ 40 ∧
    x.2.2 + x.1 ≤ 96) ∧
  (∀ x ∈ g, ∀ y ∈ g, x ≠ y → x.2.2 + x.1 ≤ y.2.2 ∨ y.2.2 + y.1 ≤ x.2.2)
private theorem grpLaneVal_lt (u : ℕ) :
    ∀ g, (∀ x ∈ g, 0 < x.1 ∧ x.2.2 + x.1 ≤ 96) → grpLaneVal u g < 2 ^ 96
  | [], _ => by simp [grpLaneVal]
  | (p, m, off) :: rest, h => by
    have h0 := h (p, m, off) List.mem_cons_self
    have hr := grpLaneVal_lt u rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
    unfold grpLaneVal
    refine Nat.or_lt_two_pow ?_ hr
    rw [Nat.shiftLeft_eq, ← pow_add]
    have hlt1 : oddOffset p u < p := oddOffset_lt h0.1 u
    have hle2 : off + p ≤ 96 := h0.2
    exact Nat.pow_lt_pow_right (by decide) (by omega)
private theorem packGroup96_eq {n : ℕ} (u : ℕ → ℕ) (hu : ∀ i < n, u i ≤ 1000000000) :
    ∀ (g : List (ℕ × ℕ × ℕ)),
      (∀ x ∈ g, x.1.Prime ∧ x.1 % 2 = 1 ∧ x.1 ≤ 43 ∧
        2 ^ 40 ≤ x.1 * x.2.1 ∧ x.1 * x.2.1 ≤ 2 ^ 40 + x.1 ∧ x.2.1 ≤ 2 ^ 40 ∧
        x.2.2 + x.1 ≤ 96) →
      ∀ (acc : ℕ → ℕ), Fits 96 n acc →
      packGroup96 (ones 96 n) (packed 96 n u) g (packed 96 n acc) =
        packed 96 n (fun i => acc i ||| grpLaneVal (u i) g)
  | [], _, acc, _ => by simp [packGroup96, grpLaneVal]
  | (p, m, off) :: rest, hg, acc, hacc => by
    obtain ⟨hp, _, hle, hpm1, hpm2, hmle, hoff⟩ := hg (p, m, off) List.mem_cons_self
    have hrest := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    simp only [packGroup96, force_eq]
    rw [pt96Of_eq hp hle hpm1 hpm2 hmle u hu]
    have hsh : packed 96 n (fun i => 2 ^ oddOffset p (u i)) <<< off =
        packed 96 n (fun i => 2 ^ oddOffset p (u i) <<< off) := by
      rw [Nat.shiftLeft_eq, Nat.mul_comm, scale_pack]
      exact pack_congr 96 n fun i _ => by rw [Nat.shiftLeft_eq, Nat.mul_comm]
    have hfsh : Fits 96 n (fun i => 2 ^ oddOffset p (u i) <<< off) := fun i _ => by
      dsimp only
      rw [Nat.shiftLeft_eq, ← pow_add]
      have hlt1 : oddOffset p (u i) < p := oddOffset_lt hp.pos (u i)
      have hle2 : off + p ≤ 96 := hoff
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    rw [hsh, packed_or' (by decide) hacc hfsh]
    rw [packGroup96_eq u hu rest hrest _ (fun i hi => Nat.or_lt_two_pow (hacc i hi) (hfsh i hi))]
    refine pack_congr 96 n fun i _ => by simp [grpLaneVal, Nat.or_assoc]
private theorem grpLaneVal_extract (u : ℕ) (g : List (ℕ × ℕ × ℕ)) (hg : GroupValid g)
    {p m off : ℕ} (hmem : (p, m, off) ∈ g) :
    ((grpLaneVal u g >>> off) &&& ((1 <<< p) - 1)) = 2 ^ oddOffset p u := by
  have hp : 0 < p := (hg.1 (p, m, off) hmem).1.pos
  have aux : ∀ l : List (ℕ × ℕ × ℕ),
      (∀ x ∈ l, 0 < x.1) →
      (∀ x ∈ l, x ≠ (p, m, off) → x.2.2 + x.1 ≤ off ∨ off + p ≤ x.2.2) →
      ∀ k < p, (grpLaneVal u l).testBit (off + k) =
        (decide ((p, m, off) ∈ l) && (2 ^ oddOffset p u).testBit k) := by
    intro l
    induction l with
    | nil => intro _ _ k _; simp [grpLaneVal]
    | cons x xs ih =>
      intro hl hdisj k hk
      have hx0 := hl x List.mem_cons_self
      have hxs := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
        (fun y hy hne => hdisj y (List.mem_cons_of_mem _ hy) hne) k hk
      rcases x with ⟨px, mx, ox⟩
      unfold grpLaneVal
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, hxs]
      by_cases heq : (px, mx, ox) = (p, m, off)
      · rcases Prod.mk.inj heq with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        simp only [le_add_iff_nonneg_right, zero_le, decide_true, Nat.add_sub_cancel_left,
          Bool.true_and, List.mem_cons, true_or]
        cases (2 ^ oddOffset px u).testBit k <;> simp
      · have hd := hdisj (px, mx, ox) List.mem_cons_self heq
        have hzero : (decide (ox ≤ off + k) && (2 ^ oddOffset px u).testBit (off + k - ox)) = false := by
          rcases hd with h1 | h2
          · have h1' : ox + px ≤ off := h1
            by_cases hle : ox ≤ off + k
            · rw [decide_eq_true hle, Bool.true_and, Nat.testBit_two_pow]
              have hlt_ox : oddOffset px u < px := oddOffset_lt hx0 u
              have : oddOffset px u ≠ off + k - ox := by omega
              simp [this]
            · simp [hle]
          · have h2' : off + p ≤ ox := h2
            have : ¬ ox ≤ off + k := by omega
            simp [this]
        rw [hzero, Bool.false_or]
        have hmem_iff : ((p, m, off) ∈ (px, mx, ox) :: xs) ↔ (p, m, off) ∈ xs := by
          simp [Ne.symm heq]
        simp [hmem_iff]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases hk : k < p
  · rw [decide_eq_true hk, Bool.and_true,
      aux g (fun x hx => (hg.1 x hx).1.pos) (fun x hx hne => hg.2 x hx (p, m, off) hmem hne) k hk,
      decide_eq_true hmem, Bool.true_and]
  · rw [decide_eq_false hk, Bool.and_false, Nat.testBit_two_pow]
    have : oddOffset p u ≠ k := by have := oddOffset_lt hp u; omega
    simp [this]
private theorem grpMarkVal_lt (W u : ℕ) : ∀ g, (∀ x ∈ g, 0 < x.1) → grpMarkVal W u g < 2 ^ W
  | [], _ => Nat.two_pow_pos W
  | (p, m, off) :: rest, h =>
    Nat.or_lt_two_pow (oddMark_lt (h (p, m, off) List.mem_cons_self) W u)
      (grpMarkVal_lt W u rest (fun x hx => h x (List.mem_cons_of_mem _ hx)))
private theorem unpackRepeatW_eq {W n : ℕ} (hW : 96 ≤ W) (u : ℕ → ℕ)
    (gFull : List (ℕ × ℕ × ℕ)) (hg : GroupValid gFull) :
    ∀ (sub : List (ℕ × ℕ × ℕ)), (∀ x ∈ sub, x ∈ gFull) →
      ∀ (acc : ℕ → ℕ), Fits W n acc →
      unpackRepeatW W (ones W n) (packed W n (fun i => grpLaneVal (u i) gFull)) sub (packed W n acc) =
        packed W n (fun i => acc i ||| grpMarkVal W (u i) sub)
  | [], _, acc, _ => by simp [unpackRepeatW, grpMarkVal]
  | (p, m, off) :: rest, hsub, acc, hacc => by
    have hmem : (p, m, off) ∈ gFull := hsub _ List.mem_cons_self
    have hrest : ∀ x ∈ rest, x ∈ gFull := fun x hx => hsub x (List.mem_cons_of_mem _ hx)
    have hp := (hg.1 _ hmem).1
    have hoff := (hg.1 _ hmem).2.2.2.2.2.2
    simp only [unpackRepeatW, force_eq]
    have hgl_fit : Fits W n (fun i => grpLaneVal (u i) gFull) := fun i _ =>
      (grpLaneVal_lt (u i) gFull (fun x hx => ⟨(hg.1 x hx).1.pos, (hg.1 x hx).2.2.2.2.2.2⟩)).trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) hW)
    have hWpos : 0 < W := by omega
    have hmask_eq : ones W n * ((1 <<< p) - 1) = Low43.HistLanes.mask W n p := by
      rw [← low_ones_eq, Low43.HistLanes.mask]
    have hslice : ((packed W n (fun i => grpLaneVal (u i) gFull) >>> off) &&& (ones W n * ((1 <<< p) - 1))) =
        packed W n (fun i => 2 ^ oddOffset p (u i)) := by
      rw [hmask_eq]
      have hoff' : off + p ≤ 96 := hoff
      have hs := Low43.HistLanes.slice_eq hWpos off p _ hgl_fit (by omega)
      rw [Low43.HistLanes.slice, low_packed_eq, low_packed_eq] at hs
      rw [hs]
      refine pack_congr W n fun i _ => ?_
      rw [← Nat.and_two_pow_sub_one_eq_mod, ← Nat.one_shiftLeft]
      exact grpLaneVal_extract (u i) gFull hg hmem
    have hrep : repeatBits p (W / p) (packed W n (fun i => 2 ^ oddOffset p (u i))) =
        packed W n (fun i => oddMark p W (u i)) := by
      rw [Low43.CommonBands.repeat_eq p (W / p) _ hp.pos, low_ones_eq, Nat.mul_comm, scale_pack]
      exact pack_congr W n fun i _ => by rw [oddMark, Nat.mul_comm]
    have hfmk : Fits W n (fun i => oddMark p W (u i)) := fun i _ => oddMark_lt hp.pos W (u i)
    rw [hslice, hrep, packed_or' hWpos hacc hfmk]
    rw [unpackRepeatW_eq hW u gFull hg rest hrest _ (fun i hi => Nat.or_lt_two_pow (hacc i hi) (hfmk i hi))]
    refine pack_congr W n fun i _ => by simp [grpMarkVal, Nat.or_assoc]
def doGroupPre (W op96 opW : ℕ) (sm96toW : List (ℕ × ℕ)) (e96 : ℕ) (grp : List (ℕ × ℕ × ℕ)) (acc : ℕ) : ℕ :=
  force acc fun acc =>
  force (packGroup96 op96 e96 grp 0) fun g96 =>
  force (if W = 96 then g96 else applySpreadMasks sm96toW g96) fun gW =>
    unpackRepeatW W opW gW grp acc
private theorem doGroupPre_eq {g W : ℕ} (hW : 96 ≤ W) (u : ℕ → ℕ) (hu : ∀ i < 2 ^ g, u i ≤ 1000000000)
    (grp : List (ℕ × ℕ × ℕ)) (hgrp : GroupValid grp) (acc : ℕ → ℕ) (hacc : Fits W (2 ^ g) acc) :
    doGroupPre W (ones 96 (2 ^ g)) (ones W (2 ^ g)) (mkSpreadMasks g 96 W)
      (packed 96 (2 ^ g) u) grp (packed W (2 ^ g) acc) =
      packed W (2 ^ g) (fun i => acc i ||| grpMarkVal W (u i) grp) := by
  unfold doGroupPre
  rw [force_eq, force_eq, force_eq]
  have h0 : (0 : ℕ) = packed 96 (2 ^ g) (fun _ => 0) := by simp [packed, word]
  rw [h0, packGroup96_eq u hu grp hgrp.1 (fun _ => 0) (fun _ _ => Nat.two_pow_pos 96)]
  simp only [Nat.zero_or]
  have hfit96 : Fits 96 (2 ^ g) (fun i => grpLaneVal (u i) grp) := fun i _ =>
    grpLaneVal_lt (u i) grp (fun x hx => ⟨(hgrp.1 x hx).1.pos, (hgrp.1 x hx).2.2.2.2.2.2⟩)
  have hsp : (if W = 96 then packed 96 (2 ^ g) (fun i => grpLaneVal (u i) grp)
      else applySpreadMasks (mkSpreadMasks g 96 W) (packed 96 (2 ^ g) (fun i => grpLaneVal (u i) grp))) =
      packed W (2 ^ g) (fun i => grpLaneVal (u i) grp) := by
    by_cases h96 : W = 96
    · subst h96; simp
    · rw [if_neg h96]
      exact applySpreadMasks_eq g 96 W (by decide) hW _ hfit96
  rw [hsp]
  exact unpackRepeatW_eq hW u grp hgrp grp (fun _ h => h) acc hacc
private theorem grp1_valid : GroupValid grp1 := by
  constructor
  · intro x hx
    simp only [grp1, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      refine ⟨by norm_num, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · decide +kernel
private theorem grp2_valid : GroupValid grp2 := by
  constructor
  · intro x hx
    simp only [grp2, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      refine ⟨by norm_num, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · decide +kernel
private theorem grp3_valid : GroupValid grp3 := by
  constructor
  · intro x hx
    simp only [grp3, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by norm_num, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · decide +kernel
private theorem grpMarkVal_testBit (W u k : ℕ) :
    ∀ g, (∀ x ∈ g, x.1.Prime ∧ x.1 % 2 = 1 ∧ k < x.1 * (W / x.1)) →
      (grpMarkVal W u g).testBit k = g.any (fun x => decide (x.1 ∣ (2 * (u + k) + 1)))
  | [], _ => by simp [grpMarkVal]
  | (p, m, off) :: rest, h => by
    obtain ⟨hp, hodd, hk⟩ := h (p, m, off) List.mem_cons_self
    have hr := grpMarkVal_testBit W u k rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [grpMarkVal, List.any_cons, Nat.testBit_or, oddMark_testBit hp.pos hodd u hk, hr]
private theorem all3Groups_testBit {W u k : ℕ} (hk : k + 43 ≤ W) :
    (grpMarkVal W u grp1 ||| grpMarkVal W u grp2 ||| grpMarkVal W u grp3).testBit k =
      !oddLive (u + k) := by
  have hk_mul : ∀ p ≤ 43, 0 < p → k < p * (W / p) := fun p hp hpos => by
    have hdm := Nat.div_add_mod W p
    have hrm := Nat.mod_lt W hpos
    omega
  have hg1 := grpMarkVal_testBit W u k grp1 (fun x hx =>
    ⟨(grp1_valid.1 x hx).1, (grp1_valid.1 x hx).2.1, hk_mul _ (grp1_valid.1 x hx).2.2.1 (grp1_valid.1 x hx).1.pos⟩)
  have hg2 := grpMarkVal_testBit W u k grp2 (fun x hx =>
    ⟨(grp2_valid.1 x hx).1, (grp2_valid.1 x hx).2.1, hk_mul _ (grp2_valid.1 x hx).2.2.1 (grp2_valid.1 x hx).1.pos⟩)
  have hg3 := grpMarkVal_testBit W u k grp3 (fun x hx =>
    ⟨(grp3_valid.1 x hx).1, (grp3_valid.1 x hx).2.1, hk_mul _ (grp3_valid.1 x hx).2.2.1 (grp3_valid.1 x hx).1.pos⟩)
  rw [Nat.testBit_or, Nat.testBit_or, hg1, hg2, hg3]
  have hall : (grp1.any (fun x => decide (x.1 ∣ (2 * (u + k) + 1))) ||
      grp2.any (fun x => decide (x.1 ∣ (2 * (u + k) + 1))) ||
      grp3.any (fun x => decide (x.1 ∣ (2 * (u + k) + 1)))) =
      oddPrimes43.any (fun pm => decide (pm.1 ∣ (2 * (u + k) + 1))) := by
    apply Bool.eq_iff_iff.mpr
    simp only [grp1, grp2, grp3, oddPrimes43, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_true, decide_eq_true_eq]
    tauto
  rw [hall, oddLive]
  cases hv : oddPrimes43.any (fun pm => decide (pm.1 ∣ (2 * (u + k) + 1)))
  · rw [List.any_eq_false] at hv
    have hall2 : ∀ pm ∈ oddPrimes43, ¬ pm.1 ∣ (2 * (u + k) + 1) := fun pm hpm => by
      have := hv pm hpm; simpa using this
    have hc : (2 * (u + k) + 1).Coprime wheel43 := (coprime_wheel43_odd_iff (u + k)).mpr hall2
    rw [decide_eq_true hc]; rfl
  · rw [List.any_eq_true] at hv
    obtain ⟨pm, hpm, hd⟩ := hv
    have hnot : ¬ (2 * (u + k) + 1).Coprime wheel43 := fun h =>
      (coprime_wheel43_odd_iff (u + k)).mp h pm hpm (of_decide_eq_true hd)
    rw [decide_eq_false hnot]; rfl
def buildSBR2Pre (W op96 opW : ℕ) (sm32to96 sm96toW : List (ℕ × ℕ)) (e32 eEnd : ℕ) : ℕ :=
  force (applySpreadMasks sm32to96 e32) fun e96 =>
  force ((e32 >>> 32) + (eEnd <<< (32 * 16383)) - e32) fun gap32 =>
  force (applySpreadMasks sm32to96 gap32) fun gap96 =>
  force (if W = 96 then gap96 else applySpreadMasks sm96toW gap96) fun gapW =>
  force (reachF W opW gapW 11 opW - opW) fun bandW =>
  force (doGroupPre W op96 opW sm96toW e96 grp1 0) fun m1 =>
  force (doGroupPre W op96 opW sm96toW e96 grp2 m1) fun m2 =>
  force (doGroupPre W op96 opW sm96toW e96 grp3 m2) fun marks =>
    bandW ^^^ (bandW &&& marks)
private theorem buildSBR2Pre_gen (g n W : ℕ) (hn : n + 1 = 2 ^ g) (hW : 96 ≤ W) (hWcap : W ≤ 2000)
    (u : ℕ → ℕ) (hu_le : ∀ i < 2 ^ g, u i ≤ 1000000000)
    (hmono : ∀ i < 2 ^ g, u i ≤ u (i + 1))
    (hlen_le : ∀ i < 2 ^ g, u (i + 1) - u i + 43 ≤ W) :
    let e32 := packed 32 (2 ^ g) u
    let eEnd := u (2 ^ g)
    force (applySpreadMasks (mkSpreadMasks g 32 96) e32) (fun e96 =>
    force ((e32 >>> 32) + (eEnd <<< (32 * n)) - e32) fun gap32 =>
    force (applySpreadMasks (mkSpreadMasks g 32 96) gap32) fun gap96 =>
    force (if W = 96 then gap96 else applySpreadMasks (mkSpreadMasks g 96 W) gap96) fun gapW =>
    force (reachF W (pat1 W g) gapW 11 (pat1 W g) - pat1 W g) fun bandW =>
    force (doGroupPre W (pat1 96 g) (pat1 W g) (mkSpreadMasks g 96 W) e96 grp1 0) fun m1 =>
    force (doGroupPre W (pat1 96 g) (pat1 W g) (mkSpreadMasks g 96 W) e96 grp2 m1) fun m2 =>
    force (doGroupPre W (pat1 96 g) (pat1 W g) (mkSpreadMasks g 96 W) e96 grp3 m2) fun marks =>
      bandW ^^^ (bandW &&& marks)) =
      packed W (2 ^ g) (fun i => oddPayload (u i) (u (i + 1) - u i)) := by
  dsimp only
  rw [force_eq, force_eq, force_eq, force_eq, force_eq, force_eq, force_eq, force_eq,
    pat1_eq 96 g (by decide), pat1_eq W g (by omega), reachF_eq]
  have hWpos : 0 < W := by omega
  let len : ℕ → ℕ := fun i => u (i + 1) - u i
  have hu_fit32 : Fits 32 (2 ^ g) u := fun i hi => (hu_le i hi).trans_lt (by decide)
  have hlen_lt2048 : ∀ i < 2 ^ g, len i < 2 ^ 11 := fun i hi => by have := hlen_le i hi; dsimp only [len]; omega
  have hnext : (packed 32 (2 ^ g) u >>> 32) + (u (2 ^ g) <<< (32 * n)) =
      packed 32 (2 ^ g) (fun i => u (i + 1)) :=
    shift_snoc_packed 32 n (2 ^ g) (by decide) hn u hu_fit32
  have hgap32 : (packed 32 (2 ^ g) u >>> 32) + (u (2 ^ g) <<< (32 * n)) - packed 32 (2 ^ g) u =
      packed 32 (2 ^ g) len := by
    rw [hnext, pack_sub 32 (2 ^ g) _ u hmono]
  have hlen_fit32 : Fits 32 (2 ^ g) len := fun i hi => (hlen_lt2048 i hi).trans (by decide)
  have hlen_fit96 : Fits 96 (2 ^ g) len := fun i hi => (hlen_lt2048 i hi).trans (by decide)
  have hlen_fitW : Fits W (2 ^ g) len := fun i hi =>
    (hlen_lt2048 i hi).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  rw [hgap32,
    applySpreadMasks_eq g 32 96 (by decide) (by decide) u hu_fit32,
    applySpreadMasks_eq g 32 96 (by decide) (by decide) len hlen_fit32]
  have hgapW : (if W = 96 then packed 96 (2 ^ g) len
      else applySpreadMasks (mkSpreadMasks g 96 W) (packed 96 (2 ^ g) len)) =
      packed W (2 ^ g) len := by
    by_cases h96 : W = 96
    · subst h96; simp
    · rw [if_neg h96]; exact applySpreadMasks_eq g 96 W (by decide) hW len hlen_fit96
  rw [hgapW]
  have hband : reach W (ones W (2 ^ g)) (packed W (2 ^ g) len) 11 (ones W (2 ^ g)) - ones W (2 ^ g) =
      packed W (2 ^ g) (fun i => 2 ^ len i - 1) := by
    have hmd : ∀ i < 2 ^ g, len i % 2 ^ 11 = len i := fun i hi => Nat.mod_eq_of_lt (hlen_lt2048 i hi)
    have hfitR : ∀ i < 2 ^ g, 1 * 2 ^ (len i % 2 ^ 11) < 2 ^ W := fun i hi => by
      rw [hmd i hi, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) (by have := hlen_le i hi; dsimp only [len]; omega)
    rw [← low_ones_eq, ← low_packed_eq]
    have hr := Low43.HistLanes.reach_eq hWpos len hlen_fitW 11 (by omega) (fun _ => 1) hfitR
    rw [← Low43.HistLanes.ones_eq W (2 ^ g) hWpos] at hr
    rw [hr, low_packed_eq, low_ones_eq, ones_eq W (2 ^ g) hWpos,
      pack_sub W (2 ^ g) _ _ (fun i _ => by rw [Nat.one_mul]; exact Nat.one_le_pow _ _ (by decide))]
    exact pack_congr W (2 ^ g) fun i hi => by rw [hmd i hi, Nat.one_mul]
  rw [hband]
  have h0 : (0 : ℕ) = packed W (2 ^ g) (fun _ => 0) := by simp [packed, word]
  rw [h0, doGroupPre_eq hW u hu_le grp1 grp1_valid _ (fun _ _ => Nat.two_pow_pos W)]
  simp only [Nat.zero_or]
  have hf1 : Fits W (2 ^ g) (fun i => grpMarkVal W (u i) grp1) := fun i _ =>
    grpMarkVal_lt W (u i) grp1 (fun x hx => (grp1_valid.1 x hx).1.pos)
  rw [doGroupPre_eq hW u hu_le grp2 grp2_valid _ hf1]
  have hf2 : Fits W (2 ^ g) (fun i => grpMarkVal W (u i) grp1 ||| grpMarkVal W (u i) grp2) := fun i hi =>
    Nat.or_lt_two_pow (hf1 i hi) (grpMarkVal_lt W (u i) grp2 (fun x hx => (grp2_valid.1 x hx).1.pos))
  rw [doGroupPre_eq hW u hu_le grp3 grp3_valid _ hf2]
  have hf3 : Fits W (2 ^ g) (fun i => grpMarkVal W (u i) grp1 ||| grpMarkVal W (u i) grp2 ||| grpMarkVal W (u i) grp3) :=
    fun i hi => Nat.or_lt_two_pow (hf2 i hi) (grpMarkVal_lt W (u i) grp3 (fun x hx => (grp3_valid.1 x hx).1.pos))
  have hfb : Fits W (2 ^ g) (fun i => 2 ^ len i - 1) := fun i hi =>
    (Nat.sub_lt (Nat.two_pow_pos _) (by decide)).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by have := hlen_le i hi; dsimp only [len]; omega))
  rw [packed_and hWpos _ _ hfb hf3,
    packed_xor' hWpos hfb (fun i hi => Nat.lt_of_le_of_lt Nat.and_le_left (hfb i hi))]
  refine pack_congr W (2 ^ g) fun i hi => ?_
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one, oddPayload_testBit]
  by_cases hk : k < len i
  · have hlen' : k < u (i + 1) - u i := hk
    have hle' := hlen_le i hi
    rw [decide_eq_true hk, Bool.true_and, Bool.true_and, all3Groups_testBit (by omega)]
    cases oddLive (u i + k) <;> rfl
  · rw [decide_eq_false hk, Bool.false_and, Bool.false_and, Bool.xor_false]
theorem buildSBR2Pre_eq {W idx : ℕ} (hW : 96 ≤ W) (hWcap : W ≤ 2000) (hidx : idx < 541)
    (hgap : sbMaxGap 0 idx + 43 ≤ W) :
    buildSBR2Pre W (pat1 96 14) (pat1 W 14) (mkSpreadMasks 14 32 96) (mkSpreadMasks 14 96 W)
      (sbEdgesC idx) (sbEndC idx) =
      packed W 16384 (fun i => oddPayload (oddEdgeC (16384 * (123 + idx) + i))
        (oddEdgeC (16384 * (123 + idx) + (i + 1)) - oddEdgeC (16384 * (123 + idx) + i))) := by
  unfold buildSBR2Pre
  let u : ℕ → ℕ := fun i => oddEdgeC (16384 * (123 + idx) + i)
  have he32 : sbEdgesC idx = packed 32 (2 ^ 14) u := sbEdgesC_spec hidx
  have hend : sbEndC idx = u (2 ^ 14) := sbEndC_spec hidx
  rw [he32, hend]
  exact buildSBR2Pre_gen 14 16383 W (by decide) hW hWcap u
    (fun i _ => (oddEdgeC_le_500M _).trans (by decide))
    (fun i hi => oddEdgeC_mono (by omega) (by omega))
    (fun i hi => (Nat.add_le_add_right (by simpa [u] using baseGapC_le (tk := 0) (by decide) hidx hi) 43).trans hgap)
def coarsenSBPre (g W op2W mLo m32 : ℕ) (cm64to2W : List (ℕ × ℕ × ℕ))
    (sm64to2W : List (ℕ × ℕ)) (e32 data : ℕ) : ℕ :=
  force (data &&& mLo) fun left =>
  force ((data >>> W) &&& mLo) fun right =>
  force (e32 &&& m32) fun eL =>
  force ((e32 >>> 32) &&& m32) fun eR =>
  force (eR - eL) fun diff64 =>
  force (if 2 * W < 64 then applyCompactMasks cm64to2W diff64
         else if 2 * W = 64 then diff64 else applySpreadMasks sm64to2W diff64) fun diffW =>
    left ||| reachF (2 * W) op2W diffW (Nat.log2 W + 1) right
theorem coarsenSBPre_eq {g W : ℕ} (hW : 0 < W) (u : ℕ → ℕ)
    (hu : ∀ i < 2 ^ (g + 1), u i < 2 ^ 32)
    (hmono : ∀ i < 2 ^ (g + 1), u i ≤ u (i + 1))
    (hspan : ∀ i < 2 ^ (g + 1), u (i + 1) - u i ≤ W)
    (hlog : Nat.log2 W + 1 ≤ 2 * W) (hdiff_fit : W < 2 ^ (2 * W)) :
    coarsenSBPre g W (pat1 (2 * W) g) (pat1 (2 * W) g * ((1 <<< W) - 1))
      (pat1 64 g * ((1 <<< 32) - 1))
      (mkCompactMasks g 64 (2 * W)) (mkSpreadMasks g 64 (2 * W))
      (packed 32 (2 ^ (g + 1)) u)
      (packed W (2 ^ (g + 1)) (fun i => oddPayload (u i) (u (i + 1) - u i))) =
      packed (2 * W) (2 ^ g) (fun i => oddPayload (u (2 * i)) (u (2 * (i + 1)) - u (2 * i))) := by
  unfold coarsenSBPre
  rw [force_eq, force_eq, force_eq, force_eq, force_eq, force_eq,
    pat1_eq (2 * W) g (by omega), pat1_eq 64 g (by decide), reachF_eq]
  set n := 2 ^ g
  have h2W : 0 < 2 * W := by omega
  have hsz : 2 ^ (g + 1) = 2 * n := pow_succ' 2 g
  let pay : ℕ → ℕ := fun i => oddPayload (u i) (u (i + 1) - u i)
  have hpay_fit : Fits W (2 * n) pay := fun i hi =>
    (oddPayload_lt (u i) _).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (hspan i (hsz ▸ hi)))
  have hu_fit : Fits 32 (2 * n) u := fun i hi => hu i (hsz ▸ hi)
  have hpairsD : packed W (2 * n) pay = packed (2 * W) n (fun i => pay (2 * i) + pay (2 * i + 1) * 2 ^ W) :=
    packed_pairs W n pay
  have hpairsE : packed 32 (2 * n) u = packed 64 n (fun i => u (2 * i) + u (2 * i + 1) * 2 ^ 32) :=
    packed_pairs 32 n u
  have hD_fit : Fits (2 * W) n (fun i => pay (2 * i) + pay (2 * i + 1) * 2 ^ W) := fun i hi => by
    have a := hpay_fit (2 * i) (by omega); have b := hpay_fit (2 * i + 1) (by omega)
    rw [two_mul, pow_add]; nlinarith
  have hE_fit : Fits 64 n (fun i => u (2 * i) + u (2 * i + 1) * 2 ^ 32) := fun i hi => by
    have a := hu_fit (2 * i) (by omega); have b := hu_fit (2 * i + 1) (by omega)
    have e : (2 : ℕ) ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
    nlinarith
  have hmLo : ones (2 * W) n * ((1 <<< W) - 1) = Low43.HistLanes.mask (2 * W) n W := by
    rw [← low_ones_eq, Low43.HistLanes.mask]
  have hm32 : ones 64 n * ((1 <<< 32) - 1) = Low43.HistLanes.mask 64 n 32 := by
    rw [← low_ones_eq, Low43.HistLanes.mask]
  have hleft : packed (2 * W) n (fun i => pay (2 * i) + pay (2 * i + 1) * 2 ^ W) &&&
      Low43.HistLanes.mask (2 * W) n W = packed (2 * W) n (fun i => pay (2 * i)) := by
    have hs := Low43.HistLanes.slice_eq h2W 0 W _ hD_fit (by omega)
    rw [Low43.HistLanes.slice, Nat.shiftRight_zero, low_packed_eq, low_packed_eq] at hs
    rw [hs]; refine pack_congr (2 * W) n fun i hi => ?_
    rw [Nat.shiftRight_zero, Nat.mul_comm (pay (2 * i + 1)), Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (hpay_fit (2 * i) (by omega))]
  have hright : (packed (2 * W) n (fun i => pay (2 * i) + pay (2 * i + 1) * 2 ^ W) >>> W) &&&
      Low43.HistLanes.mask (2 * W) n W = packed (2 * W) n (fun i => pay (2 * i + 1)) := by
    have hs := Low43.HistLanes.slice_eq h2W W W _ hD_fit (by omega)
    rw [Low43.HistLanes.slice, low_packed_eq, low_packed_eq] at hs
    rw [hs]; refine pack_congr (2 * W) n fun i hi => ?_
    rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos W),
      Nat.div_eq_of_lt (hpay_fit (2 * i) (by omega)), Nat.zero_add,
      Nat.mod_eq_of_lt (hpay_fit (2 * i + 1) (by omega))]
  have heL : packed 64 n (fun i => u (2 * i) + u (2 * i + 1) * 2 ^ 32) &&&
      Low43.HistLanes.mask 64 n 32 = packed 64 n (fun i => u (2 * i)) := by
    have hs := Low43.HistLanes.slice_eq (w := 64) (by decide) 0 32 _ hE_fit (by decide)
    rw [Low43.HistLanes.slice, Nat.shiftRight_zero, low_packed_eq, low_packed_eq] at hs
    rw [hs]; refine pack_congr 64 n fun i hi => ?_
    rw [Nat.shiftRight_zero, Nat.mul_comm (u (2 * i + 1)), Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (hu_fit (2 * i) (by omega))]
  have heR : (packed 64 n (fun i => u (2 * i) + u (2 * i + 1) * 2 ^ 32) >>> 32) &&&
      Low43.HistLanes.mask 64 n 32 = packed 64 n (fun i => u (2 * i + 1)) := by
    have hs := Low43.HistLanes.slice_eq (w := 64) (by decide) 32 32 _ hE_fit (by decide)
    rw [Low43.HistLanes.slice, low_packed_eq, low_packed_eq] at hs
    rw [hs]; refine pack_congr 64 n fun i hi => ?_
    rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 32),
      Nat.div_eq_of_lt (hu_fit (2 * i) (by omega)), Nat.zero_add,
      Nat.mod_eq_of_lt (hu_fit (2 * i + 1) (by omega))]
  let gap : ℕ → ℕ := fun i => u (2 * i + 1) - u (2 * i)
  have hgap_le : ∀ i < n, gap i ≤ W := fun i hi => hspan (2 * i) (hsz ▸ by omega)
  have hgap_fit2W : Fits (2 * W) n gap := fun i hi => (hgap_le i hi).trans_lt hdiff_fit
  have hgap_fit64 : Fits 64 n gap := fun i hi =>
    (Nat.sub_le _ _).trans_lt ((hu_fit (2 * i + 1) (by omega)).trans_le (by decide))
  rw [hsz, hpairsD, hpairsE, hmLo, hm32, hleft, hright, heL, heR,
    pack_sub 64 n _ _ (fun i hi => hmono (2 * i) (hsz ▸ by omega))]
  have hdiffW : (if 2 * W < 64 then applyCompactMasks (mkCompactMasks g 64 (2 * W)) (packed 64 n gap)
      else if 2 * W = 64 then packed 64 n gap
      else applySpreadMasks (mkSpreadMasks g 64 (2 * W)) (packed 64 n gap)) = packed (2 * W) n gap := by
    by_cases hlt : 2 * W < 64
    · rw [if_pos hlt]
      exact applyCompactMasks_eq g 64 (2 * W) h2W (by omega) gap hgap_fit2W
    · rw [if_neg hlt]
      by_cases heq : 2 * W = 64
      · rw [if_pos heq, heq]
      · rw [if_neg heq]
        exact applySpreadMasks_eq g 64 (2 * W) (by decide) (by omega) gap hgap_fit64
  rw [hdiffW]
  have hmd : ∀ i < n, gap i % 2 ^ (Nat.log2 W + 1) = gap i := fun i hi => by
    apply Nat.mod_eq_of_lt
    exact (hgap_le i hi).trans_lt (Nat.lt_log2_self)
  have hreach_fit : ∀ i < n, pay (2 * i + 1) * 2 ^ (gap i % 2 ^ (Nat.log2 W + 1)) < 2 ^ (2 * W) := fun i hi => by
    rw [hmd i hi]
    have h1 := oddPayload_lt (u (2 * i + 1)) (u (2 * i + 2) - u (2 * i + 1))
    have h2 : u (2 * i + 2) - u (2 * i + 1) ≤ W := hspan (2 * i + 1) (hsz ▸ by omega)
    have h3 := hgap_le i hi
    calc pay (2 * i + 1) * 2 ^ gap i
        < 2 ^ (u (2 * i + 2) - u (2 * i + 1)) * 2 ^ gap i := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
      _ = 2 ^ ((u (2 * i + 2) - u (2 * i + 1)) + gap i) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (2 * W) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hreach := Low43.HistLanes.reach_eq h2W gap hgap_fit2W (Nat.log2 W + 1) hlog (fun i => pay (2 * i + 1)) hreach_fit
  rw [low_ones_eq, low_packed_eq, low_packed_eq, low_packed_eq] at hreach
  rw [hreach,
    packed_or' h2W
      (fun i hi => (hpay_fit (2 * i) (by omega)).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
      hreach_fit]
  refine pack_congr (2 * W) n fun i hi => ?_
  rw [hmd i hi, ← Nat.shiftLeft_eq]
  have hm1 := hmono (2 * i) (hsz ▸ by omega)
  have hm2 := hmono (2 * i + 1) (hsz ▸ by omega)
  have he1 : u (2 * i) + gap i = u (2 * i + 1) := Nat.add_sub_of_le hm1
  have he2 : 2 * (i + 1) = 2 * i + 1 + 1 := by omega
  have he3 : u (2 * (i + 1)) - u (2 * i) = gap i + (u (2 * i + 1 + 1) - u (2 * i + 1)) := by
    rw [he2]; dsimp only [gap]; omega
  rw [he3]
  change oddPayload (u (2 * i)) (gap i) ||| (oddPayload (u (2 * i + 1)) (u (2 * i + 1 + 1) - u (2 * i + 1)) <<< gap i) = _
  have hmerge := oddPayload_merge (u (2 * i)) (gap i) (u (2 * i + 1 + 1) - u (2 * i + 1))
  rw [he1] at hmerge
  exact hmerge
def mkOrbitTopMasks (p op : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | k + 1 =>
    let s := 8 * (1 <<< k)
    force (((op <<< s) - op) <<< (p - s)) fun m =>
      (s, m) :: mkOrbitTopMasks p op k
def orbitReadyGo (p op origin : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], _, x => x
  | (s, topM) :: rest, k, x =>
    force x fun x =>
    force ((origin >>> (k - 1)) &&& op) fun tag =>
    force (x &&& ((tag <<< p) - tag)) fun active =>
    force (active &&& topM) fun top =>
      orbitReadyGo p op origin rest (k - 1) (x - active + ((active - top) <<< s) + (top >>> (p - s)))
theorem rot_lane_eq {f d : ℕ} (hd : d ≤ f) (v : ℕ → ℕ) (hv : Fits 8 f v) :
    let x := packed 8 f v
    let p := 8 * f
    let s := 8 * d
    let top := x &&& (((2 ^ s - 1) <<< (p - s)))
    ((x - top) <<< s) + (top >>> (p - s)) = packed 8 f (fun r => v ((r + f - d) % f)) := by
  dsimp only
  have hf_pos : 0 < f ∨ f = 0 := Nat.eq_zero_or_pos f |>.symm
  rcases hf_pos with hf | rfl
  · have hlt : packed 8 f v < 2 ^ (8 * f) := packed_lt 8 f v hv
    have hsp : f = (f - d) + d := by omega
    have hsplit : packed 8 f v = packed 8 (f - d) v + 2 ^ (8 * (f - d)) * packed 8 d (fun j => v ((f - d) + j)) := by
      conv_lhs => rw [hsp]; unfold packed; rw [Cyclo43.Words.split (2 ^ 8) (f - d) d v, ← pow_mul]
    set lo := packed 8 (f - d) v
    set hi := packed 8 d (fun j => v ((f - d) + j))
    have hlo_lt : lo < 2 ^ (8 * (f - d)) := packed_lt 8 (f - d) v (fun i hi' => hv i (by omega))
    have hhi_lt : hi < 2 ^ (8 * d) := packed_lt 8 d _ (fun j hj => hv ((f - d) + j) (by omega))
    have hps : 8 * f - 8 * d = 8 * (f - d) := by omega
    have htop : (lo + 2 ^ (8 * (f - d)) * hi) &&& ((2 ^ (8 * d) - 1) <<< (8 * (f - d))) =
        2 ^ (8 * (f - d)) * hi := by
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
        Nat.add_comm lo _, Nat.testBit_two_pow_mul_add hi hlo_lt, Nat.testBit_two_pow_mul]
      by_cases hk : 8 * (f - d) ≤ k
      · simp only [hk, decide_true, Bool.true_and, show ¬ k < 8 * (f - d) by omega, if_false]
        by_cases hk2 : k - 8 * (f - d) < 8 * d
        · simp [hk2]
        · rw [decide_eq_false hk2, Bool.and_false]
          exact (Nat.testBit_lt_two_pow (hhi_lt.trans_le
            (Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 * d ≤ k - 8 * (f - d) by omega)))).symm
      · simp [hk, show k < 8 * (f - d) by omega]
    rw [hps, hsplit, htop]
    have hsub : lo + 2 ^ (8 * (f - d)) * hi - 2 ^ (8 * (f - d)) * hi = lo := by omega
    have hshr : (2 ^ (8 * (f - d)) * hi) >>> (8 * (f - d)) = hi := by
      rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left hi (Nat.two_pow_pos _)]
    rw [hsub, hshr, Nat.shiftLeft_eq, Nat.add_comm, Nat.mul_comm lo]
    have hsp2 : f = d + (f - d) := by omega
    conv_rhs => rw [hsp2]; unfold packed; rw [Cyclo43.Words.split (2 ^ 8) d (f - d), ← pow_mul]
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      have hjlt : j < d := mem_range.mp hj
      congr 1; congr 1
      have : (j + f - d) % f = f - d + j := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      dsimp only; rw [← hsp2, this]
    · congr 1
      refine sum_congr rfl fun j hj => ?_
      have hjlt : j < f - d := mem_range.mp hj
      congr 1; congr 1
      have : (d + j + f - d) % f = j := by
        rw [show d + j + f - d = j + f by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [← hsp2, this]
  · have hd0 : d = 0 := by omega
    subst hd0; simp [packed, word]
end Task4791Tiers
