import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M2BmorCore2

noncomputable section
namespace Bmor10797aCore.Stage1Bridge
open Finset Bmor10797aCore.LogShort Bmor10797aCore.AtomTuples Bmor10797aCore.BinTransfer
open Bmor10797aCore.Edges Bmor10797aCore.WheelSheets Bmor10797aConv

def cellCount (q s n a : ℕ) : ℕ :=
  ((range n).filter (fun r => (s + r).Coprime wheel ∧ (s + r) % q = a)).card

theorem cellCount_le_div_succ (q s n a : ℕ) (hq : 0 < q) :
    cellCount q s n a ≤ (n + q - 1) / q := by
  unfold cellCount
  have hsub : ((range n).filter (fun r => (s + r).Coprime wheel ∧ (s + r) % q = a)).card ≤
      ((range n).filter (fun r => (s + r) % q = a)).card :=
    card_le_card (fun r hr => by simp only [mem_filter] at hr ⊢; exact ⟨hr.1, hr.2.2⟩)
  refine hsub.trans ?_
  have hinj : ((range n).filter (fun r => (s + r) % q = a)).card ≤
      (range ((n + q - 1) / q)).card := by
    apply card_le_card_of_injOn (fun r => r / q)
    · intro r hr
      have hrn := mem_range.mp (mem_filter.mp hr).1
      rw [mem_coe, mem_range]
      exact (Nat.div_lt_iff_lt_mul hq).mpr (by
        have h1 := Nat.lt_div_mul_add hq (a := n + q - 1)
        omega)
    · intro r1 hr1 r2 hr2 hdiv
      dsimp only at hdiv
      have h1 := (mem_filter.mp hr1).2
      have h2 := (mem_filter.mp hr2).2
      have hm12 : (s + r1) % q = (s + r2) % q := h1.trans h2.symm
      have hm_r : r1 % q = r2 % q := by
        have hmod : s + r1 ≡ s + r2 [MOD q] := hm12
        exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl s) hmod
      calc r1 = q * (r1 / q) + r1 % q := (Nat.div_add_mod r1 q).symm
        _ = q * (r2 / q) + r2 % q := by rw [hdiv, hm_r]
        _ = r2 := Nat.div_add_mod r2 q
  simpa [card_range] using hinj

def foldCellFast (q modMask s z : ℕ) : ℕ :=
  if Nat.beq z 0 then 0
  else if Nat.beq z 1 then Nat.shiftLeft 1 (Nat.mul 8 (Nat.mod s q))
  else Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod s q))) modMask

theorem foldCellFast_eq (q s n : ℕ) (hq : 0 < q)
    (hc : ∀ a < q, cellCount q s n a < 255) :
    foldCellFast q (2 ^ (8 * q) - 1) s (sievedWord s n) =
      word (2 ^ 8) q (cellCount q s n) := by
  let M := 2 ^ (8 * q) - 1
  have hM0 : 0 < M := Nat.sub_pos_of_lt (Nat.one_lt_pow (by positivity) (by decide))
  have hword_lt : word (2 ^ 8) q (cellCount q s n) < M := by
    have hsum : word (2 ^ 8) q (cellCount q s n) ≤ word (2 ^ 8) q (fun _ => 254) := by
      unfold word
      refine sum_le_sum fun a ha => ?_
      have hlt := hc a (mem_range.mp ha)
      have hle : cellCount q s n a ≤ 254 := by omega
      exact Nat.mul_le_mul_right _ hle
    have h254 : word (2 ^ 8) q (fun _ => 254) < 2 ^ (8 * q) - 1 := by
      have heq : word (2 ^ 8) q (fun _ => 255) = 2 ^ (8 * q) - 1 := by
        have := ones_eq_word 8 q (by decide)
        unfold word at this ⊢
        have hm := congrArg (· * 255) this
        rw [Finset.sum_mul] at hm
        have h1 : (∑ i ∈ range q, 1 * (2 ^ 8) ^ i * 255) = ∑ i ∈ range q, 255 * (2 ^ 8) ^ i :=
          sum_congr rfl fun i _ => by ring
        change ones 8 q * 255 = ∑ i ∈ range q, (fun _ => 1) i * (2 ^ 8) ^ i * 255 at hm
        rw [h1] at hm
        have hones : ones 8 q * 255 = 2 ^ (8 * q) - 1 := by
          unfold ones
          change ((1 <<< (8 * q)) - 1) / ((1 <<< 8) - 1) * 255 = 2 ^ (8 * q) - 1
          rw [Nat.shiftLeft_eq, one_mul, Nat.shiftLeft_eq, one_mul,
            show (2 ^ 8 - 1 : ℕ) = 255 by decide]
          exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (by
            have hdiv := Nat.sub_dvd_pow_sub_pow (2 ^ 8) 1 q
            rw [← pow_mul, one_pow] at hdiv
            exact Nat.mod_eq_zero_of_dvd (by simpa [show (2 ^ 8 - 1 : ℕ) = 255 by decide] using hdiv)))
        rw [← hm, hones]
      have hlt : word (2 ^ 8) q (fun _ => 254) < word (2 ^ 8) q (fun _ => 255) := by
        unfold word
        refine Finset.sum_lt_sum (fun i _ => Nat.mul_le_mul_right _ (by decide : 254 ≤ 255)) ?_
        exact ⟨0, mem_range.mpr hq, Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)⟩
      exact hlt.trans_eq heq
    exact hsum.trans_lt h254
  have hmod_step : ∀ k : ℕ, 2 ^ (8 * k) ≡ 2 ^ (8 * (k % q)) [MOD M] := by
    intro k
    have h1 : 2 ^ (8 * q) ≡ 1 [MOD M] := by
      change (2 ^ (8 * q)) % (2 ^ (8 * q) - 1) = 1 % (2 ^ (8 * q) - 1)
      have h256 : 256 ≤ 2 ^ (8 * q) :=
        (by decide : 256 ≤ 2 ^ 8).trans (Nat.pow_le_pow_right (by decide) (by omega))
      have hM1 : 1 < 2 ^ (8 * q) - 1 := by omega
      rw [Nat.mod_eq_of_lt hM1]
      have hpow_eq : 2 ^ (8 * q) = (2 ^ (8 * q) - 1) + 1 := by omega
      conv_lhs => arg 1; rw [hpow_eq]
      rw [Nat.add_mod_left]
      exact Nat.mod_eq_of_lt hM1
    have hk_eq : k = q * (k / q) + k % q := (Nat.div_add_mod k q).symm
    conv_lhs => rw [hk_eq, Nat.mul_add, pow_add, show 8 * (q * (k / q)) = (8 * q) * (k / q) by ring, pow_mul]
    calc ((2 ^ (8 * q)) ^ (k / q) * 2 ^ (8 * (k % q))) % M
        = ((1 ^ (k / q) * 2 ^ (8 * (k % q))) % M) := by
          have := Nat.ModEq.mul_right (2 ^ (8 * (k % q))) (h1.pow (k / q))
          exact this
      _ = (2 ^ (8 * (k % q))) % M := by simp
  have hshift_mod : ((sievedWord s n) <<< (8 * (s % q))) % M =
      (word (2 ^ 8) q (cellCount q s n)) % M := by
    rw [Nat.shiftLeft_eq]
    unfold sievedWord word
    rw [Finset.sum_mul]
    have hsum1 : (∑ r ∈ range n, (if (s + r).Coprime wheel then 1 else 0) * (2 ^ 8) ^ r * 2 ^ (8 * (s % q))) ≡
        ∑ r ∈ range n, (if (s + r).Coprime wheel then 1 else 0) * 2 ^ (8 * ((s + r) % q)) [MOD M] := by
      refine Nat.ModEq.sum fun r _ => ?_
      rw [← pow_mul, mul_assoc, ← pow_add]
      have hmod_r : (s % q + r) % q = (s + r) % q := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [← hmod_r, show 8 * r + 8 * (s % q) = 8 * (s % q + r) by ring]
      exact Nat.ModEq.mul_left _ (hmod_step (s % q + r))
    have hsum2 : (∑ r ∈ range n, (if (s + r).Coprime wheel then 1 else 0) * 2 ^ (8 * ((s + r) % q))) =
        ∑ a ∈ range q, cellCount q s n a * (2 ^ 8) ^ a := by
      have hrw : ∀ a ∈ range q, cellCount q s n a * (2 ^ 8) ^ a =
          ∑ r ∈ range n, if (s + r) % q = a then (if (s + r).Coprime wheel then 1 else 0) * 2 ^ (8 * ((s + r) % q)) else 0 := by
        intro a _
        unfold cellCount
        rw [Finset.card_eq_sum_ones, Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases h2 : (s + r) % q = a
        · simp [h2, pow_mul]
        · simp [h2]
      rw [Finset.sum_congr rfl hrw, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_ite_eq]
      simp [Nat.mod_lt (s + r) hq]
    exact hsum1.trans (hsum2 ▸ Nat.ModEq.refl _)
  have hmain : ((sievedWord s n) <<< (8 * (s % q))) % M = word (2 ^ 8) q (cellCount q s n) :=
    hshift_mod.trans (Nat.mod_eq_of_lt hword_lt)
  unfold foldCellFast
  by_cases hz0 : sievedWord s n = 0
  · simp only [Nat.beq_eq, hz0, ↓reduceIte]
    rw [← hmain, hz0]; simp
  · by_cases hz1 : sievedWord s n = 1
    · simp only [Nat.beq_eq, hz1, ↓reduceIte]
      change 1 <<< (8 * (s % q)) = word (2 ^ 8) q (cellCount q s n)
      have hlt_M : 2 ^ (8 * (s % q)) < M := by
        have hpow_lt : 2 ^ (8 * (s % q)) ≤ 2 ^ (8 * (q - 1)) :=
          Nat.pow_le_pow_right (by decide) (by have := Nat.mod_lt s hq; omega)
        let Pq := 2 ^ (8 * (q - 1))
        have hpos8 : 0 < Pq := Nat.two_pow_pos _
        have hpeq : 2 ^ (8 * q) = 256 * Pq := by
          dsimp [Pq]; rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_add, show 8 + 8 * (q - 1) = 8 * q by omega]
        change 2 ^ (8 * (s % q)) < 2 ^ (8 * q) - 1
        omega
      rw [← hmain, hz1, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt hlt_M]
    · simp only [Nat.beq_eq, hz0, hz1, ↓reduceIte]
      change ((sievedWord s n) <<< (8 * (s % q))) % M = word (2 ^ 8) q (cellCount q s n)
      exact hmain

theorem packedTile_fastEdge {M : ℕ} {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    {seed : ℕ → ℕ × ℕ} {b i : ℕ} (hs : Covers M (tileSize * b) (seed b))
    (hp : tilePasses loWord hiWord seed b = true) (hi : i < tileSize) :
    lane 288 i (packedTile loWord (seed b).1) = fastEdge unit seed (tileSize * b + i) := by
  unfold checkMicro at hm
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hm
  rcases hm with ⟨⟨hloW, _⟩, hmicro_up⟩
  unfold tilePasses at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  rcases hp with ⟨hcap, _⟩
  have hord : ∀ k < tileSize, (atIndex unit k).1 ≤ 2 ^ 113 := fun k hk =>
    (ordered_covers (atIndex_covers hu k)).trans (hmicro_up k hk)
  have hs1 : (seed b).1 ≤ 2 ^ 153 := (ordered_covers hs).trans hcap
  have htp := tile_packed_at (fun k => (atIndex unit k).1) hloW hs1 hord hi
  rw [htp]
  unfold fastEdge
  have hdiv : (tileSize * b + i) / tileSize = b := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hi, zero_add]
  have hmod : (tileSize * b + i) % tileSize = i := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  rw [hdiv, hmod]

theorem cell_row_s1 {q B M j fe0 fe1 a : ℕ} (hB : 1 ≤ B)
    (ha : a < q) (hj : 1 ≤ j)
    (hfe0 : ∀ n, 0 < n → (fe0 ≤ n ↔ j ≤ logBin M n))
    (hfe1 : ∀ n, 0 < n → (fe1 ≤ n ↔ j + 1 ≤ logBin M n)) :
    let e0 := min B (fe0 - 1)
    let e1 := min B (fe1 - 1)
    cellCount q (e0 + 1) (e1 - e0) a = count q wheel B (logBin M) 1 a j := by
  dsimp only
  let e0 := min B (fe0 - 1)
  let e1 := min B (fe1 - 1)
  have hfe0_2 : 2 ≤ fe0 := by
    by_contra! hlt
    rcases (by omega : fe0 = 0 ∨ fe0 = 1) with h0 | h1
    · have := (hfe0 1 (by decide)).mp (by omega)
      simp [logBin] at this; omega
    · have := (hfe0 1 (by decide)).mp (by omega)
      simp [logBin] at this; omega
  rw [count_tuples]
  unfold cellCount
  have hsum_ones : (∑ t : Tuple wheel B 1, if index (logBin M) t = j ∧ product t % q = a % q then 1 else 0) =
      ((Finset.univ : Finset (Tuple wheel B 1)).filter
        (fun t => index (logBin M) t = j ∧ product t % q = a % q)).card := by
    simp
  rw [hsum_ones]
  have he0_1 : 1 ≤ e0 := le_min hB (by omega)
  have he1B : e1 ≤ B := min_le_left _ _
  refine card_bij (fun r hr _ =>
      have hr' : r < e1 - e0 := mem_range.mp (mem_filter.mp hr).1
      ⟨⟨e0 + 1 + r, by omega⟩, ⟨(by show 1 < e0 + 1 + r; omega), (mem_filter.mp hr).2.1⟩⟩)
    ?_ ?_ ?_
  · intro r hr
    obtain ⟨hr_rng, hcop, hmod⟩ := mem_filter.mp hr
    have hlt := mem_range.mp hr_rng
    have hnB : e0 + 1 + r ≤ B := by omega
    have hfe0_le : fe0 ≤ e0 + 1 + r := by
      have : e0 < e0 + 1 + r := by omega
      have hneB : e0 ≠ B := by omega
      have he0_eq : e0 = fe0 - 1 := by simp [e0] at hneB ⊢; omega
      omega
    have hfe1_lt : e0 + 1 + r < fe1 := by
      have h1 : e0 + 1 + r ≤ e1 := by omega
      have h2 : e1 ≤ fe1 - 1 := min_le_right _ _
      have hfe1_pos : 1 ≤ fe1 := by
        by_contra! hz
        have : fe1 = 0 := by omega
        have := (hfe1 1 (by decide)).mp (by omega)
        simp [logBin] at this
      omega
    have hbin_lo : j ≤ logBin M (e0 + 1 + r) := (hfe0 _ (by omega)).mp hfe0_le
    have hbin_hi : ¬ (j + 1 ≤ logBin M (e0 + 1 + r)) := fun h => by
      have := (hfe1 _ (by omega)).mpr h
      omega
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · simp only [index, Fin.sum_univ_one, value]; omega
    · simp only [product, Fin.prod_univ_one, value]; rw [hmod, Nat.mod_eq_of_lt ha]
  · intro r1 _ r2 _ heq
    have hv := congrArg (fun t : Tuple wheel B 1 => (t 0).val.val) heq
    dsimp only at hv
    omega
  · intro t ht
    obtain ⟨_, hidx, hmod⟩ := mem_filter.mp ht
    let n := value (t 0)
    have hn1 : 1 < n := (t 0).prop.1
    have hnB : n ≤ B := Nat.lt_succ_iff.mp (t 0).val.isLt
    have hcop : n.Coprime wheel := (t 0).prop.2
    have hbin : logBin M n = j := by simpa [index, n] using hidx
    have hn_mod : n % q = a := by
      have : n % q = a % q := by simpa [product, n] using hmod
      rwa [Nat.mod_eq_of_lt ha] at this
    have hfe0_le : fe0 ≤ n := (hfe0 n (by omega)).mpr (by omega)
    have hfe1_lt : n < fe1 := by
      by_contra! hle
      have := (hfe1 n (by omega)).mp hle
      omega
    have he0_lt : e0 < n := lt_of_le_of_lt (min_le_right _ _) (by omega)
    have hle_e1 : n ≤ e1 := le_min hnB (by omega)
    refine ⟨n - (e0 + 1), mem_filter.mpr ⟨mem_range.mpr (by omega), ?_, ?_⟩, ?_⟩
    · rwa [show e0 + 1 + (n - (e0 + 1)) = n by omega]
    · rwa [show e0 + 1 + (n - (e0 + 1)) = n by omega]
    · funext i
      rw [Fin.eq_zero i]
      apply Subtype.ext
      apply Fin.ext
      dsimp only
      change e0 + 1 + (n - (e0 + 1)) = n
      omega

def unpack288 : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, w => (w % 2 ^ 288) :: unpack288 n (w >>> 288)

theorem unpack288_length (n w : ℕ) : (unpack288 n w).length = n := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp only [unpack288, List.length_cons, ih]

theorem unpack288_getD (n w i : ℕ) (hi : i < n) :
    (unpack288 n w).getD i 0 = lane 288 i w := by
  induction n generalizing w i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [unpack288, lane]
    | succ i =>
      have hih := ih (w >>> 288) i (by omega)
      simp only [unpack288, List.getD_eq_getElem?_getD, List.getElem?_cons_succ] at hih ⊢
      rw [hih]
      unfold lane
      rw [← Nat.shiftRight_add, show 288 + 288 * i = 288 * (i + 1) by ring]

def repeatSlots : ℕ → ℕ → ℕ → ℕ
  | 0, _, v => v
  | d + 1, w, v => Bmor10797aConv.forceN v fun v => repeatSlots d (2 * w) (Nat.add v (Nat.shiftLeft v w))

def blockMask (d w k : ℕ) : ℕ :=
  repeatSlots d w (Nat.sub (Nat.shiftLeft 1 k) 1)

def tables : ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | 0, _, _ => []
  | d + 1, w, h => (w, h, blockMask d (2 * h) w) :: tables d (2 * w) (2 * h)

def trim : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], x => x
  | (w, h, m) :: t, x =>
    Bmor10797aConv.forceN x fun x =>
    trim t (Nat.add (Nat.land x m) (Nat.shiftLeft (Nat.land (Nat.shiftRight x h) m) w))

theorem repeatSlots_eq (d w v : ℕ) (hv : v < 2 ^ w) :
    repeatSlots d w v = word (2 ^ w) (2 ^ d) (fun _ => v) := by
  induction d generalizing w v with
  | zero => simp [repeatSlots, word]
  | succ d ih =>
    unfold repeatSlots
    rw [Bmor10797aConv.forceN_eq]
    change repeatSlots d (2 * w) (v + (v <<< w)) = word (2 ^ w) (2 ^ (d + 1)) fun _ => v
    have hpow : 2 ^ w * 2 ^ w = 2 ^ (2 * w) := by rw [← pow_add, two_mul]
    have hv' : v + (v <<< w) < 2 ^ (2 * w) := by
      rw [Nat.shiftLeft_eq]
      nlinarith [show 1 ≤ 2 ^ w by exact Nat.one_le_two_pow]
    rw [ih (2 * w) _ hv', pow_succ']
    have hsp : ∀ k, word (2 ^ (2 * w)) k (fun _ => v + v <<< w) =
        word (2 ^ w) (2 * k) (fun _ => v) := by
      intro k
      induction k with
      | zero => simp [word]
      | succ k ihk =>
        rw [Nat.mul_succ]
        simp only [word, Finset.sum_range_succ]
        change word (2 ^ (2 * w)) k (fun _ => v + v <<< w) + _ = word (2 ^ w) (2 * k) (fun _ => v) + _ + _
        rw [ihk, Nat.shiftLeft_eq]
        rw [← pow_mul, ← pow_mul, ← pow_mul]
        rw [show 2 * w * k = w * (2 * k) by ring, show w * (2 * k + 1) = w * (2 * k) + w by ring, pow_add]
        ring
    exact hsp (2 ^ d)

theorem blockMask_eq (d w k : ℕ) (hk : k ≤ w) (_hw : 0 < w) :
    blockMask d w k = word (2 ^ w) (2 ^ d) (fun _ => 2 ^ k - 1) := by
  unfold blockMask
  change repeatSlots d w ((1 <<< k) - 1) = word (2 ^ w) (2 ^ d) (fun _ => 2 ^ k - 1)
  rw [Nat.shiftLeft_eq, one_mul]
  exact repeatSlots_eq d w (2 ^ k - 1)
    ((Nat.sub_lt (by positivity) (by decide)).trans_le (Nat.pow_le_pow_right (by decide) hk))

def mergeChunkLists (sh : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs =>
    let v := if Nat.beq b 0 then a else Nat.add a (Nat.shiftLeft b sh)
    v :: mergeChunkLists sh as bs

theorem mergeChunkLists_getD (sh : ℕ) (xs ys : List ℕ) (i : ℕ)
    (hlen : xs.length = ys.length) (hi : i < xs.length) :
    (mergeChunkLists sh xs ys).getD i 0 = xs.getD i 0 + (ys.getD i 0) <<< sh := by
  induction xs generalizing ys i with
  | nil => simp at hi
  | cons a as ih =>
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      cases i with
      | zero =>
        simp only [mergeChunkLists, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
          Option.getD_some, Nat.beq_eq]
        change (if b = 0 then a else a + (b <<< sh)) = a + (b <<< sh)
        split_ifs with hb
        · subst hb; simp
        · rfl
      | succ i =>
        simp only [mergeChunkLists, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
        exact ih bs i (by simp at hlen; omega) (by simp at hi; omega)

private theorem word_pair_fold (h : ℕ) (f : ℕ → ℕ) : ∀ k,
    word (2 ^ h) (2 * k) f = word (2 ^ (2 * h)) k (fun i => f (2 * i) + 2 ^ h * f (2 * i + 1))
  | 0 => by simp [word]
  | k + 1 => by
    rw [Nat.mul_succ]
    simp only [word, Finset.sum_range_succ]
    change word (2 ^ h) (2 * k) f + _ + _ = word (2 ^ (2 * h)) k (fun i => f (2 * i) + 2 ^ h * f (2 * i + 1)) + _
    rw [word_pair_fold h f k]
    rw [← pow_mul, ← pow_mul, ← pow_mul, show h * (2 * k + 1) = h * (2 * k) + h by ring,
      show 2 * h * k = h * (2 * k) by ring, pow_add]
    ring

private theorem trim_step_word (d w h : ℕ) (f : ℕ → ℕ) (hw0 : 0 < w) (hwh : w ≤ h)
    (hf : ∀ i < 2 ^ (d + 1), f i < 2 ^ w) :
    let m := blockMask d (2 * h) w
    let x := word (2 ^ h) (2 ^ (d + 1)) f
    Nat.add (Nat.land x m) (Nat.shiftLeft (Nat.land (Nat.shiftRight x h) m) w) =
      word (2 ^ (2 * h)) (2 ^ d) (fun k => f (2 * k) + 2 ^ w * f (2 * k + 1)) := by
  dsimp only
  have hwh_pos : 0 < 2 * h := by omega
  have h0_lt_h : ∀ k < 2 ^ d, f (2 * k) < 2 ^ h := fun k hk =>
    (hf (2 * k) (by rw [pow_succ']; omega)).trans_le (Nat.pow_le_pow_right (by decide) hwh)
  have h1_lt_h : ∀ k < 2 ^ d, f (2 * k + 1) < 2 ^ h := fun k hk =>
    (hf (2 * k + 1) (by rw [pow_succ']; omega)).trans_le (Nat.pow_le_pow_right (by decide) hwh)
  have hpair : ∀ k < 2 ^ d, f (2 * k) + 2 ^ h * f (2 * k + 1) < 2 ^ (2 * h) := fun k hk => by
    have h0 := h0_lt_h k hk; have h1 := h1_lt_h k hk
    rw [show 2 * h = h + h by ring, pow_add]; nlinarith
  have hx_eq : word (2 ^ h) (2 ^ (d + 1)) f =
      word (2 ^ (2 * h)) (2 ^ d) (fun k => f (2 * k) + 2 ^ h * f (2 * k + 1)) := by
    rw [pow_succ']; exact word_pair_fold h f (2 ^ d)
  have hm_eq : blockMask d (2 * h) w = word (2 ^ (2 * h)) (2 ^ d) (fun _ => 2 ^ w - 1) :=
    blockMask_eq d (2 * h) w (by omega) hwh_pos
  have hmask_lt : ∀ _k < 2 ^ d, 2 ^ w - 1 < 2 ^ (2 * h) := fun _ _ =>
    (Nat.sub_lt (by positivity) (by decide)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hf0_lt : ∀ k < 2 ^ d, f (2 * k) < 2 ^ (2 * h) := fun k hk =>
    (h0_lt_h k hk).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hf1_lt : ∀ k < 2 ^ d, f (2 * k + 1) < 2 ^ (2 * h) := fun k hk =>
    (h1_lt_h k hk).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hland1 : Nat.land (word (2 ^ h) (2 ^ (d + 1)) f) (blockMask d (2 * h) w) =
      word (2 ^ (2 * h)) (2 ^ d) (fun k => f (2 * k)) := by
    rw [hx_eq, hm_eq]
    apply Nat.eq_of_testBit_eq; intro t
    rw [nat_land_eq_and, Nat.testBit_and, Bmor10797aCore.word_testBit (2 * h) (2 ^ d) _ hpair t,
      Bmor10797aCore.word_testBit (2 * h) (2 ^ d) _ hmask_lt t, Bmor10797aCore.word_testBit (2 * h) (2 ^ d) _ hf0_lt t]
    by_cases ht : t < 2 * h * 2 ^ d
    · simp only [ht, ↓reduceIte]
      have hdiv_lt : t / (2 * h) < 2 ^ d := (Nat.div_lt_iff_lt_mul hwh_pos).mpr (by rw [Nat.mul_comm]; exact ht)
      by_cases hmod : t % (2 * h) < w
      · have hmb : (2 ^ w - 1).testBit (t % (2 * h)) = true := by
          rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hmod
        have hlt_h : t % (2 * h) < h := lt_of_lt_of_le hmod hwh
        have h0b : (f (2 * (t / (2 * h))) + 2 ^ h * f (2 * (t / (2 * h)) + 1)).testBit (t % (2 * h)) =
            (f (2 * (t / (2 * h)))).testBit (t % (2 * h)) := by
          have hmod_h : (f (2 * (t / (2 * h))) + 2 ^ h * f (2 * (t / (2 * h)) + 1)) % 2 ^ h =
              f (2 * (t / (2 * h))) := by
            rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (h0_lt_h _ hdiv_lt)]
          rw [← hmod_h, Nat.testBit_mod_two_pow, decide_eq_true hlt_h, Bool.true_and,
            hmod_h]
        rw [hmb, Bool.and_true, h0b]
      · have hmb : (2 ^ w - 1).testBit (t % (2 * h)) = false := by
          rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false hmod
        have hfb : (f (2 * (t / (2 * h)))).testBit (t % (2 * h)) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (hf _ (by rw [pow_succ']; omega))
            (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [hmb, Bool.and_false, hfb]
    · simp [ht]
  have hland2 : Nat.land (Nat.shiftRight (word (2 ^ h) (2 ^ (d + 1)) f) h) (blockMask d (2 * h) w) =
      word (2 ^ (2 * h)) (2 ^ d) (fun k => f (2 * k + 1)) := by
    rw [hx_eq, hm_eq]
    apply Nat.eq_of_testBit_eq; intro t
    change ((word (2 ^ (2 * h)) (2 ^ d) (fun k => f (2 * k) + 2 ^ h * f (2 * k + 1)) >>> h) &&&
      word (2 ^ (2 * h)) (2 ^ d) fun _ => 2 ^ w - 1).testBit t = _
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Bmor10797aCore.word_testBit (2 * h) (2 ^ d) _ hmask_lt t,
      Bmor10797aCore.word_testBit (2 * h) (2 ^ d) _ hf1_lt t]
    by_cases ht : t < 2 * h * 2 ^ d
    · simp only [ht, ↓reduceIte]
      have hdiv_lt : t / (2 * h) < 2 ^ d := (Nat.div_lt_iff_lt_mul hwh_pos).mpr (by rw [Nat.mul_comm]; exact ht)
      by_cases hmod : t % (2 * h) < w
      · have hmb : (2 ^ w - 1).testBit (t % (2 * h)) = true := by
          rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hmod
        have hsum_lt : h + t < 2 * h * 2 ^ d := by
          have : t = 2 * h * (t / (2 * h)) + t % (2 * h) := (Nat.div_add_mod t (2 * h)).symm
          have : t % (2 * h) < w := hmod
          nlinarith
        rw [Bmor10797aCore.word_testBit (2 * h) (2 ^ d) _ hpair (h + t), ite_eq_left hsum_lt]
        have hq : (h + t) / (2 * h) = t / (2 * h) := by
          have hdm := Nat.div_add_mod t (2 * h)
          rw [show h + t = (h + t % (2 * h)) + 2 * h * (t / (2 * h)) by omega,
            Nat.add_mul_div_left _ _ hwh_pos, Nat.div_eq_of_lt (by omega), zero_add]
        have hr : (h + t) % (2 * h) = h + t % (2 * h) := by
          have hdm := Nat.div_add_mod t (2 * h)
          rw [show h + t = 2 * h * (t / (2 * h)) + (h + t % (2 * h)) by omega,
            Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hq, hr, hmb, Bool.and_true]
        have hsr : (f (2 * (t / (2 * h))) + 2 ^ h * f (2 * (t / (2 * h)) + 1)).testBit (h + t % (2 * h)) =
            (f (2 * (t / (2 * h)) + 1)).testBit (t % (2 * h)) := by
          rw [← Nat.testBit_shiftRight (x := f (2 * (t / (2 * h))) + 2 ^ h * f (2 * (t / (2 * h)) + 1)),
            Nat.shiftRight_eq_div_pow, Nat.mul_comm (2 ^ h), Nat.add_mul_div_right _ _ (by positivity),
            Nat.div_eq_of_lt (h0_lt_h _ hdiv_lt), zero_add]
        exact hsr
      · have hmb : (2 ^ w - 1).testBit (t % (2 * h)) = false := by
          rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false hmod
        have hfb : (f (2 * (t / (2 * h)) + 1)).testBit (t % (2 * h)) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (hf _ (by rw [pow_succ']; omega))
            (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [hmb, Bool.and_false, hfb]
    · simp [ht]
  change (word (2 ^ h) (2 ^ (d + 1)) f &&& blockMask d (2 * h) w) +
      (((word (2 ^ h) (2 ^ (d + 1)) f >>> h) &&& blockMask d (2 * h) w) <<< w) = _
  rw [← nat_land_eq_and (word (2 ^ h) (2 ^ (d + 1)) f) (blockMask d (2 * h) w),
    ← nat_land_eq_and ((word (2 ^ h) (2 ^ (d + 1)) f) >>> h) (blockMask d (2 * h) w)]
  change Nat.land (word (2 ^ h) (2 ^ (d + 1)) f) (blockMask d (2 * h) w) +
      ((Nat.land (Nat.shiftRight (word (2 ^ h) (2 ^ (d + 1)) f) h) (blockMask d (2 * h) w)) <<< w) = _
  rw [Nat.shiftLeft_eq, hland1, hland2, mul_comm _ (2 ^ w)]
  rw [show word (2 ^ (2 * h)) (2 ^ d) (fun k => f (2 * k)) +
      2 ^ w * word (2 ^ (2 * h)) (2 ^ d) (fun k => f (2 * k + 1)) =
      2 ^ w * word (2 ^ (2 * h)) (2 ^ d) (fun k => f (2 * k + 1)) +
      word (2 ^ (2 * h)) (2 ^ d) (fun k => f (2 * k)) by ring]
  rw [Stage3Bridge.scaleAdd_word (2 * h) (2 ^ d) (2 ^ w) _ _ _ _ rfl rfl]
  apply word_congr; intro i _; ring

theorem trim_eq : ∀ (d w h : ℕ) (f : ℕ → ℕ), 0 < w → w ≤ h →
    (∀ i < 2 ^ d, f i < 2 ^ w) →
    trim (tables d w h) (word (2 ^ h) (2 ^ d) f) = word (2 ^ w) (2 ^ d) f
  | 0, w, h, f, _, _, _ => by simp [trim, tables, word]
  | d + 1, w, h, f, hw0, hwh, hf => by
    unfold tables trim
    rw [Bmor10797aConv.forceN_eq, trim_step_word d w h f hw0 hwh hf]
    have hf' : ∀ i < 2 ^ d, f (2 * i) + 2 ^ w * f (2 * i + 1) < 2 ^ (2 * w) := by
      intro i hi
      have h0 := hf (2 * i) (by rw [pow_succ']; omega)
      have h1 := hf (2 * i + 1) (by rw [pow_succ']; omega)
      rw [show 2 * w = w + w by ring, pow_add]; nlinarith
    have hrec := trim_eq d (2 * w) (2 * h) (fun i => f (2 * i) + 2 ^ w * f (2 * i + 1))
      (by omega) (by omega) hf'
    rw [hrec, pow_succ']
    exact (word_pair_fold w f (2 ^ d)).symm

end Bmor10797aCore.Stage1Bridge
end
