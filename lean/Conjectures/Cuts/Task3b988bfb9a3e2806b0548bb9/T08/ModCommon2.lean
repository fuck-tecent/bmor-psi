import Mathlib
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.ModCommon1

namespace O08DModCommon
open Finset O08DWords O08DLanes O08DCompact O08DCompare O08DStride4 O08DFourier O08DBinTransfer O08DCountPoly
open O08DShortBridge O08DCenter O08DIntegerNode O08DHistTile

noncomputable section

def bindP {α : Type} (p : ℕ × ℕ) (k : ℕ × ℕ → α) : α :=
  match p with | (a, b) => bindN a fun a => bindN b fun b => k (a, b)

theorem bindP_eq {α : Type} (p : ℕ × ℕ) (k : ℕ × ℕ → α) : bindP p k = k p := by
  cases p; unfold bindP; simp only [bindN_eq]

def bindT3 {α : Type} (t : ℕ × ℕ × ℕ) (k : ℕ → ℕ → ℕ → α) : α :=
  match t with | (a, b, c) => bindN a fun a => bindN b fun b => bindN c fun c => k a b c

theorem bindT3_eq {α : Type} (t : ℕ × ℕ × ℕ) (k : ℕ → ℕ → ℕ → α) :
    bindT3 t k = k t.1 t.2.1 t.2.2 := by
  rcases t with ⟨a, b, c⟩; unfold bindT3; simp only [bindN_eq]

def fastMasksAux (w : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, stripe =>
    let wk := w <<< k
    bindN (Nat.shiftLeft (Nat.sub (Nat.shiftLeft stripe wk) stripe) wk) fun m =>
    bindN (Nat.add stripe (Nat.shiftLeft stripe wk)) fun stripe' =>
    m :: fastMasksAux w k stripe'

def fastApply (x : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | m :: rest, acc =>
    bindN (Nat.land x m) fun u =>
    bindN (Nat.add (Nat.mul 2 acc) u) fun acc' =>
    fastApply x rest acc'

private theorem shr_and_shl (x m s : ℕ) : ((x >>> s) &&& m) <<< s = x &&& (m <<< s) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases hi : s ≤ i
  · simp [hi, Nat.add_sub_of_le hi]
  · simp [hi]

theorem fastApply_eq (w x : ℕ) : ∀ d stripe acc,
    fastApply x (fastMasksAux w d stripe) acc = O08DStride4Fast.fastLet w x d stripe acc
  | 0, _, _ => rfl
  | k + 1, stripe, acc => by
    unfold fastMasksAux fastApply O08DStride4Fast.fastLet
    simp only [bindN_eq]
    have h1 : Nat.land x (Nat.shiftLeft (Nat.sub (Nat.shiftLeft stripe (w <<< k)) stripe) (w <<< k)) =
        ((x >>> (w <<< k)) &&& ((stripe <<< (w <<< k)) - stripe)) <<< (w <<< k) :=
      (shr_and_shl x ((stripe <<< (w <<< k)) - stripe) (w <<< k)).symm
    have h2 : Nat.add (Nat.mul 2 acc) (Nat.land x (Nat.shiftLeft (Nat.sub (Nat.shiftLeft stripe (w <<< k)) stripe) (w <<< k))) =
        2 * acc + (((x >>> (w <<< k)) &&& ((stripe <<< (w <<< k)) - stripe)) <<< (w <<< k)) := by
      rw [h1]; rfl
    have h3 : Nat.add stripe (Nat.shiftLeft stripe (w <<< k)) = stripe + (stripe <<< (w <<< k)) := rfl
    rw [h2, h3]
    exact fastApply_eq w x k _ _

private theorem packed_split' (w m n : ℕ) (f : ℕ → ℕ) :
    packed w (m + n) f = packed w m f + (2 ^ w) ^ m * packed w n (fun j => f (m + j)) :=
  O08DWords.split (2 ^ w) m n f

private theorem packed_bound' {w n : ℕ} (f : ℕ → ℕ) (fit : Fits w n f) :
    packed w n f < 2 ^ (w * n) := by
  rw [pow_mul]; exact word_bound (2 ^ w) n f (Nat.two_pow_pos w) fit

private theorem lane_sub_24' (m r x : ℕ) (hr : r < 4) :
    (lane 96 m x >>> (24 * r)) % 2 ^ 24 = lane 24 (4 * m + r) x := by
  apply Nat.eq_of_testBit_eq; intro j
  simp only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hj : j < 24
  · have h1 : 24 * r + j < 96 := by omega
    have h2 : 96 * m + (24 * r + j) = 24 * (4 * m + r) + j := by ring
    simp [hj, h1, h2]
  · simp [hj]

private theorem residue_word_24' (L r x : ℕ) (hr : r < 4) :
    ((x >>> (24 * r)) &&& O08DW96.mask96 L 24) = packed 96 L (fun m => lane 24 (4 * m + r) x) := by
  have ml : ∀ i < L, (2 : ℕ) ^ 24 - 1 < 2 ^ 96 := fun _ _ => by decide
  apply extWord (by decide)
  · exact Nat.lt_of_le_of_lt Nat.and_le_right (by rw [O08DW96.mask96_eq _ _ (by decide)]; exact word_bound _ _ _ (by decide) ml)
  · exact fun i _ => (Nat.mod_lt _ (by decide : 0 < 2 ^ 24)).trans (by decide)
  · intro i hi
    rw [lane_shift_mask (k := 24) (s := 24 * r) (by omega)
      (by rw [O08DW96.mask96_eq _ _ (by decide)]; exact lane_word 96 L _ ml hi)]
    exact lane_sub_24' i r x hr

private theorem pow_expand' (u m : ℕ) : ∃ c, (u + 1) ^ m = 1 + m * u + u * u * c := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨m + c * u + c, by rw [pow_succ, hc]; ring⟩

private theorem mod_square_96' (L : ℕ) (h : ℕ → ℕ)
    (small : O08DPrefix.total h L + (2 ^ 96 - 1) * O08DPrefix.total (fun m => m * h m) L < (2 ^ 96 - 1) * (2 ^ 96 - 1)) :
    packed 96 L h % ((2 ^ 96 - 1) * (2 ^ 96 - 1)) =
      O08DPrefix.total h L + (2 ^ 96 - 1) * O08DPrefix.total (fun m => m * h m) L := by
  have e : (2 : ℕ) ^ 96 = (2 ^ 96 - 1) + 1 := by decide
  choose c hc using pow_expand' (2 ^ 96 - 1)
  have eq : packed 96 L h = O08DPrefix.total h L + (2 ^ 96 - 1) * O08DPrefix.total (fun m => m * h m) L +
      (2 ^ 96 - 1) * (2 ^ 96 - 1) * (∑ m ∈ range L, h m * c m) := by
    simp only [packed, word, O08DPrefix.total, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_congr rfl; intro m _
    rw [e, Nat.add_sub_cancel, hc m]; ring
  rw [eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]

private theorem regroup4' (F : ℕ → ℕ) (L : ℕ) :
    ∑ t ∈ range (4 * L), F t = ∑ m ∈ range L, (F (4 * m) + F (4 * m + 1) + F (4 * m + 2) + F (4 * m + 3)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [show 4 * (L + 1) = 4 * L + 4 by ring, Finset.sum_range_add, ih, Finset.sum_range_succ (n := L)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, Nat.add_zero]

private theorem sum_cut' (F : ℕ → ℕ) {c l : ℕ} (hc : c ≤ l) :
    ∑ t ∈ range l, (if t < c then F t else 0) = ∑ t ∈ range c, F t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [Finset.sum_range_add]
  have z : ∑ t ∈ range d, (if c + t < c then F (c + t) else 0) = 0 :=
    Finset.sum_eq_zero fun t _ => by simp
  rw [z, Nat.add_zero]
  exact sum_congr rfl fun t ht => by simp [mem_range.mp ht]

def lowSM (mLow cutN raw : ℕ) : ℕ × ℕ :=
  if cutN = 0 then (0, 0) else
  let u := (1 <<< 96) - 1
  let uu := u * u
  bindN (Nat.land raw (Nat.sub (Nat.shiftLeft 1 (Nat.mul 24 cutN)) 1)) fun xl =>
  bindN (Nat.mod (Nat.land xl mLow) uu) fun a0 =>
  bindN (Nat.mod (Nat.land (Nat.shiftRight xl 24) mLow) uu) fun a1 =>
  bindN (Nat.mod (Nat.land (Nat.shiftRight xl 48) mLow) uu) fun a2 =>
  bindN (Nat.mod (Nat.land (Nat.shiftRight xl 72) mLow) uu) fun a3 =>
  bindN (Nat.mod a0 u) fun s0 => bindN (Nat.mod a1 u) fun s1 =>
  bindN (Nat.mod a2 u) fun s2 => bindN (Nat.mod a3 u) fun s3 =>
  let q0 := a0 / u; let q1 := a1 / u; let q2 := a2 / u; let q3 := a3 / u
  ((s0 + s1) + (s2 + s3), 4 * ((q0 + q1) + (q2 + q3)) + (s1 + (2 * s2 + 3 * s3)))

private theorem lowSM_eq {L n cutN : ℕ} (hcut : cutN ≤ n) (hL4 : cutN ≤ 4 * L) (hLcap : L ≤ 6250001)
    (f : ℕ → ℕ) (fit : Fits 24 n f) :
    lowSM (O08DW96.mask96 L 24) cutN (packed 24 n f) =
      (∑ t ∈ range cutN, f t, ∑ t ∈ range cutN, t * f t) := by
  unfold lowSM
  by_cases hz : cutN = 0
  · subst hz; simp
  rw [ite_eq_right hz]; simp only [bindN_eq]
  have hu : (1 <<< 96) - 1 = 2 ^ 96 - 1 := by rw [Nat.one_shiftLeft]
  have hupos : 0 < 2 ^ 96 - 1 := by decide
  have hxl : Nat.land (packed 24 n f) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 24 cutN)) 1) = packed 24 cutN f := by
    change packed 24 n f &&& ((1 <<< (24 * cutN)) - 1) = _
    rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
    have hsp := packed_split' 24 cutN (n - cutN) f
    rw [Nat.add_sub_of_le hcut] at hsp
    rw [hsp, pow_mul, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by rw [← pow_mul]; exact packed_bound' f (fun i hi => fit i (by omega)))]
  have hlane (t : ℕ) : lane 24 t (packed 24 cutN f) = if t < cutN then f t else 0 := by
    by_cases ht : t < cutN
    · rw [ite_eq_left ht]; exact lane_word 24 cutN f (fun i hi => fit i (by omega)) ht
    · rw [ite_eq_right ht]
      have big : packed 24 cutN f < 2 ^ (24 * t) :=
        (packed_bound' f (fun i hi => fit i (by omega))).trans_le
          (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 24 (Nat.le_of_not_lt ht)))
      simp [lane, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt big]
  have hres (r : ℕ) (hr : r < 4) :
      let hr_fn : ℕ → ℕ := fun m => if 4 * m + r < cutN then f (4 * m + r) else 0
      ((packed 24 cutN f >>> (24 * r)) &&& O08DW96.mask96 L 24) % ((2 ^ 96 - 1) * (2 ^ 96 - 1)) =
        O08DPrefix.total hr_fn L + (2 ^ 96 - 1) * O08DPrefix.total (fun m => m * hr_fn m) L ∧
      O08DPrefix.total hr_fn L < 2 ^ 96 - 1 := by
    intro hr_fn
    have hft : ∀ m < L, hr_fn m < 2 ^ 24 := fun m _ => by
      dsimp only [hr_fn]; split_ifs with h
      · exact fit _ (by omega)
      · decide
    have htot1 : O08DPrefix.total hr_fn L ≤ L * 2 ^ 24 := by
      calc O08DPrefix.total hr_fn L = ∑ m ∈ range L, hr_fn m := rfl
        _ ≤ ∑ _m ∈ range L, 2 ^ 24 := Finset.sum_le_sum fun m hm => (hft m (mem_range.mp hm)).le
        _ = L * 2 ^ 24 := by simp
    have htot2 : O08DPrefix.total (fun m => m * hr_fn m) L ≤ L * (L * 2 ^ 24) := by
      calc O08DPrefix.total (fun m => m * hr_fn m) L = ∑ m ∈ range L, m * hr_fn m := rfl
        _ ≤ ∑ _m ∈ range L, L * 2 ^ 24 := Finset.sum_le_sum fun m hm =>
            Nat.mul_le_mul (mem_range.mp hm).le (hft m (mem_range.mp hm)).le
        _ = L * (L * 2 ^ 24) := by simp
    have hlt1 : O08DPrefix.total hr_fn L < 2 ^ 96 - 1 :=
      htot1.trans_lt ((Nat.mul_le_mul_right _ hLcap).trans_lt (by decide))
    have hlt2 : O08DPrefix.total (fun m => m * hr_fn m) L < 2 ^ 96 - 1 :=
      htot2.trans_lt ((Nat.mul_le_mul hLcap (Nat.mul_le_mul_right _ hLcap)).trans_lt (by decide))
    have hsm : O08DPrefix.total hr_fn L + (2 ^ 96 - 1) * O08DPrefix.total (fun m => m * hr_fn m) L < (2 ^ 96 - 1) * (2 ^ 96 - 1) := by
      have h1 : O08DPrefix.total (fun m => m * hr_fn m) L + 1 ≤ 2 ^ 96 - 1 := hlt2
      have h2 := Nat.mul_le_mul_left (2 ^ 96 - 1) h1
      rw [Nat.mul_add, Nat.mul_one] at h2
      exact (Nat.add_lt_add_right hlt1 _).trans_le (by linarith only [h2])
    have hrw := residue_word_24' L r (packed 24 cutN f) hr
    have hfn : (fun m => lane 24 (4 * m + r) (packed 24 cutN f)) = hr_fn := funext fun m => hlane (4 * m + r)
    rw [hfn] at hrw; rw [hrw]
    exact ⟨mod_square_96' L hr_fn hsm, hlt1⟩
  have h0 := hres 0 (by decide)
  have h1 := hres 1 (by decide)
  have h2 := hres 2 (by decide)
  have h3 := hres 3 (by decide)
  rw [hxl]
  have ha0 : Nat.mod (Nat.land (packed 24 cutN f) (O08DW96.mask96 L 24)) (((1 <<< 96) - 1) * ((1 <<< 96) - 1)) =
      O08DPrefix.total (fun m => if 4 * m + 0 < cutN then f (4 * m + 0) else 0) L +
      (2 ^ 96 - 1) * O08DPrefix.total (fun m => m * (if 4 * m + 0 < cutN then f (4 * m + 0) else 0)) L := by
    change (packed 24 cutN f &&& O08DW96.mask96 L 24) % _ = _
    rw [hu]; simpa only [Nat.mul_zero, Nat.shiftRight_zero] using h0.1
  have ha1 : Nat.mod (Nat.land (Nat.shiftRight (packed 24 cutN f) 24) (O08DW96.mask96 L 24)) (((1 <<< 96) - 1) * ((1 <<< 96) - 1)) =
      O08DPrefix.total (fun m => if 4 * m + 1 < cutN then f (4 * m + 1) else 0) L +
      (2 ^ 96 - 1) * O08DPrefix.total (fun m => m * (if 4 * m + 1 < cutN then f (4 * m + 1) else 0)) L := by
    change ((packed 24 cutN f >>> 24) &&& O08DW96.mask96 L 24) % _ = _
    rw [hu]; exact h1.1
  have ha2 : Nat.mod (Nat.land (Nat.shiftRight (packed 24 cutN f) 48) (O08DW96.mask96 L 24)) (((1 <<< 96) - 1) * ((1 <<< 96) - 1)) =
      O08DPrefix.total (fun m => if 4 * m + 2 < cutN then f (4 * m + 2) else 0) L +
      (2 ^ 96 - 1) * O08DPrefix.total (fun m => m * (if 4 * m + 2 < cutN then f (4 * m + 2) else 0)) L := by
    change ((packed 24 cutN f >>> 48) &&& O08DW96.mask96 L 24) % _ = _
    rw [hu]; exact h2.1
  have ha3 : Nat.mod (Nat.land (Nat.shiftRight (packed 24 cutN f) 72) (O08DW96.mask96 L 24)) (((1 <<< 96) - 1) * ((1 <<< 96) - 1)) =
      O08DPrefix.total (fun m => if 4 * m + 3 < cutN then f (4 * m + 3) else 0) L +
      (2 ^ 96 - 1) * O08DPrefix.total (fun m => m * (if 4 * m + 3 < cutN then f (4 * m + 3) else 0)) L := by
    change ((packed 24 cutN f >>> 72) &&& O08DW96.mask96 L 24) % _ = _
    rw [hu]; exact h3.1
  rw [ha0, ha1, ha2, ha3]
  have hMod : ∀ x y : ℕ, Nat.mod x y = x % y := fun _ _ => rfl
  simp only [hMod, hu, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hupos,
    Nat.mod_eq_of_lt h0.2, Nat.mod_eq_of_lt h1.2, Nat.mod_eq_of_lt h2.2, Nat.mod_eq_of_lt h3.2,
    Nat.div_eq_of_lt h0.2, Nat.div_eq_of_lt h1.2, Nat.div_eq_of_lt h2.2, Nat.div_eq_of_lt h3.2,
    Nat.zero_add]
  apply Prod.ext
  · rw [← sum_cut' f hL4, regroup4']
    simp only [O08DPrefix.total, ← Finset.sum_add_distrib]
    apply sum_congr rfl; intro m _; simp only [Nat.add_zero]; ring
  · rw [← sum_cut' (fun t => t * f t) hL4, regroup4']
    simp only [O08DPrefix.total, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_congr rfl; intro m _
    have hx0 : 4 * m * (if 4 * m < cutN then f (4 * m) else 0) =
        if 4 * m < cutN then 4 * m * f (4 * m) else 0 := by split_ifs <;> ring
    have hx : ∀ r, (4 * m + r) * (if 4 * m + r < cutN then f (4 * m + r) else 0) =
        if 4 * m + r < cutN then (4 * m + r) * f (4 * m + r) else 0 := fun r => by split_ifs <;> ring
    simp only [Nat.add_zero]
    rw [← hx0, ← hx 1, ← hx 2, ← hx 3]; ring

def addExtra : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, s, m => (s, m)
  | j + 1, t, chunk, s, m =>
    let v := Nat.land chunk 16777215
    addExtra j (t + 1) (Nat.shiftRight chunk 24) (s + v) (m + t * v)

private theorem addExtra_eq (f : ℕ → ℕ) : ∀ j t s m chunk,
    (∀ i < j, lane 24 i chunk = f (t + i)) →
    addExtra j t chunk s m = (s + ∑ i ∈ range j, f (t + i), m + ∑ i ∈ range j, (t + i) * f (t + i))
  | 0, _, _, _, _, _ => by simp [addExtra]
  | j + 1, t, s, m, chunk, h => by
    unfold addExtra
    have hv : Nat.land chunk 16777215 = f t := by
      have hm : (16777215 : ℕ) = 2 ^ 24 - 1 := by decide
      change chunk &&& 16777215 = _
      rw [hm, Nat.and_two_pow_sub_one_eq_mod]
      simpa [lane] using h 0 (by omega)
    have hsh : ∀ i < j, lane 24 i (Nat.shiftRight chunk 24) = f (t + 1 + i) := fun i hi => by
      have h1 := h (i + 1) (by omega)
      have h2 : lane 24 i (chunk >>> 24) = lane 24 (i + 1) chunk := by
        simp only [lane, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add,
          show 24 + 24 * i = 24 * (i + 1) by ring]
      rw [show Nat.shiftRight chunk 24 = chunk >>> 24 from rfl, h2, h1, show t + (i + 1) = t + 1 + i by omega]
    rw [hv, addExtra_eq f j (t + 1) (s + f t) (m + t * f t) (Nat.shiftRight chunk 24) hsh]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have h1 : ∑ i ∈ range j, f (t + 1 + i) = ∑ i ∈ range j, f (t + (i + 1)) :=
      sum_congr rfl fun i _ => congrArg f (by omega)
    have h2 : ∑ i ∈ range j, (t + 1 + i) * f (t + 1 + i) = ∑ i ∈ range j, (t + (i + 1)) * f (t + (i + 1)) :=
      sum_congr rfl fun i _ => by rw [show t + 1 + i = t + (i + 1) by omega]
    rw [h1, h2, Nat.add_zero]
    exact Prod.ext (by omega) (by omega)

def lowPair (mLow o k n b0 raw : ℕ) : ℕ × ℕ :=
  let cutL := min n (b0 - (o + k))
  let cutU := min n (b0 - o)
  bindP (lowSM mLow cutL raw) fun sm =>
  let extra := cutU - cutL
  bindP (if extra = 0 then sm else addExtra extra cutL (Nat.shiftRight raw (Nat.mul 24 cutL)) sm.1 sm.2) fun smU =>
  (o * sm.1 + sm.2, (o + k) * smU.1 + smU.2)

private theorem lowPair_eq {L o k n b0 : ℕ} (hL4 : min n (b0 - (o + k)) ≤ 4 * L) (hLcap : L ≤ 6250001)
    (f : ℕ → ℕ) (fit : Fits 24 n f) :
    lowPair (O08DW96.mask96 L 24) o k n b0 (packed 24 n f) =
      (∑ t ∈ range (min n (b0 - (o + k))), (o + t) * f t,
       ∑ t ∈ range (min n (b0 - o)), (o + k + t) * f t) := by
  unfold lowPair; simp only [bindP_eq]
  set cutL := min n (b0 - (o + k))
  set cutU := min n (b0 - o)
  have hcutL_le : cutL ≤ n := Nat.min_le_left _ _
  have hcutLU : cutL ≤ cutU := by dsimp only [cutL, cutU]; omega
  rw [lowSM_eq hcutL_le hL4 hLcap f fit]
  have hsmU : (if cutU - cutL = 0 then (∑ t ∈ range cutL, f t, ∑ t ∈ range cutL, t * f t)
      else addExtra (cutU - cutL) cutL (Nat.shiftRight (packed 24 n f) (Nat.mul 24 cutL))
        (∑ t ∈ range cutL, f t) (∑ t ∈ range cutL, t * f t)) =
      (∑ t ∈ range cutU, f t, ∑ t ∈ range cutU, t * f t) := by
    by_cases he : cutU - cutL = 0
    · rw [ite_eq_left he, show cutU = cutL by omega]
    · rw [ite_eq_right he]
      have hsh : ∀ i < cutU - cutL, lane 24 i (Nat.shiftRight (packed 24 n f) (Nat.mul 24 cutL)) = f (cutL + i) := fun i hi => by
        change lane 24 i (packed 24 n f >>> (24 * cutL)) = _
        have h1 : lane 24 i (packed 24 n f >>> (24 * cutL)) = lane 24 (cutL + i) (packed 24 n f) := by
          simp only [lane, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add,
            show 24 * cutL + 24 * i = 24 * (cutL + i) by ring]
        rw [h1]; exact lane_word 24 n f fit (by omega)
      rw [addExtra_eq f (cutU - cutL) cutL _ _ _ hsh,
          ← Finset.sum_range_add, ← Finset.sum_range_add, Nat.add_sub_of_le hcutLU]
  rw [hsmU]
  apply Prod.ext
  · simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_congr rfl; intro t _; ring
  · simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_congr rfl; intro t _; ring

def sliceWin (winMask b0 o k n raw : ℕ) : ℕ :=
  let cutL := min n (b0 - (o + k))
  Nat.land (Nat.shiftRight raw (Nat.mul 24 cutL)) winMask

structure LeafWin where
  scLoP : ℕ
  scLoN : ℕ
  scHiP : ℕ
  scHiN : ℕ
  w2 : ℕ
  w3 : ℕ
  w4 : ℕ
  w5 : ℕ
  w6 : ℕ
  w7 : ℕ

def extractLeafWinG (b0 orig l1 l2 l3 l4 l5 l6 l7 mLow winMask b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7 : ℕ) : LeafWin :=
  bindN z1 fun z1 => bindN (md (24 * l1) (Nat.add b1 z1)) fun u1 =>
  bindN z2 fun z2 => bindN (md (24 * l2) (Nat.add b2 z2)) fun u2 =>
  bindN z3 fun z3 => bindN (md (24 * l3) (Nat.add b3 z3)) fun u3 =>
  bindN z4 fun z4 => bindN (md (24 * l4) (Nat.add b4 z4)) fun u4 =>
  bindN z5 fun z5 => bindN (md (24 * l5) (Nat.add b5 z5)) fun u5 =>
  bindN z6 fun z6 => bindN (md (24 * l6) (Nat.add b6 z6)) fun u6 =>
  bindN z7 fun z7 => bindN (md (24 * l7) (Nat.add b7 z7)) fun u7 =>
  bindP (lowPair mLow (1 * orig) 1 l1 b0 u1) fun c1 =>
  bindP (lowPair mLow (2 * orig) 2 l2 b0 u2) fun c2 =>
  bindP (lowPair mLow (3 * orig) 3 l3 b0 u3) fun c3 =>
  bindP (lowPair mLow (4 * orig) 4 l4 b0 u4) fun c4 =>
  bindP (lowPair mLow (5 * orig) 5 l5 b0 u5) fun c5 =>
  bindP (lowPair mLow (6 * orig) 6 l6 b0 u6) fun c6 =>
  bindP (lowPair mLow (7 * orig) 7 l7 b0 u7) fun c7 =>
  bindN (sliceWin winMask b0 (2 * orig) 2 l2 u2) fun w2 =>
  bindN (sliceWin winMask b0 (3 * orig) 3 l3 u3) fun w3 =>
  bindN (sliceWin winMask b0 (4 * orig) 4 l4 u4) fun w4 =>
  bindN (sliceWin winMask b0 (5 * orig) 5 l5 u5) fun w5 =>
  bindN (sliceWin winMask b0 (6 * orig) 6 l6 u6) fun w6 =>
  bindN (sliceWin winMask b0 (7 * orig) 7 l7 u7) fun w7 =>
  { scLoP := 420 * c1.1 + 140 * c3.1 + 84 * c5.1 + 60 * c7.1
    scLoN := 210 * c2.2 + 105 * c4.2 + 70 * c6.2
    scHiP := 420 * c1.2 + 140 * c3.2 + 84 * c5.2 + 60 * c7.2
    scHiN := 210 * c2.1 + 105 * c4.1 + 70 * c6.1
    w2 := w2, w3 := w3, w4 := w4, w5 := w5, w6 := w6, w7 := w7 }

def unpackWin (m offHi shR w : ℕ) : ℕ × ℕ × ℕ :=
  bindN (Nat.shiftRight w (Nat.mul 24 shR)) fun r =>
  bindN (Nat.shiftLeft r (Nat.mul 24 offHi)) fun z =>
  bindN (Nat.land z m) fun f0 =>
  bindN (Nat.land (Nat.shiftRight z 24) m) fun f1 =>
  bindN (Nat.land (Nat.shiftRight z 48) m) fun f2 =>
  bindN (Nat.land (Nat.shiftRight z 72) m) fun f3 =>
  (f0, Nat.add (Nat.add f0 f1) (Nat.add f2 f3), Nat.add f1 (Nat.add (Nat.mul 2 f2) (Nat.mul 3 f3)))

def winParts (nd f0 sv delta : ℕ) : ℕ × ℕ × ℕ :=
  let blks := nd + 1
  bindN (O08DStride4Fast.prefixLet blks sv) fun p =>
  bindN (O08DStride4.cut 0 nd (Nat.add (Nat.shiftLeft p 96) f0)) fun c =>
  bindN (O08DStride4.cut 0 nd (Nat.shiftLeft (O08DStride4Fast.prefixLet blks delta) 96)) fun off =>
  bindN (O08DStride4.cut 0 nd (Nat.shiftLeft (O08DStride4Fast.prefixLet blks p) 96)) fun sec =>
  (c, off, sec)

def finishLeafWinG (nd b0 orig l2 l3 l4 l5 l6 l7 biasLo biasHi m96 ones96 ramp96 : ℕ) (fMasks : List ℕ) (lw : LeafWin) : ℕ × ℕ :=
  let B56 := Nat.shiftLeft ones96 56
  bindT3 (unpackWin m96 ((2 * orig + 2) - b0) 0 lw.w2) fun fL2 sL2 dL2 =>
  bindT3 (unpackWin m96 ((2 * orig + 0) - b0) (min l2 (b0 - (2 * orig + 0)) - min l2 (b0 - (2 * orig + 2))) lw.w2) fun fU2 sU2 dU2 =>
  bindT3 (unpackWin m96 ((3 * orig + 3) - b0) 0 lw.w3) fun fL3 sL3 dL3 =>
  bindT3 (unpackWin m96 ((3 * orig + 0) - b0) (min l3 (b0 - (3 * orig + 0)) - min l3 (b0 - (3 * orig + 3))) lw.w3) fun fU3 sU3 dU3 =>
  bindT3 (unpackWin m96 ((4 * orig + 4) - b0) 0 lw.w4) fun fL4 sL4 dL4 =>
  bindT3 (unpackWin m96 ((4 * orig + 0) - b0) (min l4 (b0 - (4 * orig + 0)) - min l4 (b0 - (4 * orig + 4))) lw.w4) fun fU4 sU4 dU4 =>
  bindT3 (unpackWin m96 ((5 * orig + 5) - b0) 0 lw.w5) fun fL5 sL5 dL5 =>
  bindT3 (unpackWin m96 ((5 * orig + 0) - b0) (min l5 (b0 - (5 * orig + 0)) - min l5 (b0 - (5 * orig + 5))) lw.w5) fun fU5 sU5 dU5 =>
  bindT3 (unpackWin m96 ((6 * orig + 6) - b0) 0 lw.w6) fun fL6 sL6 dL6 =>
  bindT3 (unpackWin m96 ((6 * orig + 0) - b0) (min l6 (b0 - (6 * orig + 0)) - min l6 (b0 - (6 * orig + 6))) lw.w6) fun fU6 sU6 dU6 =>
  bindT3 (unpackWin m96 ((7 * orig + 7) - b0) 0 lw.w7) fun fL7 sL7 dL7 =>
  bindT3 (unpackWin m96 ((7 * orig + 0) - b0) (min l7 (b0 - (7 * orig + 0)) - min l7 (b0 - (7 * orig + 7))) lw.w7) fun fU7 sU7 dU7 =>
  bindT3 (winParts nd (140 * fL3 + 84 * fL5 + 60 * fL7) (140 * sL3 + 84 * sL5 + 60 * sL7) (140 * dL3 + 84 * dL5 + 60 * dL7)) fun cpLo opLo spLo =>
  bindT3 (winParts nd (210 * fU2 + 105 * fU4 + 70 * fU6) (210 * sU2 + 105 * sU4 + 70 * sU6) (210 * dU2 + 105 * dU4 + 70 * dU6)) fun cnLo onLo snLo =>
  bindN (O08DStride4.cut 0 nd (Nat.add (Nat.shiftLeft (O08DStride4Fast.prefixLet (nd + 1) (sL3 + sL5 + sL7 + sU2 + sU4 + sU6)) 96) (fL3 + fL5 + fL7 + fU2 + fU4 + fU6))) fun cExLo =>
  bindN (fastApply ((cpLo + B56) - cnLo) fMasks 0) fun flLo =>
  bindT3 (winParts nd (140 * fU3 + 84 * fU5 + 60 * fU7) (140 * sU3 + 84 * sU5 + 60 * sU7) (140 * dU3 + 84 * dU5 + 60 * dU7)) fun cpHi opHi spHi =>
  bindT3 (winParts nd (210 * fL2 + 105 * fL4 + 70 * fL6) (210 * sL2 + 105 * sL4 + 70 * sL6) (210 * dL2 + 105 * dL4 + 70 * dL6)) fun cnHi onHi snHi =>
  bindN (O08DStride4.cut 0 nd (Nat.add (Nat.shiftLeft (O08DStride4Fast.prefixLet (nd + 1) (sU3 + sU5 + sU7 + sL2 + sL4 + sL6)) 96) (fU3 + fU5 + fU7 + fL2 + fL4 + fL6))) fun cExHi =>
  bindN (fastApply ((cpHi + B56) - cnHi) fMasks 0) fun flHi =>
  let N := 96 * nd
  let loP := lw.scLoP * ones96 + b0 * cpLo + 4 * flLo + opLo + 4 * snLo
  let loN := lw.scLoN * ones96 + b0 * cnLo + (Nat.shiftLeft ramp96 58) + onLo + 4 * spLo + 420 * cExLo
  let hiP := lw.scHiP * ones96 + b0 * cpHi + 4 * flHi + opHi + 4 * snHi + 420 * cExHi
  let hiN := lw.scHiN * ones96 + b0 * cnHi + (Nat.shiftLeft ramp96 58) + onHi + 4 * spHi
  (md N (sb N (sb N loP loN) biasLo), md N (sb N (sb N hiP hiN) biasHi))

private theorem unpackWin_eq_packed {nd offHi cutL shR : ℕ} (hsh : shR ≤ 7) (u : ℕ) :
    let w := Nat.land (Nat.shiftRight u (Nat.mul 24 cutL)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 24 (4 * (nd + 1) + 8))) 1)
    let raw := u >>> (24 * (cutL + shR))
    let z := raw <<< (24 * offHi)
    let f0 : ℕ → ℕ := fun m => lane 24 (4 * m) z
    let f1 : ℕ → ℕ := fun m => lane 24 (4 * m + 1) z
    let f2 : ℕ → ℕ := fun m => lane 24 (4 * m + 2) z
    let f3 : ℕ → ℕ := fun m => lane 24 (4 * m + 3) z
    unpackWin (O08DW96.mask96 (nd + 1) 24) offHi shR w =
      (packed 96 (nd + 1) f0,
       packed 96 (nd + 1) (fun m => f0 m + f1 m + f2 m + f3 m),
       packed 96 (nd + 1) (fun m => f1 m + 2 * f2 m + 3 * f3 m)) := by
  intro w raw z f0 f1 f2 f3
  have hz_eq : ∀ j < 4 * (nd + 1), lane 24 j ((Nat.shiftRight w (Nat.mul 24 shR)) <<< (24 * offHi)) = lane 24 j z := by
    intro j hj
    apply Nat.eq_of_testBit_eq; intro b
    simp only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, z, raw]
    by_cases hb : b < 24
    · simp only [hb, decide_true, Bool.true_and]
      by_cases hoff : 24 * offHi ≤ 24 * j + b
      · simp only [hoff, decide_true, Bool.true_and]
        have hlt : 24 * shR + (24 * j + b - 24 * offHi) < 24 * (4 * (nd + 1) + 8) := by omega
        dsimp only [w]
        change (((u >>> (24 * cutL)) &&& ((1 <<< (24 * (4 * (nd + 1) + 8))) - 1)) >>> (24 * shR)).testBit (24 * j + b - 24 * offHi) =
          u.testBit (24 * (cutL + shR) + (24 * j + b - 24 * offHi))
        rw [Nat.testBit_shiftRight, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow,
            Nat.testBit_shiftRight, decide_eq_true hlt, Bool.true_and]
        congr 1; ring
      · simp only [hoff, decide_false, Bool.false_and]
    · simp only [hb, decide_false, Bool.false_and]
  have hr_eq : ∀ r < 4, Nat.land (Nat.shiftRight (Nat.shiftLeft (Nat.shiftRight w (Nat.mul 24 shR)) (Nat.mul 24 offHi)) (24 * r)) (O08DW96.mask96 (nd + 1) 24) =
      packed 96 (nd + 1) (fun m => lane 24 (4 * m + r) z) := fun r hr => by
    change (((Nat.shiftRight w (Nat.mul 24 shR)) <<< (24 * offHi)) >>> (24 * r)) &&& O08DW96.mask96 (nd + 1) 24 = _
    rw [residue_word_24' (nd + 1) r _ hr]
    apply same_pack; intro m hm
    exact hz_eq (4 * m + r) (by omega)
  unfold unpackWin; simp only [bindN_eq]
  have h0 : Nat.land (Nat.shiftLeft (Nat.shiftRight w (Nat.mul 24 shR)) (Nat.mul 24 offHi)) (O08DW96.mask96 (nd + 1) 24) =
      packed 96 (nd + 1) f0 := by
    have hr0 := hr_eq 0 (by decide)
    rw [Nat.mul_zero] at hr0
    have h0s : ∀ x : ℕ, Nat.shiftRight x 0 = x := fun _ => Nat.shiftRight_zero
    change Nat.land (Nat.shiftRight _ 0) _ = _ at hr0
    rw [h0s] at hr0
    simpa only [Nat.add_zero] using hr0
  have h1 := hr_eq 1 (by decide)
  have h2 := hr_eq 2 (by decide)
  have h3 := hr_eq 3 (by decide)
  rw [h0, h1, h2, h3]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change packed 96 (nd + 1) f0 + packed 96 (nd + 1) f1 + (packed 96 (nd + 1) f2 + packed 96 (nd + 1) f3) = _
    simp only [pack_add]; apply same_pack; intro m _; ring
  · change packed 96 (nd + 1) f1 + (2 * packed 96 (nd + 1) f2 + 3 * packed 96 (nd + 1) f3) = _
    simp only [Nat.mul_comm 2, Nat.mul_comm 3, pack_scale, pack_add]
    apply same_pack; intro m _; ring

private theorem packed_shl96 (n : ℕ) (g : ℕ → ℕ) :
    packed 96 n g <<< 96 = packed 96 (n + 1) (fun i => if i = 0 then 0 else g (i - 1)) := by
  rw [show n + 1 = 1 + n by omega, packed_split' 96 1 n]
  simp only [packed, word, Finset.sum_range_one, pow_zero, pow_one, ite_true, zero_mul, Nat.zero_add,
    Nat.shiftLeft_eq, Nat.mul_comm _ (2 ^ 96)]
  congr 1; apply sum_congr rfl; intro i _
  simp only [show 1 + i ≠ 0 by omega, ite_false, show 1 + i - 1 = i by omega]

private theorem winParts_eq {nd : ℕ} (hnd_le : nd + 1 ≤ 7000000) (f0 sv dl : ℕ → ℕ)
    (hf0 : ∀ m < nd + 1, f0 m < 2 ^ 35)
    (hsv : ∀ m < nd + 1, sv m < 2 ^ 37)
    (hdl : ∀ m < nd + 1, dl m < 2 ^ 38) :
    let P : ℕ → ℕ := fun m => ∑ j ∈ range (m + 1), sv j
    let C : ℕ → ℕ := fun i => (if i = 0 then 0 else P (i - 1)) + f0 i
    let O : ℕ → ℕ := fun i => if i = 0 then 0 else ∑ j ∈ range i, dl j
    let S : ℕ → ℕ := fun i => if i = 0 then 0 else ∑ j ∈ range i, P j
    winParts nd (packed 96 (nd + 1) f0) (packed 96 (nd + 1) sv) (packed 96 (nd + 1) dl) =
      (packed 96 nd C, packed 96 nd O, packed 96 nd S) := by
  intro P C O S
  have hP_lt : ∀ m < nd + 1, P m < 2 ^ 60 := fun m hm => by
    have h1 : P m ≤ (m + 1) * 2 ^ 37 := by
      calc P m = ∑ j ∈ range (m + 1), sv j := rfl
        _ ≤ ∑ _j ∈ range (m + 1), 2 ^ 37 := Finset.sum_le_sum fun j hj => (hsv j (by have := mem_range.mp hj; omega)).le
        _ = (m + 1) * 2 ^ 37 := by simp
    exact h1.trans_lt ((Nat.mul_le_mul_right _ (by omega : m + 1 ≤ 7000000)).trans_lt (by decide))
  have hP_tot : O08DPrefix.total sv (nd + 1) < O08DW96.radix - 1 := by
    have h1 : O08DPrefix.total sv (nd + 1) ≤ (nd + 1) * 2 ^ 37 := by
      calc O08DPrefix.total sv (nd + 1) = ∑ j ∈ range (nd + 1), sv j := rfl
        _ ≤ ∑ _j ∈ range (nd + 1), 2 ^ 37 := Finset.sum_le_sum fun j hj => (hsv j (mem_range.mp hj)).le
        _ = (nd + 1) * 2 ^ 37 := by simp
    exact h1.trans_lt ((Nat.mul_le_mul_right _ hnd_le).trans_lt (by decide))
  have hD_tot : O08DPrefix.total dl (nd + 1) < O08DW96.radix - 1 := by
    have h1 : O08DPrefix.total dl (nd + 1) ≤ (nd + 1) * 2 ^ 38 := by
      calc O08DPrefix.total dl (nd + 1) = ∑ j ∈ range (nd + 1), dl j := rfl
        _ ≤ ∑ _j ∈ range (nd + 1), 2 ^ 38 := Finset.sum_le_sum fun j hj => (hdl j (mem_range.mp hj)).le
        _ = (nd + 1) * 2 ^ 38 := by simp
    exact h1.trans_lt ((Nat.mul_le_mul_right _ hnd_le).trans_lt (by decide))
  have hS_tot : O08DPrefix.total P (nd + 1) < O08DW96.radix - 1 := by
    have h1 : O08DPrefix.total P (nd + 1) ≤ (nd + 1) * 2 ^ 60 := by
      calc O08DPrefix.total P (nd + 1) = ∑ j ∈ range (nd + 1), P j := rfl
        _ ≤ ∑ _j ∈ range (nd + 1), 2 ^ 60 := Finset.sum_le_sum fun j hj => (hP_lt j (mem_range.mp hj)).le
        _ = (nd + 1) * 2 ^ 60 := by simp
    exact h1.trans_lt ((Nat.mul_le_mul_right _ hnd_le).trans_lt (by decide))
  have hprefP : O08DStride4Fast.prefixLet (nd + 1) (packed 96 (nd + 1) sv) = packed 96 (nd + 1) P := by
    rw [O08DStride4Fast.prefixLet_eq]; exact O08DPrefix.prefix_eq sv (nd + 1) hP_tot
  have hprefD : O08DStride4Fast.prefixLet (nd + 1) (packed 96 (nd + 1) dl) = packed 96 (nd + 1) (O08DPrefix.cumulative dl) := by
    rw [O08DStride4Fast.prefixLet_eq]; exact O08DPrefix.prefix_eq dl (nd + 1) hD_tot
  have hprefS : O08DStride4Fast.prefixLet (nd + 1) (packed 96 (nd + 1) P) = packed 96 (nd + 1) (O08DPrefix.cumulative P) := by
    rw [O08DStride4Fast.prefixLet_eq]; exact O08DPrefix.prefix_eq P (nd + 1) hS_tot
  unfold winParts; simp only [bindN_eq]
  rw [hprefP, hprefD, hprefS]
  have hC : O08DStride4.cut 0 nd (Nat.add (Nat.shiftLeft (packed 96 (nd + 1) P) 96) (packed 96 (nd + 1) f0)) = packed 96 nd C := by
    change O08DStride4.cut 0 nd ((packed 96 (nd + 1) P <<< 96) + packed 96 (nd + 1) f0) = _
    rw [packed_shl96 (nd + 1) P, ← padded 96 (nd + 1) (nd + 2) f0 (by omega), pack_add, O08DStride4.cut_ok]
    apply same_pack; intro i hi
    rw [Nat.zero_add, lane_word 96 (nd + 2) _ (fun j hj => by
      split_ifs with h1 h2
      · rw [Nat.zero_add]; exact (hf0 j (by omega)).trans (by decide : 2 ^ 35 < 2 ^ 96)
      · decide
      · exact (Nat.add_lt_add (hP_lt (j - 1) (by omega)) (hf0 j (by omega))).trans (by decide : 2 ^ 60 + 2 ^ 35 < 2 ^ 96)
      · exact (hP_lt (j - 1) (by omega)).trans (by decide : 2 ^ 60 < 2 ^ 96)) (by omega)]
    have hi1 : i < nd + 1 := by omega
    simp [C, hi1]
  have hO : O08DStride4.cut 0 nd (Nat.shiftLeft (packed 96 (nd + 1) (O08DPrefix.cumulative dl)) 96) = packed 96 nd O := by
    change O08DStride4.cut 0 nd (packed 96 (nd + 1) (O08DPrefix.cumulative dl) <<< 96) = _
    rw [packed_shl96, O08DStride4.cut_ok]
    apply same_pack; intro i hi
    rw [Nat.zero_add, lane_word 96 (nd + 2) _ (fun j hj => by
      split_ifs with h1
      · decide
      · have hle : O08DPrefix.cumulative dl (j - 1) ≤ O08DPrefix.total dl (nd + 1) :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
        exact (hle.trans_lt hD_tot).trans (by decide : O08DW96.radix - 1 < 2 ^ 96)) (by omega)]
    by_cases h0 : i = 0
    · simp [O, h0]
    · simp only [O, h0, ite_false, O08DPrefix.cumulative, O08DPrefix.total, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
  have hS : O08DStride4.cut 0 nd (Nat.shiftLeft (packed 96 (nd + 1) (O08DPrefix.cumulative P)) 96) = packed 96 nd S := by
    change O08DStride4.cut 0 nd (packed 96 (nd + 1) (O08DPrefix.cumulative P) <<< 96) = _
    rw [packed_shl96, O08DStride4.cut_ok]
    apply same_pack; intro i hi
    rw [Nat.zero_add, lane_word 96 (nd + 2) _ (fun j hj => by
      split_ifs with h1
      · decide
      · have hle : O08DPrefix.cumulative P (j - 1) ≤ O08DPrefix.total P (nd + 1) :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
        exact (hle.trans_lt hS_tot).trans (by decide : O08DW96.radix - 1 < 2 ^ 96)) (by omega)]
    by_cases h0 : i = 0
    · simp [S, h0]
    · simp only [S, h0, ite_false, O08DPrefix.cumulative, O08DPrefix.total, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
  rw [hC, hO, hS]

private theorem stride4Win_cast {nd d M96 offHi coeffE : ℕ}
    (hnd_le : nd + 1 ≤ 7000000) (hd_le : nd ≤ 2 ^ d) (raw : ℕ) :
    let z := raw <<< (24 * offHi)
    let f0 : ℕ → ℕ := fun m => lane 24 (4 * m) z
    let sv : ℕ → ℕ := fun m => lane 24 (4 * m) z + lane 24 (4 * m + 1) z + lane 24 (4 * m + 2) z + lane 24 (4 * m + 3) z
    let dl : ℕ → ℕ := fun m => lane 24 (4 * m + 1) z + 2 * lane 24 (4 * m + 2) z + 3 * lane 24 (4 * m + 3) z
    let P : ℕ → ℕ := fun m => ∑ j ∈ range (m + 1), sv j
    let C : ℕ → ℕ := fun i => (if i = 0 then 0 else P (i - 1)) + f0 i
    let O : ℕ → ℕ := fun i => if i = 0 then 0 else ∑ j ∈ range i, dl j
    let S : ℕ → ℕ := fun i => if i = 0 then 0 else ∑ j ∈ range i, P j
    ((O08DStride4Fast.stride4Win nd d offHi coeffE raw : ℕ) : ZMod M96) =
      (coeffE : ZMod M96) * ((packed 96 nd C : ℕ) : ZMod M96) +
      4 * ((packed 96 nd (fun i => i * C i) : ℕ) : ZMod M96) +
      ((packed 96 nd O : ℕ) : ZMod M96) -
      4 * ((packed 96 nd S : ℕ) : ZMod M96) := by
  intro z f0 sv dl P C O S
  have hl24 : ∀ t, lane 24 t z < 2 ^ 24 := fun t => Nat.mod_lt _ (by decide)
  have hf0 : ∀ m < nd + 1, f0 m < 2 ^ 35 := fun m _ => (hl24 _).trans (by decide : 2 ^ 24 < 2 ^ 35)
  have hsv : ∀ m < nd + 1, sv m < 2 ^ 37 := fun m _ => by
    have a := hl24 (4 * m); have b := hl24 (4 * m + 1); have c := hl24 (4 * m + 2); have e := hl24 (4 * m + 3)
    dsimp only [sv]; linarith only [a, b, c, e]
  have hdl : ∀ m < nd + 1, dl m < 2 ^ 38 := fun m _ => by
    have b := hl24 (4 * m + 1); have c := hl24 (4 * m + 2); have e := hl24 (4 * m + 3)
    dsimp only [dl]; linarith only [b, c, e]
  have hwp := winParts_eq hnd_le f0 sv dl hf0 hsv hdl
  have hC_lt : ∀ i < nd, C i < 2 ^ 60 := fun i hi => by
    dsimp only [C]
    have hf := hf0 i (by omega)
    by_cases h0 : i = 0
    · subst h0; simp only [ite_true, Nat.zero_add]; exact hf.trans (by decide : 2 ^ 35 < 2 ^ 60)
    · simp only [h0, ite_false]
      have hP : P (i - 1) ≤ i * 2 ^ 37 := by
        calc P (i - 1) = ∑ j ∈ range i, sv j := by simp only [P, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
          _ ≤ ∑ _j ∈ range i, 2 ^ 37 := Finset.sum_le_sum fun j hj => (hsv j (by have := mem_range.mp hj; omega)).le
          _ = i * 2 ^ 37 := by simp
      have h1 : i * 2 ^ 37 ≤ 7000000 * 2 ^ 37 := Nat.mul_le_mul_right _ (by omega)
      exact (Nat.add_lt_add_of_le_of_lt (hP.trans h1) hf).trans (by decide : 7000000 * 2 ^ 37 + 2 ^ 35 < 2 ^ 60)
  have hS_le_iC : ∀ i < nd, S i ≤ i * C i := fun i _ => by
    by_cases h0 : i = 0
    · simp [S, h0]
    · simp only [S, C, h0, ite_false]
      have h1 : ∑ j ∈ range i, P j ≤ ∑ _j ∈ range i, P (i - 1) :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum_of_subset (Finset.range_mono (by have := mem_range.mp hj; omega))
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
      exact h1.trans (Nat.mul_le_mul_left i (Nat.le_add_right _ _))
  have hfast : O08DStride4Fast.fastLet 96 (packed 96 nd C) d 1 0 = packed 96 nd (fun i => i * C i) := by
    rw [O08DStride4Fast.fastLet_eq 96 _ d (by decide), O08DIndexed.fast_eq d 96 _ (by decide)]
    exact O08DIndexed.weighted_length d 96 nd (by decide) hd_le C (fun i hi =>
      (hC_lt i hi).trans (by decide : 2 ^ 60 < 2 ^ 96))
  have hle_sub : 4 * packed 96 nd S ≤ coeffE * packed 96 nd C + 4 * packed 96 nd (fun i => i * C i) + packed 96 nd O := by
    have hps : packed 96 nd S ≤ packed 96 nd (fun i => i * C i) :=
      Finset.sum_le_sum fun i hi => Nat.mul_le_mul_right _ (hS_le_iC i (mem_range.mp hi))
    omega
  unfold O08DStride4Fast.stride4Win; simp only [bindN_eq]
  have hr0 := residue_word_24' (nd + 1) 0 z (by decide); simp only [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_zero] at hr0
  have hr1 := residue_word_24' (nd + 1) 1 z (by decide)
  have hr2 := residue_word_24' (nd + 1) 2 z (by decide)
  have hr3 := residue_word_24' (nd + 1) 3 z (by decide)
  rw [hr0, hr1, hr2, hr3]
  have hsv_w : packed 96 (nd + 1) f0 + packed 96 (nd + 1) (fun m => lane 24 (4 * m + 1) z) +
      packed 96 (nd + 1) (fun m => lane 24 (4 * m + 2) z) +
      packed 96 (nd + 1) (fun m => lane 24 (4 * m + 3) z) = packed 96 (nd + 1) sv := by
    simp only [pack_add]; rfl
  have hdl_w : packed 96 (nd + 1) (fun m => lane 24 (4 * m + 1) z) +
      2 * packed 96 (nd + 1) (fun m => lane 24 (4 * m + 2) z) +
      3 * packed 96 (nd + 1) (fun m => lane 24 (4 * m + 3) z) = packed 96 (nd + 1) dl := by
    simp only [Nat.mul_comm 2, Nat.mul_comm 3, pack_scale, pack_add]; apply same_pack; intro m _; simp only [dl]; ring
  rw [hsv_w, hdl_w]
  unfold winParts at hwp; simp only [bindN_eq] at hwp
  have hc_w := congrArg Prod.fst hwp
  have ho_w := congrArg (fun x => x.2.1) hwp
  have hs_w := congrArg (fun x => x.2.2) hwp
  have hAdd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  have hShl : ∀ a b : ℕ, Nat.shiftLeft a b = a <<< b := fun _ _ => rfl
  simp only [hAdd, hShl] at hc_w ho_w hs_w
  rw [hc_w, ho_w, hs_w, hfast, Nat.cast_sub hle_sub]
  push_cast; ring

def stride4PhaseLet (r st nd d o s e n raw : ℕ) : ℕ :=
  O08DStride4Fast.stride4Let st nd d (o - r) s (e + r) n raw

private theorem lowC0Let_shift {o e r n cutN raw : ℕ} (hr : r ≤ o) :
    O08DStride4Fast.lowC0Let (o - r) (e + r) n cutN raw = O08DStride4Fast.lowC0Let o e n cutN raw := by
  unfold O08DStride4Fast.lowC0Let
  rw [show o - r + (e + r) = o + e by omega]

def coordStepPhaseG (r st nd d orig l1 l2 l3 l4 l5 l6 l7 biasLo biasHi b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7 : ℕ) : ℕ × ℕ :=
  bindN (md (24 * l1) (Nat.add z1 b1)) fun u1 =>
  bindN (stride4PhaseLet r st nd d (1 * orig) 1 0 l1 u1) fun rL1 =>
  bindN (stride4PhaseLet r st nd d (1 * orig) 0 1 l1 u1) fun rU1 =>
  bindN (md (24 * l2) (Nat.add z2 b2)) fun u2 =>
  bindN (stride4PhaseLet r st nd d (2 * orig) 2 0 l2 u2) fun rL2 =>
  bindN (stride4PhaseLet r st nd d (2 * orig) 0 2 l2 u2) fun rU2 =>
  bindN (md (24 * l3) (Nat.add z3 b3)) fun u3 =>
  bindN (stride4PhaseLet r st nd d (3 * orig) 3 0 l3 u3) fun rL3 =>
  bindN (stride4PhaseLet r st nd d (3 * orig) 0 3 l3 u3) fun rU3 =>
  bindN (md (24 * l4) (Nat.add z4 b4)) fun u4 =>
  bindN (stride4PhaseLet r st nd d (4 * orig) 4 0 l4 u4) fun rL4 =>
  bindN (stride4PhaseLet r st nd d (4 * orig) 0 4 l4 u4) fun rU4 =>
  bindN (md (24 * l5) (Nat.add z5 b5)) fun u5 =>
  bindN (stride4PhaseLet r st nd d (5 * orig) 5 0 l5 u5) fun rL5 =>
  bindN (stride4PhaseLet r st nd d (5 * orig) 0 5 l5 u5) fun rU5 =>
  bindN (md (24 * l6) (Nat.add z6 b6)) fun u6 =>
  bindN (stride4PhaseLet r st nd d (6 * orig) 6 0 l6 u6) fun rL6 =>
  bindN (stride4PhaseLet r st nd d (6 * orig) 0 6 l6 u6) fun rU6 =>
  bindN (md (24 * l7) (Nat.add z7 b7)) fun u7 =>
  bindN (stride4PhaseLet r st nd d (7 * orig) 7 0 l7 u7) fun rL7 =>
  bindN (stride4PhaseLet r st nd d (7 * orig) 0 7 l7 u7) fun rU7 =>
  combineNode nd biasLo biasHi rL1 rU1 rL2 rU2 rL3 rU3 rL4 rU4 rL5 rU5 rL6 rU6 rL7 rU7

def coordStepG (st nd d orig l1 l2 l3 l4 l5 l6 l7 biasLo biasHi b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7 : ℕ) : ℕ × ℕ :=
  coordStepPhaseG 0 st nd d orig l1 l2 l3 l4 l5 l6 l7 biasLo biasHi b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7

private theorem packed_of_md (n x : ℕ) :
    md (24 * n) x = packed 24 n (fun t => lane 24 t (md (24 * n) x)) ∧
    Fits 24 n (fun t => lane 24 t (md (24 * n) x)) := by
  have hlt : md (24 * n) x < 2 ^ (24 * n) := by
    unfold md; change x &&& ((1 <<< (24 * n)) - 1) < _
    rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hfit : Fits 24 n (fun t => lane 24 t (md (24 * n) x)) := fun t _ => Nat.mod_lt _ (by decide)
  refine ⟨extWord (by decide) (by rwa [← pow_mul]) hfit (fun i _ => rfl), hfit⟩

private theorem combineNode_cast_M {nd M96 : ℕ} (hM96 : M96 = 2 ^ (96 * nd))
    (biasLo biasHi L1 U1 L2 U2 L3 U3 L4 U4 L5 U5 L6 U6 L7 U7 : ℕ) :
    let p := combineNode nd biasLo biasHi L1 U1 L2 U2 L3 U3 L4 U4 L5 U5 L6 U6 L7 U7
    ((p.1 : ℕ) : ZMod M96) =
      420 * L1 - 210 * U2 + 140 * L3 - 105 * U4 + 84 * L5 - 70 * U6 + 60 * L7 - biasLo ∧
    ((p.2 : ℕ) : ZMod M96) =
      420 * U1 - 210 * L2 + 140 * U3 - 105 * L4 + 84 * U5 - 70 * L6 + 60 * U7 - biasHi := by
  subst hM96; exact combineNode_cast nd biasLo biasHi L1 U1 L2 U2 L3 U3 L4 U4 L5 U5 L6 U6 L7 U7

private theorem shl58_zmod (nd M96 : ℕ) :
    ((Nat.shiftLeft (packed 96 nd (fun i => i)) 58 : ℕ) : ZMod M96) =
      4 * (2 ^ 56 : ZMod M96) * ((packed 96 nd (fun i => i) : ℕ) : ZMod M96) := by
  change ((packed 96 nd (fun i => i) <<< 58 : ℕ) : ZMod M96) = _
  rw [Nat.shiftLeft_eq]; push_cast; ring

set_option maxHeartbeats 800000 in
theorem finishLeafWinG_extract_cast
    {r st nd d orig l1 l2 l3 l4 l5 l6 l7 L M96 biasLo biasHi mLow winMask m96 ones96 ramp96 : ℕ}
    {fMasks : List ℕ}
    (hr : r ≤ orig)
    (hM96 : M96 = 2 ^ (96 * nd))
    (hmLow : mLow = O08DW96.mask96 L 24)
    (hwinMask : winMask = Nat.sub (Nat.shiftLeft 1 (Nat.mul 24 (4 * (nd + 1) + 8))) 1)
    (hm96 : m96 = O08DW96.mask96 (nd + 1) 24)
    (hones96 : ones96 = ones 96 nd)
    (hfMasks : fMasks = fastMasksAux 96 d 1)
    (hramp96 : ramp96 = fastApply ones96 fMasks 0)
    (hnd_302 : nd ≤ 610000) (hd_le : nd ≤ 2 ^ d)
    (hLcap : L ≤ 6250001) (hb0_ge : 7 ≤ 4 * st)
    (hl1_1 : min l1 ((4 * st + r) - (1 * orig + 1)) = l1)
    (hl1_0 : min l1 ((4 * st + r) - (1 * orig + 0)) = l1)
    (hL4_1 : min l1 ((4 * st + r) - (1 * orig + 1)) ≤ 4 * L) (hcL1 : min l1 ((4 * st + r) - (1 * orig + 1)) ≤ 25000000) (hcU1 : min l1 ((4 * st + r) - 1 * orig) ≤ 25000000)
    (hL4_2 : min l2 ((4 * st + r) - (2 * orig + 2)) ≤ 4 * L) (hcL2 : min l2 ((4 * st + r) - (2 * orig + 2)) ≤ 25000000) (hcU2 : min l2 ((4 * st + r) - 2 * orig) ≤ 25000000)
    (hL4_3 : min l3 ((4 * st + r) - (3 * orig + 3)) ≤ 4 * L) (hcL3 : min l3 ((4 * st + r) - (3 * orig + 3)) ≤ 25000000) (hcU3 : min l3 ((4 * st + r) - 3 * orig) ≤ 25000000)
    (hL4_4 : min l4 ((4 * st + r) - (4 * orig + 4)) ≤ 4 * L) (hcL4 : min l4 ((4 * st + r) - (4 * orig + 4)) ≤ 25000000) (hcU4 : min l4 ((4 * st + r) - 4 * orig) ≤ 25000000)
    (hL4_5 : min l5 ((4 * st + r) - (5 * orig + 5)) ≤ 4 * L) (hcL5 : min l5 ((4 * st + r) - (5 * orig + 5)) ≤ 25000000) (hcU5 : min l5 ((4 * st + r) - 5 * orig) ≤ 25000000)
    (hL4_6 : min l6 ((4 * st + r) - (6 * orig + 6)) ≤ 4 * L) (hcL6 : min l6 ((4 * st + r) - (6 * orig + 6)) ≤ 25000000) (hcU6 : min l6 ((4 * st + r) - 6 * orig) ≤ 25000000)
    (hL4_7 : min l7 ((4 * st + r) - (7 * orig + 7)) ≤ 4 * L) (hcL7 : min l7 ((4 * st + r) - (7 * orig + 7)) ≤ 25000000) (hcU7 : min l7 ((4 * st + r) - 7 * orig) ≤ 25000000)
    (hne2L : min l2 ((4 * st + r) - (2 * orig + 2)) ≠ l2) (hne2U : min l2 ((4 * st + r) - (2 * orig + 0)) ≠ l2)
    (hne3L : min l3 ((4 * st + r) - (3 * orig + 3)) ≠ l3) (hne3U : min l3 ((4 * st + r) - (3 * orig + 0)) ≠ l3)
    (hne4L : min l4 ((4 * st + r) - (4 * orig + 4)) ≠ l4) (hne4U : min l4 ((4 * st + r) - (4 * orig + 0)) ≠ l4)
    (hne5L : min l5 ((4 * st + r) - (5 * orig + 5)) ≠ l5) (hne5U : min l5 ((4 * st + r) - (5 * orig + 0)) ≠ l5)
    (hne6L : min l6 ((4 * st + r) - (6 * orig + 6)) ≠ l6) (hne6U : min l6 ((4 * st + r) - (6 * orig + 0)) ≠ l6)
    (hne7L : min l7 ((4 * st + r) - (7 * orig + 7)) ≠ l7) (hne7U : min l7 ((4 * st + r) - (7 * orig + 0)) ≠ l7)
    (b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7 : ℕ) :
    let p := finishLeafWinG nd (4 * st + r) orig l2 l3 l4 l5 l6 l7 biasLo biasHi m96 ones96 ramp96 fMasks
      (extractLeafWinG (4 * st + r) orig l1 l2 l3 l4 l5 l6 l7 mLow winMask b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7)
    let q := coordStepPhaseG r st nd d orig l1 l2 l3 l4 l5 l6 l7 biasLo biasHi b1 b2 b3 b4 b5 b6 b7 z1 z2 z3 z4 z5 z6 z7
    ((p.1 : ℕ) : ZMod M96) = ((q.1 : ℕ) : ZMod M96) ∧
    ((p.2 : ℕ) : ZMod M96) = ((q.2 : ℕ) : ZMod M96) := by
  subst hmLow; subst hwinMask; subst hm96; subst hones96; subst hfMasks; subst hramp96
  set mLow := O08DW96.mask96 L 24
  set winMask := Nat.sub (Nat.shiftLeft 1 (Nat.mul 24 (4 * (nd + 1) + 8))) 1
  set m96 := O08DW96.mask96 (nd + 1) 24
  set ones96 := ones 96 nd
  set fMasks := fastMasksAux 96 d 1
  set ramp96 := fastApply ones96 fMasks 0
  intro p q
  have hnd_le : nd + 1 ≤ 7000000 := by omega
  set b0 := 4 * st + r
  set u1 := md (24 * l1) (Nat.add z1 b1)
  set u2 := md (24 * l2) (Nat.add z2 b2)
  set u3 := md (24 * l3) (Nat.add z3 b3)
  set u4 := md (24 * l4) (Nat.add z4 b4)
  set u5 := md (24 * l5) (Nat.add z5 b5)
  set u6 := md (24 * l6) (Nat.add z6 b6)
  set u7 := md (24 * l7) (Nat.add z7 b7)
  have hu1 := packed_of_md l1 (Nat.add z1 b1)
  have hu2 := packed_of_md l2 (Nat.add z2 b2)
  have hu3 := packed_of_md l3 (Nat.add z3 b3)
  have hu4 := packed_of_md l4 (Nat.add z4 b4)
  have hu5 := packed_of_md l5 (Nat.add z5 b5)
  have hu6 := packed_of_md l6 (Nat.add z6 b6)
  have hu7 := packed_of_md l7 (Nat.add z7 b7)
  have hlp : ∀ (k lk : ℕ) (u : ℕ) (f : ℕ → ℕ), u = packed 24 lk f → Fits 24 lk f →
      min lk (b0 - (k * orig + k)) ≤ 4 * L →
      min lk (b0 - (k * orig + k)) ≤ 25000000 →
      min lk (b0 - k * orig) ≤ 25000000 →
      lowPair mLow (k * orig) k lk b0 u =
        (O08DStride4Fast.lowC0Let (k * orig) 0 lk (min lk (b0 - (k * orig + k))) u,
         O08DStride4Fast.lowC0Let (k * orig) k lk (min lk (b0 - (k * orig + 0))) u) := by
    intro k lk u f huf hfit hL4 hcL hcU
    rw [huf, lowPair_eq hL4 hLcap f hfit,
        O08DStride4Fast.lowC0Let_eq (Nat.min_le_left _ _) hcL f hfit,
        O08DStride4Fast.lowC0Let_eq (Nat.min_le_left _ _) (by simpa only [Nat.add_zero] using hcU) f hfit]
    apply Prod.ext
    · dsimp only; apply sum_congr rfl; intro t _; rw [Nat.add_zero]
    · dsimp only; rw [Nat.add_zero]
  have hlp1 := hlp 1 l1 u1 _ hu1.1 hu1.2 hL4_1 hcL1 hcU1
  have hlp2 := hlp 2 l2 u2 _ hu2.1 hu2.2 hL4_2 hcL2 hcU2
  have hlp3 := hlp 3 l3 u3 _ hu3.1 hu3.2 hL4_3 hcL3 hcU3
  have hlp4 := hlp 4 l4 u4 _ hu4.1 hu4.2 hL4_4 hcL4 hcU4
  have hlp5 := hlp 5 l5 u5 _ hu5.1 hu5.2 hL4_5 hcL5 hcU5
  have hlp6 := hlp 6 l6 u6 _ hu6.1 hu6.2 hL4_6 hcL6 hcU6
  have hlp7 := hlp 7 l7 u7 _ hu7.1 hu7.2 hL4_7 hcL7 hcU7
  have hst1L : ((stride4PhaseLet r st nd d (1 * orig) 1 0 l1 u1 : ℕ) : ZMod M96) =
      ((O08DStride4Fast.lowC0Let (1 * orig) 0 l1 (min l1 (b0 - (1 * orig + 1))) u1 * ones 96 nd : ℕ) : ZMod M96) := by
    unfold stride4PhaseLet O08DStride4Fast.stride4Let; simp only [bindN_eq]
    have hsub : 4 * st - (1 * orig - r + 1) = b0 - (1 * orig + 1) := by dsimp only [b0]; omega
    rw [hsub, ite_eq_left hl1_1, Nat.xor_zero, lowC0Let_shift (by omega)]
  have hst1U : ((stride4PhaseLet r st nd d (1 * orig) 0 1 l1 u1 : ℕ) : ZMod M96) =
      ((O08DStride4Fast.lowC0Let (1 * orig) 1 l1 (min l1 (b0 - (1 * orig + 0))) u1 * ones 96 nd : ℕ) : ZMod M96) := by
    unfold stride4PhaseLet O08DStride4Fast.stride4Let; simp only [bindN_eq]
    have hsub : 4 * st - (1 * orig - r + 0) = b0 - (1 * orig + 0) := by dsimp only [b0]; omega
    rw [hsub, ite_eq_left hl1_0, Nat.xor_zero, lowC0Let_shift (by omega)]
  have hstW : ∀ (k lk s e : ℕ) (u : ℕ), 1 ≤ k → s ≤ 7 → min lk (b0 - (k * orig + s)) ≠ lk →
      ((stride4PhaseLet r st nd d (k * orig) s e lk u : ℕ) : ZMod M96) =
        ((O08DStride4Fast.lowC0Let (k * orig) e lk (min lk (b0 - (k * orig + s))) u * ones 96 nd : ℕ) : ZMod M96) +
        ((O08DStride4Fast.stride4Win nd d ((k * orig + s) - b0) (b0 - s + e) (u >>> (24 * min lk (b0 - (k * orig + s)))) : ℕ) : ZMod M96) := by
    intro k lk s e u hk1 hs7 hne
    unfold stride4PhaseLet O08DStride4Fast.stride4Let; simp only [bindN_eq]
    have hro : r ≤ k * orig := hr.trans (Nat.le_mul_of_pos_left orig hk1)
    have hsub1 : 4 * st - (k * orig - r + s) = b0 - (k * orig + s) := by dsimp only [b0]; omega
    have hsub2 : (k * orig - r + s) - 4 * st = (k * orig + s) - b0 := by dsimp only [b0]; omega
    have hsub3 : 4 * st - s + (e + r) = b0 - s + e := by dsimp only [b0]; omega
    rw [hsub1, hsub2, hsub3, ite_eq_right hne, Nat.xor_zero, lowC0Let_shift hro]; push_cast; rfl
  let zOf (u k lk s : ℕ) : ℕ := (u >>> (24 * min lk (b0 - (k * orig + s)))) <<< (24 * ((k * orig + s) - b0))
  let F0 (u k lk s : ℕ) : ℕ → ℕ := fun m => lane 24 (4 * m) (zOf u k lk s)
  let SV (u k lk s : ℕ) : ℕ → ℕ := fun m => lane 24 (4 * m) (zOf u k lk s) + lane 24 (4 * m + 1) (zOf u k lk s) + lane 24 (4 * m + 2) (zOf u k lk s) + lane 24 (4 * m + 3) (zOf u k lk s)
  let DL (u k lk s : ℕ) : ℕ → ℕ := fun m => lane 24 (4 * m + 1) (zOf u k lk s) + 2 * lane 24 (4 * m + 2) (zOf u k lk s) + 3 * lane 24 (4 * m + 3) (zOf u k lk s)
  let Pf (u k lk s : ℕ) : ℕ → ℕ := fun m => ∑ j ∈ range (m + 1), SV u k lk s j
  let Cf (u k lk s : ℕ) : ℕ → ℕ := fun i => (if i = 0 then 0 else Pf u k lk s (i - 1)) + F0 u k lk s i
  let Of (u k lk s : ℕ) : ℕ → ℕ := fun i => if i = 0 then 0 else ∑ j ∈ range i, DL u k lk s j
  let Sf (u k lk s : ℕ) : ℕ → ℕ := fun i => if i = 0 then 0 else ∑ j ∈ range i, Pf u k lk s j
  have hF0_lt : ∀ u k lk s m, F0 u k lk s m < 2 ^ 24 := fun _ _ _ _ _ => Nat.mod_lt _ (by decide)
  have hSV_lt : ∀ u k lk s m, SV u k lk s m < 4 * 2 ^ 24 := fun u k lk s m => by
    have a : lane 24 (4 * m) (zOf u k lk s) < 2 ^ 24 := Nat.mod_lt _ (by decide)
    have b : lane 24 (4 * m + 1) (zOf u k lk s) < 2 ^ 24 := Nat.mod_lt _ (by decide)
    have c : lane 24 (4 * m + 2) (zOf u k lk s) < 2 ^ 24 := Nat.mod_lt _ (by decide)
    have e : lane 24 (4 * m + 3) (zOf u k lk s) < 2 ^ 24 := Nat.mod_lt _ (by decide)
    dsimp only [SV]; linarith only [a, b, c, e]
  have hDL_lt : ∀ u k lk s m, DL u k lk s m < 6 * 2 ^ 24 := fun u k lk s m => by
    have b : lane 24 (4 * m + 1) (zOf u k lk s) < 2 ^ 24 := Nat.mod_lt _ (by decide)
    have c : lane 24 (4 * m + 2) (zOf u k lk s) < 2 ^ 24 := Nat.mod_lt _ (by decide)
    have e : lane 24 (4 * m + 3) (zOf u k lk s) < 2 ^ 24 := Nat.mod_lt _ (by decide)
    dsimp only [DL]; linarith only [b, c, e]
  have hunpL : ∀ k lk u, unpackWin m96 ((k * orig + k) - b0) 0 (sliceWin winMask b0 (k * orig) k lk u) =
      (packed 96 (nd + 1) (F0 u k lk k), packed 96 (nd + 1) (SV u k lk k), packed 96 (nd + 1) (DL u k lk k)) := fun k lk u => by
    have h := unpackWin_eq_packed (nd := nd) (offHi := (k * orig + k) - b0) (cutL := min lk (b0 - (k * orig + k))) (shR := 0) (by decide) u
    simpa only [sliceWin, Nat.add_zero] using h
  have hunpU : ∀ k lk u, k ≤ 7 →
      unpackWin m96 ((k * orig + 0) - b0)
        (min lk (b0 - (k * orig + 0)) - min lk (b0 - (k * orig + k)))
        (sliceWin winMask b0 (k * orig) k lk u) =
      (packed 96 (nd + 1) (F0 u k lk 0), packed 96 (nd + 1) (SV u k lk 0), packed 96 (nd + 1) (DL u k lk 0)) := fun k lk u hk7 => by
    have hle : min lk (b0 - (k * orig + k)) ≤ min lk (b0 - (k * orig + 0)) := by omega
    have hsh : min lk (b0 - (k * orig + 0)) - min lk (b0 - (k * orig + k)) ≤ 7 := by omega
    have h := unpackWin_eq_packed (nd := nd) (offHi := (k * orig + 0) - b0) (cutL := min lk (b0 - (k * orig + k)))
      (shR := min lk (b0 - (k * orig + 0)) - min lk (b0 - (k * orig + k))) hsh u
    simpa only [sliceWin, Nat.add_sub_of_le hle] using h
  dsimp only [p, q]
  unfold finishLeafWinG extractLeafWinG coordStepPhaseG
  simp only [bindN_eq, bindP_eq, bindT3_eq]
  have hcomm : ∀ a b : ℕ, Nat.add a b = Nat.add b a := Nat.add_comm
  rw [hcomm b1 z1, hcomm b2 z2, hcomm b3 z3, hcomm b4 z4, hcomm b5 z5, hcomm b6 z6, hcomm b7 z7]
  rw [hlp1, hlp2, hlp3, hlp4, hlp5, hlp6, hlp7]
  rw [hunpL 2 l2 u2, hunpU 2 l2 u2 (by decide),
      hunpL 3 l3 u3, hunpU 3 l3 u3 (by decide),
      hunpL 4 l4 u4, hunpU 4 l4 u4 (by decide),
      hunpL 5 l5 u5, hunpU 5 l5 u5 (by decide),
      hunpL 6 l6 u6, hunpU 6 l6 u6 (by decide),
      hunpL 7 l7 u7, hunpU 7 l7 u7 (by decide)]
  have hlin3 : ∀ (w1 w2 w3 : ℕ) (a1 a2 a3 : ℕ → ℕ),
      w1 * packed 96 (nd + 1) a1 + w2 * packed 96 (nd + 1) a2 + w3 * packed 96 (nd + 1) a3 =
        packed 96 (nd + 1) (fun m => w1 * a1 m + w2 * a2 m + w3 * a3 m) := fun w1 w2 w3 a1 a2 a3 => by
    simp only [Nat.mul_comm w1, Nat.mul_comm w2, Nat.mul_comm w3, pack_scale, pack_add]
  have hlin6 : ∀ (a1 a2 a3 a4 a5 a6 : ℕ → ℕ),
      packed 96 (nd + 1) a1 + packed 96 (nd + 1) a2 + packed 96 (nd + 1) a3 +
      packed 96 (nd + 1) a4 + packed 96 (nd + 1) a5 + packed 96 (nd + 1) a6 =
        packed 96 (nd + 1) (fun m => a1 m + a2 m + a3 m + a4 m + a5 m + a6 m) := fun _ _ _ _ _ _ => by
    simp only [pack_add]
  have hwp_comb : ∀ (w1 w2 w3 : ℕ) (hw : w1 + w2 + w3 ≤ 400)
      (ua ka la sa ub kb lb sb uc kc lc sc : ℕ),
      winParts nd
        (w1 * packed 96 (nd + 1) (F0 ua ka la sa) + w2 * packed 96 (nd + 1) (F0 ub kb lb sb) + w3 * packed 96 (nd + 1) (F0 uc kc lc sc))
        (w1 * packed 96 (nd + 1) (SV ua ka la sa) + w2 * packed 96 (nd + 1) (SV ub kb lb sb) + w3 * packed 96 (nd + 1) (SV uc kc lc sc))
        (w1 * packed 96 (nd + 1) (DL ua ka la sa) + w2 * packed 96 (nd + 1) (DL ub kb lb sb) + w3 * packed 96 (nd + 1) (DL uc kc lc sc)) =
      (packed 96 nd (fun i => w1 * Cf ua ka la sa i + w2 * Cf ub kb lb sb i + w3 * Cf uc kc lc sc i),
       packed 96 nd (fun i => w1 * Of ua ka la sa i + w2 * Of ub kb lb sb i + w3 * Of uc kc lc sc i),
       packed 96 nd (fun i => w1 * Sf ua ka la sa i + w2 * Sf ub kb lb sb i + w3 * Sf uc kc lc sc i)) := by
    intro w1 w2 w3 hw ua ka la sa ub kb lb sb uc kc lc sc
    rw [hlin3, hlin3, hlin3]
    rw [winParts_eq hnd_le _ _ _
      (fun m _ => by
        have h1 := hF0_lt ua ka la sa m; have h2 := hF0_lt ub kb lb sb m; have h3 := hF0_lt uc kc lc sc m
        have hle : w1 * F0 ua ka la sa m + w2 * F0 ub kb lb sb m + w3 * F0 uc kc lc sc m ≤ (w1 + w2 + w3) * 2 ^ 24 :=
          (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left w1 h1.le) (Nat.mul_le_mul_left w2 h2.le)) (Nat.mul_le_mul_left w3 h3.le)).trans_eq (by ring)
        exact hle.trans_lt ((Nat.mul_le_mul_right _ hw).trans_lt (by decide : 400 * 2 ^ 24 < 2 ^ 35)))
      (fun m _ => by
        have h1 := hSV_lt ua ka la sa m; have h2 := hSV_lt ub kb lb sb m; have h3 := hSV_lt uc kc lc sc m
        have hle : w1 * SV ua ka la sa m + w2 * SV ub kb lb sb m + w3 * SV uc kc lc sc m ≤ (w1 + w2 + w3) * (4 * 2 ^ 24) :=
          (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left w1 h1.le) (Nat.mul_le_mul_left w2 h2.le)) (Nat.mul_le_mul_left w3 h3.le)).trans_eq (by ring)
        exact hle.trans_lt ((Nat.mul_le_mul_right _ hw).trans_lt (by decide : 400 * (4 * 2 ^ 24) < 2 ^ 37)))
      (fun m _ => by
        have h1 := hDL_lt ua ka la sa m; have h2 := hDL_lt ub kb lb sb m; have h3 := hDL_lt uc kc lc sc m
        have hle : w1 * DL ua ka la sa m + w2 * DL ub kb lb sb m + w3 * DL uc kc lc sc m ≤ (w1 + w2 + w3) * (6 * 2 ^ 24) :=
          (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left w1 h1.le) (Nat.mul_le_mul_left w2 h2.le)) (Nat.mul_le_mul_left w3 h3.le)).trans_eq (by ring)
        exact hle.trans_lt ((Nat.mul_le_mul_right _ hw).trans_lt (by decide : 400 * (6 * 2 ^ 24) < 2 ^ 38)))]
    refine Prod.ext (same_pack fun i _ => ?_) (Prod.ext (same_pack fun i _ => ?_) (same_pack fun i _ => ?_))
    · dsimp only [Cf, Pf]
      by_cases h0 : i = 0
      · simp [h0]
      · simp only [h0, ite_false, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    · dsimp only [Of]
      by_cases h0 : i = 0
      · simp [h0]
      · simp only [h0, ite_false, Finset.sum_add_distrib, ← Finset.mul_sum]
    · dsimp only [Sf, Pf]
      by_cases h0 : i = 0
      · simp [h0]
      · simp only [h0, ite_false, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcEx_comb : ∀ (u1' k1' l1' s1' u2' k2' l2' s2' u3' k3' l3' s3' u4' k4' l4' s4' u5' k5' l5' s5' u6' k6' l6' s6' : ℕ),
      O08DStride4.cut 0 nd
        (Nat.add (Nat.shiftLeft (O08DStride4Fast.prefixLet (nd + 1)
          (packed 96 (nd + 1) (SV u1' k1' l1' s1') + packed 96 (nd + 1) (SV u2' k2' l2' s2') + packed 96 (nd + 1) (SV u3' k3' l3' s3') +
           packed 96 (nd + 1) (SV u4' k4' l4' s4') + packed 96 (nd + 1) (SV u5' k5' l5' s5') + packed 96 (nd + 1) (SV u6' k6' l6' s6'))) 96)
          (packed 96 (nd + 1) (F0 u1' k1' l1' s1') + packed 96 (nd + 1) (F0 u2' k2' l2' s2') + packed 96 (nd + 1) (F0 u3' k3' l3' s3') +
           packed 96 (nd + 1) (F0 u4' k4' l4' s4') + packed 96 (nd + 1) (F0 u5' k5' l5' s5') + packed 96 (nd + 1) (F0 u6' k6' l6' s6'))) =
      packed 96 nd (fun i => Cf u1' k1' l1' s1' i + Cf u2' k2' l2' s2' i + Cf u3' k3' l3' s3' i + Cf u4' k4' l4' s4' i + Cf u5' k5' l5' s5' i + Cf u6' k6' l6' s6' i) := by
    intro u1' k1' l1' s1' u2' k2' l2' s2' u3' k3' l3' s3' u4' k4' l4' s4' u5' k5' l5' s5' u6' k6' l6' s6'
    rw [hlin6, hlin6]
    have hwp := winParts_eq hnd_le
      (fun m => F0 u1' k1' l1' s1' m + F0 u2' k2' l2' s2' m + F0 u3' k3' l3' s3' m + F0 u4' k4' l4' s4' m + F0 u5' k5' l5' s5' m + F0 u6' k6' l6' s6' m)
      (fun m => SV u1' k1' l1' s1' m + SV u2' k2' l2' s2' m + SV u3' k3' l3' s3' m + SV u4' k4' l4' s4' m + SV u5' k5' l5' s5' m + SV u6' k6' l6' s6' m)
      (fun _ => 0)
      (fun m _ => by
        have h1 := hF0_lt u1' k1' l1' s1' m; have h2 := hF0_lt u2' k2' l2' s2' m; have h3 := hF0_lt u3' k3' l3' s3' m
        have h4 := hF0_lt u4' k4' l4' s4' m; have h5 := hF0_lt u5' k5' l5' s5' m; have h6 := hF0_lt u6' k6' l6' s6' m
        linarith only [h1, h2, h3, h4, h5, h6])
      (fun m _ => by
        have h1 := hSV_lt u1' k1' l1' s1' m; have h2 := hSV_lt u2' k2' l2' s2' m; have h3 := hSV_lt u3' k3' l3' s3' m
        have h4 := hSV_lt u4' k4' l4' s4' m; have h5 := hSV_lt u5' k5' l5' s5' m; have h6 := hSV_lt u6' k6' l6' s6' m
        linarith only [h1, h2, h3, h4, h5, h6])
      (fun _ _ => by decide)
    unfold winParts at hwp; simp only [bindN_eq] at hwp
    have hfst := congrArg Prod.fst hwp
    dsimp only at hfst
    rw [hfst]
    apply same_pack; intro i _
    dsimp only [Cf, Pf]
    by_cases h0 : i = 0
    · simp [h0]
    · simp only [h0, ite_false, Finset.sum_add_distrib]; ring
  rw [hwp_comb 140 84 60 (by decide), hwp_comb 210 105 70 (by decide),
      hwp_comb 140 84 60 (by decide), hwp_comb 210 105 70 (by decide),
      hcEx_comb, hcEx_comb]
  dsimp only
  have hCf_lt : ∀ u k lk s i, i < nd → Cf u k lk s i < 2 ^ 46 := fun u k lk s i hi => by
    dsimp only [Cf, Pf]
    have hf := hF0_lt u k lk s i
    by_cases h0 : i = 0
    · subst h0; simp only [ite_true, Nat.zero_add]; exact hf.trans (by decide : 2 ^ 24 < 2 ^ 46)
    · simp only [h0, ite_false, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
      have hP : ∑ j ∈ range i, SV u k lk s j ≤ i * (4 * 2 ^ 24) := by
        calc ∑ j ∈ range i, SV u k lk s j ≤ ∑ _j ∈ range i, 4 * 2 ^ 24 := Finset.sum_le_sum fun j _ => (hSV_lt u k lk s j).le
          _ = i * (4 * 2 ^ 24) := by simp
      have hi_le : i ≤ 610000 := by omega
      exact (Nat.add_lt_add_of_le_of_lt (hP.trans (Nat.mul_le_mul_right _ hi_le)) hf).trans (by decide : 610000 * (4 * 2 ^ 24) + 2 ^ 24 < 2 ^ 46)
  have hramp : ramp96 = packed 96 nd (fun i => i) := by
    dsimp only [ramp96, ones96, fMasks]
    rw [fastApply_eq, O08DStride4Fast.fastLet_eq 96 _ d (by decide), O08DIndexed.fast_eq d 96 _ (by decide),
        ones_eq 96 nd (by decide)]
    simpa only [mul_one] using O08DIndexed.weighted_length d 96 nd (by decide) hd_le (fun _ => 1)
      (fun _ _ => (by decide : 1 < 2 ^ 96))
  have hfl_diff : ∀ (cp cn : ℕ → ℕ), (∀ i < nd, cp i < 2 ^ 55) → (∀ i < nd, cn i < 2 ^ 55) →
      fastApply ((packed 96 nd cp + Nat.shiftLeft ones96 56) - packed 96 nd cn) fMasks 0 =
        packed 96 nd (fun i => i * (cp i + 2 ^ 56 - cn i)) := by
    intro cp cn hcp hcn
    have hB56 : Nat.shiftLeft ones96 56 = packed 96 nd (fun _ => 2 ^ 56) := by
      dsimp only [ones96]; change ones 96 nd <<< 56 = _
      rw [Nat.shiftLeft_eq, ones_eq 96 nd (by decide), pack_scale]; simp
    rw [hB56, pack_add, pack_sub _ _ _ _ (fun i hi => by have := hcn i hi; omega),
        fastApply_eq, O08DStride4Fast.fastLet_eq 96 _ d (by decide), O08DIndexed.fast_eq d 96 _ (by decide)]
    exact O08DIndexed.weighted_length d 96 nd (by decide) hd_le _ (fun i hi => by
      have h1 := hcp i hi
      have hbd : cp i + 2 ^ 56 - cn i < 2 ^ 55 + 2 ^ 56 := (Nat.sub_le _ _).trans_lt (Nat.add_lt_add_right h1 _)
      exact hbd.trans (by decide : 2 ^ 55 + 2 ^ 56 < 2 ^ 96))
  have hflLo := hfl_diff
    (fun i => 140 * Cf u3 3 l3 3 i + 84 * Cf u5 5 l5 5 i + 60 * Cf u7 7 l7 7 i)
    (fun i => 210 * Cf u2 2 l2 0 i + 105 * Cf u4 4 l4 0 i + 70 * Cf u6 6 l6 0 i)
    (fun i hi => by have h1 := hCf_lt u3 3 l3 3 i hi; have h2 := hCf_lt u5 5 l5 5 i hi; have h3 := hCf_lt u7 7 l7 7 i hi; linarith only [h1, h2, h3])
    (fun i hi => by have h1 := hCf_lt u2 2 l2 0 i hi; have h2 := hCf_lt u4 4 l4 0 i hi; have h3 := hCf_lt u6 6 l6 0 i hi; linarith only [h1, h2, h3])
  have hflHi := hfl_diff
    (fun i => 140 * Cf u3 3 l3 0 i + 84 * Cf u5 5 l5 0 i + 60 * Cf u7 7 l7 0 i)
    (fun i => 210 * Cf u2 2 l2 2 i + 105 * Cf u4 4 l4 4 i + 70 * Cf u6 6 l6 6 i)
    (fun i hi => by have h1 := hCf_lt u3 3 l3 0 i hi; have h2 := hCf_lt u5 5 l5 0 i hi; have h3 := hCf_lt u7 7 l7 0 i hi; linarith only [h1, h2, h3])
    (fun i hi => by have h1 := hCf_lt u2 2 l2 2 i hi; have h2 := hCf_lt u4 4 l4 4 i hi; have h3 := hCf_lt u6 6 l6 6 i hi; linarith only [h1, h2, h3])
  rw [hflLo, hflHi, hramp]
  have hcast_fl : ∀ (cp cn : ℕ → ℕ), (∀ i < nd, cn i ≤ cp i + 2 ^ 56) →
      ((packed 96 nd (fun i => i * (cp i + 2 ^ 56 - cn i)) : ℕ) : ZMod M96) =
        ((packed 96 nd (fun i => i * cp i) : ℕ) : ZMod M96) +
        (2 ^ 56 : ZMod M96) * ((packed 96 nd (fun i => i) : ℕ) : ZMod M96) -
        ((packed 96 nd (fun i => i * cn i) : ℕ) : ZMod M96) := by
    intro cp cn hle
    have hnat : packed 96 nd (fun i => i * (cp i + 2 ^ 56 - cn i)) + packed 96 nd (fun i => i * cn i) =
        packed 96 nd (fun i => i * cp i) + packed 96 nd (fun i => i) * 2 ^ 56 := by
      rw [pack_scale, pack_add, pack_add]
      apply same_pack; intro i hi
      have := hle i hi
      calc i * (cp i + 2 ^ 56 - cn i) + i * cn i = i * ((cp i + 2 ^ 56 - cn i) + cn i) := by ring
        _ = i * (cp i + 2 ^ 56) := by rw [Nat.sub_add_cancel this]
        _ = i * cp i + i * 2 ^ 56 := by ring
    have hz := congrArg (fun x : ℕ => (x : ZMod M96)) hnat
    push_cast at hz
    linear_combination hz
  have hflLoZ := hcast_fl
    (fun i => 140 * Cf u3 3 l3 3 i + 84 * Cf u5 5 l5 5 i + 60 * Cf u7 7 l7 7 i)
    (fun i => 210 * Cf u2 2 l2 0 i + 105 * Cf u4 4 l4 0 i + 70 * Cf u6 6 l6 0 i)
    (fun i hi => by have h1 := hCf_lt u2 2 l2 0 i hi; have h2 := hCf_lt u4 4 l4 0 i hi; have h3 := hCf_lt u6 6 l6 0 i hi; linarith only [h1, h2, h3])
  have hflHiZ := hcast_fl
    (fun i => 140 * Cf u3 3 l3 0 i + 84 * Cf u5 5 l5 0 i + 60 * Cf u7 7 l7 0 i)
    (fun i => 210 * Cf u2 2 l2 2 i + 105 * Cf u4 4 l4 4 i + 70 * Cf u6 6 l6 6 i)
    (fun i hi => by have h1 := hCf_lt u2 2 l2 2 i hi; have h2 := hCf_lt u4 4 l4 4 i hi; have h3 := hCf_lt u6 6 l6 6 i hi; linarith only [h1, h2, h3])
  have hlin3_z : ∀ (w1 w2 w3 : ℕ) (f1 f2 f3 : ℕ → ℕ),
      ((packed 96 nd (fun i => w1 * f1 i + w2 * f2 i + w3 * f3 i) : ℕ) : ZMod M96) =
        (w1 : ZMod M96) * ((packed 96 nd f1 : ℕ) : ZMod M96) +
        (w2 : ZMod M96) * ((packed 96 nd f2 : ℕ) : ZMod M96) +
        (w3 : ZMod M96) * ((packed 96 nd f3 : ℕ) : ZMod M96) := fun w1 w2 w3 f1 f2 f3 => by
    have h : packed 96 nd (fun i => w1 * f1 i + w2 * f2 i + w3 * f3 i) =
        w1 * packed 96 nd f1 + w2 * packed 96 nd f2 + w3 * packed 96 nd f3 := by
      simp only [Nat.mul_comm w1, Nat.mul_comm w2, Nat.mul_comm w3, pack_scale, pack_add]
    rw [h]; push_cast; ring
  have hlin3i_z : ∀ (w1 w2 w3 : ℕ) (f1 f2 f3 : ℕ → ℕ),
      ((packed 96 nd (fun i => i * (w1 * f1 i + w2 * f2 i + w3 * f3 i)) : ℕ) : ZMod M96) =
        (w1 : ZMod M96) * ((packed 96 nd (fun i => i * f1 i) : ℕ) : ZMod M96) +
        (w2 : ZMod M96) * ((packed 96 nd (fun i => i * f2 i) : ℕ) : ZMod M96) +
        (w3 : ZMod M96) * ((packed 96 nd (fun i => i * f3 i) : ℕ) : ZMod M96) := fun w1 w2 w3 f1 f2 f3 => by
    have h : packed 96 nd (fun i => i * (w1 * f1 i + w2 * f2 i + w3 * f3 i)) =
        w1 * packed 96 nd (fun i => i * f1 i) + w2 * packed 96 nd (fun i => i * f2 i) + w3 * packed 96 nd (fun i => i * f3 i) := by
      simp only [Nat.mul_comm w1, Nat.mul_comm w2, Nat.mul_comm w3, pack_scale, pack_add]
      apply same_pack; intro i _; ring
    rw [h]; push_cast; ring
  have hlin6_z : ∀ (f1 f2 f3 f4 f5 f6 : ℕ → ℕ),
      ((packed 96 nd (fun i => f1 i + f2 i + f3 i + f4 i + f5 i + f6 i) : ℕ) : ZMod M96) =
        ((packed 96 nd f1 : ℕ) : ZMod M96) + ((packed 96 nd f2 : ℕ) : ZMod M96) +
        ((packed 96 nd f3 : ℕ) : ZMod M96) + ((packed 96 nd f4 : ℕ) : ZMod M96) +
        ((packed 96 nd f5 : ℕ) : ZMod M96) + ((packed 96 nd f6 : ℕ) : ZMod M96) := fun f1 f2 f3 f4 f5 f6 => by
    have h : packed 96 nd (fun i => f1 i + f2 i + f3 i + f4 i + f5 i + f6 i) =
        packed 96 nd f1 + packed 96 nd f2 + packed 96 nd f3 + packed 96 nd f4 + packed 96 nd f5 + packed 96 nd f6 := by
      simp only [pack_add]
    rw [h]; push_cast; ring
  have hcomb_q := combineNode_cast_M hM96 biasLo biasHi
    (stride4PhaseLet r st nd d (1 * orig) 1 0 l1 u1)
    (stride4PhaseLet r st nd d (1 * orig) 0 1 l1 u1)
    (stride4PhaseLet r st nd d (2 * orig) 2 0 l2 u2)
    (stride4PhaseLet r st nd d (2 * orig) 0 2 l2 u2)
    (stride4PhaseLet r st nd d (3 * orig) 3 0 l3 u3)
    (stride4PhaseLet r st nd d (3 * orig) 0 3 l3 u3)
    (stride4PhaseLet r st nd d (4 * orig) 4 0 l4 u4)
    (stride4PhaseLet r st nd d (4 * orig) 0 4 l4 u4)
    (stride4PhaseLet r st nd d (5 * orig) 5 0 l5 u5)
    (stride4PhaseLet r st nd d (5 * orig) 0 5 l5 u5)
    (stride4PhaseLet r st nd d (6 * orig) 6 0 l6 u6)
    (stride4PhaseLet r st nd d (6 * orig) 0 6 l6 u6)
    (stride4PhaseLet r st nd d (7 * orig) 7 0 l7 u7)
    (stride4PhaseLet r st nd d (7 * orig) 0 7 l7 u7)
  have hst2L := hstW 2 l2 2 0 u2 (by decide) (by decide) hne2L
  have hst2U := hstW 2 l2 0 2 u2 (by decide) (by decide) hne2U
  have hst3L := hstW 3 l3 3 0 u3 (by decide) (by decide) hne3L
  have hst3U := hstW 3 l3 0 3 u3 (by decide) (by decide) hne3U
  have hst4L := hstW 4 l4 4 0 u4 (by decide) (by decide) hne4L
  have hst4U := hstW 4 l4 0 4 u4 (by decide) (by decide) hne4U
  have hst5L := hstW 5 l5 5 0 u5 (by decide) (by decide) hne5L
  have hst5U := hstW 5 l5 0 5 u5 (by decide) (by decide) hne5U
  have hst6L := hstW 6 l6 6 0 u6 (by decide) (by decide) hne6L
  have hst6U := hstW 6 l6 0 6 u6 (by decide) (by decide) hne6U
  have hst7L := hstW 7 l7 7 0 u7 (by decide) (by decide) hne7L
  have hst7U := hstW 7 l7 0 7 u7 (by decide) (by decide) hne7U
  have hw2L := stride4Win_cast (M96 := M96) hnd_le hd_le (offHi := (2 * orig + 2) - b0) (coeffE := b0 - 2 + 0) (u2 >>> (24 * min l2 (b0 - (2 * orig + 2))))
  have hw2U := stride4Win_cast (M96 := M96) hnd_le hd_le (offHi := (2 * orig + 0) - b0) (coeffE := b0 - 0 + 2) (u2 >>> (24 * min l2 (b0 - (2 * orig + 0))))
  have hw3L := stride4Win_cast (M96 := M96) hnd_le hd_le (offHi := (3 * orig + 3) - b0) (coeffE := b0 - 3 + 0) (u3 >>> (24 * min l3 (b0 - (3 * orig + 3))))
  have hw3U := stride4Win_cast (M96 := M96) hnd_le hd_le (offHi := (3 * orig + 0) - b0) (coeffE := b0 - 0 + 3) (u3 >>> (24 * min l3 (b0 - (3 * orig + 0))))
  have hw4L := stride4Win_cast (M96 := M96) hnd_le hd_le (offHi := (4 * orig + 4) - b0) (coeffE := b0 - 4 + 0) (u4 >>> (24 * min l4 (b0 - (4 * orig + 4))))
  have hw4U := stride4Win_cast (M96 := M96) hnd_le hd_le (offHi := (4 * orig + 0) - b0) (coeffE := b0 - 0 + 4) (u4 >>> (24 * min l4 (b0 - (4 * orig + 0))))
  have hw5L := stride4Win_cast (M96 := M96) hnd_le hd_le (offHi := (5 * orig + 5) - b0) (coeffE := b0 - 5 + 0) (u5 >>> (24 * min l5 (b0 - (5 * orig + 5))))
  have hw5U := stride4Win_cast (M96 := M96) hnd_le hd_le (offHi := (5 * orig + 0) - b0) (coeffE := b0 - 0 + 5) (u5 >>> (24 * min l5 (b0 - (5 * orig + 0))))
  have hw6L := stride4Win_cast (M96 := M96) hnd_le hd_le (offHi := (6 * orig + 6) - b0) (coeffE := b0 - 6 + 0) (u6 >>> (24 * min l6 (b0 - (6 * orig + 6))))
  have hw6U := stride4Win_cast (M96 := M96) hnd_le hd_le (offHi := (6 * orig + 0) - b0) (coeffE := b0 - 0 + 6) (u6 >>> (24 * min l6 (b0 - (6 * orig + 0))))
  have hw7L := stride4Win_cast (M96 := M96) hnd_le hd_le (offHi := (7 * orig + 7) - b0) (coeffE := b0 - 7 + 0) (u7 >>> (24 * min l7 (b0 - (7 * orig + 7))))
  have hw7U := stride4Win_cast (M96 := M96) hnd_le hd_le (offHi := (7 * orig + 0) - b0) (coeffE := b0 - 0 + 7) (u7 >>> (24 * min l7 (b0 - (7 * orig + 0))))
  have hcsub : ∀ k ≤ 7, ((b0 - k : ℕ) : ZMod M96) = (b0 : ZMod M96) - (k : ZMod M96) := fun k hk => by
    rw [Nat.cast_sub (hk.trans (hb0_ge.trans (Nat.le_add_right _ r)))]
  have hb0z : ((b0 - 0 : ℕ) : ZMod M96) = (b0 : ZMod M96) := by
    rw [Nat.sub_zero]
  have hb0_cast : (b0 : ZMod M96) = 4 * (st : ZMod M96) + (r : ZMod M96) := by
    dsimp only [b0]; push_cast; rfl
  have hM96_dvd : M96 ∣ 2 ^ (96 * nd) := hM96.dvd
  constructor
  · rw [hcomb_q.1, hst1L, hst2U, hst3L, hst4U, hst5L, hst6U, hst7L, hw2U, hw3L, hw4U, hw5L, hw6U, hw7L]
    rw [md_cast hM96_dvd, sb_cast hM96_dvd, sb_cast hM96_dvd]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero]
    dsimp only [ones96]
    rw [hflLoZ, shl58_zmod nd M96,
      hlin3_z 140 84 60 (Cf u3 3 l3 3) (Cf u5 5 l5 5) (Cf u7 7 l7 7),
      hlin3_z 210 105 70 (Cf u2 2 l2 0) (Cf u4 4 l4 0) (Cf u6 6 l6 0),
      hlin3_z 140 84 60 (Of u3 3 l3 3) (Of u5 5 l5 5) (Of u7 7 l7 7),
      hlin3_z 210 105 70 (Of u2 2 l2 0) (Of u4 4 l4 0) (Of u6 6 l6 0),
      hlin3_z 140 84 60 (Sf u3 3 l3 3) (Sf u5 5 l5 5) (Sf u7 7 l7 7),
      hlin3_z 210 105 70 (Sf u2 2 l2 0) (Sf u4 4 l4 0) (Sf u6 6 l6 0),
      hlin3i_z 140 84 60 (Cf u3 3 l3 3) (Cf u5 5 l5 5) (Cf u7 7 l7 7),
      hlin3i_z 210 105 70 (Cf u2 2 l2 0) (Cf u4 4 l4 0) (Cf u6 6 l6 0),
      hlin6_z (Cf u3 3 l3 3) (Cf u5 5 l5 5) (Cf u7 7 l7 7) (Cf u2 2 l2 0) (Cf u4 4 l4 0) (Cf u6 6 l6 0),
      hcsub 3 (by decide), hcsub 5 (by decide), hcsub 7 (by decide), hb0z, hb0_cast]
    ring
  · rw [hcomb_q.2, hst1U, hst2L, hst3U, hst4L, hst5U, hst6L, hst7U, hw2L, hw3U, hw4L, hw5U, hw6L, hw7U]
    rw [md_cast hM96_dvd, sb_cast hM96_dvd, sb_cast hM96_dvd]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero]
    dsimp only [ones96]
    rw [hflHiZ, shl58_zmod nd M96,
      hlin3_z 140 84 60 (Cf u3 3 l3 0) (Cf u5 5 l5 0) (Cf u7 7 l7 0),
      hlin3_z 210 105 70 (Cf u2 2 l2 2) (Cf u4 4 l4 4) (Cf u6 6 l6 6),
      hlin3_z 140 84 60 (Of u3 3 l3 0) (Of u5 5 l5 0) (Of u7 7 l7 0),
      hlin3_z 210 105 70 (Of u2 2 l2 2) (Of u4 4 l4 4) (Of u6 6 l6 6),
      hlin3_z 140 84 60 (Sf u3 3 l3 0) (Sf u5 5 l5 0) (Sf u7 7 l7 0),
      hlin3_z 210 105 70 (Sf u2 2 l2 2) (Sf u4 4 l4 4) (Sf u6 6 l6 6),
      hlin3i_z 140 84 60 (Cf u3 3 l3 0) (Cf u5 5 l5 0) (Cf u7 7 l7 0),
      hlin3i_z 210 105 70 (Cf u2 2 l2 2) (Cf u4 4 l4 4) (Cf u6 6 l6 6),
      hlin6_z (Cf u3 3 l3 0) (Cf u5 5 l5 0) (Cf u7 7 l7 0) (Cf u2 2 l2 2) (Cf u4 4 l4 4) (Cf u6 6 l6 6),
      hcsub 2 (by decide), hcsub 4 (by decide), hcsub 6 (by decide), hb0z, hb0_cast]
    ring


def bindLW {α : Type} (w : LeafWin) (k : LeafWin → α) : α :=
  match w with
  | ⟨a, b, c, d, w2, w3, w4, w5, w6, w7⟩ =>
    bindN a fun a => bindN b fun b => bindN c fun c => bindN d fun d =>
    bindN w2 fun w2 => bindN w3 fun w3 => bindN w4 fun w4 => bindN w5 fun w5 =>
    bindN w6 fun w6 => bindN w7 fun w7 => k ⟨a, b, c, d, w2, w3, w4, w5, w6, w7⟩

theorem bindLW_eq {α : Type} (w : LeafWin) (k : LeafWin → α) : bindLW w k = k w := by
  cases w; unfold bindLW; simp only [bindN_eq]

def getP : List (ℕ × ℕ) → ℕ → ℕ × ℕ
  | [], _ => (0, 0)
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getP xs n

theorem sum_sgn_sp {S : Type} [CommRing S] {n : ℕ} (u : ℕ → S) (f : ℕ → ℤ)
    (pos neg : List ℕ)
    (hf : ∀ c : Fin n, f c.val = (if c.val ∈ pos then 1 else if c.val ∈ neg then -1 else 0) := by decide)
    (hp : pos.Nodup := by decide) (hn : neg.Nodup := by decide)
    (hd : ∀ x ∈ pos, x ∉ neg := by decide)
    (hpb : ∀ x ∈ pos, x < n := by decide) (hnb : ∀ x ∈ neg, x < n := by decide) :
    ∑ c ∈ range n, (f c : S) * u c = (pos.map u).sum - (neg.map u).sum := by
  have h1 : ∑ c ∈ range n, (f c : S) * u c =
      ∑ c ∈ range n, ((if c ∈ pos then u c else 0) - (if c ∈ neg then u c else 0)) := by
    apply Finset.sum_congr rfl; intro c hc
    have hfc := hf ⟨c, mem_range.mp hc⟩
    dsimp only at hfc; rw [hfc]
    by_cases hcp : c ∈ pos
    · have hcn : c ∉ neg := hd c hcp
      simp [hcp, hcn]
    · by_cases hcn : c ∈ neg
      · simp [hcp, hcn]
      · simp [hcp, hcn]
  rw [h1, Finset.sum_sub_distrib]
  have hsum (L : List ℕ) (hnd : L.Nodup) (hb : ∀ x ∈ L, x < n) :
      ∑ c ∈ range n, (if c ∈ L then u c else 0) = (L.map u).sum := by
    induction L with
    | nil => simp
    | cons a as ih =>
      rw [List.nodup_cons] at hnd
      have ha : a < n := hb a (List.mem_cons_self ..)
      have hstep : ∑ c ∈ range n, (if c ∈ a :: as then u c else 0) =
          u a + ∑ c ∈ range n, (if c ∈ as then u c else 0) := by
        rw [← Finset.add_sum_erase _ _ (mem_range.mpr ha)]
        simp only [List.mem_cons_self, ite_true]
        congr 1
        rw [← Finset.add_sum_erase (range n) (fun c => if c ∈ as then u c else 0) (mem_range.mpr ha)]
        simp only [hnd.1, ite_false, zero_add]
        apply Finset.sum_congr rfl; intro c hc
        have hne : c ≠ a := (Finset.mem_erase.mp hc).1
        simp [List.mem_cons, hne]
      rw [hstep, ih hnd.2 (fun x hx => hb x (List.mem_cons_of_mem _ hx)), List.map_cons, List.sum_cons]
  rw [hsum pos hp hpb, hsum neg hn hnb]

def getLane (W i x : ℕ) : ℕ := md W (Nat.shiftRight x (Nat.mul W i))

theorem getLane_eq_lane (W i x : ℕ) : getLane W i x = lane W i x := by
  unfold getLane lane; exact md_eq W (x >>> (W * i))

def packPairs (W : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: ps => Nat.add (md W p.1) (Nat.shiftLeft (Nat.add (md W p.2) (Nat.shiftLeft (packPairs W ps) W)) W)

theorem packPairs_lane (W : ℕ) : ∀ (L : List (ℕ × ℕ)) (i : ℕ), i < L.length →
    lane W (2 * i) (packPairs W L) = md W (getP L i).1 ∧
    lane W (2 * i + 1) (packPairs W L) = md W (getP L i).2
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | p :: ps, 0, _ => by
    have h1 : packPairs W (p :: ps) = md W p.1 + (md W p.2 + packPairs W ps * 2 ^ W) * 2 ^ W := by
      show Nat.add (md W p.1) (Nat.shiftLeft (Nat.add (md W p.2) (Nat.shiftLeft (packPairs W ps) W)) W) = _
      change md W p.1 + ((md W p.2 + (packPairs W ps <<< W)) <<< W) = _
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    have hlt1 : md W p.1 < 2 ^ W := by rw [md_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have hlt2 : md W p.2 < 2 ^ W := by rw [md_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    constructor
    · rw [h1]; unfold lane; simp only [Nat.mul_zero, Nat.shiftRight_zero]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt1]; rfl
    · rw [h1]; unfold lane; simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.shiftRight_eq_div_pow]
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos W), Nat.div_eq_of_lt hlt1, Nat.zero_add,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt2]; rfl
  | p :: ps, i + 1, hi => by
    have h1 : packPairs W (p :: ps) = md W p.1 + (md W p.2 + packPairs W ps * 2 ^ W) * 2 ^ W := by
      show Nat.add (md W p.1) (Nat.shiftLeft (Nat.add (md W p.2) (Nat.shiftLeft (packPairs W ps) W)) W) = _
      change md W p.1 + ((md W p.2 + (packPairs W ps <<< W)) <<< W) = _
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    have hlt1 : md W p.1 < 2 ^ W := by rw [md_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have hlt2 : md W p.2 < 2 ^ W := by rw [md_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have hshift : ∀ k, lane W (k + 2) (packPairs W (p :: ps)) = lane W k (packPairs W ps) := fun k => by
      rw [h1]; unfold lane; simp only [Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ (W * (k + 2)) = 2 ^ W * (2 ^ W * 2 ^ (W * k)) := by
        rw [Nat.mul_add, pow_add, show W * 2 = W + W by omega, pow_add]; ring
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos W), Nat.div_eq_of_lt hlt1, Nat.zero_add,
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos W), Nat.div_eq_of_lt hlt2, Nat.zero_add]
    have ih := packPairs_lane W ps i (Nat.lt_of_succ_lt_succ hi)
    rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega, show 2 * (i + 1) = 2 * i + 2 by omega, hshift, hshift]
    exact ih

theorem blkP_cast {W M x : ℕ} {L : List (ℕ × ℕ)} {i : ℕ}
    (hM : M = 2 ^ W) (hx : x = packPairs W L)
    (hi : i < L.length := by simp only [List.length_cons, List.length_nil]; decide) :
    ((getLane W (2 * i) x : ℕ) : ZMod M) = (((getP L i).1 : ℕ) : ZMod M) ∧
    ((getLane W (2 * i + 1) x : ℕ) : ZMod M) = (((getP L i).2 : ℕ) : ZMod M) := by
  have h := packPairs_lane W L i hi
  rw [← getLane_eq_lane, ← getLane_eq_lane, ← hx] at h
  exact ⟨(congrArg (fun z : ℕ => (z : ZMod M)) h.1).trans (md_cast hM.dvd _),
         (congrArg (fun z : ℕ => (z : ZMod M)) h.2).trans (md_cast hM.dvd _)⟩

theorem chain7_ex {X α : Type} {Y : ℕ → Type} [∀ M, CommRing (Y M)]
    (o : ℕ → Ops X) (c : ∀ M, X → Y M) (n : ℕ → ℕ) (hn : Dec7 n)
    (hgood : ∀ N M, M ∣ 2 ^ N → Good (o N) (c M)) (t1 : X)
    {M1 M2 M3 M4 M5 M6 M7 : ℕ}
    (h1 : M1 = 2 ^ n 1) (h2 : M2 = 2 ^ n 2) (h3 : M3 = 2 ^ n 3)
    (h4 : M4 = 2 ^ n 4) (h5 : M5 = 2 ^ n 5) (h6 : M6 = 2 ^ n 6) (h7 : M7 = 2 ^ n 7)
    (k : X → X → X → X → X → X → X → α) :
    ∃ v1 v2 v3 v4 v5 v6 v7 : X,
      c M1 v1 = c M1 t1 ^ 1 ∧ c M2 v2 = c M2 t1 ^ 2 ∧ c M3 v3 = c M3 t1 ^ 3 ∧
      c M4 v4 = c M4 t1 ^ 4 ∧ c M5 v5 = c M5 t1 ^ 5 ∧ c M6 v6 = c M6 t1 ^ 6 ∧
      c M7 v7 = c M7 t1 ^ 7 ∧
      chain7 o n t1 k = k v1 v2 v3 v4 v5 v6 v7 := by
  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7
  have hcast := chain7_cast o c n hn hgood t1
  have heval := chain7_eval o n t1 k (fun N _ y f => (hgood N (2 ^ N) dvd_rfl).bind y f)
  exact ⟨_, _, _, _, _, _, _, hcast.1, hcast.2.1, hcast.2.2.1, hcast.2.2.2.1,
    hcast.2.2.2.2.1, hcast.2.2.2.2.2.1, hcast.2.2.2.2.2.2, heval⟩

theorem pow_dvd_pow_of_eq {M a b : ℕ} (hM : M = 2 ^ a) (hab : a ≤ b) : M ∣ 2 ^ b := by
  subst hM; exact Nat.pow_dvd_pow 2 hab

theorem prod_fst_pow {A B : Type} [CommRing A] [CommRing B] (p : A × B) (n : ℕ) : (p ^ n).1 = p.1 ^ n := by
  induction n with | zero => rfl | succ n ih => simp [pow_succ, ih]

theorem prod_snd_pow {A B : Type} [CommRing A] [CommRing B] (p : A × B) (n : ℕ) : (p ^ n).2 = p.2 ^ n := by
  induction n with | zero => rfl | succ n ih => simp [pow_succ, ih]

theorem qi_snd_fst_pow {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (x : Qi (A × B × C)) (n : ℕ) :
    (⟨(x ^ n).re.2.1, (x ^ n).im.2.1⟩ : Qi B) = (⟨x.re.2.1, x.im.2.1⟩ : Qi B) ^ n := by
  induction n with
  | zero => ext <;> rfl
  | succ n ih => rw [pow_succ, pow_succ, ← ih]; ext <;> rfl

theorem qi_snd_snd_pow {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (x : Qi (A × B × C)) (n : ℕ) :
    (⟨(x ^ n).re.2.2, (x ^ n).im.2.2⟩ : Qi C) = (⟨x.re.2.2, x.im.2.2⟩ : Qi C) ^ n := by
  induction n with
  | zero => ext <;> rfl
  | succ n ih => rw [pow_succ, pow_succ, ← ih]; ext <;> rfl

theorem cyc8_fst_pow {A B : Type} [CommRing A] [CommRing B] (x : Cyc8 (A × B)) (n : ℕ) :
    (⟨(x ^ n).c0.1, (x ^ n).c1.1, (x ^ n).c2.1, (x ^ n).c3.1⟩ : Cyc8 A) = (⟨x.c0.1, x.c1.1, x.c2.1, x.c3.1⟩ : Cyc8 A) ^ n := by
  induction n with
  | zero => apply Cyc8.ext <;> rfl
  | succ n ih => rw [pow_succ, pow_succ, ← ih]; apply Cyc8.ext <;> rfl

theorem cyc8_snd_pow {A B : Type} [CommRing A] [CommRing B] (x : Cyc8 (A × B)) (n : ℕ) :
    (⟨(x ^ n).c0.2, (x ^ n).c1.2, (x ^ n).c2.2, (x ^ n).c3.2⟩ : Cyc8 B) = (⟨x.c0.2, x.c1.2, x.c2.2, x.c3.2⟩ : Cyc8 B) ^ n := by
  induction n with
  | zero => apply Cyc8.ext <;> rfl
  | succ n ih => rw [pow_succ, pow_succ, ← ih]; apply Cyc8.ext <;> rfl

theorem unbias_M {nd M96 x : ℕ} {f : ℕ → ℤ}
    (hM96 : M96 = 2 ^ (96 * nd))
    (hf : ∀ k < nd, |f k| < (2 ^ 86 : ℤ))
    (hx : ((x : ℕ) : ZMod M96) = ∑ i ∈ range nd, (f i : ZMod M96) * ((2 ^ 96 : ℕ) : ZMod M96) ^ i) :
    md (96 * nd) (Nat.add x (ones 96 nd * 2 ^ 86)) = packed 96 nd (fun k => (f k + (2 ^ 86 : ℤ)).toNat) := by
  subst hM96; exact unbias_eq (by decide) (by decide) hf hx

/-! ### Generic Discrete-Convexity Affine Block Checker (`chkBlkG` / `chkChunkG`) -/

def fastEdgeG (ancF t0F : ℕ → ℕ) (j : ℕ) : ℕ :=
  O08DEdgeTable.ceilProd (ancF (j >>> 8)) (t0F (j &&& 255))

theorem fastEdgeG_eq {ancF t0F : ℕ → ℕ} {j : ℕ} :
    fastEdgeG ancF t0F j =
    O08DEdgeTable.ceilProd (ancF (j / 256)) (t0F (j % 256)) := by
  unfold fastEdgeG
  rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod j 8]

def chkSingleG (scale shMul dj start k0 : ℕ)
    (c1 c4c1p c3 c420fp c420sfp c2E dE DB86 D : ℕ)
    (b0 b1 b2 b3 b4 : ℕ) (reg0 reg1 reg2 reg3 : RegN) (ancF t0F : ℕ → ℕ)
    (aL dL negL aH dH negH r : ℕ) : Bool :=
  let k := Nat.add k0 r
  let jL := Nat.mul dj (Nat.add start k)
  let jU := Nat.add jL dj
  bindN (fastEdgeG ancF t0F jL) fun l =>
  bindN (fastEdgeG ancF t0F jU) fun u =>
  if !(Nat.ble b0 l && Nat.blt l b4 && Nat.ble b0 u && Nat.blt u b4) then false else
  let w := if Nat.ble (10 ^ 10) l then l else 10 ^ 10
  let v := if Nat.ble u (10 ^ 11) then u else 10 ^ 11
  bindN (sqrtInit w) fun sq =>
  if !(Nat.ble (Nat.mul sq sq) w && Nat.blt w (Nat.mul (Nat.add sq 1) (Nat.add sq 1))) then false else
  let rL := pickReg4 b1 b2 b3 reg0 reg1 reg2 reg3 l
  let rU := pickReg4 b1 b2 b3 reg0 reg1 reg2 reg3 u
  let jS := Nat.mul shMul (Nat.div jL scale)
  let jUS := Nat.mul shMul (Nat.div jU scale)
  let cLo := Nat.add (Nat.mul l (Nat.mul (Nat.sub jS R0) rL.il)) rL.oHiNeg
  let cHi := Nat.add (Nat.mul u (Nat.mul (Nat.sub (Nat.add jUS 1) R0) rU.iu)) rU.oLoNeg
  let linL := if Nat.beq negL 0 then Nat.add aL (Nat.mul dL r) else Nat.sub aL (Nat.mul dL r)
  let linH := if Nat.beq negH 0 then Nat.add aH (Nat.mul dH r) else Nat.sub aH (Nat.mul dH r)
  okLoFast c1 c4c1p c3 c420fp c420sfp c2E dE DB86 D shMul v sq cLo rL.nz rL.sumLogNz jL linL &&
  okHiFast c1 c4c1p c3 c420fp c420sfp c2E dE DB86 D shMul w sq cHi rU.nz rU.sumLogNz jU linH

def chkSubAffineG (scale shMul dj dr djS Q2 start k0 : ℕ)
    (c1 c4c1p c3 c420fp c420sfp c2E dE DB86 D : ℕ)
    (b0 b1 b2 b3 b4 : ℕ) (reg0 reg1 reg2 reg3 : RegN) (ancF t0F : ℕ → ℕ)
    (aL dL_lin negL aH dH_lin negH r0 W : ℕ) : Bool :=
  if Nat.beq W 0 then false else
  let jL0 := Nat.mul dj (Nat.add start (Nat.add k0 r0))
  let jU0 := Nat.add jL0 dj
  let djStep := Nat.mul dj dr
  let span := Nat.mul djStep W
  let iaL := jL0 &&& 255
  let iaU := jU0 &&& 255
  if !(Nat.ble (Nat.add iaL span) 255 && Nat.ble (Nat.add iaU span) 255) then false else
  bindN (ancF (jL0 >>> 8)) fun ancL =>
  bindN (ancF (jU0 >>> 8)) fun ancU =>
  bindN (Nat.add (Nat.div (Nat.mul (Nat.mul Q2 span) span) 8) 1) fun ET =>
  bindN (Nat.add ((Nat.mul ancL ET) >>> 224) 1) fun ExL =>
  bindN (Nat.add ((Nat.mul ancU ET) >>> 224) 1) fun ExU =>
  bindN ((Nat.mul ancL (t0F iaL)) >>> 224) fun L0 =>
  bindN ((Nat.mul ancL (t0F (Nat.add iaL span))) >>> 224) fun LW =>
  bindN ((Nat.mul ancU (t0F iaU)) >>> 224) fun U0 =>
  bindN ((Nat.mul ancU (t0F (Nat.add iaU span))) >>> 224) fun UW =>
  if !(Nat.ble ExL L0 && Nat.ble ExL LW && Nat.ble ExU U0 && Nat.ble ExU UW && Nat.ble U0 UW) then false else
  bindN (Nat.sub L0 ExL) fun A =>
  bindN (Nat.sub LW ExL) fun B =>
  bindN (Nat.add U0 2) fun C =>
  bindN (Nat.add UW 2) fun Du =>
  bindN (Nat.sub U0 ExU) fun uMin =>
  if !(Nat.ble A B && Nat.ble C Du && Nat.ble (10 ^ 10) A && Nat.ble Du (10 ^ 11) &&
       Nat.ble b0 A && Nat.blt (Nat.add L0 2) b4 && Nat.blt (Nat.add LW 2) b4 &&
       Nat.ble b0 uMin && Nat.blt Du b4) then false else
  let dL := Nat.div A B0
  let dU := Nat.div uMin B0
  let limL := Nat.mul (Nat.add dL 1) B0
  let limU := Nat.mul (Nat.add dU 1) B0
  if !(Nat.blt (Nat.add L0 2) limL && Nat.blt (Nat.add LW 2) limL && Nat.blt Du limU) then false else
  bindN (sqrtInit A) fun sqA =>
  bindN (sqrtInit B) fun sqB =>
  if !(Nat.ble 1 sqA && Nat.ble 1 sqB && Nat.ble (Nat.mul sqA sqA) A && Nat.ble (Nat.mul sqB sqB) B) then false else
  bindReg (pickReg4 b1 b2 b3 reg0 reg1 reg2 reg3 A) fun rL =>
  bindReg (pickReg4 b1 b2 b3 reg0 reg1 reg2 reg3 uMin) fun rU =>
  let jS0 := Nat.mul shMul (Nat.div jL0 scale)
  let jUS0 := Nat.mul shMul (Nat.div jU0 scale)
  if !(Nat.ble R0 jS0 && Nat.ble R0 (Nat.add jUS0 1)) then false else
  bindN (Nat.mul (Nat.mul (Nat.mul djS (Nat.sub B A)) (Nat.add (Nat.div W 4) 1)) rL.il) fun qp =>
  bindN (Nat.add (Nat.mul A (Nat.mul (Nat.sub jS0 R0) rL.il)) rL.oHiNeg) fun cLo0Raw =>
  bindN (Nat.add (Nat.mul B (Nat.mul (Nat.sub (Nat.add jS0 (Nat.mul djS W)) R0) rL.il)) rL.oHiNeg) fun cLoWRaw =>
  let rW := Nat.add r0 (Nat.mul dr W)
  if !(Nat.ble qp cLo0Raw && Nat.ble qp cLoWRaw &&
       (Nat.beq negL 0 || Nat.ble (Nat.mul dL_lin rW) aL) &&
       (Nat.beq negH 0 || Nat.ble (Nat.mul dH_lin rW) aH)) then false else
  let linL0 := if Nat.beq negL 0 then Nat.add aL (Nat.mul dL_lin r0) else Nat.sub aL (Nat.mul dL_lin r0)
  let linLW := if Nat.beq negL 0 then Nat.add aL (Nat.mul dL_lin rW) else Nat.sub aL (Nat.mul dL_lin rW)
  let linH0 := if Nat.beq negH 0 then Nat.add aH (Nat.mul dH_lin r0) else Nat.sub aH (Nat.mul dH_lin r0)
  let linHW := if Nat.beq negH 0 then Nat.add aH (Nat.mul dH_lin rW) else Nat.sub aH (Nat.mul dH_lin rW)
  let cHi0 := Nat.add (Nat.mul C (Nat.mul (Nat.sub (Nat.add jUS0 1) R0) rU.iu)) rU.oLoNeg
  let cHiW := Nat.add (Nat.mul Du (Nat.mul (Nat.sub (Nat.add (Nat.add jUS0 (Nat.mul djS W)) 1) R0) rU.iu)) rU.oLoNeg
  okLoFast c1 c4c1p c3 c420fp c420sfp c2E dE DB86 D shMul C (Nat.sub sqA 1) (Nat.sub cLo0Raw qp) rL.nz rL.sumLogNz jL0 linL0 &&
  okLoFast c1 c4c1p c3 c420fp c420sfp c2E dE DB86 D shMul Du (Nat.sub sqB 1) (Nat.sub cLoWRaw qp) rL.nz rL.sumLogNz (Nat.add jL0 span) linLW &&
  okHiFast c1 c4c1p c3 c420fp c420sfp c2E dE DB86 D shMul A (Nat.sub sqA 1) cHi0 rU.nz rU.sumLogNz jU0 linH0 &&
  okHiFast c1 c4c1p c3 c420fp c420sfp c2E dE DB86 D shMul B (Nat.sub sqB 1) cHiW rU.nz rU.sumLogNz (Nat.add jU0 span) linHW

def chkSpanG (dj dr Wmax start k0 : ℕ) (fSingle : ℕ → Bool) (fAff : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, r0, cnt =>
    if Nat.beq cnt 0 then true
    else if Nat.beq cnt 1 then fSingle r0
    else
      let jL0 := Nat.mul dj (Nat.add start (Nat.add k0 r0))
      let jU0 := Nat.add jL0 dj
      let djStep := Nat.mul dj dr
      let remL := Nat.add (Nat.div (Nat.sub 255 (jL0 &&& 255)) djStep) 1
      let remU := Nat.add (Nat.div (Nat.sub 255 (jU0 &&& 255)) djStep) 1
      let remT := min (min remL remU) (Nat.add Wmax 1)
      if Nat.blt remT cnt then
        chkSpanG dj dr Wmax start k0 fSingle fAff fuel r0 remT &&
        chkSpanG dj dr Wmax start k0 fSingle fAff fuel (Nat.add r0 (Nat.mul dr remT)) (Nat.sub cnt remT)
      else if fAff r0 (Nat.sub cnt 1) then
        true
      else
        let mid := cnt >>> 1
        chkSpanG dj dr Wmax start k0 fSingle fAff fuel r0 mid &&
        chkSpanG dj dr Wmax start k0 fSingle fAff fuel (Nat.add r0 (Nat.mul dr mid)) (Nat.sub cnt mid)

def chkBlkG (scale shMul dj dr djS Q2 Wmax start linL nLin : ℕ)
    (ancF t0F : ℕ → ℕ)
    (c1 c4c1p c3 c420fp c420sfp c2E dE DB86 D : ℕ)
    (regW loLineW hiLineW b : ℕ) : Bool :=
  if !(blkFit linL nLin loLineW b && blkFit linL nLin hiLineW b) then false else
  let k0 := Nat.mul b linL
  let m := min linL (Nat.sub nLin k0)
  let j0 := Nat.mul dj (Nat.add start k0)
  bindN (fastEdgeG ancF t0F j0) fun l0 =>
  let d0 := Nat.div l0 B0
  if Nat.blt d0 39 || Nat.blt 402 d0 then false else
  let b0 := Nat.mul d0 B0
  let b1 := Nat.mul (Nat.add d0 1) B0
  let b2 := Nat.mul (Nat.add d0 2) B0
  let b3 := Nat.mul (Nat.add d0 3) B0
  let b4 := Nat.mul (Nat.add d0 4) B0
  bindReg (unpackRegFrom regW d0) fun reg0 =>
  bindReg (unpackRegFrom regW (Nat.add d0 1)) fun reg1 =>
  bindReg (unpackRegFrom regW (Nat.add d0 2)) fun reg2 =>
  bindReg (unpackRegFrom regW (Nat.add d0 3)) fun reg3 =>
  bindN (loLineW >>> (Nat.mul 160 b)) fun eL =>
  bindN (eL &&& M96) fun aL =>
  bindN ((eL >>> 96) &&& M63) fun dL =>
  let negL := (eL >>> 159) &&& 1
  bindN (hiLineW >>> (Nat.mul 160 b)) fun eH =>
  bindN (eH &&& M96) fun aH =>
  bindN ((eH >>> 96) &&& M63) fun dH =>
  let negH := (eH >>> 159) &&& 1
  let fSingle := chkSingleG scale shMul dj start k0 c1 c4c1p c3 c420fp c420sfp c2E dE DB86 D b0 b1 b2 b3 b4 reg0 reg1 reg2 reg3 ancF t0F aL dL negL aH dH negH
  let fAff := chkSubAffineG scale shMul dj dr djS Q2 start k0 c1 c4c1p c3 c420fp c420sfp c2E dE DB86 D b0 b1 b2 b3 b4 reg0 reg1 reg2 reg3 ancF t0F aL dL negL aH dH negH
  allRange 4 dr 0 fun p =>
    if Nat.ble m p then true
    else
      let cnt := Nat.div (Nat.add (Nat.sub m p) (Nat.sub dr 1)) dr
      chkSpanG dj dr Wmax start k0 fSingle fAff 128 p cnt

def chkChunkG (scale shMul dj dr djS Q2 Wmax start linL nLin : ℕ)
    (ancF t0F : ℕ → ℕ)
    (d cnt st qMulV cMulV E E0 phi regW loLineW hiLineW : ℕ) : Bool :=
  bindN (Nat.mul FW qMulV) fun fwq =>
  bindN (Nat.mul fwq shMul) fun D =>
  bindN (Nat.mul (420 * scale * R0) fwq) fun c1 =>
  bindN (Nat.mul (4 * c1) phi) fun c4c1p =>
  bindN (Nat.mul (420 * scale * phiWheel) cMulV) fun c3 =>
  bindN (Nat.mul (Nat.mul 420 fwq) phi) fun c420fp =>
  bindN (Nat.mul (Nat.mul (420 * scale) fwq) phi) fun c420sfp =>
  bindN (Nat.mul 2 E) fun c2E =>
  bindN (Nat.sub E E0) fun dE =>
  bindN (Nat.mul D B86) fun DB86 =>
  bindN regW fun rw =>
  bindN loLineW fun loW =>
  bindN hiLineW fun hiW =>
  allRange d cnt st (chkBlkG scale shMul dj dr djS Q2 Wmax start linL nLin ancF t0F c1 c4c1p c3 c420fp c420sfp c2E dE DB86 D rw loW hiW)

abbrev NodeOkAt (scale shMul dj start qMulV cMulV E E0 phi : ℕ) (ancF t0F : ℕ → ℕ)
    (regW aL dL negL aH dH negH k0 r : ℕ) : Prop :=
  let k := k0 + r
  let jL := dj * (start + k)
  let jU := jL + dj
  let l := O08DEdgeTable.ceilProd (ancF (jL / 256)) (t0F (jL % 256))
  let u := O08DEdgeTable.ceilProd (ancF (jU / 256)) (t0F (jU % 256))
  let rL := unpackRegFrom regW (l / B0)
  let rU := unpackRegFrom regW (u / B0)
  let linL := if Nat.beq negL 0 then Nat.add aL (Nat.mul dL r) else Nat.sub aL (Nat.mul dL r)
  let linH := if Nat.beq negH 0 then Nat.add aH (Nat.mul dH r) else Nat.sub aH (Nat.mul dH r)
  39 ≤ l / B0 ∧ l / B0 ≤ 405 ∧ 39 ≤ u / B0 ∧ u / B0 ≤ 405 ∧
  okLoOne scale shMul qMulV cMulV E E0 phi (min u (10 ^ 11)) (Nat.sqrt (max l (10 ^ 10)))
    (Nat.add (Nat.mul l (Nat.mul (Nat.sub (shMul * (jL / scale)) R0) rL.il)) rL.oHiNeg)
    rL.nz rL.sumLogNz jL linL = true ∧
  okHiOne scale shMul qMulV cMulV E E0 phi (max l (10 ^ 10)) (Nat.sqrt (max l (10 ^ 10)))
    (Nat.add (Nat.mul u (Nat.mul (Nat.sub (Nat.add (shMul * (jU / scale)) 1) R0) rU.iu)) rU.oLoNeg)
    rU.nz rU.sumLogNz jU linH = true

private theorem bindReg_elim_top {x : RegN} {f : RegN → Bool} (h : bindReg x f = true) :
    ∃ y, y = x ∧ f y = true :=
  ⟨x, rfl, by rwa [bindReg_eq] at h⟩

private theorem chkSingleG_sound {scale shMul dj start k0 qMulV cMulV E E0 phi regW d0 aL dL negL aH dH negH r : ℕ}
    {ancF t0F : ℕ → ℕ}
    (hd1 : 39 ≤ d0) (hd2 : d0 ≤ 402)
    (hok :
      let fwq := Nat.mul FW qMulV
      let D := Nat.mul fwq shMul
      let c1 := Nat.mul (420 * scale * R0) fwq
      let c4c1p := Nat.mul (4 * c1) phi
      let c3 := Nat.mul (420 * scale * phiWheel) cMulV
      let c420fp := Nat.mul (Nat.mul 420 fwq) phi
      let c420sfp := Nat.mul (Nat.mul (420 * scale) fwq) phi
      chkSingleG scale shMul dj start k0 c1 c4c1p c3 c420fp c420sfp (Nat.mul 2 E) (Nat.sub E E0) (Nat.mul D B86) D
        (Nat.mul d0 B0) (Nat.mul (Nat.add d0 1) B0) (Nat.mul (Nat.add d0 2) B0) (Nat.mul (Nat.add d0 3) B0) (Nat.mul (Nat.add d0 4) B0)
        (unpackRegFrom regW d0) (unpackRegFrom regW (Nat.add d0 1)) (unpackRegFrom regW (Nat.add d0 2)) (unpackRegFrom regW (Nat.add d0 3))
        ancF t0F aL dL negL aH dH negH r = true) :
    NodeOkAt scale shMul dj start qMulV cMulV E E0 phi ancF t0F regW aL dL negL aH dH negH k0 r := by
  dsimp only at hok; unfold chkSingleG at hok
  obtain ⟨l, hl_def, hok⟩ := bindN_elim_top hok
  obtain ⟨u, hu_def, hok⟩ := bindN_elim_top hok
  have hl_eq : l = O08DEdgeTable.ceilProd (ancF (dj * (start + (k0 + r)) / 256)) (t0F (dj * (start + (k0 + r)) % 256)) := by
    rw [hl_def]; exact fastEdgeG_eq
  have hu_eq : u = O08DEdgeTable.ceilProd (ancF ((dj * (start + (k0 + r)) + dj) / 256)) (t0F ((dj * (start + (k0 + r)) + dj) % 256)) := by
    rw [hu_def]; exact fastEdgeG_eq
  obtain ⟨hbd, hok⟩ := if_not_false_elim hok
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hbd
  obtain ⟨⟨⟨hl_lo, hl_hi⟩, hu_lo⟩, hu_hi⟩ := hbd
  obtain ⟨sq, _, hok⟩ := bindN_elim_top hok
  obtain ⟨hsq_chk, hok⟩ := if_not_false_elim hok
  simp only [Bool.and_eq_true] at hsq_chk hok
  have hw_eq : (if Nat.ble (10 ^ 10) l then l else 10 ^ 10) = max l (10 ^ 10) := by
    by_cases h : 10 ^ 10 ≤ l
    · rw [ite_eq_left (Nat.ble_eq.mpr h), max_eq_left h]
    · have hbf : Nat.ble (10 ^ 10) l = false := by cases hc : Nat.ble (10 ^ 10) l; rfl; exact absurd (Nat.ble_eq.mp hc) h
      rw [ite_eq_right (by rw [hbf]; decide), max_eq_right (Nat.le_of_not_ge h)]
  have hv_eq : (if Nat.ble u (10 ^ 11) then u else 10 ^ 11) = min u (10 ^ 11) := by
    by_cases h : u ≤ 10 ^ 11
    · rw [ite_eq_left (Nat.ble_eq.mpr h), min_eq_left h]
    · have hbf : Nat.ble u (10 ^ 11) = false := by cases hc : Nat.ble u (10 ^ 11); rfl; exact absurd (Nat.ble_eq.mp hc) h
      rw [ite_eq_right (by rw [hbf]; decide), min_eq_right (Nat.le_of_not_ge h)]
  have hsq_eq : sq = Nat.sqrt (max l (10 ^ 10)) := by
    rw [← hw_eq]; exact Nat.eq_sqrt.mpr ⟨Nat.ble_eq.mp hsq_chk.1, Nat.blt_eq.mp hsq_chk.2⟩
  obtain ⟨hrL_eq, hdL1, hdL2⟩ := pickReg4_eq (w := regW) hl_lo hl_hi
  obtain ⟨hrU_eq, hdU1, hdU2⟩ := pickReg4_eq (w := regW) hu_lo hu_hi
  have hL1 : okLoOne scale shMul qMulV cMulV E E0 phi (min u (10 ^ 11)) (Nat.sqrt (max l (10 ^ 10)))
      (Nat.add (Nat.mul l (Nat.mul (Nat.sub (shMul * (dj * (start + (k0 + r)) / scale)) R0) (unpackRegFrom regW (l / B0)).il)) (unpackRegFrom regW (l / B0)).oHiNeg)
      (unpackRegFrom regW (l / B0)).nz (unpackRegFrom regW (l / B0)).sumLogNz (dj * (start + (k0 + r)))
      (if Nat.beq negL 0 then Nat.add aL (Nat.mul dL r) else Nat.sub aL (Nat.mul dL r)) = true := by
    rw [← okLoFast_eq, ← hv_eq, ← hsq_eq, ← hrL_eq]; exact hok.1
  have hH1 : okHiOne scale shMul qMulV cMulV E E0 phi (max l (10 ^ 10)) (Nat.sqrt (max l (10 ^ 10)))
      (Nat.add (Nat.mul u (Nat.mul (Nat.sub (Nat.add (shMul * ((dj * (start + (k0 + r)) + dj) / scale)) 1) R0) (unpackRegFrom regW (u / B0)).iu)) (unpackRegFrom regW (u / B0)).oLoNeg)
      (unpackRegFrom regW (u / B0)).nz (unpackRegFrom regW (u / B0)).sumLogNz (dj * (start + (k0 + r)) + dj)
      (if Nat.beq negH 0 then Nat.add aH (Nat.mul dH r) else Nat.sub aH (Nat.mul dH r)) = true := by
    rw [← okHiFast_eq, ← hsq_eq, ← hw_eq, ← hrU_eq]; exact hok.2
  unfold NodeOkAt; dsimp only
  rw [← hl_eq, ← hu_eq]
  exact ⟨by omega, by omega, by omega, by omega, hL1, hH1⟩

private theorem chord_lt_bound {W t a b M : ℕ} (hW : 0 < W) (ht : t ≤ W)
    (ha : a < M) (hb : b < M) : (W - t) * a + t * b < W * M := by
  have h1 : (W - t) * a + t * b < (W - t) * M + t * M := by
    by_cases ht0 : t = 0
    · rw [ht0]; simp only [Nat.sub_zero, Nat.zero_mul, Nat.add_zero]; exact Nat.mul_lt_mul_of_pos_left ha hW
    · exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left (W - t) ha.le) (Nat.mul_lt_mul_of_pos_left hb (Nat.pos_of_ne_zero ht0))
  rwa [← Nat.add_mul, Nat.sub_add_cancel ht] at h1

private theorem chkSubAffineG_sound {scale shMul dj dr djS Q2 start k0 qMulV cMulV E E0 phi regW d0 aL dL_lin negL aH dH_lin negH r0 W : ℕ}
    {ancF t0F : ℕ → ℕ}
    (hscale : 0 < scale) (hdiv_s : scale ∣ dj * dr) (hdjS : djS = shMul * (dj * dr / scale))
    (hdj : 0 < dj) (hdr : 0 < dr) (hd1 : 39 ≤ d0) (hd2 : d0 ≤ 402)
    (ht0_conv : ∀ i < 254, 2 * t0F (i + 1) ≤ t0F i + t0F (i + 2))
    (ht0_quad : ∀ i < 254, t0F i + t0F (i + 2) ≤ 2 * t0F (i + 1) + Q2)
    (hok :
      let fwq := Nat.mul FW qMulV
      let D := Nat.mul fwq shMul
      let c1 := Nat.mul (420 * scale * R0) fwq
      let c4c1p := Nat.mul (4 * c1) phi
      let c3 := Nat.mul (420 * scale * phiWheel) cMulV
      let c420fp := Nat.mul (Nat.mul 420 fwq) phi
      let c420sfp := Nat.mul (Nat.mul (420 * scale) fwq) phi
      chkSubAffineG scale shMul dj dr djS Q2 start k0 c1 c4c1p c3 c420fp c420sfp (Nat.mul 2 E) (Nat.sub E E0) (Nat.mul D B86) D
        (Nat.mul d0 B0) (Nat.mul (Nat.add d0 1) B0) (Nat.mul (Nat.add d0 2) B0) (Nat.mul (Nat.add d0 3) B0) (Nat.mul (Nat.add d0 4) B0)
        (unpackRegFrom regW d0) (unpackRegFrom regW (Nat.add d0 1)) (unpackRegFrom regW (Nat.add d0 2)) (unpackRegFrom regW (Nat.add d0 3))
        ancF t0F aL dL_lin negL aH dH_lin negH r0 W = true) :
    ∀ t ≤ W, NodeOkAt scale shMul dj start qMulV cMulV E E0 phi ancF t0F regW aL dL_lin negL aH dH_lin negH k0 (r0 + dr * t) := by
  dsimp only at hok; unfold chkSubAffineG at hok
  have hWpos : 0 < W := by
    by_contra h0; have hWz : W = 0 := by omega
    subst hWz; simp at hok
  have hWne : Nat.beq W 0 = false := by cases hc : Nat.beq W 0; rfl; exact absurd (Nat.eq_of_beq_eq_true hc) (by omega)
  rw [hWne] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
  set jL0 := Nat.mul dj (Nat.add start (Nat.add k0 r0))
  set jU0 := Nat.add jL0 dj
  set djStep := Nat.mul dj dr
  set span := Nat.mul djStep W
  set iaL := jL0 &&& 255
  set iaU := jU0 &&& 255
  obtain ⟨htile, hok⟩ := if_not_false_elim hok
  simp only [Bool.and_eq_true, Nat.ble_eq] at htile
  have hiaL_eq : iaL = jL0 % 256 := Nat.and_two_pow_sub_one_eq_mod jL0 8
  have hiaU_eq : iaU = jU0 % 256 := Nat.and_two_pow_sub_one_eq_mod jU0 8
  have hiaL_bd : iaL + djStep * W ≤ 255 := htile.1
  have hiaU_bd : iaU + djStep * W ≤ 255 := htile.2
  obtain ⟨ancL, hancL_def, hok⟩ := bindN_elim_top hok
  obtain ⟨ancU, hancU_def, hok⟩ := bindN_elim_top hok
  have hancL_eq : ancL = ancF (jL0 / 256) := by
    rw [hancL_def, Nat.shiftRight_eq_div_pow]
  have hancU_eq : ancU = ancF (jU0 / 256) := by
    rw [hancU_def, Nat.shiftRight_eq_div_pow]
  obtain ⟨ET, hET_def, hok⟩ := bindN_elim_top hok
  obtain ⟨ExL, hExL_def, hok⟩ := bindN_elim_top hok
  obtain ⟨ExU, hExU_def, hok⟩ := bindN_elim_top hok
  obtain ⟨L0, hL0_def, hok⟩ := bindN_elim_top hok
  obtain ⟨LW, hLW_def, hok⟩ := bindN_elim_top hok
  obtain ⟨U0, hU0_def, hok⟩ := bindN_elim_top hok
  obtain ⟨UW, hUW_def, hok⟩ := bindN_elim_top hok
  obtain ⟨hg1, hok⟩ := if_not_false_elim hok
  simp only [Bool.and_eq_true, Nat.ble_eq] at hg1
  obtain ⟨⟨⟨⟨hExL0, hExLW⟩, hExU0⟩, hExUW⟩, hU0W⟩ := hg1
  obtain ⟨A, hA_def, hok⟩ := bindN_elim_top hok
  obtain ⟨B, hB_def, hok⟩ := bindN_elim_top hok
  obtain ⟨C, hC_def, hok⟩ := bindN_elim_top hok
  obtain ⟨Du, hDu_def, hok⟩ := bindN_elim_top hok
  obtain ⟨uMin, huMin_def, hok⟩ := bindN_elim_top hok
  obtain ⟨hg2, hok⟩ := if_not_false_elim hok
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hg2
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hAB, hCD⟩, hA10⟩, hDu11⟩, hb0A⟩, hL0b4⟩, hLWb4⟩, hb0u⟩, hDub4⟩ := hg2
  obtain ⟨hg3, hok⟩ := if_not_false_elim hok
  simp only [Bool.and_eq_true, Nat.blt_eq] at hg3
  obtain ⟨⟨hL0lim, hLWlim⟩, hDulim⟩ := hg3
  obtain ⟨sqA, _, hok⟩ := bindN_elim_top hok
  obtain ⟨sqB, _, hok⟩ := bindN_elim_top hok
  obtain ⟨hg4, hok⟩ := if_not_false_elim hok
  simp only [Bool.and_eq_true, Nat.ble_eq] at hg4
  obtain ⟨⟨⟨hsqA1, hsqB1⟩, hsqA⟩, hsqB⟩ := hg4
  obtain ⟨rL, hrL_def, hok⟩ := bindReg_elim_top hok
  obtain ⟨rU, hrU_def, hok⟩ := bindReg_elim_top hok
  set jS0 := Nat.mul shMul (Nat.div jL0 scale)
  set jUS0 := Nat.mul shMul (Nat.div jU0 scale)
  obtain ⟨hg5, hok⟩ := if_not_false_elim hok
  simp only [Bool.and_eq_true, Nat.ble_eq] at hg5
  obtain ⟨hjS0, hjUS0⟩ := hg5
  obtain ⟨qp, hqp_def, hok⟩ := bindN_elim_top hok
  obtain ⟨cLo0Raw, hcLo0_def, hok⟩ := bindN_elim_top hok
  obtain ⟨cLoWRaw, hcLoW_def, hok⟩ := bindN_elim_top hok
  obtain ⟨hg6, hok⟩ := if_not_false_elim hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hg6 hok
  obtain ⟨⟨⟨hqp0, hqpW⟩, hsubL⟩, hsubH⟩ := hg6
  obtain ⟨⟨⟨hLo0, hLoW⟩, hHi0⟩, hHiW⟩ := hok
  have hsubL' : negL ≠ 0 → dL_lin * (r0 + dr * W) ≤ aL := fun hne => by
    rcases hsubL with hb | hle
    · exact absurd (Nat.eq_of_beq_eq_true hb) hne
    · exact hle
  have hsubH' : negH ≠ 0 → dH_lin * (r0 + dr * W) ≤ aH := fun hne => by
    rcases hsubH with hb | hle
    · exact absurd (Nat.eq_of_beq_eq_true hb) hne
    · exact hle
  have hALt : A < (d0 + 4) * B0 := by rw [hA_def]; change L0 - ExL < (d0 + 4) * B0; change L0 + 2 < (d0 + 4) * B0 at hL0b4; omega
  have huLt : uMin < (d0 + 4) * B0 := by rw [huMin_def]; change U0 - ExU < (d0 + 4) * B0; rw [hC_def, hDu_def] at hCD; change U0 + 2 ≤ UW + 2 at hCD; rw [hDu_def] at hDub4; change UW + 2 < (d0 + 4) * B0 at hDub4; omega
  obtain ⟨hrL_eq', hdL_lo, hdL_hi⟩ := pickReg4_eq (w := regW) hb0A hALt
  obtain ⟨hrU_eq', hdU_lo, hdU_hi⟩ := pickReg4_eq (w := regW) hb0u huLt
  have hrL_eq : rL = unpackRegFrom regW (A / B0) := hrL_def.trans hrL_eq'
  have hrU_eq : rU = unpackRegFrom regW (uMin / B0) := hrU_def.trans hrU_eq'
  have hdStep_pos : 0 < djStep := Nat.mul_pos hdj hdr
  have hExL_eq : ExL = ((ancL * ((Q2 * (djStep * W) * (djStep * W)) / 8 + 1)) >>> 224) + 1 :=
    hExL_def.trans (congrArg (fun x => (x >>> 224) + 1) (by rw [hET_def]; rfl))
  have hExU_eq : ExU = ((ancU * ((Q2 * (djStep * W) * (djStep * W)) / 8 + 1)) >>> 224) + 1 :=
    hExU_def.trans (congrArg (fun x => (x >>> 224) + 1) (by rw [hET_def]; rfl))
  have hL0_eq : L0 = (ancL * t0F iaL) >>> 224 := hL0_def.trans (congrArg (fun x => x >>> 224) rfl)
  have hLW_eq : LW = (ancL * t0F (iaL + djStep * W)) >>> 224 := hLW_def.trans (congrArg (fun x => x >>> 224) rfl)
  have hU0_eq : U0 = (ancU * t0F iaU) >>> 224 := hU0_def.trans (congrArg (fun x => x >>> 224) rfl)
  have hUW_eq : UW = (ancU * t0F (iaU + djStep * W)) >>> 224 := hUW_def.trans (congrArg (fun x => x >>> 224) rfl)
  have hchordL : ∀ t ≤ W,
      (W - t) * A + t * B ≤ W * O08DEdgeTable.ceilProd ancL (t0F (iaL + djStep * t)) ∧
      W * O08DEdgeTable.ceilProd ancL (t0F (iaL + djStep * t)) ≤ (W - t) * (L0 + 2) + t * (LW + 2) := by
    have h1 := ceilProd_chord_bounds (T := t0F) (anc := ancL) (ia := iaL) (dj := djStep) (W := W) (Q2 := Q2)
      hWpos hdStep_pos
      (fun i hi => ht0_conv (iaL + i) (by omega))
      (fun i hi => ht0_quad (iaL + i) (by omega))
      (by rwa [hExL_eq, hL0_eq] at hExL0)
      (by rwa [hExL_eq, hLW_eq] at hExLW)
    dsimp only at h1
    rw [← hExL_eq, ← hL0_eq, ← hLW_eq] at h1
    have hA' : L0 - ExL = A := hA_def.symm
    have hB' : LW - ExL = B := hB_def.symm
    rwa [hA', hB'] at h1
  have hchordU : ∀ t ≤ W,
      (W - t) * uMin + t * (UW - ExU) ≤ W * O08DEdgeTable.ceilProd ancU (t0F (iaU + djStep * t)) ∧
      W * O08DEdgeTable.ceilProd ancU (t0F (iaU + djStep * t)) ≤ (W - t) * C + t * Du := by
    have h1 := ceilProd_chord_bounds (T := t0F) (anc := ancU) (ia := iaU) (dj := djStep) (W := W) (Q2 := Q2)
      hWpos hdStep_pos
      (fun i hi => ht0_conv (iaU + i) (by omega))
      (fun i hi => ht0_quad (iaU + i) (by omega))
      (by rwa [hExU_eq, hU0_eq] at hExU0)
      (by rwa [hExU_eq, hUW_eq] at hExUW)
    dsimp only at h1
    rw [← hExU_eq, ← hU0_eq, ← hUW_eq] at h1
    have hu' : U0 - ExU = uMin := huMin_def.symm
    have hC' : U0 + 2 = C := hC_def.symm
    have hD' : UW + 2 = Du := hDu_def.symm
    rwa [hu', hC', hD'] at h1
  have hqp0' : djS * (B - A) * (W / 4 + 1) * rL.il ≤ A * ((jS0 - R0) * rL.il) + rL.oHiNeg := by
    rwa [hqp_def, hcLo0_def] at hqp0
  have hqpW' : djS * (B - A) * (W / 4 + 1) * rL.il ≤ B * ((jS0 + djS * W - R0) * rL.il) + rL.oHiNeg := by
    rwa [hqp_def, hcLoW_def] at hqpW
  have hLo0' : okLoOne scale shMul qMulV cMulV E E0 phi C (sqA - 1) (A * ((jS0 - R0) * rL.il) + rL.oHiNeg - djS * (B - A) * (W / 4 + 1) * rL.il) rL.nz rL.sumLogNz jL0
      (if Nat.beq negL 0 then Nat.add aL (Nat.mul dL_lin r0) else Nat.sub aL (Nat.mul dL_lin r0)) = true := by
    rw [← okLoFast_eq]; rwa [hcLo0_def, hqp_def] at hLo0
  have hLoW' : okLoOne scale shMul qMulV cMulV E E0 phi Du (sqB - 1) (B * ((jS0 + djS * W - R0) * rL.il) + rL.oHiNeg - djS * (B - A) * (W / 4 + 1) * rL.il) rL.nz rL.sumLogNz (jL0 + djStep * W)
      (if Nat.beq negL 0 then Nat.add aL (Nat.mul dL_lin (r0 + dr * W)) else Nat.sub aL (Nat.mul dL_lin (r0 + dr * W))) = true := by
    rw [← okLoFast_eq]; rwa [hcLoW_def, hqp_def] at hLoW
  have hHi0' : okHiOne scale shMul qMulV cMulV E E0 phi A (sqA - 1) (C * ((jUS0 + 1 - R0) * rU.iu) + rU.oLoNeg) rU.nz rU.sumLogNz jU0
      (if Nat.beq negH 0 then Nat.add aH (Nat.mul dH_lin r0) else Nat.sub aH (Nat.mul dH_lin r0)) = true := by
    rw [← okHiFast_eq]; exact hHi0
  have hHiW' : okHiOne scale shMul qMulV cMulV E E0 phi B (sqB - 1) (Du * ((jUS0 + djS * W + 1 - R0) * rU.iu) + rU.oLoNeg) rU.nz rU.sumLogNz (jU0 + djStep * W)
      (if Nat.beq negH 0 then Nat.add aH (Nat.mul dH_lin (r0 + dr * W)) else Nat.sub aH (Nat.mul dH_lin (r0 + dr * W))) = true := by
    rw [← okHiFast_eq]; exact hHiW
  intro t ht
  have hjLt_eq : dj * (start + (k0 + (r0 + dr * t))) = jL0 + djStep * t := by dsimp only [jL0, djStep]; change _ = dj * (start + (k0 + r0)) + dj * dr * t; ring
  have hjUt_eq : dj * (start + (k0 + (r0 + dr * t))) + dj = jU0 + djStep * t := by rw [hjLt_eq]; dsimp only [jU0]; change _ = (jL0 + dj) + djStep * t; ring
  have hqLt : (jL0 + djStep * t) / 256 = jL0 / 256 ∧ (jL0 + djStep * t) % 256 = iaL + djStep * t := by
    have hdm := Nat.div_add_mod jL0 256
    have hlt : iaL + djStep * t < 256 := by have := Nat.mul_le_mul_left djStep ht; omega
    have hrew : jL0 + djStep * t = 256 * (jL0 / 256) + (iaL + djStep * t) := by omega
    rw [hrew, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hlt, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    exact ⟨rfl, rfl⟩
  have hqUt : (jU0 + djStep * t) / 256 = jU0 / 256 ∧ (jU0 + djStep * t) % 256 = iaU + djStep * t := by
    have hdm := Nat.div_add_mod jU0 256
    have hlt : iaU + djStep * t < 256 := by have := Nat.mul_le_mul_left djStep ht; omega
    have hrew : jU0 + djStep * t = 256 * (jU0 / 256) + (iaU + djStep * t) := by omega
    rw [hrew, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hlt, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    exact ⟨rfl, rfl⟩
  set lt := O08DEdgeTable.ceilProd ancL (t0F (iaL + djStep * t))
  set ut := O08DEdgeTable.ceilProd ancU (t0F (iaU + djStep * t))
  obtain ⟨hl_lo_ch, hl_hi_ch⟩ := hchordL t ht
  obtain ⟨hu_lo_ch, hu_hi_ch⟩ := hchordU t ht
  have hWsub : (W - t) + t = W := Nat.sub_add_cancel ht
  have hlt_ge_A : A ≤ lt := by
    have h1 : W * A ≤ (W - t) * A + t * B := by
      have : (W - t) * A + t * A ≤ (W - t) * A + t * B := Nat.add_le_add_left (Nat.mul_le_mul_left t hAB) _
      rwa [← Nat.add_mul, hWsub] at this
    exact Nat.le_of_mul_le_mul_left (h1.trans hl_lo_ch) hWpos
  have hlt_ge_10 : 10 ^ 10 ≤ lt := le_trans hA10 hlt_ge_A
  have hut_le_Du : ut ≤ Du := by
    have h1 : (W - t) * C + t * Du ≤ W * Du := by
      have : (W - t) * C + t * Du ≤ (W - t) * Du + t * Du := Nat.add_le_add_right (Nat.mul_le_mul_left (W - t) hCD) _
      rwa [← Nat.add_mul, hWsub] at this
    exact Nat.le_of_mul_le_mul_left (hu_hi_ch.trans h1) hWpos
  have hut_le_11 : ut ≤ 10 ^ 11 := le_trans hut_le_Du hDu11
  have hlt_div : lt / B0 = A / B0 := by
    have hB0p : 0 < B0 := by decide
    have hlo : (A / B0) * B0 ≤ lt := le_trans (by rw [Nat.mul_comm]; exact Nat.mul_div_le A B0) hlt_ge_A
    have hhi : lt < (A / B0 + 1) * B0 :=
      Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hl_hi_ch (chord_lt_bound hWpos ht hL0lim hLWlim))
    exact Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hB0p).mpr hhi)) ((Nat.le_div_iff_mul_le hB0p).mpr hlo)
  have hut_div : ut / B0 = uMin / B0 := by
    have hB0p : 0 < B0 := by decide
    have huMin_le : uMin ≤ UW - ExU := by rw [huMin_def]; change U0 - ExU ≤ UW - ExU; omega
    have hut_ge : uMin ≤ ut := by
      have h1 : W * uMin ≤ (W - t) * uMin + t * (UW - ExU) := by
        have : (W - t) * uMin + t * uMin ≤ (W - t) * uMin + t * (UW - ExU) := Nat.add_le_add_left (Nat.mul_le_mul_left t huMin_le) _
        rwa [← Nat.add_mul, hWsub] at this
      exact Nat.le_of_mul_le_mul_left (h1.trans hu_lo_ch) hWpos
    have hlo : (uMin / B0) * B0 ≤ ut := le_trans (by rw [Nat.mul_comm]; exact Nat.mul_div_le uMin B0) hut_ge
    have hhi : ut < (uMin / B0 + 1) * B0 := lt_of_le_of_lt hut_le_Du hDulim
    exact Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hB0p).mpr hhi)) ((Nat.le_div_iff_mul_le hB0p).mpr hlo)
  have hsq_ch : (W - t) * (sqA - 1) + t * (sqB - 1) ≤ W * Nat.sqrt lt :=
    sqrt_chord_le hWpos ht hsqA1 hsqB1 hsqA hsqB hl_lo_ch
  have hlinL_eq := lin_affine_eq (a := aL) (d := dL_lin) (neg := negL) (r0 := r0) (dr := dr) ht hsubL'
  have hlinH_eq := lin_affine_eq (a := aH) (d := dH_lin) (neg := negH) (r0 := r0) (dr := dr) ht hsubH'
  have hjS_lin : shMul * ((jL0 + djStep * t) / scale) = jS0 + djS * t := by
    obtain ⟨m, hm⟩ := hdiv_s
    have hm_eq : djStep = scale * m := hm
    have hdiv_eq : (jL0 + djStep * t) / scale = jL0 / scale + m * t := by
      rw [hm_eq, show scale * m * t = m * t * scale by ring, Nat.add_mul_div_right _ _ hscale]
    have hdjS_m : djS = shMul * m := by rw [hdjS, hm, Nat.mul_div_cancel_left m hscale]
    rw [hdiv_eq, hdjS_m]; dsimp only [jS0]; change shMul * (jL0 / scale + m * t) = shMul * (jL0 / scale) + shMul * m * t; ring
  have hjUS_lin : shMul * ((jU0 + djStep * t) / scale) = jUS0 + djS * t := by
    obtain ⟨m, hm⟩ := hdiv_s
    have hm_eq : djStep = scale * m := hm
    have hdiv_eq : (jU0 + djStep * t) / scale = jU0 / scale + m * t := by
      rw [hm_eq, show scale * m * t = m * t * scale by ring, Nat.add_mul_div_right _ _ hscale]
    have hdjS_m : djS = shMul * m := by rw [hdjS, hm, Nat.mul_div_cancel_left m hscale]
    rw [hdiv_eq, hdjS_m]; dsimp only [jUS0]; change shMul * (jU0 / scale + m * t) = shMul * (jU0 / scale) + shMul * m * t; ring
  have hokL := okLoAff_step hWpos ht hAB hjS0 hu_hi_ch hsq_ch hl_lo_ch hlinL_eq.symm.le hqp0' hqpW' hLo0' hLoW'
  have hokH := okHiAff_step hWpos ht hCD hjUS0 hl_lo_ch hsq_ch hu_hi_ch hlinH_eq.le hHi0' hHiW'
  unfold NodeOkAt; dsimp only
  rw [hjUt_eq, hjLt_eq, hqLt.1, hqLt.2, hqUt.1, hqUt.2, ← hancL_eq, ← hancU_eq]
  change 39 ≤ lt / B0 ∧ lt / B0 ≤ 405 ∧ 39 ≤ ut / B0 ∧ ut / B0 ≤ 405 ∧ _
  rw [hlt_div, hut_div, max_eq_left hlt_ge_10, min_eq_left hut_le_11, ← hrL_eq, ← hrU_eq, hjS_lin, hjUS_lin]
  exact ⟨by omega, by omega, by omega, by omega, hokL, hokH⟩

private theorem chkSpanG_sound {dj dr Wmax start k0 : ℕ} {fSingle : ℕ → Bool} {fAff : ℕ → ℕ → Bool}
    {P : ℕ → Prop}
    (hS : ∀ r, fSingle r = true → P r)
    (hA : ∀ r0 W, fAff r0 W = true → ∀ t ≤ W, P (r0 + dr * t)) :
    ∀ fuel r0 cnt,
      chkSpanG dj dr Wmax start k0 fSingle fAff fuel r0 cnt = true →
      ∀ t < cnt, P (r0 + dr * t)
  | 0, _, _, hok, _, _ => by unfold chkSpanG at hok; simp at hok
  | fuel + 1, r0, cnt, hok, t, ht => by
    unfold chkSpanG at hok
    by_cases hc0 : cnt = 0
    · omega
    · have hc0b : Nat.beq cnt 0 = false := by cases hc : Nat.beq cnt 0; rfl; exact absurd (Nat.eq_of_beq_eq_true hc) hc0
      rw [hc0b] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
      by_cases hc1 : cnt = 1
      · subst hc1
        have ht0 : t = 0 := by omega
        subst ht0
        have hc1b : Nat.beq 1 1 = true := by decide
        rw [hc1b] at hok; simp only [↓reduceIte] at hok
        simp only [Nat.mul_zero, Nat.add_zero]
        exact hS r0 hok
      · have hc1b : Nat.beq cnt 1 = false := by cases hc : Nat.beq cnt 1; rfl; exact absurd (Nat.eq_of_beq_eq_true hc) hc1
        rw [hc1b] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
        set jL0 := Nat.mul dj (Nat.add start (Nat.add k0 r0))
        set jU0 := Nat.add jL0 dj
        set djStep := Nat.mul dj dr
        set remL := Nat.add (Nat.div (Nat.sub 255 (jL0 &&& 255)) djStep) 1
        set remU := Nat.add (Nat.div (Nat.sub 255 (jU0 &&& 255)) djStep) 1
        set remT := min (min remL remU) (Nat.add Wmax 1)
        by_cases hrt : remT < cnt
        · have hrtb : Nat.blt remT cnt = true := Nat.blt_eq.mpr hrt
          rw [hrtb] at hok; simp only [↓reduceIte, Bool.and_eq_true] at hok
          by_cases htr : t < remT
          · exact chkSpanG_sound hS hA fuel r0 remT hok.1 t htr
          · have hr := chkSpanG_sound hS hA fuel (r0 + dr * remT) (cnt - remT) hok.2 (t - remT) (by omega)
            have hrew : r0 + dr * remT + dr * (t - remT) = r0 + dr * t := by
              rw [Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le (by omega)]
            rwa [hrew] at hr
        · have hrtb : Nat.blt remT cnt = false := by cases hc : Nat.blt remT cnt; rfl; exact absurd (Nat.blt_eq.mp hc) hrt
          rw [hrtb] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
          by_cases haff : fAff r0 (Nat.sub cnt 1) = true
          · exact hA r0 (Nat.sub cnt 1) haff t (by change t ≤ cnt - 1; omega)
          · have haffF := Bool.eq_false_iff.mpr haff
            rw [haffF] at hok; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
            set mid := cnt >>> 1
            have hmid_le : mid ≤ cnt := by dsimp only [mid]; rw [Nat.shiftRight_eq_div_pow]; omega
            by_cases htm : t < mid
            · exact chkSpanG_sound hS hA fuel r0 mid hok.1 t htm
            · have hr := chkSpanG_sound hS hA fuel (r0 + dr * mid) (cnt - mid) hok.2 (t - mid) (by omega)
              have hrew : r0 + dr * mid + dr * (t - mid) = r0 + dr * t := by
                rw [Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le (by omega)]
              rwa [hrew] at hr

theorem chkBlkG_sound {scale shMul dj dr djS Q2 Wmax start linL nLin qMulV cMulV E E0 phi regW loLineW hiLineW b : ℕ}
    {ancF t0F : ℕ → ℕ}
    (hscale : 0 < scale) (hdiv_s : scale ∣ dj * dr) (hdjS : djS = shMul * (dj * dr / scale))
    (hdj : 0 < dj) (hdr : 0 < dr) (hdr16 : dr ≤ 16)
    (ht0_conv : ∀ i < 254, 2 * t0F (i + 1) ≤ t0F i + t0F (i + 2))
    (ht0_quad : ∀ i < 254, t0F i + t0F (i + 2) ≤ 2 * t0F (i + 1) + Q2)
    (hok :
      let fwq := Nat.mul FW qMulV
      let D := Nat.mul fwq shMul
      let c1 := Nat.mul (420 * scale * R0) fwq
      let c4c1p := Nat.mul (4 * c1) phi
      let c3 := Nat.mul (420 * scale * phiWheel) cMulV
      let c420fp := Nat.mul (Nat.mul 420 fwq) phi
      let c420sfp := Nat.mul (Nat.mul (420 * scale) fwq) phi
      chkBlkG scale shMul dj dr djS Q2 Wmax start linL nLin ancF t0F c1 c4c1p c3 c420fp c420sfp (Nat.mul 2 E) (Nat.sub E E0) (Nat.mul D B86) D regW loLineW hiLineW b = true) :
    blkFit linL nLin loLineW b = true ∧ blkFit linL nLin hiLineW b = true ∧
    ∀ r < min linL (nLin - b * linL),
      let k := b * linL + r
      let jL := dj * (start + k)
      let jU := jL + dj
      let l := O08DEdgeTable.ceilProd (ancF (jL / 256)) (t0F (jL % 256))
      let u := O08DEdgeTable.ceilProd (ancF (jU / 256)) (t0F (jU % 256))
      let rL := unpackRegFrom regW (l / B0)
      let rU := unpackRegFrom regW (u / B0)
      39 ≤ l / B0 ∧ l / B0 ≤ 405 ∧ 39 ≤ u / B0 ∧ u / B0 ≤ 405 ∧
      okLoOne scale shMul qMulV cMulV E E0 phi (min u (10 ^ 11)) (Nat.sqrt (max l (10 ^ 10)))
        (Nat.add (Nat.mul l (Nat.mul (Nat.sub (shMul * (jL / scale)) R0) rL.il)) rL.oHiNeg)
        rL.nz rL.sumLogNz jL (linBlk loLineW b r) = true ∧
      okHiOne scale shMul qMulV cMulV E E0 phi (max l (10 ^ 10)) (Nat.sqrt (max l (10 ^ 10)))
        (Nat.add (Nat.mul u (Nat.mul (Nat.sub (Nat.add (shMul * (jU / scale)) 1) R0) rU.iu)) rU.oLoNeg)
        rU.nz rU.sumLogNz jU (linBlk hiLineW b r) = true := by
  dsimp only at hok; unfold chkBlkG at hok
  obtain ⟨hfits, hok⟩ := if_not_false_elim hok
  simp only [Bool.and_eq_true] at hfits
  simp only [bindN_eq, bindReg_eq] at hok
  set k0 := Nat.mul b linL
  set m := min linL (Nat.sub nLin k0)
  set j0 := Nat.mul dj (Nat.add start k0)
  set l0 := fastEdgeG ancF t0F j0
  set d0 := Nat.div l0 B0
  have hd_ok : (Nat.blt d0 39 || Nat.blt 402 d0) = false := by
    cases hc : (Nat.blt d0 39 || Nat.blt 402 d0); rfl; rw [hc] at hok; simp at hok
  rw [hd_ok] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
  have hd1 : 39 ≤ d0 := by by_contra hc; have : Nat.blt d0 39 = true := Nat.blt_eq.mpr (by omega); simp [this] at hd_ok
  have hd2 : d0 ≤ 402 := by by_contra hc; have : Nat.blt 402 d0 = true := Nat.blt_eq.mpr (by omega); simp [this] at hd_ok
  have hall := (allRange_eq 4 dr 0 _ (by omega : dr ≤ 2 ^ 4)).mp hok
  refine ⟨hfits.1, hfits.2, fun r hr => ?_⟩
  set p := r % dr
  set t := r / dr
  have hp_lt : p < dr := Nat.mod_lt r hdr
  have hr_eq : p + dr * t = r := by dsimp only [p, t]; have := Nat.div_add_mod r dr; omega
  have hpm : p < m := by change r < m at hr; omega
  have hmp_f : Nat.ble m p = false := by cases hc : Nat.ble m p; rfl; exact absurd (Nat.ble_eq.mp hc) (by omega)
  have hspan_ok := hall p hp_lt
  rw [Nat.zero_add, hmp_f] at hspan_ok; simp only [Bool.false_eq_true, ↓reduceIte] at hspan_ok
  set cnt := Nat.div (Nat.add (Nat.sub m p) (Nat.sub dr 1)) dr
  have ht_lt : t < cnt := by
    dsimp only [cnt, t]
    have h1 : r < m := hr
    have h2 : dr * t + p < m := by omega
    have h3 : dr * t < m - p := by omega
    have h4 : dr * (t + 1) ≤ m - p + (dr - 1) := by rw [Nat.mul_add_one]; omega
    exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hdr).mpr (by rw [Nat.mul_comm]; exact h4))
  have hres := chkSpanG_sound
    (P := NodeOkAt scale shMul dj start qMulV cMulV E E0 phi ancF t0F regW
      ((loLineW >>> (Nat.mul 160 b)) &&& M96) (((loLineW >>> (Nat.mul 160 b)) >>> 96) &&& M63) (((loLineW >>> (Nat.mul 160 b)) >>> 159) &&& 1)
      ((hiLineW >>> (Nat.mul 160 b)) &&& M96) (((hiLineW >>> (Nat.mul 160 b)) >>> 96) &&& M63) (((hiLineW >>> (Nat.mul 160 b)) >>> 159) &&& 1)
      k0)
    (fun x hokS => chkSingleG_sound hd1 hd2 hokS)
    (fun x W hokA => chkSubAffineG_sound hscale hdiv_s hdjS hdj hdr hd1 hd2 ht0_conv ht0_quad hokA)
    128 p cnt hspan_ok t ht_lt
  rw [hr_eq] at hres
  exact hres

theorem chkChunkG_elim {scale shMul dj dr djS Q2 Wmax start linL nLin d cnt st qMulV cMulV E E0 phi regW loLineW hiLineW : ℕ}
    {ancF t0F : ℕ → ℕ}
    (hcnt : cnt ≤ 2 ^ d)
    (h : chkChunkG scale shMul dj dr djS Q2 Wmax start linL nLin ancF t0F d cnt st qMulV cMulV E E0 phi regW loLineW hiLineW = true) :
    ∀ b, st ≤ b → b < st + cnt →
      let fwq := Nat.mul FW qMulV
      let D := Nat.mul fwq shMul
      let c1 := Nat.mul (420 * scale * R0) fwq
      let c4c1p := Nat.mul (4 * c1) phi
      let c3 := Nat.mul (420 * scale * phiWheel) cMulV
      let c420fp := Nat.mul (Nat.mul 420 fwq) phi
      let c420sfp := Nat.mul (Nat.mul (420 * scale) fwq) phi
      chkBlkG scale shMul dj dr djS Q2 Wmax start linL nLin ancF t0F c1 c4c1p c3 c420fp c420sfp (Nat.mul 2 E) (Nat.sub E E0) (Nat.mul D B86) D regW loLineW hiLineW b = true := by
  unfold chkChunkG at h; simp only [bindN_eq] at h
  intro b hb1 hb2
  have h1 := (allRange_eq d cnt st _ hcnt).mp h (b - st) (by omega)
  rwa [show st + (b - st) = b by omega] at h1

end
end O08DModCommon
