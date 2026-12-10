import Mathlib.Tactic.IntervalCases
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M3SplitCyclic
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M2BmorCore

noncomputable section
namespace Bmor10797aEngine

open Finset Bmor10797aCore.Edges Bmor10797aCore.Density Bmor10797aCore.SparsePeriod
open Bmor10797aCore.SparseScan Bmor10797aCore.EndpointRank Bmor10797aCore.LogShort
open Bmor10797aCore.AtomTuples Bmor10797aCore.BinTransfer Bmor10797aCore.ShortMass
open Bmor10797aCore.Stage3Bridge Bmor10797aCore.WheelSheets Bmor10797aCore.Stage1Bridge
open Bmor10797aCore.RegState Bmor10797aCore.IntegerNode Bmor10797aCore.Grid
open Bmor10797aCore.Boxes Bmor10797aConv


-- ============================================================
-- 0. Common Basic Helpers
-- ============================================================

theorem sl_eq (a b : ℕ) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b


def forceN {A : Type} (x : ℕ) (f : ℕ → A) : A :=
  match Nat.add 1 x with
  | 0 => f 0
  | k + 1 => f k


theorem forceN_eq {A : Type} (x : ℕ) (f : ℕ → A) : forceN x f = f x := by
  unfold forceN
  have h : Nat.add 1 x = x + 1 := Nat.add_comm 1 x
  rw [h]


def fBeq {A : Type} (x : ℕ) (f : ℕ → A) : A :=
  if Nat.beq x 0 then f 0 else f x


theorem fBeq_eq {A : Type} (x : ℕ) (f : ℕ → A) : fBeq x f = f x := by
  unfold fBeq
  split_ifs with h
  · rw [Nat.beq_eq.mp h]
  · rfl


theorem beq_merge_add (lo hi sh : ℕ) :
    (if Nat.beq hi 0 then lo else Nat.add lo (Nat.shiftLeft hi sh)) =
    Nat.add lo (Nat.shiftLeft hi sh) := by
  by_cases h : Nat.beq hi 0 = true
  · have hh := Nat.beq_eq.mp h; subst hh; simp
  · simp [h]


def revListAuxE {A : Type} (xs acc : List ℕ) (f : List ℕ → A) : A :=
  @List.rec ℕ (fun _ => List ℕ → A) (fun a => f a) (fun x _ ih a => ih (x :: a)) xs acc


def forceListRevNE {A : Type} (xs acc : List ℕ) (f : List ℕ → A) : A :=
  @List.rec ℕ (fun _ => List ℕ → A) (fun a => revListAuxE a [] f)
    (fun x _ ih a => forceN x fun x' => ih (x' :: a)) xs acc


def forceListN {A : Type} (xs : List ℕ) (f : List ℕ → A) : A :=
  forceListRevNE xs [] f


theorem revListAuxE_eq {A : Type} (xs acc : List ℕ) (f : List ℕ → A) :
    revListAuxE xs acc f = f (xs.reverseAux acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => exact ih (x :: acc)


private theorem forceListRevNE_eq {A : Type} (xs acc : List ℕ) (f : List ℕ → A) :
    forceListRevNE xs acc f = f (acc.reverseAux xs) := by
  induction xs generalizing acc with
  | nil =>
    unfold forceListRevNE
    exact revListAuxE_eq acc [] f
  | cons x xs ih =>
    change forceN x (fun x' => forceListRevNE xs (x' :: acc) f) = f (acc.reverseAux (x :: xs))
    rw [forceN_eq]
    exact ih (x :: acc)


theorem forceListN_eq {A : Type} (xs : List ℕ) (f : List ℕ → A) : forceListN xs f = f xs :=
  forceListRevNE_eq xs [] f


def forcePairsE {A : Type} : List (ℕ × ℕ) → (List (ℕ × ℕ) → A) → A
  | [], f => f []
  | (a, b) :: xs, f => forceN a fun a' => forceN b fun b' => forcePairsE xs fun xs' => f ((a', b') :: xs')


theorem forcePairsE_eq {A : Type} (xs : List (ℕ × ℕ)) (f : List (ℕ × ℕ) → A) : forcePairsE xs f = f xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons p xs ih => rcases p with ⟨a, b⟩; simp only [forcePairsE, forceN_eq, ih]


theorem of_if_not_false {b P : Bool} (h : (if !b then false else P) = true) :
    b = true ∧ P = true := by
  cases b
  · simp at h
  · simpa using h


theorem of_if_not_none {α : Type*} {b : Bool} {o : Option α} {x : α}
    (h : (if !b then none else o) = some x) : b = true ∧ o = some x := by
  cases b
  · simp at h
  · simpa using h


theorem of_if_not_pair {b : Bool} {P : Bool × List ℕ × List ℕ × ℕ × List ℕ × ℕ × ℕ}
    (h : (if !b then (false, [], [], 0, [], 0, 0) else P).1 = true) : b = true ∧ P.1 = true := by
  cases b
  · simp at h
  · simpa using h


theorem mem_unitsFinset_iff {q a : ℕ} : a ∈ unitsFinset q ↔ a < q ∧ a.Coprime q := by
  simp [unitsFinset]


theorem nat_shl_1_68 : Nat.shiftLeft 1 68 = 2 ^ 68 := by rw [sl_eq, one_mul]
theorem nat_shl_1_72 : Nat.shiftLeft 1 72 = 2 ^ 72 := by rw [sl_eq, one_mul]
theorem nat_shl_1_73 : Nat.shiftLeft 1 73 = 2 ^ 73 := by rw [sl_eq, one_mul]
theorem nat_shl_1_80 : Nat.shiftLeft 1 80 = 2 ^ 80 := by rw [sl_eq, one_mul]
theorem nat_shl_1_81m1 : Nat.sub (Nat.shiftLeft 1 81) 1 = 2 ^ 81 - 1 := by rw [sl_eq, one_mul]; rfl


theorem word_zero_tail (B N M : ℕ) (f : ℕ → ℕ) (hNM : N ≤ M)
    (hz : ∀ k, N ≤ k → k < M → f k = 0) :
    word B N f = word B M f := by
  have hM : M = N + (M - N) := by omega
  conv_rhs => rw [hM, word_split]
  have h0 : word B (M - N) (fun k => f (N + k)) = 0 := by
    unfold word
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    dsimp only
    rw [hz (N + k) (by omega) (by omega), zero_mul]
  rw [h0, mul_zero, add_zero]


theorem word_lt_two_pow (w n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ w) :
    word (2 ^ w) n f < 2 ^ (w * n) := by
  rw [pow_mul]
  exact word_bound (2 ^ w) n f (by positivity) hf


theorem extractSlice_word (W sh w N : ℕ) (g : ℕ → ℕ) (hW0 : 0 < W)
    (hsh : sh + w ≤ W) (hg : ∀ i < N, g i < 2 ^ W) :
    Nat.land ((word (2 ^ W) N g) >>> sh) (word (2 ^ W) N (fun _ => 2 ^ w - 1)) =
      word (2 ^ W) N (fun i => (g i >>> sh) % 2 ^ w) := by
  have hm_lt : ∀ _i < N, 2 ^ w - 1 < 2 ^ W := fun _ _ =>
    (Nat.sub_lt (Nat.two_pow_pos w) (by decide)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hr_lt : ∀ i < N, (g i >>> sh) % 2 ^ w < 2 ^ W := fun i _ =>
    (Nat.mod_lt _ (Nat.two_pow_pos w)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  apply Nat.eq_of_testBit_eq; intro t
  change ((word (2 ^ W) N g >>> sh) &&& word (2 ^ W) N (fun _ => 2 ^ w - 1)).testBit t = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight,
    Bmor10797aCore.word_testBit W N _ hm_lt t, Bmor10797aCore.word_testBit W N _ hr_lt t]
  by_cases ht : t < W * N
  · rw [ite_eq_left ht, ite_eq_left ht]
    have hi : t / W < N := (Nat.div_lt_iff_lt_mul hW0).mpr (by rw [mul_comm]; exact ht)
    have hmodW : t % W < W := Nat.mod_lt t hW0
    by_cases hmw : t % W < w
    · have hmb : (2 ^ w - 1).testBit (t % W) = true := by
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hmw
      have hlt_W : sh + t % W < W := by omega
      have ht_sh : sh + t < W * N := by
        have hdm := Nat.div_add_mod t W
        nlinarith
      have hdiv_sh : (sh + t) / W = t / W := by
        have hdm := Nat.div_add_mod t W
        rw [show sh + t = (sh + t % W) + W * (t / W) by omega,
          Nat.add_mul_div_left _ _ hW0, Nat.div_eq_of_lt hlt_W, zero_add]
      have hmod_sh : (sh + t) % W = sh + t % W := by
        have hdm := Nat.div_add_mod t W
        rw [show sh + t = W * (t / W) + (sh + t % W) by omega,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_W]
      rw [Bmor10797aCore.word_testBit W N g hg (sh + t), ite_eq_left ht_sh,
        hdiv_sh, hmod_sh, hmb, Bool.and_true,
        Nat.testBit_mod_two_pow, decide_eq_true hmw, Bool.true_and, Nat.testBit_shiftRight]
    · have hmb : (2 ^ w - 1).testBit (t % W) = false := by
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false hmw
      have hrf : ((g (t / W) >>> sh) % 2 ^ w).testBit (t % W) = false := by
        rw [Nat.testBit_mod_two_pow, decide_eq_false hmw, Bool.false_and]
      rw [hmb, Bool.and_false, hrf]
  · rw [ite_eq_right ht, ite_eq_right ht, Bool.and_false]


theorem trim_zero : ∀ lay, trim lay 0 = 0
  | [] => rfl
  | (_, _, _) :: rest => by
    unfold trim
    change trim rest ((0 &&& _) + (((0 >>> _) &&& _) <<< _)) = 0
    simp only [Nat.zero_and, Nat.zero_shiftRight, Nat.zero_shiftLeft, Nat.add_zero]
    exact trim_zero rest


theorem shiftRight_mul_word_split (w d N : ℕ) (f : ℕ → ℕ)
    (hf : ∀ r < d + N, f r < 2 ^ w) :
    (word (2 ^ w) (d + N) f) >>> (w * d) = word (2 ^ w) N (fun k => f (d + k)) := by
  rw [word_split (2 ^ w) d N, ← pow_mul, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by positivity)]
  have hlt : word (2 ^ w) d f < (2 ^ w) ^ d :=
    word_bound (2 ^ w) d f (by positivity) fun r hr => hf r (by omega)
  rw [← pow_mul] at hlt
  rw [Nat.div_eq_of_lt hlt, zero_add]


theorem unit_covers_of_M (M : ℕ) (unit : ℕ × ℕ)
    (hok :
      (M = 8192 ∧ unit = unit8192) ∨
      (M = 6656 ∧ unit = unit6656) ∨
      (M = 10240 ∧ unit = unit10240) ∨
      (M = 24576 ∧ unit = unit24576) ∨
      (M = 13312 ∧ unit = unit13312) ∨
      (M = 14336 ∧ unit = unit14336) ∨
      (M = 19456 ∧ unit = unit19456)) :
    Covers M 1 unit := by
  rcases hok with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact unit8192_covers
  · exact unit6656_covers
  · exact unit10240_covers
  · exact unit24576_covers
  · exact unit13312_covers
  · exact unit14336_covers
  · exact unit19456_covers


-- ============================================================
-- 1. Stage 0: Fuel-14 Edges, Tiles, dLogList & edgesWin
-- ============================================================

def mulPairS (p r : ℕ × ℕ) : ℕ × ℕ :=
  forceN (Nat.shiftRight (Nat.mul p.1 r.1) 112) fun a =>
  forceN (Nat.shiftRight (Nat.add (Nat.mul p.2 r.2) (Nat.sub (Nat.shiftLeft 1 112) 1)) 112) fun b =>
  (a, b)


def atIndexS (unit : ℕ × ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (Nat.shiftLeft 1 112, Nat.shiftLeft 1 112)
  | fuel + 1, j =>
    if Nat.beq j 0 then (Nat.shiftLeft 1 112, Nat.shiftLeft 1 112)
    else
      let t := atIndexS unit fuel (Nat.shiftRight j 1)
      forceN t.1 fun t1 => forceN t.2 fun t2 =>
      let s := mulPairS (t1, t2) (t1, t2)
      if Nat.beq (Nat.land j 1) 0 then s else mulPairS s unit


def seedPowS (tileUnit : ℕ × ℕ) (b : ℕ) : ℕ × ℕ := atIndexS tileUnit 14 b


theorem mulPairS_eq (p r : ℕ × ℕ) : mulPairS p r = Bmor10797aCore.Edges.mul p r := by
  unfold mulPairS Bmor10797aCore.Edges.mul
  rw [forceN_eq, forceN_eq]
  change ((p.1 * r.1) >>> 112, (p.2 * r.2 + (Nat.shiftLeft 1 112 - 1)) >>> 112) = _
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, sl_eq, one_mul]
  change (_, (p.2 * r.2 + (2 ^ 112 - 1)) / 2 ^ 112) = _
  rw [← Nat.add_sub_assoc (by decide : 1 ≤ 2 ^ 112)]
  rfl


theorem atIndexS_eq (unit : ℕ × ℕ) :
    ∀ fuel j, j < 2 ^ fuel → atIndexS unit fuel j = atIndex unit j
  | 0, j, hj => by
    have hj0 : j = 0 := by omega
    subst hj0
    unfold atIndexS atIndex
    simp [Bmor10797aCore.Edges.one, Nat.shiftLeft_eq]
  | fuel + 1, j, hj => by
    unfold atIndexS atIndex
    by_cases h0 : Nat.beq j 0 = true
    · have hj0 : j = 0 := Nat.beq_eq.mp h0
      subst hj0
      simp [Bmor10797aCore.Edges.one, Nat.shiftLeft_eq]
    · have hjne : j ≠ 0 := fun h => h0 (Nat.beq_eq.mpr h)
      have h0f : Nat.beq j 0 = false := by
        rw [Bool.eq_false_iff]; intro h; exact hjne (Nat.beq_eq.mp h)
      simp only [hjne, ↓reduceIte, h0f, Bool.false_eq_true]
      rw [forceN_eq, forceN_eq]
      have hshr : Nat.shiftRight j 1 = j / 2 := Nat.shiftRight_eq_div_pow j 1
      have hdiv_lt : Nat.shiftRight j 1 < 2 ^ fuel := by
        rw [hshr]; rw [Nat.pow_succ'] at hj; omega
      rw [atIndexS_eq unit fuel (Nat.shiftRight j 1) hdiv_lt, hshr]
      have hsq : mulPairS (atIndex unit (j / 2)) (atIndex unit (j / 2)) =
          Bmor10797aCore.Edges.mul (atIndex unit (j / 2)) (atIndex unit (j / 2)) :=
        mulPairS_eq _ _
      rw [hsq]
      have hland : (Nat.land j 1) = j % 2 := by
        change (j &&& 1) = j % 2
        simpa using Nat.and_one_is_mod j
      rw [hland]
      by_cases hpar : j % 2 = 0
      · have hparb : Nat.beq (j % 2) 0 = true := Nat.beq_eq.mpr hpar
        simp [hpar, hparb]
      · have hparb : Nat.beq (j % 2) 0 = false := by
          rw [Bool.eq_false_iff]; intro h; exact hpar (Nat.beq_eq.mp h)
        simp [hpar, hparb, mulPairS_eq]


theorem seedPowS_eq (tileUnit : ℕ × ℕ) (b : ℕ) (hb : b < 16384) :
    seedPowS tileUnit b = atIndex tileUnit b :=
  atIndexS_eq tileUnit 14 b (by simpa using hb)


theorem atIndex_covers_k {M k : ℕ} {u : ℕ × ℕ} (hu : Covers M k u) (b : ℕ) :
    Covers M (k * b) (atIndex u b) := by
  induction b using Nat.strong_induction_on with
  | ind b prev =>
    rw [atIndex]
    split_ifs with hz hpar
    · subst b; simpa using one_covers M
    · have h := prev (b / 2) (by omega)
      have h2 := mul_covers h h
      have hsum : b / 2 + b / 2 = b := by omega
      rw [← Nat.mul_add, hsum] at h2
      exact h2
    · have h := prev (b / 2) (by omega)
      have h2 := mul_covers (mul_covers h h) hu
      have hsum : b / 2 + b / 2 + 1 = b := by omega
      rw [show k * (b / 2) + k * (b / 2) + k = k * (b / 2 + b / 2 + 1) by ring, hsum] at h2
      exact h2


theorem seedPow_covers {M : ℕ} {unit : ℕ × ℕ} (hu : Covers M 1 unit) (b : ℕ) :
    Covers M (tileSize * b) (atIndex (atIndex unit 256) b) := by
  have h256 : Covers M tileSize (atIndex unit 256) := by
    simpa [tileSize] using atIndex_covers hu 256
  exact atIndex_covers_k h256 b


def checkTilesAtAux (rIn oMask pow153 loWord hiWord : ℕ) (tileUnit : ℕ × ℕ) :
    ℕ → ℕ → ℕ → Bool
  | 0, n, b =>
    if Nat.beq n 0 then true else tilePassesFast rIn oMask pow153 loWord hiWord (seedPowS tileUnit) b
  | f + 1, n, b =>
    if Nat.ble n 1 then
      if Nat.beq n 0 then true else tilePassesFast rIn oMask pow153 loWord hiWord (seedPowS tileUnit) b
    else
      let h := Nat.div n 2
      checkTilesAtAux rIn oMask pow153 loWord hiWord tileUnit f h b &&
      checkTilesAtAux rIn oMask pow153 loWord hiWord tileUnit f (Nat.sub n h) (Nat.add b h)


def checkTilesAt (loWord hiWord : ℕ) (tileUnit : ℕ × ℕ) (n b0 : ℕ) : Bool :=
  checkTilesAtAux ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast)
    ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast) (Nat.shiftLeft 1 153) loWord hiWord tileUnit 14 n b0


theorem checkTilesAtAux_ok {rIn oMask pow153 loWord hiWord : ℕ} {tileUnit : ℕ × ℕ} {fuel : ℕ}
    (hr : rIn = (Nat.sub (Nat.shiftLeft 1 224) 1) * repFast)
    (ho : oMask = (Nat.sub (Nat.shiftLeft 1 48) 1) * repFast)
    (hp153 : pow153 = Nat.shiftLeft 1 153) :
    ∀ n b0, n ≤ 2 ^ fuel →
      checkTilesAtAux rIn oMask pow153 loWord hiWord tileUnit fuel n b0 = true →
      b0 + n ≤ 16384 →
      ∀ b, b0 ≤ b → b < b0 + n → tilePasses loWord hiWord (atIndex tileUnit) b = true := by
  subst hr ho hp153
  induction fuel with
  | zero =>
    intro n b0 hn h hbd b hb0 hbn
    have hn' : n ≤ 1 := by simpa using hn
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · omega
    · have hbb : b = b0 := by omega
      subst hbb
      unfold checkTilesAtAux at h
      simp only [Nat.beq_eq, one_ne_zero, ↓reduceIte] at h
      have ht := tilePasses_of_fast loWord hiWord (seedPowS tileUnit) b h
      unfold tilePasses at ht ⊢
      rwa [seedPowS_eq tileUnit b (by omega)] at ht
  | succ fuel ih =>
    intro n b0 hn h hbd b hb0 hbn
    by_cases hn1 : n ≤ 1
    · have hble : Nat.ble n 1 = true := Nat.ble_eq.mpr hn1
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
      · omega
      · have hbb : b = b0 := by omega
        subst hbb
        unfold checkTilesAtAux at h
        simp only [hble, Nat.beq_eq, one_ne_zero, ↓reduceIte] at h
        have ht := tilePasses_of_fast loWord hiWord (seedPowS tileUnit) b h
        unfold tilePasses at ht ⊢
        rwa [seedPowS_eq tileUnit b (by omega)] at ht
    · have hble : Nat.ble n 1 = false := by
        rw [Bool.eq_false_iff]; intro hx; exact hn1 (Nat.ble_eq.mp hx)
      unfold checkTilesAtAux at h
      rw [ite_eq_right (by simp [hble])] at h
      simp only [Bool.and_eq_true] at h
      let mid := Nat.div n 2
      have hmid_eq : mid = n / 2 := rfl
      have hm1 : mid ≤ 2 ^ fuel := by rw [Nat.pow_succ'] at hn; omega
      have hm2 : n - mid ≤ 2 ^ fuel := by rw [Nat.pow_succ'] at hn; omega
      by_cases hbmid : b < b0 + mid
      · exact ih mid b0 hm1 h.1 (by omega) b hb0 hbmid
      · have hrec := ih (n - mid) (b0 + mid) hm2 h.2 (by omega) b (by omega) (by omega)
        exact hrec


theorem checkTilesAt_ok {loWord hiWord : ℕ} {tileUnit : ℕ × ℕ} {n b0 : ℕ}
    (hn : n ≤ 16384) (hbd : b0 + n ≤ 16384)
    (hok : checkTilesAt loWord hiWord tileUnit n b0 = true) :
    ∀ b, b0 ≤ b → b < b0 + n → tilePasses loWord hiWord (atIndex tileUnit) b = true :=
  checkTilesAtAux_ok rfl rfl rfl n b0 (by simpa using hn) hok hbd


def mkUnpackMasks : ℕ → List (ℕ × ℕ)
  | 0 => []
  | d + 1 =>
    let half := Nat.shiftLeft 1 d
    let sh := Nat.mul 288 half
    (Nat.sub (Nat.shiftLeft 1 sh) 1, sh) :: mkUnpackMasks d


def unpack288TreeAux : List (ℕ × ℕ) → ℕ → List ℕ → List ℕ
  | [], w, acc => w :: acc
  | (m, sh) :: rest, w, acc =>
    forceN (Nat.land w m) fun lo =>
    forceN (Nat.shiftRight w sh) fun hi =>
    unpack288TreeAux rest lo (unpack288TreeAux rest hi acc)


theorem unpack288TreeAux_spec :
    ∀ d w acc, w < 2 ^ (288 * 2 ^ d) →
      unpack288TreeAux (mkUnpackMasks d) w acc =
        ((List.range (2 ^ d)).map fun i => (w >>> (288 * i)) % 2 ^ 288) ++ acc
  | 0, w, acc, hw => by
    have hw' : w < 2 ^ 288 := by simpa only [Nat.pow_zero, Nat.mul_one] using hw
    simp only [mkUnpackMasks, unpack288TreeAux, Nat.pow_zero, List.range_one, List.map_singleton,
      Nat.mul_zero, Nat.shiftRight_zero, List.cons_append, List.nil_append]
    rw [Nat.mod_eq_of_lt hw']
  | d + 1, w, acc, hw => by
    unfold mkUnpackMasks unpack288TreeAux
    rw [forceN_eq, forceN_eq]
    set half := Nat.shiftLeft 1 d
    set sh := Nat.mul 288 half
    have hhalf : half = 2 ^ d := by simp [half, Nat.shiftLeft_eq]
    have hsh : sh = 288 * 2 ^ d := by simp [sh, hhalf]
    have hlt_lo : Nat.land w (Nat.sub (Nat.shiftLeft 1 sh) 1) < 2 ^ (288 * 2 ^ d) := by
      change w &&& ((1 <<< sh) - 1) < _
      rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod, ← hsh]
      exact Nat.mod_lt w (Nat.two_pow_pos _)
    have hlt_hi : Nat.shiftRight w sh < 2 ^ (288 * 2 ^ d) := by
      change w >>> sh < _
      rw [Nat.shiftRight_eq_div_pow, hsh]
      rw [Nat.pow_succ', show 288 * (2 * 2 ^ d) = 288 * 2 ^ d + 288 * 2 ^ d by ring, pow_add] at hw
      exact Nat.div_lt_of_lt_mul hw
    have ihR := unpack288TreeAux_spec d (Nat.shiftRight w sh) acc hlt_hi
    rw [ihR]
    have ihL := unpack288TreeAux_spec d (Nat.land w (Nat.sub (Nat.shiftLeft 1 sh) 1))
      (((List.range (2 ^ d)).map fun i => (Nat.shiftRight w sh >>> (288 * i)) % 2 ^ 288) ++ acc) hlt_lo
    rw [ihL, ← List.append_assoc]
    refine congrArg (· ++ acc) ?_
    rw [show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by rw [Nat.pow_succ']; ring, List.range_add, List.map_append, List.map_map]
    refine congrArg₂ (· ++ ·) ?_ ?_
    · refine List.map_congr_left fun i hi => ?_
      have hi' := List.mem_range.mp hi
      change ((w &&& ((1 <<< sh) - 1)) >>> (288 * i)) % 2 ^ 288 = (w >>> (288 * i)) % 2 ^ 288
      rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
      apply Nat.eq_of_testBit_eq; intro t
      simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      by_cases ht : t < 288
      · have hlt_sh : 288 * i + t < sh := by
          rw [hsh]
          have hmul : 288 * i + 288 ≤ 288 * 2 ^ d := by
            rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 288 hi'
          omega
        simp [ht, hlt_sh]
      · simp [ht]
    · refine List.map_congr_left fun i _ => ?_
      change ((w >>> sh) >>> (288 * i)) % 2 ^ 288 = (w >>> (288 * (2 ^ d + i))) % 2 ^ 288
      rw [← Nat.shiftRight_add, hsh, ← Nat.mul_add]


def unpackTilesAcc (rIn oMask : ℕ) (ms : List (ℕ × ℕ)) (loWord : ℕ) (tileUnit : ℕ × ℕ)
    (b k : ℕ) (acc : List ℕ) : List ℕ :=
  @Nat.rec (fun _ => ℕ → List ℕ → List ℕ)
    (fun _ a => a)
    (fun _ ih b a =>
      let pw := packedTileFast rIn oMask loWord (seedPowS tileUnit b).1
      fBeq pw fun pw' => forceN (Nat.add b 1) fun b1 => unpack288TreeAux ms pw' (ih b1 a))
    k b acc


private theorem unpackTilesAcc_zero (rIn oMask : ℕ) (ms : List (ℕ × ℕ)) (loWord : ℕ) (tileUnit : ℕ × ℕ)
    (b : ℕ) (acc : List ℕ) :
    unpackTilesAcc rIn oMask ms loWord tileUnit b 0 acc = acc := rfl


private theorem unpackTilesAcc_succ (rIn oMask : ℕ) (ms : List (ℕ × ℕ)) (loWord : ℕ) (tileUnit : ℕ × ℕ)
    (b k : ℕ) (acc : List ℕ) :
    unpackTilesAcc rIn oMask ms loWord tileUnit b (k + 1) acc =
      fBeq (packedTileFast rIn oMask loWord (seedPowS tileUnit b).1) fun pw' =>
        forceN (Nat.add b 1) fun b1 =>
          unpack288TreeAux ms pw' (unpackTilesAcc rIn oMask ms loWord tileUnit b1 k acc) := rfl


theorem packedTileFast_lt_288_pow8 (w x : ℕ) :
    packedTileFast ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast)
      ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast) w x < 2 ^ (288 * 2 ^ 8) := by
  rw [packedTileFast_eq]
  have hts : tileSize = 2 ^ 8 := by decide
  rw [← hts]
  change ((w * x + roundInput) >>> 224) &&& outputMask < 2 ^ (288 * tileSize)
  refine lt_of_le_of_lt Nat.and_le_right ?_
  unfold outputMask rep
  set A := 2 ^ (288 * tileSize)
  set B := 2 ^ 288 - 1
  have hA : 1 ≤ A := Nat.one_le_two_pow
  have h48 : 2 ^ 48 - 1 ≤ B :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (by decide : 48 ≤ 288)) 1
  calc (2 ^ 48 - 1) * ((A - 1) / B)
      ≤ B * ((A - 1) / B) := Nat.mul_le_mul_right _ h48
    _ ≤ A - 1 := Nat.mul_div_le (A - 1) B
    _ < A := Nat.sub_lt hA (by decide)


theorem unpackTile256_getD {M : ℕ} {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (b i : ℕ) (hi : i < 256)
    (hp : tilePasses loWord hiWord (atIndex (atIndex unit 256)) b = true) :
    (unpack288 256 (packedTileFast ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast)
      ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast) loWord (atIndex (atIndex unit 256) b).1)).getD i 0 =
      fastEdge unit (atIndex (atIndex unit 256)) (256 * b + i) := by
  have hi' : i < tileSize := by simpa [tileSize] using hi
  rw [unpack288_getD 256 _ i hi, packedTileFast_eq]
  change lane 288 i (packedTile loWord (atIndex (atIndex unit 256) b).1) = _
  exact packedTile_fastEdge hu hm (seedPow_covers hu b) hp hi'


theorem map_range_append {α : Type*} (f g h : ℕ → α) (n m : ℕ)
    (hf : ∀ i < n, f i = h i) (hg : ∀ i, g i = h (n + i)) :
    (List.range n).map f ++ (List.range m).map g = (List.range (n + m)).map h := by
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  · exact List.map_congr_left fun i hi => hf i (List.mem_range.mp hi)
  · exact List.map_congr_left fun i _ => hg i


theorem unpackTilesAcc_spec {M : ℕ} {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true) :
    ∀ k b0 acc, b0 + k ≤ 16384 →
      (∀ t, b0 ≤ t → t < b0 + k → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true) →
      unpackTilesAcc ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast)
        ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast) (mkUnpackMasks 8) loWord (atIndex unit 256) b0 k acc =
        ((List.range (256 * k)).map fun i => fastEdge unit (atIndex (atIndex unit 256)) (256 * b0 + i)) ++ acc
  | 0, b0, acc, _, _ => by simp [unpackTilesAcc_zero]
  | k + 1, b0, acc, hbd, hp => by
    rw [unpackTilesAcc_succ, fBeq_eq, forceN_eq, seedPowS_eq (atIndex unit 256) b0 (by omega)]
    have hlt := packedTileFast_lt_288_pow8 loWord (atIndex (atIndex unit 256) b0).1
    rw [unpack288TreeAux_spec 8 _ _ hlt,
      unpackTilesAcc_spec hu hm k (b0 + 1) acc (by omega) (fun t h1 h2 => hp t (by omega) (by omega))]
    rw [← List.append_assoc]
    refine congrArg (· ++ acc) ?_
    rw [show (2 ^ 8 : ℕ) = 256 by decide, show 256 * (k + 1) = 256 + 256 * k by ring]
    refine map_range_append _ _ _ 256 (256 * k) ?_ ?_
    · intro i hi
      have hu0 := unpackTile256_getD hu hm b0 i hi (hp b0 le_rfl (by omega))
      rw [unpack288_getD 256 _ i hi] at hu0
      exact hu0
    · intro i
      rw [show 256 * (b0 + 1) + i = 256 * b0 + (256 + i) by ring]


def advanceDLogFast (d jCur : ℕ) (es : List ℕ) : Option (ℕ × List ℕ) :=
  @List.rec ℕ (fun _ => ℕ → Option (ℕ × List ℕ))
    (fun _ => none)
    (fun e0 t ih jCur =>
      match t with
      | [] => none
      | e1 :: rest =>
        if Nat.ble e1 d then
          forceN (Nat.add jCur 1) fun j1 => ih j1
        else if Nat.ble e0 d then some (jCur, e0 :: e1 :: rest)
        else none)
    es jCur


private theorem advanceDLogFast_nil (d jCur : ℕ) :
    advanceDLogFast d jCur [] = none := rfl


private theorem advanceDLogFast_cons_cons (d jCur e0 e1 : ℕ) (rest : List ℕ) :
    advanceDLogFast d jCur (e0 :: e1 :: rest) =
      (if Nat.ble e1 d then forceN (Nat.add jCur 1) fun j1 => advanceDLogFast d j1 (e1 :: rest)
       else if Nat.ble e0 d then some (jCur, e0 :: e1 :: rest)
       else none) := rfl


def buildDLogRevFast (cnt d jCur : ℕ) (es accRev : List ℕ) : Option (List ℕ) :=
  @Nat.rec (fun _ => ℕ → ℕ → List ℕ → List ℕ → Option (List ℕ))
    (fun _ _ _ acc => revListAuxE acc [] some)
    (fun _ ih d jCur es acc =>
      match advanceDLogFast d jCur es with
      | none => none
      | some (j', es') =>
        forceN (Nat.add d 1) fun d1 => forceN j' fun j'' => ih d1 j'' es' (j'' :: acc))
    cnt d jCur es accRev


private theorem buildDLogRevFast_zero (d jCur : ℕ) (es accRev : List ℕ) :
    buildDLogRevFast 0 d jCur es accRev = some accRev.reverse := by
  unfold buildDLogRevFast
  simp only [revListAuxE_eq]; rfl


private theorem buildDLogRevFast_succ (cnt d jCur : ℕ) (es accRev : List ℕ) :
    buildDLogRevFast (cnt + 1) d jCur es accRev =
      match advanceDLogFast d jCur es with
      | none => none
      | some (j', es') =>
        forceN (Nat.add d 1) fun d1 => forceN j' fun j'' => buildDLogRevFast cnt d1 j'' es' (j'' :: accRev) := rfl


theorem advanceDLogFast_sound (unit : ℕ × ℕ) (seed : ℕ → ℕ × ℕ)
    (d : ℕ) (es0 : List ℕ) (off : ℕ)
    (hes0 : ∀ k, k < es0.length → es0.getD k 0 = fastEdge unit seed (off + k))
    (jCur : ℕ) (es : List ℕ) (hj_ge : off ≤ jCur)
    (hes_eq : es = es0.drop (jCur - off))
    {j' : ℕ} {es' : List ℕ}
    (hok : advanceDLogFast d jCur es = some (j', es')) :
    off ≤ j' ∧ j' + 1 < off + es0.length ∧ es' = es0.drop (j' - off) ∧
    fastEdge unit seed j' ≤ d ∧ d < fastEdge unit seed (j' + 1) := by
  induction es generalizing jCur with
  | nil => rw [advanceDLogFast_nil] at hok; cases hok
  | cons e0 t ih =>
    cases t with
    | nil => cases hok
    | cons e1 rest =>
      rw [advanceDLogFast_cons_cons] at hok
      cases h1 : Nat.ble e1 d with
      | true =>
        simp only [h1, ↓reduceIte, forceN_eq] at hok
        have htail : e1 :: rest = es0.drop ((jCur + 1) - off) := by
          rw [show jCur + 1 - off = (jCur - off) + 1 by omega, ← List.drop_drop, ← hes_eq]
          rfl
        exact ih (jCur + 1) (by omega) htail hok
      | false =>
        simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
        cases h0 : Nat.ble e0 d with
        | false => simp [h0] at hok
        | true =>
          simp only [h0, ↓reduceIte] at hok
          injection hok with hpair
          obtain ⟨rfl, rfl⟩ := hpair
          have hlen_drop : 2 ≤ (es0.drop (j' - off)).length := by rw [← hes_eq]; simp
          rw [List.length_drop] at hlen_drop
          have he0_eq : e0 = es0.getD (j' - off) 0 := by
            have : (es0.drop (j' - off)).getD 0 0 = e0 := by rw [← hes_eq]; rfl
            rw [← this, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero, List.getD_eq_getElem?_getD]
          have he1_eq : e1 = es0.getD (j' - off + 1) 0 := by
            have : (es0.drop (j' - off)).getD 1 0 = e1 := by rw [← hes_eq]; rfl
            rw [← this, List.getD_eq_getElem?_getD, List.getElem?_drop, List.getD_eq_getElem?_getD]
          rw [hes0 _ (by omega), show off + (j' - off) = j' by omega] at he0_eq
          rw [hes0 _ (by omega), show off + (j' - off + 1) = j' + 1 by omega] at he1_eq
          have hle0 : e0 ≤ d := Nat.ble_eq.mp h0
          have hgt1 : d < e1 := by
            by_contra hle; rw [Nat.ble_eq.mpr (by omega)] at h1; simp at h1
          exact ⟨hj_ge, by omega, hes_eq, by rw [← he0_eq]; exact hle0, by rw [← he1_eq]; exact hgt1⟩


theorem buildDLogRevFast_sound {M : ℕ} (hM : 0 < M) {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (b0 bHi : ℕ)
    (hp : ∀ t, b0 ≤ t → t < bHi → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (es0 : List ℕ) (off : ℕ)
    (hes0 : ∀ k, k < es0.length → es0.getD k 0 = fastEdge unit (atIndex (atIndex unit 256)) (off + k))
    (hoff : 256 * b0 ≤ off ∧ off + es0.length ≤ 256 * bHi) :
    ∀ count d jCur es accRev tail,
      1 ≤ d →
      off ≤ jCur →
      es = es0.drop (jCur - off) →
      buildDLogRevFast count d jCur es accRev = some tail →
      ∃ tail', tail = accRev.reverse ++ tail' ∧
        tail'.length = count ∧
        ∀ idx < count, tail'.getD idx 0 = logBin M (d + idx) := by
  intro count
  induction count with
  | zero =>
    intro d jCur es accRev tail _ _ _ hok
    rw [buildDLogRevFast_zero] at hok
    injection hok with ht
    subst ht
    exact ⟨[], by simp, rfl, fun idx hidx => by omega⟩
  | succ count ih =>
    intro d jCur es accRev tail hd1 hj_ge hes hok
    rw [buildDLogRevFast_succ] at hok
    cases hadv : advanceDLogFast d jCur es with
    | none => rw [hadv] at hok; cases hok
    | some p =>
      rw [hadv] at hok
      dsimp only at hok
      rw [forceN_eq, forceN_eq] at hok
      obtain ⟨hj'_ge, hj'_lt, hes'_eq, hfe0, hfe1⟩ :=
        advanceDLogFast_sound unit (atIndex (atIndex unit 256)) d es0 off hes0 jCur es hj_ge hes hadv
      have hp0 := hp (p.1 / 256) (by omega) (by omega)
      have hp1 := hp ((p.1 + 1) / 256) (by omega) (by omega)
      have hlog0 : p.1 ≤ logBin M d :=
        (fastEdge_le_index hM hu hm (seedPow_covers hu) (by simpa [tileSize] using hp0) hd1).mp hfe0
      have hlog1 : ¬ (p.1 + 1 ≤ logBin M d) := by
        intro hle
        have hfe_le := (fastEdge_le_index hM hu hm (seedPow_covers hu) (by simpa [tileSize] using hp1) hd1).mpr hle
        omega
      have hp1_eq : p.1 = logBin M d := by omega
      obtain ⟨tail', htail, hlen, hget⟩ := ih (d + 1) p.1 p.2 (p.1 :: accRev) tail (by omega) hj'_ge hes'_eq hok
      refine ⟨p.1 :: tail', by rw [htail]; simp, by simpa using hlen, fun idx hidx => ?_⟩
      cases idx with
      | zero => simpa using hp1_eq
      | succ k =>
        simpa only [List.getD_cons_succ, show d + 1 + k = d + (k + 1) by omega] using hget k (by omega)


def buildDLogListG (ms : List (ℕ × ℕ)) (loWord : ℕ) (tileUnit : ℕ × ℕ) (b0 nTilesDLog dMaxBatch : ℕ) :
    Option (List ℕ) :=
  forcePairsE ms fun ms =>
  forceN ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) fun rIn =>
  forceN ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast) fun oMask =>
  let es := unpackTilesAcc rIn oMask ms loWord tileUnit b0 nTilesDLog []
  match buildDLogRevFast (Nat.sub dMaxBatch 36) 37 (Nat.mul 256 b0) es [] with
  | none => none
  | some t => some (List.replicate 37 0 ++ t)


theorem getD_map_range {α : Type*} (f : ℕ → α) (d : α) (n k : ℕ) (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl


theorem getD_drop_map_range {α : Type*} (f : ℕ → α) (d : α) (n drop k : ℕ) (hk : drop + k < n) :
    (((List.range n).map f).drop drop).getD k d = f (drop + k) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_map, List.getElem?_range hk]
  rfl


theorem buildDLogListG_sound {M : ℕ} (hM : 0 < M) {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (b0 nTilesDLog dMaxBatch : ℕ) {ms : List (ℕ × ℕ)} (hms : ms = mkUnpackMasks 8)
    (hdMax : 37 ≤ dMaxBatch) (hnt : 0 < nTilesDLog) (hbd : b0 + nTilesDLog ≤ 16384)
    (hp : ∀ t, b0 ≤ t → t < b0 + nTilesDLog → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (dLogList : List ℕ) (hd : buildDLogListG ms loWord (atIndex unit 256) b0 nTilesDLog dMaxBatch = some dLogList) :
    dLogList.length = dMaxBatch + 1 ∧
    ∀ d, 37 ≤ d → d ≤ dMaxBatch → dLogList.getD d 0 = logBin M d := by
  unfold buildDLogListG at hd
  rw [forcePairsE_eq, forceN_eq, forceN_eq] at hd
  have hes_eq :
      unpackTilesAcc ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast)
          ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast) ms loWord (atIndex unit 256) b0 nTilesDLog [] =
        ((List.range (256 * nTilesDLog)).map fun i =>
          fastEdge unit (atIndex (atIndex unit 256)) (256 * b0 + i)) := by
    subst hms
    simpa only [List.append_nil] using unpackTilesAcc_spec hu hm nTilesDLog b0 [] hbd hp
  set es :=
    (List.range (256 * nTilesDLog)).map fun i =>
      fastEdge unit (atIndex (atIndex unit 256)) (256 * b0 + i)
  rw [hes_eq] at hd
  have hes_len : es.length = 256 * nTilesDLog := by
    simp [es]
  have h1 : ∀ k, k < es.length → es.getD k 0 = fastEdge unit (atIndex (atIndex unit 256)) (256 * b0 + k) :=
    fun k hk => getD_map_range (fun i => fastEdge unit (atIndex (atIndex unit 256)) (256 * b0 + i)) 0
      (256 * nTilesDLog) k (by rw [← hes_len]; exact hk)
  change (match buildDLogRevFast (dMaxBatch - 36) 37 (256 * b0) es [] with
    | none => none | some t => some (List.replicate 37 0 ++ t)) = some dLogList at hd
  cases hrev : buildDLogRevFast (dMaxBatch - 36) 37 (256 * b0) es [] with
  | none => rw [hrev] at hd; cases hd
  | some t =>
    rw [hrev] at hd
    injection hd with hd_eq
    subst hd_eq
    obtain ⟨tail', htail, hlen, hget⟩ := buildDLogRevFast_sound hM hu hm b0 (b0 + nTilesDLog)
      hp es (256 * b0) h1 ⟨le_rfl, by rw [hes_len]; omega⟩ (dMaxBatch - 36) 37 (256 * b0) es [] t
      (by decide) le_rfl (by simp) hrev
    constructor
    · simp [htail, hlen]; omega
    · intro d hd37 hdhi
      have hidx : (d - 37) < dMaxBatch - 36 := by omega
      rw [htail]
      simp only [List.reverse_nil, List.nil_append]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
      simp only [List.length_replicate]
      rw [← List.getD_eq_getElem?_getD, hget (d - 37) hidx, show 37 + (d - 37) = d by omega]


-- ============================================================
-- 2. Stage 1: Generic Batch Packing, Adaptive Sieve, Binary Split72
-- ============================================================

abbrev B0 : ℕ := 128000000


theorem B0_pos : 1 ≤ B0 := by decide


def edgesWinG (ms : List (ℕ × ℕ)) (loWord : ℕ) (tileUnit : ℕ × ℕ)
    (winTileLo winDrop nTilesWin : ℕ) : List ℕ :=
  forceN ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) fun rIn =>
  forceN ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast) fun oMask =>
  (unpackTilesAcc rIn oMask ms loWord tileUnit winTileLo nTilesWin []).drop winDrop


theorem edgesWinG_sound {M : ℕ} {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (winBase winTileLo winDrop nTilesWin : ℕ) {ms : List (ℕ × ℕ)} (hms : ms = mkUnpackMasks 8)
    (hwb : 1 ≤ winBase) (hwt : winBase - 1 = 256 * winTileLo + winDrop)
    (hbd : winTileLo + nTilesWin ≤ 16384)
    (hp : ∀ t, winTileLo ≤ t → t < winTileLo + nTilesWin → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true) :
    let v := edgesWinG ms loWord (atIndex unit 256) winTileLo winDrop nTilesWin
    v.length = 256 * nTilesWin - winDrop ∧
    ∀ i < 256 * nTilesWin - winDrop, v.getD i 0 = fastEdge unit (atIndex (atIndex unit 256)) (winBase - 1 + i) := by
  dsimp only
  unfold edgesWinG
  rw [forceN_eq, forceN_eq]
  have hsp : unpackTilesAcc ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast)
      ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast) ms loWord (atIndex unit 256) winTileLo nTilesWin [] =
      ((List.range (256 * nTilesWin)).map fun i => fastEdge unit (atIndex (atIndex unit 256)) (256 * winTileLo + i)) ++ [] := by
    subst hms
    exact unpackTilesAcc_spec hu hm nTilesWin winTileLo [] hbd hp
  rw [hsp, List.append_nil]
  constructor
  · simp
  · intro i hi
    rw [getD_drop_map_range _ 0 (256 * nTilesWin) winDrop i (by omega)]
    rw [show 256 * winTileLo + (winDrop + i) = winBase - 1 + i by omega]


def unpack288TreeCPS {A : Type} : List (ℕ × ℕ) → ℕ → List ℕ → (List ℕ → A) → A
  | [], w, acc, k => k (w :: acc)
  | (m, sh) :: rest, w, acc, k =>
    fBeq (Nat.land w m) fun lo =>
    fBeq (Nat.shiftRight w sh) fun hi =>
    unpack288TreeCPS rest hi acc fun acc1 =>
    unpack288TreeCPS rest lo acc1 k


theorem unpack288TreeCPS_eq {A : Type} :
    ∀ (ms : List (ℕ × ℕ)) (w : ℕ) (acc : List ℕ) (k : List ℕ → A),
      unpack288TreeCPS ms w acc k = k (unpack288TreeAux ms w acc)
  | [], w, acc, k => rfl
  | (m, sh) :: rest, w, acc, k => by
    unfold unpack288TreeCPS unpack288TreeAux
    simp only [fBeq_eq, forceN_eq]
    rw [unpack288TreeCPS_eq rest, unpack288TreeCPS_eq rest]


private theorem unpackTilesAcc_snoc (rIn oMask : ℕ) (ms : List (ℕ × ℕ)) (loWord : ℕ) (tileUnit : ℕ × ℕ) :
    ∀ k b acc,
      unpackTilesAcc rIn oMask ms loWord tileUnit b (k + 1) acc =
      unpackTilesAcc rIn oMask ms loWord tileUnit b k
        (unpack288TreeAux ms (packedTileFast rIn oMask loWord (seedPowS tileUnit (b + k)).1) acc)
  | 0, b, acc => by
    rw [unpackTilesAcc_succ, fBeq_eq, forceN_eq, unpackTilesAcc_zero, unpackTilesAcc_zero, Nat.add_zero]
  | k + 1, b, acc => by
    rw [unpackTilesAcc_succ, fBeq_eq, forceN_eq]
    have ih := unpackTilesAcc_snoc rIn oMask ms loWord tileUnit k (Nat.add b 1) acc
    rw [ih]
    rw [unpackTilesAcc_succ, fBeq_eq, forceN_eq]
    have hadd : Nat.add b 1 + k = b + (k + 1) := by change (b + 1) + k = b + (k + 1); omega
    rw [hadd]


def unpackTilesStrict {A : Type} (rIn oMask : ℕ) (ms : List (ℕ × ℕ)) (loWord : ℕ) (tileUnit : ℕ × ℕ)
    (b k : ℕ) (acc : List ℕ) (f : List ℕ → A) : A :=
  @Nat.rec (fun _ => List ℕ → A)
    (fun a => f a)
    (fun i ih a =>
      fBeq (packedTileFast rIn oMask loWord (seedPowS tileUnit (Nat.add b i)).1) fun pw =>
      unpack288TreeCPS ms pw a ih)
    k acc


theorem unpackTilesStrict_eq {A : Type} (rIn oMask : ℕ) (ms : List (ℕ × ℕ)) (loWord : ℕ) (tileUnit : ℕ × ℕ) :
    ∀ k b acc (f : List ℕ → A),
      unpackTilesStrict rIn oMask ms loWord tileUnit b k acc f =
      f (unpackTilesAcc rIn oMask ms loWord tileUnit b k acc)
  | 0, b, acc, f => rfl
  | k + 1, b, acc, f => by
    change fBeq (packedTileFast rIn oMask loWord (seedPowS tileUnit (Nat.add b k)).1) (fun pw =>
      unpack288TreeCPS ms pw acc (fun a => unpackTilesStrict rIn oMask ms loWord tileUnit b k a f)) = _
    rw [fBeq_eq, unpack288TreeCPS_eq, unpackTilesStrict_eq]
    rw [show Nat.add b k = b + k from rfl, unpackTilesAcc_snoc]


def dropStrict {A : Type} (n : ℕ) (xs : List ℕ) (f : List ℕ → A) : A :=
  @Nat.rec (fun _ => List ℕ → A)
    (fun l => f l)
    (fun _ ih l => match l with | [] => f [] | _ :: t => ih t)
    n xs


theorem dropStrict_eq {A : Type} : ∀ n (xs : List ℕ) (f : List ℕ → A), dropStrict n xs f = f (xs.drop n)
  | 0, xs, f => rfl
  | n + 1, [], f => rfl
  | n + 1, _ :: xs, f => dropStrict_eq n xs f


def edgesWinGStrict {A : Type} (ms : List (ℕ × ℕ)) (loWord : ℕ) (tileUnit : ℕ × ℕ)
    (winTileLo winDrop nTilesWin : ℕ) (f : List ℕ → A) : A :=
  forcePairsE ms fun ms =>
  forceN ((Nat.sub (Nat.shiftLeft 1 224) 1) * repFast) fun rIn =>
  forceN ((Nat.sub (Nat.shiftLeft 1 48) 1) * repFast) fun oMask =>
  unpackTilesStrict rIn oMask ms loWord tileUnit winTileLo nTilesWin [] fun raw =>
  dropStrict winDrop raw f


theorem edgesWinGStrict_eq {A : Type} (ms : List (ℕ × ℕ)) (loWord : ℕ) (tileUnit : ℕ × ℕ)
    (winTileLo winDrop nTilesWin : ℕ) (f : List ℕ → A) :
    edgesWinGStrict ms loWord tileUnit winTileLo winDrop nTilesWin f =
    f (edgesWinG ms loWord tileUnit winTileLo winDrop nTilesWin) := by
  unfold edgesWinGStrict edgesWinG
  rw [forcePairsE_eq, forceN_eq, forceN_eq, forceN_eq, forceN_eq, unpackTilesStrict_eq, dropStrict_eq]


theorem cellCount_le_div_succ (q s n a : ℕ) (hq : 0 < q) :
    cellCount q s n a ≤ n / q + 1 := by
  unfold cellCount
  have hsub : (Finset.range n).filter (fun r => (s + r).Coprime wheel ∧ (s + r) % q = a) ⊆
      (Finset.range n).filter (fun r => (s + r) % q = a) := fun r hr => by
    have := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨this.1, this.2.2⟩
  refine (Finset.card_le_card hsub).trans ?_
  have hcard : ((Finset.range n).filter (fun r => (s + r) % q = a)).card ≤ (Finset.range (n / q + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun r => r / q) ?_ ?_
    · intro r hr
      have hrn : r < n := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hrn.le))
    · intro r1 hr1 r2 hr2 heq
      have h1 := (Finset.mem_filter.mp hr1).2
      have h2 := (Finset.mem_filter.mp hr2).2
      have hd1 := Nat.div_add_mod r1 q
      have hd2 := Nat.div_add_mod r2 q
      have heq_m : (s + r1 % q) % q = (s + r2 % q) % q := by
        have hm1 : (s + r1) % q = (s + r1 % q) % q := by simp [Nat.add_mod]
        have hm2 : (s + r2) % q = (s + r2 % q) % q := by simp [Nat.add_mod]
        omega
      have hu1 : r1 % q < q := Nat.mod_lt r1 hq
      have hu2 : r2 % q < q := Nat.mod_lt r2 hq
      have hmod_u : r1 % q = r2 % q := by
        have hcong : Nat.ModEq q (s + r1 % q) (s + r2 % q) := heq_m
        have := Nat.ModEq.add_left_cancel' s hcong
        change (r1 % q) % q = (r2 % q) % q at this
        rwa [Nat.mod_eq_of_lt hu1, Nat.mod_eq_of_lt hu2] at this
      have heq' : q * (r1 / q) = q * (r2 / q) := congrArg (q * ·) heq
      omega
  simpa using hcard


def portF (a p s n : ℕ) : ℕ :=
  let o := Nat.mod s p
  Nat.shiftRight (Nat.land a (Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 (Nat.add o n))) 1)) (Nat.mul 8 o)


def segF (v1 v2 v3 s n : ℕ) : ℕ :=
  Nat.land (Nat.land (portF v1 20677 s n) (portF v2 4199 s n)) (portF v3 2310 s n)


theorem segF_eq_sieved (s n : ℕ) (hn : n ≤ cap) :
    segF a1.val a2.val a3.val s n = sievedWord s n := by
  rw [← Bmor10797aCore.WheelSheets.segment_eq_sieved s n hn]
  unfold Bmor10797aCore.WheelSheets.segment
  simp only [hn, ↓reduceIte]
  rfl


def clampEdge (e : ℕ) : ℕ := Nat.min B0 (Nat.sub e 1)


theorem clampEdge_mono {a b : ℕ} (h : a ≤ b) : clampEdge a ≤ clampEdge b :=
  min_le_min le_rfl (Nat.sub_le_sub_right h 1)


def cellSpecWord (q modMask off24 s z : ℕ) : ℕ :=
  Nat.shiftLeft (Nat.shiftRight (foldCellFast q modMask s z) 8) off24


def packBatchCell (ps : List (ℕ × ℕ × ℕ)) (s z : ℕ) : ℕ :=
  ps.foldl (fun acc t => Nat.add acc (cellSpecWord t.1 t.2.1 t.2.2 s z)) 0


theorem foldCellFast_lt (q s z : ℕ) (hq : 0 < q) :
    foldCellFast q (Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1) s z < 2 ^ (8 * q) := by
  unfold foldCellFast
  split_ifs
  · exact Nat.two_pow_pos _
  · rw [sl_eq, one_mul]
    change 2 ^ (8 * (s % q)) < 2 ^ (8 * q)
    exact Nat.pow_lt_pow_right (by decide) (by have := Nat.mod_lt s hq; omega)
  · have hm0 : 0 < Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1 := by
      change 0 < (1 <<< (8 * q)) - 1
      rw [Nat.shiftLeft_eq, one_mul]
      exact Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by decide))
    refine (Nat.mod_lt _ hm0).trans_le ?_
    change (1 <<< (8 * q)) - 1 ≤ 2 ^ (8 * q)
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.sub_le _ 1


def group24 (q s n g : ℕ) : ℕ :=
  let r0 := 3 * g + 1
  let c0 := if r0 < q then cellCount q s n r0 else 0
  let c1 := if r0 + 1 < q then cellCount q s n (r0 + 1) else 0
  let c2 := if r0 + 2 < q then cellCount q s n (r0 + 2) else 0
  c0 + 2 ^ 8 * c1 + 2 ^ 16 * c2


theorem group24_lt (q s n g : ℕ) (hc : ∀ a < q, cellCount q s n a < 256) :
    group24 q s n g < 2 ^ 24 := by
  unfold group24
  dsimp only
  have h0 : (if 3 * g + 1 < q then cellCount q s n (3 * g + 1) else 0) < 256 := by
    split_ifs with h; exact hc _ h; decide
  have h1 : (if 3 * g + 1 + 1 < q then cellCount q s n (3 * g + 1 + 1) else 0) < 256 := by
    split_ifs with h; exact hc _ h; decide
  have h2 : (if 3 * g + 1 + 2 < q then cellCount q s n (3 * g + 1 + 2) else 0) < 256 := by
    split_ifs with h; exact hc _ h; decide
  have h8 : (2 : ℕ) ^ 8 = 256 := by decide
  have h16 : (2 : ℕ) ^ 16 = 65536 := by decide
  have h24 : (2 : ℕ) ^ 24 = 16777216 := by decide
  rw [h8, h16, h24]
  omega


theorem shr8_foldCell_eq_group24 (q s n : ℕ) (hq : 1 < q)
    (hc : ∀ a < q, cellCount q s n a < 255) :
    (foldCellFast q (Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1) s (sievedWord s n)) >>> 8 =
      word (2 ^ 24) ((q + 1) / 3) (group24 q s n) := by
  have hfold : foldCellFast q (Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1) s (sievedWord s n) =
      word (2 ^ 8) q (cellCount q s n) := by
    change foldCellFast q ((1 <<< (8 * q)) - 1) s (sievedWord s n) = _
    rw [Nat.shiftLeft_eq, one_mul]
    exact foldCellFast_eq q s n (by omega) hc
  rw [hfold]
  have hlt8 : ∀ a < q, cellCount q s n a < 2 ^ 8 := fun a ha => (hc a ha).trans (by decide)
  have hq_split : q = 1 + (q - 1) := by omega
  have hshr : (word (2 ^ 8) q (cellCount q s n)) >>> 8 =
      word (2 ^ 8) (q - 1) (fun r => cellCount q s n (r + 1)) := by
    conv_lhs => arg 1; arg 2; rw [hq_split]
    simpa [Nat.mul_one, add_comm] using
      shiftRight_mul_word_split 8 1 (q - 1) (cellCount q s n) (fun r hr => hlt8 r (by omega))
  rw [hshr]
  set G := (q + 1) / 3
  have hq_le : q - 1 ≤ 3 * G := by dsimp [G]; omega
  have hext : word (2 ^ 8) (q - 1) (fun r => cellCount q s n (r + 1)) =
      word (2 ^ 8) (3 * G) (fun r => if r + 1 < q then cellCount q s n (r + 1) else 0) := by
    rw [word_congr (2 ^ 8) (q - 1) _ (fun r => if r + 1 < q then cellCount q s n (r + 1) else 0)
      (fun r hr => (ite_eq_left (by omega)).symm)]
    exact word_zero_tail (2 ^ 8) (q - 1) (3 * G) (fun r => if r + 1 < q then cellCount q s n (r + 1) else 0) hq_le
      (fun k hk _ => by simp only [ite_eq_right_iff]; intro h; omega)
  rw [hext]
  clear hfold hshr hext
  induction G with
  | zero => simp [word]
  | succ k ih =>
    rw [Nat.mul_succ, word_split (2 ^ 8) (3 * k) 3, word_split (2 ^ 24) k 1, ih]
    refine congrArg₂ (· + ·) rfl ?_
    rw [← pow_mul, ← pow_mul]
    have hp : 2 ^ (8 * (3 * k)) = 2 ^ (24 * k) := by ring_nf
    rw [hp]
    refine congrArg (2 ^ (24 * k) * ·) ?_
    simp only [word, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      pow_zero, pow_one, mul_one, zero_add]
    unfold group24
    ring_nf


def specsContig (cur : ℕ) : List (ℕ × ℕ × ℕ) → Prop
  | [] => True
  | (q, bg, gi) :: rest => 1 < q ∧ bg = cur ∧ gi = (q + 1) / 3 ∧ specsContig (cur + gi) rest


def checkSpecsAux (cur : ℕ) : List (ℕ × ℕ × ℕ) → ℕ → Bool
  | [], G => Nat.beq cur G
  | (q, bg, gi) :: rest, G =>
    Nat.blt 1 q && Nat.beq bg cur && Nat.beq gi (Nat.div (Nat.add q 1) 3) &&
    checkSpecsAux (Nat.add cur gi) rest G


theorem checkSpecsAux_sound (cur : ℕ) (specs : List (ℕ × ℕ × ℕ)) (G : ℕ)
    (hok : checkSpecsAux cur specs G = true) :
    specsContig cur specs ∧
    cur + (specs.map (fun t => t.2.2)).sum = G := by
  induction specs generalizing cur with
  | nil =>
    unfold checkSpecsAux at hok
    simp [specsContig, Nat.beq_eq.mp hok]
  | cons hd rest ih =>
    rcases hd with ⟨q, bg, gi⟩
    unfold checkSpecsAux at hok
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hok
    obtain ⟨⟨⟨hq, hbg⟩, hgi⟩, hrest⟩ := hok
    obtain ⟨hc, hsum⟩ := ih (cur + gi) hrest
    refine ⟨⟨hq, hbg, hgi, hc⟩, ?_⟩
    simp only [List.map_cons, List.sum_cons]
    omega


def batchGroupCell (specs : List (ℕ × ℕ × ℕ)) (s n g : ℕ) : ℕ :=
  match specs with
  | [] => 0
  | (q, bg, gi) :: rest =>
    if g < bg + gi then if bg ≤ g then group24 q s n (g - bg) else 0
    else batchGroupCell rest s n g


theorem specsContig_bg_ge (cur : ℕ) (specs : List (ℕ × ℕ × ℕ)) (hc : specsContig cur specs)
    {q bg gi : ℕ} (hm : (q, bg, gi) ∈ specs) : cur ≤ bg := by
  induction specs generalizing cur with
  | nil => simp at hm
  | cons hd rest ih =>
    rcases hd with ⟨q0, bg0, gi0⟩
    rcases hc with ⟨_, hbg0, _, hcre⟩
    rcases List.mem_cons.mp hm with h1 | h2
    · cases h1; exact le_of_eq hbg0.symm
    · exact le_trans (Nat.le_add_right cur gi0) (ih (cur + gi0) hcre h2)


theorem batchGroupCell_spec (cur : ℕ) (specs : List (ℕ × ℕ × ℕ))
    (hc : specsContig cur specs) (s n : ℕ) :
    ∀ g, (g < cur → batchGroupCell specs s n g = 0) ∧
    (∀ q bg gi, (q, bg, gi) ∈ specs → bg ≤ g → g < bg + gi →
      batchGroupCell specs s n g = group24 q s n (g - bg)) := by
  induction specs generalizing cur with
  | nil => intro g; simp [batchGroupCell]
  | cons hd rest ih =>
    rcases hd with ⟨q0, bg0, gi0⟩
    rcases hc with ⟨_, hbg0, _, hcre⟩
    intro g
    have ihr := ih (cur + gi0) hcre g
    constructor
    · intro hlt
      unfold batchGroupCell
      rw [ite_eq_left (by omega), ite_eq_right (by omega)]
    · intro q bg gi hmem hbg hlt
      rcases List.mem_cons.mp hmem with hhead | htail
      · cases hhead
        unfold batchGroupCell
        rw [ite_eq_left hlt, ite_eq_left hbg]
      · have hge := specsContig_bg_ge (cur + gi0) rest hcre htail
        unfold batchGroupCell
        rw [ite_eq_right (by omega)]
        exact ihr.2 q bg gi htail hbg hlt


theorem packBatchCell_eq (specs : List (ℕ × ℕ × ℕ)) (cur s n : ℕ)
    (hc : specsContig cur specs) (hn : n ≤ cap)
    (hc255 : ∀ q bg gi, (q, bg, gi) ∈ specs → ∀ a < q, cellCount q s n a < 255) :
    ∀ acc,
    (specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg)).foldl
      (fun a t => Nat.add a (cellSpecWord t.1 t.2.1 t.2.2 s (segF a1.val a2.val a3.val s n))) acc =
    acc + (2 ^ (24 * cur)) *
      word (2 ^ 24) (specs.map fun t => t.2.2).sum (fun g => batchGroupCell specs s n (cur + g)) := by
  induction specs generalizing cur with
  | nil => intro acc; simp [word]
  | cons hd rest ih =>
    rcases hd with ⟨q0, bg0, gi0⟩
    rcases hc with ⟨hq0, hbg0, hgi0, hcre⟩
    intro acc
    simp only [List.map_cons, List.foldl_cons, List.sum_cons]
    have hcell : cellSpecWord q0 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q0)) 1) (Nat.mul 24 cur)
        s (segF a1.val a2.val a3.val s n) =
        2 ^ (24 * cur) * word (2 ^ 24) ((q0 + 1) / 3) (group24 q0 s n) := by
      unfold cellSpecWord
      rw [segF_eq_sieved s n hn]
      change ((foldCellFast q0 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q0)) 1) s (sievedWord s n)) >>> 8) <<< (24 * cur) = _
      rw [shr8_foldCell_eq_group24 q0 s n hq0 (hc255 q0 bg0 gi0 List.mem_cons_self),
        Nat.shiftLeft_eq, mul_comm _ (2 ^ (24 * cur))]
    have ih' := ih (cur + gi0) hcre (fun q bg gi hm => hc255 q bg gi (List.mem_cons_of_mem _ hm))
      (Nat.add acc (cellSpecWord q0 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q0)) 1) (Nat.mul 24 bg0) s (segF a1.val a2.val a3.val s n)))
    rw [ih', hbg0, hgi0] at *
    change acc + cellSpecWord q0 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q0)) 1) (Nat.mul 24 cur) s (segF a1.val a2.val a3.val s n) +
      2 ^ (24 * (cur + (q0 + 1) / 3)) * _ = _
    have hp24 : (2 ^ 24) ^ ((q0 + 1) / 3) = 2 ^ (24 * ((q0 + 1) / 3)) := by rw [← pow_mul]
    have hexp : 2 ^ (24 * (cur + (q0 + 1) / 3)) = 2 ^ (24 * cur) * (2 ^ 24) ^ ((q0 + 1) / 3) := by
      rw [Nat.mul_add, pow_add, ← hp24]
    rw [hcell, Nat.add_assoc, hexp, word_split (2 ^ 24) ((q0 + 1) / 3) (rest.map fun t => t.2.2).sum]
    have hw1 : word (2 ^ 24) ((q0 + 1) / 3) (group24 q0 s n) =
        word (2 ^ 24) ((q0 + 1) / 3) (fun g => batchGroupCell ((q0, cur, (q0 + 1) / 3) :: rest) s n (cur + g)) := by
      apply word_congr; intro g hg
      unfold batchGroupCell
      rw [ite_eq_left (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
    have hw2 : word (2 ^ 24) (rest.map fun t => t.2.2).sum (fun g => batchGroupCell rest s n (cur + (q0 + 1) / 3 + g)) =
        word (2 ^ 24) (rest.map fun t => t.2.2).sum (fun g => batchGroupCell ((q0, cur, (q0 + 1) / 3) :: rest) s n (cur + ((q0 + 1) / 3 + g))) := by
      apply word_congr; intro g _
      conv_rhs => unfold batchGroupCell; rw [ite_eq_right (by omega), ← Nat.add_assoc]
    rw [hbg0, hgi0, hw1, hw2]
    ring



theorem sievedWord_lt (s n : ℕ) : sievedWord s n < 2 ^ (8 * n) := by
  unfold sievedWord
  exact word_lt_two_pow 8 n _ (fun r _ => by split_ifs <;> decide)


theorem sievedWord_split (s a b : ℕ) :
    sievedWord s (a + b) = sievedWord s a + sievedWord (s + a) b * 2 ^ (8 * a) := by
  unfold sievedWord
  rw [word_split (2 ^ 8) a b, ← pow_mul, mul_comm (2 ^ (8 * a))]
  refine congrArg₂ (· + ·) rfl (congrArg (· * 2 ^ (8 * a)) ?_)
  apply word_congr; intro r _
  rw [Nat.add_assoc]


theorem evalBlock_concat (wTot d : ℕ) (f : ℕ → ℕ)
    (hf : ∀ k < 2 ^ (d + 1), f k < 2 ^ wTot) :
    word (2 ^ wTot) (2 ^ d) f +
      word (2 ^ wTot) (2 ^ d) (fun k => f (k + 2 ^ d)) * 2 ^ (wTot * 2 ^ d) =
      word (2 ^ wTot) (2 ^ (d + 1)) f := by
  rw [Nat.pow_succ', show 2 * 2 ^ d = 2 ^ d + 2 ^ d by ring, word_split (2 ^ wTot) (2 ^ d) (2 ^ d),
    ← pow_mul, mul_comm (2 ^ (wTot * 2 ^ d))]
  refine congrArg₂ (· + ·) rfl (congrArg (· * 2 ^ (wTot * 2 ^ d)) ?_)
  apply word_congr; intro k _
  rw [Nat.add_comm]


theorem batchGroupCell_lt (specs : List (ℕ × ℕ × ℕ)) (s n g : ℕ)
    (hc256 : ∀ q bg gi, (q, bg, gi) ∈ specs → ∀ a < q, cellCount q s n a < 256) :
    batchGroupCell specs s n g < 2 ^ 24 := by
  induction specs with
  | nil => simp [batchGroupCell]
  | cons hd rest ih =>
    rcases hd with ⟨q0, bg0, gi0⟩
    unfold batchGroupCell
    split_ifs
    · exact group24_lt q0 s n (g - bg0) (hc256 q0 bg0 gi0 List.mem_cons_self)
    · decide
    · exact ih (fun q bg gi hm => hc256 q bg gi (List.mem_cons_of_mem _ hm))


theorem packBatchCell_lt {s n : ℕ} (ps : List (ℕ × ℕ × ℕ)) (specs : List (ℕ × ℕ × ℕ)) (n72 : ℕ)
    (hps : ps = specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
    (hc : specsContig 0 specs) (hG : (specs.map fun t => t.2.2).sum ≤ 3 * n72)
    (hn : n ≤ cap) (hc255 : ∀ q bg gi, (q, bg, gi) ∈ specs → ∀ a < q, cellCount q s n a < 255) :
    packBatchCell ps s (sievedWord s n) < 2 ^ (72 * n72) := by
  unfold packBatchCell
  rw [hps, ← segF_eq_sieved s n hn, packBatchCell_eq specs 0 s n hc hn hc255 0]
  simp only [Nat.mul_zero, pow_zero, zero_add, one_mul]
  have hc256 : ∀ q bg gi, (q, bg, gi) ∈ specs → ∀ a < q, cellCount q s n a < 256 := fun q bg gi hm a ha =>
    (hc255 q bg gi hm a ha).trans (by decide)
  have hltG : word (2 ^ 24) (specs.map fun t => t.2.2).sum (fun g => batchGroupCell specs s n g) <
      2 ^ (24 * (specs.map fun t => t.2.2).sum) :=
    word_lt_two_pow 24 _ _ (fun g _ => batchGroupCell_lt specs s n g hc256)
  exact hltG.trans_le (Nat.pow_le_pow_right (by decide) (by omega))


def evalSubTree (ps : List (ℕ × ℕ × ℕ)) (maxSpan wTot m48 : ℕ)
    (d pw eS eE z : ℕ) : Option ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ → ℕ → ℕ → Option ℕ)
    (fun _ eS eE z =>
      let n := Nat.sub eE eS
      if Nat.ble n maxSpan then
        some (if Nat.beq z 0 then 0 else packBatchCell ps (Nat.add eS 1) z)
      else none)
    (fun d ih pw eS eE z =>
      if Nat.beq z 0 then
        if Nat.ble (Nat.sub eE eS) maxSpan then some 0 else
          let half := Nat.shiftLeft 1 d
          let pwHi := Nat.shiftRight pw (Nat.mul 288 half)
          fBeq pwHi fun pwHi' =>
          let eMid := clampEdge (Nat.land pwHi' m48)
          fBeq eMid fun eMid' =>
          match ih pw eS eMid' 0, ih pwHi' eMid' eE 0 with
          | some _, some _ => some 0
          | _, _ => none
      else
        let half := Nat.shiftLeft 1 d
        let pwHi := Nat.shiftRight pw (Nat.mul 288 half)
        fBeq pwHi fun pwHi' =>
        let eMid := clampEdge (Nat.land pwHi' m48)
        fBeq eMid fun eMid' =>
        let bits := Nat.mul 8 (Nat.sub eMid' eS)
        let zLo := Nat.land z (Nat.sub (Nat.shiftLeft 1 bits) 1)
        let zHi := Nat.shiftRight z bits
        fBeq zLo fun zLo' => fBeq zHi fun zHi' =>
        match ih pw eS eMid' zLo', ih pwHi' eMid' eE zHi' with
        | some lo, some hi =>
          fBeq lo fun lo' => fBeq hi fun hi' =>
          some (if Nat.beq hi' 0 then lo' else Nat.add lo' (Nat.shiftLeft hi' (Nat.mul wTot half)))
        | _, _ => none)
    d pw eS eE z


private theorem evalSubTree_zero (ps : List (ℕ × ℕ × ℕ)) (maxSpan wTot m48 pw eS eE z : ℕ) :
    evalSubTree ps maxSpan wTot m48 0 pw eS eE z =
      (if Nat.ble (Nat.sub eE eS) maxSpan then
        some (if Nat.beq z 0 then 0 else packBatchCell ps (Nat.add eS 1) z)
       else none) := rfl


private theorem evalSubTree_succ (ps : List (ℕ × ℕ × ℕ)) (maxSpan wTot m48 d pw eS eE z : ℕ) :
    evalSubTree ps maxSpan wTot m48 (d + 1) pw eS eE z =
      (if Nat.beq z 0 then
        if Nat.ble (Nat.sub eE eS) maxSpan then some 0 else
          let half := Nat.shiftLeft 1 d
          let pwHi := Nat.shiftRight pw (Nat.mul 288 half)
          fBeq pwHi fun pwHi' =>
          let eMid := clampEdge (Nat.land pwHi' m48)
          fBeq eMid fun eMid' =>
          match evalSubTree ps maxSpan wTot m48 d pw eS eMid' 0,
                evalSubTree ps maxSpan wTot m48 d pwHi' eMid' eE 0 with
          | some _, some _ => some 0
          | _, _ => none
      else
        let half := Nat.shiftLeft 1 d
        let pwHi := Nat.shiftRight pw (Nat.mul 288 half)
        fBeq pwHi fun pwHi' =>
        let eMid := clampEdge (Nat.land pwHi' m48)
        fBeq eMid fun eMid' =>
        let bits := Nat.mul 8 (Nat.sub eMid' eS)
        let zLo := Nat.land z (Nat.sub (Nat.shiftLeft 1 bits) 1)
        let zHi := Nat.shiftRight z bits
        fBeq zLo fun zLo' => fBeq zHi fun zHi' =>
        match evalSubTree ps maxSpan wTot m48 d pw eS eMid' zLo',
              evalSubTree ps maxSpan wTot m48 d pwHi' eMid' eE zHi' with
        | some lo, some hi =>
          fBeq lo fun lo' => fBeq hi fun hi' =>
          some (if Nat.beq hi' 0 then lo' else Nat.add lo' (Nat.shiftLeft hi' (Nat.mul wTot half)))
        | _, _ => none) := rfl


def evalBlockAdaptive (ps : List (ℕ × ℕ × ℕ)) (maxSpan wTot a1v a2v a3v m48 : ℕ)
    (d pw eS eE : ℕ) : Option ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ → ℕ → Option ℕ)
    (fun pw eS eE =>
      if Nat.beq eS eE then some 0
      else if Nat.ble (Nat.sub eE eS) cap then
        fBeq (segF a1v a2v a3v (Nat.add eS 1) (Nat.sub eE eS)) fun z =>
        evalSubTree ps maxSpan wTot m48 0 pw eS eE z
      else none)
    (fun d' ih pw eS eE =>
      if Nat.beq eS eE then some 0
      else if Nat.ble (Nat.sub eE eS) cap then
        fBeq (segF a1v a2v a3v (Nat.add eS 1) (Nat.sub eE eS)) fun z =>
        evalSubTree ps maxSpan wTot m48 (Nat.add d' 1) pw eS eE z
      else
        let half := Nat.shiftLeft 1 d'
        let pwHi := Nat.shiftRight pw (Nat.mul 288 half)
        fBeq pwHi fun pwHi' =>
        let eMid := clampEdge (Nat.land pwHi' m48)
        fBeq eMid fun eMid' =>
        match ih pw eS eMid', ih pwHi' eMid' eE with
        | some lo, some hi =>
          fBeq lo fun lo' => fBeq hi fun hi' =>
          some (if Nat.beq hi' 0 then lo' else Nat.add lo' (Nat.shiftLeft hi' (Nat.mul wTot half)))
        | _, _ => none)
    d pw eS eE


private theorem evalBlockAdaptive_zero (ps : List (ℕ × ℕ × ℕ)) (maxSpan wTot a1v a2v a3v m48 pw eS eE : ℕ) :
    evalBlockAdaptive ps maxSpan wTot a1v a2v a3v m48 0 pw eS eE =
      (if Nat.beq eS eE then some 0
       else if Nat.ble (Nat.sub eE eS) cap then
         fBeq (segF a1v a2v a3v (Nat.add eS 1) (Nat.sub eE eS)) fun z =>
         evalSubTree ps maxSpan wTot m48 0 pw eS eE z
       else none) := rfl


private theorem evalBlockAdaptive_succ (ps : List (ℕ × ℕ × ℕ)) (maxSpan wTot a1v a2v a3v m48 d' pw eS eE : ℕ) :
    evalBlockAdaptive ps maxSpan wTot a1v a2v a3v m48 (d' + 1) pw eS eE =
      (if Nat.beq eS eE then some 0
       else if Nat.ble (Nat.sub eE eS) cap then
         fBeq (segF a1v a2v a3v (Nat.add eS 1) (Nat.sub eE eS)) fun z =>
         evalSubTree ps maxSpan wTot m48 (Nat.add d' 1) pw eS eE z
       else
         let half := Nat.shiftLeft 1 d'
         let pwHi := Nat.shiftRight pw (Nat.mul 288 half)
         fBeq pwHi fun pwHi' =>
         let eMid := clampEdge (Nat.land pwHi' m48)
         fBeq eMid fun eMid' =>
         match evalBlockAdaptive ps maxSpan wTot a1v a2v a3v m48 d' pw eS eMid',
               evalBlockAdaptive ps maxSpan wTot a1v a2v a3v m48 d' pwHi' eMid' eE with
         | some lo, some hi =>
           fBeq lo fun lo' => fBeq hi fun hi' =>
           some (if Nat.beq hi' 0 then lo' else Nat.add lo' (Nat.shiftLeft hi' (Nat.mul wTot half)))
         | _, _ => none) := rfl


theorem foldCellFast_zero (q modMask s : ℕ) : foldCellFast q modMask s 0 = 0 := by
  unfold foldCellFast; simp


theorem packBatchCell_zero (ps : List (ℕ × ℕ × ℕ)) (s : ℕ) :
    packBatchCell ps s 0 = 0 := by
  unfold packBatchCell
  suffices ∀ acc, List.foldl (fun a t => Nat.add a (cellSpecWord t.1 t.2.1 t.2.2 s 0)) acc ps = acc from this 0
  induction ps with
  | nil => intro acc; rfl
  | cons hd rest ih =>
    intro acc
    simp only [List.foldl_cons, cellSpecWord, foldCellFast_zero]
    change List.foldl (fun a t => Nat.add a (cellSpecWord t.1 t.2.1 t.2.2 s 0))
      (acc + ((0 >>> 8) <<< hd.2.2)) rest = acc
    have hz : ((0 >>> 8) <<< hd.2.2) = 0 := by
      simp [Nat.zero_shiftRight, Nat.shiftLeft_zero]
    rw [hz, Nat.add_zero]
    exact ih acc


theorem evalSubTree_zero_of_const {ps : List (ℕ × ℕ × ℕ)} {maxSpan wTot m48 : ℕ}
    (d pw eS eE res : ℕ) (hz : evalSubTree ps maxSpan wTot m48 d pw eS eE 0 = some res) :
    res = 0 := by
  induction d generalizing pw eS eE res with
  | zero =>
    rw [evalSubTree_zero] at hz
    by_cases hble : Nat.ble (Nat.sub eE eS) maxSpan = true
    · rw [if_pos hble] at hz
      injection hz with hr
      simpa using hr.symm
    · rw [if_neg hble] at hz
      cases hz
  | succ d ih =>
    rw [evalSubTree_succ] at hz
    change (if Nat.beq 0 0 = true then _ else _) = some res at hz
    simp only [Nat.beq_eq, ↓reduceIte] at hz
    by_cases hble : Nat.ble (Nat.sub eE eS) maxSpan = true
    · rw [if_pos hble] at hz
      injection hz with hr
      exact hr.symm
    · rw [if_neg hble] at hz
      simp only [fBeq_eq] at hz
      cases h1 : evalSubTree ps maxSpan wTot m48 d pw eS _ 0 with
      | none => rw [h1] at hz; cases hz
      | some v1 =>
        rw [h1] at hz
        cases h2 : evalSubTree ps maxSpan wTot m48 d _ _ eE 0 with
        | none => rw [h2] at hz; cases hz
        | some v2 => rw [h2] at hz; injection hz with hr; exact hr.symm


theorem word_packZero (wTot N : ℕ) (e0 : ℕ) (f : ℕ → ℕ)
    (hconst : ∀ k < N, clampEdge (f k) = e0) (eEnd : ℕ) (he : e0 = eEnd)
    (ps : List (ℕ × ℕ × ℕ)) :
    word (2 ^ wTot) N (fun k =>
      let ea := clampEdge (f k)
      let eb := if k + 1 < N then clampEdge (f (k + 1)) else eEnd
      if eb - ea = 0 then 0 else packBatchCell ps (ea + 1) (sievedWord (ea + 1) (eb - ea))) = 0 := by
  unfold word
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  dsimp only
  have ha := hconst k hk'
  have hb : (if k + 1 < N then clampEdge (f (k + 1)) else eEnd) = e0 := by
    split_ifs with h1; exact hconst (k + 1) h1; exact he.symm
  rw [ha, hb, Nat.sub_self]
  simp


theorem evalSubTree_eq (ps specs : List (ℕ × ℕ × ℕ)) (maxSpan wTot n72 m48 : ℕ)
    (hps : ps = specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
    (hc : specsContig 0 specs) (hwTot : wTot = 72 * n72) (hG : (specs.map fun t => t.2.2).sum ≤ 3 * n72)
    (hspanCap : maxSpan ≤ cap) (hqSpan : ∀ q bg gi, (q, bg, gi) ∈ specs → maxSpan ≤ 253 * q)
    (hm48 : m48 = 2 ^ 48 - 1) (f : ℕ → ℕ) :
    ∀ d idx pw eEnd res,
      (∀ k < 2 ^ d, (pw >>> (288 * k)) % 2 ^ 288 = f (idx + k)) →
      (∀ k < 2 ^ d, f (idx + k) < 2 ^ 48) →
      (∀ k, k + 1 < 2 ^ d → clampEdge (f (idx + k)) ≤ clampEdge (f (idx + k + 1))) →
      clampEdge (f (idx + (2 ^ d - 1))) ≤ eEnd →
      eEnd - clampEdge (f idx) ≤ cap →
      evalSubTree ps maxSpan wTot m48 d pw (clampEdge (f idx)) eEnd
        (sievedWord (clampEdge (f idx) + 1) (eEnd - clampEdge (f idx))) = some res →
      res = word (2 ^ wTot) (2 ^ d) (fun k =>
        let e0 := clampEdge (f (idx + k))
        let e1 := if k + 1 < 2 ^ d then clampEdge (f (idx + k + 1)) else eEnd
        if e1 - e0 = 0 then 0 else packBatchCell ps (e0 + 1) (sievedWord (e0 + 1) (e1 - e0))) ∧
      (∀ k < 2 ^ d,
        let e0 := clampEdge (f (idx + k))
        let e1 := if k + 1 < 2 ^ d then clampEdge (f (idx + k + 1)) else eEnd
        e1 - e0 ≤ maxSpan) := by
  intro d
  induction d with
  | zero =>
    intro idx pw eEnd res hpw h48 hmono htop hcap hok
    rw [evalSubTree_zero] at hok
    by_cases hle : eEnd - clampEdge (f idx) ≤ maxSpan
    · have hble : Nat.ble (Nat.sub eEnd (clampEdge (f idx))) maxSpan = true := Nat.ble_eq.mpr hle
      rw [ite_eq_left hble] at hok
      injection hok with hres
      subst hres
      constructor
      · simp only [Nat.pow_zero, word, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
          Nat.add_zero]
        rw [ite_eq_right (by decide : ¬ (0 + 1 < 1))]
        by_cases hz0 : eEnd - clampEdge (f idx) = 0
        · have hs0 : sievedWord (clampEdge (f idx) + 1) (eEnd - clampEdge (f idx)) = 0 := by
            rw [hz0]; simp [sievedWord, word]
          rw [ite_eq_left hz0, hs0]
          simp only [Nat.beq_eq, ↓reduceIte]
        · rw [ite_eq_right hz0]
          by_cases hzs : Nat.beq (sievedWord (clampEdge (f idx) + 1) (eEnd - clampEdge (f idx))) 0 = true
          · rw [ite_eq_left hzs, Nat.beq_eq.mp hzs, packBatchCell_zero]
          · rw [ite_eq_right hzs]
      · intro k hk
        have hk0 : k = 0 := by omega
        subst hk0; simpa using hle
    · have hble : Nat.ble (eEnd - clampEdge (f idx)) maxSpan = false := by
        rw [Bool.eq_false_iff]; intro h; exact hle (Nat.ble_eq.mp h)
      simp [hble] at hok
  | succ d ih =>
    intro idx pw eEnd res hpw h48 hmono htop hcap hok
    have hmono_all : ∀ l h, l ≤ h → h < 2 ^ (d + 1) → clampEdge (f (idx + l)) ≤ clampEdge (f (idx + h)) := by
      intro l h hlh hhd
      induction h with
      | zero => rw [show l = 0 by omega]
      | succ h ihh =>
        rcases eq_or_lt_of_le hlh with rfl | hlt
        · exact le_rfl
        · exact (ihh (by omega) (by omega)).trans (hmono h hhd)
    have h2d_pos : 0 < 2 ^ d := Nat.two_pow_pos d
    have h2d1_eq : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ']; ring
    let half := Nat.shiftLeft 1 d
    have hhalf : half = 2 ^ d := by simp [half, Nat.shiftLeft_eq]
    let pwHi := Nat.shiftRight pw (Nat.mul 288 half)
    have hpwHi : ∀ k < 2 ^ d, (pwHi >>> (288 * k)) % 2 ^ 288 = f (idx + 2 ^ d + k) := fun k hk => by
      change ((pw >>> (288 * half)) >>> (288 * k)) % 2 ^ 288 = _
      rw [← Nat.shiftRight_add, hhalf, show 288 * 2 ^ d + 288 * k = 288 * (2 ^ d + k) by ring,
        hpw (2 ^ d + k) (by omega), ← Nat.add_assoc]
    have hmid_eq : clampEdge (Nat.land pwHi m48) = clampEdge (f (idx + 2 ^ d)) := by
      have hm : Nat.land pwHi m48 = f (idx + 2 ^ d) := by
        change (pwHi &&& m48) = f (idx + 2 ^ d)
        rw [hm48, Nat.and_two_pow_sub_one_eq_mod]
        have h48' : f (idx + 2 ^ d) < 2 ^ 48 := h48 (2 ^ d) (by omega)
        have hmod288 : pwHi % 2 ^ 288 = f (idx + 2 ^ d) := by
          simpa using hpwHi 0 h2d_pos
        rw [← Nat.mod_mod_of_dvd pwHi (Nat.pow_dvd_pow 2 (by decide : 48 ≤ 288)),
          hmod288, Nat.mod_eq_of_lt h48']
      rw [hm]
    have hmid_ge : clampEdge (f idx) ≤ clampEdge (f (idx + 2 ^ d)) :=
      hmono_all 0 (2 ^ d) (Nat.zero_le _) (by omega)
    have hmid_le : clampEdge (f (idx + 2 ^ d)) ≤ eEnd := by
      have hlast : 2 ^ d ≤ 2 ^ (d + 1) - 1 := by omega
      exact (hmono_all (2 ^ d) (2 ^ (d + 1) - 1) hlast (by omega)).trans htop
    have htopL : clampEdge (f (idx + (2 ^ d - 1))) ≤ clampEdge (f (idx + 2 ^ d)) :=
      hmono_all (2 ^ d - 1) (2 ^ d) (Nat.sub_le _ _) (by omega)
    have htopR : clampEdge (f (idx + 2 ^ d + (2 ^ d - 1))) ≤ eEnd := by
      rw [show idx + 2 ^ d + (2 ^ d - 1) = idx + (2 ^ (d + 1) - 1) by omega]
      exact htop
    have hlt_cell : ∀ s' n', n' ≤ maxSpan →
        (if n' = 0 then 0 else packBatchCell ps (s' + 1) (sievedWord (s' + 1) n')) < 2 ^ wTot := fun s' n' hn' => by
      split_ifs with h0
      · exact Nat.two_pow_pos _
      · rw [hwTot]
        exact packBatchCell_lt ps specs n72 hps hc hG (hn'.trans hspanCap) fun q bg gi hmem a ha => by
          have hqsp := hqSpan q bg gi hmem
          have hq0 : 0 < q := by omega
          have hcc := cellCount_le_div_succ q (s' + 1) n' a hq0
          have hnd : n' / q ≤ 253 := Nat.div_le_of_le_mul (by omega)
          omega
    by_cases hzs : sievedWord (clampEdge (f idx) + 1) (eEnd - clampEdge (f idx)) = 0
    · rw [evalSubTree_succ] at hok
      simp only [fBeq_eq] at hok
      have hzb : Nat.beq (sievedWord (clampEdge (f idx) + 1) (eEnd - clampEdge (f idx))) 0 = true :=
        Nat.beq_eq.mpr hzs
      rw [ite_eq_left hzb] at hok
      by_cases hble : Nat.ble (Nat.sub eEnd (clampEdge (f idx))) maxSpan = true
      · rw [ite_eq_left hble] at hok
        injection hok with hres; subst hres
        have hle_sp : eEnd - clampEdge (f idx) ≤ maxSpan := Nat.ble_eq.mp hble
        have hsp_k : ∀ k < 2 ^ (d + 1),
            (let e0 := clampEdge (f (idx + k))
             let e1 := if k + 1 < 2 ^ (d + 1) then clampEdge (f (idx + k + 1)) else eEnd
             e1 - e0) ≤ maxSpan := fun k hk => by
          dsimp only
          have ha := hmono_all 0 k (Nat.zero_le _) hk
          rw [Nat.add_zero] at ha
          have hb : (if k + 1 < 2 ^ (d + 1) then clampEdge (f (idx + k + 1)) else eEnd) ≤ eEnd := by
            split_ifs with h1
            · exact (hmono_all (k + 1) (2 ^ (d + 1) - 1) (by omega) (by omega)).trans htop
            · exact le_rfl
          omega
        refine ⟨?_, hsp_k⟩
        have hzero : ∀ k < 2 ^ (d + 1),
            (let e0 := clampEdge (f (idx + k))
             let e1 := if k + 1 < 2 ^ (d + 1) then clampEdge (f (idx + k + 1)) else eEnd
             if e1 - e0 = 0 then 0 else packBatchCell ps (e0 + 1) (sievedWord (e0 + 1) (e1 - e0))) = 0 := fun k hk => by
          dsimp only
          have ha := hmono_all 0 k (Nat.zero_le _) hk
          rw [Nat.add_zero] at ha
          have hb : (if k + 1 < 2 ^ (d + 1) then clampEdge (f (idx + k + 1)) else eEnd) ≤ eEnd := by
            split_ifs with h1
            · exact (hmono_all (k + 1) (2 ^ (d + 1) - 1) (by omega) (by omega)).trans htop
            · exact le_rfl
          by_cases h0 : (if k + 1 < 2 ^ (d + 1) then clampEdge (f (idx + k + 1)) else eEnd) - clampEdge (f (idx + k)) = 0
          · rw [ite_eq_left h0]
          · rw [ite_eq_right h0]
            have hk1_le : clampEdge (f (idx + k)) ≤ (if k + 1 < 2 ^ (d + 1) then clampEdge (f (idx + k + 1)) else eEnd) := by
              by_cases h1 : k + 1 < 2 ^ (d + 1)
              · rw [ite_eq_left h1]; exact hmono k h1
              · rw [ite_eq_right h1]; exact (hmono_all k (2 ^ (d + 1) - 1) (by omega) (by omega)).trans htop
            have hsplit1 : eEnd - clampEdge (f idx) = (clampEdge (f (idx + k)) - clampEdge (f idx)) +
                ((if k + 1 < 2 ^ (d + 1) then clampEdge (f (idx + k + 1)) else eEnd) - clampEdge (f (idx + k))) +
                (eEnd - (if k + 1 < 2 ^ (d + 1) then clampEdge (f (idx + k + 1)) else eEnd)) := by omega
            have hs_split : sievedWord (clampEdge (f idx) + 1) (eEnd - clampEdge (f idx)) =
                sievedWord (clampEdge (f idx) + 1) (clampEdge (f (idx + k)) - clampEdge (f idx)) +
                sievedWord (clampEdge (f (idx + k)) + 1) ((if k + 1 < 2 ^ (d + 1) then clampEdge (f (idx + k + 1)) else eEnd) - clampEdge (f (idx + k))) *
                  2 ^ (8 * (clampEdge (f (idx + k)) - clampEdge (f idx))) +
                sievedWord ((if k + 1 < 2 ^ (d + 1) then clampEdge (f (idx + k + 1)) else eEnd) + 1)
                  (eEnd - (if k + 1 < 2 ^ (d + 1) then clampEdge (f (idx + k + 1)) else eEnd)) *
                  2 ^ (8 * ((clampEdge (f (idx + k)) - clampEdge (f idx)) +
                    ((if k + 1 < 2 ^ (d + 1) then clampEdge (f (idx + k + 1)) else eEnd) - clampEdge (f (idx + k))))) := by
              rw [hsplit1, sievedWord_split, sievedWord_split]
              rw [show clampEdge (f idx) + 1 +
                  ((clampEdge (f (idx + k)) - clampEdge (f idx)) +
                    ((if k + 1 < 2 ^ (d + 1) then clampEdge (f (idx + k + 1)) else eEnd) - clampEdge (f (idx + k)))) =
                  (if k + 1 < 2 ^ (d + 1) then clampEdge (f (idx + k + 1)) else eEnd) + 1 by omega]
              rw [show clampEdge (f idx) + 1 + (clampEdge (f (idx + k)) - clampEdge (f idx)) =
                clampEdge (f (idx + k)) + 1 by omega, add_assoc]
            rw [hzs] at hs_split
            have hmid0 : sievedWord (clampEdge (f (idx + k)) + 1)
                ((if k + 1 < 2 ^ (d + 1) then clampEdge (f (idx + k + 1)) else eEnd) - clampEdge (f (idx + k))) = 0 := by
              have hmul0 : sievedWord (clampEdge (f (idx + k)) + 1)
                  ((if k + 1 < 2 ^ (d + 1) then clampEdge (f (idx + k + 1)) else eEnd) - clampEdge (f (idx + k))) *
                  2 ^ (8 * (clampEdge (f (idx + k)) - clampEdge (f idx))) = 0 := by omega
              exact (Nat.mul_eq_zero.mp hmul0).resolve_right (Nat.two_pow_pos _).ne'
            rw [hmid0, packBatchCell_zero]
        symm
        unfold word
        exact Finset.sum_eq_zero fun k hk => by
          dsimp only
          rw [hzero k (Finset.mem_range.mp hk), zero_mul]
      · rw [ite_eq_right hble] at hok
        dsimp only [pwHi, half] at hmid_eq
        rw [show Nat.shiftLeft 1 d = 2 ^ d by simp [Nat.shiftLeft_eq]] at hmid_eq
        rw [show Nat.shiftLeft 1 d = 2 ^ d by simp [Nat.shiftLeft_eq]] at hok
        rw [hmid_eq] at hok
        cases hL : evalSubTree ps maxSpan wTot m48 d pw (clampEdge (f idx)) (clampEdge (f (idx + 2 ^ d))) 0 with
        | none => rw [hL] at hok; cases hok
        | some lo0 =>
          rw [hL] at hok
          cases hR : evalSubTree ps maxSpan wTot m48 d (pw.shiftRight (Nat.mul 288 (2 ^ d))) (clampEdge (f (idx + 2 ^ d))) eEnd 0 with
          | none => rw [hR] at hok; cases hok
          | some hi0 =>
            rw [hR] at hok; injection hok with hres; subst hres
            rw [show Nat.shiftRight pw (Nat.mul 288 (2 ^ d)) = pwHi by dsimp only [pwHi]; rw [hhalf]] at hR
            have hspL : sievedWord (clampEdge (f idx) + 1) (clampEdge (f (idx + 2 ^ d)) - clampEdge (f idx)) = 0 ∧
                sievedWord (clampEdge (f (idx + 2 ^ d)) + 1) (eEnd - clampEdge (f (idx + 2 ^ d))) = 0 := by
              have hs_sp : sievedWord (clampEdge (f idx) + 1) (eEnd - clampEdge (f idx)) =
                  sievedWord (clampEdge (f idx) + 1) (clampEdge (f (idx + 2 ^ d)) - clampEdge (f idx)) +
                  sievedWord (clampEdge (f (idx + 2 ^ d)) + 1) (eEnd - clampEdge (f (idx + 2 ^ d))) *
                    2 ^ (8 * (clampEdge (f (idx + 2 ^ d)) - clampEdge (f idx))) := by
                rw [show eEnd - clampEdge (f idx) = (clampEdge (f (idx + 2 ^ d)) - clampEdge (f idx)) +
                  (eEnd - clampEdge (f (idx + 2 ^ d))) by omega, sievedWord_split]
                simp [show clampEdge (f idx) + 1 + (clampEdge (f (idx + 2 ^ d)) - clampEdge (f idx)) =
                  clampEdge (f (idx + 2 ^ d)) + 1 by omega]
              rw [hzs] at hs_sp
              have hmul0 : sievedWord (clampEdge (f (idx + 2 ^ d)) + 1) (eEnd - clampEdge (f (idx + 2 ^ d))) *
                  2 ^ (8 * (clampEdge (f (idx + 2 ^ d)) - clampEdge (f idx))) = 0 := by omega
              have hright0 := (Nat.mul_eq_zero.mp hmul0).resolve_right (Nat.two_pow_pos _).ne'
              exact ⟨by omega, hright0⟩
            rw [← hspL.1] at hL
            rw [← hspL.2] at hR
            have ihL := ih idx pw (clampEdge (f (idx + 2 ^ d))) lo0
              (fun k hk => hpw k (by rw [Nat.pow_succ']; omega))
              (fun k hk => h48 k (by rw [Nat.pow_succ']; omega))
              (fun k hk => hmono k (by rw [Nat.pow_succ']; omega))
              htopL (by omega) hL
            have ihR := ih (idx + 2 ^ d) pwHi eEnd hi0
              hpwHi (fun k hk => by rw [Nat.add_assoc]; exact h48 (2 ^ d + k) (by rw [Nat.pow_succ']; omega))
              (fun k hk => by rw [Nat.add_assoc, Nat.add_assoc]; exact hmono (2 ^ d + k) (by rw [Nat.pow_succ']; omega))
              htopR (by omega) hR
            have hlo0 : lo0 = 0 := evalSubTree_zero_of_const d pw (clampEdge (f idx)) (clampEdge (f (idx + 2 ^ d))) lo0 (by rw [hspL.1] at hL; exact hL)
            have hhi0 : hi0 = 0 := evalSubTree_zero_of_const d pwHi (clampEdge (f (idx + 2 ^ d))) eEnd hi0 (by rw [hspL.2] at hR; exact hR)
            rw [hlo0] at ihL; rw [hhi0] at ihR
            have hsp_k : ∀ k < 2 ^ (d + 1),
                (let e0 := clampEdge (f (idx + k))
                 let e1 := if k + 1 < 2 ^ (d + 1) then clampEdge (f (idx + k + 1)) else eEnd
                 e1 - e0) ≤ maxSpan := fun k hk => by
              by_cases hk2 : k < 2 ^ d
              · have := ihL.2 k hk2
                dsimp only at this ⊢
                by_cases hk' : k + 1 < 2 ^ d
                · rw [ite_eq_left hk'] at this
                  rw [ite_eq_left (by rw [Nat.pow_succ']; omega)]
                  exact this
                · have hk1_eq : idx + k + 1 = idx + 2 ^ d := by omega
                  rw [ite_eq_right hk'] at this
                  rw [ite_eq_left (by rw [Nat.pow_succ']; omega), hk1_eq]
                  exact this
              · have := ihR.2 (k - 2 ^ d) (by rw [Nat.pow_succ'] at hk; omega)
                dsimp only at this ⊢
                rw [show idx + 2 ^ d + (k - 2 ^ d) = idx + k by omega] at this
                by_cases hk1 : k + 1 < 2 ^ (d + 1)
                · rw [ite_eq_left (by rw [Nat.pow_succ'] at hk1; omega)] at this
                  rw [ite_eq_left hk1]
                  exact this
                · rw [ite_eq_right (by rw [Nat.pow_succ'] at hk1; omega)] at this
                  rw [ite_eq_right hk1]
                  exact this
            refine ⟨?_, hsp_k⟩
            have hfn_l : ∀ k < 2 ^ d,
                (if (if k + 1 < 2 ^ d then clampEdge (f (idx + k + 1)) else clampEdge (f (idx + 2 ^ d))) - clampEdge (f (idx + k)) = 0 then 0 else
                  packBatchCell ps (clampEdge (f (idx + k)) + 1)
                    (sievedWord (clampEdge (f (idx + k)) + 1) ((if k + 1 < 2 ^ d then clampEdge (f (idx + k + 1)) else clampEdge (f (idx + 2 ^ d))) - clampEdge (f (idx + k))))) =
                (if (if k + 1 < 2 ^ (d + 1) then clampEdge (f (idx + k + 1)) else eEnd) - clampEdge (f (idx + k)) = 0 then 0 else
                  packBatchCell ps (clampEdge (f (idx + k)) + 1)
                    (sievedWord (clampEdge (f (idx + k)) + 1) ((if k + 1 < 2 ^ (d + 1) then clampEdge (f (idx + k + 1)) else eEnd) - clampEdge (f (idx + k))))) := fun k hk => by
              have hk1 : k + 1 < 2 ^ (d + 1) := by rw [Nat.pow_succ']; omega
              by_cases hk' : k + 1 < 2 ^ d
              · rw [ite_eq_left hk', ite_eq_left hk1]
              · have hk1_eq : idx + k + 1 = idx + 2 ^ d := by omega
                rw [ite_eq_right hk', ite_eq_left hk1, hk1_eq]
            have hfn_r : ∀ k < 2 ^ d,
                (if (if k + 1 < 2 ^ d then clampEdge (f (idx + 2 ^ d + k + 1)) else eEnd) - clampEdge (f (idx + 2 ^ d + k)) = 0 then 0 else
                  packBatchCell ps (clampEdge (f (idx + 2 ^ d + k)) + 1)
                    (sievedWord (clampEdge (f (idx + 2 ^ d + k)) + 1) ((if k + 1 < 2 ^ d then clampEdge (f (idx + 2 ^ d + k + 1)) else eEnd) - clampEdge (f (idx + 2 ^ d + k))))) =
                (if (if k + 2 ^ d + 1 < 2 ^ (d + 1) then clampEdge (f (idx + (k + 2 ^ d) + 1)) else eEnd) - clampEdge (f (idx + (k + 2 ^ d))) = 0 then 0 else
                  packBatchCell ps (clampEdge (f (idx + (k + 2 ^ d))) + 1)
                    (sievedWord (clampEdge (f (idx + (k + 2 ^ d))) + 1) ((if k + 2 ^ d + 1 < 2 ^ (d + 1) then clampEdge (f (idx + (k + 2 ^ d) + 1)) else eEnd) - clampEdge (f (idx + (k + 2 ^ d)))))) := fun k hk => by
              rw [show idx + 2 ^ d + k = idx + (k + 2 ^ d) by ring]
              have hk1 : k + 2 ^ d + 1 < 2 ^ (d + 1) ↔ k + 1 < 2 ^ d := by
                rw [Nat.pow_succ']; omega
              by_cases hk' : k + 1 < 2 ^ d
              · have hk'' : k + 2 ^ d + 1 < 2 ^ (d + 1) := hk1.mpr hk'
                simp only [hk', hk'', ↓reduceIte]
              · have hk'' : ¬ (k + 2 ^ d + 1 < 2 ^ (d + 1)) := fun h => hk' (hk1.mp h)
                simp only [hk', hk'', ↓reduceIte]
            have hwL : 0 = word (2 ^ wTot) (2 ^ d) (fun k =>
                  if (if k + 1 < 2 ^ d then clampEdge (f (idx + k + 1)) else clampEdge (f (idx + 2 ^ d))) - clampEdge (f (idx + k)) = 0 then 0 else
                    packBatchCell ps (clampEdge (f (idx + k)) + 1)
                      (sievedWord (clampEdge (f (idx + k)) + 1) ((if k + 1 < 2 ^ d then clampEdge (f (idx + k + 1)) else clampEdge (f (idx + 2 ^ d))) - clampEdge (f (idx + k))))) := by
              have h := ihL.1
              dsimp only at h
              rw [← h]
            have hwR : 0 = word (2 ^ wTot) (2 ^ d) (fun k =>
                  if (if k + 1 < 2 ^ d then clampEdge (f (idx + 2 ^ d + k + 1)) else eEnd) - clampEdge (f (idx + 2 ^ d + k)) = 0 then 0 else
                    packBatchCell ps (clampEdge (f (idx + 2 ^ d + k)) + 1)
                      (sievedWord (clampEdge (f (idx + 2 ^ d + k)) + 1) ((if k + 1 < 2 ^ d then clampEdge (f (idx + 2 ^ d + k + 1)) else eEnd) - clampEdge (f (idx + 2 ^ d + k))))) := by
              have h := ihR.1
              dsimp only at h
              rw [← h]
            have hsum_0 : word (2 ^ wTot) (2 ^ d) (fun k =>
                  if (if k + 1 < 2 ^ (d + 1) then clampEdge (f (idx + k + 1)) else eEnd) - clampEdge (f (idx + k)) = 0 then 0 else
                    packBatchCell ps (clampEdge (f (idx + k)) + 1)
                      (sievedWord (clampEdge (f (idx + k)) + 1) ((if k + 1 < 2 ^ (d + 1) then clampEdge (f (idx + k + 1)) else eEnd) - clampEdge (f (idx + k))))) +
                word (2 ^ wTot) (2 ^ d) (fun k =>
                  if (if k + 2 ^ d + 1 < 2 ^ (d + 1) then clampEdge (f (idx + (k + 2 ^ d) + 1)) else eEnd) - clampEdge (f (idx + (k + 2 ^ d))) = 0 then 0 else
                    packBatchCell ps (clampEdge (f (idx + (k + 2 ^ d))) + 1)
                      (sievedWord (clampEdge (f (idx + (k + 2 ^ d))) + 1) ((if k + 2 ^ d + 1 < 2 ^ (d + 1) then clampEdge (f (idx + (k + 2 ^ d) + 1)) else eEnd) - clampEdge (f (idx + (k + 2 ^ d)))))) *
                  2 ^ (wTot * 2 ^ d) = 0 := by
              rw [← word_congr (2 ^ wTot) (2 ^ d) _ _ hfn_l, ← word_congr (2 ^ wTot) (2 ^ d) _ _ hfn_r, ← hwL, ← hwR]
              simp
            dsimp only
            conv_lhs => rw [← hsum_0]
            exact evalBlock_concat wTot d
              (fun k =>
                if (if k + 1 < 2 ^ (d + 1) then clampEdge (f (idx + k + 1)) else eEnd) - clampEdge (f (idx + k)) = 0 then 0 else
                  packBatchCell ps (clampEdge (f (idx + k)) + 1)
                    (sievedWord (clampEdge (f (idx + k)) + 1) ((if k + 1 < 2 ^ (d + 1) then clampEdge (f (idx + k + 1)) else eEnd) - clampEdge (f (idx + k)))))
              (fun k hk => hlt_cell _ _ (hsp_k k hk))
    · rw [evalSubTree_succ] at hok
      simp only [fBeq_eq] at hok
      have hzb : Nat.beq (sievedWord (clampEdge (f idx) + 1) (eEnd - clampEdge (f idx))) 0 = false := by
        rw [Bool.eq_false_iff]; intro h; exact hzs (Nat.beq_eq.mp h)
      rw [ite_eq_right (by simp [hzb])] at hok
      dsimp only [pwHi, half] at hmid_eq
      rw [show Nat.shiftLeft 1 d = 2 ^ d by simp [Nat.shiftLeft_eq]] at hmid_eq
      set bits := Nat.mul 8 (Nat.sub (clampEdge (f (idx + 2 ^ d))) (clampEdge (f idx)))
      have hs_sp : sievedWord (clampEdge (f idx) + 1) (eEnd - clampEdge (f idx)) =
          sievedWord (clampEdge (f idx) + 1) (clampEdge (f (idx + 2 ^ d)) - clampEdge (f idx)) +
          sievedWord (clampEdge (f (idx + 2 ^ d)) + 1) (eEnd - clampEdge (f (idx + 2 ^ d))) * 2 ^ bits := by
        rw [show eEnd - clampEdge (f idx) = (clampEdge (f (idx + 2 ^ d)) - clampEdge (f idx)) +
          (eEnd - clampEdge (f (idx + 2 ^ d))) by omega, sievedWord_split]
        simp [bits, show clampEdge (f idx) + 1 + (clampEdge (f (idx + 2 ^ d)) - clampEdge (f idx)) =
          clampEdge (f (idx + 2 ^ d)) + 1 by omega]
      have hsw_lo : Nat.land (sievedWord (clampEdge (f idx) + 1) (eEnd - clampEdge (f idx)))
          (Nat.sub (Nat.shiftLeft 1 bits) 1) =
          sievedWord (clampEdge (f idx) + 1) (clampEdge (f (idx + 2 ^ d)) - clampEdge (f idx)) := by
        change (sievedWord (clampEdge (f idx) + 1) (eEnd - clampEdge (f idx)) &&& ((1 <<< bits) - 1)) = _
        rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod, hs_sp, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (by simpa [bits] using sievedWord_lt (clampEdge (f idx) + 1) (clampEdge (f (idx + 2 ^ d)) - clampEdge (f idx)))]
      have hsw_hi : Nat.shiftRight (sievedWord (clampEdge (f idx) + 1) (eEnd - clampEdge (f idx))) bits =
          sievedWord (clampEdge (f (idx + 2 ^ d)) + 1) (eEnd - clampEdge (f (idx + 2 ^ d))) := by
        change (sievedWord (clampEdge (f idx) + 1) (eEnd - clampEdge (f idx))) >>> bits = _
        rw [Nat.shiftRight_eq_div_pow, hs_sp, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
          Nat.div_eq_of_lt (by simpa [bits] using sievedWord_lt (clampEdge (f idx) + 1) (clampEdge (f (idx + 2 ^ d)) - clampEdge (f idx))),
          zero_add]
      have heMid : clampEdge (Nat.land (Nat.shiftRight pw (Nat.mul 288 (Nat.shiftLeft 1 d))) m48) =
          clampEdge (f (idx + 2 ^ d)) := by
        simpa [Nat.shiftLeft_eq] using hmid_eq
      rw [heMid, show Nat.shiftLeft 1 d = 2 ^ d by simp [Nat.shiftLeft_eq]] at hok
      simp only [beq_merge_add] at hok
      rw [hsw_lo, hsw_hi] at hok
      cases hL : evalSubTree ps maxSpan wTot m48 d pw (clampEdge (f idx)) (clampEdge (f (idx + 2 ^ d)))
          (sievedWord (clampEdge (f idx) + 1) (clampEdge (f (idx + 2 ^ d)) - clampEdge (f idx))) with
      | none => rw [hL] at hok; cases hok
      | some lo =>
        rw [hL] at hok
        cases hR : evalSubTree ps maxSpan wTot m48 d (pw.shiftRight (Nat.mul 288 (2 ^ d))) (clampEdge (f (idx + 2 ^ d))) eEnd
            (sievedWord (clampEdge (f (idx + 2 ^ d)) + 1) (eEnd - clampEdge (f (idx + 2 ^ d)))) with
        | none => rw [hR] at hok; cases hok
        | some hi =>
          rw [hR] at hok
          rw [show Nat.shiftRight pw (Nat.mul 288 (2 ^ d)) = pwHi by dsimp only [pwHi]; rw [hhalf]] at hR
          injection hok with hres
          subst hres
          have ihL := ih idx pw (clampEdge (f (idx + 2 ^ d))) lo
            (fun k hk => hpw k (by rw [Nat.pow_succ']; omega))
            (fun k hk => h48 k (by rw [Nat.pow_succ']; omega))
            (fun k hk => hmono k (by rw [Nat.pow_succ']; omega))
            htopL (by omega) hL
          have ihR := ih (idx + 2 ^ d) pwHi eEnd hi
            hpwHi (fun k hk => by rw [Nat.add_assoc]; exact h48 (2 ^ d + k) (by rw [Nat.pow_succ']; omega))
            (fun k hk => by rw [Nat.add_assoc, Nat.add_assoc]; exact hmono (2 ^ d + k) (by rw [Nat.pow_succ']; omega))
            htopR (by omega) hR
          have hsp_k : ∀ k < 2 ^ (d + 1),
              (let e0 := clampEdge (f (idx + k))
               let e1 := if k + 1 < 2 ^ (d + 1) then clampEdge (f (idx + k + 1)) else eEnd
               e1 - e0) ≤ maxSpan := fun k hk => by
            by_cases hk2 : k < 2 ^ d
            · have := ihL.2 k hk2
              dsimp only at this ⊢
              by_cases hk' : k + 1 < 2 ^ d
              · simp [hk', show k + 1 < 2 ^ (d + 1) by rw [Nat.pow_succ']; omega] at this ⊢; exact this
              · have hk1_eq : idx + k + 1 = idx + 2 ^ d := by omega
                rw [ite_eq_right hk'] at this
                rw [ite_eq_left (by rw [Nat.pow_succ']; omega), hk1_eq]
                exact this
            · have := ihR.2 (k - 2 ^ d) (by rw [Nat.pow_succ'] at hk; omega)
              dsimp only at this ⊢
              rw [show idx + 2 ^ d + (k - 2 ^ d) = idx + k by omega] at this
              by_cases hk1 : k + 1 < 2 ^ (d + 1)
              · simp [hk1, show k - 2 ^ d + 1 < 2 ^ d by rw [Nat.pow_succ'] at hk1; omega,
                  show idx + k + 1 = idx + 2 ^ d + (k - 2 ^ d + 1) by omega] at this ⊢; exact this
              · simp [hk1, show ¬ (k - 2 ^ d + 1 < 2 ^ d) by rw [Nat.pow_succ'] at hk1; omega] at this ⊢; exact this
          refine ⟨?_, hsp_k⟩
          have hcomb : Nat.add lo (Nat.shiftLeft hi (Nat.mul wTot (2 ^ d))) =
              lo + hi * 2 ^ (wTot * 2 ^ d) := by
            simp [Nat.shiftLeft_eq]
          rw [hcomb, ihL.1, ihR.1]
          have hfn_l : ∀ k < 2 ^ d,
              (if (if k + 1 < 2 ^ d then clampEdge (f (idx + k + 1)) else clampEdge (f (idx + 2 ^ d))) - clampEdge (f (idx + k)) = 0 then 0 else
                packBatchCell ps (clampEdge (f (idx + k)) + 1)
                  (sievedWord (clampEdge (f (idx + k)) + 1) ((if k + 1 < 2 ^ d then clampEdge (f (idx + k + 1)) else clampEdge (f (idx + 2 ^ d))) - clampEdge (f (idx + k))))) =
              (if (if k + 1 < 2 ^ (d + 1) then clampEdge (f (idx + k + 1)) else eEnd) - clampEdge (f (idx + k)) = 0 then 0 else
                packBatchCell ps (clampEdge (f (idx + k)) + 1)
                  (sievedWord (clampEdge (f (idx + k)) + 1) ((if k + 1 < 2 ^ (d + 1) then clampEdge (f (idx + k + 1)) else eEnd) - clampEdge (f (idx + k))))) := fun k hk => by
            have hk1 : k + 1 < 2 ^ (d + 1) := by rw [Nat.pow_succ']; omega
            by_cases hk' : k + 1 < 2 ^ d
            · simp [hk', hk1]
            · have hk1_eq : idx + k + 1 = idx + 2 ^ d := by omega
              rw [ite_eq_right hk', ite_eq_left hk1, hk1_eq]
          have hfn_r : ∀ k < 2 ^ d,
              (if (if k + 1 < 2 ^ d then clampEdge (f (idx + 2 ^ d + k + 1)) else eEnd) - clampEdge (f (idx + 2 ^ d + k)) = 0 then 0 else
                packBatchCell ps (clampEdge (f (idx + 2 ^ d + k)) + 1)
                  (sievedWord (clampEdge (f (idx + 2 ^ d + k)) + 1) ((if k + 1 < 2 ^ d then clampEdge (f (idx + 2 ^ d + k + 1)) else eEnd) - clampEdge (f (idx + 2 ^ d + k))))) =
              (if (if k + 2 ^ d + 1 < 2 ^ (d + 1) then clampEdge (f (idx + (k + 2 ^ d) + 1)) else eEnd) - clampEdge (f (idx + (k + 2 ^ d))) = 0 then 0 else
                packBatchCell ps (clampEdge (f (idx + (k + 2 ^ d))) + 1)
                  (sievedWord (clampEdge (f (idx + (k + 2 ^ d))) + 1) ((if k + 2 ^ d + 1 < 2 ^ (d + 1) then clampEdge (f (idx + (k + 2 ^ d) + 1)) else eEnd) - clampEdge (f (idx + (k + 2 ^ d)))))) := fun k hk => by
            rw [show idx + 2 ^ d + k = idx + (k + 2 ^ d) by ring]
            have hk1 : k + 2 ^ d + 1 < 2 ^ (d + 1) ↔ k + 1 < 2 ^ d := by
              rw [Nat.pow_succ']; omega
            by_cases hk' : k + 1 < 2 ^ d
            · have hk'' : k + 2 ^ d + 1 < 2 ^ (d + 1) := hk1.mpr hk'
              simp only [hk', hk'', ↓reduceIte]
            · have hk'' : ¬ (k + 2 ^ d + 1 < 2 ^ (d + 1)) := fun h => hk' (hk1.mp h)
              simp only [hk', hk'', ↓reduceIte]
          dsimp only
          rw [word_congr (2 ^ wTot) (2 ^ d) _ _ hfn_l, word_congr (2 ^ wTot) (2 ^ d) _ _ hfn_r]
          exact evalBlock_concat wTot d
            (fun k =>
              if (if k + 1 < 2 ^ (d + 1) then clampEdge (f (idx + k + 1)) else eEnd) - clampEdge (f (idx + k)) = 0 then 0 else
                packBatchCell ps (clampEdge (f (idx + k)) + 1)
                  (sievedWord (clampEdge (f (idx + k)) + 1) ((if k + 1 < 2 ^ (d + 1) then clampEdge (f (idx + k + 1)) else eEnd) - clampEdge (f (idx + k)))))
            (fun k hk => hlt_cell _ _ (hsp_k k hk))




theorem evalBlockAdaptive_eq (ps specs : List (ℕ × ℕ × ℕ)) (maxSpan wTot n72 m48 : ℕ)
    (hps : ps = specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
    (hc : specsContig 0 specs) (hwTot : wTot = 72 * n72) (hG : (specs.map fun t => t.2.2).sum ≤ 3 * n72)
    (hspanCap : maxSpan ≤ cap) (hqSpan : ∀ q bg gi, (q, bg, gi) ∈ specs → maxSpan ≤ 253 * q)
    (hm48 : m48 = 2 ^ 48 - 1) (f : ℕ → ℕ) :
    ∀ d idx pw eEnd res,
      (∀ k < 2 ^ d, (pw >>> (288 * k)) % 2 ^ 288 = f (idx + k)) →
      (∀ k < 2 ^ d, f (idx + k) < 2 ^ 48) →
      (∀ k, k + 1 < 2 ^ d → clampEdge (f (idx + k)) ≤ clampEdge (f (idx + k + 1))) →
      clampEdge (f (idx + (2 ^ d - 1))) ≤ eEnd →
      evalBlockAdaptive ps maxSpan wTot a1.val a2.val a3.val m48 d pw (clampEdge (f idx)) eEnd = some res →
      res = word (2 ^ wTot) (2 ^ d) (fun k =>
        let e0 := clampEdge (f (idx + k))
        let e1 := if k + 1 < 2 ^ d then clampEdge (f (idx + k + 1)) else eEnd
        if e1 - e0 = 0 then 0 else packBatchCell ps (e0 + 1) (sievedWord (e0 + 1) (e1 - e0))) ∧
      (∀ k < 2 ^ d,
        let e0 := clampEdge (f (idx + k))
        let e1 := if k + 1 < 2 ^ d then clampEdge (f (idx + k + 1)) else eEnd
        e1 - e0 ≤ maxSpan) := by
  intro d
  induction d with
  | zero =>
    intro idx pw eEnd res hpw h48 hmono htop hok
    rw [evalBlockAdaptive_zero] at hok
    have hmono_pt := htop
    simp only [Nat.pow_zero, Nat.sub_self, Nat.add_zero] at hmono_pt
    by_cases heq : Nat.beq (clampEdge (f idx)) eEnd = true
    · rw [ite_eq_left heq] at hok
      injection hok with hres; subst hres
      have heq' : clampEdge (f idx) = eEnd := Nat.beq_eq.mp heq
      have hsp0 : eEnd - clampEdge (f idx) = 0 := by omega
      constructor
      · simp [word, heq']
      · intro k hk; have : k = 0 := by omega
        subst this; simp [hsp0]
    · rw [ite_eq_right heq] at hok
      by_cases hcap : Nat.ble (Nat.sub eEnd (clampEdge (f idx))) cap = true
      · rw [ite_eq_left hcap] at hok
        simp only [fBeq_eq] at hok
        have hcap' : eEnd - clampEdge (f idx) ≤ cap := Nat.ble_eq.mp hcap
        change evalSubTree ps maxSpan wTot m48 0 pw (clampEdge (f idx)) eEnd
          (segF a1.val a2.val a3.val (clampEdge (f idx) + 1) (eEnd - clampEdge (f idx))) = some res at hok
        rw [segF_eq_sieved _ _ hcap'] at hok
        exact evalSubTree_eq ps specs maxSpan wTot n72 m48 hps hc hwTot hG hspanCap hqSpan hm48 f
          0 idx pw eEnd res hpw h48 hmono htop hcap' hok
      · rw [ite_eq_right hcap] at hok; cases hok
  | succ d ih =>
    intro idx pw eEnd res hpw h48 hmono htop hok
    have h2d_pos : 0 < 2 ^ d := Nat.two_pow_pos d
    have h2d1_eq : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ']; ring
    have hmono_all : ∀ l h, l ≤ h → h < 2 ^ (d + 1) → clampEdge (f (idx + l)) ≤ clampEdge (f (idx + h)) := by
      intro l h hlh hhd
      induction h with
      | zero => rw [show l = 0 by omega]
      | succ h ihh =>
        rcases eq_or_lt_of_le hlh with rfl | hlt
        · exact le_rfl
        · exact (ihh (by omega) (by omega)).trans (hmono h hhd)
    have hlt_cell : ∀ s' n', n' ≤ maxSpan →
        (if n' = 0 then 0 else packBatchCell ps (s' + 1) (sievedWord (s' + 1) n')) < 2 ^ wTot := fun s' n' hn' => by
      split_ifs with h0
      · exact Nat.two_pow_pos _
      · rw [hwTot]
        exact packBatchCell_lt ps specs n72 hps hc hG (hn'.trans hspanCap) fun q bg gi hmem a ha => by
          have hqsp := hqSpan q bg gi hmem
          have hq0 : 0 < q := by omega
          have hcc := cellCount_le_div_succ q (s' + 1) n' a hq0
          have hnd : n' / q ≤ 253 := Nat.div_le_of_le_mul (by omega)
          omega
    by_cases heq : Nat.beq (clampEdge (f idx)) eEnd = true
    · rw [evalBlockAdaptive_succ, ite_eq_left heq] at hok
      injection hok with hres; subst hres
      have heq' : clampEdge (f idx) = eEnd := Nat.beq_eq.mp heq
      have hconst : ∀ k < 2 ^ (d + 1), clampEdge (f (idx + k)) = clampEdge (f idx) := fun k hk => by
        have ha := hmono_all 0 k (Nat.zero_le _) hk
        rw [Nat.add_zero] at ha
        have hb := (hmono_all k (2 ^ (d + 1) - 1) (by omega) (by omega)).trans htop
        omega
      refine ⟨(word_packZero wTot (2 ^ (d + 1)) (clampEdge (f idx)) (fun k => f (idx + k)) hconst eEnd heq' ps).symm, ?_⟩
      intro k hk
      dsimp only
      have ha := hconst k hk
      have hb : (if k + 1 < 2 ^ (d + 1) then clampEdge (f (idx + k + 1)) else eEnd) = clampEdge (f idx) := by
        split_ifs with h1; exact hconst (k + 1) h1; exact heq'.symm
      rw [ha, hb, Nat.sub_self]; exact Nat.zero_le _
    · rw [evalBlockAdaptive_succ, ite_eq_right heq] at hok
      by_cases hcap : Nat.ble (Nat.sub eEnd (clampEdge (f idx))) cap = true
      · rw [ite_eq_left hcap] at hok
        simp only [fBeq_eq] at hok
        have hcap' : eEnd - clampEdge (f idx) ≤ cap := Nat.ble_eq.mp hcap
        change evalSubTree ps maxSpan wTot m48 (d + 1) pw (clampEdge (f idx)) eEnd
          (segF a1.val a2.val a3.val (clampEdge (f idx) + 1) (eEnd - clampEdge (f idx))) = some res at hok
        rw [segF_eq_sieved _ _ hcap'] at hok
        exact evalSubTree_eq ps specs maxSpan wTot n72 m48 hps hc hwTot hG hspanCap hqSpan hm48 f
          (d + 1) idx pw eEnd res hpw h48 hmono htop hcap' hok
      · rw [ite_eq_right hcap] at hok
        simp only [fBeq_eq] at hok
        set half := Nat.shiftLeft 1 d
        have hhalf : half = 2 ^ d := by simp [half, Nat.shiftLeft_eq]
        set pwHi := Nat.shiftRight pw (Nat.mul 288 half)
        have hpwHi : ∀ k < 2 ^ d, (pwHi >>> (288 * k)) % 2 ^ 288 = f (idx + 2 ^ d + k) := fun k hk => by
          change ((pw >>> (288 * half)) >>> (288 * k)) % 2 ^ 288 = _
          rw [← Nat.shiftRight_add, hhalf,
            show 288 * 2 ^ d + 288 * k = 288 * (2 ^ d + k) by ring,
            hpw (2 ^ d + k) (by omega), ← Nat.add_assoc]
        have hmid_eq : clampEdge (Nat.land pwHi m48) = clampEdge (f (idx + 2 ^ d)) := by
          have hm : Nat.land pwHi m48 = f (idx + 2 ^ d) := by
            change (pwHi &&& m48) = f (idx + 2 ^ d)
            rw [hm48, Nat.and_two_pow_sub_one_eq_mod]
            have h48' : f (idx + 2 ^ d) < 2 ^ 48 := h48 (2 ^ d) (by omega)
            have hmod288 : pwHi % 2 ^ 288 = f (idx + 2 ^ d) := by simpa using hpwHi 0 h2d_pos
            rw [← Nat.mod_mod_of_dvd pwHi (Nat.pow_dvd_pow 2 (by decide : 48 ≤ 288)),
              hmod288, Nat.mod_eq_of_lt h48']
          rw [hm]
        simp only [fBeq_eq, beq_merge_add] at hok
        dsimp only [pwHi, half] at hmid_eq
        have heMid' : clampEdge (Nat.land (Nat.shiftRight pw (Nat.mul 288 (Nat.shiftLeft 1 d))) m48) =
            clampEdge (f (idx + 2 ^ d)) := by
          simpa [Nat.shiftLeft_eq] using hmid_eq
        rw [heMid'] at hok
        have htopL : clampEdge (f (idx + (2 ^ d - 1))) ≤ clampEdge (f (idx + 2 ^ d)) :=
          hmono_all (2 ^ d - 1) (2 ^ d) (Nat.sub_le _ _) (by omega)
        have htopR : clampEdge (f (idx + 2 ^ d + (2 ^ d - 1))) ≤ eEnd := by
          rw [show idx + 2 ^ d + (2 ^ d - 1) = idx + (2 ^ (d + 1) - 1) by omega]
          exact htop
        cases hL : evalBlockAdaptive ps maxSpan wTot a1.val a2.val a3.val m48 d pw (clampEdge (f idx)) (clampEdge (f (idx + 2 ^ d))) with
        | none => rw [hL] at hok; cases hok
        | some lo =>
          rw [hL] at hok
          cases hR : evalBlockAdaptive ps maxSpan wTot a1.val a2.val a3.val m48 d
              (Nat.shiftRight pw (Nat.mul 288 (Nat.shiftLeft 1 d))) (clampEdge (f (idx + 2 ^ d))) eEnd with
          | none => rw [hR] at hok; cases hok
          | some hi =>
            rw [hR] at hok
            dsimp only at hok
            rw [hhalf] at hok
            injection hok with hres; subst hres
            have ihL := ih idx pw (clampEdge (f (idx + 2 ^ d))) lo
              (fun k hk => hpw k (by omega))
              (fun k hk => h48 k (by omega))
              (fun k hk => hmono k (by omega)) htopL hL
            have ihR := ih (idx + 2 ^ d) pwHi eEnd hi
              hpwHi (fun k hk => by rw [Nat.add_assoc]; exact h48 (2 ^ d + k) (by omega))
              (fun k hk => by rw [Nat.add_assoc, Nat.add_assoc]; exact hmono (2 ^ d + k) (by omega))
              htopR (by simpa [pwHi, half] using hR)
            have hsp_k : ∀ k < 2 ^ (d + 1),
                (let e0 := clampEdge (f (idx + k))
                 let e1 := if k + 1 < 2 ^ (d + 1) then clampEdge (f (idx + k + 1)) else eEnd
                 e1 - e0) ≤ maxSpan := fun k hk => by
              by_cases hk2 : k < 2 ^ d
              · have := ihL.2 k hk2
                dsimp only at this ⊢
                by_cases hk' : k + 1 < 2 ^ d
                · simp [hk', show k + 1 < 2 ^ (d + 1) by omega] at this ⊢; exact this
                · have heq' : k + 1 = 2 ^ d := by omega
                  simp [hk', show k + 1 < 2 ^ (d + 1) by omega]
                  rw [Nat.add_assoc, heq']
                  simpa [hk'] using this
              · have := ihR.2 (k - 2 ^ d) (by omega)
                dsimp only at this ⊢
                rw [show idx + 2 ^ d + (k - 2 ^ d) = idx + k by omega] at this
                by_cases hk1 : k + 1 < 2 ^ (d + 1)
                · simp [hk1, show k - 2 ^ d + 1 < 2 ^ d by omega,
                    show idx + k + 1 = idx + 2 ^ d + (k - 2 ^ d + 1) by omega] at this ⊢; exact this
                · simp [hk1, show ¬ (k - 2 ^ d + 1 < 2 ^ d) by omega] at this ⊢; exact this
            refine ⟨?_, hsp_k⟩
            have hcomb : Nat.add lo (Nat.shiftLeft hi (Nat.mul wTot (2 ^ d))) =
                lo + hi * 2 ^ (wTot * 2 ^ d) := by
              simp [Nat.shiftLeft_eq]
            rw [hcomb, ihL.1, ihR.1]
            dsimp only
            have hfn_l : ∀ k < 2 ^ d,
                (if (if k + 1 < 2 ^ d then clampEdge (f (idx + k + 1)) else clampEdge (f (idx + 2 ^ d))) - clampEdge (f (idx + k)) = 0 then 0 else
                  packBatchCell ps (clampEdge (f (idx + k)) + 1)
                    (sievedWord (clampEdge (f (idx + k)) + 1) ((if k + 1 < 2 ^ d then clampEdge (f (idx + k + 1)) else clampEdge (f (idx + 2 ^ d))) - clampEdge (f (idx + k))))) =
                (if (if k + 1 < 2 ^ (d + 1) then clampEdge (f (idx + k + 1)) else eEnd) - clampEdge (f (idx + k)) = 0 then 0 else
                  packBatchCell ps (clampEdge (f (idx + k)) + 1)
                    (sievedWord (clampEdge (f (idx + k)) + 1) ((if k + 1 < 2 ^ (d + 1) then clampEdge (f (idx + k + 1)) else eEnd) - clampEdge (f (idx + k))))) := fun k hk => by
              have hk1 : k + 1 < 2 ^ (d + 1) := by omega
              by_cases hk' : k + 1 < 2 ^ d
              · simp [hk', hk1]
              · have heq' : k + 1 = 2 ^ d := by omega
                simp [hk', hk1, show idx + k + 1 = idx + 2 ^ d by omega]
            have hfn_r : ∀ k < 2 ^ d,
                (if (if k + 1 < 2 ^ d then clampEdge (f (idx + 2 ^ d + k + 1)) else eEnd) - clampEdge (f (idx + 2 ^ d + k)) = 0 then 0 else
                  packBatchCell ps (clampEdge (f (idx + 2 ^ d + k)) + 1)
                    (sievedWord (clampEdge (f (idx + 2 ^ d + k)) + 1) ((if k + 1 < 2 ^ d then clampEdge (f (idx + 2 ^ d + k + 1)) else eEnd) - clampEdge (f (idx + 2 ^ d + k))))) =
                (if (if k + 2 ^ d + 1 < 2 ^ (d + 1) then clampEdge (f (idx + (k + 2 ^ d) + 1)) else eEnd) - clampEdge (f (idx + (k + 2 ^ d))) = 0 then 0 else
                  packBatchCell ps (clampEdge (f (idx + (k + 2 ^ d))) + 1)
                    (sievedWord (clampEdge (f (idx + (k + 2 ^ d))) + 1) ((if k + 2 ^ d + 1 < 2 ^ (d + 1) then clampEdge (f (idx + (k + 2 ^ d) + 1)) else eEnd) - clampEdge (f (idx + (k + 2 ^ d)))))) := fun k hk => by
              rw [show idx + 2 ^ d + k = idx + (k + 2 ^ d) by ring]
              have hk1 : k + 2 ^ d + 1 < 2 ^ (d + 1) ↔ k + 1 < 2 ^ d := by omega
              by_cases hk' : k + 1 < 2 ^ d
              · have hk'' : k + 2 ^ d + 1 < 2 ^ (d + 1) := hk1.mpr hk'
                simp only [hk', hk'', ↓reduceIte]
              · have hk'' : ¬ (k + 2 ^ d + 1 < 2 ^ (d + 1)) := fun h => hk' (hk1.mp h)
                simp only [hk', hk'', ↓reduceIte]
            rw [word_congr (2 ^ wTot) (2 ^ d) _ _ hfn_l, word_congr (2 ^ wTot) (2 ^ d) _ _ hfn_r]
            exact evalBlock_concat wTot d
              (fun k =>
                if (if k + 1 < 2 ^ (d + 1) then clampEdge (f (idx + k + 1)) else eEnd) - clampEdge (f (idx + k)) = 0 then 0 else
                  packBatchCell ps (clampEdge (f (idx + k)) + 1)
                    (sievedWord (clampEdge (f (idx + k)) + 1) ((if k + 1 < 2 ^ (d + 1) then clampEdge (f (idx + k + 1)) else eEnd) - clampEdge (f (idx + k)))))
              (fun k hk => hlt_cell _ _ (hsp_k k hk))


-- Binary Split72Plan for arbitrary N72
def trZ (t : List (ℕ × ℕ × ℕ)) (x : ℕ) : ℕ :=
  if Nat.beq x 0 then 0 else trim t x


theorem trZ_eq (t : List (ℕ × ℕ × ℕ)) (x : ℕ) : trZ t x = trim t x := by
  unfold trZ
  by_cases hx : Nat.beq x 0 = true
  · simp only [hx, ↓reduceIte]; rw [Nat.beq_eq.mp hx, trim_zero]
  · simp [hx]


def sDo3A (t27 : List (ℕ × ℕ × ℕ)) (m24 x : ℕ) : List ℕ :=
  forceN x fun x =>
  [trZ t27 (Nat.land x m24), trZ t27 (Nat.land (Nat.shiftRight x 24) m24), trZ t27 (Nat.land (Nat.shiftRight x 48) m24)]


theorem sDo3A_eq (d : ℕ) (t27 : List (ℕ × ℕ × ℕ)) (m24 : ℕ)
    (ht : t27 = tables d 27 72) (hm : m24 = Bmor10797aCore.Stage1Bridge.blockMask d 72 24)
    (f : ℕ → ℕ) (hf : ∀ k < 2 ^ d, f k < 2 ^ 72) :
    sDo3A t27 m24 (word (2 ^ 72) (2 ^ d) f) =
      [word (2 ^ 27) (2 ^ d) (fun k => f k % 2 ^ 24),
       word (2 ^ 27) (2 ^ d) (fun k => (f k >>> 24) % 2 ^ 24),
       word (2 ^ 27) (2 ^ d) (fun k => (f k >>> 48) % 2 ^ 24)] := by
  have hm_w : m24 = word (2 ^ 72) (2 ^ d) (fun _ => 2 ^ 24 - 1) := by
    rw [hm]; exact blockMask_eq d 72 24 (by decide) (by decide)
  have h1 : trZ t27 (Nat.land (word (2 ^ 72) (2 ^ d) f) m24) = word (2 ^ 27) (2 ^ d) (fun k => f k % 2 ^ 24) := by
    rw [trZ_eq, ht, hm_w, show Nat.land (word (2 ^ 72) (2 ^ d) f) _ = word (2 ^ 72) (2 ^ d) (fun k => (f k >>> 0) % 2 ^ 24) from by
      simpa using extractSlice_word 72 0 24 (2 ^ d) f (by decide) (by decide) hf]
    exact trim_eq d 27 72 (fun k => f k % 2 ^ 24) (by decide) (by decide)
      (fun k _ => (Nat.mod_lt _ (by decide)).trans (by decide))
  have h2 : trZ t27 (Nat.land (Nat.shiftRight (word (2 ^ 72) (2 ^ d) f) 24) m24) =
      word (2 ^ 27) (2 ^ d) (fun k => (f k >>> 24) % 2 ^ 24) := by
    rw [trZ_eq, ht, hm_w]
    change trim (tables d 27 72) (Nat.land (word (2 ^ 72) (2 ^ d) f >>> 24) _) = _
    rw [extractSlice_word 72 24 24 (2 ^ d) f (by decide) (by decide) hf]
    exact trim_eq d 27 72 (fun k => (f k >>> 24) % 2 ^ 24) (by decide) (by decide)
      (fun k _ => (Nat.mod_lt _ (by decide)).trans (by decide))
  have h3 : trZ t27 (Nat.land (Nat.shiftRight (word (2 ^ 72) (2 ^ d) f) 48) m24) =
      word (2 ^ 27) (2 ^ d) (fun k => (f k >>> 48) % 2 ^ 24) := by
    rw [trZ_eq, ht, hm_w]
    change trim (tables d 27 72) (Nat.land (word (2 ^ 72) (2 ^ d) f >>> 48) _) = _
    rw [extractSlice_word 72 48 24 (2 ^ d) f (by decide) (by decide) hf]
    exact trim_eq d 27 72 (fun k => (f k >>> 48) % 2 ^ 24) (by decide) (by decide)
      (fun k _ => (Nat.mod_lt _ (by decide)).trans (by decide))
  unfold sDo3A
  rw [forceN_eq, h1, h2, h3]


inductive Split72Plan where
  | leaf (t27 : List (ℕ × ℕ × ℕ)) (m24 : ℕ)
  | node (wLo : ℕ) (tLo : List (ℕ × ℕ × ℕ)) (mLo : ℕ) (tHi : List (ℕ × ℕ × ℕ)) (mHi : ℕ)
      (left right : Split72Plan)


def mkSplit72Aux (d : ℕ) : ℕ → ℕ → Split72Plan
  | 0, _ => Split72Plan.leaf (tables d 27 72) (Bmor10797aCore.Stage1Bridge.blockMask d 72 24)
  | fuel + 1, k =>
    if Nat.ble k 1 then Split72Plan.leaf (tables d 27 72) (Bmor10797aCore.Stage1Bridge.blockMask d 72 24)
    else
      let lo := Nat.div k 2
      let hi := Nat.sub k lo
      let wLo := Nat.mul 72 lo
      let wHi := Nat.mul 72 hi
      let wTot := Nat.mul 72 k
      Split72Plan.node wLo
        (tables d wLo wTot) (Bmor10797aCore.Stage1Bridge.blockMask d wTot wLo)
        (tables d wHi wTot) (Bmor10797aCore.Stage1Bridge.blockMask d wTot wHi)
        (mkSplit72Aux d fuel lo) (mkSplit72Aux d fuel hi)


def mkSplit72Plan (d k : ℕ) : Split72Plan := mkSplit72Aux d 7 k


def split72Run : Split72Plan → ℕ → List ℕ
  | Split72Plan.leaf t27 m24, x => sDo3A t27 m24 x
  | Split72Plan.node wLo tLo mLo tHi mHi l r, x =>
    forceN x fun x =>
    forceN (trZ tLo (Nat.land x mLo)) fun lo =>
    forceN (trZ tHi (Nat.land (Nat.shiftRight x wLo) mHi)) fun hi =>
    split72Run l lo ++ split72Run r hi


theorem mod_shift_mod_24 (x a b : ℕ) (h : b + 24 ≤ a) :
    ((x % 2 ^ a) >>> b) % 2 ^ 24 = (x >>> b) % 2 ^ 24 := by
  apply Nat.eq_of_testBit_eq; intro t
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases ht : t < 24
  · simp [ht, show b + t < a by omega]
  · simp [ht]


theorem split72Run_eq (d : ℕ) :
    ∀ fuel k f, 1 ≤ k → k ≤ 2 ^ fuel → (∀ i < 2 ^ d, f i < 2 ^ (72 * k)) →
      let res := split72Run (mkSplit72Aux d fuel k) (word (2 ^ (72 * k)) (2 ^ d) f)
      res.length = 3 * k ∧
      ∀ g < 3 * k, res.getD g 0 = word (2 ^ 27) (2 ^ d) (fun i => (f i >>> (24 * g)) % 2 ^ 24) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k f hk1 hkf hf
    have hk : k = 1 := by simp at hkf; omega
    subst hk
    dsimp only
    unfold mkSplit72Aux split72Run
    rw [show 72 * 1 = 72 by decide] at hf ⊢
    rw [sDo3A_eq d _ _ rfl rfl f hf]
    refine ⟨rfl, fun g hg => ?_⟩
    rcases (by omega : g = 0 ∨ g = 1 ∨ g = 2) with rfl | rfl | rfl <;>
      simp [List.getD]
  | succ fuel ih =>
    intro k f hk1 hkf hf
    by_cases hk_le : k ≤ 1
    · have hk : k = 1 := by omega
      subst hk
      dsimp only; unfold mkSplit72Aux split72Run
      simp only [Nat.ble_eq, le_refl, ↓reduceIte]
      rw [show 72 * 1 = 72 by decide] at hf ⊢
      rw [sDo3A_eq d _ _ rfl rfl f hf]
      refine ⟨rfl, fun g hg => ?_⟩
      rcases (by omega : g = 0 ∨ g = 1 ∨ g = 2) with rfl | rfl | rfl <;> simp [List.getD]
    · have hble : Nat.ble k 1 = false := by rw [Bool.eq_false_iff]; intro h; exact hk_le (Nat.ble_eq.mp h)
      dsimp only; unfold mkSplit72Aux
      rw [ite_eq_right (by simp [hble])]
      unfold split72Run
      rw [forceN_eq, forceN_eq, forceN_eq]
      let lo := k / 2
      let hi := k - lo
      have hlo1 : 1 ≤ lo := by dsimp [lo]; omega
      have hhi1 : 1 ≤ hi := by dsimp [lo, hi]; omega
      have hlo_f : lo ≤ 2 ^ fuel := by dsimp [lo]; rw [Nat.pow_succ'] at hkf; omega
      have hhi_f : hi ≤ 2 ^ fuel := by dsimp [lo, hi]; rw [Nat.pow_succ'] at hkf; omega
      have hwLo_le : 72 * lo ≤ 72 * k := by dsimp [lo]; omega
      have hwHi_le : 72 * hi ≤ 72 * k := by dsimp [lo, hi]; omega
      have hxmLo : Nat.land (word (2 ^ (72 * k)) (2 ^ d) f) (Bmor10797aCore.Stage1Bridge.blockMask d (72 * k) (72 * lo)) =
          word (2 ^ (72 * k)) (2 ^ d) (fun i => f i % 2 ^ (72 * lo)) := by
        rw [blockMask_eq d (72 * k) (72 * lo) hwLo_le (by omega)]
        simpa using extractSlice_word (72 * k) 0 (72 * lo) (2 ^ d) f (by omega) (by omega) hf
      have hxLo : trZ (tables d (72 * lo) (72 * k))
          (Nat.land (word (2 ^ (72 * k)) (2 ^ d) f) (Bmor10797aCore.Stage1Bridge.blockMask d (72 * k) (72 * lo))) =
          word (2 ^ (72 * lo)) (2 ^ d) (fun i => f i % 2 ^ (72 * lo)) := by
        rw [trZ_eq, hxmLo]
        exact trim_eq d (72 * lo) (72 * k) (fun i => f i % 2 ^ (72 * lo)) (by omega) hwLo_le
          (fun i _ => Nat.mod_lt _ (Nat.two_pow_pos _))
      have hxmHi : Nat.land (Nat.shiftRight (word (2 ^ (72 * k)) (2 ^ d) f) (72 * lo))
          (Bmor10797aCore.Stage1Bridge.blockMask d (72 * k) (72 * hi)) =
          word (2 ^ (72 * k)) (2 ^ d) (fun i => (f i >>> (72 * lo)) % 2 ^ (72 * hi)) := by
        rw [blockMask_eq d (72 * k) (72 * hi) hwHi_le (by omega)]
        change Nat.land (word (2 ^ (72 * k)) (2 ^ d) f >>> (72 * lo)) _ = _
        exact extractSlice_word (72 * k) (72 * lo) (72 * hi) (2 ^ d) f (by omega) (by dsimp [lo, hi]; omega) hf
      have hxHi : trZ (tables d (72 * hi) (72 * k))
          (Nat.land (Nat.shiftRight (word (2 ^ (72 * k)) (2 ^ d) f) (72 * lo))
            (Bmor10797aCore.Stage1Bridge.blockMask d (72 * k) (72 * hi))) =
          word (2 ^ (72 * hi)) (2 ^ d) (fun i => (f i >>> (72 * lo)) % 2 ^ (72 * hi)) := by
        rw [trZ_eq, hxmHi]
        exact trim_eq d (72 * hi) (72 * k) (fun i => (f i >>> (72 * lo)) % 2 ^ (72 * hi)) (by omega) hwHi_le
          (fun i _ => Nat.mod_lt _ (Nat.two_pow_pos _))
      change (split72Run (mkSplit72Aux d fuel lo)
                (trZ (tables d (72 * lo) (72 * k))
                  (Nat.land (word (2 ^ (72 * k)) (2 ^ d) f) (Bmor10797aCore.Stage1Bridge.blockMask d (72 * k) (72 * lo)))) ++
              split72Run (mkSplit72Aux d fuel hi)
                (trZ (tables d (72 * hi) (72 * k))
                  (Nat.land (Nat.shiftRight (word (2 ^ (72 * k)) (2 ^ d) f) (72 * lo))
                    (Bmor10797aCore.Stage1Bridge.blockMask d (72 * k) (72 * hi))))).length = 3 * k ∧
             ∀ g < 3 * k, (split72Run (mkSplit72Aux d fuel lo)
                (trZ (tables d (72 * lo) (72 * k))
                  (Nat.land (word (2 ^ (72 * k)) (2 ^ d) f) (Bmor10797aCore.Stage1Bridge.blockMask d (72 * k) (72 * lo)))) ++
              split72Run (mkSplit72Aux d fuel hi)
                (trZ (tables d (72 * hi) (72 * k))
                  (Nat.land (Nat.shiftRight (word (2 ^ (72 * k)) (2 ^ d) f) (72 * lo))
                    (Bmor10797aCore.Stage1Bridge.blockMask d (72 * k) (72 * hi))))).getD g 0 =
                word (2 ^ 27) (2 ^ d) fun i => (f i >>> (24 * g)) % 2 ^ 24
      rw [hxLo, hxHi]
      have ihL := ih lo (fun i => f i % 2 ^ (72 * lo)) hlo1 hlo_f (fun i _ => Nat.mod_lt _ (Nat.two_pow_pos _))
      have ihR := ih hi (fun i => (f i >>> (72 * lo)) % 2 ^ (72 * hi)) hhi1 hhi_f (fun i _ => Nat.mod_lt _ (Nat.two_pow_pos _))
      refine ⟨by rw [List.length_append, ihL.1, ihR.1]; dsimp [lo, hi]; omega, fun g hg => ?_⟩
      by_cases hgL : g < 3 * lo
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [ihL.1]; exact hgL),
          ← List.getD_eq_getElem?_getD, ihL.2 g hgL]
        apply word_congr; intro i _
        exact mod_shift_mod_24 (f i) (72 * lo) (24 * g) (by omega)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [ihL.1]; omega),
          ihL.1, ← List.getD_eq_getElem?_getD, ihR.2 (g - 3 * lo) (by dsimp [lo, hi] at hg ⊢; omega)]
        apply word_congr; intro i _
        have hrem : 24 * (g - 3 * lo) + 24 ≤ 72 * hi := by dsimp [lo, hi] at hg ⊢; omega
        rw [mod_shift_mod_24 (f i >>> (72 * lo)) (72 * hi) (24 * (g - 3 * lo)) hrem, ← Nat.shiftRight_add]
        have hadd : 72 * lo + 24 * (g - 3 * lo) = 24 * g := by omega
        rw [hadd]


def tileEdge0 (loWord m288 s0 : ℕ) : ℕ :=
  Nat.shiftRight (Nat.add (Nat.mul s0 (Nat.land loWord m288)) (Nat.sub (Nat.shiftLeft 1 224) 1)) 224


theorem tileEdge0_eq {M : ℕ} {unit : ℕ × ℕ} (hu : Covers M 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (b : ℕ) (hp : tilePasses loWord hiWord (atIndex (atIndex unit 256)) b = true) :
    tileEdge0 loWord (2 ^ 288 - 1) (atIndex (atIndex unit 256) b).1 =
      fastEdge unit (atIndex (atIndex unit 256)) (256 * b) := by
  have _ := hp
  unfold checkMicro at hm
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hm
  have hlt288 : 2 ^ 113 < 2 ^ 288 := Nat.pow_lt_pow_right (by decide) (by decide)
  have hlo0 : loWord % 2 ^ 288 = (atIndex unit 0).1 := by
    rw [hm.1.1]
    simpa [Bmor10797aConv.lane] using Bmor10797aConv.lane_word 288 tileSize _
      (fun k hk => ((ordered_covers (atIndex_covers hu k)).trans (hm.2 k hk)).trans_lt hlt288)
      (i := 0) (by decide)
  unfold fastEdge ceilProd tileEdge0
  have hts : tileSize = 256 := by decide
  rw [hts, Nat.mul_div_cancel_left _ (by decide), Nat.mul_mod_right]
  change ((atIndex (atIndex unit 256) b).1 * (loWord &&& (2 ^ 288 - 1)) + ((1 <<< 224) - 1)) >>> 224 = _
  rw [Nat.and_two_pow_sub_one_eq_mod, hlo0, Nat.shiftLeft_eq, one_mul, Nat.shiftRight_eq_div_pow]


def evalTileBlock (ps : List (ℕ × ℕ × ℕ)) (maxSpan wTot loWord m288 m48 rIn oMask : ℕ)
    (tileUnit : ℕ × ℕ) (b : ℕ) : Option ℕ :=
  let sCur := seedPowS tileUnit b
  fBeq sCur.1 fun sc1 =>
  fBeq (clampEdge (tileEdge0 loWord m288 sc1)) fun e0 =>
  if Nat.beq e0 B0 then some 0
  else
    fBeq (packedTileFast rIn oMask loWord sc1) fun pw =>
    let sNext := seedPowS tileUnit (Nat.add b 1)
    fBeq (clampEdge (tileEdge0 loWord m288 sNext.1)) fun eEnd =>
    evalBlockAdaptive ps maxSpan wTot a1.val a2.val a3.val m48 8 pw e0 eEnd


def evalPageTree (ps : List (ℕ × ℕ × ℕ)) (maxSpan wTot loWord m288 m48 rIn oMask : ℕ)
    (tileUnit : ℕ × ℕ) (dT b : ℕ) : Option ℕ :=
  @Nat.rec (fun _ => ℕ → Option ℕ)
    (fun b => evalTileBlock ps maxSpan wTot loWord m288 m48 rIn oMask tileUnit b)
    (fun dT' ih b =>
      let half := Nat.shiftLeft 1 dT'
      match ih b, ih (Nat.add b half) with
      | some lo, some hi =>
        fBeq lo fun lo' => fBeq hi fun hi' =>
        some (if Nat.beq hi' 0 then lo' else Nat.add lo' (Nat.shiftLeft hi' (Nat.mul wTot (Nat.mul 256 half))))
      | _, _ => none)
    dT b


theorem evalPageTree_zero (ps : List (ℕ × ℕ × ℕ)) (maxSpan wTot loWord m288 m48 rIn oMask : ℕ)
    (tileUnit : ℕ × ℕ) (b : ℕ) :
    evalPageTree ps maxSpan wTot loWord m288 m48 rIn oMask tileUnit 0 b =
      evalTileBlock ps maxSpan wTot loWord m288 m48 rIn oMask tileUnit b := rfl


theorem evalPageTree_succ (ps : List (ℕ × ℕ × ℕ)) (maxSpan wTot loWord m288 m48 rIn oMask : ℕ)
    (tileUnit : ℕ × ℕ) (dT b : ℕ) :
    evalPageTree ps maxSpan wTot loWord m288 m48 rIn oMask tileUnit (dT + 1) b =
      (let half := Nat.shiftLeft 1 dT
       match evalPageTree ps maxSpan wTot loWord m288 m48 rIn oMask tileUnit dT b,
             evalPageTree ps maxSpan wTot loWord m288 m48 rIn oMask tileUnit dT (Nat.add b half) with
       | some lo, some hi =>
         fBeq lo fun lo' => fBeq hi fun hi' =>
         some (if Nat.beq hi' 0 then lo' else Nat.add lo' (Nat.shiftLeft hi' (Nat.mul wTot (Nat.mul 256 half))))
       | _, _ => none) := rfl


def mergeSplitPages (shPage : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs =>
    (if Nat.beq b 0 then a else Nat.add a (Nat.shiftLeft b shPage)) :: mergeSplitPages shPage as bs


def evalBatchPages (ps : List (ℕ × ℕ × ℕ)) (maxSpan wTot loWord m288 m48 rIn oMask : ℕ)
    (tileUnit : ℕ × ℕ) (dTile : ℕ) (plan : Split72Plan) (shPage : ℕ) :
    ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, acc => some acc
  | k + 1, bCur, acc =>
    match evalPageTree ps maxSpan wTot loWord m288 m48 rIn oMask tileUnit dTile bCur with
    | none => none
    | some pgW =>
      forceN pgW fun pgW =>
      forceListN (split72Run plan pgW) fun gs =>
      forceListN (if acc.isEmpty then gs else mergeSplitPages shPage gs acc) fun nextAcc =>
      evalBatchPages ps maxSpan wTot loWord m288 m48 rIn oMask tileUnit dTile plan shPage k
        (Nat.sub bCur (Nat.shiftLeft 1 dTile)) nextAcc


theorem mergeSplitPages_getD (shPage : ℕ) (xs ys : List ℕ) (g : ℕ)
    (hlen : xs.length = ys.length) (hg : g < xs.length) :
    (mergeSplitPages shPage xs ys).getD g 0 = xs.getD g 0 + ys.getD g 0 * 2 ^ shPage := by
  induction xs generalizing ys g with
  | nil => simp at hg
  | cons a as ih =>
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases g with
      | zero =>
        simp only [mergeSplitPages, List.getD_cons_zero]
        by_cases hb0 : Nat.beq b 0 = true
        · simp [hb0, Nat.beq_eq.mp hb0]
        · simp [hb0, Nat.shiftLeft_eq]
      | succ k =>
        simp only [mergeSplitPages, List.getD_cons_succ]
        exact ih bs k hlen (by simp only [List.length_cons] at hg; omega)


theorem word_group_24_lt_72 (N72 G : ℕ) (f : ℕ → ℕ) (hG : G ≤ 3 * N72)
    (hf : ∀ g < G, f g < 2 ^ 24) :
    ∀ g < 3 * N72,
      ((word (2 ^ 24) G f) >>> (24 * g)) % 2 ^ 24 = if g < G then f g else 0 := by
  have hext : word (2 ^ 24) G f = word (2 ^ 24) (3 * N72) (fun g => if g < G then f g else 0) := by
    rw [word_congr (2 ^ 24) G f (fun g => if g < G then f g else 0) (fun g hg => (ite_eq_left hg).symm)]
    exact word_zero_tail (2 ^ 24) G (3 * N72) (fun g => if g < G then f g else 0) hG
      (fun k hk _ => by simp only [ite_eq_right_iff]; intro h; omega)
  intro g hg
  rw [hext]
  exact Bmor10797aConv.lane_word 24 (3 * N72) (fun g => if g < G then f g else 0)
    (fun k hk => by split_ifs with h; exact hf k h; decide) (i := g) hg

end Bmor10797aEngine
end
