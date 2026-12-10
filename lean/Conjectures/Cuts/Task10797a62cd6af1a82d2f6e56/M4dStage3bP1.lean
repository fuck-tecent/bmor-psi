import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M3SplitCyclic
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M2BmorCore
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M4aStage01
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M4bStage2
import Conjectures.Cuts.Task10797a62cd6af1a82d2f6e56.M4cStage3a

noncomputable section
namespace Bmor10797aEngine

open Finset Bmor10797aCore.Edges Bmor10797aCore.Density Bmor10797aCore.SparsePeriod
open Bmor10797aCore.SparseScan Bmor10797aCore.EndpointRank Bmor10797aCore.LogShort
open Bmor10797aCore.AtomTuples Bmor10797aCore.BinTransfer Bmor10797aCore.ShortMass
open Bmor10797aCore.Stage3Bridge Bmor10797aCore.WheelSheets Bmor10797aCore.Stage1Bridge
open Bmor10797aCore.RegState Bmor10797aCore.IntegerNode Bmor10797aCore.Grid
open Bmor10797aCore.Boxes Bmor10797aConv


-- ============================================================
-- Stage 3B: Generalized 81-bit Window Check
-- ============================================================

theorem nat_shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
theorem nat_shl_eq (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
theorem nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
theorem nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
theorem nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem nat_land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
theorem nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl


theorem word_const_mul (w n c : ℕ) :
    fastOnes w n * c = word (2 ^ w) n (fun _ => c) := by
  rw [fastOnes_eq]; simp only [word, Finset.sum_mul, one_mul]
  refine Finset.sum_congr rfl fun _ _ => by ring


theorem list_sum_range (f : ℕ → ℕ) : ∀ k, ((List.range k).map f).sum = ∑ i ∈ Finset.range k, f i
  | 0 => by simp
  | k + 1 => by rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, list_sum_range f k]; simp


def allLeW (oWhi a b : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.sub (Nat.add oWhi b) a) oWhi) oWhi


theorem allLeW_sound (w m N o a b : ℕ) (fa fb : ℕ → ℕ)
    (hm : m < w)
    (ho : o = word (2 ^ w) N (fun _ => 2 ^ m))
    (ha : a = word (2 ^ w) N fa) (hb : b = word (2 ^ w) N fb)
    (hfa : ∀ k < N, fa k < 2 ^ m) (hfb : ∀ k < N, fb k < 2 ^ m)
    (hok : allLeW o a b = true) : ∀ k < N, fa k ≤ fb k := by
  have hw0 : 0 < w := by omega
  have h2m_le : 2 ^ m + 2 ^ m ≤ 2 ^ w := by
    calc 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ']; ring
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hm
  have ho_lt : ∀ k < N, 2 ^ m < 2 ^ w := fun _ _ => Nat.pow_lt_pow_right (by decide) hm
  have hfa_lt : ∀ k < N, fa k < 2 ^ w := fun k hk => (hfa k hk).trans (ho_lt k hk)
  have hfb_lt : ∀ k < N, fb k < 2 ^ w := fun k hk => (hfb k hk).trans (ho_lt k hk)
  have hob_lt : ∀ k < N, 2 ^ m + fb k < 2 ^ w := fun k hk => by have := hfb k hk; omega
  have hdiff_lt : ∀ k < N, (2 ^ m + fb k - fa k) < 2 ^ w := fun k hk => by
    have := hfa k hk; have := hfb k hk; omega
  have hob : o + b = word (2 ^ w) N (fun k => 2 ^ m + fb k) := by
    rw [ho, hb, word_add]
  have hsub_eq : o + b - a = word (2 ^ w) N (fun k => 2 ^ m + fb k - fa k) := by
    apply Nat.sub_eq_of_eq_add
    rw [hob, ha, word_add]
    apply word_congr; intro k hk; have := hfa k hk; omega
  unfold allLeW at hok
  have hand : Nat.land (o + b - a) o = o := Nat.beq_eq.mp hok
  intro k hk
  have htb := congrArg (fun x => x.testBit (w * k + m)) hand
  change ((o + b - a &&& o).testBit (w * k + m)) = o.testBit (w * k + m) at htb
  rw [Nat.testBit_and, hsub_eq, ho,
    Bmor10797aCore.word_testBit w N _ hdiff_lt (w * k + m),
    Bmor10797aCore.word_testBit w N _ ho_lt (w * k + m)] at htb
  have hlt_wk : w * k + m < w * N := by
    have h1 : w * k + m < w * k + w := Nat.add_lt_add_left hm _
    have h2 : w * (k + 1) ≤ w * N := Nat.mul_le_mul_left w hk
    nlinarith
  have hdiv : (w * k + m) / w = k := by
    rw [add_comm, Nat.add_mul_div_left _ _ hw0, Nat.div_eq_of_lt hm, zero_add]
  have hmod : (w * k + m) % w = m := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  have hm1 : (2 ^ m).testBit m = true := by simp
  simp only [ite_eq_left hlt_wk, hdiv, hmod, hm1, Bool.and_true] at htb
  have h2m_pos : 0 < 2 ^ m := Nat.two_pow_pos m
  by_contra hlt_ba
  have hba : 2 ^ m + fb k - fa k < 2 ^ m := by omega
  have hfl : (2 ^ m + fb k - fa k).testBit m = false := Nat.testBit_lt_two_pow hba
  rw [hfl] at htb
  exact Bool.false_ne_true htb


theorem splitMod3_eq (w K d : ℕ) (g : ℕ → ℕ) (hw : 0 < w) (hd : d < 3)
    (hg : ∀ i < 3 * K, g i < 2 ^ w) :
    Nat.land ((word (2 ^ w) (3 * K) g) >>> (w * d)) (fastOnes (3 * w) K * (2 ^ w - 1)) =
      word (2 ^ (3 * w)) K (fun m => g (3 * m + d)) := by
  change ((word (2 ^ w) (3 * K) g) >>> (w * d)) &&& (fastOnes (3 * w) K * (2 ^ w - 1)) = _
  have hmask : fastOnes (3 * w) K * (2 ^ w - 1) = word (2 ^ (3 * w)) K (fun _ => 2 ^ w - 1) :=
    word_const_mul (3 * w) K (2 ^ w - 1)
  have hm_lt : ∀ i < K, 2 ^ w - 1 < 2 ^ (3 * w) := fun _ _ =>
    lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos w) (by decide)) (Nat.pow_le_pow_right (by decide) (by omega))
  have hgd_lt : ∀ m < K, g (3 * m + d) < 2 ^ (3 * w) := fun m hm =>
    (hg (3 * m + d) (by omega)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hpack_lt : ∀ i < 3 * K, g i < 2 ^ w := hg
  rw [hmask]
  apply Nat.eq_of_testBit_eq; intro t
  simp only [Nat.testBit_and, Nat.testBit_shiftRight]
  rw [Bmor10797aCore.word_testBit w (3 * K) g hpack_lt (w * d + t),
    Bmor10797aCore.word_testBit (3 * w) K _ hm_lt t,
    Bmor10797aCore.word_testBit (3 * w) K _ hgd_lt t]
  by_cases ht : t < 3 * w * K
  · simp only [ht, ↓reduceIte]
    have hm_ltK : t / (3 * w) < K := (Nat.div_lt_iff_lt_mul (by omega : 0 < 3 * w)).mpr (by rw [Nat.mul_comm]; exact ht)
    have hrem : t % (3 * w) < 3 * w := Nat.mod_lt t (by omega)
    by_cases hrw : t % (3 * w) < w
    · have ht_lt : w * d + t < w * (3 * K) := by
        have hdm := Nat.div_add_mod t (3 * w)
        nlinarith
      have hdiv : (w * d + t) / w = 3 * (t / (3 * w)) + d := by
        have hdm := Nat.div_add_mod t (3 * w)
        rw [show w * d + t = (t % (3 * w)) + w * (3 * (t / (3 * w)) + d) by linarith,
          Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hrw, zero_add]
      have hmod : (w * d + t) % w = t % (3 * w) := by
        have hdm := Nat.div_add_mod t (3 * w)
        rw [show w * d + t = w * (3 * (t / (3 * w)) + d) + (t % (3 * w)) by linarith,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hrw]
      have htb_m : (2 ^ w - 1).testBit (t % (3 * w)) = true := by
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hrw
      rw [ite_eq_left ht_lt, hdiv, hmod, htb_m, Bool.and_true]
    · have htb_m : (2 ^ w - 1).testBit (t % (3 * w)) = false := by
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false hrw
      have htb_g : (g (3 * (t / (3 * w)) + d)).testBit (t % (3 * w)) = false :=
        Nat.testBit_lt_two_pow ((hg _ (by omega)).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [htb_m, Bool.and_false, htb_g]
  · simp only [ht, ↓reduceIte, Bool.and_false]


def foldPQMod3 (mCol81 B81m1 B81m1Sq z : ℕ) : ℕ × ℕ :=
  fBeq z fun z =>
  fBeq (Nat.land z mCol81) fun c0 =>
  fBeq (Nat.land (Nat.shiftRight z 27) mCol81) fun c1 =>
  fBeq (Nat.land (Nat.shiftRight z 54) mCol81) fun c2 =>
  fBeq (Nat.add (Nat.add c0 c1) c2) fun s3 =>
  fBeq (Nat.add c1 (Nat.mul 2 c2)) fun r3 =>
  fBeq (Nat.mod s3 B81m1Sq) fun sMod =>
  (Nat.mod sMod B81m1, Nat.add (Nat.mul 3 (Nat.div sMod B81m1)) (Nat.mod r3 B81m1))


theorem pow_mod_one (B1 : ℕ) : ∀ j : ℕ, (B1 + 1) ^ j ≡ 1 [MOD B1]
  | 0 => rfl
  | j + 1 => by
    rw [pow_succ]
    have h1 : (B1 + 1) ^ j * (B1 + 1) ≡ B1 + 1 [MOD B1] := by
      simpa [one_mul] using (pow_mod_one B1 j).mul_right (B1 + 1)
    have h2 : B1 + 1 ≡ 1 [MOD B1] := by
      change (B1 + 1) % B1 = 1 % B1; rw [Nat.add_mod_left]
    exact h1.trans h2


theorem pow_mod_sq (B1 : ℕ) : ∀ j : ℕ, (B1 + 1) ^ j ≡ 1 + j * B1 [MOD B1 ^ 2]
  | 0 => by simp [Nat.ModEq]
  | j + 1 => by
    rw [pow_succ]
    have h1 := (pow_mod_sq B1 j).mul_right (B1 + 1)
    have h2 : (1 + j * B1) * (B1 + 1) = 1 + (j + 1) * B1 + j * B1 ^ 2 := by ring
    have h3 : 1 + (j + 1) * B1 + j * B1 ^ 2 ≡ 1 + (j + 1) * B1 [MOD B1 ^ 2] := by
      simp [Nat.ModEq, Nat.add_mul_mod_self_right]
    rw [h2] at h1
    exact h1.trans h3


theorem word_mod_sq_eq (B1 K : ℕ) (f : ℕ → ℕ) :
    word (B1 + 1) K f ≡ (∑ m ∈ Finset.range K, f m) + B1 * (∑ m ∈ Finset.range K, m * f m) [MOD B1 ^ 2] := by
  induction K with
  | zero => simp [word, Nat.ModEq]
  | succ K ih =>
    rw [word_split (B1 + 1) K 1, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [word, Finset.sum_range_one, pow_zero, mul_one, Nat.add_zero]
    have hterm : (B1 + 1) ^ K * f K ≡ f K + B1 * (K * f K) [MOD B1 ^ 2] := by
      have h1 := (pow_mod_sq B1 K).mul_right (f K)
      rwa [show (1 + K * B1) * f K = f K + B1 * (K * f K) by ring] at h1
    have hsum := ih.add hterm
    rwa [show (∑ m ∈ Finset.range K, f m) + B1 * (∑ m ∈ Finset.range K, m * f m) + (f K + B1 * (K * f K)) =
        (∑ m ∈ Finset.range K, f m + f K) + B1 * (∑ m ∈ Finset.range K, m * f m + K * f K) by ring] at hsum


theorem word_mod_one_eq (B1 K : ℕ) (f : ℕ → ℕ) :
    word (B1 + 1) K f ≡ ∑ m ∈ Finset.range K, f m [MOD B1] := by
  induction K with
  | zero => simp [word, Nat.ModEq]
  | succ K ih =>
    rw [word_split (B1 + 1) K 1, Finset.sum_range_succ]
    simp only [word, Finset.sum_range_one, pow_zero, mul_one, Nat.add_zero]
    have hterm : (B1 + 1) ^ K * f K ≡ f K [MOD B1] := by
      simpa [one_mul] using (pow_mod_one B1 K).mul_right (f K)
    exact ih.add hterm


theorem sum_range_three_mul (K : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range (3 * K), f i) = ∑ m ∈ Finset.range K, (f (3 * m) + f (3 * m + 1) + f (3 * m + 2)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero]


theorem foldPQMod3_sound (nCol81 prefLen z : ℕ) (g : ℕ → ℕ)
    (hnCol : nCol81 ≤ 520000) (hlen : prefLen ≤ 3 * nCol81) (hg : ∀ i < prefLen, g i < 2 ^ 21)
    (hz : z = word (2 ^ 27) prefLen g) :
    foldPQMod3 (fastOnes 81 nCol81 * (2 ^ 27 - 1)) (2 ^ 81 - 1) ((2 ^ 81 - 1) * (2 ^ 81 - 1)) z =
      (∑ i ∈ Finset.range prefLen, g i, ∑ i ∈ Finset.range prefLen, i * g i) := by
  let g' : ℕ → ℕ := fun i => if i < prefLen then g i else 0
  have hg'27 : ∀ i < 3 * nCol81, g' i < 2 ^ 27 := fun i _ => by
    dsimp [g']; split_ifs with h
    · exact (hg i h).trans (by decide)
    · positivity
  have hg'20 : ∀ i < 3 * nCol81, g' i < 2 ^ 21 := fun i _ => by
    dsimp [g']; split_ifs with h
    · exact hg i h
    · positivity
  have hz' : z = word (2 ^ 27) (3 * nCol81) g' := by
    rw [hz, show 3 * nCol81 = prefLen + (3 * nCol81 - prefLen) by omega, word_split (2 ^ 27) prefLen]
    have hw0 : word (2 ^ 27) (3 * nCol81 - prefLen) (fun j => g' (prefLen + j)) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      dsimp [g']; rw [ite_eq_right (by intro h; omega), zero_mul]
    rw [hw0, mul_zero, add_zero]
    apply word_congr; intro i hi
    dsimp [g']; rw [ite_eq_left hi]
  have h81 : 3 * 27 = 81 := by decide
  have hc0 : Nat.land z (fastOnes 81 nCol81 * (2 ^ 27 - 1)) =
      word (2 ^ 81) nCol81 (fun m => g' (3 * m)) := by
    have h := splitMod3_eq 27 nCol81 0 g' (by decide) (by decide) hg'27
    rw [Nat.mul_zero, Nat.shiftRight_zero, h81, ← hz'] at h
    rw [h]; apply word_congr; intro m _; rw [Nat.add_zero]
  have hc1 : Nat.land (Nat.shiftRight z 27) (fastOnes 81 nCol81 * (2 ^ 27 - 1)) =
      word (2 ^ 81) nCol81 (fun m => g' (3 * m + 1)) := by
    have h := splitMod3_eq 27 nCol81 1 g' (by decide) (by decide) hg'27
    rw [Nat.mul_one, h81, ← hz', ← nat_shr_eq] at h; exact h
  have hc2 : Nat.land (Nat.shiftRight z 54) (fastOnes 81 nCol81 * (2 ^ 27 - 1)) =
      word (2 ^ 81) nCol81 (fun m => g' (3 * m + 2)) := by
    have h := splitMod3_eq 27 nCol81 2 g' (by decide) (by decide) hg'27
    rw [show 27 * 2 = 54 by decide, h81, ← hz', ← nat_shr_eq] at h; exact h
  set B1 := 2 ^ 81 - 1
  have hB1_pos : 0 < B1 := by dsimp [B1]; have := Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 1 ≤ 81); omega
  have h81_eq : B1 + 1 = 2 ^ 81 := Nat.sub_add_cancel Nat.one_le_two_pow
  let sFn : ℕ → ℕ := fun m => g' (3 * m) + g' (3 * m + 1) + g' (3 * m + 2)
  let rFn : ℕ → ℕ := fun m => g' (3 * m + 1) + 2 * g' (3 * m + 2)
  have hs3_w : Nat.add (Nat.add (Nat.land z (fastOnes 81 nCol81 * (2 ^ 27 - 1)))
      (Nat.land (Nat.shiftRight z 27) (fastOnes 81 nCol81 * (2 ^ 27 - 1))))
      (Nat.land (Nat.shiftRight z 54) (fastOnes 81 nCol81 * (2 ^ 27 - 1))) = word (2 ^ 81) nCol81 sFn := by
    rw [nat_add_eq, nat_add_eq, hc0, hc1, hc2, word_add, word_add]
  have hr3_w : Nat.add (Nat.land (Nat.shiftRight z 27) (fastOnes 81 nCol81 * (2 ^ 27 - 1)))
      (Nat.mul 2 (Nat.land (Nat.shiftRight z 54) (fastOnes 81 nCol81 * (2 ^ 27 - 1)))) = word (2 ^ 81) nCol81 rFn := by
    have h2r : 2 * word (2 ^ 81) nCol81 (fun m => g' (3 * m + 2)) =
        word (2 ^ 81) nCol81 (fun m => 2 * g' (3 * m + 2)) := by
      simp only [word, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [nat_add_eq, nat_mul_eq, hc1, hc2, h2r, word_add]
  have hsumP_eq : ∑ i ∈ Finset.range prefLen, g i = ∑ m ∈ Finset.range nCol81, sFn m := by
    have hs1 : ∑ i ∈ Finset.range prefLen, g i = ∑ i ∈ Finset.range (3 * nCol81), g' i := by
      rw [show 3 * nCol81 = prefLen + (3 * nCol81 - prefLen) by omega, Finset.sum_range_add]
      have hz0 : ∑ j ∈ Finset.range (3 * nCol81 - prefLen), g' (prefLen + j) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        dsimp [g']; rw [ite_eq_right (by intro h; omega)]
      rw [hz0, add_zero]
      exact Finset.sum_congr rfl fun i hi => by dsimp [g']; rw [ite_eq_left (Finset.mem_range.mp hi)]
    rw [hs1, sum_range_three_mul]
  have hsumQ_eq : ∑ i ∈ Finset.range prefLen, i * g i =
      3 * (∑ m ∈ Finset.range nCol81, m * sFn m) + ∑ m ∈ Finset.range nCol81, rFn m := by
    have hsq1 : ∑ i ∈ Finset.range prefLen, i * g i = ∑ i ∈ Finset.range (3 * nCol81), i * g' i := by
      rw [show 3 * nCol81 = prefLen + (3 * nCol81 - prefLen) by omega, Finset.sum_range_add]
      have hz0 : ∑ j ∈ Finset.range (3 * nCol81 - prefLen), (prefLen + j) * g' (prefLen + j) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        dsimp [g']; rw [ite_eq_right (by intro h; omega), mul_zero]
      rw [hz0, add_zero]
      exact Finset.sum_congr rfl fun i hi => by dsimp [g']; rw [ite_eq_left (Finset.mem_range.mp hi)]
    rw [hsq1, sum_range_three_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp [sFn, rFn]; ring
  have hP_lt : (∑ m ∈ Finset.range nCol81, sFn m) < B1 := by
    have hle : ∀ m ∈ Finset.range nCol81, sFn m ≤ 3 * 2 ^ 21 := fun m hm => by
      have hm' := Finset.mem_range.mp hm
      have h0 := hg'20 (3 * m) (by omega)
      have h1 := hg'20 (3 * m + 1) (by omega)
      have h2 := hg'20 (3 * m + 2) (by omega)
      dsimp [sFn]; omega
    calc ∑ m ∈ Finset.range nCol81, sFn m
        ≤ ∑ _m ∈ Finset.range nCol81, 3 * 2 ^ 21 := Finset.sum_le_sum hle
      _ = nCol81 * (3 * 2 ^ 21) := by simp
      _ ≤ 520000 * (3 * 2 ^ 21) := Nat.mul_le_mul_right _ hnCol
      _ < B1 := by dsimp [B1]; decide
  have hQ0_lt : (∑ m ∈ Finset.range nCol81, m * sFn m) < B1 := by
    have hle : ∀ m ∈ Finset.range nCol81, m * sFn m ≤ 520000 * (3 * 2 ^ 21) := fun m hm => by
      have hm' := Finset.mem_range.mp hm
      have h0 := hg'20 (3 * m) (by omega)
      have h1 := hg'20 (3 * m + 1) (by omega)
      have h2 := hg'20 (3 * m + 2) (by omega)
      have hs : sFn m ≤ 3 * 2 ^ 21 := by dsimp [sFn]; omega
      nlinarith
    calc ∑ m ∈ Finset.range nCol81, m * sFn m
        ≤ ∑ _m ∈ Finset.range nCol81, (520000 * (3 * 2 ^ 21)) := Finset.sum_le_sum hle
      _ = nCol81 * (520000 * (3 * 2 ^ 21)) := by simp
      _ ≤ 520000 * (520000 * (3 * 2 ^ 21)) := Nat.mul_le_mul_right _ hnCol
      _ < B1 := by dsimp [B1]; decide
  have hR_lt : (∑ m ∈ Finset.range nCol81, rFn m) < B1 := by
    have hle : ∀ m ∈ Finset.range nCol81, rFn m ≤ 3 * 2 ^ 21 := fun m hm => by
      have hm' := Finset.mem_range.mp hm
      have h1 := hg'20 (3 * m + 1) (by omega)
      have h2 := hg'20 (3 * m + 2) (by omega)
      dsimp [rFn]; omega
    calc ∑ m ∈ Finset.range nCol81, rFn m
        ≤ ∑ _m ∈ Finset.range nCol81, 3 * 2 ^ 21 := Finset.sum_le_sum hle
      _ = nCol81 * (3 * 2 ^ 21) := by simp
      _ ≤ 520000 * (3 * 2 ^ 21) := Nat.mul_le_mul_right _ hnCol
      _ < B1 := by dsimp [B1]; decide
  have hsMod_lt : (∑ m ∈ Finset.range nCol81, sFn m) + B1 * (∑ m ∈ Finset.range nCol81, m * sFn m) < B1 * B1 := by
    nlinarith
  have hsMod_eq : (word (2 ^ 81) nCol81 sFn) % (B1 * B1) =
      (∑ m ∈ Finset.range nCol81, sFn m) + B1 * (∑ m ∈ Finset.range nCol81, m * sFn m) := by
    have hm := word_mod_sq_eq B1 nCol81 sFn
    rw [h81_eq, pow_two] at hm
    change (word (2 ^ 81) nCol81 sFn) % (B1 * B1) = ((∑ m ∈ Finset.range nCol81, sFn m) + B1 * ∑ m ∈ Finset.range nCol81, m * sFn m) % (B1 * B1) at hm
    rw [hm, Nat.mod_eq_of_lt hsMod_lt]
  have hrMod_eq : (word (2 ^ 81) nCol81 rFn) % B1 = ∑ m ∈ Finset.range nCol81, rFn m := by
    have hm := word_mod_one_eq B1 nCol81 rFn
    rw [h81_eq] at hm
    change (word (2 ^ 81) nCol81 rFn) % B1 = (∑ m ∈ Finset.range nCol81, rFn m) % B1 at hm
    rw [hm, Nat.mod_eq_of_lt hR_lt]
  unfold foldPQMod3
  rw [fBeq_eq, fBeq_eq, fBeq_eq, fBeq_eq, fBeq_eq, fBeq_eq, fBeq_eq, hs3_w, hr3_w]
  simp only [nat_mod_eq, nat_div_eq, nat_add_eq, nat_mul_eq, hsMod_eq, hrMod_eq]
  have hP_sum : ((∑ m ∈ Finset.range nCol81, sFn m) + B1 * ∑ m ∈ Finset.range nCol81, m * sFn m) % B1 =
      ∑ i ∈ Finset.range prefLen, g i := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hP_lt, hsumP_eq]
  have hQ_sum : 3 * (((∑ m ∈ Finset.range nCol81, sFn m) + B1 * ∑ m ∈ Finset.range nCol81, m * sFn m) / B1) +
      ∑ m ∈ Finset.range nCol81, rFn m = ∑ i ∈ Finset.range prefLen, i * g i := by
    rw [Nat.add_mul_div_left _ _ hB1_pos, Nat.div_eq_of_lt hP_lt, zero_add, hsumQ_eq]
  exact congrArg₂ Prod.mk hP_sum hQ_sum


def tailQ (base : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, w => Nat.add (Nat.mul base (Nat.land w (2 ^ 27 - 1))) (tailQ (Nat.add base 1) k (Nat.shiftRight w 27))


theorem tailQ_eq : ∀ (k base off len : ℕ) (g : ℕ → ℕ),
    off + k ≤ len → (∀ i < len, g i < 2 ^ 27) →
    tailQ base k ((word (2 ^ 27) len g) >>> (27 * off)) =
      ∑ r ∈ Finset.range k, (base + r) * g (off + r)
  | 0, _, _, _, _, _, _ => by simp [tailQ]
  | k + 1, base, off, len, g, hle, hg => by
    unfold tailQ
    have hsplit : word (2 ^ 27) len g =
        word (2 ^ 27) off g + 2 ^ (27 * off) * word (2 ^ 27) (len - off) (fun r => g (off + r)) := by
      have := word_split (2 ^ 27) off (len - off) g
      rw [show off + (len - off) = len by omega, ← pow_mul] at this
      exact this
    have hlo : word (2 ^ 27) off g < 2 ^ (27 * off) := by
      have := word_bound (2 ^ 27) off g (by positivity) fun i hi => hg i (by omega)
      rw [← pow_mul] at this
      exact this
    have hrsh : (word (2 ^ 27) len g) >>> (27 * off) =
        word (2 ^ 27) (len - off) (fun r => g (off + r)) := by
      rw [Nat.shiftRight_eq_div_pow, hsplit, Nat.mul_comm (2 ^ (27 * off)),
        Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo, zero_add]
    have hhead : (word (2 ^ 27) (len - off) (fun r => g (off + r))).land (2 ^ 27 - 1) = g off := by
      change (word (2 ^ 27) (len - off) (fun r => g (off + r))) &&& (2 ^ 27 - 1) = _
      rw [Nat.and_two_pow_sub_one_eq_mod, show len - off = 1 + (len - off - 1) by omega,
        word_split (2 ^ 27) 1 (len - off - 1)]
      simp only [word, Finset.sum_range_one, pow_zero, mul_one, pow_one, Nat.add_zero]
      rw [Nat.mul_comm (2 ^ 27), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hg off (by omega))]
    have hstep : Nat.shiftRight ((word (2 ^ 27) len g) >>> (27 * off)) 27 =
        (word (2 ^ 27) len g) >>> (27 * (off + 1)) := by
      rw [nat_shr_eq, ← Nat.shiftRight_add, Nat.mul_add, Nat.mul_one]
    have ih := tailQ_eq k (base + 1) (off + 1) len g (by omega) hg
    rw [hstep, hrsh, hhead, ih, nat_add_eq, nat_mul_eq, Finset.sum_range_succ']
    simp only [Nat.add_zero, Nat.add_assoc]
    rw [add_comm]
    refine congrArg₂ (· + ·) ?_ rfl
    refine Finset.sum_congr rfl fun r _ => ?_
    ring_nf


theorem tailQ_le (base bias0 off k len : ℕ) (g : ℕ → ℕ)
    (hba : base = bias0 + off) (hle : off + k ≤ len) :
    (∑ r ∈ Finset.range k, (base + r) * g (off + r)) ≤ ∑ i ∈ Finset.range len, (bias0 + i) * g i := by
  rw [hba]
  have heq : (∑ r ∈ Finset.range k, (bias0 + off + r) * g (off + r)) =
      ∑ r ∈ Finset.range k, (bias0 + (off + r)) * g (off + r) :=
    Finset.sum_congr rfl fun r _ => by rw [Nat.add_assoc]
  have h1 : (∑ r ∈ Finset.range k, (bias0 + off + r) * g (off + r)) ≤
      ∑ i ∈ Finset.range (off + k), (bias0 + i) * g i := by
    rw [heq, Finset.sum_range_add]
    exact Nat.le_add_left _ _
  have h2 : (∑ i ∈ Finset.range (off + k), (bias0 + i) * g i) ≤ ∑ i ∈ Finset.range len, (bias0 + i) * g i := by
    have hlen : len = (off + k) + (len - (off + k)) := by omega
    conv_rhs => rw [hlen, Finset.sum_range_add]
    exact Nat.le_add_right _ _
  exact h1.trans h2


def mkBitSelMasksK (W K N : ℕ) : List (ℕ × ℕ) :=
  (List.range K).map fun b => (b, bitSelMask W K b N)


def bitMulNF (acc z : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => acc
  | (b, m) :: rest => bitMulNF (Nat.add acc (Nat.shiftLeft (Nat.land z m) b)) z rest


theorem sum_testBit_range (k : ℕ) : ∀ n : ℕ, n < 2 ^ k →
    (∑ b ∈ Finset.range k, if n.testBit b then 2 ^ b else 0) = n := by
  induction k with
  | zero => intro n hn; rw [pow_zero, Nat.lt_one_iff] at hn; subst hn; simp
  | succ k ih =>
    intro n hn
    rw [Finset.sum_range_succ']
    have hdiv : n / 2 < 2 ^ k := by rw [Nat.pow_succ'] at hn; omega
    have ih' := ih (n / 2) hdiv
    have hshift : ∀ b, n.testBit (b + 1) = (n / 2).testBit b := fun b => by
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_succ', Nat.div_div_eq_div_mul]
    have hite : ∀ b, (if n.testBit (b + 1) then 2 ^ (b + 1) else 0) =
        2 * (if (n / 2).testBit b then 2 ^ b else 0) := fun b => by
      rw [hshift b, pow_succ']; split_ifs <;> ring
    simp_rw [hite, ← Finset.mul_sum, ih']
    have h0 : n.testBit 0 = decide (n % 2 = 1) := by
      simp only [Nat.testBit, Nat.shiftRight_zero, Nat.and_comm, Nat.and_one_is_mod]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    rw [h0]
    by_cases hmod : n % 2 = 1
    · simp [hmod]; omega
    · have hmod0 : n % 2 = 0 := by omega
      simp [hmod]; omega


theorem word_land_bitmask (W N : ℕ) (f m : ℕ → ℕ) (hW : 0 < W)
    (hf : ∀ i < N, f i < 2 ^ W) (hm : ∀ i < N, m i = 0 ∨ m i = 2 ^ W - 1) :
    Nat.land (word (2 ^ W) N f) (word (2 ^ W) N m) =
      word (2 ^ W) N (fun i => if m i = 0 then 0 else f i) := by
  have hm_lt : ∀ i < N, m i < 2 ^ W := fun i hi => by
    rcases hm i hi with h0 | h1
    · rw [h0]; positivity
    · rw [h1]; exact Nat.sub_lt (Nat.two_pow_pos W) (by decide)
  have hres_lt : ∀ i < N, (if m i = 0 then 0 else f i) < 2 ^ W := fun i hi => by
    split_ifs; positivity; exact hf i hi
  apply Nat.eq_of_testBit_eq; intro t
  change (word (2 ^ W) N f &&& word (2 ^ W) N m).testBit t = _
  rw [Nat.testBit_and, Bmor10797aCore.word_testBit W N f hf t,
    Bmor10797aCore.word_testBit W N m hm_lt t,
    Bmor10797aCore.word_testBit W N _ hres_lt t]
  by_cases ht : t < W * N
  · have hq : t / W < N := (Nat.div_lt_iff_lt_mul hW).mpr (by rw [mul_comm N W]; exact ht)
    simp only [ite_eq_left ht]
    rcases hm (t / W) hq with h0 | h1
    · simp [h0]
    · have hmod : t % W < W := Nat.mod_lt t hW
      have hne : 2 ^ W - 1 ≠ 0 := by have := Nat.one_lt_two_pow hW.ne'; omega
      simp [h1, hne, Nat.testBit_two_pow_sub_one, hmod]
  · simp [ht]


theorem bitMulNF_loop_eq (W K N : ℕ) (hW : 0 < W) (hN : N ≤ 2 ^ K)
    (f : ℕ → ℕ) (hf : ∀ m < N, f m < 2 ^ W) (z : ℕ) (hz : z = word (2 ^ W) N f) :
    ∀ (ps : List (ℕ × ℕ)) (acc : ℕ) (accFn : ℕ → ℕ),
      acc = word (2 ^ W) N accFn →
      (∀ shb ∈ ps, shb.2 < K) →
      bitMulNF acc z (ps.map fun shb => (shb.1, bitSelMask W K shb.2 N)) =
        word (2 ^ W) N (fun m => accFn m + (ps.map fun shb => if m.testBit shb.2 then 2 ^ shb.1 else 0).sum * f m)
  | [], acc, accFn, hacc, _ => by
    rw [List.map_nil, bitMulNF, hacc]
    apply word_congr; intro m _; simp
  | (sh, b) :: rest, acc, accFn, hacc, hps => by
    simp only [List.map_cons, bitMulNF]
    have hb : b < K := hps (sh, b) (by simp)
    have hmask : Nat.land z (bitSelMask W K b N) =
        word (2 ^ W) N (fun m => if m.testBit b then f m else 0) := by
      rw [hz, bitSelMask_eq W K b N hb hN, word_land_bitmask W N f _ hW hf
        (fun i _ => by split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl])]
      apply word_congr; intro i _
      have hp0 : 2 ^ W - 1 ≠ 0 := by have := Nat.one_lt_two_pow hW.ne'; omega
      by_cases htb : i.testBit b = true <;> simp [htb, hp0]
    have hshift : Nat.shiftLeft (Nat.land z (bitSelMask W K b N)) sh =
        word (2 ^ W) N (fun m => (if m.testBit b then 2 ^ sh else 0) * f m) := by
      rw [hmask]; change (word (2 ^ W) N _) <<< sh = _
      rw [Nat.shiftLeft_eq, mul_comm _ (2 ^ sh)]
      simp only [word, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs <;> ring
    have hacc' : Nat.add acc (Nat.shiftLeft (Nat.land z (bitSelMask W K b N)) sh) =
        word (2 ^ W) N (fun m => accFn m + (if m.testBit b then 2 ^ sh else 0) * f m) := by
      rw [nat_add_eq, hacc, hshift, word_add]
    have hrec := bitMulNF_loop_eq W K N hW hN f hf z hz rest _ _ hacc' (fun p hp => hps p (by simp [hp]))
    rw [hrec]
    apply word_congr; intro m _
    simp only [List.sum_cons, Nat.add_assoc]
    ring


theorem land_add_shl81 (c0 z mask : ℕ) (hc0 : c0 < 2 ^ 81) :
    Nat.land (c0 + (z <<< 81)) (mask <<< 81) = (Nat.land z mask) <<< 81 := by
  apply Nat.eq_of_testBit_eq
  intro t
  change ((c0 + (z <<< 81)) &&& (mask <<< 81)).testBit t = ((z &&& mask) <<< 81).testBit t
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_and]
  by_cases ht : 81 ≤ t
  · have hp : 2 ^ t = 2 ^ 81 * 2 ^ (t - 81) := by
      rw [← pow_add, show 81 + (t - 81) = t by omega]
    have hdiv : (c0 + (z <<< 81)) / 2 ^ t = z / 2 ^ (t - 81) := by
      rw [Nat.shiftLeft_eq, hp, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hc0, zero_add]
    have htb : (c0 + (z <<< 81)).testBit t = z.testBit (t - 81) := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv]
    simp [ht, htb]
  · simp [ht]


theorem bitMulNF_shift81 (c0 z : ℕ) (hc0 : c0 < 2 ^ 81) :
    ∀ (ms : List (ℕ × ℕ)) (acc0 acc : ℕ),
      bitMulNF (acc0 + (acc <<< 81)) (c0 + (z <<< 81)) (ms.map fun p => (p.1, Nat.shiftLeft p.2 81)) =
        acc0 + (bitMulNF acc z ms <<< 81)
  | [], acc0, acc => rfl
  | (sh, m) :: rest, acc0, acc => by
    simp only [List.map_cons]
    unfold bitMulNF
    have hl := land_add_shl81 c0 z m hc0
    set u := Nat.land z m
    have hadd : Nat.add (acc0 + (acc <<< 81)) (Nat.shiftLeft (Nat.land (c0 + (z <<< 81)) (Nat.shiftLeft m 81)) sh) =
        acc0 + ((Nat.add acc (Nat.shiftLeft u sh)) <<< 81) := by
      change acc0 + (acc <<< 81) + (Nat.land (c0 + (z <<< 81)) (m <<< 81) <<< sh) =
        acc0 + ((acc + (u <<< sh)) <<< 81)
      rw [hl]
      simp only [Nat.shiftLeft_eq]
      ring
    rw [hadd]
    exact bitMulNF_shift81 c0 z hc0 rest acc0 (Nat.add acc (Nat.shiftLeft u sh))


theorem bitMulNF_mkK_eq (K N : ℕ) (hN : N ≤ 2 ^ K) (f : ℕ → ℕ) (hf : ∀ m < N, f m < 2 ^ 81)
    (z : ℕ) (hz : z = word (2 ^ 81) N f) :
    bitMulNF 0 z (mkBitSelMasksK 81 K N) = word (2 ^ 81) N (fun m => m * f m) := by
  have hps : mkBitSelMasksK 81 K N =
      ((List.range K).map fun b => (b, b)).map fun shb => (shb.1, bitSelMask 81 K shb.2 N) := by
    simp [mkBitSelMasksK, List.map_map, Function.comp_def]
  rw [hps, bitMulNF_loop_eq 81 K N (by decide) hN f hf z hz _ 0 (fun _ => 0) (by simp [word])
    (fun p hp => by simp at hp; rcases hp with ⟨b, hb, rfl⟩; exact hb)]
  apply word_congr; intro m hm
  have hsum : (((List.range K).map fun b => (b, b)).map fun shb => if m.testBit shb.2 then 2 ^ shb.1 else 0).sum =
      ∑ b ∈ Finset.range K, if m.testBit b then 2 ^ b else 0 := by
    rw [List.map_map]; exact list_sum_range (fun b => if m.testBit b then 2 ^ b else 0) K
  rw [Nat.zero_add, hsum, sum_testBit_range K m (hm.trans_le hN)]


def foldPQMod3_63 (mCol63 B63m1 B63m1Sq z : ℕ) : ℕ × ℕ :=
  fBeq z fun z =>
  fBeq (Nat.mod (Nat.land z mCol63) B63m1Sq) fun m0 =>
  fBeq (Nat.mod (Nat.land (Nat.shiftRight z 21) mCol63) B63m1Sq) fun m1 =>
  fBeq (Nat.mod (Nat.land (Nat.shiftRight z 42) mCol63) B63m1Sq) fun m2 =>
  fBeq (Nat.mod (Nat.add (Nat.add m0 m1) m2) B63m1Sq) fun sMod =>
  (Nat.mod sMod B63m1, Nat.add (Nat.mul 3 (Nat.div sMod B63m1)) (Nat.mod (Nat.add m1 (Nat.mul 2 m2)) B63m1))


theorem foldPQMod3_63_sound (nCol63 prefLen z : ℕ) (g : ℕ → ℕ)
    (hnCol : nCol63 ≤ 520000) (hlen : prefLen ≤ 3 * nCol63) (hg : ∀ i < prefLen, g i < 2 ^ 21)
    (hz : z = word (2 ^ 21) prefLen g) :
    foldPQMod3_63 (fastOnes 63 nCol63 * (2 ^ 21 - 1)) (2 ^ 63 - 1) ((2 ^ 63 - 1) * (2 ^ 63 - 1)) z =
      (∑ i ∈ Finset.range prefLen, g i, ∑ i ∈ Finset.range prefLen, i * g i) := by
  let g' : ℕ → ℕ := fun i => if i < prefLen then g i else 0
  have hg'21 : ∀ i < 3 * nCol63, g' i < 2 ^ 21 := fun i _ => by
    dsimp [g']; split_ifs with h
    · exact hg i h
    · positivity
  have hz' : z = word (2 ^ 21) (3 * nCol63) g' := by
    rw [hz, show 3 * nCol63 = prefLen + (3 * nCol63 - prefLen) by omega, word_split (2 ^ 21) prefLen]
    have hw0 : word (2 ^ 21) (3 * nCol63 - prefLen) (fun j => g' (prefLen + j)) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      dsimp [g']; rw [ite_eq_right (by intro h; omega), zero_mul]
    rw [hw0, mul_zero, add_zero]
    apply word_congr; intro i hi
    dsimp [g']; rw [ite_eq_left hi]
  have h63 : 3 * 21 = 63 := by decide
  have hc0 : Nat.land z (fastOnes 63 nCol63 * (2 ^ 21 - 1)) =
      word (2 ^ 63) nCol63 (fun m => g' (3 * m)) := by
    have h := splitMod3_eq 21 nCol63 0 g' (by decide) (by decide) hg'21
    rw [Nat.mul_zero, Nat.shiftRight_zero, h63, ← hz'] at h
    rw [h]; apply word_congr; intro m _; rw [Nat.add_zero]
  have hc1 : Nat.land (Nat.shiftRight z 21) (fastOnes 63 nCol63 * (2 ^ 21 - 1)) =
      word (2 ^ 63) nCol63 (fun m => g' (3 * m + 1)) := by
    have h := splitMod3_eq 21 nCol63 1 g' (by decide) (by decide) hg'21
    rw [Nat.mul_one, h63, ← hz', ← nat_shr_eq] at h; exact h
  have hc2 : Nat.land (Nat.shiftRight z 42) (fastOnes 63 nCol63 * (2 ^ 21 - 1)) =
      word (2 ^ 63) nCol63 (fun m => g' (3 * m + 2)) := by
    have h := splitMod3_eq 21 nCol63 2 g' (by decide) (by decide) hg'21
    rw [show 21 * 2 = 42 by decide, h63, ← hz', ← nat_shr_eq] at h; exact h
  set B1 := 2 ^ 63 - 1
  have hB1_pos : 0 < B1 := by dsimp [B1]; decide
  have h63_eq : B1 + 1 = 2 ^ 63 := Nat.sub_add_cancel Nat.one_le_two_pow
  let sFn : ℕ → ℕ := fun m => g' (3 * m) + g' (3 * m + 1) + g' (3 * m + 2)
  let rFn : ℕ → ℕ := fun m => g' (3 * m + 1) + 2 * g' (3 * m + 2)
  have hs3_w : Nat.add (Nat.add (Nat.land z (fastOnes 63 nCol63 * (2 ^ 21 - 1)))
      (Nat.land (Nat.shiftRight z 21) (fastOnes 63 nCol63 * (2 ^ 21 - 1))))
      (Nat.land (Nat.shiftRight z 42) (fastOnes 63 nCol63 * (2 ^ 21 - 1))) = word (2 ^ 63) nCol63 sFn := by
    rw [nat_add_eq, nat_add_eq, hc0, hc1, hc2, word_add, word_add]
  have hr3_w : Nat.add (Nat.land (Nat.shiftRight z 21) (fastOnes 63 nCol63 * (2 ^ 21 - 1)))
      (Nat.mul 2 (Nat.land (Nat.shiftRight z 42) (fastOnes 63 nCol63 * (2 ^ 21 - 1)))) = word (2 ^ 63) nCol63 rFn := by
    have h2r : 2 * word (2 ^ 63) nCol63 (fun m => g' (3 * m + 2)) =
        word (2 ^ 63) nCol63 (fun m => 2 * g' (3 * m + 2)) := by
      simp only [word, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [nat_add_eq, nat_mul_eq, hc1, hc2, h2r, word_add]
  have hsumP_eq : ∑ i ∈ Finset.range prefLen, g i = ∑ m ∈ Finset.range nCol63, sFn m := by
    have hs1 : ∑ i ∈ Finset.range prefLen, g i = ∑ i ∈ Finset.range (3 * nCol63), g' i := by
      rw [show 3 * nCol63 = prefLen + (3 * nCol63 - prefLen) by omega, Finset.sum_range_add]
      have hz0 : ∑ j ∈ Finset.range (3 * nCol63 - prefLen), g' (prefLen + j) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        dsimp [g']; rw [ite_eq_right (by intro h; omega)]
      rw [hz0, add_zero]
      exact Finset.sum_congr rfl fun i hi => by dsimp [g']; rw [ite_eq_left (Finset.mem_range.mp hi)]
    rw [hs1, sum_range_three_mul]
  have hsumQ_eq : ∑ i ∈ Finset.range prefLen, i * g i =
      3 * (∑ m ∈ Finset.range nCol63, m * sFn m) + ∑ m ∈ Finset.range nCol63, rFn m := by
    have hsq1 : ∑ i ∈ Finset.range prefLen, i * g i = ∑ i ∈ Finset.range (3 * nCol63), i * g' i := by
      rw [show 3 * nCol63 = prefLen + (3 * nCol63 - prefLen) by omega, Finset.sum_range_add]
      have hz0 : ∑ j ∈ Finset.range (3 * nCol63 - prefLen), (prefLen + j) * g' (prefLen + j) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        dsimp [g']; rw [ite_eq_right (by intro h; omega), mul_zero]
      rw [hz0, add_zero]
      exact Finset.sum_congr rfl fun i hi => by dsimp [g']; rw [ite_eq_left (Finset.mem_range.mp hi)]
    rw [hsq1, sum_range_three_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp [sFn, rFn]; ring
  have hP_lt : (∑ m ∈ Finset.range nCol63, sFn m) < B1 := by
    have hle : ∀ m ∈ Finset.range nCol63, sFn m ≤ 3 * 2 ^ 21 := fun m hm => by
      have hm' := Finset.mem_range.mp hm
      have h0 := hg'21 (3 * m) (by omega)
      have h1 := hg'21 (3 * m + 1) (by omega)
      have h2 := hg'21 (3 * m + 2) (by omega)
      dsimp [sFn]; omega
    calc ∑ m ∈ Finset.range nCol63, sFn m
        ≤ ∑ _m ∈ Finset.range nCol63, 3 * 2 ^ 21 := Finset.sum_le_sum hle
      _ = nCol63 * (3 * 2 ^ 21) := by simp
      _ ≤ 520000 * (3 * 2 ^ 21) := Nat.mul_le_mul_right _ hnCol
      _ < B1 := by dsimp [B1]; decide
  have hQ0_lt : (∑ m ∈ Finset.range nCol63, m * sFn m) < B1 := by
    have hle : ∀ m ∈ Finset.range nCol63, m * sFn m ≤ 520000 * (3 * 2 ^ 21) := fun m hm => by
      have hm' := Finset.mem_range.mp hm
      have h0 := hg'21 (3 * m) (by omega)
      have h1 := hg'21 (3 * m + 1) (by omega)
      have h2 := hg'21 (3 * m + 2) (by omega)
      have hs : sFn m ≤ 3 * 2 ^ 21 := by dsimp [sFn]; omega
      nlinarith
    calc ∑ m ∈ Finset.range nCol63, m * sFn m
        ≤ ∑ _m ∈ Finset.range nCol63, (520000 * (3 * 2 ^ 21)) := Finset.sum_le_sum hle
      _ = nCol63 * (520000 * (3 * 2 ^ 21)) := by simp
      _ ≤ 520000 * (520000 * (3 * 2 ^ 21)) := Nat.mul_le_mul_right _ hnCol
      _ < B1 := by dsimp [B1]; decide
  have hR_lt : (∑ m ∈ Finset.range nCol63, rFn m) < B1 := by
    have hle : ∀ m ∈ Finset.range nCol63, rFn m ≤ 3 * 2 ^ 21 := fun m hm => by
      have hm' := Finset.mem_range.mp hm
      have h1 := hg'21 (3 * m + 1) (by omega)
      have h2 := hg'21 (3 * m + 2) (by omega)
      dsimp [rFn]; omega
    calc ∑ m ∈ Finset.range nCol63, rFn m
        ≤ ∑ _m ∈ Finset.range nCol63, 3 * 2 ^ 21 := Finset.sum_le_sum hle
      _ = nCol63 * (3 * 2 ^ 21) := by simp
      _ ≤ 520000 * (3 * 2 ^ 21) := Nat.mul_le_mul_right _ hnCol
      _ < B1 := by dsimp [B1]; decide
  have hsMod_lt : (∑ m ∈ Finset.range nCol63, sFn m) + B1 * (∑ m ∈ Finset.range nCol63, m * sFn m) < B1 * B1 := by
    nlinarith
  have hsMod_eq : (word (2 ^ 63) nCol63 sFn) % (B1 * B1) =
      (∑ m ∈ Finset.range nCol63, sFn m) + B1 * (∑ m ∈ Finset.range nCol63, m * sFn m) := by
    have hm := word_mod_sq_eq B1 nCol63 sFn
    rw [h63_eq, pow_two] at hm
    change (word (2 ^ 63) nCol63 sFn) % (B1 * B1) = ((∑ m ∈ Finset.range nCol63, sFn m) + B1 * ∑ m ∈ Finset.range nCol63, m * sFn m) % (B1 * B1) at hm
    rw [hm, Nat.mod_eq_of_lt hsMod_lt]
  have hrMod_eq : (word (2 ^ 63) nCol63 rFn) % B1 = ∑ m ∈ Finset.range nCol63, rFn m := by
    have hm := word_mod_one_eq B1 nCol63 rFn
    rw [h63_eq] at hm
    change (word (2 ^ 63) nCol63 rFn) % B1 = (∑ m ∈ Finset.range nCol63, rFn m) % B1 at hm
    rw [hm, Nat.mod_eq_of_lt hR_lt]
  unfold foldPQMod3_63
  rw [fBeq_eq, fBeq_eq, fBeq_eq, fBeq_eq, fBeq_eq]
  simp only [nat_mod_eq, nat_div_eq, nat_add_eq, nat_mul_eq]
  have hsMod_reduce :
      (((Nat.land z (fastOnes 63 nCol63 * (2 ^ 21 - 1))) % (B1 * B1) +
        (Nat.land (Nat.shiftRight z 21) (fastOnes 63 nCol63 * (2 ^ 21 - 1))) % (B1 * B1)) +
        (Nat.land (Nat.shiftRight z 42) (fastOnes 63 nCol63 * (2 ^ 21 - 1))) % (B1 * B1)) % (B1 * B1) =
      (word (2 ^ 63) nCol63 sFn) % (B1 * B1) := by
    rw [← hs3_w, nat_add_eq, nat_add_eq]
    have h12 : (Nat.land z (fastOnes 63 nCol63 * (2 ^ 21 - 1)) % (B1 * B1) +
        Nat.land (Nat.shiftRight z 21) (fastOnes 63 nCol63 * (2 ^ 21 - 1)) % (B1 * B1)) % (B1 * B1) =
        (Nat.land z (fastOnes 63 nCol63 * (2 ^ 21 - 1)) +
        Nat.land (Nat.shiftRight z 21) (fastOnes 63 nCol63 * (2 ^ 21 - 1))) % (B1 * B1) :=
      (Nat.add_mod _ _ _).symm
    rw [Nat.add_mod, h12, Nat.mod_mod, ← Nat.add_mod]
  have hrMod_reduce :
      ((Nat.land (Nat.shiftRight z 21) (fastOnes 63 nCol63 * (2 ^ 21 - 1))) % (B1 * B1) +
        2 * ((Nat.land (Nat.shiftRight z 42) (fastOnes 63 nCol63 * (2 ^ 21 - 1))) % (B1 * B1))) % B1 =
      (word (2 ^ 63) nCol63 rFn) % B1 := by
    rw [← hr3_w, nat_add_eq, nat_mul_eq]
    have h1 : (Nat.land (Nat.shiftRight z 21) (fastOnes 63 nCol63 * (2 ^ 21 - 1)) % (B1 * B1)) % B1 =
        Nat.land (Nat.shiftRight z 21) (fastOnes 63 nCol63 * (2 ^ 21 - 1)) % B1 :=
      Nat.mod_mod_of_dvd _ (dvd_mul_right B1 B1)
    have h2 : (Nat.land (Nat.shiftRight z 42) (fastOnes 63 nCol63 * (2 ^ 21 - 1)) % (B1 * B1)) % B1 =
        Nat.land (Nat.shiftRight z 42) (fastOnes 63 nCol63 * (2 ^ 21 - 1)) % B1 :=
      Nat.mod_mod_of_dvd _ (dvd_mul_right B1 B1)
    rw [Nat.add_mod, Nat.mul_mod 2 _, h1, h2, ← Nat.mul_mod 2 _, ← Nat.add_mod]
  rw [hsMod_reduce, hrMod_reduce, hsMod_eq, hrMod_eq]
  have hP_sum : ((∑ m ∈ Finset.range nCol63, sFn m) + B1 * ∑ m ∈ Finset.range nCol63, m * sFn m) % B1 =
      ∑ i ∈ Finset.range prefLen, g i := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hP_lt, hsumP_eq]
  have hQ_sum : 3 * (((∑ m ∈ Finset.range nCol63, sFn m) + B1 * ∑ m ∈ Finset.range nCol63, m * sFn m) / B1) +
      ∑ m ∈ Finset.range nCol63, rFn m = ∑ i ∈ Finset.range prefLen, i * g i := by
    rw [Nat.add_mul_div_left _ _ hB1_pos, Nat.div_eq_of_lt hP_lt, zero_add, hsumQ_eq]
  exact congrArg₂ Prod.mk hP_sum hQ_sum


def tailQ21 (base : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, w => Nat.add (Nat.mul base (Nat.land w (2 ^ 21 - 1))) (tailQ21 (Nat.add base 1) k (Nat.shiftRight w 21))


theorem tailQ21_eq : ∀ (k base off len : ℕ) (g : ℕ → ℕ),
    off + k ≤ len → (∀ i < len, g i < 2 ^ 21) →
    tailQ21 base k ((word (2 ^ 21) len g) >>> (21 * off)) =
      ∑ r ∈ Finset.range k, (base + r) * g (off + r)
  | 0, _, _, _, _, _, _ => by simp [tailQ21]
  | k + 1, base, off, len, g, hle, hg => by
    unfold tailQ21
    have hsplit : word (2 ^ 21) len g =
        word (2 ^ 21) off g + 2 ^ (21 * off) * word (2 ^ 21) (len - off) (fun r => g (off + r)) := by
      have := word_split (2 ^ 21) off (len - off) g
      rw [show off + (len - off) = len by omega, ← pow_mul] at this
      exact this
    have hlo : word (2 ^ 21) off g < 2 ^ (21 * off) := by
      rw [pow_mul]; exact word_bound (2 ^ 21) off g (by positivity) (fun i hi => hg i (by omega))
    have hshr : (word (2 ^ 21) len g) >>> (21 * off) = word (2 ^ 21) (len - off) (fun r => g (off + r)) := by
      rw [Nat.shiftRight_eq_div_pow, hsplit, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlo, zero_add]
    have hsub_len : len - off = 1 + (len - (off + 1)) := by omega
    have hsplit1 : word (2 ^ 21) (len - off) (fun r => g (off + r)) =
        g off + 2 ^ 21 * word (2 ^ 21) (len - (off + 1)) (fun r => g (off + 1 + r)) := by
      conv_lhs => rw [hsub_len, word_split (2 ^ 21) 1 (len - (off + 1))]
      simp [word, pow_one, add_assoc]
    have hland : Nat.land ((word (2 ^ 21) len g) >>> (21 * off)) (2 ^ 21 - 1) = g off := by
      rw [nat_land_eq, Nat.and_two_pow_sub_one_eq_mod, hshr, hsplit1, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hg off (by omega))]
    have hshr2 : Nat.shiftRight ((word (2 ^ 21) len g) >>> (21 * off)) 21 =
        (word (2 ^ 21) len g) >>> (21 * (off + 1)) := by
      rw [nat_shr_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← pow_add, show 21 * off + 21 = 21 * (off + 1) by ring]
    rw [hland, hshr2, nat_add_eq, nat_mul_eq, nat_add_eq, tailQ21_eq k (base + 1) (off + 1) len g (by omega) hg]
    rw [Finset.sum_range_succ']
    simp only [Nat.add_zero, Nat.add_assoc]
    rw [add_comm (base * g off)]
    refine congrArg (· + base * g off) (Finset.sum_congr rfl fun r _ => ?_)
    ring


theorem land_add_shl63 (c0 z mask : ℕ) (hc0 : c0 < 2 ^ 63) :
    Nat.land (c0 + (z <<< 63)) (mask <<< 63) = (Nat.land z mask) <<< 63 := by
  apply Nat.eq_of_testBit_eq
  intro t
  change ((c0 + (z <<< 63)) &&& (mask <<< 63)).testBit t = ((z &&& mask) <<< 63).testBit t
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_and]
  by_cases ht : 63 ≤ t
  · have hp : 2 ^ t = 2 ^ 63 * 2 ^ (t - 63) := by
      rw [← pow_add, show 63 + (t - 63) = t by omega]
    have hdiv : (c0 + (z <<< 63)) / 2 ^ t = z / 2 ^ (t - 63) := by
      rw [Nat.shiftLeft_eq, hp, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hc0, zero_add]
    have htb : (c0 + (z <<< 63)).testBit t = z.testBit (t - 63) := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv]
    simp [ht, htb]
  · simp [ht]


theorem bitMulNF_shift63 (c0 z : ℕ) (hc0 : c0 < 2 ^ 63) :
    ∀ (ms : List (ℕ × ℕ)) (acc0 acc : ℕ),
      bitMulNF (acc0 + (acc <<< 63)) (c0 + (z <<< 63)) (ms.map fun p => (p.1, Nat.shiftLeft p.2 63)) =
        acc0 + (bitMulNF acc z ms <<< 63)
  | [], acc0, acc => rfl
  | (sh, m) :: rest, acc0, acc => by
    simp only [List.map_cons]
    unfold bitMulNF
    have hl := land_add_shl63 c0 z m hc0
    set u := Nat.land z m
    have hadd : Nat.add (acc0 + (acc <<< 63)) (Nat.shiftLeft (Nat.land (c0 + (z <<< 63)) (Nat.shiftLeft m 63)) sh) =
        acc0 + ((Nat.add acc (Nat.shiftLeft u sh)) <<< 63) := by
      change acc0 + (acc <<< 63) + (Nat.land (c0 + (z <<< 63)) (m <<< 63) <<< sh) =
        acc0 + ((acc + (u <<< sh)) <<< 63)
      rw [hl]
      simp only [Nat.shiftLeft_eq]
      ring
    rw [hadd]
    exact bitMulNF_shift63 c0 z hc0 rest acc0 (Nat.add acc (Nat.shiftLeft u sh))


theorem bitMulNF_mkK_63_eq (K N : ℕ) (hN : N ≤ 2 ^ K) (f : ℕ → ℕ) (hf : ∀ m < N, f m < 2 ^ 63)
    (z : ℕ) (hz : z = word (2 ^ 63) N f) :
    bitMulNF 0 z (mkBitSelMasksK 63 K N) = word (2 ^ 63) N (fun m => m * f m) := by
  have hps : mkBitSelMasksK 63 K N =
      ((List.range K).map fun b => (b, b)).map fun shb => (shb.1, bitSelMask 63 K shb.2 N) := by
    simp [mkBitSelMasksK, List.map_map, Function.comp_def]
  rw [hps, bitMulNF_loop_eq 63 K N (by decide) hN f hf z hz _ 0 (fun _ => 0) (by simp [word])
    (fun p hp => by simp at hp; rcases hp with ⟨b, hb, rfl⟩; exact hb)]
  apply word_congr; intro m hm
  have hsum : (((List.range K).map fun b => (b, b)).map fun shb => if m.testBit shb.2 then 2 ^ shb.1 else 0).sum =
      ∑ b ∈ Finset.range K, if m.testBit b then 2 ^ b else 0 := by
    rw [List.map_map]; exact list_sum_range (fun b => if m.testBit b then 2 ^ b else 0) K
  rw [Nat.zero_add, hsum, sum_testBit_range K m (hm.trans_le hN)]


def sumDigits21_63Aux (mCol B63m1 : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | z :: zs, acc =>
    fBeq (Nat.add (Nat.add (Nat.land z mCol) (Nat.land (Nat.shiftRight z 21) mCol))
      (Nat.land (Nat.shiftRight z 42) mCol)) fun s3 =>
    fBeq (Nat.add acc (Nat.mod s3 B63m1)) fun acc' =>
    sumDigits21_63Aux mCol B63m1 zs acc'


def sumDigits21_63 (mCol B63m1 : ℕ) (xs : List ℕ) : ℕ :=
  sumDigits21_63Aux mCol B63m1 xs 0


private theorem word_lane_decomp (W : ℕ) : ∀ len x, x < (2 ^ W) ^ len →
    x = word (2 ^ W) len (fun r => lane W r x)
  | 0, x, hx => by simp only [pow_zero] at hx; simp [word]; omega
  | len + 1, x, hx => by
    have hpow : (2 ^ W) ^ (len + 1) = 2 ^ W * (2 ^ W) ^ len := by rw [pow_succ']
    have hdiv_lt : x / 2 ^ W < (2 ^ W) ^ len := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [mul_comm, ← hpow]; exact hx)
    have ih := word_lane_decomp W len (x / 2 ^ W) hdiv_lt
    have hl0 : lane W 0 x = x % 2 ^ W := by simp [lane]
    have hls : ∀ r, lane W (r + 1) x = lane W r (x / 2 ^ W) := fun r => by
      simp [lane, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.mul_succ, pow_add, mul_comm (2 ^ W)]
    rw [show len + 1 = 1 + len by omega, word_split (2 ^ W) 1 len]
    have h1 : word (2 ^ W) 1 (fun r => lane W r x) = x % 2 ^ W := by simp [word, hl0]
    have h2 : word (2 ^ W) len (fun r => lane W (1 + r) x) = x / 2 ^ W := by
      conv_rhs => rw [ih]
      apply word_congr; intro r _; rw [add_comm 1 r, hls r]
    rw [h1, h2, pow_one]
    exact (Nat.mod_add_div x (2 ^ W)).symm


private theorem sumDigits21_63Aux_step (nCol lenOut z : ℕ)
    (hnCol : nCol ≤ 700000) (hlen : lenOut ≤ 3 * nCol) (hz : z < (2 ^ 21) ^ lenOut) :
    (Nat.add (Nat.add (Nat.land z (fastOnes 63 nCol * (2 ^ 21 - 1)))
      (Nat.land (Nat.shiftRight z 21) (fastOnes 63 nCol * (2 ^ 21 - 1))))
      (Nat.land (Nat.shiftRight z 42) (fastOnes 63 nCol * (2 ^ 21 - 1)))) % (2 ^ 63 - 1) =
      ∑ r ∈ Finset.range lenOut, lane 21 r z := by
  let f : ℕ → ℕ := fun r => lane 21 r z
  let g' : ℕ → ℕ := fun i => if i < lenOut then f i else 0
  have hg'21 : ∀ i < 3 * nCol, g' i < 2 ^ 21 := fun i _ => by
    dsimp [g']; split_ifs
    · exact Nat.mod_lt _ (by positivity)
    · positivity
  have hz_w : z = word (2 ^ 21) (3 * nCol) g' := by
    rw [word_lane_decomp 21 lenOut z hz, show 3 * nCol = lenOut + (3 * nCol - lenOut) by omega, word_split (2 ^ 21) lenOut]
    have hw0 : word (2 ^ 21) (3 * nCol - lenOut) (fun j => g' (lenOut + j)) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      dsimp [g']; rw [ite_eq_right (by intro h; omega), zero_mul]
    rw [hw0, mul_zero, add_zero]
    apply word_congr; intro i hi
    dsimp [g']; rw [ite_eq_left hi]
  have h63 : 3 * 21 = 63 := by decide
  have hc0 : Nat.land z (fastOnes 63 nCol * (2 ^ 21 - 1)) = word (2 ^ 63) nCol (fun m => g' (3 * m)) := by
    have h := splitMod3_eq 21 nCol 0 g' (by decide) (by decide) hg'21
    rw [Nat.mul_zero, Nat.shiftRight_zero, h63, ← hz_w] at h
    rw [h]; apply word_congr; intro m _; rw [Nat.add_zero]
  have hc1 : Nat.land (Nat.shiftRight z 21) (fastOnes 63 nCol * (2 ^ 21 - 1)) = word (2 ^ 63) nCol (fun m => g' (3 * m + 1)) := by
    have h := splitMod3_eq 21 nCol 1 g' (by decide) (by decide) hg'21
    rw [Nat.mul_one, h63, ← hz_w, ← nat_shr_eq] at h; exact h
  have hc2 : Nat.land (Nat.shiftRight z 42) (fastOnes 63 nCol * (2 ^ 21 - 1)) = word (2 ^ 63) nCol (fun m => g' (3 * m + 2)) := by
    have h := splitMod3_eq 21 nCol 2 g' (by decide) (by decide) hg'21
    rw [show 21 * 2 = 42 by decide, h63, ← hz_w, ← nat_shr_eq] at h; exact h
  let sFn : ℕ → ℕ := fun m => g' (3 * m) + g' (3 * m + 1) + g' (3 * m + 2)
  have hs3_w : Nat.add (Nat.add (Nat.land z (fastOnes 63 nCol * (2 ^ 21 - 1)))
      (Nat.land (Nat.shiftRight z 21) (fastOnes 63 nCol * (2 ^ 21 - 1))))
      (Nat.land (Nat.shiftRight z 42) (fastOnes 63 nCol * (2 ^ 21 - 1))) = word (2 ^ 63) nCol sFn := by
    rw [nat_add_eq, nat_add_eq, hc0, hc1, hc2, word_add, word_add]
  have hP_lt : (∑ m ∈ Finset.range nCol, sFn m) < 2 ^ 63 - 1 := by
    have hle : ∀ m ∈ Finset.range nCol, sFn m ≤ 3 * 2 ^ 21 := fun m hm => by
      have hm' := Finset.mem_range.mp hm
      have h0 := hg'21 (3 * m) (by omega); have h1 := hg'21 (3 * m + 1) (by omega); have h2 := hg'21 (3 * m + 2) (by omega)
      dsimp [sFn]; omega
    calc ∑ m ∈ Finset.range nCol, sFn m ≤ ∑ _m ∈ Finset.range nCol, 3 * 2 ^ 21 := Finset.sum_le_sum hle
      _ = nCol * (3 * 2 ^ 21) := by simp
      _ ≤ 700000 * (3 * 2 ^ 21) := Nat.mul_le_mul_right _ hnCol
      _ < 2 ^ 63 - 1 := by decide
  have hm := word_mod_one_eq (2 ^ 63 - 1) nCol sFn
  rw [show (2 ^ 63 - 1) + 1 = 2 ^ 63 by decide] at hm
  change (word (2 ^ 63) nCol sFn) % (2 ^ 63 - 1) = (∑ m ∈ Finset.range nCol, sFn m) % (2 ^ 63 - 1) at hm
  rw [hs3_w, hm, Nat.mod_eq_of_lt hP_lt, ← sum_range_three_mul]
  rw [show 3 * nCol = lenOut + (3 * nCol - lenOut) by omega, Finset.sum_range_add]
  have hz0 : ∑ j ∈ Finset.range (3 * nCol - lenOut), g' (lenOut + j) = 0 := by
    apply Finset.sum_eq_zero; intro j _
    dsimp [g']; rw [ite_eq_right (by intro h; omega)]
  rw [hz0, add_zero]
  exact Finset.sum_congr rfl fun i hi => by dsimp [g']; rw [ite_eq_left (Finset.mem_range.mp hi)]


theorem sumDigits21_63Aux_eq (nCol lenOut : ℕ) (hnCol : nCol ≤ 700000) (hlen : lenOut ≤ 3 * nCol) :
    ∀ (xs : List ℕ) (acc : ℕ), (∀ i < xs.length, xs.getD i 0 < (2 ^ 21) ^ lenOut) →
    sumDigits21_63Aux (fastOnes 63 nCol * (2 ^ 21 - 1)) (2 ^ 63 - 1) xs acc =
      acc + ∑ i ∈ Finset.range xs.length, ∑ r ∈ Finset.range lenOut, lane 21 r (xs.getD i 0)
  | [], acc, _ => by simp [sumDigits21_63Aux]
  | z :: zs, acc, hxs => by
    unfold sumDigits21_63Aux
    rw [fBeq_eq, fBeq_eq, nat_mod_eq, nat_add_eq]
    have hz := hxs 0 (by simp)
    simp only [List.getD_cons_zero] at hz
    have hstep := sumDigits21_63Aux_step nCol lenOut z hnCol hlen hz
    have hrec := sumDigits21_63Aux_eq nCol lenOut hnCol hlen zs
      (acc + (Nat.add (Nat.add (Nat.land z (fastOnes 63 nCol * (2 ^ 21 - 1)))
        (Nat.land (Nat.shiftRight z 21) (fastOnes 63 nCol * (2 ^ 21 - 1))))
        (Nat.land (Nat.shiftRight z 42) (fastOnes 63 nCol * (2 ^ 21 - 1)))) % (2 ^ 63 - 1))
      (fun i hi => by simpa [List.getD_cons_succ] using hxs (i + 1) (Nat.succ_lt_succ hi))
    rw [hrec, hstep, List.length_cons, Finset.sum_range_succ', Nat.add_assoc]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    omega


theorem sumDigits21_63_eq (nCol lenOut : ℕ) (hnCol : nCol ≤ 700000) (hlen : lenOut ≤ 3 * nCol)
    (xs : List ℕ) (hxs : ∀ i < xs.length, xs.getD i 0 < (2 ^ 21) ^ lenOut) :
    sumDigits21_63 (fastOnes 63 nCol * (2 ^ 21 - 1)) (2 ^ 63 - 1) xs =
      ∑ i ∈ Finset.range xs.length, ∑ r ∈ Finset.range lenOut, lane 21 r (xs.getD i 0) := by
  unfold sumDigits21_63
  rw [sumDigits21_63Aux_eq nCol lenOut hnCol hlen xs 0 hxs, zero_add]


theorem word_mod_80_sum (lenOut : ℕ) (u : ℕ → ℕ)
    (hlen : lenOut ≤ 2097152) (hu : ∀ r < lenOut, u r < 2 ^ 27) :
    (word (2 ^ 80) lenOut u) % (2 ^ 80 - 1) = ∑ r ∈ Finset.range lenOut, u r := by
  have hlt : (∑ r ∈ Finset.range lenOut, u r) < 2 ^ 80 - 1 := by
    calc ∑ r ∈ Finset.range lenOut, u r
        ≤ ∑ _r ∈ Finset.range lenOut, 2 ^ 27 := Finset.sum_le_sum fun r hr => (hu r (Finset.mem_range.mp hr)).le
      _ = lenOut * 2 ^ 27 := by simp
      _ ≤ 2097152 * 2 ^ 27 := Nat.mul_le_mul_right _ hlen
      _ < 2 ^ 80 - 1 := by decide
  have hm := word_mod_one_eq (2 ^ 80 - 1) lenOut u
  rw [show (2 ^ 80 - 1) + 1 = 2 ^ 80 by decide] at hm
  change (word (2 ^ 80) lenOut u) % (2 ^ 80 - 1) = (∑ r ∈ Finset.range lenOut, u r) % (2 ^ 80 - 1) at hm
  rw [hm, Nat.mod_eq_of_lt hlt]


theorem winSum_B_lo (winBase u : ℕ) :
    ((B_winLo winBase u : ℕ) : ℤ) = ∑ t ∈ Finset.range (u + 1), (((winBase + t : ℕ) : ℤ) * B_A + B_C) := by
  induction u with
  | zero => simp [B_winLo, winSumU]
  | succ u ih =>
    rw [Finset.sum_range_succ, ← ih, B_winLo_succ]
    push_cast; ring


theorem winSum_B_hi (winBase u : ℕ) :
    ((B_winHi winBase u : ℕ) : ℤ) = ∑ t ∈ Finset.range (u + 1), ((winBase + t : ℕ) : ℤ) * B_A := by
  induction u with
  | zero => simp [B_winHi, winSumU]
  | succ u ih =>
    rw [Finset.sum_range_succ, ← ih, B_winHi_succ]
    push_cast; ring


theorem sum_range_block3 (m : ℕ) (f : ℕ → ℕ) :
    ∑ t ∈ Finset.range (3 * m + 3), f t = ∑ j ∈ Finset.range (m + 1), (f (3 * j) + f (3 * j + 1) + f (3 * j + 2)) := by
  simpa [Nat.mul_succ] using sum_range_three_mul (m + 1) f


theorem sliceWin_tail_eq (len sh winLen : ℕ) (f : ℕ → ℕ)
    (hf : ∀ r < len, f r < 2 ^ 27) (hlen : sh + winLen = len) (t : ℕ) (ht : t = word (2 ^ 27) len f) :
    t >>> (27 * sh) = word (2 ^ 27) winLen (fun i => f (sh + i)) := by
  have hm := sliceWord_eq 27 len sh winLen f hf (by omega)
  have hb : word (2 ^ 27) winLen (fun i => f (sh + i)) < 2 ^ (27 * winLen) := by
    have := word_bound (2 ^ 27) winLen (fun i => f (sh + i)) (by positivity) fun i hi => hf _ (by omega)
    rwa [← pow_mul] at this
  have hsh : word (2 ^ 27) len f =
      word (2 ^ 27) sh f + 2 ^ (27 * sh) * word (2 ^ 27) winLen (fun i => f (sh + i)) := by
    have := word_split (2 ^ 27) sh winLen f
    rw [hlen, ← pow_mul] at this
    exact this
  have hlo : word (2 ^ 27) sh f < 2 ^ (27 * sh) := by
    have := word_bound (2 ^ 27) sh f (by positivity) fun i hi => hf _ (by omega)
    rwa [← pow_mul] at this
  rw [ht, Nat.shiftRight_eq_div_pow, hsh, Nat.mul_comm (2 ^ (27 * sh)),
    Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo, zero_add]


theorem sliceWin_mid_eq (len sh winLen : ℕ) (f : ℕ → ℕ)
    (hf : ∀ r < len, f r < 2 ^ 27) (hlen : sh + winLen ≤ len) (t : ℕ) (ht : t = word (2 ^ 27) len f) :
    Nat.land (t >>> (27 * sh)) ((1 <<< (27 * winLen)) - 1) = word (2 ^ 27) winLen (fun i => f (sh + i)) := by
  rw [ht]; exact sliceWord_eq 27 len sh winLen f hf hlen


theorem sliceWin_pad0_eq (sh len winLen : ℕ) (f : ℕ → ℕ)
    (hlen : sh + len = winLen) (t : ℕ) (ht : t = word (2 ^ 27) len f) :
    t <<< (27 * sh) = word (2 ^ 27) winLen (fun i => if sh ≤ i then f (i - sh) else 0) := by
  rw [ht, Nat.shiftLeft_eq, mul_comm _ (2 ^ (27 * sh)), ← hlen, word_split (2 ^ 27) sh len, ← pow_mul]
  have hz0 : word (2 ^ 27) sh (fun i => if sh ≤ i then f (i - sh) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro i hi
    have hi' := Finset.mem_range.mp hi
    dsimp only; rw [ite_eq_right (by omega), zero_mul]
  rw [hz0, zero_add]
  refine congrArg (2 ^ (27 * sh) * ·) ?_
  apply word_congr; intro i _
  rw [ite_eq_left (by omega), show sh + i - sh = i by omega]


theorem sliceWin_pad0_trunc_eq (sh len len' winLen : ℕ) (f : ℕ → ℕ)
    (hf : ∀ r < len, f r < 2 ^ 27) (hle : len' ≤ len) (hlen : sh + len' = winLen)
    (t : ℕ) (ht : t = word (2 ^ 27) len f) :
    (Nat.land t ((1 <<< (27 * len')) - 1)) <<< (27 * sh) =
      word (2 ^ 27) winLen (fun i => if sh ≤ i then f (i - sh) else 0) := by
  have hm : Nat.land t ((1 <<< (27 * len')) - 1) = word (2 ^ 27) len' f := by
    rw [ht]
    change (word (2 ^ 27) len f &&& ((1 <<< (27 * len')) - 1)) = _
    rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
    exact word_mod_two_pow_prefix 27 len len' f hle hf
  exact sliceWin_pad0_eq sh len' winLen f hlen _ hm


theorem Psum_shift_eq {M0v off winBase : ℕ} (hM : 0 < M0v) {unit : ℕ × ℕ} (hu : Covers M0v 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (b0 nMax : ℕ) (hp : ∀ t, b0 ≤ t → t < b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (hoff_rng : b0 ≤ off / 256 ∧ off / 256 < b0 + nMax)
    (hoff_pos : 1 ≤ off)
    (hoff_37 : fastEdge unit (atIndex (atIndex unit 256)) off ≤ 37)
    (q k prefLen u : ℕ) (hpref : winBase = k * off + prefLen) (a : ℕ) :
    Psum q wheel B0 (logBin M0v) k a (winBase + u) =
      (∑ r ∈ Finset.range prefLen, count q wheel B0 (logBin M0v) k a (k * off + r)) +
      ∑ t ∈ Finset.range (u + 1), count q wheel B0 (logBin M0v) k a (winBase + t) := by
  unfold Psum
  rw [show winBase + u + 1 = k * off + (prefLen + (u + 1)) by omega,
    Finset.sum_range_add, Finset.sum_range_add]
  have hz : (∑ x ∈ Finset.range (k * off), count q wheel B0 (logBin M0v) k a x) = 0 :=
    Finset.sum_eq_zero fun x hx =>
      count_zero_of_lt_off hM hu hm b0 nMax off hp hoff_rng hoff_pos hoff_37 q k a x (Finset.mem_range.mp hx)
  rw [hz, zero_add]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun t _ => by rw [← Nat.add_assoc, ← hpref])


theorem Qsum_shift_eq {M0v off winBase : ℕ} (hM : 0 < M0v) {unit : ℕ × ℕ} (hu : Covers M0v 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (b0 nMax : ℕ) (hp : ∀ t, b0 ≤ t → t < b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (hoff_rng : b0 ≤ off / 256 ∧ off / 256 < b0 + nMax)
    (hoff_pos : 1 ≤ off)
    (hoff_37 : fastEdge unit (atIndex (atIndex unit 256)) off ≤ 37)
    (q k prefLen u : ℕ) (hpref : winBase = k * off + prefLen) (a : ℕ) :
    Qsum q wheel B0 (logBin M0v) k a (winBase + u) =
      (∑ r ∈ Finset.range prefLen, (k * off + r) * count q wheel B0 (logBin M0v) k a (k * off + r)) +
      ∑ t ∈ Finset.range (u + 1), (winBase + t) * count q wheel B0 (logBin M0v) k a (winBase + t) := by
  unfold Qsum
  rw [show winBase + u + 1 = k * off + (prefLen + (u + 1)) by omega,
    Finset.sum_range_add, Finset.sum_range_add]
  have hz : (∑ x ∈ Finset.range (k * off), x * count q wheel B0 (logBin M0v) k a x) = 0 :=
    Finset.sum_eq_zero fun x hx => by
      rw [count_zero_of_lt_off hM hu hm b0 nMax off hp hoff_rng hoff_pos hoff_37 q k a x (Finset.mem_range.mp hx), mul_zero]
  rw [hz, zero_add]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun t _ => by rw [← Nat.add_assoc, ← hpref])


theorem Qsum_shift_sub_eq {M0v off winBase : ℕ} (hM : 0 < M0v) {unit : ℕ × ℕ} (hu : Covers M0v 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (b0 nMax : ℕ) (hp : ∀ t, b0 ≤ t → t < b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (hoff_rng : b0 ≤ off / 256 ∧ off / 256 < b0 + nMax)
    (hoff_pos : 1 ≤ off)
    (hoff_37 : fastEdge unit (atIndex (atIndex unit 256)) off ≤ 37)
    (q k prefLen u : ℕ) (hk : k ≤ prefLen) (hpref : winBase = k * off + prefLen) (a : ℕ) :
    Qsum q wheel B0 (logBin M0v) k a (winBase + u - k) =
      ((∑ r ∈ Finset.range prefLen, (k * off + r) * count q wheel B0 (logBin M0v) k a (k * off + r)) -
       ∑ r ∈ Finset.range k, ((winBase - k) + r) * count q wheel B0 (logBin M0v) k a (k * off + (prefLen - k + r))) +
      ∑ t ∈ Finset.range (u + 1), (winBase + t - k) * count q wheel B0 (logBin M0v) k a (winBase + t - k) := by
  unfold Qsum
  have hpref_sub : (∑ r ∈ Finset.range prefLen, (k * off + r) * count q wheel B0 (logBin M0v) k a (k * off + r)) -
      ∑ r ∈ Finset.range k, ((winBase - k) + r) * count q wheel B0 (logBin M0v) k a (k * off + (prefLen - k + r)) =
      ∑ r ∈ Finset.range (prefLen - k), (k * off + r) * count q wheel B0 (logBin M0v) k a (k * off + r) := by
    have hsplit : prefLen = (prefLen - k) + k := by omega
    conv_lhs => arg 1; rw [hsplit, Finset.sum_range_add]
    have heq : (∑ r ∈ Finset.range k, (k * off + ((prefLen - k) + r)) * count q wheel B0 (logBin M0v) k a (k * off + ((prefLen - k) + r))) =
        ∑ r ∈ Finset.range k, ((winBase - k) + r) * count q wheel B0 (logBin M0v) k a (k * off + (prefLen - k + r)) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [show k * off + (prefLen - k + r) = winBase - k + r by omega, show winBase - k + r = k * off + (prefLen - k + r) by omega]
    rw [heq, Nat.add_sub_cancel]
  rw [hpref_sub, show winBase + u - k + 1 = k * off + ((prefLen - k) + (u + 1)) by omega,
    Finset.sum_range_add, Finset.sum_range_add]
  have hz : (∑ x ∈ Finset.range (k * off), x * count q wheel B0 (logBin M0v) k a x) = 0 :=
    Finset.sum_eq_zero fun x hx => by
      rw [count_zero_of_lt_off hM hu hm b0 nMax off hp hoff_rng hoff_pos hoff_37 q k a x (Finset.mem_range.mp hx), mul_zero]
  rw [hz, zero_add]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun t _ => ?_)
  rw [show k * off + (prefLen - k + t) = winBase + t - k by omega]


theorem lowTerm_one_eq {M0v off bb lenB winBase : ℕ} (hM : 0 < M0v) {unit : ℕ × ℕ} (hu : Covers M0v 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (b0 nMax : ℕ) (hp : ∀ t, b0 ≤ t → t < b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (hoff_rng : b0 ≤ off / 256 ∧ off / 256 < b0 + nMax)
    (hoff_pos : 1 ≤ off)
    (hoff_37 : fastEdge unit (atIndex (atIndex unit 256)) off ≤ 37)
    (hbb_rng : b0 ≤ (bb + 1) / 256 ∧ (bb + 1) / 256 < b0 + nMax)
    (hbb_gt : B0 < fastEdge unit (atIndex (atIndex unit 256)) (bb + 1))
    (hbb_eq : off + lenB = bb + 1) (hwb_ge : bb + 1 ≤ winBase)
    (q u : ℕ) (a : ℕ) :
    lowTerm q wheel B0 (logBin M0v) 1 a (winBase + u) =
      ∑ r ∈ Finset.range lenB, (off + r) * count q wheel B0 (logBin M0v) 1 a (off + r) := by
  unfold lowTerm Qsum
  rw [show winBase + u - 1 + 1 = off + (lenB + (winBase + u - off - lenB)) by omega,
    Finset.sum_range_add, Finset.sum_range_add]
  have hz1 : (∑ x ∈ Finset.range off, x * count q wheel B0 (logBin M0v) 1 a x) = 0 :=
    Finset.sum_eq_zero fun x hx => by
      rw [count_zero_of_lt_off hM hu hm b0 nMax off hp hoff_rng hoff_pos hoff_37 q 1 a x
        (by simpa [one_mul] using Finset.mem_range.mp hx), mul_zero]
  have hz2 : (∑ x ∈ Finset.range (winBase + u - off - lenB), (off + (lenB + x)) * count q wheel B0 (logBin M0v) 1 a (off + (lenB + x))) = 0 :=
    Finset.sum_eq_zero fun x _ => by
      rw [count_zero_of_ge_bb hM hu hm b0 nMax bb hp hbb_rng hbb_gt q a _ (by omega), mul_zero]
  simp [hz1, hz2]


theorem highTerm_one_eq {M0v off bb lenB winBase : ℕ} (hM : 0 < M0v) {unit : ℕ × ℕ} (hu : Covers M0v 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (b0 nMax : ℕ) (hp : ∀ t, b0 ≤ t → t < b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (hoff_rng : b0 ≤ off / 256 ∧ off / 256 < b0 + nMax)
    (hoff_pos : 1 ≤ off)
    (hoff_37 : fastEdge unit (atIndex (atIndex unit 256)) off ≤ 37)
    (hbb_rng : b0 ≤ (bb + 1) / 256 ∧ (bb + 1) / 256 < b0 + nMax)
    (hbb_gt : B0 < fastEdge unit (atIndex (atIndex unit 256)) (bb + 1))
    (hbb_eq : off + lenB = bb + 1) (hwb_ge : bb + 1 ≤ winBase)
    (q u : ℕ) (a : ℕ) :
    highTerm q wheel B0 (logBin M0v) 1 a (winBase + u) =
      (∑ r ∈ Finset.range lenB, (off + r) * count q wheel B0 (logBin M0v) 1 a (off + r)) +
      ∑ r ∈ Finset.range lenB, count q wheel B0 (logBin M0v) 1 a (off + r) := by
  unfold highTerm Qsum Psum
  rw [show winBase + u + 1 = off + (lenB + (winBase + u + 1 - off - lenB)) by omega,
    Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  have hzQ1 : (∑ x ∈ Finset.range off, x * count q wheel B0 (logBin M0v) 1 a x) = 0 :=
    Finset.sum_eq_zero fun x hx => by
      rw [count_zero_of_lt_off hM hu hm b0 nMax off hp hoff_rng hoff_pos hoff_37 q 1 a x
        (by simpa [one_mul] using Finset.mem_range.mp hx), mul_zero]
  have hzQ2 : (∑ x ∈ Finset.range (winBase + u + 1 - off - lenB), (off + (lenB + x)) * count q wheel B0 (logBin M0v) 1 a (off + (lenB + x))) = 0 :=
    Finset.sum_eq_zero fun x _ => by
      rw [count_zero_of_ge_bb hM hu hm b0 nMax bb hp hbb_rng hbb_gt q a _ (by omega), mul_zero]
  have hzP1 : (∑ x ∈ Finset.range off, count q wheel B0 (logBin M0v) 1 a x) = 0 :=
    Finset.sum_eq_zero fun x hx =>
      count_zero_of_lt_off hM hu hm b0 nMax off hp hoff_rng hoff_pos hoff_37 q 1 a x
        (by simpa [one_mul] using Finset.mem_range.mp hx)
  have hzP2 : (∑ x ∈ Finset.range (winBase + u + 1 - off - lenB), count q wheel B0 (logBin M0v) 1 a (off + (lenB + x))) = 0 :=
    Finset.sum_eq_zero fun x _ =>
      count_zero_of_ge_bb hM hu hm b0 nMax bb hp hbb_rng hbb_gt q a _ (by omega)
  simp [hzQ1, hzQ2, hzP1, hzP2]


structure S3BCtx where
  off : ℕ
  winBase : ℕ
  mBlk : ℕ
  pref2 : ℕ
  pref3 : ℕ
  pref4 : ℕ
  pref5 : ℕ
  pref6 : ℕ
  sh7 : ℕ
  oW1 : ℕ
  oWhi1 : ℕ
  mW_w1 : ℕ
  b29_1 : ℕ
  b32_1 : ℕ
  mWin : ℕ
  mT7s : ℕ
  mPref2 : ℕ
  mPref3 : ℕ
  mPref4 : ℕ
  mPref5 : ℕ
  mPref6 : ℕ
  mCol81 : ℕ
  B81m1 : ℕ
  B81m1Sq : ℕ
  bmsK1 : List (ℕ × ℕ)
  refLo2Sh : ℕ
  refHi2Sh : ℕ


def checkOneRes27Core (ctx : S3BCtx) (salt prefLo prefHi evLo27 odLo27 sLo27 evHi27 odHi27 sHi27 : ℕ) : Bool :=
  let mBlk1 := Nat.add ctx.mBlk 1
  let evLo0 := Nat.land evLo27 ctx.mW_w1
  let evLo1 := Nat.land (Nat.shiftRight evLo27 27) ctx.mW_w1
  let evLo2 := Nat.land (Nat.shiftRight evLo27 54) ctx.mW_w1
  let odLo0 := Nat.land odLo27 ctx.mW_w1
  let odLo1 := Nat.land (Nat.shiftRight odLo27 27) ctx.mW_w1
  let odLo2 := Nat.land (Nat.shiftRight odLo27 54) ctx.mW_w1
  let sLo0 := Nat.land sLo27 ctx.mW_w1
  let sLo1 := Nat.land (Nat.shiftRight sLo27 27) ctx.mW_w1
  let sLo2 := Nat.land (Nat.shiftRight sLo27 54) ctx.mW_w1
  fBeq (Nat.sub (Nat.add ctx.b29_1 (Nat.mul 4 odLo0)) (Nat.mul 35 evLo0)) fun aLo0 =>
  fBeq (Nat.sub (Nat.add ctx.b29_1 (Nat.mul 4 odLo1)) (Nat.mul 35 evLo1)) fun aLo1 =>
  fBeq (Nat.sub (Nat.add ctx.b29_1 (Nat.mul 4 odLo2)) (Nat.mul 35 evLo2)) fun aLo2 =>
  fBeq (Nat.sub ctx.b32_1 (Nat.mul 420 sLo0)) fun cLo0 =>
  fBeq (Nat.sub ctx.b32_1 (Nat.mul 420 sLo1)) fun cLo1 =>
  fBeq (Nat.sub ctx.b32_1 (Nat.mul 420 sLo2)) fun cLo2 =>
  fBeq (Nat.add (Nat.add aLo0 aLo1) aLo2) fun aLoSum =>
  fBeq (Nat.add (Nat.add (Nat.add (Nat.mul ctx.winBase aLoSum) (Nat.add aLo1 (Nat.mul 2 aLo2)))
    (Nat.add (Nat.add cLo0 cLo1) cLo2)) (Nat.mul 3 (bitMulNF salt aLoSum ctx.bmsK1))) fun blkLo =>
  fBeq (Nat.add (Nat.mul ctx.oW1 prefLo) (prefixSum 81 mBlk1 blkLo)) fun vLo2 =>
  let evHi0 := Nat.land evHi27 ctx.mW_w1
  let evHi1 := Nat.land (Nat.shiftRight evHi27 27) ctx.mW_w1
  let evHi2 := Nat.land (Nat.shiftRight evHi27 54) ctx.mW_w1
  let odHi0 := Nat.land odHi27 ctx.mW_w1
  let odHi1 := Nat.land (Nat.shiftRight odHi27 27) ctx.mW_w1
  let odHi2 := Nat.land (Nat.shiftRight odHi27 54) ctx.mW_w1
  let sHi0 := Nat.land sHi27 ctx.mW_w1
  let sHi1 := Nat.land (Nat.shiftRight sHi27 27) ctx.mW_w1
  let sHi2 := Nat.land (Nat.shiftRight sHi27 54) ctx.mW_w1
  fBeq (Nat.sub (Nat.add ctx.b29_1 (Nat.mul 4 odHi0)) (Nat.mul 35 evHi0)) fun aHi0 =>
  fBeq (Nat.sub (Nat.add ctx.b29_1 (Nat.mul 4 odHi1)) (Nat.mul 35 evHi1)) fun aHi1 =>
  fBeq (Nat.sub (Nat.add ctx.b29_1 (Nat.mul 4 odHi2)) (Nat.mul 35 evHi2)) fun aHi2 =>
  let cHi0 := Nat.mul 420 sHi0
  let cHi1 := Nat.mul 420 sHi1
  let cHi2 := Nat.mul 420 sHi2
  fBeq (Nat.add (Nat.add aHi0 aHi1) aHi2) fun aHiSum =>
  fBeq (Nat.add (Nat.add (Nat.add (Nat.mul ctx.winBase aHiSum) (Nat.add aHi1 (Nat.mul 2 aHi2)))
    (Nat.add (Nat.add cHi0 cHi1) cHi2)) (Nat.mul 3 (bitMulNF salt aHiSum ctx.bmsK1))) fun blkHi =>
  fBeq (Nat.add (Nat.mul ctx.oW1 prefHi) (prefixSum 81 mBlk1 blkHi)) fun vHi2 =>
  let aSalt := Nat.mul 3 (Nat.sub B_A (Nat.mul 101 salt))
  let kLo := Nat.add (Nat.add (Nat.mul (Nat.add ctx.winBase 1) aSalt)
    (Nat.mul 3 (Nat.sub B_C (Nat.mul 2520 salt)))) (Nat.mul 3 salt)
  let kHi := Nat.add (Nat.add (Nat.mul (Nat.add ctx.winBase 1) aSalt)
    (Nat.mul 3 (Nat.mul 2520 salt))) (Nat.mul 3 salt)
  allLeW ctx.oWhi1 (Nat.add ctx.refLo2Sh (Nat.mul ctx.oW1 kLo)) vLo2 &&
  allLeW ctx.oWhi1 vHi2 (Nat.add ctx.refHi2Sh (Nat.mul ctx.oW1 kHi))


def forcePair {α : Type} (p : ℕ × ℕ) (f : ℕ → ℕ → α) : α :=
  match p with
  | (a, b) =>
    fBeq a fun a' =>
    fBeq b fun b' =>
    f a' b'


theorem forcePair_eq {α : Type} (p : ℕ × ℕ) (f : ℕ → ℕ → α) : forcePair p f = f p.1 p.2 := by
  cases p with
  | mk a b => simp only [forcePair, fBeq_eq]


def checkOneRes27Win (ctx : S3BCtx) (salt prefLo prefHi t2 t3 t4 t5 t6 t7 : ℕ) : Bool :=
  let s3 := Nat.add (Nat.add salt (Nat.shiftLeft salt 27)) (Nat.shiftLeft salt 54)
  fBeq (Nat.add s3 (Nat.shiftLeft (Nat.shiftRight t2 (Nat.mul 27 ctx.pref2)) 81)) fun w2u =>
  fBeq (Nat.add s3 (Nat.shiftLeft (Nat.land (Nat.shiftRight t2 (Nat.mul 27 (Nat.sub ctx.pref2 2))) ctx.mWin) 81)) fun w2s =>
  fBeq (Nat.add s3 (Nat.shiftLeft (Nat.shiftRight t3 (Nat.mul 27 ctx.pref3)) 81)) fun w3u =>
  fBeq (Nat.add s3 (Nat.shiftLeft (Nat.land (Nat.shiftRight t3 (Nat.mul 27 (Nat.sub ctx.pref3 3))) ctx.mWin) 81)) fun w3s =>
  fBeq (Nat.add s3 (Nat.shiftLeft (Nat.shiftRight t4 (Nat.mul 27 ctx.pref4)) 81)) fun w4u =>
  fBeq (Nat.add s3 (Nat.shiftLeft (Nat.land (Nat.shiftRight t4 (Nat.mul 27 (Nat.sub ctx.pref4 4))) ctx.mWin) 81)) fun w4s =>
  fBeq (Nat.add s3 (Nat.shiftLeft (Nat.shiftRight t5 (Nat.mul 27 ctx.pref5)) 81)) fun w5u =>
  fBeq (Nat.add s3 (Nat.shiftLeft (Nat.land (Nat.shiftRight t5 (Nat.mul 27 (Nat.sub ctx.pref5 5))) ctx.mWin) 81)) fun w5s =>
  fBeq (Nat.add s3 (Nat.shiftLeft (Nat.shiftRight t6 (Nat.mul 27 ctx.pref6)) 81)) fun w6u =>
  fBeq (Nat.add s3 (Nat.shiftLeft (Nat.land (Nat.shiftRight t6 (Nat.mul 27 (Nat.sub ctx.pref6 6))) ctx.mWin) 81)) fun w6s =>
  fBeq (Nat.add s3 (Nat.shiftLeft t7 (Nat.add 81 (Nat.mul 27 ctx.sh7)))) fun w7u =>
  fBeq (Nat.add s3 (Nat.shiftLeft (Nat.land t7 ctx.mT7s) (Nat.add 81 (Nat.mul 27 (Nat.add ctx.sh7 7))))) fun w7s =>
  fBeq (Nat.add (Nat.add (Nat.mul 6 w2u) (Nat.mul 3 w4u)) (Nat.mul 2 w6u)) fun evLo27 =>
  fBeq (Nat.add (Nat.add (Nat.mul 35 w3s) (Nat.mul 21 w5s)) (Nat.mul 15 w7s)) fun odLo27 =>
  fBeq (Nat.add (Nat.add (Nat.add w2u w3s) (Nat.add w4u w5s)) (Nat.add w6u w7s)) fun sLo27 =>
  fBeq (Nat.add (Nat.add (Nat.mul 6 w2s) (Nat.mul 3 w4s)) (Nat.mul 2 w6s)) fun evHi27 =>
  fBeq (Nat.add (Nat.add (Nat.mul 35 w3u) (Nat.mul 21 w5u)) (Nat.mul 15 w7u)) fun odHi27 =>
  fBeq (Nat.add (Nat.add (Nat.add w2s w3u) (Nat.add w4s w5u)) (Nat.add w6s w7u)) fun sHi27 =>
  checkOneRes27Core ctx salt prefLo prefHi evLo27 odLo27 sLo27 evHi27 odHi27 sHi27


def checkOneRes27 (ctx : S3BCtx) (salt t1 t2 t3 t4 t5 t6 t7 : ℕ) : Bool :=
  forcePair (foldPQMod3 ctx.mCol81 ctx.B81m1 ctx.B81m1Sq t1) fun p1 q1 =>
  forcePair (foldPQMod3 ctx.mCol81 ctx.B81m1 ctx.B81m1Sq (Nat.land t2 ctx.mPref2)) fun p2 q2 =>
  forcePair (foldPQMod3 ctx.mCol81 ctx.B81m1 ctx.B81m1Sq (Nat.land t3 ctx.mPref3)) fun p3 q3 =>
  forcePair (foldPQMod3 ctx.mCol81 ctx.B81m1 ctx.B81m1Sq (Nat.land t4 ctx.mPref4)) fun p4 q4 =>
  forcePair (foldPQMod3 ctx.mCol81 ctx.B81m1 ctx.B81m1Sq (Nat.land t5 ctx.mPref5)) fun p5 q5 =>
  forcePair (foldPQMod3 ctx.mCol81 ctx.B81m1 ctx.B81m1Sq (Nat.land t6 ctx.mPref6)) fun p6 q6 =>
  let Q1 := Nat.add (Nat.mul ctx.off p1) q1
  let Q2 := Nat.add (Nat.mul (Nat.mul 2 ctx.off) p2) q2
  let Q3 := Nat.add (Nat.mul (Nat.mul 3 ctx.off) p3) q3
  let Q4 := Nat.add (Nat.mul (Nat.mul 4 ctx.off) p4) q4
  let Q5 := Nat.add (Nat.mul (Nat.mul 5 ctx.off) p5) q5
  let Q6 := Nat.add (Nat.mul (Nat.mul 6 ctx.off) p6) q6
  let U1_p := Nat.add Q1 p1
  let U2_p := Nat.add Q2 (Nat.mul 2 p2)
  let U3_p := Nat.add Q3 (Nat.mul 3 p3)
  let U4_p := Nat.add Q4 (Nat.mul 4 p4)
  let U5_p := Nat.add Q5 (Nat.mul 5 p5)
  let U6_p := Nat.add Q6 (Nat.mul 6 p6)
  let L2_p := Nat.sub Q2 (tailQ (Nat.sub ctx.winBase 2) 2 (Nat.shiftRight t2 (Nat.mul 27 (Nat.sub ctx.pref2 2))))
  let L3_p := Nat.sub Q3 (tailQ (Nat.sub ctx.winBase 3) 3 (Nat.shiftRight t3 (Nat.mul 27 (Nat.sub ctx.pref3 3))))
  let L4_p := Nat.sub Q4 (tailQ (Nat.sub ctx.winBase 4) 4 (Nat.shiftRight t4 (Nat.mul 27 (Nat.sub ctx.pref4 4))))
  let L5_p := Nat.sub Q5 (tailQ (Nat.sub ctx.winBase 5) 5 (Nat.shiftRight t5 (Nat.mul 27 (Nat.sub ctx.pref5 5))))
  let L6_p := Nat.sub Q6 (tailQ (Nat.sub ctx.winBase 6) 6 (Nat.shiftRight t6 (Nat.mul 27 (Nat.sub ctx.pref6 6))))
  let posPrefLo := Nat.add (Nat.add B_ref (Nat.mul 420 Q1)) (Nat.add (Nat.mul 140 L3_p) (Nat.mul 84 L5_p))
  let negPrefLo := Nat.add (Nat.mul 210 U2_p) (Nat.add (Nat.mul 105 U4_p) (Nat.mul 70 U6_p))
  let posPrefHi := Nat.add (Nat.add B_ref (Nat.mul 420 U1_p)) (Nat.add (Nat.mul 140 U3_p) (Nat.mul 84 U5_p))
  let negPrefHi := Nat.add (Nat.mul 210 L2_p) (Nat.add (Nat.mul 105 L4_p) (Nat.mul 70 L6_p))
  if !(Nat.ble negPrefLo posPrefLo && Nat.ble negPrefHi posPrefHi) then false
  else
  fBeq (Nat.sub posPrefLo negPrefLo) fun prefLo =>
  fBeq (Nat.sub posPrefHi negPrefHi) fun prefHi =>
  if !(Nat.blt prefLo (Nat.shiftLeft 1 72) && Nat.blt prefHi (Nat.shiftLeft 1 72)) then false
  else
  checkOneRes27Win ctx salt prefLo prefHi t2 t3 t4 t5 t6 t7


theorem word_sub (B N : ℕ) (fa fb : ℕ → ℕ) (hle : ∀ m < N, fa m ≤ fb m) :
    word B N fb - word B N fa = word B N (fun m => fb m - fa m) := by
  apply Nat.sub_eq_of_eq_add
  rw [word_add]
  apply word_congr; intro m hm
  exact (Nat.sub_add_cancel (hle m hm)).symm


theorem mul_word (B N c : ℕ) (f : ℕ → ℕ) :
    c * word B N f = word B N (fun m => c * f m) := by
  simp only [word, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by ring


theorem c7_Psum_shift {M0v off winBase : ℕ} (hM : 0 < M0v) {unit : ℕ × ℕ} (hu : Covers M0v 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (b0 nMax : ℕ) (hp : ∀ t, b0 ≤ t → t < b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (hoff_rng : b0 ≤ off / 256 ∧ off / 256 < b0 + nMax)
    (hoff_pos : 1 ≤ off)
    (hoff_37 : fastEdge unit (atIndex (atIndex unit 256)) off ≤ 37)
    (q sh7 u : ℕ) (hwb7 : winBase + sh7 = 7 * off) (a : ℕ) :
    Psum q wheel B0 (logBin M0v) 7 a (winBase + u) =
      ∑ t ∈ Finset.range (u + 1), if sh7 ≤ t then count q wheel B0 (logBin M0v) 7 a (7 * off + (t - sh7)) else 0 := by
  unfold Psum
  by_cases hu_lt : u < sh7
  · have lhs0 : (∑ i ∈ Finset.range (winBase + u + 1), count q wheel B0 (logBin M0v) 7 a i) = 0 :=
      Finset.sum_eq_zero fun i hi =>
        count_zero_of_lt_off hM hu hm b0 nMax off hp hoff_rng hoff_pos hoff_37 q 7 a i
          (by have hi' := Finset.mem_range.mp hi; omega)
    have rhs0 : (∑ t ∈ Finset.range (u + 1), if sh7 ≤ t then count q wheel B0 (logBin M0v) 7 a (7 * off + (t - sh7)) else 0) = 0 :=
      Finset.sum_eq_zero fun t ht => by
        have ht' := Finset.mem_range.mp ht
        rw [ite_eq_right (by omega)]
    rw [lhs0, rhs0]
  · have hsumL : (∑ i ∈ Finset.range (winBase + u + 1), count q wheel B0 (logBin M0v) 7 a i) =
        ∑ r ∈ Finset.range (u + 1 - sh7), count q wheel B0 (logBin M0v) 7 a (7 * off + r) := by
      rw [show winBase + u + 1 = 7 * off + (u + 1 - sh7) by omega, Finset.sum_range_add]
      have hz : (∑ x ∈ Finset.range (7 * off), count q wheel B0 (logBin M0v) 7 a x) = 0 :=
        Finset.sum_eq_zero fun x hx =>
          count_zero_of_lt_off hM hu hm b0 nMax off hp hoff_rng hoff_pos hoff_37 q 7 a x (Finset.mem_range.mp hx)
      rw [hz, zero_add]
    have hsumR : (∑ t ∈ Finset.range (u + 1), if sh7 ≤ t then count q wheel B0 (logBin M0v) 7 a (7 * off + (t - sh7)) else 0) =
        ∑ r ∈ Finset.range (u + 1 - sh7), count q wheel B0 (logBin M0v) 7 a (7 * off + r) := by
      rw [show u + 1 = sh7 + (u + 1 - sh7) by omega, Finset.sum_range_add]
      have hz : (∑ x ∈ Finset.range sh7, if sh7 ≤ x then count q wheel B0 (logBin M0v) 7 a (7 * off + (x - sh7)) else 0) = 0 :=
        Finset.sum_eq_zero fun x hx => by have := Finset.mem_range.mp hx; rw [ite_eq_right (by omega)]
      rw [hz, zero_add]
      refine Finset.sum_congr (by congr 1; omega) fun r _ => ?_
      rw [ite_eq_left (by omega), show sh7 + r - sh7 = r by omega]
    rw [hsumL, hsumR]


theorem c7_Qsum_shift {M0v off winBase : ℕ} (hM : 0 < M0v) {unit : ℕ × ℕ} (hu : Covers M0v 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (b0 nMax : ℕ) (hp : ∀ t, b0 ≤ t → t < b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (hoff_rng : b0 ≤ off / 256 ∧ off / 256 < b0 + nMax)
    (hoff_pos : 1 ≤ off)
    (hoff_37 : fastEdge unit (atIndex (atIndex unit 256)) off ≤ 37)
    (q sh7 u : ℕ) (hwb7 : winBase + sh7 = 7 * off) (a : ℕ) :
    Qsum q wheel B0 (logBin M0v) 7 a (winBase + u) =
      ∑ t ∈ Finset.range (u + 1),
        (winBase + t) * (if sh7 ≤ t then count q wheel B0 (logBin M0v) 7 a (7 * off + (t - sh7)) else 0) := by
  unfold Qsum
  by_cases hu_lt : u < sh7
  · have lhs0 : (∑ i ∈ Finset.range (winBase + u + 1), i * count q wheel B0 (logBin M0v) 7 a i) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [count_zero_of_lt_off hM hu hm b0 nMax off hp hoff_rng hoff_pos hoff_37 q 7 a i
          (by have hi' := Finset.mem_range.mp hi; omega), mul_zero]
    have rhs0 : (∑ t ∈ Finset.range (u + 1),
        (winBase + t) * (if sh7 ≤ t then count q wheel B0 (logBin M0v) 7 a (7 * off + (t - sh7)) else 0)) = 0 :=
      Finset.sum_eq_zero fun t ht => by
        have ht' := Finset.mem_range.mp ht
        rw [ite_eq_right (by omega), mul_zero]
    rw [lhs0, rhs0]
  · have hsumL : (∑ i ∈ Finset.range (winBase + u + 1), i * count q wheel B0 (logBin M0v) 7 a i) =
        ∑ r ∈ Finset.range (u + 1 - sh7), (7 * off + r) * count q wheel B0 (logBin M0v) 7 a (7 * off + r) := by
      rw [show winBase + u + 1 = 7 * off + (u + 1 - sh7) by omega, Finset.sum_range_add]
      have hz : (∑ x ∈ Finset.range (7 * off), x * count q wheel B0 (logBin M0v) 7 a x) = 0 :=
        Finset.sum_eq_zero fun x hx => by
          rw [count_zero_of_lt_off hM hu hm b0 nMax off hp hoff_rng hoff_pos hoff_37 q 7 a x (Finset.mem_range.mp hx), mul_zero]
      rw [hz, zero_add]
    have hsumR : (∑ t ∈ Finset.range (u + 1),
        (winBase + t) * (if sh7 ≤ t then count q wheel B0 (logBin M0v) 7 a (7 * off + (t - sh7)) else 0)) =
        ∑ r ∈ Finset.range (u + 1 - sh7), (7 * off + r) * count q wheel B0 (logBin M0v) 7 a (7 * off + r) := by
      rw [show u + 1 = sh7 + (u + 1 - sh7) by omega, Finset.sum_range_add]
      have hz : (∑ x ∈ Finset.range sh7,
          (winBase + x) * (if sh7 ≤ x then count q wheel B0 (logBin M0v) 7 a (7 * off + (x - sh7)) else 0)) = 0 :=
        Finset.sum_eq_zero fun x hx => by
          have := Finset.mem_range.mp hx; rw [ite_eq_right (by omega), mul_zero]
      rw [hz, zero_add]
      refine Finset.sum_congr (by congr 1; omega) fun r _ => ?_
      rw [ite_eq_left (by omega), show sh7 + r - sh7 = r by omega, show winBase + (sh7 + r) = 7 * off + r by omega]
    rw [hsumL, hsumR]


theorem c7_Qsum_shift_sub {M0v off winBase : ℕ} (hM : 0 < M0v) {unit : ℕ × ℕ} (hu : Covers M0v 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (b0 nMax : ℕ) (hp : ∀ t, b0 ≤ t → t < b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (hoff_rng : b0 ≤ off / 256 ∧ off / 256 < b0 + nMax)
    (hoff_pos : 1 ≤ off)
    (hoff_37 : fastEdge unit (atIndex (atIndex unit 256)) off ≤ 37)
    (q sh7 u : ℕ) (hwb6 : 6 * off + 6 ≤ winBase) (hwb7 : winBase + sh7 = 7 * off) (a : ℕ) :
    lowTerm q wheel B0 (logBin M0v) 7 a (winBase + u) =
      ∑ t ∈ Finset.range (u + 1),
        (winBase + t - 7) * (if sh7 + 7 ≤ t then count q wheel B0 (logBin M0v) 7 a (7 * off + (t - (sh7 + 7))) else 0) := by
  unfold lowTerm Qsum
  by_cases hu_lt : u < sh7 + 7
  · have lhs0 : (∑ i ∈ Finset.range (winBase + u - 7 + 1), i * count q wheel B0 (logBin M0v) 7 a i) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [count_zero_of_lt_off hM hu hm b0 nMax off hp hoff_rng hoff_pos hoff_37 q 7 a i
          (by have hi' := Finset.mem_range.mp hi; omega), mul_zero]
    have rhs0 : (∑ t ∈ Finset.range (u + 1),
        (winBase + t - 7) * (if sh7 + 7 ≤ t then count q wheel B0 (logBin M0v) 7 a (7 * off + (t - (sh7 + 7))) else 0)) = 0 :=
      Finset.sum_eq_zero fun t ht => by
        have ht' := Finset.mem_range.mp ht
        rw [ite_eq_right (by omega), mul_zero]
    rw [lhs0, rhs0]
  · have hsumL : (∑ i ∈ Finset.range (winBase + u - 7 + 1), i * count q wheel B0 (logBin M0v) 7 a i) =
        ∑ r ∈ Finset.range (u + 1 - (sh7 + 7)), (7 * off + r) * count q wheel B0 (logBin M0v) 7 a (7 * off + r) := by
      rw [show winBase + u - 7 + 1 = 7 * off + (u + 1 - (sh7 + 7)) by omega, Finset.sum_range_add]
      have hz : (∑ x ∈ Finset.range (7 * off), x * count q wheel B0 (logBin M0v) 7 a x) = 0 :=
        Finset.sum_eq_zero fun x hx => by
          rw [count_zero_of_lt_off hM hu hm b0 nMax off hp hoff_rng hoff_pos hoff_37 q 7 a x (Finset.mem_range.mp hx), mul_zero]
      rw [hz, zero_add]
    have hsumR : (∑ t ∈ Finset.range (u + 1),
        (winBase + t - 7) * (if sh7 + 7 ≤ t then count q wheel B0 (logBin M0v) 7 a (7 * off + (t - (sh7 + 7))) else 0)) =
        ∑ r ∈ Finset.range (u + 1 - (sh7 + 7)), (7 * off + r) * count q wheel B0 (logBin M0v) 7 a (7 * off + r) := by
      rw [show u + 1 = (sh7 + 7) + (u + 1 - (sh7 + 7)) by omega, Finset.sum_range_add]
      have hz : (∑ x ∈ Finset.range (sh7 + 7),
          (winBase + x - 7) * (if sh7 + 7 ≤ x then count q wheel B0 (logBin M0v) 7 a (7 * off + (x - (sh7 + 7))) else 0)) = 0 :=
        Finset.sum_eq_zero fun x hx => by
          have := Finset.mem_range.mp hx; rw [ite_eq_right (by omega), mul_zero]
      rw [hz, zero_add]
      refine Finset.sum_congr (by congr 1; omega) fun r _ => ?_
      rw [ite_eq_left (by omega), show sh7 + 7 + r - (sh7 + 7) = r by omega,
        show winBase + (sh7 + 7 + r) - 7 = 7 * off + r by omega]
    rw [hsumL, hsumR]


theorem lo_step_Z (wb w2 w3 w4 w5 w6 w7 aLo cLo : ℤ)
    (ha : aLo = (B_A : ℤ) + 4 * (35 * w3 + 21 * w5 + 15 * w7) - 35 * (6 * w2 + 3 * w4 + 2 * w6))
    (hc : cLo = (B_C : ℤ) - 420 * (w2 + w3 + w4 + w5 + w6 + w7)) :
    wb * aLo + cLo =
      (wb * (B_A : ℤ) + (B_C : ℤ)) +
      (140 * ((wb - 3) * w3) + 84 * ((wb - 5) * w5) + 60 * ((wb - 7) * w7) -
       210 * ((wb + 2) * w2) - 105 * ((wb + 4) * w4) - 70 * ((wb + 6) * w6)) := by
  rw [ha, hc]; ring


theorem hi_step_Z (wb w2 w3 w4 w5 w6 w7 aHi cHi : ℤ)
    (ha : aHi = (B_A : ℤ) + 4 * (35 * w3 + 21 * w5 + 15 * w7) - 35 * (6 * w2 + 3 * w4 + 2 * w6))
    (hc : cHi = 420 * (w2 + w3 + w4 + w5 + w6 + w7)) :
    wb * aHi + cHi =
      (wb * (B_A : ℤ)) +
      (140 * ((wb + 3) * w3) + 84 * ((wb + 5) * w5) + 60 * ((wb + 7) * w7) -
       210 * ((wb - 2) * w2) - 105 * ((wb - 4) * w4) - 70 * ((wb - 6) * w6)) := by
  rw [ha, hc]; ring


theorem lo_combine_Z (lo pref bRef bWin l1 d3 d5 p2 p4 p6 s3 s5 s7 s2 s4 s6 u2 l3 u4 l5 u6 l7 sumLo : ℤ)
    (hle : lo ≤ pref + sumLo)
    (hpref : pref = bRef + 420 * l1 + 140 * d3 + 84 * d5 - 210 * p2 - 105 * p4 - 70 * p6)
    (hsum : sumLo = bWin + (140 * s3 + 84 * s5 + 60 * s7 - 210 * s2 - 105 * s4 - 70 * s6))
    (hu2 : u2 = p2 + s2) (hl3 : l3 = d3 + s3) (hu4 : u4 = p4 + s4)
    (hl5 : l5 = d5 + s5) (hu6 : u6 = p6 + s6) (hl7 : l7 = s7) :
    lo - (bRef + bWin) ≤ 420 * l1 - 210 * u2 + 140 * l3 - 105 * u4 + 84 * l5 - 70 * u6 + 60 * l7 := by
  linarith


theorem hi_combine_Z (hi pref bRef bWin u1 p3 p5 d2 d4 d6 s3 s5 s7 s2 s4 s6 l2 u3 l4 u5 l6 u7 sumHi : ℤ)
    (hle : pref + sumHi ≤ hi)
    (hpref : pref = bRef + 420 * u1 + 140 * p3 + 84 * p5 - 210 * d2 - 105 * d4 - 70 * d6)
    (hsum : sumHi = bWin + (140 * s3 + 84 * s5 + 60 * s7 - 210 * s2 - 105 * s4 - 70 * s6))
    (hl2 : l2 = d2 + s2) (hu3 : u3 = p3 + s3) (hl4 : l4 = d4 + s4)
    (hu5 : u5 = p5 + s5) (hl6 : l6 = d6 + s6) (hu7 : u7 = s7) :
    420 * u1 - 210 * l2 + 140 * u3 - 105 * l4 + 84 * u5 - 70 * l6 + 60 * u7 ≤ hi - (bRef + bWin) := by
  linarith


def win_evFn (f2 f4 f6 : ℕ → ℕ) : ℕ → ℕ := fun t => 6 * f2 t + 3 * f4 t + 2 * f6 t
def win_odFn (f3 f5 f7 : ℕ → ℕ) : ℕ → ℕ := fun t => 35 * f3 t + 21 * f5 t + 15 * f7 t
def win_sFn (f2 f3 f4 f5 f6 f7 : ℕ → ℕ) : ℕ → ℕ := fun t => f2 t + f3 t + f4 t + f5 t + f6 t + f7 t
def win_aFn (f2 f3 f4 f5 f6 f7 : ℕ → ℕ) : ℕ → ℕ :=
  fun t => B_A + 4 * win_odFn f3 f5 f7 t - 35 * win_evFn f2 f4 f6 t
def win_cLoFn (f2 f3 f4 f5 f6 f7 : ℕ → ℕ) : ℕ → ℕ := fun t => B_C - 420 * win_sFn f2 f3 f4 f5 f6 f7 t
def win_cHiFn (f2 f3 f4 f5 f6 f7 : ℕ → ℕ) : ℕ → ℕ := fun t => 420 * win_sFn f2 f3 f4 f5 f6 f7 t
def win_sLoTerm (winBase : ℕ) (w2u w3s w4u w5s w6u w7s : ℕ → ℕ) : ℕ → ℕ :=
  fun t => (winBase + t) * win_aFn w2u w3s w4u w5s w6u w7s t + win_cLoFn w2u w3s w4u w5s w6u w7s t
def win_sHiTerm (winBase : ℕ) (w2s w3u w4s w5u w6s w7u : ℕ → ℕ) : ℕ → ℕ :=
  fun t => (winBase + t) * win_aFn w2s w3u w4s w5u w6s w7u t + win_cHiFn w2s w3u w4s w5u w6s w7u t


theorem checkOneRes27_sumLo_Z (winBase u : ℕ) (hw12 : 12 ≤ winBase)
    (w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn : ℕ → ℕ)
    (bw2u : ∀ t ≤ u, w2uFn t < 2 ^ 20) (bw3s : ∀ t ≤ u, w3sFn t < 2 ^ 21)
    (bw4u : ∀ t ≤ u, w4uFn t < 2 ^ 20) (bw5s : ∀ t ≤ u, w5sFn t < 2 ^ 20)
    (bw6u : ∀ t ≤ u, w6uFn t < 2 ^ 20) (bw7s : ∀ t ≤ u, w7sFn t < 2 ^ 20) :
    ((∑ t ∈ Finset.range (u + 1), win_sLoTerm winBase w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn t : ℕ) : ℤ) =
      (B_winLo winBase u : ℤ) +
      (140 * (∑ t ∈ Finset.range (u + 1), (((winBase + t - 3 : ℕ) : ℤ) * (w3sFn t : ℤ))) +
       84 * (∑ t ∈ Finset.range (u + 1), (((winBase + t - 5 : ℕ) : ℤ) * (w5sFn t : ℤ))) +
       60 * (∑ t ∈ Finset.range (u + 1), (((winBase + t - 7 : ℕ) : ℤ) * (w7sFn t : ℤ))) -
       210 * (∑ t ∈ Finset.range (u + 1), (((winBase + t + 2 : ℕ) : ℤ) * (w2uFn t : ℤ))) -
       105 * (∑ t ∈ Finset.range (u + 1), (((winBase + t + 4 : ℕ) : ℤ) * (w4uFn t : ℤ))) -
       70 * (∑ t ∈ Finset.range (u + 1), (((winBase + t + 6 : ℕ) : ℤ) * (w6uFn t : ℤ)))) := by
  have hpt : ∀ t ∈ Finset.range (u + 1),
      (win_sLoTerm winBase w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn t : ℤ) =
      (((winBase + t : ℕ) : ℤ) * (B_A : ℤ) + (B_C : ℤ)) +
      (140 * (((winBase + t - 3 : ℕ) : ℤ) * (w3sFn t : ℤ)) +
       84 * (((winBase + t - 5 : ℕ) : ℤ) * (w5sFn t : ℤ)) +
       60 * (((winBase + t - 7 : ℕ) : ℤ) * (w7sFn t : ℤ)) -
       210 * (((winBase + t + 2 : ℕ) : ℤ) * (w2uFn t : ℤ)) -
       105 * (((winBase + t + 4 : ℕ) : ℤ) * (w4uFn t : ℤ)) -
       70 * (((winBase + t + 6 : ℕ) : ℤ) * (w6uFn t : ℤ))) := fun t ht => by
    have ht_le : t ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have h1 := bw2u t ht_le; have h2 := bw3s t ht_le; have h3 := bw4u t ht_le
    have h4 := bw5s t ht_le; have h5 := bw6u t ht_le; have h6 := bw7s t ht_le
    have hBA : B_A = 2 ^ 29 := by decide
    have hBC : B_C = 2 ^ 32 := by decide
    have ha_eq : (win_aFn w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn t : ℤ) =
        (B_A : ℤ) + 4 * (35 * (w3sFn t : ℤ) + 21 * (w5sFn t : ℤ) + 15 * (w7sFn t : ℤ)) -
        35 * (6 * (w2uFn t : ℤ) + 3 * (w4uFn t : ℤ) + 2 * (w6uFn t : ℤ)) := by
      dsimp [win_aFn, win_odFn, win_evFn]; rw [hBA]; omega
    have hc_eq : (win_cLoFn w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn t : ℤ) =
        (B_C : ℤ) - 420 * ((w2uFn t : ℤ) + (w3sFn t : ℤ) + (w4uFn t : ℤ) + (w5sFn t : ℤ) + (w6uFn t : ℤ) + (w7sFn t : ℤ)) := by
      dsimp [win_cLoFn, win_sFn]; rw [hBC]; omega
    have hs := lo_step_Z ((winBase + t : ℕ) : ℤ) (w2uFn t) (w3sFn t) (w4uFn t) (w5sFn t) (w6uFn t) (w7sFn t) _ _ ha_eq hc_eq
    have hterm : (win_sLoTerm winBase w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn t : ℤ) =
        ((winBase + t : ℕ) : ℤ) * (win_aFn w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn t : ℤ) +
        (win_cLoFn w2uFn w3sFn w4uFn w5sFn w6uFn w7sFn t : ℤ) := by
      dsimp [win_sLoTerm]
    rw [hterm, hs]
    have hsub3 : ((winBase + t - 3 : ℕ) : ℤ) = ((winBase + t : ℕ) : ℤ) - 3 := by omega
    have hsub5 : ((winBase + t - 5 : ℕ) : ℤ) = ((winBase + t : ℕ) : ℤ) - 5 := by omega
    have hsub7 : ((winBase + t - 7 : ℕ) : ℤ) = ((winBase + t : ℕ) : ℤ) - 7 := by omega
    have hadd2 : ((winBase + t + 2 : ℕ) : ℤ) = ((winBase + t : ℕ) : ℤ) + 2 := by omega
    have hadd4 : ((winBase + t + 4 : ℕ) : ℤ) = ((winBase + t : ℕ) : ℤ) + 4 := by omega
    have hadd6 : ((winBase + t + 6 : ℕ) : ℤ) = ((winBase + t : ℕ) : ℤ) + 6 := by omega
    rw [hsub3, hsub5, hsub7, hadd2, hadd4, hadd6]
  rw [Nat.cast_sum, Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← winSum_B_lo winBase u,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]


theorem checkOneRes27_sumHi_Z (winBase u : ℕ) (hw12 : 12 ≤ winBase)
    (w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn : ℕ → ℕ)
    (bw2s : ∀ t ≤ u, w2sFn t < 2 ^ 20) (bw3u : ∀ t ≤ u, w3uFn t < 2 ^ 21)
    (bw4s : ∀ t ≤ u, w4sFn t < 2 ^ 20) (bw5u : ∀ t ≤ u, w5uFn t < 2 ^ 20)
    (bw6s : ∀ t ≤ u, w6sFn t < 2 ^ 20) (bw7u : ∀ t ≤ u, w7uFn t < 2 ^ 20) :
    ((∑ t ∈ Finset.range (u + 1), win_sHiTerm winBase w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn t : ℕ) : ℤ) =
      (B_winHi winBase u : ℤ) +
      (140 * (∑ t ∈ Finset.range (u + 1), (((winBase + t + 3 : ℕ) : ℤ) * (w3uFn t : ℤ))) +
       84 * (∑ t ∈ Finset.range (u + 1), (((winBase + t + 5 : ℕ) : ℤ) * (w5uFn t : ℤ))) +
       60 * (∑ t ∈ Finset.range (u + 1), (((winBase + t + 7 : ℕ) : ℤ) * (w7uFn t : ℤ))) -
       210 * (∑ t ∈ Finset.range (u + 1), (((winBase + t - 2 : ℕ) : ℤ) * (w2sFn t : ℤ))) -
       105 * (∑ t ∈ Finset.range (u + 1), (((winBase + t - 4 : ℕ) : ℤ) * (w4sFn t : ℤ))) -
       70 * (∑ t ∈ Finset.range (u + 1), (((winBase + t - 6 : ℕ) : ℤ) * (w6sFn t : ℤ)))) := by
  have hpt : ∀ t ∈ Finset.range (u + 1),
      (win_sHiTerm winBase w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn t : ℤ) =
      (((winBase + t : ℕ) : ℤ) * (B_A : ℤ)) +
      (140 * (((winBase + t + 3 : ℕ) : ℤ) * (w3uFn t : ℤ)) +
       84 * (((winBase + t + 5 : ℕ) : ℤ) * (w5uFn t : ℤ)) +
       60 * (((winBase + t + 7 : ℕ) : ℤ) * (w7uFn t : ℤ)) -
       210 * (((winBase + t - 2 : ℕ) : ℤ) * (w2sFn t : ℤ)) -
       105 * (((winBase + t - 4 : ℕ) : ℤ) * (w4sFn t : ℤ)) -
       70 * (((winBase + t - 6 : ℕ) : ℤ) * (w6sFn t : ℤ))) := fun t ht => by
    have ht_le : t ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have h1 := bw2s t ht_le; have h2 := bw3u t ht_le; have h3 := bw4s t ht_le
    have h4 := bw5u t ht_le; have h5 := bw6s t ht_le; have h6 := bw7u t ht_le
    have hBA : B_A = 2 ^ 29 := by decide
    have ha_eq : (win_aFn w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn t : ℤ) =
        (B_A : ℤ) + 4 * (35 * (w3uFn t : ℤ) + 21 * (w5uFn t : ℤ) + 15 * (w7uFn t : ℤ)) -
        35 * (6 * (w2sFn t : ℤ) + 3 * (w4sFn t : ℤ) + 2 * (w6sFn t : ℤ)) := by
      dsimp [win_aFn, win_odFn, win_evFn]; rw [hBA]; omega
    have hc_eq : (win_cHiFn w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn t : ℤ) =
        420 * ((w2sFn t : ℤ) + (w3uFn t : ℤ) + (w4sFn t : ℤ) + (w5uFn t : ℤ) + (w6sFn t : ℤ) + (w7uFn t : ℤ)) := by
      dsimp [win_cHiFn, win_sFn]
    have hs := hi_step_Z ((winBase + t : ℕ) : ℤ) (w2sFn t) (w3uFn t) (w4sFn t) (w5uFn t) (w6sFn t) (w7uFn t) _ _ ha_eq hc_eq
    have hterm : (win_sHiTerm winBase w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn t : ℤ) =
        ((winBase + t : ℕ) : ℤ) * (win_aFn w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn t : ℤ) +
        (win_cHiFn w2sFn w3uFn w4sFn w5uFn w6sFn w7uFn t : ℤ) := by
      dsimp [win_sHiTerm]
    rw [hterm, hs]
    have hsub2 : ((winBase + t - 2 : ℕ) : ℤ) = ((winBase + t : ℕ) : ℤ) - 2 := by omega
    have hsub4 : ((winBase + t - 4 : ℕ) : ℤ) = ((winBase + t : ℕ) : ℤ) - 4 := by omega
    have hsub6 : ((winBase + t - 6 : ℕ) : ℤ) = ((winBase + t : ℕ) : ℤ) - 6 := by omega
    have hadd3 : ((winBase + t + 3 : ℕ) : ℤ) = ((winBase + t : ℕ) : ℤ) + 3 := by omega
    have hadd5 : ((winBase + t + 5 : ℕ) : ℤ) = ((winBase + t : ℕ) : ℤ) + 5 := by omega
    have hadd7 : ((winBase + t + 7 : ℕ) : ℤ) = ((winBase + t : ℕ) : ℤ) + 7 := by omega
    rw [hsub2, hsub4, hsub6, hadd3, hadd5, hadd7]
  rw [Nat.cast_sum, Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← winSum_B_hi winBase u,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]


def pad3Fn (s : ℕ) (f : ℕ → ℕ) : ℕ → ℕ := fun t => if t < 3 then s else f (t - 3)


theorem word27_pad3_eq (s K : ℕ) (f : ℕ → ℕ) (hs : s < 2 ^ 27) (hf : ∀ i < 3 * K, f i < 2 ^ 27)
    (z : ℕ) (hz : z = word (2 ^ 27) (3 * K) f) :
    s + (s <<< 27) + (s <<< 54) + (z <<< 81) = word (2 ^ 27) (3 * (K + 1)) (pad3Fn s f) := by
  have h1 : word (2 ^ 27) 3 (fun _ => s) = s + (s <<< 27) + (s <<< 54) := by
    simp [word, Finset.sum_range_succ, Nat.shiftLeft_eq]
  rw [← h1, hz, show 3 * (K + 1) = 3 + 3 * K by ring, word_split (2 ^ 27) 3 (3 * K)]
  have hl : word (2 ^ 27) 3 (pad3Fn s f) = word (2 ^ 27) 3 (fun _ => s) := by
    apply word_congr; intro t ht; simp [pad3Fn, ht]
  have hr : word (2 ^ 27) (3 * K) (fun j => pad3Fn s f (3 + j)) = word (2 ^ 27) (3 * K) f := by
    apply word_congr; intro t _
    have hnot : ¬ 3 + t < 3 := by omega
    simp [pad3Fn, hnot]
  rw [hl, hr, Nat.shiftLeft_eq, ← pow_mul, show 27 * 3 = 81 by decide, mul_comm (2 ^ 81)]


theorem word81_cons_eq (c0 N : ℕ) (f : ℕ → ℕ) :
    c0 + (word (2 ^ 81) N f <<< 81) = word (2 ^ 81) (N + 1) (fun i => if i = 0 then c0 else f (i - 1)) := by
  rw [show N + 1 = 1 + N by omega, word_split (2 ^ 81) 1 N]
  have hl : word (2 ^ 81) 1 (fun i => if i = 0 then c0 else f (i - 1)) = c0 := by
    simp [word]
  have hr : word (2 ^ 81) N (fun j => if 1 + j = 0 then c0 else f (1 + j - 1)) = word (2 ^ 81) N f := by
    apply word_congr; intro j _; simp
  rw [hl, hr, pow_one, Nat.shiftLeft_eq, mul_comm _ (2 ^ 81)]

end Bmor10797aEngine
end
