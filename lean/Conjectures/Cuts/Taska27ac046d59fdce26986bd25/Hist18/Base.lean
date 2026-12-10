import Mathlib
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.CoreMath2
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.CoreEval5
import Conjectures.Cuts.Taska27ac046d59fdce26986bd25.Hist18.Data

namespace A27AHist18
open Finset A27AWords A27ALanes A27ACompact A27ACompare A27AStride4 A27AFourier A27ABinTransfer A27ACountPoly
open A27AHistSwap A27AHistTile A27AEdgeTable A27AShortBridge A27ACenter
open A27AScale18Edges

abbrev R : ℕ := 262144
abbrev scaleDiv : ℕ := 2
abbrev shMulV : ℕ := 1
abbrev origin : ℕ := 882716
abbrev topBin : ℕ := 5069071
abbrev n1 : ℕ := 4186356
abbrev D1 : ℕ := 21
abbrev tLo : ℕ := 3448
abbrev tHi : ℕ := 19802
abbrev mBank : ℕ := 5
abbrev B : ℕ := 13
abbrev bankTiles : ℕ := 32
abbrev bankBins : ℕ := 8192
abbrev rowBits : ℕ := 65536
abbrev nBanks : ℕ := 512
abbrev dBank : ℕ := 9
abbrev tEnd : ℕ := 19832
abbrev o0 : ℕ := 28
abbrev start : ℕ := 1509022
abbrev nodes : ℕ := 150904
abbrev blocks : ℕ := 1659926
abbrev deg : ℕ := 18
abbrev C : ℕ := 7
abbrev cw : ℕ := 1024
abbrev maxGap : ℕ := 980
abbrev maxSpan : ℕ := 250880
abbrev span2 : ℕ := 103
abbrev tNodeLo : ℕ := 23578
abbrev tNodeHi : ℕ := 25936

def len : ℕ → ℕ
  | 1 => 4186356
  | 2 => 4874269
  | 3 => 3991553
  | 4 => 3108837
  | 5 => 2226121
  | 6 => 1343405
  | 7 => 460689
  | _ => 0

theorem shiftLeft_mul_eq (a w k : ℕ) : a <<< (w * k) = a * (2 ^ w) ^ k := by
  rw [Nat.shiftLeft_eq, pow_mul]

noncomputable section

def seqN {α : Type} (dep : ℕ) (x : α) : α :=
  Nat.casesOn (Nat.land dep 0) x fun _ => x

theorem seqN_eq {α : Type} (dep : ℕ) (x : α) : seqN dep x = x := by
  unfold seqN; change Nat.casesOn (dep &&& 0) x _ = x; rw [Nat.and_zero]; rfl

/-! ### Shared bias words (`combineQuadBias`) -/

def bL (k : ℕ) : ℕ := stride4 start nodes blocks deg (k * origin) k 0 (ones 24 (len k) * 2 ^ 23)
def bU (k : ℕ) : ℕ := stride4 start nodes blocks deg (k * origin) 0 k (ones 24 (len k) * 2 ^ 23)

private theorem sum_range_id_2 (m : ℕ) : 2 * ∑ j ∈ range m, j = m * (m - 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    cases m with | zero => rfl | succ k => simp only [Nat.add_sub_cancel]; ring

private theorem sum_arith_2 (a m : ℕ) : 2 * ∑ t ∈ range m, (a + t) = m * (2 * a + (m - 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    cases m with | zero => simp | succ k => simp only [Nat.add_sub_cancel]; ring

private theorem sum_arith_quad (a m0 j : ℕ) :
    ∑ t ∈ range (m0 + 4 * j), (a + t) * 2 ^ 23 =
      8388608 * (m0 * (2 * a + (m0 - 1)) / 2) +
      8388608 * (4 * (a + m0) + 6) * j +
      134217728 * (j * (j - 1) / 2) := by
  rw [← Finset.sum_mul, Nat.mul_comm _ (2 ^ 23), show (2 ^ 23 : ℕ) = 8388608 by decide]
  have h2 : 2 * ∑ t ∈ range (m0 + 4 * j), (a + t) =
      2 * (m0 * (2 * a + (m0 - 1)) / 2 + (4 * (a + m0) + 6) * j + 16 * (j * (j - 1) / 2)) := by
    have hm0 : 2 * (m0 * (2 * a + (m0 - 1)) / 2) = m0 * (2 * a + (m0 - 1)) := by
      rw [← sum_arith_2 a m0, Nat.mul_div_right _ (by decide : 0 < 2)]
    have hj : 2 * (j * (j - 1) / 2) = j * (j - 1) := by
      rw [← sum_range_id_2 j, Nat.mul_div_right _ (by decide : 0 < 2)]
    rw [sum_arith_2,
        show 2 * (m0 * (2 * a + (m0 - 1)) / 2 + (4 * (a + m0) + 6) * j + 16 * (j * (j - 1) / 2)) =
          2 * (m0 * (2 * a + (m0 - 1)) / 2) + 2 * ((4 * (a + m0) + 6) * j) + 16 * (2 * (j * (j - 1) / 2)) by ring,
        hm0, hj]
    cases m0 with
    | zero =>
      cases j with
      | zero => simp
      | succ k => simp only [Nat.zero_add, Nat.add_sub_cancel]; rw [show 4 * (k + 1) - 1 = 4 * k + 3 by omega]; ring
    | succ r =>
      cases j with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; rw [show r + 1 + 4 * (k + 1) - 1 = r + 4 * k + 4 by omega]; ring
  have h1 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2
  rw [h1]; ring

private def bind3 {α : Type} (p : ℕ × ℕ × ℕ) (k : ℕ → ℕ → ℕ → α) : α :=
  match p with | (a, b, c) => bindN a fun a => bindN b fun b => bindN c fun c => k a b c

private theorem bind3_eq {α : Type} (p : ℕ × ℕ × ℕ) (k : ℕ → ℕ → ℕ → α) :
    bind3 p k = k p.1 p.2.1 p.2.2 := by
  rcases p with ⟨a, b, c⟩; unfold bind3; simp only [bindN_eq]

private def quadBasis (nd : ℕ) : ℕ × ℕ × ℕ :=
  bindN (ones 96 nd) fun t0 =>
  bindN (cut 0 nd (A27AStride4Fast.prefixLet nd t0 <<< 96)) fun t1 =>
  bindN (cut 0 nd (A27AStride4Fast.prefixLet nd t1 <<< 96)) fun t2 =>
  (t0, t1, t2)

private theorem quadBasis_eq {nd : ℕ} (hnd : nd ≤ 7000000) :
    quadBasis nd = (packed 96 nd (fun _ => 1), packed 96 nd (fun i => i), packed 96 nd (fun i => i * (i - 1) / 2)) := by
  have ht0 : ones 96 nd = packed 96 nd (fun _ => 1) := ones_eq 96 nd (by decide)
  have hlt1 : A27APrefix.total (fun _ : ℕ => 1) nd < A27AW96.radix - 1 := by
    have : A27APrefix.total (fun _ : ℕ => 1) nd = nd := by simp [A27APrefix.total]
    rw [this]; change nd < 2 ^ 96 - 1; omega
  have hp1 : A27AStride4Fast.prefixLet nd (packed 96 nd (fun _ => 1)) = packed 96 nd (fun i => i + 1) := by
    rw [A27AStride4Fast.prefixLet_eq, A27APrefix.prefix_eq (fun _ => 1) nd hlt1]
    apply same_pack; intro i _; simp [A27APrefix.cumulative, A27APrefix.total]
  have hcut_shl : ∀ (f : ℕ → ℕ), Fits 96 nd f →
      cut 0 nd (packed 96 nd f <<< 96) = packed 96 nd (fun i => if i = 0 then 0 else f (i - 1)) := fun f hfit => by
    rw [cut_ok]; apply same_pack; intro i hi; rw [Nat.zero_add]
    by_cases h0 : i = 0
    · subst h0; simp [lane, Nat.shiftLeft_eq]
    · have hsh : lane 96 i (packed 96 nd f <<< 96) = lane 96 (i - 1) (packed 96 nd f) := by
        apply Nat.eq_of_testBit_eq; intro b
        simp only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
        by_cases hb : b < 96
        · have hle : 96 ≤ 96 * i + b := by omega
          have heq : 96 * i + b - 96 = 96 * (i - 1) + b := by omega
          simp [hb, hle, heq]
        · simp [hb]
      rw [hsh, lane_word 96 nd f hfit (by omega), ite_eq_right h0]
  have ht1 : cut 0 nd (A27AStride4Fast.prefixLet nd (ones 96 nd) <<< 96) = packed 96 nd (fun i => i) := by
    rw [ht0, hp1, hcut_shl _ (fun i hi => by omega)]
    apply same_pack; intro i _
    by_cases h0 : i = 0
    · subst h0; simp
    · rw [ite_eq_right h0]; omega
  have hsum_id : ∀ m, ∑ j ∈ range m, j = m * (m - 1) / 2 := fun m => by
    rw [← sum_range_id_2 m, Nat.mul_div_right _ (by decide : 0 < 2)]
  have hlt2 : A27APrefix.total (fun i : ℕ => i) nd < A27AW96.radix - 1 := by
    change ∑ j ∈ range nd, j < 2 ^ 96 - 1
    rw [hsum_id]; have h1 : nd * (nd - 1) / 2 ≤ nd * nd := (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have h2 : nd * nd ≤ 7000000 * 7000000 := Nat.mul_le_mul hnd hnd
    have h3 : 7000000 * 7000000 < 2 ^ 96 - 1 := by decide
    omega
  have hp2 : A27AStride4Fast.prefixLet nd (packed 96 nd (fun i => i)) = packed 96 nd (fun i => (i + 1) * i / 2) := by
    rw [A27AStride4Fast.prefixLet_eq, A27APrefix.prefix_eq (fun i => i) nd hlt2]
    apply same_pack; intro i _
    change ∑ j ∈ range (i + 1), j = (i + 1) * i / 2
    rw [hsum_id]; simp
  have ht2 : cut 0 nd (A27AStride4Fast.prefixLet nd (packed 96 nd (fun i => i)) <<< 96) = packed 96 nd (fun i => i * (i - 1) / 2) := by
    rw [hp2, hcut_shl _ (fun i hi => by
      have h1 : (i + 1) * i / 2 ≤ (i + 1) * (i + 1) := (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
      have h2 : (i + 1) * (i + 1) ≤ 7000000 * 7000000 := Nat.mul_le_mul (by omega) (by omega)
      have h3 : 7000000 * 7000000 < 2 ^ 96 := by decide
      omega)]
    apply same_pack; intro i _
    by_cases h0 : i = 0
    · subst h0; simp
    · rw [ite_eq_right h0, show i - 1 + 1 = i by omega]
  unfold quadBasis; simp only [bindN_eq]; rw [ht1, ht2, ht0]

private theorem evalQuad_eq (nd c0 c1 c2 : ℕ) :
    c0 * packed 96 nd (fun _ => 1) + c1 * packed 96 nd (fun i => i) + c2 * packed 96 nd (fun i => i * (i - 1) / 2) =
      packed 96 nd (fun i => c0 + c1 * i + c2 * (i * (i - 1) / 2)) := by
  rw [Nat.mul_comm c0, Nat.mul_comm c1, Nat.mul_comm c2, pack_scale, pack_scale, pack_scale, pack_add, pack_add]
  apply same_pack; intro i _; ring

private theorem packed_shift_i0 {nd i0 : ℕ} (hi0 : i0 ≤ nd) (f : ℕ → ℕ) :
    packed 96 (nd - i0) f <<< (96 * i0) = packed 96 nd (fun i => if i < i0 then 0 else f (i - i0)) := by
  have hsp := packed_split 96 i0 (nd - i0) (fun i => if i < i0 then 0 else f (i - i0))
  rw [Nat.add_sub_of_le hi0] at hsp
  have hz : packed 96 i0 (fun i => if i < i0 then 0 else f (i - i0)) = 0 := by
    unfold packed A27AWords.word; apply Finset.sum_eq_zero; intro i hi
    dsimp only; rw [ite_eq_left (mem_range.mp hi), zero_mul]
  rw [hsp, hz, Nat.zero_add, Nat.shiftLeft_eq, pow_mul]
  congr 1; apply same_pack; intro j _
  rw [ite_eq_right (by omega : ¬(i0 + j < i0)), Nat.add_sub_cancel_left]

private theorem stride4_const_quad {o s e n c0 : ℕ} (hs : s ≤ 4 * start)
    (hfull : n ≤ 4 * start + 1 - (o + s))
    (hc0 : c0 = 8388608 * (n * (2 * (o + e) + (n - 1)) / 2)) :
    stride4 start nodes blocks deg o s e (ones 24 n * 2 ^ 23) = c0 * packed 96 nodes (fun _ => 1) := by
  rw [constant_eq 24 n (2 ^ 23) (by decide), stride4_ok (by decide) (by decide) (by decide) hs _ (fun _ _ => by decide),
      Nat.mul_comm c0, pack_scale]
  apply same_pack; intro i _; unfold A27AFourLaw.requested
  have hm : min (4 * (start + i) + 1 - (o + s)) n = n := by omega
  rw [hm, show n = n + 4 * 0 by omega, sum_arith_quad, hc0]; simp

private theorem stride4_full_quad {o s e n m0 c0 c1 c2 : ℕ} (hs : s ≤ 4 * start)
    (hle1 : o + s ≤ 4 * start + 1) (hm0 : m0 = 4 * start + 1 - (o + s))
    (hle2 : m0 + 4 * (nodes - 1) ≤ n)
    (hc0 : c0 = 8388608 * (m0 * (2 * (o + e) + (m0 - 1)) / 2))
    (hc1 : c1 = 8388608 * (4 * (o + e + m0) + 6)) (hc2 : c2 = 134217728) :
    stride4 start nodes blocks deg o s e (ones 24 n * 2 ^ 23) =
      c0 * packed 96 nodes (fun _ => 1) + c1 * packed 96 nodes (fun i => i) + c2 * packed 96 nodes (fun i => i * (i - 1) / 2) := by
  rw [constant_eq 24 n (2 ^ 23) (by decide), stride4_ok (by decide) (by decide) (by decide) hs _ (fun _ _ => by decide), evalQuad_eq]
  apply same_pack; intro i hi; unfold A27AFourLaw.requested
  have hm : min (4 * (start + i) + 1 - (o + s)) n = m0 + 4 * i := by omega
  rw [hm, sum_arith_quad, hc0, hc1, hc2]

private theorem stride4_shift_quad {o s e n i0 m0 c0 c1 c2 : ℕ} (hs : s ≤ 4 * start)
    (hi0 : i0 ≤ nodes) (hlo : 4 * (start + i0) ≥ o + s) (hpre : ∀ i < i0, 4 * (start + i) + 1 ≤ o + s)
    (hm0 : m0 = 4 * (start + i0) + 1 - (o + s)) (hle2 : m0 + 4 * (nodes - 1 - i0) ≤ n)
    (hc0 : c0 = 8388608 * (m0 * (2 * (o + e) + (m0 - 1)) / 2))
    (hc1 : c1 = 8388608 * (4 * (o + e + m0) + 6)) (hc2 : c2 = 134217728) :
    stride4 start nodes blocks deg o s e (ones 24 n * 2 ^ 23) =
      (c0 * packed 96 (nodes - i0) (fun _ => 1) + c1 * packed 96 (nodes - i0) (fun j => j) +
        c2 * packed 96 (nodes - i0) (fun j => j * (j - 1) / 2)) <<< (96 * i0) := by
  rw [constant_eq 24 n (2 ^ 23) (by decide), stride4_ok (by decide) (by decide) (by decide) hs _ (fun _ _ => by decide),
      evalQuad_eq, packed_shift_i0 hi0]
  apply same_pack; intro i hi; unfold A27AFourLaw.requested
  by_cases hlt : i < i0
  · rw [ite_eq_left hlt]; have h0 := hpre i hlt
    have hm : min (4 * (start + i) + 1 - (o + s)) n = 0 := by omega
    rw [hm]; simp
  · rw [ite_eq_right hlt]
    have hm : min (4 * (start + i) + 1 - (o + s)) n = m0 + 4 * (i - i0) := by omega
    rw [hm, sum_arith_quad, hc0, hc1, hc2]

private def combineQuadBias (nd i0 c0p c1p c2p c0n c1n c2n c07 c17 c27 : ℕ) : ℕ :=
  bind3 (quadBasis nd) fun t0 t1 t2 =>
  bind3 (quadBasis (nd - i0)) fun u0 u1 u2 =>
  bindN ((c07 * u0 + c17 * u1 + c27 * u2) <<< (96 * i0)) fun b7 =>
  (md (96 * nd) (sb (96 * nd)
    ((c0p * t0 + c1p * t1 + c2p * t2) + 60 * b7)
    (c0n * t0 + c1n * t1 + c2n * t2))) ^^^ 0

private theorem combineQuadBias_cast {M nd i0 c0p c1p c2p c0n c1n c2n c07 c17 c27 : ℕ}
    (hM : M ∣ 2 ^ (96 * nd)) (hnd : nd ≤ 7000000) :
    ((combineQuadBias nd i0 c0p c1p c2p c0n c1n c2n c07 c17 c27 : ℕ) : ZMod M) =
      ((c0p : ZMod M) - c0n) * ((packed 96 nd (fun _ => 1) : ℕ) : ZMod M) +
      ((c1p : ZMod M) - c1n) * ((packed 96 nd (fun i => i) : ℕ) : ZMod M) +
      ((c2p : ZMod M) - c2n) * ((packed 96 nd (fun i => i * (i - 1) / 2) : ℕ) : ZMod M) +
      60 * ((((c07 * packed 96 (nd - i0) (fun _ => 1) + c17 * packed 96 (nd - i0) (fun j => j) +
        c27 * packed 96 (nd - i0) (fun j => j * (j - 1) / 2)) <<< (96 * i0) : ℕ) : ZMod M)) := by
  unfold combineQuadBias
  rw [bind3_eq, bind3_eq, bindN_eq, quadBasis_eq hnd, quadBasis_eq (by omega : nd - i0 ≤ 7000000),
      Nat.xor_zero, md_cast hM, sb_cast hM]
  dsimp only; push_cast; ring

noncomputable def biasLoFast : ℕ :=
  combineQuadBias nodes 35733 67142685904471349788672 45368391577370624 30064771072 42363026258015509544960 77977013746401280 51673825280 103666627379200 207333355421696 134217728

noncomputable def biasHiFast : ℕ :=
  combineQuadBias nodes 35731 67142760839664854106112 45368447948816384 30064771072 42362935979375895511040 77976929189232640 51673825280 51833368215552 207333556748288 134217728

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def biasLoPack : { x : ℕ // x = biasLoFast } := by refine ⟨?v, haveI _x : ?v = biasLoFast := (by conv => rhs; whnf); ?_⟩; decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def biasHiPack : { x : ℕ // x = biasHiFast } := by refine ⟨?v, haveI _x : ?v = biasHiFast := (by conv => rhs; whnf); ?_⟩; decide +kernel


theorem biasLo_cast {M : ℕ} (hM : M ∣ 2 ^ (96 * nodes)) :
    ((biasLoPack.1 : ℕ) : ZMod M) =
      420 * bL 1 - 210 * bU 2 + 140 * bL 3 - 105 * bU 4 + 84 * bL 5 - 70 * bU 6 + 60 * bL 7 := by
  have hb1 : bL 1 = 104506533475975692288 * packed 96 nodes (fun _ => 1) := by
    unfold bL; exact stride4_const_quad (o := 1 * origin) (s := 1) (e := 0) (n := len 1) (c0 := 104506533475975692288) (by decide) (by decide) (by decide)
  have hb2 : bU 2 = 139744281703294697472 * packed 96 nodes (fun _ => 1) + 202537655336960 * packed 96 nodes (fun i => i) + 134217728 * packed 96 nodes (fun i => i * (i - 1) / 2) := by
    unfold bU; exact stride4_full_quad (o := 2 * origin) (s := 0) (e := 2) (n := len 2) (m0 := 4270657) (c0 := 139744281703294697472) (c1 := 202537655336960) (c2 := 134217728) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hb3 : bL 3 = 123403314844103868416 * packed 96 nodes (fun _ => 1) + 202537487564800 * packed 96 nodes (fun i => i) + 134217728 * packed 96 nodes (fun i => i * (i - 1) / 2) := by
    unfold bL; exact stride4_full_quad (o := 3 * origin) (s := 3) (e := 0) (n := len 3) (m0 := 3387938) (c0 := 123403314844103868416) (c1 := 202537487564800) (c2 := 134217728) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hb4 : bU 4 = 100526508698763264000 * packed 96 nodes (fun _ => 1) + 202537722445824 * packed 96 nodes (fun i => i) + 134217728 * packed 96 nodes (fun i => i * (i - 1) / 2) := by
    unfold bU; exact stride4_full_quad (o := 4 * origin) (s := 0) (e := 4) (n := len 4) (m0 := 2505225) (c0 := 100526508698763264000) (c1 := 202537722445824) (c2 := 134217728) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hb5 : bL 5 = 71112830552226398208 * packed 96 nodes (fun _ => 1) + 202537420455936 * packed 96 nodes (fun i => i) + 134217728 * packed 96 nodes (fun i => i * (i - 1) / 2) := by
    unfold bL; exact stride4_full_quad (o := 5 * origin) (s := 5) (e := 0) (n := len 5) (m0 := 1622504) (c0 := 71112830552226398208) (c1 := 202537420455936) (c2 := 134217728) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hb6 : bU 6 = 35163481242192576512 * packed 96 nodes (fun _ => 1) + 202537789554688 * packed 96 nodes (fun i => i) + 134217728 * packed 96 nodes (fun i => i * (i - 1) / 2) := by
    unfold bU; exact stride4_full_quad (o := 6 * origin) (s := 0) (e := 6) (n := len 6) (m0 := 739793) (c0 := 35163481242192576512) (c1 := 202537789554688) (c2 := 134217728) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hb7 : bL 7 = (103666627379200 * packed 96 (nodes - 35733) (fun _ => 1) + 207333355421696 * packed 96 (nodes - 35733) (fun j => j) + 134217728 * packed 96 (nodes - 35733) (fun j => j * (j - 1) / 2)) <<< (96 * 35733) := by
    unfold bL; exact stride4_shift_quad (o := 7 * origin) (s := 7) (e := 0) (n := len 7) (i0 := 35733) (m0 := 2) (c0 := 103666627379200) (c1 := 207333355421696) (c2 := 134217728) (by decide) (by decide) (by decide) (fun i hi => by dsimp only [start, origin] at hi ⊢; omega) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [biasLoPack.2]; unfold biasLoFast
  rw [combineQuadBias_cast hM (by decide), hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  generalize packed 96 nodes (fun _ => 1) = P0
  generalize packed 96 nodes (fun i => i) = P1
  generalize packed 96 nodes (fun i => i * (i - 1) / 2) = P2
  generalize ((103666627379200 * packed 96 (nodes - 35733) (fun _ => 1) + 207333355421696 * packed 96 (nodes - 35733) (fun j => j) + 134217728 * packed 96 (nodes - 35733) (fun j => j * (j - 1) / 2)) <<< (96 * 35733)) = P7
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring

theorem biasHi_cast {M : ℕ} (hM : M ∣ 2 ^ (96 * nodes)) :
    ((biasHiPack.1 : ℕ) : ZMod M) =
      420 * bU 1 - 210 * bL 2 + 140 * bU 3 - 105 * bL 4 + 84 * bU 5 - 70 * bL 6 + 60 * bU 7 := by
  have hb1 : bU 1 = 104506568593675124736 * packed 96 nodes (fun _ => 1) := by
    unfold bU; exact stride4_const_quad (o := 1 * origin) (s := 0) (e := 1) (n := len 1) (c0 := 104506568593675124736) (by decide) (by decide) (by decide)
  have hb2 : bL 2 = 139744108784815964160 * packed 96 nodes (fun _ => 1) + 202537521119232 * packed 96 nodes (fun i => i) + 134217728 * packed 96 nodes (fun i => i * (i - 1) / 2) := by
    unfold bL; exact stride4_full_quad (o := 2 * origin) (s := 2) (e := 0) (n := len 2) (m0 := 4270655) (c0 := 139744108784815964160) (c1 := 202537521119232) (c2 := 134217728) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hb3 : bU 3 = 123403552007533887488 * packed 96 nodes (fun _ => 1) + 202537688891392 * packed 96 nodes (fun i => i) + 134217728 * packed 96 nodes (fun i => i * (i - 1) / 2) := by
    unfold bU; exact stride4_full_quad (o := 3 * origin) (s := 0) (e := 3) (n := len 3) (m0 := 3387941) (c0 := 123403552007533887488) (c1 := 202537688891392) (c2 := 134217728) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hb4 : bL 4 = 100526222099907346432 * packed 96 nodes (fun _ => 1) + 202537454010368 * packed 96 nodes (fun i => i) + 134217728 * packed 96 nodes (fun i => i * (i - 1) / 2) := by
    unfold bL; exact stride4_full_quad (o := 4 * origin) (s := 4) (e := 0) (n := len 4) (m0 := 2505221) (c0 := 100526222099907346432) (c1 := 202537454010368) (c2 := 134217728) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hb5 : bU 5 = 71113151776982827008 * packed 96 nodes (fun _ => 1) + 202537756000256 * packed 96 nodes (fun i => i) + 134217728 * packed 96 nodes (fun i => i * (i - 1) / 2) := by
    unfold bU; exact stride4_full_quad (o := 5 * origin) (s := 0) (e := 5) (n := len 5) (m0 := 1622509) (c0 := 71113151776982827008) (c1 := 202537756000256) (c2 := 134217728) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hb6 : bL 6 = 35163140201061023744 * packed 96 nodes (fun _ => 1) + 202537386901504 * packed 96 nodes (fun i => i) + 134217728 * packed 96 nodes (fun i => i * (i - 1) / 2) := by
    unfold bL; exact stride4_full_quad (o := 6 * origin) (s := 6) (e := 0) (n := len 6) (m0 := 739787) (c0 := 35163140201061023744) (c1 := 202537386901504) (c2 := 134217728) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hb7 : bU 7 = (51833368215552 * packed 96 (nodes - 35731) (fun _ => 1) + 207333556748288 * packed 96 (nodes - 35731) (fun j => j) + 134217728 * packed 96 (nodes - 35731) (fun j => j * (j - 1) / 2)) <<< (96 * 35731) := by
    unfold bU; exact stride4_shift_quad (o := 7 * origin) (s := 0) (e := 7) (n := len 7) (i0 := 35731) (m0 := 1) (c0 := 51833368215552) (c1 := 207333556748288) (c2 := 134217728) (by decide) (by decide) (by decide) (fun i hi => by dsimp only [start, origin] at hi ⊢; omega) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [biasHiPack.2]; unfold biasHiFast
  rw [combineQuadBias_cast hM (by decide), hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  generalize packed 96 nodes (fun _ => 1) = P0
  generalize packed 96 nodes (fun i => i) = P1
  generalize packed 96 nodes (fun i => i * (i - 1) / 2) = P2
  generalize ((51833368215552 * packed 96 (nodes - 35731) (fun _ => 1) + 207333556748288 * packed 96 (nodes - 35731) (fun j => j) + 134217728 * packed 96 (nodes - 35731) (fun j => j * (j - 1) / 2)) <<< (96 * 35731)) = P7
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring

/-! ### Edge tables & vectorized 32-bit/96-bit helpers -/

def table0 (i : ℕ) : ℕ × ℕ := (limb192 t0LoW i, limb192 t0HiW i)
def table1 (i : ℕ) : ℕ × ℕ := (limb192 t1LoW i, limb192 t1HiW i)
def table2 (i : ℕ) : ℕ × ℕ := (limb192 t2LoW i, limb192 t2HiW i)

def anchor (t : ℕ) : ℕ × ℕ := mulK (table1 (t % 256)) (table2 (t / 256))
def edge (j : ℕ) : ℕ := ceilProd (anchor (j / 256)).1 (table0 (j % 256)).1
def clipEdge (j : ℕ) : ℕ := min B0 (edge j - 1)
def nodeX (k : ℕ) : ℕ := edge (4 * (start + k))

private theorem unit_coversAt : CoversAt R 1 unit := by
  unfold CoversAt; simpa [Covers, K, R] using unit_covers

private def acceptStep (v : ℕ → ℕ × ℕ) (b : ℕ × ℕ) (i : ℕ) : Bool :=
  if i == 0 then v 0 == oneK
  else
    let z := v (i / 2)
    v i == (if i % 2 == 0 then mulK z z else mulK (mulK z z) b)

private theorem accepts_of_allRange {d n : ℕ} (hn : n ≤ 2 ^ d) {v : ℕ → ℕ × ℕ} {b : ℕ × ℕ}
    (h0 : 0 < n) (hok : allRange d n 0 (acceptStep v b) = true) : accepts n v b := by
  have hall := (allRange_eq d n 0 (acceptStep v b) hn).mp hok
  refine ⟨?_, fun i hi => ?_⟩
  · have h := hall 0 h0; simpa [acceptStep] using h
  · have h := hall i.val i.isLt
    rw [Nat.zero_add] at h; unfold acceptStep at h
    rw [show (i.val == 0) = false from beq_false_of_ne hi] at h
    simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h; exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem t0_acc : accepts 256 table0 unit :=
  accepts_of_allRange (d := 8) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem t1_acc : accepts 256 table1 (mulK (table0 255) unit) :=
  accepts_of_allRange (d := 8) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem t2_acc : accepts span2 table2 (mulK (table1 255) (mulK (table0 255) unit)) :=
  accepts_of_allRange (d := 8) (by decide) (by decide) (by decide +kernel)

theorem table0_covers {i : ℕ} (hi : i < 256) : CoversAt R i (table0 i) := by
  have h := accepted_covers t0_acc unit_coversAt hi; rwa [one_mul] at h

private theorem table1_covers {i : ℕ} (hi : i < 256) : CoversAt R (256 * i) (table1 i) := by
  have hb : CoversAt R 256 (mulK (table0 255) unit) :=
    (show 255 + 1 = 256 by rfl) ▸ mulK_covers (table0_covers (by decide)) unit_coversAt
  exact accepted_covers t1_acc hb hi

private theorem table2_covers {i : ℕ} (hi : i < span2) : CoversAt R (65536 * i) (table2 i) := by
  have hb1 : CoversAt R 256 (mulK (table0 255) unit) :=
    (show 255 + 1 = 256 by rfl) ▸ mulK_covers (table0_covers (by decide)) unit_coversAt
  have hb2 : CoversAt R 65536 (mulK (table1 255) (mulK (table0 255) unit)) :=
    (show 256 * 255 + 256 = 65536 by rfl) ▸ mulK_covers (table1_covers (by decide : 255 < 256)) hb1
  exact accepted_covers t2_acc hb2 hi

theorem anchor_covers {t : ℕ} (ht : t / 256 < span2) : CoversAt R (256 * t) (anchor t) := by
  have h1 := table1_covers (Nat.mod_lt t (by decide))
  have h2 := table2_covers ht
  have heq : 256 * (t % 256) + 65536 * (t / 256) = 256 * t := by omega
  unfold anchor; simpa only [heq] using mulK_covers h1 h2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem lower288_eq : lower288 = packed 288 256 (fun i => (table0 i).1) := by
  have h : packTree 288 8 256 0 (fun i => (table0 i).1) = lower288 := rfl
  rw [← h, packTree_eq 288 8 256 0 _ (by decide)]
  apply same_pack; intro i _; simp

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem upper288_eq : upper288 = packed 288 256 (fun i => (table0 i).2) := by
  have h : packTree 288 8 256 0 (fun i => (table0 i).2) = upper288 := rfl
  rw [← h, packTree_eq 288 8 256 0 _ (by decide)]
  apply same_pack; intro i _; simp

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev t0_lt_ok : allRange 8 256 0 (fun i => decide ((table0 i).1 < 2 ^ 113 ∧ (table0 i).2 < 2 ^ 113)) = true := by decide +kernel

theorem t0_lt {i : ℕ} (hi : i < 256) : (table0 i).1 < 2 ^ 113 ∧ (table0 i).2 < 2 ^ 113 := by
  have h := (allRange_eq 8 256 0 _ (by decide)).mp t0_lt_ok i hi; simpa using h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def k224o288p : { x : ℕ // x = ((1 <<< 224) - 1) * ones 288 256 } := by refine ⟨?v, haveI _x : ?v = ((1 <<< 224) - 1) * ones 288 256 := (by conv => rhs; whnf); ?_⟩; decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def m48o288p : { x : ℕ // x = ((1 <<< 48) - 1) * ones 288 256 } := by refine ⟨?v, haveI _x : ?v = ((1 <<< 48) - 1) * ones 288 256 := (by conv => rhs; whnf); ?_⟩; decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def cm0p : { x : ℕ // x = mask 576 128 32 } := by refine ⟨?v, haveI _x : ?v = mask 576 128 32 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def cm1p : { x : ℕ // x = mask 1152 64 64 } := by refine ⟨?v, haveI _x : ?v = mask 1152 64 64 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def cm2p : { x : ℕ // x = mask 2304 32 128 } := by refine ⟨?v, haveI _x : ?v = mask 2304 32 128 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def cm3p : { x : ℕ // x = mask 4608 16 256 } := by refine ⟨?v, haveI _x : ?v = mask 4608 16 256 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def cm4p : { x : ℕ // x = mask 9216 8 512 } := by refine ⟨?v, haveI _x : ?v = mask 9216 8 512 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def cm5p : { x : ℕ // x = mask 18432 4 1024 } := by refine ⟨?v, haveI _x : ?v = mask 18432 4 1024 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def cm6p : { x : ℕ // x = mask 36864 2 2048 } := by refine ⟨?v, haveI _x : ?v = mask 36864 2 2048 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def cm7p : { x : ℕ // x = mask 73728 1 4096 } := by refine ⟨?v, haveI _x : ?v = mask 73728 1 4096 := (by conv => rhs; whnf); ?_⟩; decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def o32p : { x : ℕ // x = ones 32 256 } := by refine ⟨?v, haveI _x : ?v = ones 32 256 := (by conv => rhs; whnf); ?_⟩; decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def h32p : { x : ℕ // x = ones 32 256 * 2 ^ 31 } := by refine ⟨?v, haveI _x : ?v = ones 32 256 * 2 ^ 31 := (by conv => rhs; whnf); ?_⟩; decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def b250p : { x : ℕ // x = ones 32 256 * B0 } := by refine ⟨?v, haveI _x : ?v = ones 32 256 * B0 := (by conv => rhs; whnf); ?_⟩; decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def biasBp : { x : ℕ // x = ones 32 256 * (2 ^ 30 - 1 - B0) } := by refine ⟨?v, haveI _x : ?v = ones 32 256 * (2 ^ 30 - 1 - B0) := (by conv => rhs; whnf); ?_⟩; decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def lo2p : { x : ℕ // x = ones 32 256 * 2 } := by refine ⟨?v, haveI _x : ?v = ones 32 256 * 2 := (by conv => rhs; whnf); ?_⟩; decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def hi30p : { x : ℕ // x = ones 32 256 * 2 ^ 30 } := by refine ⟨?v, haveI _x : ?v = ones 32 256 * 2 ^ 30 := (by conv => rhs; whnf); ?_⟩; decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def gap32p : { x : ℕ // x = ones 32 256 * maxGap } := by refine ⟨?v, haveI _x : ?v = ones 32 256 * maxGap := (by conv => rhs; whnf); ?_⟩; decide +kernel

private noncomputable def packedEndsFast (w288 s : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (Nat.add (Nat.mul w288 s) k224o288p.1) 224) m48o288p.1

private theorem packedEndsFast_eq (w288 s : ℕ) : packedEndsFast w288 s = packedEnds w288 s := by
  unfold packedEndsFast packedEnds; rw [bindN_eq, k224o288p.2, m48o288p.2]; rfl

noncomputable def boundsWord32Fast (w288 s : ℕ) : ℕ :=
  bindN (packedEndsFast w288 s) fun x =>
  bindN (cStepFast cm0p.1 288 32 x) fun x =>
  bindN (cStepFast cm1p.1 576 64 x) fun x =>
  bindN (cStepFast cm2p.1 1152 128 x) fun x =>
  bindN (cStepFast cm3p.1 2304 256 x) fun x =>
  bindN (cStepFast cm4p.1 4608 512 x) fun x =>
  bindN (cStepFast cm5p.1 9216 1024 x) fun x =>
  bindN (cStepFast cm6p.1 18432 2048 x) fun x =>
  cStepFast cm7p.1 36864 4096 x

theorem boundsWord32Fast_eq (w288 s : ℕ) : boundsWord32Fast w288 s = boundsWord32 w288 s := by
  unfold boundsWord32Fast boundsWord32
  simp only [bindN_eq, packedEndsFast_eq, cStepFast_eq 288 32 128 _ cm0p.1 cm0p.2, cStepFast_eq 576 64 64 _ cm1p.1 cm1p.2, cStepFast_eq 1152 128 32 _ cm2p.1 cm2p.2, cStepFast_eq 2304 256 16 _ cm3p.1 cm3p.2, cStepFast_eq 4608 512 8 _ cm4p.1 cm4p.2, cStepFast_eq 9216 1024 4 _ cm5p.1 cm5p.2, cStepFast_eq 18432 2048 2 _ cm6p.1 cm6p.2, cStepFast_eq 36864 4096 1 _ cm7p.1 cm7p.2]
  simp only [compact, bindN_eq]; rfl

noncomputable def clipB32Fast (x : ℕ) : ℕ :=
  bindN (Nat.sub x o32p.1) fun v =>
  bindN (Nat.land (Nat.shiftRight (Nat.add v biasBp.1) 30) o32p.1) fun fl =>
  bindN (Nat.sub (Nat.shiftLeft fl 32) fl) fun m =>
  Nat.lor (Nat.land b250p.1 m) (Nat.land v (Nat.xor v (Nat.land v m)))

theorem clipB32Fast_eq (x : ℕ) : clipB32Fast x = clipB32 B0 256 x := by
  unfold clipB32Fast clipB32
  simp only [bindN_eq, o32p.2, b250p.2, biasBp.2]
  exact select32_fast_eq _ _ _

private noncomputable def allLe32Fast (a b : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight (Nat.sub (Nat.add h32p.1 b) a) 31) o32p.1) o32p.1

private theorem of_allLe32Fast {f g : ℕ → ℕ}
    (fsmall : ∀ i < 256, f i < 2 ^ 31) (gsmall : ∀ i < 256, g i < 2 ^ 31)
    (h : allLe32Fast (packed 32 256 f) (packed 32 256 g) = true)
    {i : ℕ} (hi : i < 256) : f i ≤ g i := by
  let values := fun j => 2 ^ 31 + g j - f j
  have large (j : ℕ) (hj : j < 256) : f j ≤ 2 ^ 31 + g j :=
    (fsmall j hj).le.trans (Nat.le_add_right ..)
  have fit : Fits 32 256 values := fun j hj => by
    have v := gsmall j hj; dsimp only [values]; omega
  unfold allLe32Fast at h
  have z : (((ones 32 256 * 2 ^ 31 + packed 32 256 g - packed 32 256 f) >>> 31) &&& ones 32 256) = ones 32 256 := by
    have := Nat.eq_of_beq_eq_true h
    rw [h32p.2, o32p.2] at this; exact this
  have hm1 : mask 32 256 1 = ones 32 256 := by simp [mask]
  rw [constant_eq 32 256 (2 ^ 31) (by decide), pack_add, pack_sub 32 256 _ _ large] at z
  have z' : A27ALanes.slice 32 256 31 1 (packed 32 256 values) = ones 32 256 := by
    simpa only [A27ALanes.slice, hm1] using z
  rw [slice_eq (by decide) 31 1 values fit (by decide), ones_eq 32 256 (by decide)] at z'
  have e := congrArg (lane 32 i) z'
  have onefit : Fits 32 256 (fun _ => 1) := fun _ _ => (by decide : 1 < 2 ^ 32)
  rw [lane_word 32 256 _ (fun j _ => (Nat.mod_lt _ (by decide : 0 < 2 ^ 1)).trans_le (by decide : 2 ^ 1 ≤ 2 ^ 32)) hi,
      lane_word 32 256 _ onefit hi] at e
  by_contra! bad
  have short : values i < 2 ^ 31 := by dsimp only [values]; have := fsmall i hi; omega
  simp only [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt short, Nat.zero_mod, Nat.zero_ne_one] at e

private theorem packed_tail_32 {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℕ) (fit : Fits 32 n f) :
    packed 32 n f >>> 32 = packed 32 (n - 1) (fun i => f (i + 1)) := by
  have hsp := packed_split 32 1 (n - 1) f
  rw [Nat.add_sub_of_le hn] at hsp
  have h1 : packed 32 1 f < 2 ^ 32 := by
    simpa only [pow_one] using packed_bound f (fun i hi => fit i (by omega))
  rw [hsp, Nat.shiftRight_eq_div_pow, pow_one, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 32),
      Nat.div_eq_of_lt h1, Nat.zero_add]
  apply same_pack; intro i _; exact congrArg f (by omega)

private noncomputable def histTileOK (t : ℕ) : Bool :=
  let a := anchor t
  decide (a.1 < 2 ^ 141 ∧ a.2 < 2 ^ 141) &&
  bindN (boundsWord32Fast lower288 a.1) fun lo =>
  Nat.beq lo (boundsWord32Fast upper288 a.2) &&
  allLe32Fast lo2p.1 lo &&
  allLe32Fast lo hi30p.1 &&
  bindN (clipB32Fast lo) fun c =>
  bindN (Nat.add (Nat.shiftRight c 32) (Nat.shiftLeft (clipEdge (Nat.mul 256 (Nat.add t 1))) (32 * 255))) fun cN =>
  allLe32Fast c cN &&
  allLe32Fast cN (Nat.add c gap32p.1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev hist_ok_p0 : allRange 9 512 3448 histTileOK = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev hist_ok_p1 : allRange 9 512 3960 histTileOK = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev hist_ok_p2 : allRange 9 512 4472 histTileOK = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev hist_ok_p3 : allRange 9 512 4984 histTileOK = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev hist_ok_p4 : allRange 9 512 5496 histTileOK = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev hist_ok_p5 : allRange 9 512 6008 histTileOK = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev hist_ok_p6 : allRange 9 512 6520 histTileOK = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev hist_ok_p7 : allRange 9 512 7032 histTileOK = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev hist_ok_p8 : allRange 9 512 7544 histTileOK = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev hist_ok_p9 : allRange 9 512 8056 histTileOK = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev hist_ok_p10 : allRange 9 512 8568 histTileOK = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev hist_ok_p11 : allRange 9 512 9080 histTileOK = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev hist_ok_p12 : allRange 9 512 9592 histTileOK = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev hist_ok_p13 : allRange 9 512 10104 histTileOK = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev hist_ok_p14 : allRange 9 512 10616 histTileOK = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev hist_ok_p15 : allRange 9 512 11128 histTileOK = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev hist_ok_p16 : allRange 9 512 11640 histTileOK = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev hist_ok_p17 : allRange 9 512 12152 histTileOK = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev hist_ok_p18 : allRange 9 512 12664 histTileOK = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev hist_ok_p19 : allRange 9 512 13176 histTileOK = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev hist_ok_p20 : allRange 9 512 13688 histTileOK = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev hist_ok_p21 : allRange 9 512 14200 histTileOK = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev hist_ok_p22 : allRange 9 512 14712 histTileOK = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev hist_ok_p23 : allRange 9 512 15224 histTileOK = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev hist_ok_p24 : allRange 9 512 15736 histTileOK = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev hist_ok_p25 : allRange 9 512 16248 histTileOK = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev hist_ok_p26 : allRange 9 512 16760 histTileOK = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev hist_ok_p27 : allRange 9 512 17272 histTileOK = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev hist_ok_p28 : allRange 9 512 17784 histTileOK = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev hist_ok_p29 : allRange 9 512 18296 histTileOK = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev hist_ok_p30 : allRange 9 512 18808 histTileOK = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev hist_ok_p31 : allRange 9 512 19320 histTileOK = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev hist_ok_p32 : allRange 9 1 19832 histTileOK = true := by decide +kernel
private theorem hist_ok (i : ℕ) (hi : i < tEnd - tLo + 1) : histTileOK (tLo + i) = true := by
  dsimp only [tLo, tEnd] at hi ⊢
  by_cases h_0_33 : i < 8192
  ·
    by_cases h_0_16 : i < 4096
    ·
      by_cases h_0_8 : i < 2048
      ·
        by_cases h_0_4 : i < 1024
        ·
          by_cases h_0_2 : i < 512
          ·
            have h := (allRange_eq 9 512 3448 histTileOK (by decide)).mp hist_ok_p0 (i - 0) (by omega)
            rwa [show 3448 + (i - 0) = 3448 + i by omega] at h
          ·
            have h := (allRange_eq 9 512 3960 histTileOK (by decide)).mp hist_ok_p1 (i - 512) (by omega)
            rwa [show 3960 + (i - 512) = 3448 + i by omega] at h
        ·
          by_cases h_2_4 : i < 1536
          ·
            have h := (allRange_eq 9 512 4472 histTileOK (by decide)).mp hist_ok_p2 (i - 1024) (by omega)
            rwa [show 4472 + (i - 1024) = 3448 + i by omega] at h
          ·
            have h := (allRange_eq 9 512 4984 histTileOK (by decide)).mp hist_ok_p3 (i - 1536) (by omega)
            rwa [show 4984 + (i - 1536) = 3448 + i by omega] at h
      ·
        by_cases h_4_8 : i < 3072
        ·
          by_cases h_4_6 : i < 2560
          ·
            have h := (allRange_eq 9 512 5496 histTileOK (by decide)).mp hist_ok_p4 (i - 2048) (by omega)
            rwa [show 5496 + (i - 2048) = 3448 + i by omega] at h
          ·
            have h := (allRange_eq 9 512 6008 histTileOK (by decide)).mp hist_ok_p5 (i - 2560) (by omega)
            rwa [show 6008 + (i - 2560) = 3448 + i by omega] at h
        ·
          by_cases h_6_8 : i < 3584
          ·
            have h := (allRange_eq 9 512 6520 histTileOK (by decide)).mp hist_ok_p6 (i - 3072) (by omega)
            rwa [show 6520 + (i - 3072) = 3448 + i by omega] at h
          ·
            have h := (allRange_eq 9 512 7032 histTileOK (by decide)).mp hist_ok_p7 (i - 3584) (by omega)
            rwa [show 7032 + (i - 3584) = 3448 + i by omega] at h
    ·
      by_cases h_8_16 : i < 6144
      ·
        by_cases h_8_12 : i < 5120
        ·
          by_cases h_8_10 : i < 4608
          ·
            have h := (allRange_eq 9 512 7544 histTileOK (by decide)).mp hist_ok_p8 (i - 4096) (by omega)
            rwa [show 7544 + (i - 4096) = 3448 + i by omega] at h
          ·
            have h := (allRange_eq 9 512 8056 histTileOK (by decide)).mp hist_ok_p9 (i - 4608) (by omega)
            rwa [show 8056 + (i - 4608) = 3448 + i by omega] at h
        ·
          by_cases h_10_12 : i < 5632
          ·
            have h := (allRange_eq 9 512 8568 histTileOK (by decide)).mp hist_ok_p10 (i - 5120) (by omega)
            rwa [show 8568 + (i - 5120) = 3448 + i by omega] at h
          ·
            have h := (allRange_eq 9 512 9080 histTileOK (by decide)).mp hist_ok_p11 (i - 5632) (by omega)
            rwa [show 9080 + (i - 5632) = 3448 + i by omega] at h
      ·
        by_cases h_12_16 : i < 7168
        ·
          by_cases h_12_14 : i < 6656
          ·
            have h := (allRange_eq 9 512 9592 histTileOK (by decide)).mp hist_ok_p12 (i - 6144) (by omega)
            rwa [show 9592 + (i - 6144) = 3448 + i by omega] at h
          ·
            have h := (allRange_eq 9 512 10104 histTileOK (by decide)).mp hist_ok_p13 (i - 6656) (by omega)
            rwa [show 10104 + (i - 6656) = 3448 + i by omega] at h
        ·
          by_cases h_14_16 : i < 7680
          ·
            have h := (allRange_eq 9 512 10616 histTileOK (by decide)).mp hist_ok_p14 (i - 7168) (by omega)
            rwa [show 10616 + (i - 7168) = 3448 + i by omega] at h
          ·
            have h := (allRange_eq 9 512 11128 histTileOK (by decide)).mp hist_ok_p15 (i - 7680) (by omega)
            rwa [show 11128 + (i - 7680) = 3448 + i by omega] at h
  ·
    by_cases h_16_33 : i < 12288
    ·
      by_cases h_16_24 : i < 10240
      ·
        by_cases h_16_20 : i < 9216
        ·
          by_cases h_16_18 : i < 8704
          ·
            have h := (allRange_eq 9 512 11640 histTileOK (by decide)).mp hist_ok_p16 (i - 8192) (by omega)
            rwa [show 11640 + (i - 8192) = 3448 + i by omega] at h
          ·
            have h := (allRange_eq 9 512 12152 histTileOK (by decide)).mp hist_ok_p17 (i - 8704) (by omega)
            rwa [show 12152 + (i - 8704) = 3448 + i by omega] at h
        ·
          by_cases h_18_20 : i < 9728
          ·
            have h := (allRange_eq 9 512 12664 histTileOK (by decide)).mp hist_ok_p18 (i - 9216) (by omega)
            rwa [show 12664 + (i - 9216) = 3448 + i by omega] at h
          ·
            have h := (allRange_eq 9 512 13176 histTileOK (by decide)).mp hist_ok_p19 (i - 9728) (by omega)
            rwa [show 13176 + (i - 9728) = 3448 + i by omega] at h
      ·
        by_cases h_20_24 : i < 11264
        ·
          by_cases h_20_22 : i < 10752
          ·
            have h := (allRange_eq 9 512 13688 histTileOK (by decide)).mp hist_ok_p20 (i - 10240) (by omega)
            rwa [show 13688 + (i - 10240) = 3448 + i by omega] at h
          ·
            have h := (allRange_eq 9 512 14200 histTileOK (by decide)).mp hist_ok_p21 (i - 10752) (by omega)
            rwa [show 14200 + (i - 10752) = 3448 + i by omega] at h
        ·
          by_cases h_22_24 : i < 11776
          ·
            have h := (allRange_eq 9 512 14712 histTileOK (by decide)).mp hist_ok_p22 (i - 11264) (by omega)
            rwa [show 14712 + (i - 11264) = 3448 + i by omega] at h
          ·
            have h := (allRange_eq 9 512 15224 histTileOK (by decide)).mp hist_ok_p23 (i - 11776) (by omega)
            rwa [show 15224 + (i - 11776) = 3448 + i by omega] at h
    ·
      by_cases h_24_33 : i < 14336
      ·
        by_cases h_24_28 : i < 13312
        ·
          by_cases h_24_26 : i < 12800
          ·
            have h := (allRange_eq 9 512 15736 histTileOK (by decide)).mp hist_ok_p24 (i - 12288) (by omega)
            rwa [show 15736 + (i - 12288) = 3448 + i by omega] at h
          ·
            have h := (allRange_eq 9 512 16248 histTileOK (by decide)).mp hist_ok_p25 (i - 12800) (by omega)
            rwa [show 16248 + (i - 12800) = 3448 + i by omega] at h
        ·
          by_cases h_26_28 : i < 13824
          ·
            have h := (allRange_eq 9 512 16760 histTileOK (by decide)).mp hist_ok_p26 (i - 13312) (by omega)
            rwa [show 16760 + (i - 13312) = 3448 + i by omega] at h
          ·
            have h := (allRange_eq 9 512 17272 histTileOK (by decide)).mp hist_ok_p27 (i - 13824) (by omega)
            rwa [show 17272 + (i - 13824) = 3448 + i by omega] at h
      ·
        by_cases h_28_33 : i < 15360
        ·
          by_cases h_28_30 : i < 14848
          ·
            have h := (allRange_eq 9 512 17784 histTileOK (by decide)).mp hist_ok_p28 (i - 14336) (by omega)
            rwa [show 17784 + (i - 14336) = 3448 + i by omega] at h
          ·
            have h := (allRange_eq 9 512 18296 histTileOK (by decide)).mp hist_ok_p29 (i - 14848) (by omega)
            rwa [show 18296 + (i - 14848) = 3448 + i by omega] at h
        ·
          by_cases h_30_33 : i < 15872
          ·
            have h := (allRange_eq 9 512 18808 histTileOK (by decide)).mp hist_ok_p30 (i - 15360) (by omega)
            rwa [show 18808 + (i - 15360) = 3448 + i by omega] at h
          ·
            by_cases h_31_33 : i < 16384
            ·
              have h := (allRange_eq 9 512 19320 histTileOK (by decide)).mp hist_ok_p31 (i - 15872) (by omega)
              rwa [show 19320 + (i - 15872) = 3448 + i by omega] at h
            ·
              have h := (allRange_eq 9 1 19832 histTileOK (by decide)).mp hist_ok_p32 (i - 16384) (by omega)
              rwa [show 19832 + (i - 16384) = 3448 + i by omega] at h

private theorem ceilProd_lt_half32 {a b : ℕ} (ha : a < 2 ^ 141) (hb : b < 2 ^ 113) :
    ceilProd a b < 2 ^ 31 := by
  have h1 : a * b < 2 ^ (141 + 113) := by rw [pow_add]; exact Nat.mul_lt_mul'' ha hb
  have h2 : a * b + (2 ^ 224 - 1) < 2 ^ (141 + 113 + 1) :=
    calc a * b + (2 ^ 224 - 1)
        < 2 ^ (141 + 113) + 2 ^ 224 := Nat.add_lt_add_of_lt_of_le h1 (Nat.sub_le _ _)
      _ ≤ 2 ^ (141 + 113) + 2 ^ (141 + 113) := Nat.add_le_add_left (two_pow_le_of_le (by decide)) _
      _ = 2 ^ (141 + 113 + 1) := by rw [← two_mul, ← pow_succ']
  unfold ceilProd K2; rw [Nat.shiftRight_eq_div_pow]
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 224)).mpr
  rw [← pow_add]; exact h2.trans_le (two_pow_le_of_le (by decide))

private theorem ceilProd_lt_half {a b : ℕ} (ha : a < 2 ^ 158) (hb : b < 2 ^ 113) :
    ceilProd a b < A27ACompare.half := by
  have h1 : a * b < 2 ^ (158 + 113) := by rw [pow_add]; exact Nat.mul_lt_mul'' ha hb
  have h2 : a * b + (2 ^ 224 - 1) < 2 ^ (158 + 113 + 1) :=
    calc a * b + (2 ^ 224 - 1)
        < 2 ^ (158 + 113) + 2 ^ 224 := Nat.add_lt_add_of_lt_of_le h1 (Nat.sub_le _ _)
      _ ≤ 2 ^ (158 + 113) + 2 ^ (158 + 113) := Nat.add_le_add_left (two_pow_le_of_le (by decide)) _
      _ = 2 ^ (158 + 113 + 1) := by rw [← two_mul, ← pow_succ']
  unfold ceilProd K2; rw [Nat.shiftRight_eq_div_pow]
  change _ < 2 ^ 95
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 224)).mpr
  rw [← pow_add]; exact h2.trans_le (two_pow_le_of_le (by decide))

theorem histTile_spec {t : ℕ} (ht1 : tLo ≤ t) (ht2 : t ≤ tEnd) :
    (anchor t).1 < 2 ^ 141 ∧ (anchor t).2 < 2 ^ 141 ∧
    (∀ i < 256, ceilProd (anchor t).1 (table0 i).1 = ceilProd (anchor t).2 (table0 i).2) ∧
    (∀ i < 256, 2 ≤ edge (256 * t + i) ∧ edge (256 * t + i) ≤ 2 ^ 30) ∧
    (∀ i < 256, clipEdge (256 * t + i) ≤ clipEdge (256 * t + i + 1) ∧
      clipEdge (256 * t + i + 1) - clipEdge (256 * t + i) ≤ maxGap) := by
  have hok := hist_ok (t - tLo) (by dsimp only [tLo, tEnd] at ht1 ht2 ⊢; omega)
  rw [show tLo + (t - tLo) = t by dsimp only [tLo] at ht1 ⊢; omega] at hok
  unfold histTileOK at hok
  simp only [bindN_eq, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hok
  obtain ⟨ha1, ha2, hlo_hi_b, hge2, hle30, hmono, hgap⟩ := hok
  have hlo_hi := Nat.eq_of_beq_eq_true hlo_hi_b
  have hlo_eq : boundsWord32Fast lower288 (anchor t).1 = packed 32 256 (fun i => ceilProd (anchor t).1 (table0 i).1) := by
    rw [boundsWord32Fast_eq, lower288_eq]
    exact boundsWord32_eq (ha1.trans (two_pow_lt_of_lt (by decide))) (fun i hi => (t0_lt hi).1)
  have hhi_eq : boundsWord32Fast upper288 (anchor t).2 = packed 32 256 (fun i => ceilProd (anchor t).2 (table0 i).2) := by
    rw [boundsWord32Fast_eq, upper288_eq]
    exact boundsWord32_eq (ha2.trans (two_pow_lt_of_lt (by decide))) (fun i hi => (t0_lt hi).2)
  have hedge_f : ∀ i < 256, ceilProd (anchor t).1 (table0 i).1 = edge (256 * t + i) := fun i hi => by
    unfold edge; rw [show (256 * t + i) / 256 = t by omega, show (256 * t + i) % 256 = i by omega]
  have hlo_lt : ∀ i < 256, ceilProd (anchor t).1 (table0 i).1 < 2 ^ 31 := fun i hi =>
    ceilProd_lt_half32 ha1 (t0_lt hi).1
  have hlo_eq2 : boundsWord32Fast lower288 (anchor t).1 = packed 32 256 (fun i => edge (256 * t + i)) := by
    rw [hlo_eq]; exact same_pack hedge_f
  have hexact : ∀ i < 256, ceilProd (anchor t).1 (table0 i).1 = ceilProd (anchor t).2 (table0 i).2 := by
    intro i hi
    rw [hlo_eq, hhi_eq] at hlo_hi
    have hf1 : Fits 32 256 (fun j => ceilProd (anchor t).1 (table0 j).1) := fun j hj => (hlo_lt j hj).trans (by decide)
    have hf2 : Fits 32 256 (fun j => ceilProd (anchor t).2 (table0 j).2) := fun j hj => (ceilProd_lt_half32 ha2 (t0_lt hj).2).trans (by decide)
    have hL := congrArg (lane 32 i) hlo_hi
    rw [lane_word 32 256 _ hf1 hi, lane_word 32 256 _ hf2 hi] at hL; exact hL
  have hge_le : ∀ i < 256, 2 ≤ edge (256 * t + i) ∧ edge (256 * t + i) ≤ 2 ^ 30 := by
    rw [hlo_eq2, lo2p.2, constant_eq 32 256 2 (by decide)] at hge2
    rw [hlo_eq2, hi30p.2, constant_eq 32 256 (2 ^ 30) (by decide)] at hle30
    intro i hi
    have hlt : ∀ j < 256, edge (256 * t + j) < 2 ^ 31 := fun j hj => by rw [← hedge_f j hj]; exact hlo_lt j hj
    exact ⟨of_allLe32Fast (fun _ _ => (by decide : 2 < 2 ^ 31)) hlt hge2 hi,
           of_allLe32Fast hlt (fun _ _ => (by decide : 2 ^ 30 < 2 ^ 31)) hle30 hi⟩
  have hc_eq : clipB32Fast (boundsWord32Fast lower288 (anchor t).1) = packed 32 256 (fun i => clipEdge (256 * t + i)) := by
    rw [clipB32Fast_eq, hlo_eq2]
    exact clipB32_eq (by decide : B0 < 2 ^ 30) (fun i => edge (256 * t + i))
      (fun i hi => (hge_le i hi).2) (fun i hi => by have := (hge_le i hi).1; omega)
  have hcfit : Fits 32 256 (fun i => clipEdge (256 * t + i)) := fun i _ =>
    (min_le_left B0 _).trans_lt (by decide : B0 < 2 ^ 32)
  have hcN_eq : Nat.add (Nat.shiftRight (packed 32 256 (fun i => clipEdge (256 * t + i))) 32)
      (Nat.shiftLeft (clipEdge (Nat.mul 256 (Nat.add t 1))) (32 * 255)) =
      packed 32 256 (fun i => clipEdge (256 * t + i + 1)) := by
    have htail := packed_tail_32 (by decide : 1 ≤ 256) (fun i => clipEdge (256 * t + i)) hcfit
    have hsp := packed_split 32 255 1 (fun i => clipEdge (256 * t + i + 1))
    have hlast : packed 32 1 (fun i => clipEdge (256 * t + (255 + i) + 1)) = clipEdge (256 * (t + 1)) := by
      simp only [packed, A27AWords.word, Finset.sum_range_one, pow_zero, mul_one]
      exact congrArg clipEdge (by omega)
    have hfirst : packed 32 255 (fun i => clipEdge (256 * t + (i + 1))) =
        packed 32 255 (fun i => clipEdge (256 * t + i + 1)) :=
      same_pack fun i _ => congrArg clipEdge (by omega)
    change (packed 32 256 (fun i => clipEdge (256 * t + i)) >>> 32) +
      (clipEdge (256 * (t + 1)) <<< (32 * 255)) = _
    rw [htail, shiftLeft_mul_eq, hsp, hlast, hfirst]
  have hc_add : Nat.add (packed 32 256 (fun i => clipEdge (256 * t + i))) gap32p.1 =
      packed 32 256 (fun i => clipEdge (256 * t + i) + maxGap) := by
    rw [gap32p.2]
    change packed 32 256 _ + ones 32 256 * maxGap = _
    rw [constant_eq 32 256 maxGap (by decide), pack_add]
  rw [hc_eq, hcN_eq] at hmono hgap
  rw [hc_add] at hgap
  have hmg : ∀ i < 256, clipEdge (256 * t + i) ≤ clipEdge (256 * t + i + 1) ∧
      clipEdge (256 * t + i + 1) - clipEdge (256 * t + i) ≤ maxGap := by
    intro i hi
    have h1 := of_allLe32Fast (fun j _ => (min_le_left B0 _).trans_lt (by decide : B0 < 2 ^ 31))
      (fun j _ => (min_le_left B0 _).trans_lt (by decide : B0 < 2 ^ 31)) hmono hi
    have h2 : clipEdge (256 * t + i + 1) ≤ clipEdge (256 * t + i) + maxGap :=
      of_allLe32Fast (fun j _ => (min_le_left B0 _).trans_lt (by decide : B0 < 2 ^ 31))
        (fun j _ => by
          have hm : clipEdge (256 * t + j) ≤ B0 := min_le_left _ _
          dsimp only [B0, maxGap] at hm ⊢; omega) hgap hi
    exact ⟨h1, by omega⟩
  exact ⟨ha1, ha2, hexact, hge_le, hmg⟩

theorem hist_cutoff {j m : ℕ} (hj1 : 256 * tLo ≤ j) (hj2 : j < 256 * (tEnd + 1)) (hm : 0 < m) :
    edge j ≤ m ↔ j ≤ logBin m := by
  have ht1 : tLo ≤ j / 256 := by dsimp only [tLo] at hj1 ⊢; omega
  have ht2 : j / 256 ≤ tEnd := by dsimp only [tEnd] at hj2 ⊢; omega
  have hsp := histTile_spec ht1 ht2
  have hex := hsp.2.2.1 (j % 256) (Nat.mod_lt j (by decide))
  have hcovA := anchor_covers (t := j / 256) (by dsimp only [tEnd, span2] at ht2 ⊢; omega)
  have hcovB := table0_covers (Nat.mod_lt j (by decide))
  have hp := prod_cutoff (R := R) (i := 256 * (j / 256)) (j := j % 256) (by decide) hcovA hcovB hex hm
  rw [Nat.div_add_mod] at hp; exact hp.symm

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem origin_le_logBin_29 : origin ≤ logBin 29 :=
  (hist_cutoff (j := origin) (m := 29) (by decide) (by decide) (by decide)).mp (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem logBin_B0 : logBin B0 = topBin := by
  have h1 := (hist_cutoff (j := topBin) (m := B0) (by decide) (by decide) (by decide)).mp (by decide +kernel)
  have h2 : ¬ topBin + 1 ≤ logBin B0 := fun h =>
    (by decide +kernel : ¬ edge (topBin + 1) ≤ B0)
      ((hist_cutoff (j := topBin + 1) (m := B0) (by decide) (by decide) (by decide)).mpr h)
  omega

private theorem logBin_mono {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : logBin a ≤ logBin b := by
  unfold logBin; apply Nat.floor_mono
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr hab)) (by norm_num)

theorem atom_ge_origin (a : A27AAtomTuples.Atom B0) : origin ≤ logBin (A27AAtomTuples.value a) :=
  origin_le_logBin_29.trans (logBin_mono (by decide) (A27ACountPoly.atom_ge_29 a))

theorem atom_le_topBin (a : A27AAtomTuples.Atom B0) : logBin (A27AAtomTuples.value a) ≤ topBin := by
  rw [← logBin_B0]
  exact logBin_mono (A27AAtomTuples.value_pos a) (A27ACountPoly.atom_le a)

/-! ### Node grid verification -/

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c96m0p : { x : ℕ // x = mask 576 128 96 } := by refine ⟨?v, haveI _x : ?v = mask 576 128 96 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c96m1p : { x : ℕ // x = mask 1152 64 192 } := by refine ⟨?v, haveI _x : ?v = mask 1152 64 192 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c96m2p : { x : ℕ // x = mask 2304 32 384 } := by refine ⟨?v, haveI _x : ?v = mask 2304 32 384 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c96m3p : { x : ℕ // x = mask 4608 16 768 } := by refine ⟨?v, haveI _x : ?v = mask 4608 16 768 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c96m4p : { x : ℕ // x = mask 9216 8 1536 } := by refine ⟨?v, haveI _x : ?v = mask 9216 8 1536 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c96m5p : { x : ℕ // x = mask 18432 4 3072 } := by refine ⟨?v, haveI _x : ?v = mask 18432 4 3072 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c96m6p : { x : ℕ // x = mask 36864 2 6144 } := by refine ⟨?v, haveI _x : ?v = mask 36864 2 6144 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def c96m7p : { x : ℕ // x = mask 73728 1 12288 } := by refine ⟨?v, haveI _x : ?v = mask 73728 1 12288 := (by conv => rhs; whnf); ?_⟩; decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def o96p : { x : ℕ // x = ones 96 256 } := by refine ⟨?v, haveI _x : ?v = ones 96 256 := (by conv => rhs; whnf); ?_⟩; decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def h96p : { x : ℕ // x = ones 96 256 * A27ACompare.half } := by refine ⟨?v, haveI _x : ?v = ones 96 256 * A27ACompare.half := (by conv => rhs; whnf); ?_⟩; decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def hi48p : { x : ℕ // x = ones 96 256 * 2 ^ 48 } := by refine ⟨?v, haveI _x : ?v = ones 96 256 * 2 ^ 48 := (by conv => rhs; whnf); ?_⟩; decide +kernel

private noncomputable def boundsWord96Fast (w288 s : ℕ) : ℕ :=
  bindN (packedEndsFast w288 s) fun x =>
  bindN (cStepFast c96m0p.1 288 96 x) fun x =>
  bindN (cStepFast c96m1p.1 576 192 x) fun x =>
  bindN (cStepFast c96m2p.1 1152 384 x) fun x =>
  bindN (cStepFast c96m3p.1 2304 768 x) fun x =>
  bindN (cStepFast c96m4p.1 4608 1536 x) fun x =>
  bindN (cStepFast c96m5p.1 9216 3072 x) fun x =>
  bindN (cStepFast c96m6p.1 18432 6144 x) fun x =>
  cStepFast c96m7p.1 36864 12288 x

private theorem boundsWord96Fast_eq (w288 s : ℕ) : boundsWord96Fast w288 s = boundsWord w288 s := by
  unfold boundsWord96Fast boundsWord
  simp only [bindN_eq, packedEndsFast_eq, cStepFast_eq 288 96 128 _ c96m0p.1 c96m0p.2, cStepFast_eq 576 192 64 _ c96m1p.1 c96m1p.2, cStepFast_eq 1152 384 32 _ c96m2p.1 c96m2p.2, cStepFast_eq 2304 768 16 _ c96m3p.1 c96m3p.2, cStepFast_eq 4608 1536 8 _ c96m4p.1 c96m4p.2, cStepFast_eq 9216 3072 4 _ c96m5p.1 c96m5p.2, cStepFast_eq 18432 6144 2 _ c96m6p.1 c96m6p.2, cStepFast_eq 36864 12288 1 _ c96m7p.1 c96m7p.2]
  simp only [compact, bindN_eq]; rfl

private noncomputable def allLe96Fast (a b : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight (Nat.sub (Nat.add h96p.1 b) a) 95) o96p.1) o96p.1

private theorem allLe96Fast_eq (a b : ℕ) : allLe96Fast a b = allLe 256 a b := by
  unfold allLe96Fast allLe; rw [bindN_eq, h96p.2, o96p.2]; rfl

private noncomputable def nodeTileOK (t : ℕ) : Bool :=
  let a := anchor t
  decide (a.1 < 2 ^ 158 ∧ a.2 < 2 ^ 158) &&
  bindN (boundsWord96Fast lower288 a.1) fun lo =>
  Nat.beq lo (boundsWord96Fast upper288 a.2) &&
  allLe96Fast lo hi48p.1 &&
  bindN (Nat.add (Nat.shiftRight lo 96) (Nat.shiftLeft (edge (Nat.mul 256 (Nat.add t 1))) (96 * 255))) fun loN =>
  allLe96Fast (Nat.add lo o96p.1) loN

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev node_ok_p0 : allRange 9 512 23578 nodeTileOK = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev node_ok_p1 : allRange 9 512 24090 nodeTileOK = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev node_ok_p2 : allRange 9 512 24602 nodeTileOK = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev node_ok_p3 : allRange 9 512 25114 nodeTileOK = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private abbrev node_ok_p4 : allRange 9 311 25626 nodeTileOK = true := by decide +kernel
private theorem node_ok (i : ℕ) (hi : i < tNodeHi - tNodeLo + 1) : nodeTileOK (tNodeLo + i) = true := by
  dsimp only [tNodeLo, tNodeHi] at hi ⊢
  by_cases h_0_5 : i < 1024
  ·
    by_cases h_0_2 : i < 512
    ·
      have h := (allRange_eq 9 512 23578 nodeTileOK (by decide)).mp node_ok_p0 (i - 0) (by omega)
      rwa [show 23578 + (i - 0) = 23578 + i by omega] at h
    ·
      have h := (allRange_eq 9 512 24090 nodeTileOK (by decide)).mp node_ok_p1 (i - 512) (by omega)
      rwa [show 24090 + (i - 512) = 23578 + i by omega] at h
  ·
    by_cases h_2_5 : i < 1536
    ·
      have h := (allRange_eq 9 512 24602 nodeTileOK (by decide)).mp node_ok_p2 (i - 1024) (by omega)
      rwa [show 24602 + (i - 1024) = 23578 + i by omega] at h
    ·
      by_cases h_3_5 : i < 2048
      ·
        have h := (allRange_eq 9 512 25114 nodeTileOK (by decide)).mp node_ok_p3 (i - 1536) (by omega)
        rwa [show 25114 + (i - 1536) = 23578 + i by omega] at h
      ·
        have h := (allRange_eq 9 311 25626 nodeTileOK (by decide)).mp node_ok_p4 (i - 2048) (by omega)
        rwa [show 25626 + (i - 2048) = 23578 + i by omega] at h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem nodeTile_spec {t : ℕ} (ht1 : tNodeLo ≤ t) (ht2 : t ≤ tNodeHi) :
    (∀ i < 256, ceilProd (anchor t).1 (table0 i).1 = ceilProd (anchor t).2 (table0 i).2) ∧
    (∀ i < 256, edge (256 * t + i) < edge (256 * t + i + 1)) := by
  have hok := node_ok (t - tNodeLo) (by dsimp only [tNodeLo, tNodeHi] at ht1 ht2 ⊢; omega)
  rw [show tNodeLo + (t - tNodeLo) = t by dsimp only [tNodeLo] at ht1 ⊢; omega] at hok
  unfold nodeTileOK at hok
  simp only [bindN_eq, Bool.and_eq_true, decide_eq_true_eq, boundsWord96Fast_eq, allLe96Fast_eq, hi48p.2, o96p.2, and_assoc] at hok
  obtain ⟨ha1, ha2, hlo_hi_b, hle48, hinc⟩ := hok
  have hlo_hi := Nat.eq_of_beq_eq_true hlo_hi_b
  have hlo_eq : boundsWord lower288 (anchor t).1 = packed 96 256 (fun i => ceilProd (anchor t).1 (table0 i).1) := by
    rw [lower288_eq]; exact boundsWord_eq ha1 (fun i hi => (t0_lt hi).1)
  have hhi_eq : boundsWord upper288 (anchor t).2 = packed 96 256 (fun i => ceilProd (anchor t).2 (table0 i).2) := by
    rw [upper288_eq]; exact boundsWord_eq ha2 (fun i hi => (t0_lt hi).2)
  have hedge_f : ∀ i < 256, ceilProd (anchor t).1 (table0 i).1 = edge (256 * t + i) := fun i hi => by
    unfold edge; rw [show (256 * t + i) / 256 = t by omega, show (256 * t + i) % 256 = i by omega]
  have hlo_lt : ∀ i < 256, ceilProd (anchor t).1 (table0 i).1 < A27ACompare.half := fun i hi =>
    ceilProd_lt_half ha1 (t0_lt hi).1
  have hlo_eq2 : boundsWord lower288 (anchor t).1 = packed 96 256 (fun i => edge (256 * t + i)) := by
    rw [hlo_eq]; exact same_pack hedge_f
  have hexact : ∀ i < 256, ceilProd (anchor t).1 (table0 i).1 = ceilProd (anchor t).2 (table0 i).2 := by
    intro i hi
    rw [hlo_eq, hhi_eq] at hlo_hi
    have hf1 : Fits 96 256 (fun j => ceilProd (anchor t).1 (table0 j).1) := fun j hj => (hlo_lt j hj).trans (by decide)
    have hf2 : Fits 96 256 (fun j => ceilProd (anchor t).2 (table0 j).2) := fun j hj =>
      (ceilProd_lt_half ha2 (t0_lt hj).2).trans (by decide)
    have hL := congrArg (lane 96 i) hlo_hi
    rw [lane_word 96 256 _ hf1 hi, lane_word 96 256 _ hf2 hi] at hL; exact hL
  have hle : ∀ i < 256, edge (256 * t + i) ≤ 2 ^ 48 := by
    rw [hlo_eq2, constant_eq 96 256 (2 ^ 48) (by decide)] at hle48
    intro i hi
    exact of_allLe (fun j hj => by rw [← hedge_f j hj]; exact hlo_lt j hj)
      (fun _ _ => (by decide : 2 ^ 48 < A27ACompare.half)) hle48 hi
  have hfit96 : Fits 96 256 (fun i => edge (256 * t + i)) := fun i hi => (hle i hi).trans_lt (by decide)
  have hnxt : edge (256 * (t + 1)) < A27ACompare.half := by
    have ha' : (anchor (t + 1)).1 < 2 ^ 158 := by
      by_cases hlast : t < tNodeHi
      · have hok' := node_ok (t + 1 - tNodeLo) (by dsimp only [tNodeLo, tNodeHi] at ht1 hlast ⊢; omega)
        rw [show tNodeLo + (t + 1 - tNodeLo) = t + 1 by dsimp only [tNodeLo] at ht1 ⊢; omega] at hok'
        unfold nodeTileOK at hok'
        simp only [bindN_eq, Bool.and_eq_true, decide_eq_true_eq] at hok'
        exact hok'.1.1
      · have heq : t + 1 = tNodeHi + 1 := by omega
        rw [heq]; decide +kernel
    unfold edge
    rw [show 256 * (t + 1) / 256 = t + 1 by omega, show 256 * (t + 1) % 256 = 0 by omega]
    exact ceilProd_lt_half ha' (t0_lt (by decide : 0 < 256)).1
  have hloN_eq : Nat.add (Nat.shiftRight (packed 96 256 (fun i => edge (256 * t + i))) 96)
      (Nat.shiftLeft (edge (Nat.mul 256 (Nat.add t 1))) (96 * 255)) =
      packed 96 256 (fun i => edge (256 * t + i + 1)) := by
    have htail := packed_tail_96 (by decide : 1 ≤ 256) (fun i => edge (256 * t + i)) hfit96
    have hsp := packed_split 96 255 1 (fun i => edge (256 * t + i + 1))
    have hlast : packed 96 1 (fun i => edge (256 * t + (255 + i) + 1)) = edge (256 * (t + 1)) := by
      simp only [packed, A27AWords.word, Finset.sum_range_one, pow_zero, mul_one]
      exact congrArg edge (by omega)
    have hfirst : packed 96 255 (fun i => edge (256 * t + (i + 1))) =
        packed 96 255 (fun i => edge (256 * t + i + 1)) :=
      same_pack fun i _ => congrArg edge (by omega)
    change (packed 96 256 (fun i => edge (256 * t + i)) >>> 96) + (edge (256 * (t + 1)) <<< (96 * 255)) = _
    rw [htail, shiftLeft_mul_eq, hsp, hlast, hfirst]
  have hlo1_eq : Nat.add (packed 96 256 (fun i => edge (256 * t + i))) (ones 96 256) =
      packed 96 256 (fun i => edge (256 * t + i) + 1) := by
    change packed 96 256 _ + ones 96 256 = _
    rw [ones_eq 96 256 (by decide), pack_add]
  rw [hlo_eq2, hloN_eq, hlo1_eq] at hinc
  refine ⟨hexact, fun i hi => ?_⟩
  have h1 := of_allLe
    (fun j hj => by have := hle j hj; change _ < 2 ^ 95; omega)
    (fun j hj => by
      by_cases hj255 : j < 255
      · exact (hle (j + 1) (by omega)).trans_lt (by decide : 2 ^ 48 < A27ACompare.half)
      · have heq : 256 * t + j + 1 = 256 * (t + 1) := by omega
        rw [heq]; exact hnxt)
    hinc hi
  omega

private theorem node_edge_strict {j : ℕ} (hj1 : 256 * tNodeLo ≤ j) (hj2 : j < 256 * (tNodeHi + 1)) :
    edge j < edge (j + 1) := by
  have h := (nodeTile_spec (t := j / 256) (by dsimp only [tNodeLo] at hj1 ⊢; omega) (by dsimp only [tNodeHi] at hj2 ⊢; omega)).2 (j % 256) (Nat.mod_lt j (by decide))
  simpa only [Nat.div_add_mod] using h

private theorem node_edge_mono {a b : ℕ} (ha : 256 * tNodeLo ≤ a) (hab : a ≤ b) (hb : b ≤ 256 * (tNodeHi + 1)) :
    edge a ≤ edge b := by
  induction b with
  | zero => have : a = 0 := (by omega); subst this; exact le_rfl
  | succ b ih =>
    by_cases h : a ≤ b
    · exact (ih h (by omega)).trans (node_edge_strict (by omega) (by omega)).le
    · have : a = b + 1 := (by omega); subst this; exact le_rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem nodeX_0_le : nodeX 0 ≤ 10 ^ 10 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem nodeX_last_ge : 10 ^ 11 ≤ nodeX (nodes - 1) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem nodeX_0_ge_3 : 3 ≤ nodeX 0 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem nodeX_last_lt_29_8 : nodeX (nodes - 1) < 29 ^ 8 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem nodeX_last_div_B0 : nodeX (nodes - 1) / B0 ≤ 405 := by decide +kernel

theorem nodeX_mono {a b : ℕ} (hab : a ≤ b) (hb : b < nodes) : nodeX a ≤ nodeX b := by
  dsimp only [nodeX]
  exact node_edge_mono (by dsimp only [tNodeLo, start]; omega) (by omega) (by dsimp only [tNodeHi, start, nodes] at hb ⊢; omega)

theorem nodeX_ge_3 {k : ℕ} (hk : k < nodes) : 3 ≤ nodeX k :=
  nodeX_0_ge_3.trans (nodeX_mono (Nat.zero_le k) hk)

theorem nodeX_lt_29_8 {k : ℕ} (hk : k < nodes) : nodeX k < 29 ^ 8 :=
  (nodeX_mono (by omega : k ≤ nodes - 1) (by decide)).trans_lt nodeX_last_lt_29_8

theorem nodeX_div_B0_le {k : ℕ} (hk : k < nodes) : nodeX k / B0 ≤ 405 :=
  (Nat.div_le_div_right (nodeX_mono (by omega : k ≤ nodes - 1) (by decide))).trans nodeX_last_div_B0

theorem logBin_nodeX {k : ℕ} (hk : k < nodes) : logBin (nodeX k) = 4 * (start + k) := by
  have hpos : 0 < nodeX k := by have := nodeX_ge_3 hk; omega
  have hcut (j : ℕ) (hj1 : 256 * tNodeLo ≤ j) (hj2 : j < 256 * (tNodeHi + 1)) :
      edge j ≤ nodeX k ↔ j ≤ logBin (nodeX k) := by
    have hex := (nodeTile_spec (t := j / 256) (by dsimp only [tNodeLo] at hj1 ⊢; omega) (by dsimp only [tNodeHi] at hj2 ⊢; omega)).1 (j % 256) (Nat.mod_lt j (by decide))
    have hcovA := anchor_covers (t := j / 256) (by dsimp only [tNodeHi, span2] at hj2 ⊢; omega)
    have hcovB := table0_covers (Nat.mod_lt j (by decide))
    have hp := prod_cutoff (R := R) (i := 256 * (j / 256)) (j := j % 256) (by decide) hcovA hcovB hex hpos
    rw [Nat.div_add_mod] at hp; exact hp.symm
  have h1 := (hcut (4 * (start + k)) (by dsimp only [tNodeLo, start]; omega) (by dsimp only [tNodeHi, start, nodes] at hk ⊢; omega)).mp le_rfl
  have h2 : ¬ 4 * (start + k) + 1 ≤ logBin (nodeX k) := fun h => by
    have hle := (hcut (4 * (start + k) + 1) (by dsimp only [tNodeLo, start]; omega) (by dsimp only [tNodeHi, start, nodes] at hk ⊢; omega)).mpr h
    have hlt := node_edge_strict (j := 4 * (start + k)) (by dsimp only [tNodeLo, start]; omega) (by dsimp only [tNodeHi, start, nodes] at hk ⊢; omega)
    unfold nodeX at hle; omega
  omega

theorem logBin17_nodeX {k : ℕ} (hk : k < nodes) :
    A27AScale17Edges.logBin (nodeX k) = 4 * (start + k) / 2 := by
  rw [A27ARegisters.logBin17_of_18 (by have := nodeX_ge_3 hk; omega), logBin_nodeX hk]

abbrev start1 : ℕ := 6036088
abbrev nodes1 : ℕ := 603611
abbrev deg1 : ℕ := 20

def nodeX1 (k : ℕ) : ℕ := edge (start1 + k)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem nodeX1_0_le : nodeX1 0 ≤ 10 ^ 10 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem nodeX1_last_ge : 10 ^ 11 ≤ nodeX1 (nodes1 - 1) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem nodeX1_0_ge_3 : 3 ≤ nodeX1 0 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem nodeX1_last_lt_29_8 : nodeX1 (nodes1 - 1) < 29 ^ 8 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem nodeX1_last_div_B0 : nodeX1 (nodes1 - 1) / B0 ≤ 405 := by decide +kernel

theorem nodeX1_mono {a b : ℕ} (hab : a ≤ b) (hb : b < nodes1) : nodeX1 a ≤ nodeX1 b := by
  dsimp only [nodeX1]
  exact node_edge_mono (by dsimp only [tNodeLo, start1]; omega) (by omega) (by dsimp only [tNodeHi, start1, nodes1] at hb ⊢; omega)

theorem nodeX1_ge_3 {k : ℕ} (hk : k < nodes1) : 3 ≤ nodeX1 k :=
  nodeX1_0_ge_3.trans (nodeX1_mono (Nat.zero_le k) hk)

theorem nodeX1_lt_29_8 {k : ℕ} (hk : k < nodes1) : nodeX1 k < 29 ^ 8 :=
  (nodeX1_mono (by omega : k ≤ nodes1 - 1) (by decide)).trans_lt nodeX1_last_lt_29_8

theorem nodeX1_div_B0_le {k : ℕ} (hk : k < nodes1) : nodeX1 k / B0 ≤ 405 :=
  (Nat.div_le_div_right (nodeX1_mono (by omega : k ≤ nodes1 - 1) (by decide))).trans nodeX1_last_div_B0

theorem logBin_nodeX1 {k : ℕ} (hk : k < nodes1) : logBin (nodeX1 k) = start1 + k := by
  have hpos : 0 < nodeX1 k := by have := nodeX1_ge_3 hk; omega
  have hcut (j : ℕ) (hj1 : 256 * tNodeLo ≤ j) (hj2 : j < 256 * (tNodeHi + 1)) :
      edge j ≤ nodeX1 k ↔ j ≤ logBin (nodeX1 k) := by
    have hex := (nodeTile_spec (t := j / 256) (by dsimp only [tNodeLo] at hj1 ⊢; omega) (by dsimp only [tNodeHi] at hj2 ⊢; omega)).1 (j % 256) (Nat.mod_lt j (by decide))
    have hcovA := anchor_covers (t := j / 256) (by dsimp only [tNodeHi, span2] at hj2 ⊢; omega)
    have hcovB := table0_covers (Nat.mod_lt j (by decide))
    have hp := prod_cutoff (R := R) (i := 256 * (j / 256)) (j := j % 256) (by decide) hcovA hcovB hex hpos
    rw [Nat.div_add_mod] at hp; exact hp.symm
  have h1 := (hcut (start1 + k) (by dsimp only [tNodeLo, start1]; omega) (by dsimp only [tNodeHi, start1, nodes1] at hk ⊢; omega)).mp le_rfl
  have h2 : ¬ start1 + k + 1 ≤ logBin (nodeX1 k) := fun h => by
    have hle := (hcut (start1 + k + 1) (by dsimp only [tNodeLo, start1]; omega) (by dsimp only [tNodeHi, start1, nodes1] at hk ⊢; omega)).mpr h
    have hlt := node_edge_strict (j := start1 + k) (by dsimp only [tNodeLo, start1]; omega) (by dsimp only [tNodeHi, start1, nodes1] at hk ⊢; omega)
    unfold nodeX1 at hle; omega
  omega

theorem logBin17_nodeX1 {k : ℕ} (hk : k < nodes1) :
    A27AScale17Edges.logBin (nodeX1 k) = (start1 + k) / 2 := by
  rw [A27ARegisters.logBin17_of_18 (by have := nodeX1_ge_3 hk; omega), logBin_nodeX1 hk]

/-! ### Shared sieve, transpose, `BankTree`, and leaf expansion -/

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bigA : { x : ℕ // x = sieved0 [2, 3, 5, 7, 11, 13] (maxSpan + 30030) } := by refine ⟨?v, haveI _x : ?v = sieved0 [2, 3, 5, 7, 11, 13] (maxSpan + 30030) := (by conv => rhs; whnf); ?_⟩; decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def bigB : { x : ℕ // x = sieved0 [17, 19, 23] (maxSpan + 7429) } := by refine ⟨?v, haveI _x : ?v = sieved0 [17, 19, 23] (maxSpan + 7429) := (by conv => rhs; whnf); ?_⟩; decide +kernel

noncomputable def sievedFast (start size : ℕ) : ℕ :=
  Nat.land
    (Nat.land (Nat.shiftRight bigA.1 (Nat.mul 8 (Nat.mod start 30030)))
              (Nat.shiftRight bigB.1 (Nat.mul 8 (Nat.mod start 7429))))
    (Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 size)) 1)

theorem sievedFast_eq' {start size : ℕ} (hsz : size ≤ maxSpan) :
    sievedFast start size = sieved start size :=
  sievedFast_eq bigA.2 bigB.2 hsz

theorem slotVal_of_head (pre suf : List ℕ) (q s sz r : ℕ) (hr : r < q) :
    slotVal (pre ++ q :: suf) s sz (pre.sum + r) = cellCount q s sz r := by
  induction pre with
  | nil => simp [slotVal, hr]
  | cons p pre ih =>
    simp only [List.cons_append, List.sum_cons, slotVal]
    rw [ite_eq_right (by omega : ¬(p + pre.sum + r < p)), show p + pre.sum + r - p = pre.sum + r by omega]
    exact ih

def swaps : List (ℕ × ℕ) := [(16, 3), (17, 4), (18, 5), (19, 6), (20, 7), (21, 8), (22, 9), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (15, 8), (10, 9), (11, 10), (12, 11), (13, 12), (14, 13), (15, 14)]

theorem swaps_valid : ValidL (3 + C + B) swaps := by unfold ValidL; decide
theorem swaps_rho : ∀ i : Fin (3 + C + B), rho swaps i.val = tgt C B i.val := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def rowMask : { x : ℕ // x = Nat.sub (Nat.shiftLeft 1 rowBits) 1 } := by refine ⟨?v, haveI _x : ?v = Nat.sub (Nat.shiftLeft 1 rowBits) 1 := (by conv => rhs; whnf); ?_⟩; decide +kernel

noncomputable def extractRow (r z : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight z (Nat.mul rowBits r)) rowMask.1

theorem extractRow_eq (r z : ℕ) : extractRow r z = lane rowBits r z := by
  unfold extractRow lane; rw [rowMask.2]
  change (z >>> (rowBits * r)) &&& ((1 <<< rowBits) - 1) = _
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]

private def dswapFast (S M x : ℕ) : ℕ :=
  bindN x fun x =>
  bindN (Nat.land (Nat.xor (Nat.shiftRight x S) x) M) fun t =>
  Nat.xor (Nat.xor x t) (Nat.shiftLeft t S)

private theorem dswapFast_eq_swapAB (n A B S M x : ℕ) (hS : S = 2 ^ A - 2 ^ B) (hM : M = swapMask n A B) :
    dswapFast S M x = swapAB n A B x := by
  subst hS; subst hM; unfold dswapFast swapAB dswap; simp only [bindN_eq]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def sm0 : { x : ℕ // x = swapMask (3 + C + B) 16 3 } := by refine ⟨?v, haveI _x : ?v = swapMask (3 + C + B) 16 3 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def sm1 : { x : ℕ // x = swapMask (3 + C + B) 17 4 } := by refine ⟨?v, haveI _x : ?v = swapMask (3 + C + B) 17 4 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def sm2 : { x : ℕ // x = swapMask (3 + C + B) 18 5 } := by refine ⟨?v, haveI _x : ?v = swapMask (3 + C + B) 18 5 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def sm3 : { x : ℕ // x = swapMask (3 + C + B) 19 6 } := by refine ⟨?v, haveI _x : ?v = swapMask (3 + C + B) 19 6 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def sm4 : { x : ℕ // x = swapMask (3 + C + B) 20 7 } := by refine ⟨?v, haveI _x : ?v = swapMask (3 + C + B) 20 7 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def sm5 : { x : ℕ // x = swapMask (3 + C + B) 21 8 } := by refine ⟨?v, haveI _x : ?v = swapMask (3 + C + B) 21 8 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def sm6 : { x : ℕ // x = swapMask (3 + C + B) 22 9 } := by refine ⟨?v, haveI _x : ?v = swapMask (3 + C + B) 22 9 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def sm7 : { x : ℕ // x = swapMask (3 + C + B) 10 3 } := by refine ⟨?v, haveI _x : ?v = swapMask (3 + C + B) 10 3 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def sm8 : { x : ℕ // x = swapMask (3 + C + B) 11 4 } := by refine ⟨?v, haveI _x : ?v = swapMask (3 + C + B) 11 4 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def sm9 : { x : ℕ // x = swapMask (3 + C + B) 12 5 } := by refine ⟨?v, haveI _x : ?v = swapMask (3 + C + B) 12 5 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def sm10 : { x : ℕ // x = swapMask (3 + C + B) 13 6 } := by refine ⟨?v, haveI _x : ?v = swapMask (3 + C + B) 13 6 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def sm11 : { x : ℕ // x = swapMask (3 + C + B) 14 7 } := by refine ⟨?v, haveI _x : ?v = swapMask (3 + C + B) 14 7 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def sm12 : { x : ℕ // x = swapMask (3 + C + B) 15 8 } := by refine ⟨?v, haveI _x : ?v = swapMask (3 + C + B) 15 8 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def sm13 : { x : ℕ // x = swapMask (3 + C + B) 10 9 } := by refine ⟨?v, haveI _x : ?v = swapMask (3 + C + B) 10 9 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def sm14 : { x : ℕ // x = swapMask (3 + C + B) 11 10 } := by refine ⟨?v, haveI _x : ?v = swapMask (3 + C + B) 11 10 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def sm15 : { x : ℕ // x = swapMask (3 + C + B) 12 11 } := by refine ⟨?v, haveI _x : ?v = swapMask (3 + C + B) 12 11 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def sm16 : { x : ℕ // x = swapMask (3 + C + B) 13 12 } := by refine ⟨?v, haveI _x : ?v = swapMask (3 + C + B) 13 12 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def sm17 : { x : ℕ // x = swapMask (3 + C + B) 14 13 } := by refine ⟨?v, haveI _x : ?v = swapMask (3 + C + B) 14 13 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def sm18 : { x : ℕ // x = swapMask (3 + C + B) 15 14 } := by refine ⟨?v, haveI _x : ?v = swapMask (3 + C + B) 15 14 := (by conv => rhs; whnf); ?_⟩; decide +kernel

noncomputable def applySwapsConst (x : ℕ) : ℕ :=
  bindN (dswapFast 65528 sm0.1 x) fun x =>
  bindN (dswapFast 131056 sm1.1 x) fun x =>
  bindN (dswapFast 262112 sm2.1 x) fun x =>
  bindN (dswapFast 524224 sm3.1 x) fun x =>
  bindN (dswapFast 1048448 sm4.1 x) fun x =>
  bindN (dswapFast 2096896 sm5.1 x) fun x =>
  bindN (dswapFast 4193792 sm6.1 x) fun x =>
  bindN (dswapFast 1016 sm7.1 x) fun x =>
  bindN (dswapFast 2032 sm8.1 x) fun x =>
  bindN (dswapFast 4064 sm9.1 x) fun x =>
  bindN (dswapFast 8128 sm10.1 x) fun x =>
  bindN (dswapFast 16256 sm11.1 x) fun x =>
  bindN (dswapFast 32512 sm12.1 x) fun x =>
  bindN (dswapFast 512 sm13.1 x) fun x =>
  bindN (dswapFast 1024 sm14.1 x) fun x =>
  bindN (dswapFast 2048 sm15.1 x) fun x =>
  bindN (dswapFast 4096 sm16.1 x) fun x =>
  bindN (dswapFast 8192 sm17.1 x) fun x =>
  dswapFast 16384 sm18.1 x

theorem applySwapsConst_eq (x : ℕ) : applySwapsConst x = applySwaps (3 + C + B) swaps x := by
  unfold applySwapsConst swaps
  simp only [bindN_eq, applySwaps]
  rw [dswapFast_eq_swapAB (3 + C + B) 16 3 65528 sm0.1 _ (by decide) sm0.2, dswapFast_eq_swapAB (3 + C + B) 17 4 131056 sm1.1 _ (by decide) sm1.2, dswapFast_eq_swapAB (3 + C + B) 18 5 262112 sm2.1 _ (by decide) sm2.2, dswapFast_eq_swapAB (3 + C + B) 19 6 524224 sm3.1 _ (by decide) sm3.2, dswapFast_eq_swapAB (3 + C + B) 20 7 1048448 sm4.1 _ (by decide) sm4.2, dswapFast_eq_swapAB (3 + C + B) 21 8 2096896 sm5.1 _ (by decide) sm5.2, dswapFast_eq_swapAB (3 + C + B) 22 9 4193792 sm6.1 _ (by decide) sm6.2, dswapFast_eq_swapAB (3 + C + B) 10 3 1016 sm7.1 _ (by decide) sm7.2, dswapFast_eq_swapAB (3 + C + B) 11 4 2032 sm8.1 _ (by decide) sm8.2, dswapFast_eq_swapAB (3 + C + B) 12 5 4064 sm9.1 _ (by decide) sm9.2, dswapFast_eq_swapAB (3 + C + B) 13 6 8128 sm10.1 _ (by decide) sm10.2, dswapFast_eq_swapAB (3 + C + B) 14 7 16256 sm11.1 _ (by decide) sm11.2, dswapFast_eq_swapAB (3 + C + B) 15 8 32512 sm12.1 _ (by decide) sm12.2, dswapFast_eq_swapAB (3 + C + B) 10 9 512 sm13.1 _ (by decide) sm13.2, dswapFast_eq_swapAB (3 + C + B) 11 10 1024 sm14.1 _ (by decide) sm14.2, dswapFast_eq_swapAB (3 + C + B) 12 11 2048 sm15.1 _ (by decide) sm15.2, dswapFast_eq_swapAB (3 + C + B) 13 12 4096 sm16.1 _ (by decide) sm16.2, dswapFast_eq_swapAB (3 + C + B) 14 13 8192 sm17.1 _ (by decide) sm17.2, dswapFast_eq_swapAB (3 + C + B) 15 14 16384 sm18.1 _ (by decide) sm18.2]

noncomputable def packUnitsW (w tr : ℕ) : List ℕ → ℕ
  | [] => 0
  | r :: rs => Nat.add (extractRow r tr) (Nat.shiftLeft (packUnitsW w tr rs) w)

theorem packUnitsW_eq (w tr : ℕ) (L : List ℕ) :
    packUnitsW w tr L = packed w L.length (fun u => extractRow (L.getD u 0) tr) := by
  induction L with
  | nil => simp only [packUnitsW, packed, A27AWords.word, List.length_nil, Finset.range_zero, Finset.sum_empty]
  | cons r rs ih =>
    change extractRow r tr + (packUnitsW w tr rs <<< w) = _
    rw [List.length_cons]
    have hsplit := packed_split w 1 rs.length (fun u => extractRow ((r :: rs).getD u 0) tr)
    rw [show 1 + rs.length = rs.length + 1 by omega] at hsplit
    rw [hsplit, ih]
    have h1 : packed w 1 (fun u => extractRow ((r :: rs).getD u 0) tr) = extractRow r tr := by
      simp only [packed, A27AWords.word, Finset.sum_range_one, pow_zero, mul_one]; rfl
    rw [h1, Nat.shiftLeft_eq, pow_one]
    congr 1; apply congrArg (· * 2 ^ w); apply same_pack; intro i _
    have hget : (r :: rs).getD (1 + i) 0 = rs.getD i 0 := by rw [show 1 + i = i + 1 by omega]; rfl
    rw [hget]

inductive BankTree where
  | leaf (x : ℕ)
  | node (l r : BankTree)

abbrev L := BankTree.leaf
abbrev N := BankTree.node

def BankOK (bp : ℕ → ℕ) : ℕ → ℕ → BankTree → Prop
  | 0, o, BankTree.leaf x => if o < nBanks then x = bp (tLo + o * bankTiles) else x = 0
  | 0, _, BankTree.node _ _ => False
  | d + 1, o, BankTree.node l r => BankOK bp d o l ∧ BankOK bp d (o + 2 ^ d) r
  | _ + 1, _, BankTree.leaf _ => False

theorem bankOK_leaf_in {bp : ℕ → ℕ} {o x : ℕ} (ho : o < nBanks) (h : x = bp (tLo + o * bankTiles)) :
    BankOK bp 0 o (BankTree.leaf x) := by unfold BankOK; rw [ite_eq_left ho]; exact h

theorem bankOK_leaf_out {bp : ℕ → ℕ} {o : ℕ} (ho : ¬ o < nBanks) :
    BankOK bp 0 o (BankTree.leaf 0) := by unfold BankOK; rw [ite_eq_right ho]

theorem bankOK_node {bp : ℕ → ℕ} {d o : ℕ} {l r : BankTree} (hl : BankOK bp d o l) (hr : BankOK bp d (o + 2 ^ d) r) :
    BankOK bp (d + 1) o (BankTree.node l r) := ⟨hl, hr⟩

theorem J {bp : ℕ → ℕ} {o x : ℕ} (h : x = bp (tLo + o * bankTiles)) (ho : o < nBanks := by decide) :
    BankOK bp 0 o (BankTree.leaf x) := bankOK_leaf_in ho h
theorem Kz {bp : ℕ → ℕ} {o : ℕ} (ho : ¬ o < nBanks := by decide) :
    BankOK bp 0 o (BankTree.leaf 0) := bankOK_leaf_out ho
abbrev O := @bankOK_node

theorem packed_nest (w m n : ℕ) (hm : 0 < m) (f : ℕ → ℕ → ℕ) :
    packed (w * m) n (fun i => packed w m (f i)) = packed w (n * m) (fun k => f (k / m) (k % m)) := by
  induction n with
  | zero => simp [packed, A27AWords.word]
  | succ n ih =>
    rw [packed_split (w * m) n 1, ih, Nat.add_mul, Nat.one_mul, packed_split w (n * m) m]
    congr 1
    simp only [packed, A27AWords.word, Finset.sum_range_one, pow_zero, mul_one, Nat.add_zero]
    rw [← pow_mul, ← pow_mul, Nat.mul_assoc, Nat.mul_comm m n]
    congr 1; apply same_pack; intro j hj
    rw [show (n * m + j) / m = n by rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hj, Nat.add_zero],
        show (n * m + j) % m = j by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]]

theorem packed_split_shift (w d : ℕ) (f : ℕ → ℕ) :
    packed w (2 ^ (d + 1)) f = packed w (2 ^ d) f + packed w (2 ^ d) (fun i => f (2 ^ d + i)) * 2 ^ (w * 2 ^ d) := by
  have h := packed_split w (2 ^ d) (2 ^ d) f
  rw [show 2 ^ d + 2 ^ d = 2 ^ (d + 1) by rw [pow_succ]; omega] at h
  rwa [← pow_mul] at h

private def expStep (w h m x : ℕ) : ℕ :=
  Nat.add (Nat.land x m) (Nat.shiftLeft (Nat.land (Nat.shiftRight x w) m) h)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def em0 : { x : ℕ // x = blockMask 0 196608 32768 } := by refine ⟨?v, haveI _x : ?v = blockMask 0 196608 32768 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def em1 : { x : ℕ // x = blockMask 1 98304 16384 } := by refine ⟨?v, haveI _x : ?v = blockMask 1 98304 16384 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def em2 : { x : ℕ // x = blockMask 2 49152 8192 } := by refine ⟨?v, haveI _x : ?v = blockMask 2 49152 8192 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def em3 : { x : ℕ // x = blockMask 3 24576 4096 } := by refine ⟨?v, haveI _x : ?v = blockMask 3 24576 4096 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def em4 : { x : ℕ // x = blockMask 4 12288 2048 } := by refine ⟨?v, haveI _x : ?v = blockMask 4 12288 2048 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def em5 : { x : ℕ // x = blockMask 5 6144 1024 } := by refine ⟨?v, haveI _x : ?v = blockMask 5 6144 1024 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def em6 : { x : ℕ // x = blockMask 6 3072 512 } := by refine ⟨?v, haveI _x : ?v = blockMask 6 3072 512 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def em7 : { x : ℕ // x = blockMask 7 1536 256 } := by refine ⟨?v, haveI _x : ?v = blockMask 7 1536 256 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def em8 : { x : ℕ // x = blockMask 8 768 128 } := by refine ⟨?v, haveI _x : ?v = blockMask 8 768 128 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def em9 : { x : ℕ // x = blockMask 9 384 64 } := by refine ⟨?v, haveI _x : ?v = blockMask 9 384 64 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def em10 : { x : ℕ // x = blockMask 10 192 32 } := by refine ⟨?v, haveI _x : ?v = blockMask 10 192 32 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def em11 : { x : ℕ // x = blockMask 11 96 16 } := by refine ⟨?v, haveI _x : ?v = blockMask 11 96 16 := (by conv => rhs; whnf); ?_⟩; decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def em12 : { x : ℕ // x = blockMask 12 48 8 } := by refine ⟨?v, haveI _x : ?v = blockMask 12 48 8 := (by conv => rhs; whnf); ?_⟩; decide +kernel

noncomputable def expandFast (x : ℕ) : ℕ :=
  bindN (expStep 32768 98304 em0.1 x) fun x =>
  bindN (expStep 16384 49152 em1.1 x) fun x =>
  bindN (expStep 8192 24576 em2.1 x) fun x =>
  bindN (expStep 4096 12288 em3.1 x) fun x =>
  bindN (expStep 2048 6144 em4.1 x) fun x =>
  bindN (expStep 1024 3072 em5.1 x) fun x =>
  bindN (expStep 512 1536 em6.1 x) fun x =>
  bindN (expStep 256 768 em7.1 x) fun x =>
  bindN (expStep 128 384 em8.1 x) fun x =>
  bindN (expStep 64 192 em9.1 x) fun x =>
  bindN (expStep 32 96 em10.1 x) fun x =>
  bindN (expStep 16 48 em11.1 x) fun x =>
  expStep 8 24 em12.1 x

private theorem expStep_eq_leaf (d w h m x r : ℕ) (hm : m = blockMask d (2 * h) w) (hr : r = expandLeaf d (2 * w) (2 * h) x) :
    expStep w h m r = expandLeaf (d + 1) w h x := by
  subst hm; subst hr; unfold expStep; rw [expandLeaf]; simp only [bindN_eq]

theorem expandFast_eq (x : ℕ) : expandFast x = expandLeaf B 8 24 x := by
  unfold expandFast; simp only [bindN_eq]
  have h0 := expStep_eq_leaf 0 32768 98304 em0.1 x x em0.2 rfl
  have h1 := expStep_eq_leaf 1 16384 49152 em1.1 x _ em1.2 h0
  have h2 := expStep_eq_leaf 2 8192 24576 em2.1 x _ em2.2 h1
  have h3 := expStep_eq_leaf 3 4096 12288 em3.1 x _ em3.2 h2
  have h4 := expStep_eq_leaf 4 2048 6144 em4.1 x _ em4.2 h3
  have h5 := expStep_eq_leaf 5 1024 3072 em5.1 x _ em5.2 h4
  have h6 := expStep_eq_leaf 6 512 1536 em6.1 x _ em6.2 h5
  have h7 := expStep_eq_leaf 7 256 768 em7.1 x _ em7.2 h6
  have h8 := expStep_eq_leaf 8 128 384 em8.1 x _ em8.2 h7
  have h9 := expStep_eq_leaf 9 64 192 em9.1 x _ em9.2 h8
  have h10 := expStep_eq_leaf 10 32 96 em10.1 x _ em10.2 h9
  have h11 := expStep_eq_leaf 11 16 48 em11.1 x _ em11.2 h10
  exact expStep_eq_leaf 12 8 24 em12.1 x _ em12.2 h11

private theorem add_eq_xor_of_and_zero : ∀ a b : ℕ, a &&& b = 0 → a + b = a ^^^ b := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b h
    by_cases ha : a = 0
    · subst ha; simp
    · have hlt : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)
      have hd : (a / 2) &&& (b / 2) = 0 := by
        apply Nat.eq_of_testBit_eq; intro k
        have hk : (a &&& b).testBit (k + 1) = false := by rw [h]; simp
        simpa [Nat.testBit_and, Nat.testBit_div_two] using hk
      have h0 : a % 2 + b % 2 = (a % 2) ^^^ (b % 2) := by
        have hk : (a &&& b).testBit 0 = false := by rw [h]; simp
        rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at hk
        have ha2 : a % 2 < 2 := Nat.mod_lt _ (by decide)
        have hb2 : b % 2 < 2 := Nat.mod_lt _ (by decide)
        interval_cases (a % 2) <;> interval_cases (b % 2) <;> simp_all
      have hx : a ^^^ b = 2 * ((a / 2) ^^^ (b / 2)) + ((a % 2) ^^^ (b % 2)) := by
        apply Nat.eq_of_testBit_eq; intro k
        have ha2 : a % 2 < 2 := Nat.mod_lt _ (by decide)
        have hb2 : b % 2 < 2 := Nat.mod_lt _ (by decide)
        cases k with
        | zero =>
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
          have : (2 * (a / 2 ^^^ b / 2) + (a % 2 ^^^ b % 2)) % 2 = (a % 2 ^^^ b % 2) % 2 := by omega
          rw [this]
          interval_cases (a % 2) <;> interval_cases (b % 2) <;> decide
        | succ k =>
          have hlt2 : (a % 2 ^^^ b % 2) < 2 := by
            interval_cases (a % 2) <;> interval_cases (b % 2) <;> decide
          rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
          have : (2 * (a / 2 ^^^ b / 2) + (a % 2 ^^^ b % 2)) / 2 = a / 2 ^^^ b / 2 := by omega
          rw [this, Nat.testBit_xor]
      have hrec := ih (a / 2) hlt (b / 2) hd
      omega

private theorem expStep_eq_xor (w h m x : ℕ) (hdisj : m &&& (m <<< h) = 0) :
    expStep w h m x = (x &&& m) ^^^ (((x >>> w) &&& m) <<< h) := by
  unfold expStep
  apply add_eq_xor_of_and_zero _ _
  apply Nat.eq_of_testBit_eq; intro k
  have hk : (m &&& (m <<< h)).testBit k = false := by rw [hdisj]; simp
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft] at hk ⊢
  by_cases hle : h ≤ k
  · simp only [hle, decide_true, Bool.true_and] at hk ⊢
    cases m.testBit k <;> cases m.testBit (k - h) <;> simp_all
  · simp [hle]

private theorem expStep_xor (w h m a b : ℕ) (hdisj : m &&& (m <<< h) = 0) :
    expStep w h m (a ^^^ b) = expStep w h m a ^^^ expStep w h m b := by
  rw [expStep_eq_xor w h m (a ^^^ b) hdisj, expStep_eq_xor w h m a hdisj, expStep_eq_xor w h m b hdisj]
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hle : h ≤ k
  · simp only [hle, decide_true, Bool.true_and]
    cases a.testBit k <;> cases b.testBit k <;> cases m.testBit k <;>
    cases a.testBit (w + (k - h)) <;> cases b.testBit (w + (k - h)) <;> cases m.testBit (k - h) <;> rfl
  · simp only [hle, decide_false, Bool.false_and, Bool.xor_false]
    cases a.testBit k <;> cases b.testBit k <;> cases m.testBit k <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem expandFast_xor (a b : ℕ) :
    expandFast (a ^^^ b) = expandFast a ^^^ expandFast b := by
  unfold expandFast; simp only [bindN_eq]
  rw [expStep_xor 32768 98304 em0.1 _ _ (by decide +kernel), expStep_xor 16384 49152 em1.1 _ _ (by decide +kernel), expStep_xor 8192 24576 em2.1 _ _ (by decide +kernel), expStep_xor 4096 12288 em3.1 _ _ (by decide +kernel), expStep_xor 2048 6144 em4.1 _ _ (by decide +kernel), expStep_xor 1024 3072 em5.1 _ _ (by decide +kernel), expStep_xor 512 1536 em6.1 _ _ (by decide +kernel), expStep_xor 256 768 em7.1 _ _ (by decide +kernel), expStep_xor 128 384 em8.1 _ _ (by decide +kernel), expStep_xor 64 192 em9.1 _ _ (by decide +kernel), expStep_xor 32 96 em10.1 _ _ (by decide +kernel), expStep_xor 16 48 em11.1 _ _ (by decide +kernel), expStep_xor 8 24 em12.1 _ _ (by decide +kernel)]

def saltExp (s : ℕ) : ℕ :=
  Nat.add (Nat.land s 255) (Nat.shiftLeft (Nat.shiftRight s 8) 24)

theorem expandFast_small (s : ℕ) (hs : s < 2 ^ 16) :
    expandFast s = saltExp s := by
  let f : ℕ → ℕ := fun i => if i = 0 then s &&& 255 else if i = 1 then s >>> 8 else 0
  have hlo : s &&& 255 = s % 256 := Nat.and_two_pow_sub_one_eq_mod s 8
  have hhi : s >>> 8 = s / 256 := Nat.shiftRight_eq_div_pow s 8
  have hfit : Fits 8 (2 ^ B) f := fun i _ => by
    dsimp only [f]; split_ifs
    · rw [hlo]; exact Nat.mod_lt s (by decide)
    · rw [hhi]; omega
    · decide
  have hpk : packed 8 (2 ^ B) f = s := by
    rw [show (2 ^ B : ℕ) = 2 + (2 ^ B - 2) by decide, packed_split 8 2 (2 ^ B - 2)]
    have htail : packed 8 (2 ^ B - 2) (fun i => f (2 + i)) = 0 := by
      unfold packed A27AWords.word; apply Finset.sum_eq_zero; intro i _; dsimp only [f]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]
    rw [htail, zero_mul, Nat.add_zero]
    unfold packed A27AWords.word
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, pow_zero, pow_one, mul_one]
    have hf0 : f 0 = s % 256 := by dsimp only [f]; rw [ite_eq_left rfl, hlo]
    have hf1 : f 1 = s / 256 := by dsimp only [f]; rw [ite_eq_right (by decide), ite_eq_left rfl, hhi]
    rw [hf0, hf1]; omega
  conv_lhs => rw [← hpk, expandFast_eq, expandLeaf_eq B 8 24 (by decide) (by decide) f hfit]
  rw [show (2 ^ B : ℕ) = 2 + (2 ^ B - 2) by decide, packed_split 24 2 (2 ^ B - 2)]
  have htail : packed 24 (2 ^ B - 2) (fun i => f (2 + i)) = 0 := by
    unfold packed A27AWords.word; apply Finset.sum_eq_zero; intro i _; dsimp only [f]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]
  rw [htail, zero_mul, Nat.add_zero]
  unfold packed A27AWords.word saltExp
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, pow_zero, pow_one, mul_one]
  have hf0 : f 0 = Nat.land s 255 := rfl
  have hf1 : f 1 = Nat.shiftRight s 8 := rfl
  have hsh : Nat.shiftRight s 8 * 2 ^ 24 = Nat.shiftLeft (Nat.shiftRight s 8) 24 :=
    (Nat.shiftLeft_eq (Nat.shiftRight s 8) 24).symm
  have hadd : ∀ a b : ℕ, a + b = Nat.add a b := fun _ _ => rfl
  rw [hf0, hf1, hsh, hadd]

noncomputable def expandSalted (o x : ℕ) : ℕ :=
  bindN (Nat.land (Nat.add o 1) 65535) fun s =>
  bindN (Nat.xor x s) fun xs =>
  Nat.xor (expandFast xs) (saltExp s)

theorem expandSalted_eq (o x : ℕ) : expandSalted o x = expandFast x := by
  unfold expandSalted; simp only [bindN_eq]
  set s := Nat.land (Nat.add o 1) 65535
  have hs : s < 2 ^ 16 := by have : s ≤ 65535 := Nat.and_le_right; omega
  change (expandFast (x ^^^ s)) ^^^ (saltExp s) = expandFast x
  rw [expandFast_xor, ← expandFast_small s hs, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

noncomputable def assembleExpTree (u : ℕ) : ℕ → ℕ → BankTree → ℕ
  | 0, o, BankTree.leaf x => expandSalted o (extractRow u x)
  | 0, o, BankTree.node l _ => assembleExpTree u 0 o l
  | d + 1, o, BankTree.node l r =>
    Nat.add (assembleExpTree u d o l)
      (Nat.shiftLeft (assembleExpTree u d (Nat.add o (Nat.shiftLeft 1 d)) r) (Nat.mul (24 * bankBins) (Nat.shiftLeft 1 d)))
  | _ + 1, o, BankTree.leaf x => expandSalted o (extractRow u x)

private theorem expandLeaf_zero : ∀ d w h, expandLeaf d w h 0 = 0
  | 0, _, _ => rfl
  | d + 1, w, h => by
    unfold expandLeaf; rw [bindN_eq, bindN_eq, expandLeaf_zero d (2 * w) (2 * h)]
    change (0 &&& _) + (((0 >>> w) &&& _) <<< h) = 0; simp

theorem assembleExpTree_eq_gen {bp : ℕ → ℕ} {slotAtF : ℕ → ℕ → ℕ} {uSlots : List ℕ}
    (hrow : ∀ {t u}, tLo ≤ t → t + bankTiles ≤ tEnd → u < uSlots.length →
      extractRow u (bp t) = packed 8 bankBins (fun b => slotAtF (256 * t + b) (uSlots.getD u 0)))
    (hslt : ∀ j r, 256 * tLo ≤ j → j < 256 * tEnd → slotAtF j r < 256)
    (u : ℕ) (hu : u < uSlots.length) :
    ∀ d o t, BankOK bp d o t →
    assembleExpTree u d o t =
      packed (24 * bankBins) (2 ^ d) (fun i =>
        if o + i < nBanks then packed 24 bankBins (fun b => slotAtF (256 * (tLo + (o + i) * bankTiles) + b) (uSlots.getD u 0))
        else 0)
  | 0, o, BankTree.leaf x, hok => by
    unfold assembleExpTree; rw [expandSalted_eq, expandFast_eq]; unfold BankOK at hok
    simp only [pow_zero, packed, A27AWords.word, Finset.sum_range_one, mul_one, Nat.add_zero]
    by_cases ho : o < nBanks
    · rw [ite_eq_left ho] at hok ⊢
      have hmul : o * bankTiles + bankTiles ≤ nBanks * bankTiles := by dsimp only [bankTiles, nBanks] at ho ⊢; omega
      have hnbt : nBanks * bankTiles = tEnd - tLo := by decide
      rw [hok, hrow (by omega) (by dsimp only [tLo, tEnd] at hnbt ⊢; omega) hu]
      have hfit : Fits 8 (2 ^ B) (fun b => slotAtF (256 * (tLo + o * bankTiles) + b) (uSlots.getD u 0)) := fun b hb =>
        hslt _ _ (by omega) (by dsimp only [B, bankBins, bankTiles, tLo, tEnd] at hb hmul hnbt ⊢; omega)
      exact expandLeaf_eq B 8 24 (by decide) (by decide) _ hfit
    · rw [ite_eq_right ho] at hok ⊢; rw [hok]
      have hex0 : extractRow u 0 = 0 := by rw [extractRow_eq]; unfold lane; simp
      rw [hex0, expandLeaf_zero]
  | 0, _, BankTree.node _ _, hok => False.elim hok
  | _ + 1, _, BankTree.leaf _, hok => False.elim hok
  | d + 1, o, BankTree.node l r, ⟨hl, hr⟩ => by
    unfold assembleExpTree
    change assembleExpTree u d o l + (assembleExpTree u d (o + (1 <<< d)) r <<< (24 * bankBins * (1 <<< d))) = _
    rw [Nat.one_shiftLeft, assembleExpTree_eq_gen hrow hslt u hu d o l hl,
        assembleExpTree_eq_gen hrow hslt u hu d (o + 2 ^ d) r hr]
    generalize (24 * bankBins : ℕ) = w
    rw [Nat.shiftLeft_eq, packed_split_shift w d]
    congr 1; congr 1; apply same_pack; intro i _; rw [Nat.add_assoc]

theorem expRow_eq_slotAt_gen {bp : ℕ → ℕ} {slotAtF : ℕ → ℕ → ℕ} {uSlots : List ℕ} {bt : BankTree}
    (htok : BankOK bp dBank 0 bt)
    (hrow : ∀ {t u}, tLo ≤ t → t + bankTiles ≤ tEnd → u < uSlots.length →
      extractRow u (bp t) = packed 8 bankBins (fun b => slotAtF (256 * t + b) (uSlots.getD u 0)))
    (hslt : ∀ j r, 256 * tLo ≤ j → j < 256 * tEnd → slotAtF j r < 256)
    (u : ℕ) (hu : u < uSlots.length) :
    Nat.land (Nat.shiftRight (assembleExpTree u dBank 0 bt) (Nat.mul 24 o0))
      (Nat.sub (Nat.shiftLeft 1 (Nat.mul 24 n1)) 1) =
    packed 24 n1 (fun i => slotAtF (256 * tLo + (o0 + i)) (uSlots.getD u 0)) := by
  have hassE : assembleExpTree u dBank 0 bt =
      packed 24 (2 ^ dBank * bankBins) (fun b =>
        if b / bankBins < nBanks then slotAtF (256 * tLo + b) (uSlots.getD u 0) else 0) := by
    rw [assembleExpTree_eq_gen hrow hslt u hu dBank 0 bt htok]
    have h0 : packed (24 * bankBins) (2 ^ dBank) (fun i =>
        if 0 + i < nBanks then packed 24 bankBins (fun b => slotAtF (256 * (tLo + (0 + i) * bankTiles) + b) (uSlots.getD u 0)) else 0) =
        packed (24 * bankBins) (2 ^ dBank) (fun i =>
          packed 24 bankBins (fun b => if i < nBanks then slotAtF (256 * (tLo + i * bankTiles) + b) (uSlots.getD u 0) else 0)) := by
      apply same_pack; intro i _; rw [Nat.zero_add]
      by_cases hi : i < nBanks
      · rw [ite_eq_left hi]; apply same_pack; intro b _; rw [ite_eq_left hi]
      · rw [ite_eq_right hi]; unfold packed A27AWords.word; symm
        apply Finset.sum_eq_zero; intro b _; dsimp only; rw [ite_eq_right hi, zero_mul]
    rw [h0, packed_nest 24 bankBins (2 ^ dBank) (by decide)]
    apply same_pack; intro b _
    by_cases hq : b / bankBins < nBanks
    · rw [ite_eq_left hq, ite_eq_left hq]
      apply congrArg (fun x => slotAtF x (uSlots.getD u 0))
      have hdm := Nat.div_add_mod b bankBins
      have hbb : bankBins = 256 * bankTiles := rfl
      calc 256 * (tLo + b / bankBins * bankTiles) + b % bankBins
          = 256 * tLo + (bankBins * (b / bankBins) + b % bankBins) := by rw [hbb]; ring
        _ = 256 * tLo + b := by rw [hdm]
    · rw [ite_eq_right hq, ite_eq_right hq]
  have hfitE : Fits 24 (2 ^ dBank * bankBins) (fun b =>
      if b / bankBins < nBanks then slotAtF (256 * tLo + b) (uSlots.getD u 0) else 0) := fun b _ => by
    dsimp only
    by_cases hq : b / bankBins < nBanks
    · rw [ite_eq_left hq]
      have hblt : b < nBanks * bankBins := by
        have hdm := Nat.div_add_mod b bankBins
        have hmr := Nat.mod_lt b (by decide : 0 < bankBins)
        have hq1 : b / bankBins + 1 ≤ nBanks := hq
        have hle : bankBins * (b / bankBins) + bankBins ≤ bankBins * nBanks := by
          calc bankBins * (b / bankBins) + bankBins = bankBins * (b / bankBins + 1) := by ring
            _ ≤ bankBins * nBanks := Nat.mul_le_mul_left _ hq1
        rw [Nat.mul_comm bankBins nBanks] at hle; omega
      have hnbb : nBanks * bankBins = 256 * (tEnd - tLo) := by decide
      exact (hslt _ _ (by omega) (by dsimp only [tLo, tEnd] at hnbb ⊢; omega)).trans (by decide)
    · rw [ite_eq_right hq]; decide
  have hre24 : ∀ x s n, Nat.land (Nat.shiftRight x (Nat.mul 24 s)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 24 n)) 1) =
      packed 24 n (fun i => lane 24 (s + i) x) := fun x s n => by
    change (x >>> (24 * s)) &&& ((1 <<< (24 * n)) - 1) = _
    rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, ← Nat.one_shiftLeft]
    exact extracted 24 s n x (by decide)
  rw [hre24, hassE]
  apply same_pack; intro i hi
  have hidx : o0 + i < 2 ^ dBank * bankBins := by dsimp only [o0, n1, dBank, bankBins] at hi ⊢; omega
  have hq : (o0 + i) / bankBins < nBanks := by
    have : o0 + i < nBanks * bankBins := by dsimp only [o0, n1, nBanks, bankBins] at hi ⊢; omega
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < bankBins)).mpr (by rw [Nat.mul_comm]; exact this)
  rw [lane_word 24 (2 ^ dBank * bankBins) _ hfitE hidx, ite_eq_left hq]

end
end A27AHist18
